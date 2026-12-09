// O LEITOR DE QR DA CONFERÊNCIA DE PEÇAS (o pedido nº 560, D631). A página
// lê a etiqueta pela câmera: no Android o navegador já tem um leitor (o
// BarcodeDetector) e a página usa o dele; no iPhone não tem — este é o da
// página, do próprio plugin (nada de código de terceiros, como o QR das
// etiquetas — D267). Feito pela norma (ISO/IEC 18004), o caminho de sempre:
//   1. a imagem em cinza vira preto e branco pela claridade de cada pedaço
//      (blocos de 8 × 8: a sombra de um lado não apaga o outro);
//   2. os três quadrados dos cantos (1:1:3:1:1 na linha e na coluna) e, com
//      várias etiquetas na imagem, o QR mais perto do centro (o da mira —
//      o pedido nº 570);
//   3. o tamanho (as versões 1 a 10) e o quadradinho de alinhamento (da
//      versão 2 em diante — a etiqueta torta);
//   4. a grade lida pela perspectiva dos quatro pontos;
//   5. o formato (o nível e a máscara, o mais perto dos 32 válidos), os
//      blocos e o Reed-Solomon (corrige o pedaço riscado ou sujo);
//   6. o texto: os números, as letras e os bytes (UTF-8).
//
//   IkoQR.ler({ data, width, height })  // o texto do QR do centro, ou null
//   IkoQR.daMatriz(linhas)              // o texto da grade (linhas de true = escuro)
//   IkoQR.maisPerto(achados, w, h)      // do BarcodeDetector: o texto do do centro
//   IkoQR.mira().ver(texto, ms)         // o texto quando é para bipar (duas imagens)
(function (raiz) {
  'use strict';

  // ------------------------------------------------------------ o corpo de Galois (256, 0x11D)
  const EXP = new Uint8Array(512);
  const LOG = new Uint8Array(256);
  (function () {
    let v = 1;
    for (let i = 0; i < 255; i++) {
      EXP[i] = v;
      LOG[v] = i;
      v <<= 1;
      if (v & 0x100) v ^= 0x11d;
    }
    for (let i = 255; i < 512; i++) EXP[i] = EXP[i - 255];
  })();
  const vezes = (a, b) => (a && b ? EXP[LOG[a] + LOG[b]] : 0);
  const dividir = (a, b) => (a ? EXP[(LOG[a] + 255 - LOG[b]) % 255] : 0);
  const inverso = (a) => EXP[(255 - LOG[a]) % 255];

  // O polinômio (o de grau 0 primeiro) no ponto x
  function valor(p, x) {
    let r = 0;
    for (let i = p.length - 1; i >= 0; i--) r = vezes(r, x) ^ p[i];
    return r;
  }

  // O Reed-Solomon: corrige o bloco (os dados e a correção, o primeiro
  // símbolo é o de grau maior) no lugar; false: erros demais
  function corrigir(bloco, nCorrecao) {
    const n = bloco.length;
    const s = new Array(nCorrecao);
    let algum = false;
    for (let j = 0; j < nCorrecao; j++) {
      let r = 0;
      const x = EXP[j];
      for (let i = 0; i < n; i++) r = vezes(r, x) ^ bloco[i];
      s[j] = r;
      if (r) algum = true;
    }
    if (!algum) return true;
    // Berlekamp-Massey: o localizador dos erros
    let c = [1];
    let b = [1];
    let l = 0;
    let m = 1;
    let bb = 1;
    for (let k = 0; k < nCorrecao; k++) {
      let d = s[k];
      for (let i = 1; i <= l; i++) d ^= vezes(c[i] || 0, s[k - i]);
      if (d === 0) { m++; continue; }
      const coef = dividir(d, bb);
      const novo = c.slice();
      while (novo.length < b.length + m) novo.push(0);
      for (let i = 0; i < b.length; i++) novo[i + m] ^= vezes(coef, b[i]);
      if (2 * l <= k) {
        b = c;
        l = k + 1 - l;
        bb = d;
        m = 1;
      } else {
        m++;
      }
      c = novo;
    }
    while (c.length > 1 && c[c.length - 1] === 0) c.pop();
    if (c.length - 1 !== l || 2 * l > nCorrecao) return false;
    // Chien: onde estão; Forney: quanto
    const omega = new Array(nCorrecao).fill(0);
    for (let i = 0; i < nCorrecao; i++) {
      for (let j = 0; j < c.length && i + j < nCorrecao; j++) omega[i + j] ^= vezes(s[i], c[j]);
    }
    const derivada = [];
    for (let i = 1; i < c.length; i++) derivada.push(i % 2 ? c[i] : 0);
    let achados = 0;
    for (let idx = 0; idx < n; idx++) {
      const p = n - 1 - idx;
      const xi = EXP[(255 - p) % 255]; // α^(-p)
      if (valor(c, xi) !== 0) continue;
      const den = valor(derivada, xi);
      if (!den) return false;
      bloco[idx] ^= vezes(EXP[p], dividir(valor(omega, xi), den));
      achados++;
    }
    if (achados !== l) return false;
    for (let j = 0; j < nCorrecao; j++) {
      let r = 0;
      const x = EXP[j];
      for (let i = 0; i < n; i++) r = vezes(r, x) ^ bloco[i];
      if (r) return false;
    }
    return true;
  }

  // ------------------------------------------------------------ as tabelas da norma (versões 1 a 10)
  // [correção por bloco, [[blocos, dados por bloco], …]] de cada nível (L, M, Q, H)
  const BLOCOS = {
    L: [null, [7, [[1, 19]]], [10, [[1, 34]]], [15, [[1, 55]]], [20, [[1, 80]]], [26, [[1, 108]]], [18, [[2, 68]]],
        [20, [[2, 78]]], [24, [[2, 97]]], [30, [[2, 116]]], [18, [[2, 68], [2, 69]]]],
    M: [null, [10, [[1, 16]]], [16, [[1, 28]]], [26, [[1, 44]]], [18, [[2, 32]]], [24, [[2, 43]]], [16, [[4, 27]]],
        [18, [[4, 31]]], [22, [[2, 38], [2, 39]]], [22, [[3, 36], [2, 37]]], [26, [[4, 43], [1, 44]]]],
    Q: [null, [13, [[1, 13]]], [22, [[1, 22]]], [18, [[2, 17]]], [26, [[2, 24]]], [18, [[2, 15], [2, 16]]], [24, [[4, 19]]],
        [18, [[2, 14], [4, 15]]], [22, [[4, 18], [2, 19]]], [20, [[4, 16], [4, 17]]], [24, [[6, 19], [2, 20]]]],
    H: [null, [17, [[1, 9]]], [28, [[1, 16]]], [22, [[2, 13]]], [16, [[4, 9]]], [22, [[2, 11], [2, 12]]], [28, [[4, 15]]],
        [26, [[4, 13], [1, 14]]], [26, [[4, 14], [2, 15]]], [24, [[4, 12], [4, 13]]], [28, [[6, 15], [2, 16]]]]
  };
  const ALINHAMENTO = [null, [], [6, 18], [6, 22], [6, 26], [6, 30], [6, 34], [6, 22, 38], [6, 24, 42], [6, 26, 46], [6, 28, 50]];
  const VERSAO_MAXIMA = 10;
  const NIVEIS = { 1: 'L', 0: 'M', 3: 'Q', 2: 'H' };

  // Os 32 formatos válidos (o BCH 15,5 e a máscara 0x5412): [bits, dados]
  const FORMATOS = (function () {
    const lista = [];
    for (let d = 0; d < 32; d++) {
      let v = d << 10;
      for (let i = 14; i >= 10; i--) if (v & (1 << i)) v ^= 0x537 << (i - 10);
      lista.push([((d << 10) | v) ^ 0x5412, d]);
    }
    return lista;
  })();
  const bitsDiferentes = (a, b) => {
    let x = a ^ b;
    let n = 0;
    while (x) { n += x & 1; x >>>= 1; }
    return n;
  };

  // ------------------------------------------------------------ a grade (linhas de true = escuro)
  function lerFormato(g) {
    const t = g.length;
    const bit = (lin, col) => (g[lin][col] ? 1 : 0);
    let a = 0;
    for (let i = 0; i < 6; i++) a = (a << 1) | bit(8, i);
    a = (a << 1) | bit(8, 7);
    a = (a << 1) | bit(8, 8);
    a = (a << 1) | bit(7, 8);
    for (let j = 5; j >= 0; j--) a = (a << 1) | bit(j, 8);
    let b = 0;
    for (let j = t - 1; j >= t - 7; j--) b = (b << 1) | bit(j, 8);
    for (let i = t - 8; i < t; i++) b = (b << 1) | bit(8, i);
    let melhor = null;
    let dist = 99;
    FORMATOS.forEach(([f, d]) => {
      const x = Math.min(bitsDiferentes(a, f), bitsDiferentes(b, f));
      if (x < dist) { dist = x; melhor = d; }
    });
    if (dist > 3) return null;
    return { nivel: NIVEIS[melhor >> 3], mascara: melhor & 7 };
  }

  function mascarado(m, l, c) {
    switch (m) {
      case 0: return (l + c) % 2 === 0;
      case 1: return l % 2 === 0;
      case 2: return c % 3 === 0;
      case 3: return (l + c) % 3 === 0;
      case 4: return (Math.floor(l / 2) + Math.floor(c / 3)) % 2 === 0;
      case 5: return ((l * c) % 2) + ((l * c) % 3) === 0;
      case 6: return (((l * c) % 2) + ((l * c) % 3)) % 2 === 0;
      default: return (((l + c) % 2) + ((l * c) % 3)) % 2 === 0;
    }
  }

  // Os módulos de função (os cantos, o formato, a régua, o alinhamento e a versão)
  function funcao(versao) {
    const t = 17 + 4 * versao;
    const f = [];
    for (let i = 0; i < t; i++) f.push(new Uint8Array(t));
    const area = (l0, c0, nl, nc) => {
      for (let l = l0; l < l0 + nl; l++) for (let c = c0; c < c0 + nc; c++) f[l][c] = 1;
    };
    area(0, 0, 9, 9);
    area(0, t - 8, 9, 8);
    area(t - 8, 0, 8, 9);
    area(6, 9, 1, t - 17);
    area(9, 6, t - 17, 1);
    const cs = ALINHAMENTO[versao];
    cs.forEach((l) => cs.forEach((c) => {
      if ((l === 6 && c === 6) || (l === 6 && c === cs[cs.length - 1]) || (l === cs[cs.length - 1] && c === 6)) return;
      area(l - 2, c - 2, 5, 5);
    }));
    if (versao >= 7) {
      area(0, t - 11, 6, 3);
      area(t - 11, 0, 3, 6);
    }
    return f;
  }

  function daMatriz(g) {
    const t = g.length;
    if (t < 21 || (t - 17) % 4) return null;
    const versao = (t - 17) / 4;
    if (versao > VERSAO_MAXIMA) return null;
    const fmt = lerFormato(g);
    if (!fmt) return null;
    const f = funcao(versao);
    const brutos = [];
    let byte = 0;
    let nbits = 0;
    let subindo = true;
    for (let c = t - 1; c > 0; c -= 2) {
      if (c === 6) c--;
      for (let k = 0; k < t; k++) {
        const l = subindo ? t - 1 - k : k;
        for (let d = 0; d < 2; d++) {
          const cc = c - d;
          if (f[l][cc]) continue;
          let b = g[l][cc] ? 1 : 0;
          if (mascarado(fmt.mascara, l, cc)) b ^= 1;
          byte = (byte << 1) | b;
          if (++nbits === 8) { brutos.push(byte); byte = 0; nbits = 0; }
        }
      }
      subindo = !subindo;
    }
    const [porBloco, grupos] = BLOCOS[fmt.nivel][versao];
    const blocos = [];
    grupos.forEach(([q, dados]) => { for (let i = 0; i < q; i++) blocos.push({ dados, cw: [] }); });
    const maior = Math.max(...blocos.map((b) => b.dados));
    let k = 0;
    for (let i = 0; i < maior; i++) blocos.forEach((b) => { if (i < b.dados) b.cw[i] = brutos[k++]; });
    for (let i = 0; i < porBloco; i++) blocos.forEach((b) => { b.cw[b.dados + i] = brutos[k++]; });
    if (blocos.some((b) => b.cw.some((x) => x === undefined))) return null;
    const dados = [];
    for (const b of blocos) {
      if (!corrigir(b.cw, porBloco)) return null;
      for (let i = 0; i < b.dados; i++) dados.push(b.cw[i]);
    }
    return texto(dados, versao);
  }

  const ALFANUM = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./:';

  function texto(bytes, versao) {
    let pos = 0;
    const ler = (n) => {
      let v = 0;
      for (let i = 0; i < n; i++) {
        const byte = bytes[pos >> 3];
        if (byte === undefined) throw new Error('fim');
        v = (v << 1) | ((byte >> (7 - (pos & 7))) & 1);
        pos++;
      }
      return v;
    };
    const sobra = () => bytes.length * 8 - pos;
    const grande = versao >= 10;
    let saida = '';
    const crus = [];
    const soltar = () => {
      if (!crus.length) return;
      saida += utf8(crus);
      crus.length = 0;
    };
    try {
      while (sobra() >= 4) {
        const modo = ler(4);
        if (modo === 0) break;
        if (modo === 1) { // os números
          soltar();
          let n = ler(grande ? 12 : 10);
          while (n >= 3) { saida += String(ler(10)).padStart(3, '0'); n -= 3; }
          if (n === 2) saida += String(ler(7)).padStart(2, '0');
          else if (n === 1) saida += String(ler(4));
        } else if (modo === 2) { // as letras e os números
          soltar();
          let n = ler(grande ? 11 : 9);
          while (n >= 2) { const v = ler(11); saida += ALFANUM[Math.floor(v / 45)] + ALFANUM[v % 45]; n -= 2; }
          if (n === 1) saida += ALFANUM[ler(6)];
        } else if (modo === 4) { // os bytes
          const n = ler(grande ? 16 : 8);
          for (let i = 0; i < n; i++) crus.push(ler(8));
        } else if (modo === 7) { // ECI: o alfabeto (fica o UTF-8)
          ler(8);
        } else if (modo === 3) { // várias etiquetas juntas: só esta
          ler(16);
        } else if (modo === 5 || modo === 9) {
          if (modo === 9) ler(8);
        } else {
          return null; // o kanji e o que não se conhece
        }
      }
    } catch (e) {
      if (!saida && !crus.length) return null;
    }
    soltar();
    return saida;
  }

  function utf8(lista) {
    const u = new Uint8Array(lista);
    if (typeof TextDecoder !== 'undefined') return new TextDecoder('utf-8').decode(u);
    let s = '';
    u.forEach((b) => { s += String.fromCharCode(b); });
    try { return decodeURIComponent(escape(s)); } catch (e) { return s; }
  }

  // ------------------------------------------------------------ a imagem
  const BLOCO = 8;
  const POUCO_CONTRASTE = 24;

  // O preto e branco (1 = escuro) pela claridade de cada pedaço
  function pretoEBranco(cinza, w, h) {
    const bx = Math.ceil(w / BLOCO);
    const by = Math.ceil(h / BLOCO);
    const pretos = new Float32Array(bx * by);
    for (let y = 0; y < by; y++) {
      for (let x = 0; x < bx; x++) {
        let soma = 0;
        let min = 255;
        let max = 0;
        let n = 0;
        const y1 = Math.min(h, (y + 1) * BLOCO);
        const x1 = Math.min(w, (x + 1) * BLOCO);
        for (let yy = y * BLOCO; yy < y1; yy++) {
          for (let xx = x * BLOCO; xx < x1; xx++) {
            const v = cinza[yy * w + xx];
            soma += v;
            if (v < min) min = v;
            if (v > max) max = v;
            n++;
          }
        }
        let media = soma / n;
        if (max - min <= POUCO_CONTRASTE) {
          media = min / 2;
          if (y > 0 && x > 0) {
            const viz = (pretos[(y - 1) * bx + x] + 2 * pretos[y * bx + x - 1] + pretos[(y - 1) * bx + x - 1]) / 4;
            if (min < viz) media = viz;
          }
        }
        pretos[y * bx + x] = media;
      }
    }
    const bits = new Uint8Array(w * h);
    for (let y = 0; y < by; y++) {
      for (let x = 0; x < bx; x++) {
        let soma = 0;
        let n = 0;
        for (let dy = -2; dy <= 2; dy++) {
          const yy = Math.min(by - 1, Math.max(0, y + dy));
          for (let dx = -2; dx <= 2; dx++) {
            const xx = Math.min(bx - 1, Math.max(0, x + dx));
            soma += pretos[yy * bx + xx];
            n++;
          }
        }
        const limite = soma / n;
        const y1 = Math.min(h, (y + 1) * BLOCO);
        const x1 = Math.min(w, (x + 1) * BLOCO);
        for (let yy = y * BLOCO; yy < y1; yy++) {
          for (let xx = x * BLOCO; xx < x1; xx++) bits[yy * w + xx] = cinza[yy * w + xx] <= limite ? 1 : 0;
        }
      }
    }
    return bits;
  }

  // As cinco faixas na razão (o quadrado do canto: 1:1:3:1:1). O
  // quadradinho de alinhamento: só as três do meio, 1:1:1 (o claro, o
  // escuro do centro e o claro) — por fora do anel escuro podem vir outros
  // escuros, dos dados
  function naRazao(q, razao) {
    if (razao === ALINHA) {
      if (!q[0] || !q[4] || !q[1] || !q[2] || !q[3]) return false;
      const u = (q[1] + q[2] + q[3]) / 3;
      return [1, 2, 3].every((i) => Math.abs(q[i] - u) <= u * 0.6);
    }
    let total = 0;
    for (let i = 0; i < 5; i++) { if (!q[i]) return false; total += q[i]; }
    const unidade = total / razao.reduce((a, b) => a + b, 0);
    if (unidade < 0.8) return false;
    const folga = unidade * 0.6;
    for (let i = 0; i < 5; i++) if (Math.abs(q[i] - razao[i] * unidade) > razao[i] * folga) return false;
    return true;
  }
  const FINDER = [1, 1, 3, 1, 1];
  const ALINHA = [1, 1, 1, 1, 1];

  // As faixas que passam por (x, y) na direção (dx, dy), a do meio escura;
  // o centro dela (a posição ao longo da direção) ou NaN
  function cruzar(img, x, y, dx, dy, razao, maximo) {
    const { bits, w, h } = img;
    const escuro = (px, py) => px >= 0 && py >= 0 && px < w && py < h && bits[py * w + px] === 1;
    const dentro = (px, py) => px >= 0 && py >= 0 && px < w && py < h;
    const q = [0, 0, 0, 0, 0];
    let px = x;
    let py = y;
    if (!escuro(px, py)) return null;
    // para trás: a do meio, a clara, a escura
    while (dentro(px, py) && escuro(px, py) && q[2] <= maximo) { q[2]++; px -= dx; py -= dy; }
    while (dentro(px, py) && !escuro(px, py) && q[1] <= maximo) { q[1]++; px -= dx; py -= dy; }
    while (dentro(px, py) && escuro(px, py) && q[0] <= maximo) { q[0]++; px -= dx; py -= dy; }
    px = x + dx;
    py = y + dy;
    while (dentro(px, py) && escuro(px, py) && q[2] <= maximo) { q[2]++; px += dx; py += dy; }
    const fimMeio = (dx ? px : py);
    while (dentro(px, py) && !escuro(px, py) && q[3] <= maximo) { q[3]++; px += dx; py += dy; }
    while (dentro(px, py) && escuro(px, py) && q[4] <= maximo) { q[4]++; px += dx; py += dy; }
    if (!naRazao(q, razao)) return null;
    const total = razao === ALINHA ? (q[1] + q[2] + q[3]) * 5 / 3 : q.reduce((a, b) => a + b, 0);
    return { centro: fimMeio - q[2] / 2, total };
  }

  // Os quadrados dos cantos: linha a linha, as cinco faixas; confirmados
  // na coluna, de novo na linha e na diagonal
  function acharCantos(img) {
    const { bits, w, h } = img;
    const achados = [];
    const passo = Math.max(1, Math.floor(h / 240));
    for (let y = 0; y < h; y += passo) {
      const q = [0, 0, 0, 0, 0];
      let estado = 0;
      const testar = (fim) => {
        if (!naRazao(q, FINDER)) return false;
        const total = q.reduce((a, b) => a + b, 0);
        const cx = Math.floor(fim - q[4] - q[3] - q[2] / 2);
        const v = cruzar(img, cx, y, 0, 1, FINDER, total);
        if (!v || Math.abs(v.total - total) * 5 > 2.5 * total) return false;
        const cy = Math.floor(v.centro);
        const hz = cruzar(img, cx, cy, 1, 0, FINDER, total);
        if (!hz) return false;
        const cx2 = hz.centro;
        const d = cruzar(img, Math.floor(cx2), cy, 1, 1, FINDER, total * 1.6);
        if (!d) return false;
        const tamanho = (hz.total + v.total) / 14;
        juntar(achados, { x: cx2, y: v.centro, tamanho, vezes: 1 });
        return true;
      };
      for (let x = 0; x < w; x++) {
        if (bits[y * w + x]) {
          if (estado & 1) estado++;
          q[estado]++;
        } else if (!(estado & 1)) {
          if (estado === 4) {
            if (testar(x)) {
              q.fill(0);
              estado = 0;
            } else {
              q[0] = q[2]; q[1] = q[3]; q[2] = q[4]; q[3] = 1; q[4] = 0;
              estado = 3;
            }
          } else {
            estado++;
            q[estado]++;
          }
        } else {
          q[estado]++;
        }
      }
      if (estado === 4) testar(w);
    }
    return achados;
  }

  function juntar(lista, novo) {
    for (const a of lista) {
      if (Math.abs(a.x - novo.x) <= a.tamanho * 2 && Math.abs(a.y - novo.y) <= a.tamanho * 2 &&
          Math.abs(a.tamanho - novo.tamanho) <= Math.max(1, a.tamanho * 0.4)) {
        const n = a.vezes + 1;
        a.x = (a.x * a.vezes + novo.x) / n;
        a.y = (a.y * a.vezes + novo.y) / n;
        a.tamanho = (a.tamanho * a.vezes + novo.tamanho) / n;
        a.vezes = n;
        return;
      }
    }
    lista.push(novo);
  }

  const distancia = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);

  // OS QRS DA IMAGEM, do mais perto do centro (cx, cy) ao mais longe (o
  // pedido nº 570 — o usuário: "etiquetas das laterais se repetem": com
  // várias etiquetas na frente da câmera, a tela da janela Produção CNC ou
  // a pilha de peças, o leitor lia a primeira que dava, muitas vezes a
  // vizinha). Cada QR: os trios de cantos dele, do melhor ao pior
  // ([baixo-esquerda, cima-esquerda, cima-direita]), o centro, o lado e o
  // erro do melhor. O trio é de um QR só: os três cantos do mesmo tamanho,
  // o ângulo do canto de cima-esquerda perto do reto e a distância de um QR
  // da versão 1 à 10 — os cantos de duas etiquetas vizinhas ficam longe
  // demais. (A etiqueta vista de lado foge do triângulo reto: sem um limite
  // para o erro.)
  const MAX_CANTOS = 30;   // os mais perto do centro (o tempo de cada imagem)
  const MODULOS_MAX = 66;  // entre dois cantos: 14 módulos na versão 1, 50 na 10 — e a etiqueta vista de lado
  function qrs(cantos, cx, cy) {
    let lista = cantos.filter((c) => c.vezes >= 2);
    if (lista.length < 3) lista = cantos.slice();
    const longe = (c) => Math.hypot(c.x - cx, c.y - cy);
    lista = lista.sort((a, b) => longe(a) - longe(b)).slice(0, MAX_CANTOS);
    const candidatos = [];
    for (let i = 0; i < lista.length; i++) {
      for (let j = i + 1; j < lista.length; j++) {
        for (let k = j + 1; k < lista.length; k++) {
          const t = [lista[i], lista[j], lista[k]];
          const ts = t.map((c) => c.tamanho);
          const tMax = Math.max(...ts);
          const tMin = Math.min(...ts);
          if (tMax > tMin * 1.6) continue;
          const d = [distancia(t[0], t[1]), distancia(t[1], t[2]), distancia(t[0], t[2])].sort((a, b) => a - b);
          if (d[0] < tMin * 7) continue;
          if ((d[0] + d[1]) / 2 / ((ts[0] + ts[1] + ts[2]) / 3) > MODULOS_MAX) continue;
          const o = ordenar(t);
          const ax = o[0].x - o[1].x;
          const ay = o[0].y - o[1].y;
          const bx = o[2].x - o[1].x;
          const by = o[2].y - o[1].y;
          if (Math.abs(ax * bx + ay * by) > 0.5 * Math.hypot(ax, ay) * Math.hypot(bx, by)) continue;
          const erro = Math.abs(d[2] * d[2] - 2 * d[1] * d[1]) + Math.abs(d[2] * d[2] - 2 * d[0] * d[0]);
          candidatos.push({ trio: o, erro: erro / (d[2] * d[2]) + (tMax - tMin) / tMax,
                            x: (o[0].x + o[2].x) / 2, y: (o[0].y + o[2].y) / 2, lado: (d[0] + d[1]) / 2 });
        }
      }
    }
    // os trios do mesmo QR juntos (o centro dentro dele), o melhor primeiro
    candidatos.sort((a, b) => a.erro - b.erro);
    const saida = [];
    candidatos.forEach((c) => {
      const q = saida.find((x) => Math.hypot(x.x - c.x, x.y - c.y) <= x.lado / 2);
      if (!q) saida.push({ x: c.x, y: c.y, lado: c.lado, erro: c.erro, trios: [c.trio] });
      else if (q.trios.length < 4) q.trios.push(c.trio);
    });
    return saida.sort((a, b) => longe(a) - longe(b));
  }

  function ordenar(t) {
    const d01 = distancia(t[0], t[1]);
    const d12 = distancia(t[1], t[2]);
    const d02 = distancia(t[0], t[2]);
    let a;
    let b;
    let c;
    if (d12 >= d01 && d12 >= d02) { b = t[0]; a = t[1]; c = t[2]; }
    else if (d02 >= d12 && d02 >= d01) { b = t[1]; a = t[0]; c = t[2]; }
    else { b = t[2]; a = t[0]; c = t[1]; }
    if ((c.x - b.x) * (a.y - b.y) - (c.y - b.y) * (a.x - b.x) < 0) { const x = a; a = c; c = x; }
    return [a, b, c];
  }

  // Os quadradinhos de alinhamento perto de onde ele deve estar (a
  // etiqueta vista de lado o tira do lugar esperado; um pedaço dos dados
  // pode parecer com ele): os que passam na linha, na coluna e na
  // diagonal, do mais perto ao mais longe — quem lê tenta os primeiros
  function acharAlinhamentos(img, ex, ey, tamanho, folga) {
    const r = Math.max(3, Math.round(tamanho * folga));
    const x0 = Math.max(0, Math.round(ex - r));
    const x1 = Math.min(img.w - 1, Math.round(ex + r));
    const y0 = Math.max(0, Math.round(ey - r));
    const y1 = Math.min(img.h - 1, Math.round(ey + r));
    const lista = [];
    for (let y = y0; y <= y1; y++) {
      for (let x = x0; x <= x1; x++) {
        if (!img.bits[y * img.w + x]) continue;
        const hz = cruzar(img, x, y, 1, 0, ALINHA, tamanho * 8);
        if (!hz || Math.abs(hz.total / 5 - tamanho) > tamanho * 0.7) continue;
        const v = cruzar(img, Math.floor(hz.centro), y, 0, 1, ALINHA, tamanho * 8);
        if (!v || Math.abs(v.total / 5 - tamanho) > tamanho * 0.7) continue;
        const cx = hz.centro;
        const cy = v.centro;
        if (!cruzar(img, Math.floor(cx), Math.floor(cy), 1, 1, ALINHA, tamanho * 12)) continue;
        const perto = lista.find((a) => Math.hypot(a.x - cx, a.y - cy) < tamanho);
        if (perto) { perto.vezes++; continue; }
        lista.push({ x: cx, y: cy, vezes: 1, d: Math.hypot(cx - ex, cy - ey) });
      }
    }
    return lista.sort((a, b) => a.d - b.d);
  }

  // A perspectiva: os quatro pontos da grade (os centros, em módulos) nos da imagem
  function perspectiva(de, para) {
    const a = [];
    const b = [];
    for (let i = 0; i < 4; i++) {
      const [x, y] = de[i];
      const [u, v] = para[i];
      a.push([x, y, 1, 0, 0, 0, -x * u, -y * u]); b.push(u);
      a.push([0, 0, 0, x, y, 1, -x * v, -y * v]); b.push(v);
    }
    const n = 8;
    for (let i = 0; i < n; i++) {
      let p = i;
      for (let r = i + 1; r < n; r++) if (Math.abs(a[r][i]) > Math.abs(a[p][i])) p = r;
      if (Math.abs(a[p][i]) < 1e-10) return null;
      [a[i], a[p]] = [a[p], a[i]];
      [b[i], b[p]] = [b[p], b[i]];
      for (let r = 0; r < n; r++) {
        if (r === i) continue;
        const f = a[r][i] / a[i][i];
        if (!f) continue;
        for (let c = i; c < n; c++) a[r][c] -= f * a[i][c];
        b[r] -= f * b[i];
      }
    }
    const k = b.map((v, i) => v / a[i][i]);
    return (x, y) => {
      const d = k[6] * x + k[7] * y + 1;
      return [(k[0] * x + k[1] * y + k[2]) / d, (k[3] * x + k[4] * y + k[5]) / d];
    };
  }

  function amostrar(img, leva, t) {
    const g = [];
    for (let l = 0; l < t; l++) {
      const linha = [];
      for (let c = 0; c < t; c++) {
        let [x, y] = leva(c + 0.5, l + 0.5);
        x = Math.floor(x);
        y = Math.floor(y);
        if (x < -2 || y < -2 || x > img.w + 1 || y > img.h + 1) return null;
        x = Math.min(img.w - 1, Math.max(0, x));
        y = Math.min(img.h - 1, Math.max(0, y));
        linha.push(img.bits[y * img.w + x] === 1);
      }
      g.push(linha);
    }
    return g;
  }

  const transposta = (g) => g.map((linha, l) => linha.map((_v, c) => g[c][l]));

  function doTrio(img, [bl, tl, tr]) {
    const tamanho = (bl.tamanho + tl.tamanho + tr.tamanho) / 3;
    const base = Math.round((distancia(tl, tr) + distancia(tl, bl)) / 2 / tamanho) + 7;
    const tentativas = [];
    [0, -4, 4].forEach((delta) => {
      let t = base + delta;
      switch (t & 3) {
        case 0: t++; break;
        case 2: t--; break;
        case 3: t -= 2; break;
        default: break;
      }
      if (t >= 21 && t <= 17 + 4 * VERSAO_MAXIMA && !tentativas.includes(t)) tentativas.push(t);
    });
    for (const t of tentativas) {
      const versao = (t - 17) / 4;
      const brx = tr.x - tl.x + bl.x;
      const bry = tr.y - tl.y + bl.y;
      const opcoes = [];
      if (versao >= 2) {
        const corr = 1 - 3 / (t - 7);
        const ex = tl.x + corr * (brx - tl.x);
        const ey = tl.y + corr * (bry - tl.y);
        acharAlinhamentos(img, ex, ey, tamanho, 7).slice(0, 3).forEach((p) => opcoes.push([[t - 6.5, t - 6.5], [p.x, p.y]]));
      }
      opcoes.push([[t - 3.5, t - 3.5], [brx, bry]]);
      for (const [canto, img4] of opcoes) {
        const leva = perspectiva([[3.5, 3.5], [t - 3.5, 3.5], canto, [3.5, t - 3.5]],
                                 [[tl.x, tl.y], [tr.x, tr.y], img4, [bl.x, bl.y]]);
        if (!leva) continue;
        const g = amostrar(img, leva, t);
        if (!g) continue;
        const txt = daMatriz(g) || daMatriz(transposta(g));
        if (txt !== null && txt !== undefined) return txt;
      }
    }
    return null;
  }

  // O texto do QR do centro da imagem ({ data (RGBA), width, height }), ou
  // null. Do mais perto do centro ao mais longe; o QR de verdade (o
  // triângulo reto — ERRO_DE_QR) que não deu nesta imagem para tudo: a
  // próxima imagem tenta de novo — o de mais longe é outra etiqueta. Os
  // três cantos de mentira (um pedaço do texto) não seguram a leitura
  const ERRO_DE_QR = 0.25;
  function ler(imagem) {
    const w = imagem.width;
    const h = imagem.height;
    if (w < 21 || h < 21) return null;
    const d = imagem.data;
    const cinza = new Uint8Array(w * h);
    for (let i = 0, j = 0; i < w * h; i++, j += 4) cinza[i] = (d[j] * 77 + d[j + 1] * 150 + d[j + 2] * 29) >> 8;
    const img = { bits: pretoEBranco(cinza, w, h), w, h };
    const cantos = acharCantos(img);
    if (cantos.length < 3) return null;
    for (const q of qrs(cantos, w / 2, h / 2)) {
      for (const trio of q.trios) {
        const txt = doTrio(img, trio);
        if (txt !== null) return txt;
      }
      if (q.erro <= ERRO_DE_QR) return null;
    }
    return null;
  }

  // Das etiquetas que o leitor do navegador achou na imagem (w × h — o
  // BarcodeDetector do Android: cada uma com o lugar), o texto da do
  // centro (o nº 570: a primeira da lista podia ser a vizinha), ou null
  function maisPerto(achados, w, h) {
    let melhor = null;
    let menor = Infinity;
    (achados || []).forEach((a) => {
      if (!a || typeof a.rawValue !== 'string') return;
      const p = a.cornerPoints && a.cornerPoints.length ? a.cornerPoints : null;
      const b = a.boundingBox;
      const x = p ? p.reduce((s, q) => s + q.x, 0) / p.length : b ? b.x + b.width / 2 : w / 2;
      const y = p ? p.reduce((s, q) => s + q.y, 0) / p.length : b ? b.y + b.height / 2 : h / 2;
      const longe = Math.hypot(x - w / 2, y - h / 2);
      if (longe < menor) { menor = longe; melhor = a.rawValue; }
    });
    return melhor;
  }

  // A MIRA (o nº 570): o que cada imagem da câmera leu (o texto ou null) e
  // a hora (ms); devolve o texto quando é para bipar. Bipa a etiqueta lida
  // em DUAS imagens seguidas (até 0,7 s uma da outra: a leitura de
  // passagem — a vizinha num tremido — não conta) e uma vez só enquanto ela
  // fica na frente da câmera (de novo depois de 2,5 s sem ela)
  const CONFIRMA = 700;
  const PARADA = 2500;
  function mira() {
    let candidata = null;
    let vista = 0;
    let ultima = null;
    let quando = 0;
    return {
      ver(txt, agora) {
        if (!txt) return null;
        const confirmada = txt === candidata && agora - vista <= CONFIRMA;
        candidata = txt;
        vista = agora;
        if (!confirmada) return null;
        if (txt === ultima && agora - quando <= PARADA) {
          quando = agora;
          return null;
        }
        ultima = txt;
        quando = agora;
        return txt;
      }
    };
  }

  raiz.IkoQR = { ler, daMatriz, corrigir, maisPerto, mira, _pretoEBranco: pretoEBranco, _qrs: qrs };
})(typeof window !== 'undefined' ? window : globalThis);
