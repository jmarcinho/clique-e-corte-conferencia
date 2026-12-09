// A conferência de peças sem internet (o fundo do caminhão, a obra sem sinal)
const COFRE = 'conferencia-0.511.0';
const ARQUIVOS = ['./', 'index.html', 'conferencia_qr.js', 'manifest.webmanifest', 'icone.svg'];
self.addEventListener('install', (e) => {
  e.waitUntil(caches.open(COFRE).then((c) => c.addAll(ARQUIVOS)));
  self.skipWaiting();
});
self.addEventListener('activate', (e) => {
  e.waitUntil(caches.keys().then((ks) => Promise.all(ks.filter((k) => k !== COFRE).map((k) => caches.delete(k)))));
  self.clients.claim();
});
self.addEventListener('fetch', (e) => {
  if (e.request.method !== 'GET' || new URL(e.request.url).origin !== location.origin) return;
  e.respondWith(fetch(e.request).then((r) => {
    const copia = r.clone();
    caches.open(COFRE).then((c) => c.put(e.request, copia));
    return r;
  }).catch(() => caches.match(e.request, { ignoreSearch: true }).then((r) => r || caches.match('index.html'))));
});
