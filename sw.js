/* ============================================================================
 * GAON RASOI — LOCK-SCREEN WEB PUSH & PWA SERVICE WORKER (sw.js v3)
 * Receives encrypted RFC 8291 VAPID pushes even when phone is locked & Chrome closed!
 * Uses unique per-event notification tags + aggressive vibrate + silent:false so Android
 * Chrome ALWAYS plays full system notification ringtone & forwards Hindi MP3 voice!
 * ============================================================================ */

const SW_VERSION = 'gaonrasoi-sw-v3';
const CACHE_NAME = "gaonrasoi-v2";

self.addEventListener('install', (event) => {
  self.skipWaiting();
});

self.addEventListener('activate', (event) => {
  event.waitUntil(self.clients.claim());
});

const ICON_SVG_DATA_URI =
  "data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 192 192'%3E%3Crect width='192' height='192' rx='44' fill='%23ea580c'/%3E%3Ccircle cx='96' cy='96' r='68' fill='%23fff7ed'/%3E%3Ctext x='50%25' y='56%25' dominant-baseline='middle' text-anchor='middle' font-size='88'%3E%F0%9F%8D%9B%3C/text%3E%3C/svg%3E";

self.addEventListener('push', (event) => {
  let payload = {
    type: 'GENERAL',
    title: '🍛 गाँव रसोई अपडेट',
    body: 'आपके लिए एक नया अपडेट आया है — खोलकर देखें!',
    url: './',
    tag: '',
    requireInteraction: false,
    amount: 0,
    orderNumber: '',
    voiceTextHi: '',
    vibrate: [500, 150, 500],
  };

  if (event.data) {
    try {
      const parsed = event.data.json();
      if (parsed && typeof parsed === 'object') {
        payload = { ...payload, ...parsed };
      }
    } catch {
      try {
        payload.body = event.data.text() || payload.body;
      } catch {}
    }
  }

  const isUrgentAlarm =
    payload.type === 'NEW_ORDER' ||
    payload.type === 'RIDER_ORDER' ||
    payload.type === 'DELIVERY_ALERT';

  const actions =
    payload.type === 'NEW_ORDER'
      ? [{ action: 'accept_now', title: '👨‍🍳 अभी खोलकर स्वीकार करें' }]
      : payload.type === 'RIDER_ORDER'
      ? [{ action: 'deliver_now', title: '🛵 अभी खोलकर डिलीवरी देखें' }]
      : [];

  // Unique tag for urgent order alarms prevents Android Chrome's notification-coalescing cooldown from muting sound!
  const uniqueTag = isUrgentAlarm
    ? `${payload.tag || payload.type}-${Date.now()}`
    : payload.tag || `gr-${Date.now()}`;

  const notifOptions = {
    body: payload.body,
    icon: ICON_SVG_DATA_URI,
    badge: ICON_SVG_DATA_URI,
    tag: uniqueTag,
    silent: false,
    renotify: true,
    timestamp: Date.now(),
    requireInteraction: Boolean(payload.requireInteraction || isUrgentAlarm),
    vibrate: isUrgentAlarm
      ? [900, 160, 900, 160, 1100, 180, 1300, 180, 1300]
      : Array.isArray(payload.vibrate)
      ? payload.vibrate
      : [400, 120, 400],
    actions,
    data: {
      url: payload.url || './',
      type: payload.type || 'GENERAL',
      amount: Number(payload.amount || 0),
      orderNumber: payload.orderNumber || '',
      voiceTextHi: payload.voiceTextHi || '',
      couponCode: payload.couponCode || '',
    },
  };

  event.waitUntil(
    Promise.all([
      self.registration.showNotification(payload.title || '🍛 गाँव रसोई', notifOptions),
      self.clients
        .matchAll({ type: 'window', includeUncontrolled: true })
        .then((clientList) => {
          for (const client of clientList) {
            try {
              client.postMessage({ __grPushEvent: true, payload });
            } catch {}
          }
        })
        .catch(() => {}),
    ])
  );
});

self.addEventListener('notificationclick', (event) => {
  event.notification.close();
  const data = (event.notification && event.notification.data) || {};
  let relUrl = data.url || './';
  if (data.amount && (data.type === 'NEW_ORDER' || data.type === 'RIDER_ORDER')) {
    const sep = relUrl.includes('?') ? '&' : '?';
    relUrl = `${relUrl}${sep}voiceAmt=${encodeURIComponent(data.amount)}&voiceRole=${encodeURIComponent(data.type)}`;
  }
  const targetUrl = new URL(relUrl, self.location.origin).href;

  event.waitUntil(
    self.clients.matchAll({ type: 'window', includeUncontrolled: true }).then((windowClients) => {
      for (const client of windowClients) {
        if (client.url && client.url.startsWith(self.location.origin) && 'focus' in client) {
          try {
            client.postMessage({ __grNotificationClicked: true, data });
          } catch {}
          return client.focus();
        }
      }
      if (self.clients.openWindow) {
        return self.clients.openWindow(targetUrl);
      }
      return null;
    })
  );
});
