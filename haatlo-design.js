/* Presentation-only enhancement. Checkout, API, state and authentication stay in the original application. */
(() => {
  'use strict';
  const byId = id => document.getElementById(id);
  const downloadBanner = byId('appDownloadBanner');
  const accountPanel = byId('bazaarTabProfilePanel');
  if (downloadBanner && accountPanel) accountPanel.prepend(downloadBanner);
  const more = byId('hlMore');
  const actions = byId('hlHeaderActions');
  function closeActions() { actions?.classList.remove('hl-open'); more?.setAttribute('aria-expanded', 'false'); }
  more?.addEventListener('click', () => {
    const open = actions.classList.toggle('hl-open');
    more.setAttribute('aria-expanded', String(open));
  });
  // Auto-close overflow popover when any action button inside #hlHeaderActions is tapped
  actions?.addEventListener('click', event => {
    if (event.target && event.target.closest('button')) {
      setTimeout(closeActions, 60);
    }
  });
  document.addEventListener('click', event => {
    if (!actions?.contains(event.target) && !more?.contains(event.target)) closeActions();
  });
  document.addEventListener('keydown', event => {
    if (event.key === 'Escape' && actions?.classList.contains('hl-open')) { closeActions(); more.focus(); }
  });
  byId('hlAccount')?.addEventListener('click', () => {
    closeActions();
    document.querySelector('#customerBottomNav [data-bnav="profile"]')?.click();
    window.scrollTo({top:0, behavior:matchMedia('(prefers-reduced-motion: reduce)').matches ? 'instant' : 'smooth'});
  });
  byId('hlCartNav')?.addEventListener('click', () => byId('headerCartBtn')?.click());
  const badge = byId('headerCartBadge');
  const langLabel = byId('langToggleLabel');

  function isEnglishActive() {
    try {
      const saved = localStorage.getItem('gr_lang');
      if (saved === 'en') return true;
      if (saved === 'hi') return false;
    } catch {}
    return (langLabel?.textContent || '').trim().toUpperCase() === 'हिंदी';
  }

  function syncCartAndLang() {
    const text = (badge?.textContent || '0').trim();
    const en = isEnglishActive();
    document.body.classList.toggle('hl-has-cart', text !== '0');
    const cartNav = byId('hlCartNav');
    if (cartNav) {
      const lblSpan = cartNav.querySelector('span:not(#hlCartCount)');
      if (lblSpan) lblSpan.textContent = en ? 'Cart' : 'टोकरी';
      cartNav.setAttribute('aria-label', en ? `Open cart, ${text} items` : `टोकरी खोलें, ${text} सामान`);
    }
    if (byId('hlCartCount')) byId('hlCartCount').textContent = text === '0' ? '' : text;
    if (more) more.setAttribute('aria-label', en ? 'Language, theme & quick tools' : 'भाषा, थीम और सुविधाएँ');
    const accBtn = byId('hlAccount');
    if (accBtn) accBtn.setAttribute('aria-label', en ? 'My Account & Orders' : 'मेरा खाता और ऑर्डर');
    const search = byId('customerMenuSearch');
    if (search) search.setAttribute('aria-label', en ? 'Search items or shops' : 'सामान या दुकान खोजें');
  }
  if (badge) new MutationObserver(syncCartAndLang).observe(badge, {childList:true,characterData:true,subtree:true});
  if (langLabel) new MutationObserver(syncCartAndLang).observe(langLabel, {childList:true,characterData:true,subtree:true});
  byId('langToggleBtn')?.addEventListener('click', () => setTimeout(syncCartAndLang, 30));
  syncCartAndLang();
  const paths = {
    home: '<path d="m3 10 9-7 9 7v10a1 1 0 0 1-1 1h-5v-7H9v7H4a1 1 0 0 1-1-1z"/>',
    categories: '<rect x="3" y="3" width="7" height="7" rx="2"/><rect x="14" y="3" width="7" height="7" rx="2"/><rect x="3" y="14" width="7" height="7" rx="2"/><rect x="14" y="14" width="7" height="7" rx="2"/>',
    shops: '<path d="M4 10v11h16V10M3 10l2-7h14l2 7M3 10a3 3 0 0 0 6 0 3 3 0 0 0 6 0 3 3 0 0 0 6 0M9 21v-7h6v7"/>'
  };
  Object.entries(paths).forEach(([tab,path]) => {
    const slot=document.querySelector(`#customerBottomNav [data-bnav="${tab}"] > span:first-child`);
    if(slot) slot.innerHTML=`<svg width="21" height="21" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">${path}</svg>`;
  });
  const logo = byId('shopLogoBtn');
  if(logo) logo.innerHTML='<svg width="25" height="25" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" aria-hidden="true"><path d="M5 7h14l1 14H4L5 7Z" stroke-linejoin="round"/><path d="M8 8V6a4 4 0 0 1 8 0v2" stroke-linecap="round"/></svg>';
})();
