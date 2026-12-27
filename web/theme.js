// Resolve the colour scheme before styles load. Keep this preference local to DeepSleep.
(() => {
  const key = 'deepsleep-theme';
  const root = document.documentElement;
  const system = matchMedia('(prefers-color-scheme: dark)');
  let preference = 'system';
  let picker;

  function apply(value) {
    preference = value === 'light' || value === 'dark' ? value : 'system';
    const theme = preference === 'system' ? (system.matches ? 'dark' : 'light') : preference;
    if (picker) picker.querySelector('input[value="'+preference+'"]').checked = true;
    if (root.dataset.theme !== theme) {
      root.dataset.theme = theme;
      window.dispatchEvent(new Event('deepsleepthemechange'));
    }
  }

  function choose(value) {
    apply(value);
    try { localStorage.setItem(key, preference); } catch { /* Storage may be disabled. */ }
  }

  function restore() {
    try { apply(localStorage.getItem(key)); } catch { apply(preference); }
  }

  restore();
  // Browsers may give the two offline HTML files separate storage areas.
  if (location.protocol === 'file:') {
    const url = new URL(location.href);
    if (url.searchParams.has('theme')) {
      choose(url.searchParams.get('theme'));
      url.searchParams.delete('theme');
      try { history.replaceState(null, '', url); } catch { /* Restricted local URL. */ }
    }
  }
  system.addEventListener('change', () => apply(preference));
  window.addEventListener('storage', event => {
    if (event.key === key || event.key === null) restore();
  });
  window.addEventListener('pageshow', event => {
    if (event.persisted) restore();
  });

  document.addEventListener('DOMContentLoaded', () => {
    picker = document.getElementById('theme-picker');
    apply(preference);
    picker.hidden = false;
    picker.addEventListener('change', event => choose(event.target.value));
    if (location.protocol === 'file:') {
      const link = document.querySelector('.lang');
      link.addEventListener('click', () => {
        const url = new URL(link.href);
        url.searchParams.set('theme', preference);
        link.href = url;
      });
    }
  });
})();
