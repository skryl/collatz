(() => {
  'use strict';
  const one = selector => document.querySelector(selector);
  const all = selector => Array.from(document.querySelectorAll(selector));

  // The full proof map and all plans remain readable without this file.
  const menu = one('.menu');
  const header = one('header');
  const links = all('nav a');
  document.documentElement.classList.add('enhanced');
  menu.hidden = false;

  function showMenu(visible) {
    header.classList.toggle('with-menu', visible);
    menu.setAttribute('aria-expanded', String(visible));
  }
  menu.addEventListener('click', () => showMenu(!header.classList.contains('with-menu')));
  document.addEventListener('keydown', event => {
    if (event.key === 'Escape' && header.classList.contains('with-menu')) {
      showMenu(false);
      menu.focus();
    }
  });
  document.addEventListener('click', event => {
    if (!menu.contains(event.target)) showMenu(false);
  });

  const sections = links.map(a => one(a.hash));
  function setActive() {
    let current = 0;
    const atEnd = window.innerHeight + window.scrollY >= document.documentElement.scrollHeight - 2;
    sections.forEach((section, i) => {
      if (atEnd || section.getBoundingClientRect().top <= header.offsetHeight + 70) current = i;
    });
    links.forEach((link, i) => {
      if (i === current) link.setAttribute('aria-current', 'location');
      else link.removeAttribute('aria-current');
    });
  }
  let queued = false;
  function scheduleActive() {
    if (queued) return;
    queued = true;
    requestAnimationFrame(() => { setActive(); queued = false; });
  }
  window.addEventListener('scroll', scheduleActive, {passive: true});
  window.addEventListener('resize', scheduleActive);
  window.addEventListener('load', scheduleActive);

  // All four plots are baked from integer arithmetic in tools/build_status.py.
  const seed = one('#seed');
  const tip = one('.chart-tip');
  const graphs = all('#examples figure');
  seed.disabled = false;
  function clearProbe() {
    tip.hidden = true;
    graphs.forEach(fig => fig.querySelector('.probe').setAttribute('visibility', 'hidden'));
  }
  function selectOrbit() {
    clearProbe();
    graphs.forEach(fig => { fig.hidden = fig.dataset.seed !== seed.value; });
  }
  seed.addEventListener('change', selectOrbit);
  selectOrbit();

  graphs.forEach(fig => {
    const chart = fig.querySelector('svg');
    const group = chart.querySelector('.probe');
    const dot = group.querySelector('circle');
    const values = fig.dataset.series.split(',').map(Number);
    const points = chart.querySelector('.trace').points;
    function inspect(event) {
      // Convert the pointer to SVG space, independent of CSS scale and device.
      const transform = chart.getScreenCTM();
      if (!transform) return;
      const pointer = new DOMPoint(event.clientX, event.clientY).matrixTransform(transform.inverse());
      const x0 = points.getItem(0).x;
      const span = points.getItem(points.length - 1).x - x0;
      const fraction = Math.max(0, Math.min(1, (pointer.x - x0) / span));
      const i = Math.round(fraction * (values.length - 1));
      const point = points.getItem(i);
      group.setAttribute('transform', 'translate(' + point.x + ' 0)');
      group.setAttribute('visibility', 'visible');
      dot.setAttribute('cy', point.y);
      const screen = point.matrixTransform(transform);
      const bounds = tip.parentElement.getBoundingClientRect();
      tip.textContent = 'Step ' + i + ' · ' + values[i].toLocaleString('en-US');
      tip.hidden = false;
      const left = Math.max(5, Math.min(bounds.width - tip.offsetWidth - 7,
        screen.x - bounds.left - tip.offsetWidth / 2));
      tip.style.left = left + 'px';
      tip.style.top = (screen.y - bounds.top - tip.offsetHeight - 12) + 'px';
    }
    chart.addEventListener('pointermove', inspect);
    chart.addEventListener('pointerdown', inspect);
    chart.addEventListener('pointerleave', clearProbe);
    chart.addEventListener('pointercancel', clearProbe);
  });

  const steps = all('.step');
  const toggleSteps = one('#toggle-steps');
  toggleSteps.hidden = false;
  function syncSteps() {
    toggleSteps.textContent = steps.every(d => d.open) ? 'Collapse all' : 'Expand all';
    scheduleActive();
  }
  toggleSteps.addEventListener('click', () => {
    const expand = !steps.every(d => d.open);
    steps.forEach(d => { d.open = expand; });
    syncSteps();
  });
  steps.forEach(d => d.addEventListener('toggle', syncSteps));
  syncSteps();

  one('.filters').hidden = false;
  const filters = all('.filters button');
  const updates = all('.update');
  filters.forEach(filter => {
    filter.addEventListener('click', () => {
      filters.forEach(el => el.setAttribute('aria-pressed', String(el === filter)));
      const category = filter.dataset.filter;
      updates.forEach(el => { el.hidden = category !== 'all' && el.dataset.kind !== category; });
      scheduleActive();
    });
  });

  const plans = all('.plan');
  const search = one('#plan-filter');
  const result = one('#matches');
  const more = one('.more');
  const initial = more.textContent;
  const terms = plans.map(p => p.textContent.toLowerCase().replace(/\s+/g, ' '));
  let showAll = false;
  one('.search').hidden = false;
  function filterPlans() {
    const query = search.value.toLowerCase().trim();
    const words = query.split(/\s+/);
    let count = 0;
    plans.forEach((p, i) => {
      const hit = words.every(word => terms[i].includes(word));
      if (hit) count++;
      p.hidden = !hit || (!query && !showAll && i >= 5);
    });
    more.hidden = !!query || plans.length <= 5;
    more.textContent = showAll ? 'Show recent plans' : initial;
    result.hidden = !query;
    result.textContent = count === 0 ? 'No plans match your search.' :
      count + (count === 1 ? ' plan matches' : ' plans match');
    scheduleActive();
  }
  search.addEventListener('input', filterPlans);
  more.addEventListener('click', () => {
    showAll = !showAll;
    filterPlans();
    if (!showAll) one('#plans').scrollIntoView();
  });
  filterPlans();

  // A link to a specific step or plan opens it, including older hidden plans.
  function revealTarget() {
    const target = document.getElementById(location.hash.slice(1));
    if (target && target.matches('details')) {
      if (target.classList.contains('plan')) {
        search.value = '';
        showAll = true;
        filterPlans();
      }
      target.open = true;
      requestAnimationFrame(() => target.scrollIntoView());
    }
    scheduleActive();
  }
  window.addEventListener('hashchange', revealTarget);
  revealTarget();
})();
