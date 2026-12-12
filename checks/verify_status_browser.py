#!/usr/bin/env python3
"""Optional offline checks for the GitHub Pages tracker. Needs Playwright and Chromium."""

from contextlib import contextmanager
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import os
from pathlib import Path
import shutil
from threading import Thread

from playwright.sync_api import sync_playwright, expect


ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
PLAN_COUNT = len(list((ROOT / "plans").glob("[0-9][0-9][0-9]-*.md")))


class Handler(SimpleHTTPRequestHandler):
    def log_message(self, *_):
        pass


@contextmanager
def local_page():
    with ThreadingHTTPServer(("127.0.0.1", 0), partial(Handler, directory=str(DOCS))) as srv:
        worker = Thread(target=srv.serve_forever, daemon=True)
        worker.start()
        try:
            yield f"http://127.0.0.1:{srv.server_port}/"
        finally:
            srv.shutdown()
            worker.join()


def assert_layout(page, width):
    page.set_viewport_size({"width": width, "height": 840})
    page.evaluate("document.fonts.ready")
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth"), width
    assert page.evaluate("""() => [...document.querySelectorAll('summary, .tasks, .plan-body, .intro, .orbit, .focus')]
       .filter(e => e.clientWidth).every(e => e.scrollWidth <= e.clientWidth + 1)"""), width


def check(browser, url):
    errors = []
    page = browser.new_page(reduced_motion="reduce")
    page.on("pageerror", lambda error: errors.append(str(error)))
    page.on("response", lambda r: errors.append(r.url) if r.status >= 400 else None)
    page.goto(url)
    page.set_default_timeout(4000)
    page.evaluate("document.fonts.ready")
    assert page.evaluate("document.fonts.check('16px Inter') && document.fonts.check('30px Newsreader')")
    expect(page.locator(".step")).to_have_count(5)
    expect(page.locator(".route")).to_have_count(4)
    expect(page.locator(".plan")).to_have_count(PLAN_COUNT)
    expect(page.locator(".plan:visible")).to_have_count(5)
    # Use a real pointer and check the endpoint, not just presence of a chart.
    for seed in (27, 97, 871, 6171):
        page.select_option("#seed", str(seed))
        plot = page.locator(".orbit-chart:visible")
        expect(plot).to_have_count(1)
        figure = page.locator("figure:visible")
        expect(figure).to_have_attribute("data-seed", str(seed))
        n, steps, peak = seed, 0, seed
        while n != 1:
            n = n // 2 if n % 2 == 0 else 3 * n + 1
            peak = max(peak, n)
            steps += 1
        expect(figure.locator("figcaption")).to_contain_text(f"{steps} steps")
        expect(figure.locator("figcaption")).to_contain_text(f"Peak {peak:,}")
        rect = plot.bounding_box()
        page.mouse.move(rect["x"] + rect["width"] - 2, rect["y"] + 40)
        expect(page.locator(".chart-tip")).to_have_text(f"Step {steps} · 1")
        page.mouse.move(2, 2)
        expect(page.locator(".chart-tip")).to_be_hidden()
    page.click("#toggle-steps")
    expect(page.locator(".step[open]")).to_have_count(5)
    page.click("#toggle-steps")
    expect(page.locator(".step[open]")).to_have_count(0)
    for kind in ("lean", "paper", "all"):
        page.click(f'[data-filter="{kind}"]')
        expect(page.locator(".update:visible").first).to_be_visible()
        if kind != "all":
            expect(page.locator(f'.update:visible:not([data-kind="{kind}"])')).to_have_count(0)
    page.click(".more")
    expect(page.locator(".plan:visible")).to_have_count(PLAN_COUNT)
    page.click(".more")
    page.fill("#plan-filter", "001 universal")
    expect(page.locator(".plan:visible")).to_have_count(1)
    expect(page.locator("#plan-001")).to_be_visible()
    page.fill("#plan-filter", "no-such-plan-xyz")
    expect(page.locator("#matches")).to_have_text("No plans match your search.")
    page.goto(url + "#plan-001")
    expect(page.locator("#plan-001[open]")).to_be_visible()
    page.goto(url + "#coverage")
    expect(page.locator("#coverage[open]")).to_be_visible()
    page.eval_on_selector_all("details", "list => list.forEach(el => el.open = true)")
    for width in (1440, 1024, 912, 800, 768, 640, 541, 430, 390, 360, 320):
        assert_layout(page, width)
    page.click(".menu")
    expect(page.locator("nav")).to_be_visible()
    page.keyboard.press("Escape")
    expect(page.locator("nav")).to_be_hidden()
    for section in ("overview", "roadmap", "routes", "updates", "plans"):
        page.click(".menu")
        page.click(f'nav a[href="#{section}"]')
        expect(page.locator("nav")).to_be_hidden()
        expect(page.locator(f"#{section}")).to_be_in_viewport()
        expect(page.locator("nav [aria-current]")).to_have_attribute("href", "#" + section)
    assert not errors, errors
    page.close()

    simple = browser.new_page(java_script_enabled=False, reduced_motion="reduce")
    simple.goto(url)
    expect(simple.locator(".plan:visible")).to_have_count(PLAN_COUNT)
    expect(simple.locator("figure:visible")).to_have_count(1)
    expect(simple.locator(".menu")).to_be_hidden()
    simple.click("#coverage summary")
    expect(simple.locator("#coverage .tasks")).to_be_visible()
    expect(simple.locator("nav")).to_be_visible()
    for width in (1280, 390, 320):
        assert_layout(simple, width)
    simple.close()


if __name__ == "__main__":
    with local_page() as root, sync_playwright() as pw:
        chromium = os.environ.get("CHROMIUM") or shutil.which("chromium")
        browser = pw.chromium.launch(executable_path=chromium)
        try:
            check(browser, root)
        finally:
            browser.close()
    print(f"Verified tracker across 11 viewport widths, {PLAN_COUNT} plans and 4 orbits, including a no-script visit.")
