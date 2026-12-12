#!/usr/bin/env python3
"""Build the research tracker for GitHub Pages using only Python's standard library."""

import argparse
import datetime
import hashlib
import html
from html.parser import HTMLParser
from pathlib import Path
import re
import sys
from urllib.parse import quote, urlsplit

from status.content import AUDIT, STATES, STEPS, TRACKS, UPDATED, UPDATES

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
REPO = "https://github.com/skryl/collatz"
LINK = re.compile(r"\[([^]]+)\]\(([^)]+)\)")
ESC = html.escape


def require(condition, message):
    if not condition:
        raise ValueError(message)


def date_label(value):
    return datetime.date.fromisoformat(value).strftime("%d %b %Y").lstrip("0")


def source(ref, revision="main"):
    """Resolve local paths and give named declarations exact GitHub line links."""
    raw, _, declaration = ref.partition("::")
    path, _, fragment = raw.partition("#")
    file = (ROOT / path).resolve()
    require((file == ROOT or ROOT in file.parents) and file.exists(), f"Missing evidence {ref}")
    if declaration:
        lines = file.read_text().splitlines()
        search = re.compile(r"\b(theorem|lemma|def)\s+" + re.escape(declaration) + r"\b")
        matches = [i for i, s in enumerate(lines, 1) if search.search(s)]
        require(len(matches) == 1, f"Missing or ambiguous declaration {ref}")
        fragment = f"L{matches[0]}"
    path = quote(file.relative_to(ROOT).as_posix())
    kind = "tree" if file.is_dir() else "blob"
    return f"{REPO}/{kind}/{revision}/{path}" + (f"#{fragment}" if fragment else "")


def icon(name):
    return f'<svg aria-hidden="true" class="icon"><use href="#i-{name}"/></svg>'


def badge(state):
    glyph = {"lean": "check", "paper": "paper", "conditional": "link",
             "pending": "clock", "active": "activity", "open": "open", "test": "grid"}
    return f'<span class="badge {state}">{icon(glyph[state])}{ESC(STATES[state])}</span>'


def inline(text, resolve=False):
    """The plan index uses inline links and short formulas only."""
    text = text.replace(r"$k\log k$", "k log k").replace(r"$(\log x)^\zeta$", "(log x)ᶻ")
    text = text.replace(r"$\zeta<1/14$", "z < 1/14")
    parts, start = [], 0
    for match in LINK.finditer(text):
        parts.append(ESC(text[start:match.start()]))
        name, target = match.groups()
        link = source("plans/" + target if resolve else target)
        parts.append(f'<a href="{ESC(link)}">{ESC(name)}</a>')
        start = match.end()
    parts.append(ESC(text[start:]))
    return "".join(parts)


def plan_rows():
    result = []
    for line in (ROOT / "plans/README.md").read_text().splitlines():
        if not re.match(r"\| \[\d{3} ", line):
            continue
        name, date, objective, status, references = (s.strip() for s in line.strip("|").split("|"))
        title, file = LINK.fullmatch(name).groups()
        number, label = title.split(" · ", 1)
        require(file.startswith(number + "-") and status and objective, "Bad plan " + number)
        require(int(number) == len(result) + 1, "Out of order or missing plan " + number)
        result.append((number, label, file, date, objective, status, references))
    require({r[2] for r in result} == {p.name for p in (ROOT / "plans").glob("[0-9][0-9][0-9]-*.md")},
            "The plan index and archive disagree")
    return result


def plan(row):
    number, title, file, date, objective, status, refs = row
    return f'''<details class="plan" id="plan-{number}">
<summary><span class="number">{number}</span><span>{ESC(title)}</span>
<time datetime="{date}">{date_label(date)}</time>{icon("down")}</summary>
<div class="plan-body"><p>{inline(objective, True)}</p>
<p><strong>Status</strong> {inline(status, True)}</p>
<a class="read-plan" href="{source('plans/' + file)}">Read plan {number} {icon("arrow")}</a>
<div class="refs">{inline(refs, True)}</div></div></details>'''


def math_text(value):
    """Escape text before typesetting the simple powers in editorial copy."""
    return re.sub(r"\^\{([^{}]+)\}", r"<sup>\1</sup>", ESC(value))


def task(row):
    state, title, ref = row
    return f'''<li>{badge(state)}<a href="{source(ref)}">{math_text(title)} {icon("external")}</a></li>'''


def phase(row, index, route=False):
    key, *rest = row
    if route:
        state = "active"
        title, text, items = rest
    else:
        state, title, text, items = rest
    require(items, f"Empty step {key}")
    num = "ABCD"[index] if route else f"{index+1:02}"
    status = "" if route else badge(state)
    return f'''<details class="{'route' if route else 'step'} {state}-row" id="{key}">
<summary><span class="marker">{num}</span><span class="heading">{ESC(title)}</span>
{status}<span class="brief">{ESC(text)}</span>{icon("down")}</summary>
<ul class="tasks">{''.join(task(item) for item in items)}</ul></details>'''


def update(row):
    date, state, sha, title, desc, ref = row
    require(re.fullmatch("[0-9a-f]{40}", sha), f"Bad revision {sha}")
    return f'''<article class="update" data-kind="{state}">
<div class="update-meta">{badge(state)}<time datetime="{date}">{date_label(date)}</time></div>
<div><h3><a href="{source(ref, sha)}">{ESC(title)} {icon('external')}</a></h3>
<p>{math_text(desc)}</p></div>
<a class="commit" href="{REPO}/commit/{sha}" aria-label="Commit {sha}">{icon('commit')}{sha[:7]}</a>
</article>'''


def orbit(start):
    values = [start]
    while values[-1] != 1:
        n = values[-1]
        values.append(n // 2 if n % 2 == 0 else 3 * n + 1)
        require(len(values) < 2000, f"Orbit over display limit at {start}")
    return values


def fig(start):
    """An ordinary orbit, recomputed for every build. No shortcut steps."""
    a = orbit(start)
    n, peak = len(a) - 1, max(a)
    # The plotting region ends before the labels. Use a linear vertical scale.
    pts = [(9 + 464 * i / n, 150 - 127 * v / peak) for i, v in enumerate(a)]
    x, y = pts[a.index(peak)]
    line = " ".join(f"{u:.2f},{v:.2f}" for u, v in pts)
    grid = "".join(f'<path d="M9 {y}H473"/>' for y in (23, 65, 108, 150))
    grid += "".join(f'<path d="M{x} 23V150"/>' for x in range(9, 474, 58))
    anchor = "end" if x > 383 else "start"
    offset = -8 if anchor == "end" else 8
    return f'''<figure data-seed="{start}" data-series="{','.join(map(str, a))}"{'' if start == 27 else ' hidden'}>
<svg class="orbit-chart" viewBox="0 0 482 179" role="img"
aria-label="The ordinary Collatz orbit of {start} reaches 1 after {n} steps and peaks at {peak:,} on step {a.index(peak)}.">
<defs><linearGradient id="fade-{start}" x2="0" y2="1">
<stop stop-color="#4166fb" stop-opacity=".26"/><stop offset="1" stop-color="#4166fb" stop-opacity=".035"/>
</linearGradient></defs>
<g class="plot-grid">{grid}</g>
<polygon fill="url(#fade-{start})" points="9,150 {line} 473,150"/>
<polyline class="trace" points="{line}"/>
<circle class="peak" cx="{x:.2f}" cy="{y:.2f}" r="4.6"/>
<text x="{x+offset:.2f}" y="16" text-anchor="{anchor}" class="peak-value">{peak:,}</text>
<circle cx="473" cy="150" r="3.5" fill="currentColor"/>
<text x="9" y="172">0</text><text x="241" y="172" text-anchor="middle">Step</text>
<text x="473" y="172" text-anchor="end">{n}</text>
<g class="probe" visibility="hidden"><path d="M0 22V150"/><circle r="4.5"/></g>
</svg>
<figcaption><span>Reaches <b>1</b> in <b>{n}</b> steps</span><span>Peak <b>{peak:,}</b></span></figcaption>
</figure>'''


class Validate(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids, self.targets = set(), set()
        self.link_count = 0

    def handle_starttag(self, tag, attrs):
        attr = dict(attrs)
        if "id" in attr:
            require(attr["id"] not in self.ids, f'Duplicate id {attr["id"]}')
            self.ids.add(attr["id"])
        url = attr.get("href") or attr.get("src")
        if url:
            self.link_count += 1
            if url.startswith("#"):
                self.targets.add(url[1:])
            elif not url.startswith("https://"):
                require((DOCS / urlsplit(url).path).is_file(), "Broken asset " + url)


def render():
    plans = plan_rows()
    keys = [s[0] for s in STEPS]
    require(keys == ["density", "transfer", "coverage", "conclusion", "verification"],
            "The full program requires four proof steps and final verification")
    require([s[0] for s in TRACKS] == ["windows", "descent", "branches", "rigidity"],
            "Missing research route")
    require(all(d[0] <= UPDATED for d in UPDATES), "Refresh the last research date")
    require([s[1] for s in STEPS] == ["lean", "lean", "open", "conditional", "pending"],
            "When proof status changes, review the goal, details and acceptance criteria")
    require(all(any(tag in r[1] for r in STEPS[2][-1]) for tag in
                ["3A", "3B"] + [f"3C.{i}" for i in range(1, 6)]),
            "Include every coverage milestone in the full program")
    require(orbit(27)[77] == 9232 and len(orbit(27)) == 112, "Incorrect example")
    revision, decls, modules = AUDIT
    fields = dict(
        updated=date_label(max(UPDATED, max(r[3] for r in plans))),
        revision=revision, short=revision[:7], declarations=f"{decls:,}", modules=f"{modules:,}",
        count=len(plans), plans="\n".join(plan(r) for r in reversed(plans)),
        steps="\n".join(phase(row, i) for i, row in enumerate(STEPS)),
        tracks="\n".join(phase(row, i, True) for i, row in enumerate(TRACKS)),
        updates="\n".join(update(r) for r in UPDATES),
        orbits="\n".join(fig(n) for n in (27, 97, 871, 6171)),
        repo=REPO, lean=(ROOT / "lean-toolchain").read_text().strip().split(":")[-1].lstrip("v"),
    )
    for name in ("style.css", "tracker.js", "mark.svg"):
        fields[name] = name + "?v=" + hashlib.sha256((DOCS / name).read_bytes()).hexdigest()[:10]
    template = (ROOT / "tools/status/index.html.in").read_text()
    page = re.sub(r"@@([^@]+)@@", lambda m: source(m[1][4:]) if m[1].startswith("ref:")
                  else str(fields[m[1]]), template)
    validator = Validate()
    validator.feed(page)
    validator.close()
    require(validator.targets <= validator.ids, f"Missing targets {validator.targets - validator.ids}")
    require("@@" not in page, "Unresolved template")
    print(f"{len(STEPS)} stages, {sum(len(s[-1]) for s in STEPS + TRACKS)} detailed items, "
          f"{len(plans)} plans, {validator.link_count} links and asset references")
    return page


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail when docs/index.html is stale")
    args = parser.parse_args()
    target = DOCS / "index.html"
    data = render()
    if args.check:
        if not target.is_file() or target.read_text() != data:
            sys.exit("The status page is stale. Run make status.")
    else:
        target.write_text(data)
