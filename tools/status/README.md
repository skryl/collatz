# Maintaining the research tracker

The [live research tracker](https://skryl.github.io/collatz/) has its [source in this repository](../../docs/). GitHub Pages serves the root of `gh-pages`, a copy of the contents of `main:docs/`. The Pages branch is separate from the proof sources. The published page, fonts, scripts and diagrams are static files. Every research step and plan can be read with JavaScript turned off.

## Refresh the tracker

1. Keep [the plan index](../../plans/README.md) current. Add each new plan to it and publish the plan before beginning that work. Status, results and links come directly from that index.
2. Update [content.py](content.py) with material changes to the argument, independent approaches and known bounds. Keep the main stages aligned with [plan 001](../../plans/001-full-collatz-conjecture.md). Give each item a status and a supporting file. Use `formal/Collatz/Orbit.lean::reaches_iff_shortcut` to link to a specific declaration. Use the full commit ID for a dated result in the updates section. Only advance the audit snapshot after the corresponding `make check-lean` has passed. Record the final declaration and module counts from that run.
3. Check that the goal, current focus, and last review date remain accurate. Edit [the template](index.html.in) for layout or explanatory changes. The page does not infer theorem status or percent completion from repository activity.
4. At the repository root run `make status` followed by `make check-status`. The generator uses Python 3.8 or later and its standard library. Include `docs/index.html` with the source and index changes. The status check also runs under `make check`.
5. For interaction and layout changes, the optional `python3 checks/verify_status_browser.py` uses Playwright and a local Chromium. It serves the generated site on a temporary loopback port. Set `CHROMIUM` to choose a Chromium executable.

[The builder](../build_status.py) checks plan continuity, the presence of each stage and coverage milestone, referenced files, named declarations, internal anchors, local assets and the displayed orbit of 27. It does not establish mathematical correctness. The dates and theorem states are reviewed separately. Check Pages deployment against the published commit when releasing a change.

## Publish a snapshot

After pushing the checked changes to `main`, publish the **contents** of `docs/`. From the repository root, these commands create a single commit with the previous Pages release as its parent and the exact published site files as its tree. They leave the current checkout unchanged. Inspect any unexpected change to the Pages branch before releasing. A normal push will reject a conflicting update.

~~~sh
set -eu
git fetch origin main gh-pages
test "$(git rev-parse HEAD)" = "$(git rev-parse origin/main)"
make check-status
tree=$(git rev-parse HEAD:docs)
previous=$(git rev-parse origin/gh-pages)
git diff --stat "$previous" "$tree"
~~~

When the changes match the intended release, use those values in the same shell.

~~~sh
release=$(git commit-tree "$tree" -p "$previous" -m "Publish Collatz research tracker from $(git rev-parse HEAD)")
git push origin "$release:refs/heads/gh-pages"
~~~

Wait for GitHub's Pages deployment to report success for that revision. Check [the public page](https://skryl.github.io/collatz/) and compare the served content with `docs/index.html`. A cached response can briefly show the previous release.

## Evidence standards

* **Lean verified** applies to the precise linked result and any hypotheses in its statement. The [audit](../../formal/Audit.lean) checks dependencies. Conditional implications do not discharge their hypotheses.
* **Paper proof** links to a mathematical argument in the collection. It can depend on external theorems or work pending formalization.
* **Finite check** reports bounded evidence. **In progress**, **open** and **pending** identify ongoing work, mathematical gaps and outstanding verification, respectively.
* **Conditional** marks a conclusion whose needed input is still open. The project ends only when the unconditional ordinary conjecture and all mathematical dependencies have passed the checks in [plan 001](../../plans/001-full-collatz-conjecture.md).

## Fonts

The Latin variable weight fonts [Inter](https://github.com/rsms/inter) and [Newsreader](https://github.com/productiontype/Newsreader) come from the Fontsource Variable packages at version 5.2.5. Their original SIL Open Font License texts are included with the [font files](../../docs/fonts/).
