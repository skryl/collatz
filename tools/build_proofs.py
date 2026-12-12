#!/usr/bin/env python3
"""Build both Collatz reports with Pandoc, XeLaTeX and PyMuPDF.

From the repository root run: python3 tools/build_proofs.py
All intermediate papers are built in a temporary directory.
"""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import shutil
import subprocess
from tempfile import TemporaryDirectory
from urllib.parse import quote, unquote, urlsplit

try:
    import pymupdf as pdf
except ImportError:
    raise SystemExit("Install PyMuPDF with python3 -m pip install 'PyMuPDF>=1.24.3'")

ROOT = Path(__file__).resolve().parents[1]
NOTES = ROOT / "notes"
BLOB = "https://github.com/skryl/collatz/blob/main/"
DATE = "12 December 2026"
TITLE = "Collatz blocks and the coverage problem"

# Each key completes notes/Collatz<key>.md. Order also sets the bookmarks.
PAPERS = [
    ("Progress", "Results and the open question"),
    ("FormalReduction", "The critical window equivalence in Lean"),
    ("Quadratic", "Quadratic coverage and polynomial windows in Lean"),
    ("FiniteTraces", "Finite inverse tests for cycles and divergence"),
    ("Images", "Counting endpoints and odd inputs on every interval"),
    ("TranslationCost", "The cost of translating a labelled Collatz interval"),
    ("CutGrid", "A uniform grid bound for translated Collatz labels"),
    ("TernaryCost", "The full translation cost at ternary cuts"),
    ("MovingCuts", "Moving ternary cuts and a prescribed odd count"),
    ("ResidualEndpoints", "Residual endpoints and a single sample length"),
    ("CleanRuns", "Long runs of clean counts at every bit length"),
    ("FirstDrops", "Verified first drops and twelve odd inputs"),
    ("SimpleCorrection", "Explicit bounds for simple-path corrections"),
    ("ResidualBounds", "How sparse can the residuals at ternary cuts be?"),
    ("InverseEnvelope", "A finite envelope for inverse corrections"),
    ("ResidualWalk", "A reflected walk and 28 million clean counts"),
    ("ResidualRange", "A longer range of ternary cuts by reading the last inverse gaps"),
    ("ResidualSurvival", "Explicit bounds for surviving Collatz residuals"),
    ("ResidualLimit", "The limit when residuals are counted through a binary depth"),
    ("ResidualCoding", "Coding the equal-count meeting relation"),
    ("RationalCuts", "Rational cuts and sign-changing orbits"),
    ("TerminalBranches", "Terminal branches and the mass of each component"),
    ("NaturalDensity", "Natural density and the subcritical window law"),
    ("FiniteCoverage", "A finite deadline for the coverage test"),
    ("GaussianClocks", "Gaussian first visits and the odd-budget gap test in Lean"),
    ("Additive", "Sums of three starts with finite deadlines"),
    ("TwoTerms", "Two early summands for almost every sum"),
    ("ParityTest", "Reading the missing density from a binary word"),
    ("HarmonicParity", "One parity with harmonic weights"),
    ("Phases", "First visits and equal-time meetings"),
    ("PairTests", "Testing cycles and escape separately"),
    ("TimedPairs", "Meetings with two deadlines"),
    ("SingleClock", "Comparing two clocks on one input"),
    ("WindowClocks", "Sharp deadlines across Collatz windows"),
    ("FactorialClocks", "Two descent deadlines from factorial divisors"),
    ("EuclideanSlide", "A shorter slide from Euclidean floor sums"),
    ("FactorialSlide", "A factorial quotient for the charged slide"),
    ("SymmetricDescent", "Descent with exponent 0.05155 in Lean"),
    ("SymmetricClocks", "Earlier deadlines with the symmetric divisor"),
    ("SymmetricDivisor", "A symmetric binomial factor"),
    ("SymmetricSlide", "Separation with a symmetric divisor"),
    ("PadeDivisor", "Prime powers dividing both Padé coefficients"),
    ("ChargedSlide", "An asymmetric separation bound"),
    ("StoppedBlocks", "Descent with exponent 0.05084 in Lean"),
    ("SixClocks", "Descent from six ternary digits"),
    ("FiniteTrit", "A ternary fourth moment for finite words"),
    ("TranslatedBarrier", "Translated slopes and the verified exponent 0.0503155"),
    ("ElementaryBarrier", "Beyond binary entropy at the same ordinary deadline"),
    ("AdaptiveDescent", "Improving the verified descent exponent to 0.050044"),
    ("UniformPassage", "Uniform descent and the first landing distribution"),
    ("FiniteDescent", "Counting late first passages in Lean"),
    ("Deadline", "Descent with exponent 0.08027 and the distribution of first landings"),
    ("StrongBarrier", "Counting exceptional paths in translated intervals"),
    ("TernaryFourth", "A certified fourth moment for ternary residues"),
    ("BarrierShifts", "Sharper counting by summing over shifts"),
    ("Modulation", "Improving the ternary estimate using gap sums"),
    ("Compression", "Fewer possible images, even with the count retained"),
    ("MixedBarrier", "Seven parts and two moments"),
    ("Projection", "Simultaneous fourth moment bounds"),
    ("ConditionalBarrier", "Conditional moments of differences"),
    ("ConditionalCompression", "Compression with a conditional bound"),
    ("BalancedStopping", "Adaptive precision for shorter descents"),
    ("SortedFragments", "Sorting fragments by count"),
    ("FractionalBarrier", "Allocating the available precision"),
    ("Endpoint", "A single count at a fixed time"),
    ("WeightedBudget", "Using the full height in each fragment"),
    ("TritCubic", "A third moment for ternary differences"),
    ("AdaptiveExcursions", "Allocating precision by the positive variation of a path"),
    ("Excursions", "Excursions and a descent exponent of 0.08103"),
    ("Overview", "The critical window formula and what it leaves open"),
    ("DensityClocks", "A direct proof of density and Gaussian first-hit clocks"),
    ("SyracuseDigits", "Finite entropy and the ternary transfer"),
    ("EarlyRange", "The full range of early odd counts"),
    ("FiniteSlope", "A finite proof of the inverse slope bound"),
    ("FullEntropy", "The exact inverse cost and entropy of Collatz paths"),
    ("CarryTransfer", "Uniform transfer and a chain of slow terminating starts"),
    ("LongClocks", "Long first visits in every ternary unit class"),
    ("CapEntropy", "The entropy formula for all exponent caps from six onward"),
    ("InverseWindow", "Integer certificates for inverse slopes"),
    ("StrictGain", "Why every finite inverse window can be improved"),
    ("Passage", "Simultaneous clocks in translated intervals"),
    ("Grid", "Matching parity counts on a fixed grid"),
    ("LandingVariation", "A sharp scale for first landing records"),
    ("ExactClock", "Exact clocks with a landing constraint"),
    ("TernaryResidue", "Initial residues after a descent"),
    ("ParityWindows", "The sharp length of a later parity block"),
    ("Synchronous", "An arcsine law for synchronous meetings"),
    ("SampledAtom", "The size of a sampled endpoint atom"),
    ("RecordRuns", "Critical runs with identical landing records"),
    ("RankedLandings", "Ranked masses of exact first landings"),
    ("LandingSizes", "How many starts share a landing record?"),
    ("LandingShifts", "Fixed shifts preserving the landing distribution"),
    ("Subwindows", "The distance between two random subwindows"),
    ("RotationProfile", "The Brownian limit of rotated labels"),
    ("CriticalSets", "Critical misses for whole intervals and selected subsets"),
    ("WindowProfile", "Finite deadlines at the critical window width"),
    ("CriticalProbes", "Searching a critical window with fewer probes"),
    ("ModerateProbes", "Searching at intermediate widths"),
    ("WindowBand", "Simultaneous estimates across window widths"),
    ("Supercritical", "Joint windows and a simultaneous large-width limit"),
    ("NegativeGaps", "Surviving gaps and conditional gains under doubling"),
    ("AngularConcentration", "Concentration of angular averages over many digit ranges"),
    ("AngularLayers", "Comparing the miss probability on finer grids"),
    ("AngularVariance", "The conditional variance estimate for wider windows"),
    ("LocalFractions", "The distribution of local densities at power widths"),
    ("SiblingLoss", "The leading constant for a late sibling loss"),
    ("CountSpectra", "Exponential spectral tails for parity counts"),
    ("ModeProof", "Lifts, disintegration and adjacent differences in Lean"),
    ("SparseTail", "Sparse Fourier lists at full resolution"),
    ("RotationSamples", "Exponential phases on a normalized rotation"),
    ("AnyLog", "Fast visits in every interval at any fixed logarithmic power"),
    ("Highpass", "Angular concentration by sparse frequencies"),
    ("Replicas", "A logarithmic range for the sharp coverage rate"),
    ("LogProbes", "The number of probes for a logarithmic saving"),
    ("LogIntervals", "Visiting density and Gaussian clocks in every logarithmic interval"),
    ("Growing", "Growing powers in every interval"),
    ("SparseDeformation", "A sparse approximation with a smaller supremum norm"),
    ("GrowingPowers", "A larger range of window exponents"),
    ("Tandem", "Two consecutive groups in the uniform sampling theorem"),
    ("AngularOutliers", "Angular errors outside sets of arbitrarily small power"),
    ("OutlierRate", "A growing exponent in the averaged coverage bound"),
    ("Polyheight", "Concentration on shorter rotation lists"),
    ("Shorter", "Rare misses on windows closer to the critical scale"),
    ("LinearForms", "Independence on systems of linear forms"),
    ("AffineTests", "Moving affine forms and sums of two starts"),
    ("Resonance", "When real dilations can remain correlated"),
    ("Curves", "Smooth curves and frequencies in shorter intervals"),
    ("LocalForms", "Local patterns for almost every common difference"),
    ("PrefixPatterns", "Conditional frequencies after revealing binary digits"),
    ("ClockPairs", "Sums of two early starts and joint deadline laws"),
    ("AllShifts", "Sharp agreement bounds for arbitrary short shifts"),
    ("CountReset", "Conditional counts under an arbitrary translation"),
    ("TranslationPowers", "Sharp simultaneous agreement at every power width"),
    ("GroupedClocks", "Independence of groups with different slopes"),
    ("Dilation", "The complete transition at a real dilation"),
    ("Walsh", "A Brownian description of the Walsh spectrum"),
    ("Spectrum", "Arithmetic structure in the ordinary Fourier spectrum"),
    ("SparseSpectrum", "Sublinear entropy in the Fourier spectrum"),
    ("RecordSpectrum", "Fourier cost of a complete landing record"),
    ("RecordEntropy", "Entropy of an exact landing record"),
    ("CountSpectrum", "Sparse approximations to odd counts"),
    ("UniformResidue", "Descent on every prescribed odd residue class"),
    ("ShortWindows", "The first correction to short-window coverage"),
    ("ShortDeadlines", "How a short window changes the deadline test"),
    ("ShortMoments", "Local fractions in windows of subpower width"),
    ("ThreeSurvivors", "Three surviving classes and mixed pattern frequencies"),
    ("Patterns", "Finite witnesses and a complete table through length sixteen"),
    ("Rotation", "Finding convergent starts in almost every window"),
    ("Progressions", "Invariant averages on arithmetic progressions"),
    ("RotationOverlap", "Shared binary digits at different rotation lags"),
    ("FourPaths", "Joint normal approximation for four paths"),
    ("RotationClock", "The earliest actual arrival in almost every window"),
    ("WindowLiterature", "What earlier window theorems establish"),
    ("PowerTest", "A finite coverage test on normalized powers of three"),
    ("PowerCost", "The cost of testing a longer list of powers"),
    ("PowerList", "A marked law for normalized powers of three"),
    ("ForcedPaths", "Two paths forced in every interval"),
    ("ForcedCounts", "Sharp odd counts after deletions"),
    ("InverseError", "A sharp uniform bound on inverse errors"),
    ("InverseQuantiles", "Multiplicities and quantiles of the inverse error"),
    ("CompatibleGaps", "Four extra bits for a positive fraction of depths"),
    ("ThreeBits", "Three extra bits and adjacent contributions"),
    ("BiasedMerger", "Faster mergers by stationary biased motion"),
    ("PrefixCoverage", "Runs selected by rare prefixes"),
    ("SteeredPreparation", "Steering the lowest count before full descent"),
    ("TripleEntropy", "Three biased paths and a deterministic projection"),
    ("StationaryOffsets", "Offset laws, sharp merger counts and first visits"),
    ("DirectedMerger", "A faster construction for balanced mergers"),
    ("FourLevels", "Four successive decreases of the odd-count gap"),
    ("StrideBound", "Bounds for every interval and after sparse deletions"),
    ("FusionProbability", "The probability of an early merger"),
    ("FairPairProof", "Elementary pair and block estimates"),
    ("CoverageRate", "How much decay would prove Collatz?"),
    ("MergerCounts", "Local estimates for the common merger count"),
    ("SparseMergers", "Partial mergers and subquadratic coverage"),
    ("PairConditioning", "Two parity streams under conditioning"),
    ("OrderedPauses", "Preserving selected orders across pauses"),
    ("PolynomialWindows", "Polynomial windows and partial mergers"),
    ("Collective", "Covariance bounds for separated counts"),
    ("PolynomialMiss", "Polynomial windows with no fixed power saving"),
    ("UniformCoverage", "When coverage by convergent starts would suffice"),
    ("PolynomialRuns", "Polynomial-length runs sharing a first arrival"),
    ("FastCountRefinement", "A tighter count for a common arrival time"),
    ("FastCount", "Counting starts with an early arrival"),
    ("WindowFront", "Earliest descent in a sliding window"),
    ("CriticalLaw", "The conditional law of the merger time"),
    ("AdjacentDenominator", "Two successive continued-fraction denominators"),
    ("PowerWindowRefinement", "A mean-square estimate for locating runs"),
    ("ExplicitPowerWindows", "An explicit estimate for locating runs"),
    ("PowerWindows", "The initial estimate for locating runs"),
    ("RecordDepth", "An earlier bound using multiplier records"),
    ("CapacityUpper", "The initial upper bound on block length"),
    ("CriticalCoverage", "Coverage at the critical width"),
    ("RoutedFastRuns", "A common clock by inverse routing"),
    ("FastRunBounds", "The earlier construction of long runs"),
    ("FastWindowBarrier", "An earlier exclusion of fast starts in short windows"),
]
SECTIONS = {
    "Progress": "SUMMARY AND CHECKED CRITERIA",
    "TranslationCost": "TRANSLATIONS AND TERNARY CUTS",
    "CleanRuns": "RESIDUAL COUNTS AND FIRST DROPS",
    "TerminalBranches": "DENSITIES, CLOCKS AND PARITY",
    "Phases": "CYCLES, TRANSIENT STATES AND MEETINGS",
    "FactorialClocks": "FACTORIAL DIVISORS AND DESCENT",
    "SymmetricDescent": "SYMMETRIC DIVISIBILITY",
    "StoppedBlocks": "EARLIER FORMAL BOUNDS",
    "Deadline": "FIRST PASSAGE AND BARRIER ESTIMATES",
    "MixedBarrier": "MOMENTS AND CONDITIONAL COUNTS",
    "SortedFragments": "SEPARATION AND ALLOCATION",
    "Overview": "THE CRITICAL PROFILE",
    "EarlyRange": "INVERSE PATHS AND EARLY COUNTS",
    "Passage": "COUPLING THE COUNTS",
    "LandingVariation": "LANDING RECORDS AND PARITY WINDOWS",
    "Synchronous": "MEETINGS AND EXACT RECORDS",
    "RotationProfile": "SPATIAL LIMIT LAWS",
    "CriticalProbes": "SPARSE SEARCH AND LOCAL FRACTIONS",
    "Supercritical": "LARGER WINDOWS",
    "CountSpectra": "SPECTRAL ESTIMATES AND UNIFORM LOCATIONS",
    "Highpass": "CONCENTRATION AND THE MISS RATE",
    "LogIntervals": "EVERY INTERVAL AND INCREASING EXPONENTS",
    "AngularOutliers": "AVERAGE MISSES AND EXCEPTIONAL SETS",
    "LinearForms": "DILATIONS AND SUMS",
    "Curves": "LOCAL AND CONDITIONAL FREQUENCIES",
    "AllShifts": "TRANSLATIONS AND DILATIONS",
    "Walsh": "SPECTRAL TESTS FOR CONVERGENCE",
    "SparseSpectrum": "SPARSE SPECTRA AND ODD RESIDUES",
    "ShortWindows": "SHORT WINDOWS AND PATTERNS",
    "Rotation": "THE ROTATION ESTIMATE",
    "PowerTest": "NORMALIZED POWERS OF THREE",
    "ForcedPaths": "LOWER BOUNDS IN EVERY INTERVAL",
    "InverseError": "EXACT INVERSE ERRORS",
    "BiasedMerger": "FASTER MERGERS",
    "DirectedMerger": "EARLIER MERGER BOUNDS",
    "CoverageRate": "PARTIAL MERGERS",
    "PolynomialWindows": "POLYNOMIAL COVERAGE",
    "UniformCoverage": "COVERAGE, FIRST ARRIVALS AND PROBABILITIES",
    "AdjacentDenominator": "LOCATING THE RUNS",
    "RecordDepth": "EARLIER ESTIMATES AND SUPPORTING ARGUMENTS",
}
# Name each guide by the first chapter on that page.
GUIDES = [
    ("Progress", "Criteria and ternary cuts"),
    ("TerminalBranches", "Densities and clocks in Lean"),
    ("FactorialClocks", "Separation and descent in Lean"),
    ("Deadline", "Bounds for descent and compression"),
    ("Overview", "Critical coverage and inverse paths"),
    ("Passage", "Passage and first landings"),
    ("RotationProfile", "Critical windows and their limits"),
    ("CountSpectra", "Fourier bounds and spatial coverage"),
    ("LogIntervals", "Uniform intervals and rare exceptions"),
    ("LinearForms", "Dilation, addition and frequency tests"),
    ("ShortWindows", "Short windows and rotations"),
    ("ForcedPaths", "Uniform preimages and mergers"),
    ("CoverageRate", "Polynomial coverage"),
    ("UniformCoverage", "First arrivals and earlier results"),
]
OFFSETS = [next(i for i, (k, _) in enumerate(PAPERS) if k == key)
           for key, _ in GUIDES] + [len(PAPERS)]


def guide_index(i):
    return next(g for g in range(len(GUIDES)) if i < OFFSETS[g+1])


def neighbors(g):
    return [i for i in (g - 1, g + 1) if 0 <= i < len(GUIDES)]


TEAL = (0.01, 0.34, 0.34)
INK = (0.09, 0.16, 0.22)
MUTED = (0.30, 0.39, 0.44)
LIGHT = (0.80, 0.85, 0.86)


def render(key, work):
    """Retain the typography of the source edition, including compact papers."""
    source = f"Collatz{key}.md"
    margin = "0.90" if key in {"CriticalLaw", "FastWindowBarrier"} else "0.89"
    size = "10pt" if key in {"CriticalLaw", "FastCountRefinement", "FourPaths",
                             "Rotation", "Progressions", "RotationClock", "UniformPassage",
                             "DensityClocks", "EarlyRange", "StrictGain", "RotationProfile",
                             "CriticalSets", "Supercritical", "LocalFractions", "SiblingLoss",
                             "SyracuseDigits", "FullEntropy", "CapEntropy", "CarryTransfer", "Deadline", "FiniteSlope", "ParityTest", "LongClocks", "HarmonicParity", "Phases", "PairTests", "TimedPairs", "TranslationCost", "TernaryCost", "RationalCuts", "SingleClock", "CutGrid", "MovingCuts", "ResidualEndpoints", "CleanRuns", "SimpleCorrection", "ResidualBounds", "FirstDrops", "InverseEnvelope", "ResidualWalk", "ResidualRange", "ResidualSurvival", "ResidualLimit", "BarrierShifts", "Modulation", "Compression", "ResidualCoding", "ElementaryBarrier", "NegativeGaps", "AngularConcentration", "AngularLayers", "AngularVariance", "TranslatedBarrier", "Additive", "LinearForms", "AffineTests", "Resonance", "Curves", "LocalForms", "PrefixPatterns", "Walsh", "Spectrum", "ClockPairs", "AllShifts", "Dilation", "CountReset", "TranslationPowers", "GroupedClocks", "Passage", "Grid", "LandingVariation", "ExactClock", "TernaryResidue", "ParityWindows", "TwoTerms", "MixedBarrier", "Projection", "ConditionalBarrier", "ConditionalCompression", "BalancedStopping", "SortedFragments", "FractionalBarrier", "Endpoint", "WeightedBudget", "TritCubic", "StoppedBlocks", "FiniteTrit", "CriticalProbes", "ModerateProbes", "WindowBand", "Synchronous", "SampledAtom", "RecordRuns", "RankedLandings", "LandingSizes", "LandingShifts", "Subwindows", "SymmetricDivisor", "SymmetricSlide", "PadeDivisor", "ChargedSlide", "SymmetricDescent", "SymmetricClocks", "ForcedPaths", "ForcedCounts", "Excursions", "InverseQuantiles", "InverseError", "FactorialClocks", "EuclideanSlide", "FactorialSlide", "PowerList", "PowerTest", "SparseSpectrum", "RecordSpectrum", "RecordEntropy", "CountSpectrum", "UniformResidue", "BiasedMerger", "PrefixCoverage", "SteeredPreparation", "TripleEntropy", "StationaryOffsets", "CompatibleGaps", "ThreeBits", "MergerCounts", "SparseMergers", "PairConditioning", "OrderedPauses", "PolynomialWindows", "Collective", "PolynomialMiss", "CoverageRate", "CountSpectra", "SparseTail", "RotationSamples", "AnyLog", "Highpass", "Replicas", "LogProbes", "PowerCost", "LogIntervals", "Growing", "SparseDeformation", "GrowingPowers", "Tandem", "AngularOutliers", "OutlierRate", "ModeProof", "Polyheight", "Shorter", "SixClocks", "AdaptiveExcursions", "StrongBarrier", "TernaryFourth"} else "11pt"
    target = work / f"{key}.pdf"
    command = [
        "pandoc", source, "-f", "markdown+tex_math_single_backslash",
        "--pdf-engine=xelatex", "-V", "papersize=letter",
        "-V", f"geometry:margin={margin}in", "-V", f"fontsize={size}",
        "-V", "colorlinks=true", "-V", "urlcolor=teal", "-V", "linkcolor=teal",
        "-o", str(target),
    ]
    subprocess.run(command, cwd=NOTES, check=True)
    return target


def jump(page, rect, destination, point=None):
    page.insert_link({
        "kind": pdf.LINK_GOTO, "from": rect, "page": destination,
        "to": pdf.Point(0, 0) if point is None else point, "zoom": 0,
    })


def restore_link(page, link, start, chapters):
    """Resolve relative targets from notes/, never from the temporary PDFs."""
    rect = link["from"]
    if link["kind"] == pdf.LINK_GOTO and link["page"] >= 0:
        jump(page, rect, start + link["page"], link.get("to"))
        return
    href = link.get("uri") or link.get("file")
    if not href:
        raise ValueError(f"Unsupported PDF link: {link}")
    parsed = urlsplit(href)
    if parsed.scheme in {"http", "https"}:
        uri = href
    else:
        if parsed.scheme not in {"", "file"} or parsed.netloc:
            raise ValueError(f"Unsupported link: {href}")
        target = (NOTES / unquote(parsed.path)).resolve()
        relative = target.relative_to(ROOT)
        if target in chapters:
            jump(page, rect, chapters[target])
            return
        if not target.is_file():
            raise FileNotFoundError(f"Missing repository link: {relative}")
        uri = BLOB + quote(relative.as_posix())
        if parsed.fragment:
            uri += "#" + parsed.fragment
    page.insert_link({"kind": pdf.LINK_URI, "from": rect, "uri": uri})


def heading(page, title, guide):
    page.insert_text((64, 33), "COLLATZ     /     " + title.upper(),
                     fontname="hebo", fontsize=7.6, color=TEAL)
    page.insert_textbox((502, 24, 548, 40), f"{page.number + 1:02d}",
                        fontsize=9, fontname="hebo", align=2, color=INK)
    page.draw_line((64, 43), (548, 43), width=0.42, color=LIGHT)
    jump(page, pdf.Rect(62, 20, 550, 43), guide)


def draw_guide(page, starts, part):
    page.insert_text((64, 53), "RESEARCH NOTES      /      " + DATE.upper(),
                     fontname="hebo", fontsize=8, color=TEAL)
    label = GUIDES[part][1]
    page.insert_text((64, 91), label, fontname="tibo", fontsize=24, color=INK)
    page.insert_text((64, 113), "Select a title or use the bookmarks. "
                     "The upper page number is for the collection.", fontsize=10, color=MUTED)
    page.insert_text((64, 127), "The lower number is local to each note. "
                     "The repository includes the checkers.", fontsize=10, color=MUTED)
    y = 148
    lo, hi = OFFSETS[part:part + 2]
    spacing = min(26, (560 - 38 * sum(k in SECTIONS for k, _ in PAPERS[lo:hi])) // (hi - lo))
    if spacing < 17:
        raise ValueError("The proof guide needs another page")
    for i in range(lo, hi):
        key, title = PAPERS[i]
        number, dest = i + 1, starts[i]
        if key in SECTIONS:
            page.insert_text((64, y + 26), SECTIONS[key], fontsize=8.3,
                             fontname="hebo", color=TEAL)
            page.draw_line((64, y + 33), (548, y + 33), width=0.5, color=LIGHT)
            y += 38
        y += spacing
        page.insert_text((64, y), f"{number:02d}", fontsize=8.5, fontname="hebo", color=MUTED)
        page.insert_text((88, y), title, fontsize=10.6, color=INK)
        text = str(dest + 1)
        width = pdf.get_text_length(text, fontname="hebo", fontsize=9)
        page.insert_text((548 - width, y), text, fontsize=9, fontname="hebo", color=TEAL)
        jump(page, pdf.Rect(62, y - 12, 550, y + 4), dest)
    page.draw_line((64, 716), (548, 716), width=0.5, color=LIGHT)
    for neighbor in neighbors(part):
        before = neighbor < part
        label = ("Back   /   " if before else "Next   /   ") + GUIDES[neighbor][1]
        width = pdf.get_text_length(label, fontname="hebo", fontsize=9)
        if width > 226:
            raise ValueError(f"Guide label too long: {label}")
        x = 64 if before else 522 - width
        page.insert_text((x, 739), label, fontsize=9, fontname="hebo", color=TEAL)
        jump(page, pdf.Rect(x-2, 720, x+width+2, 746), page.number + neighbor - part)
    page.insert_text((535, 739), str(page.number + 1), fontsize=9, color=INK)


def verify(path, page_count, toc, guide, starts):
    """Check the saved PDF, including guide destinations and text boundaries."""
    with pdf.open(path) as doc:
        if len(doc) != page_count or doc.get_toc() != toc:
            raise ValueError(f"Incorrect pagination or bookmarks in {path.name}")
        if guide is not None:
            for offset in range(len(GUIDES)):
                lo, hi = OFFSETS[offset:offset+2]
                expected = starts[lo:hi] + [guide + n for n in neighbors(offset)]
                if [link.get("page") for link in doc[guide + offset].get_links()] != expected:
                    raise ValueError("Incorrect guide links")
            for i, lo in enumerate(starts):
                hi = starts[i+1] if i+1 < len(starts) else len(doc)
                for index in range(lo, hi):
                    if index in range(guide, guide+len(GUIDES)):
                        continue
                    heads = [link.get("page") for link in doc[index].get_links()
                             if link["from"].y1 < 45]
                    if heads != [guide + guide_index(i)]:
                        raise ValueError(f"Incorrect header link on page {index + 1}")
        count = 0
        for page in doc:
            text = page.get_text()
            if len(text) < 60 or "\ufffd" in text:
                raise ValueError(f"Missing or unreadable text on page {page.number + 1}")
            safe = pdf.Rect(12, 12, page.rect.width - 12, page.rect.height - 12)
            for block in page.get_text("blocks"):
                if not safe.contains(pdf.Rect(block[:4])):
                    raise ValueError(f"Text near the page edge on page {page.number + 1}: {block}")
            for link in page.get_links():
                count += 1
                if link["kind"] == pdf.LINK_GOTO and 0 <= link["page"] < len(doc):
                    continue
                if link["kind"] == pdf.LINK_URI and link["uri"].startswith(("http:", "https:")):
                    continue
                raise ValueError(f"Unresolved link on page {page.number + 1}: {link}")
        print(f"{path.name}: {len(doc)} pages, {count} links, {len(toc)} bookmarks")


def standalone(path, output):
    """Keep the original section bookmarks and redirect local files to GitHub."""
    with pdf.open(path) as doc:
        page_count, toc = len(doc), doc.get_toc()
        for page in doc:
            for link in page.get_links():
                if link.get("file") or link.get("uri", "").startswith("file:"):
                    page.delete_link(link)
                    restore_link(page, link, 0, {})
        doc.save(output, garbage=4, deflate=True)
    verify(output, page_count, toc, None, [])


def assemble(paths, output):
    """Keep the guide on the page immediately after the opening summary."""
    chapters, starts, toc, pending = {}, [], [], []
    guide = None
    with pdf.open() as doc:
        doc.set_metadata({
            "title": TITLE,
            "subject": f"Balanced mergers and first arrivals, {DATE}",
            "keywords": "Collatz, stopping times, synchronization, coverage",
        })
        for (key, title), path in zip(PAPERS, paths):
            if len(starts) == 1:
                guide = len(doc)
                for _, title_part in GUIDES:
                    doc.new_page(width=612, height=792)
                    toc.append([1, "Guide / " + title_part, len(doc)])
            start = len(doc)
            starts.append(start)
            chapters[NOTES / f"Collatz{key}.md"] = start
            toc.append([1, title, start + 1])
            with pdf.open(path) as src:
                for page in src:
                    for link in page.get_links():
                        pending.append((start + page.number, link, start))
                doc.insert_pdf(src, links=False)
        # All page numbers must be known before inserting cross-paper links.
        for part in range(len(GUIDES)):
            draw_guide(doc[guide + part], starts, part)
        for i, ((_, title), lo, hi) in enumerate(zip(PAPERS, starts, starts[1:] + [len(doc)])):
            for index in range(lo, hi):
                if index not in range(guide, guide + len(GUIDES)):
                    heading(doc[index], title, guide + guide_index(i))
        doc.set_toc(toc)
        for index, link, source_start in pending:
            restore_link(doc[index], link, source_start, chapters)
        page_count = len(doc)
        doc.save(output, garbage=4, deflate=True)
    verify(output, page_count, toc, guide, starts)


def build(reports):
    for program in ("pandoc", "xelatex"):
        if not shutil.which(program):
            raise SystemExit(f"{program} is required but not on PATH")
    with TemporaryDirectory(prefix="collatz-proofs-") as temp:
        work = Path(temp)
        # Only the external Pandoc processes run concurrently. PyMuPDF runs serially.
        with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
            paths = list(pool.map(lambda paper: render(paper[0], work), PAPERS))
        summary = work / "CollatzProgress.pdf"
        collection = work / "CollatzCollectedProofs.pdf"
        standalone(paths[0], summary)
        assemble(paths, collection)
        reports.mkdir(parents=True, exist_ok=True)
        for report in (summary, collection):
            shutil.copyfile(report, reports / report.name)


if __name__ == "__main__":
    build(ROOT / "reports")
