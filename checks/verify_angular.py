"""Finite coalescing walks and rational parameter checks for the angular bounds."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product


def transitions(xs):
    # Give one sign to each occupied site, with multiplicity making a
    # common denominator of 2^len(xs) even after a merger.
    sites = sorted(set(xs))
    for signs in product((-1, 1), repeat=len(sites)):
        arrows = dict(zip(sites, signs))
        ys = tuple(x + arrows[x] for x in xs)
        assert tuple(sorted(ys)) == ys
        yield ys, 2 ** (len(xs) - len(sites))


@cache
def upsets(mask):
    """All nonconstant increasing binary tests on a specified set of gaps."""
    points = [x for x in range(mask + 1) if x & mask == x]
    tests = []
    for choice in product((False, True), repeat=len(points) - 2):
        event = {mask} | {x for x, keep in zip(points[1:-1], choice) if keep}
        if all((x | y) in event for x in event for y in points):
            tests.append(frozenset(event))
    return tests


def association(distribution, gaps):
    joint = Counter()
    for xs, mass in distribution.items():
        indicator = sum((x < y) << i for i, (x, y) in enumerate(zip(xs, xs[1:])))
        joint[indicator] += mass
    total = sum(joint.values())
    checked = 0
    for left in range(1, 2**gaps):
        for right in range(1, left):
            if left & right:
                continue
            for a in upsets(left):
                for b in upsets(right):
                    first = sum(v for x, v in joint.items() if (x & left) in a)
                    second = sum(v for x, v in joint.items() if (x & right) in b)
                    both = sum(
                        v
                        for x, v in joint.items()
                        if (x & left) in a and (x & right) in b
                    )
                    assert both * total <= first * second
                    checked += 1
    return checked


def walks():
    count = 0
    for points in [
        (0, 2, 4, 6, 8),
        (-4, -2, 2, 4, 10),
        (0, 0, 2, 4, 4),
        (0, 4, 6, 12, 14),
    ]:
        distribution = Counter([points])
        for t in range(9):
            assert sum(distribution.values()) == 2 ** (len(points) * t)
            count += association(distribution, len(points) - 1)
            if t < 8:
                nxt = Counter()
                for xs, mass in distribution.items():
                    for ys, multiplicity in transitions(xs):
                        nxt[ys] += mass * multiplicity
                distribution = nxt
    print(
        f"{count} disjoint increasing-event comparisons passed on four grids at times 0 to 8"
    )


def constants():
    # Check the lower bound on the Brownian spatial coefficient using
    # 1.58496 < log2(3) < 1.58497, kappa < 1.6418 and pi < 22/7.
    assert 2**158496 < 3**100000 < 2**158497
    p, q = 8209, 5000
    assert p**p > (3 * q) ** q * (p - q) ** (p - q)
    assert (
        4 * (1 - F("1.58497") / 2) ** 3
        > F(22, 7) * (F("1.87") * (F("1.6418") - F("1.58496"))) ** 2
    )
    print("Brownian coefficient lambda/(kappa-alpha) exceeds 1.87")


def margins():
    # Check a family tending to the open endpoint, including zeta = .049.
    for i in range(2, 101):
        zeta = F(1, 20) - F(1, 10**i)
        delta = (zeta + F(1, 20)) / 2
        gamma = (delta + F(1, 20)) / 2
        theta = (gamma / F(".85") + F(1, 17)) / 2
        tau = (F(4, 17) + (1 - theta) / 4) / 2
        eta, a, c = F(".15"), F(".10"), (F(".05") - delta) / 4
        assert zeta < delta < gamma < F(".05")
        assert gamma < (1 - eta) * theta and theta < F(1, 17)
        assert 4 * F(".12") < F(".5")
        assert theta / 2 - F(".6") / 2 + 2 * F(".12") < -F(".03")
        assert F(4, 17) < tau < (1 - theta) / 4
        assert 2 * a < tau * (1 - eta)
        assert gamma < eta - a
        assert a < F(".12") * (1 - eta)
        assert delta < 2 * a - eta - 2 * c
        assert eta - (1 - eta) / 4 < -c
        assert 10 * zeta < 1
    print("Rational margins passed at 99 choices approaching zeta = 1/20 from below")


def reversals():
    # One representative per run of a binary label. Ranks that recur
    # must have the same label. The rank order may reverse.
    tested = 0
    for length in range(2, 9):
        for ranks in product(range(4), repeat=length):
            if not set(ranks[::2]).isdisjoint(ranks[1::2]):
                continue
            size = len(set(ranks))
            groups = Counter((x, y > x) for x, y in zip(ranks[::2], ranks[1::2]))
            lost = sum(t * (t - 1) // 2 for t in groups.values())
            inv = sum(
                x > y
                for j, y in enumerate(ranks)
                for i, x in enumerate(ranks[:j])
                if (j - i) % 2
            )
            assert lost <= inv
            pairs = length // 2
            assert pairs**2 <= 2 * size * (2 * inv + pairs)
            tested += 1
    print(f"Reversal count passed on {tested} rank lists with at most four classes")


def variance_margins():
    eta, a, theta, tau = F(1, 7), F(1, 14), F(".09"), F(".20")
    assert (1 + theta) / 2 < F(".6")
    assert theta / 2 - F(".6") / 2 + 2 * F(".12") <= -F(".015")
    assert tau < (1 - theta) / 4
    assert min((1 - eta) * theta, eta - a) == F(1, 14)
    assert 2 * a < (1 - eta) * tau
    assert a < F(".12") * (1 - eta)
    assert eta - (1 - eta) / 4 == -F(1, 14)
    assert F(10, 14) < 1
    print("Conditional variance margins passed for the open endpoint 1/14")


if __name__ == "__main__":
    walks()
    constants()
    margins()
    reversals()
    variance_margins()
