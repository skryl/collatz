"""Integer checks for exact ternary routing and simultaneous long clocks."""

from functools import lru_cache
from math import comb

from verify_carries import F, logs


def edges(x):
    return [e for e in range(1, 7) if (x << e) % 9 in (4, 7)]


def step(x, e):
    y, r = divmod((x << e) - 1, 3)
    assert e > 0 and not r and y > 0 and y % 2 and y % 3
    return y


def run(x, w):
    for e in w:
        x = step(x, e)
    return x


def first(n, ordinary):
    t = 0
    while n != 1:
        if n % 2:
            n = 3 * n + 1
            if not ordinary:
                n >>= 1
        else:
            n >>= 1
        t += 1
        assert t < 20000
    return t


def times(y):
    return first(y, False), first(y, True)


@lru_cache(None)
def powers(g):
    P = 3 ** (g + 2)
    fs = {pow(2, f, P): f for f in range(1, 2 * 3 ** (g + 1) + 1)}
    assert len(fs) == 2 * 3 ** (g + 1)
    return fs


def adjust(x, s, g, a):
    f = powers(g)[((x << s) - 3 - 9 * a) % (3 ** (g + 2))]
    assert 1 <= f < s
    w = (s - f, f)
    y = run(x, w)
    assert y % 3**g == a
    return y, w


def units(g):
    return [x for x in range(3**g) if x % 3]


def routing():
    pairs = 0
    for g in range(1, 7):
        m = 2 * 3 ** (g + 1)
        for x in units(2):
            for a in units(g):
                for s in (m + 1, m + 2, 2 * m, 3 * m + 71):
                    adjust(x, s, g, a)
                    pairs += 1
    print("exact two-gap routes", pairs)


def profile():
    # Use every unit modulo the next power, including even representatives.
    # The previous level bounds each child. Four per step always suffices.
    costs = {1: 0, 2: 0}
    print("length units cheap_at_slope_8/5 binomial_bound worst")
    for n in range(1, 10):
        q = 3**n
        costs = {
            x: min(
                e + costs[step(x, e) % q]
                for e in range(1, 4 * n + 1)
                if (x << e) % 9 in (4, 7)
            )
            for x in units(n + 1)
        }
        assert max(costs.values()) <= 4 * n
        for b in range(4 * n + 1):
            assert sum(s <= b for s in costs.values()) <= 2 * comb(b, n)
        b = 8 * n // 5
        print(
            n,
            len(costs),
            sum(s <= b for s in costs.values()),
            2 * comb(b, n),
            max(costs.values()),
        )


def fork(z, d):
    if d == 0:
        yield z, ()
    else:
        es = edges(z)
        assert len(es) == 2
        for e in es:
            for y, w in fork(step(z, e), d - 1):
                yield y, (e,) + w


def family(d, g, tilt):
    # Select an explicit root through 5 and choose a ceiling on either
    # side of the optional one-step adjustment. These finite examples
    # check the construction without assuming any asymptotic clock ratio.
    j = next(e for e in range(8 * d + 23, 8 * d + 30) if (5 << e) % 9 in (4, 7))
    x = step(5, j)
    assert times(x) == (j + 4, j + 6)
    m = 6 * d + 2 * 3 ** (g + 1) + 3
    q = 3 ** (d + 2)
    assert x >= 20 * q
    X = (((x << m) * tilt) + 4 * q - 1) // (4 * q)
    H = q * X
    s = (H // x).bit_length() - 1
    assert s == m and H < 2 * (x << s) <= 2 * H
    z, t, extra = x, s, ()
    if 5 * (x << s) < 3 * H:
        e = min(edges(x))
        assert e <= 4
        z, t, extra = step(x, e), s + 2 - e, (e,)
    assert bool(extra) == (tilt == 7)
    assert z >= 10 * q and 3 * H <= 5 * (z << t) <= 5 * H
    u, v = times(z)
    u, v = u + t, v + t + d + 2
    found = set()
    for a in units(g):
        for p, word in fork(z, d):
            y, suffix = adjust(p, t - sum(word), g, a)
            assert y == run(x, extra + word + suffix)
            assert X < 2 * y <= 2 * X and y not in found
            assert times(y) == (u, v)
            found.add(y)
    assert len(found) == 2**d * len(units(g))
    print(d, g, int(bool(extra)), X.bit_length(), len(found), u, v)
    return len(found)


def bounds():
    lo, hi = F(111532, 67933), F(151357, 92190)
    log2, log3 = logs(2), logs(3)
    for add, lower, upper in ((0, 41677647, 41677649), (1, 67063075, 67063078)):
        assert (hi + add) / (hi * log2[1] - log3[0]) > F(lower, 10**6)
        assert (lo + add) / (lo * log2[0] - log3[1]) < F(upper, 10**6)


if __name__ == "__main__":
    bounds()
    profile()
    routing()
    print("d g extra bits_X starts shortcut ordinary")
    total = sum(
        family(d, g, r) for d, g in ((0, 1), (2, 2), (4, 3), (7, 4)) for r in (4, 7)
    )
    print("first-visit pairs checked", total)
