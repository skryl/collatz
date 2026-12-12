"""Independent exact finite examples for notes/CollatzFiniteSlope.md."""

from collections import Counter, defaultdict
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import accumulate, combinations
from math import comb
from random import Random

rng = Random(816133)


def norm(p):
    n = sum(p.values())
    return {x: Fr(a, n) for x, a in p.items()}


def digit(p, q):
    c = Counter()
    for x, a in p.items():
        c[x % q] += a
    return c


def sq(p):
    return sum(a * a for a in p.values())


def fiber(p, q):
    d = defaultdict(Counter)
    for x, a in p.items():
        d[x % q][x // q] += a
    return d


def bias(p, k, q):
    b = sq(digit(p, q)) - Fr(1, q)
    return max(b, cont(p, k - 1, q)) if k > 1 else b


def cont(p, k, q):
    return sum(sum(a.values()) * bias(norm(a), k, q) for a in fiber(p, q).values())


def randp(Q):
    return norm(
        {x - 1: rng.randrange(1, 8) for x in rng.sample(range(1, Q + 1), Q // 2)}
    )


def conv(p, s, Q):
    c = Counter()
    for x, a in p.items():
        for y, b in s.items():
            c[(x + y) % Q] += a * b
    return c


for q, k in [(3, 2), (9, 1)]:
    Q = q ** (k + 1)
    for i in range(60):
        p, s = randp(Q), randp(Q)
        u, B, G = 1 - sq(digit(s, q)), cont(p, k, q), sq(p) - sq(conv(p, s, Q))
        assert 0 <= u * B**2 <= 8 * Q**3 * G and u * B <= Fr(1, 7) + 56 * Q**3 * G
        v = bias(p, k + 1, q)
        assert 0 <= v <= 1 and v <= 2 * sum(
            abs(p.get(z, 0) - Fr(1, Q)) for z in range(Q)
        )
        assert bias({(2 * x + 3) % Q: a for x, a in p.items()}, k + 1, q) == v
        assert v >= bias(digit(p, Q // q), k, q)
        c = Counter()
        for x, a in p.items():
            c[x] += a / 3
        for x, a in s.items():
            c[x] += 2 * a / 3
        assert bias(c, k + 1, q) <= (v + 2 * bias(s, k + 1, q)) / 3
    print("digit-window tests pass", q, k, Q)


def step(x, e):
    assert (2**e * x - 1) % 3 == 0
    return (2**e * x - 1) // 3


@lru_cache(None)
def legal(x9):
    return tuple(e for e in range(1, 7) if 2**e * x9 % 9 in [4, 7])


def children(x, r):
    if not r:
        yield (x, 0, 0)
        return
    for e in legal(x % 9):
        for y, t, B in children(step(x, e), r - 1):
            yield y, t + e, 2**t + 3 * B


def energy(p, h, k):
    return sum(
        sum(z.values()) * sq(digit(norm(z), 3**k)) for z in fiber(p, 3**h).values()
    )


def V(p, h, k):
    return sum(
        sum(z.values()) * bias(digit(norm(z), 3**k), k, 3)
        for z in fiber(p, 3**h).values()
    )


def UW(p, r, h, wh, wk):
    res = Fr(0)
    gu = Fr(0)
    es = Fr(0)
    for a, cell in fiber(p, 3 ** (r + 1)).items():
        pp = norm({a + x * 3 ** (r + 1): c for x, c in cell.items()})
        groups = defaultdict(Counter)
        for z, t, B in children(a, r):
            F = (-B * pow(2, -t, 3 ** (h + 2))) % (3 ** (h + 2))
            groups[t, F % 3**h][F // (3**h)] += 1
        u_bar = Fr(0)
        for c in groups.values():
            s = norm(c)
            w = Fr(sum(c.values()), 2**r)
            u = 1 - sq(digit(s, 3))
            u_bar += w * u
            for b, tcell in fiber(pp, 3**h).items():
                px = digit(norm(tcell), 9)
                es += (
                    sum(cell.values())
                    * w
                    * sum(tcell.values())
                    * (sq(px) - sq(conv(px, s, 9)))
                )
        gu += sum(cell.values()) * u_bar
        res += sum(cell.values()) * u_bar * V(pp, wh, wk)
    return res, gu, es


r = 5
p = norm(
    {
        a + 3 ** (r + 1) * x: rng.randrange(1, 11)
        for a in [1, 2, 10, 106]
        for x in [0, 2, 3, 6, 10, 26, 30, 81, 101]
    }
)
p1 = Counter()
for x, a in p.items():
    for y, t, B in children(x, r):
        assert (2**t * x - B) == 3**r * y
        p1[y] += a / 2**r
assert sum(p1.values()) == 1
for h in range(6, 10):
    for k in range(1, 4):
        assert V(p, h, k) >= V(p1, h - r, k)
        assert energy(p, h, k) >= energy(p1, h - r, k)
    c, V0, es = UW(p, r, h, h + 1, 1)
    c0, _, _ = UW(p, r, h, r + 1, 1)
    assert c <= Fr(1, 100) + 8 * 9**3 * 100 * es
    assert 0 <= es <= energy(p, h, 2) - energy(p1, h - r, 2)
    assert c0 <= c + V(p, r + 1, 6) - V(p, h + 1, 1)
    print("r=5 h=", h, "U weight, LHS(7), LHS(8), E G:", V0, c, c0, es)
# All admissible reserve lists for L=8. Confirm both displacement cases.
L, A = 8, 18
q = 3**L
assert 2 * (6 * L + 2) < 2 ** (L - 1)
regular = []
for cuts in combinations(range(1, A - 1), L - 2):
    b = (0,) + cuts + (A - 1, A)
    regular.append(tuple(y - x for x, y in zip(b, b[1:])))
assert len(regular) == comb(A - 2, L - 2) > q


def Fnum(d, E):
    t = d + sum(E)
    num = ((2 ** (t - d) - 2**t) // 3) + sum(
        3**i * 2 ** (t - d - s) for i, s in enumerate(accumulate(E))
    )
    return t, num


def inv(a, Q):
    return pow(2, -a, Q)


counts = Counter()
for E in regular:
    t, b = Fnum(0, E)
    counts[b * inv(t, q) % q] += 1
maximum = max(counts.values())
assert sum((maximum - counts[c]) for c in range(q)) == q * maximum - len(regular)
print(
    "regular lists, occupied digits, maximum fiber, reserve probability",
    len(regular),
    len(counts),
    maximum,
    1 - Fr(len(regular), q * maximum),
)


def reserve(x, r):
    if r == 1:
        yield (1 if x % 3 == 2 else 2,)
        return
    for e in legal(x % 9):
        for word in reserve(step(x, e), r - 1):
            yield (e,) + word


nt = 0
examples = []
for y in range(q):
    d = 0 if y % 3 else 2
    u = y if not d else 4 * y + 1
    choices = set(reserve(u, L))
    assert len(choices) == 2 ** (L - 1)
    for E in choices:
        t, b = Fnum(d, E)
        assert (b - y * 2**t) % q == 0
        nt += 1
    if y % 257 == 0 or y < 6:
        examples.append((d, min(choices)))
print("reserve lists checked", nt)
# Pair tests, decoding, physical source and bridge. Includes every pair of displacement types.
ex = examples + [(0, E) for E in regular[::281]]
for d, E in ex:
    for g, H in ex:
        t, b = Fnum(d, E)
        t2, b2 = Fnum(g, H)
        B = 2**t2 * b + q * b2
        c1 = b * inv(t, q) % q
        z1 = (b - 2**t * c1) // q
        c2 = (z1 + b2 * inv(t2, q)) % q
        assert (B - 2 ** (t + t2) * c1 - q * 2**t2 * c2) % q**2 == 0
        val = (
            Fr(B, 2 ** (t + t2))
            - Fr(2**0 - 2**d, 3 * 2**d)
            - Fr(q * (1 - 2**g), 3 * 2 ** (g + t))
        )
        for i, v in reversed(
            list(
                enumerate(
                    [d + x for x in accumulate(E)] + [t + g + x for x in accumulate(H)]
                )
            )
        ):
            assert val.denominator == 2**v
            val -= Fr(3**i, 2**v)
        assert not val
        n = L + 1
        D = n + 1
        root = (1 + 3 * B * inv(t + t2, 3**D)) * inv(1, 3**D) % (3**D)
        assert root % 3 == 2
        W = (1 + d,) + E[:-1] + (E[-1] + g,)
        assert len(W) == n and sum(W) == 1 + t + g and max(W) <= A
        z = root
        for e in W:
            z = step(z, e)
            assert z % 3
        for trit in range(3):
            z1 = z + trit * 3 * 2 ** sum(W)
            dlist = [e for e in range(1, 7) if (2**e * z1) % 9 == 7]
            assert len(dlist) == 1
            z2 = step(z1, dlist[0])
            assert z2 % 3 == 2
            assert (2 ** dlist[0] * z1 - 1) % 9 == 6
print("paired blocks and bridge checked", len(ex) ** 2)


# Complementary lower cut, minimax for n=1..6 with all labels by primitive root cycle.
@lru_cache(None)
def cost(x, n):
    if not n:
        return 0
    c = 4 * n
    for e in range(1, min(2 * 3**n, c) + 1):
        if e >= c:
            break
        if (2**e * x) % 9 in [4, 7]:
            c = min(c, e + cost(step(x, e) % 3**n, n - 1))
    return c


# Use an independent bottom-up search through 10 levels without a period cut.
# A legal label <=4 is always available at each step, so 4n is an upper bound.
prev = [0, 0, 0]
for n in range(1, 11):
    Q = 3**n
    dp = [0] * (3 * Q)
    for x in range(1, 3 * Q):
        if x % 3 == 0:
            continue
        best = 4 * n
        for e in range(1, best):
            if e + n - 1 >= best:
                break
            if (x << e) % 9 in (4, 7):
                best = min(best, e + prev[((x << e) - 1) // 3 % Q])
        if n <= 6:
            assert best == cost(x, n)
        dp[x] = best
    ans = max(dp)
    assert ans**ans > 3**n * n**n * (ans - n) ** (ans - n)
    print(
        "minimax",
        n,
        ans,
        Fr(ans, n),
        "first worst residue",
        dp.index(ans),
        "count",
        dp.count(ans),
    )
    prev = dp
