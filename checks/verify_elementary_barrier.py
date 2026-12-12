"""Independent exact arithmetic and small-period tests for the Lean barrier proof."""

from fractions import Fraction as F
from math import comb


def log_bounds(x):
    """The first 40 terms of twice atanh plus a geometric tail for x in [1,3]."""
    assert 1 <= x <= 3
    z = (F(x) - 1) / (x + 1)
    lo = 2 * sum(z**j / j for j in range(1, 80, 2))
    return lo, lo + 2 * z**81 / (81 * (1 - z**2))


def rates():
    a, b = F("1.709000051"), F("1.402309577")
    c, d = F("1.075989625"), F("1.047294122")
    assert a**41 >= 3**20 and b**41 <= 2**20 and F("1.23") ** 41 >= 2**12
    assert c**15 >= 3 and d**15 <= 2
    z = (1 + a) / b
    u = F(".5024")
    assert (1 + ((a - 1) / (a + 1)) ** 4) / 2 <= u
    segment = (1 + a * c) / ((1 + a) * d)
    assert segment >= 1
    assert F("1.23") * segment**973 <= F(".69") * d**26
    assert F("1.23") ** 4 * 2**29 * u**1946 * z**2000 <= F(".69") ** 4
    assert F(".69") <= F(".999982") ** 20200
    assert z * F(".999982") <= 2 * F(".9658893")
    assert F(".9658895") ** 1950 <= F(".9659067") ** 1951 <= F(".96588952") ** 1950
    log2, log2hi = log_bounds(2)
    log3, log3hi = log_bounds(3)
    r = F(".96588952")
    beta = F(".0500699")
    assert log_bounds(1 / r)[0] > beta * log2hi
    x = F(".63092976")
    assert F(1, 2) < log2 / log3hi < log2hi / log3 < x
    h_lo = x * log_bounds(1 / x)[0] + (1 - x) * log_bounds(1 / (1 - x))[0]
    assert 1 - h_lo / log2hi < F(".0500445") < beta
    print("Two tilts, fourth moment, geometric rates and final exponent passed")
    print("1 - H_2(log_3(2)) < 0.0500445 < 0.0500699")


def pade():
    assert 4 * 32**5 * 17**14 <= 9**9 * 16**14
    assert 4 * 24**14 <= 8**9 * 16**5 * 15**5
    for scale in range(1, 41):
        n, r = 14 * scale, 5 * scale
        main = sum(comb(n, i) * comb(2 * r - i, r) * 8 ** (r - i) for i in range(r + 1))
        rem = sum(
            comb(n, i) * comb(i - r - 1, r) * 8 ** (n - i) for i in range(r + 1, n + 1)
        )
        coeff = sum(
            (-1) ** i * comb(n, i) * 9 ** (n - i) * comb(2 * r - i, r)
            for i in range(r + 1)
        )
        assert coeff == 8 ** (n - r) * main + (-1) ** r * rem
        assert coeff % 9 ** (n - r) == 0
        assert 0 < main * 4**scale <= 9 ** (n - r)
        assert 0 <= rem * 4**scale <= 8 ** (n - r)
    print("Pade coefficient identities and size bounds passed at scales 1 through 40")


def trajectory(x, n):
    states, counts = [x], [0]
    for _ in range(n):
        odd = x % 2
        x = (3 * x + 1 if odd else x) // 2
        states.append(x)
        counts.append(counts[-1] + odd)
    return states, counts


def blocks():
    tests = 0
    for k, p, u in [(7, 3, 2), (9, 4, 3), (11, 5, 4)]:
        for start in range(1, 2**k + 1):
            states, counts = trajectory(start, k + p)
            for cut in range(u, k - u + 1):
                edges = [0, u, cut, cut + u, k, k + p]
                total = high = 0
                for i, j in zip(edges, edges[1:]):
                    w = j - i
                    x = states[i] % 2**w
                    loc, count = trajectory(x, w)
                    assert count[w] == counts[j] - counts[i]
                    offset = 2**w * loc[w] - 3 ** count[w] * x
                    assert offset == 2**w * states[j] - 3 ** count[w] * states[i]
                    assert 0 <= offset < 3**w
                    mod = 2 ** (k + p - i)
                    residue = -offset * pow(3 ** counts[j], -1, mod) % mod
                    total += residue * 2**i
                    high += residue // 2 ** (k - i)
                q, n = divmod(total, 2 ** (k + p))
                assert n == start and 0 <= q < 5
                assert 0 <= 2**p * q + 1 - high < 6
                tests += 1
    print(f"Five-block identities and rounding checked for {tests} start and cut pairs")


def energy():
    # Integer weights common to all four copies. Compare the full distribution
    # of the signed sum modulo the period to the fourth moment bound.
    a, b = 1709000051, 10**9
    for u in range(1, 9):
        modulus = 2**u
        counts = [trajectory(x, u)[1][-1] for x in range(modulus)]
        weight = [a**t * b ** (u - t) for t in counts]
        assert sum(weight) == (a + b) ** u
        difference = [
            sum(w * weight[(x - j) % modulus] for x, w in enumerate(weight))
            for j in range(modulus)
        ]
        four = [
            sum(w * difference[(j - x) % modulus] for x, w in enumerate(difference))
            for j in range(modulus)
        ]
        assert sum(four) == (a + b) ** (4 * u)
        assert max(four) * 10000**u <= (5024 * (a + b) ** 4) ** u
    print("All signed four-copy residues checked through 8 bits")


def schedule():
    assert 300000 * 9**104 <= 8 * 10**104
    for r in range(10000000, 10100000):
        q = r + r // 1750
        assert q - r <= 21 * (r // 35000)
        assert 21 * (q + q // 20) <= 24 * r
        assert 8 * (r + r // 1950) < 300000 * (q + 1 - r - r // 1950)
    print("Budget and rounding checked on 100000 successive target ranks")


if __name__ == "__main__":
    rates()
    pade()
    blocks()
    energy()
    schedule()
