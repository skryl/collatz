"""Exact arithmetic and translated examples for the joint slope proof."""

from fractions import Fraction as F
from math import comb

from verify_elementary_barrier import log_bounds, trajectory


def powers():
    a, b, c, d = map(F, ("1.679992177", "1.387244633", "1.129830964", "1.080059738"))
    assert a**36 >= 3**17 and b**36 <= 2**17
    assert c**9 >= 3 and d**9 <= 2
    assert F("1.482") ** 180 >= 2**102
    z = (1 + a) / b
    r = (1 + a * c) / ((1 + a) * d)
    assert 1 <= r <= F("1.001229")
    assert F("1.482") * r**2000 <= F(".043") * d**78
    assert F(".043") <= F(".9997765") ** 14014
    assert z * F(".9997765") <= 2 * F(".965725")

    a, b = F("1.709000051"), F("1.402309577")
    z = (1 + a) / b
    assert a**41 >= 3**20 and b**41 <= 2**20
    assert F("1.501") ** 41 >= 2**24
    assert F("1.43") ** 100 >= 2**51
    assert (
        F("1.501") ** 4 * 2**79 * F("1.43") * (F(".5005") * z) ** 2000 <= F(".071") ** 4
    )
    assert F(".071") <= F(".9998118") ** 14014
    assert z * F(".9998118") <= 2 * F(".965725")
    print("Both joint tilt and regular fourth-moment comparisons passed")


def deadline():
    base = F(".9657251")
    prior = F(".9659067")
    assert prior**185 <= base**184
    assert 1380 * 9**49 <= 8 * 10**49
    assert (1 + F(1, 184)) * (1 + F(1, 1380)) < 1 + F(1, 162)
    for r in range(10000000, 10100000):
        q = r + r // 162
        assert q - r <= 73 * (r // 11750)
        assert 73 * (q + q // 14) <= 79 * r
        assert r + r // 184 < 1380 * (q + 1 - r - r // 184)
    log2, log2_hi = log_bounds(2)
    beta = F(".0503155")
    assert log_bounds(1 / F(".96572511"))[0] > beta * log2_hi
    assert 1 - F(".9496845") == beta
    assert beta - F(".0500445") > F(1, 3700)
    a = F(21374, 22500) + F(1126, 22500) * F(7, 20) ** 7
    for e in map(F, (".94999", ".94991", ".94983", ".94975")):
        assert a < e
        a = e * F(".999915")
    lo, hi = log_bounds(2 * base)
    assert a * log2_hi < lo and hi < F(".949685") * log2
    assert 7 * 14 + 4 * 15 == 158
    print("Clock, slope iteration, power sums and entropy gain passed")


def coefficients():
    assert 2 ** (11 + 97) * 17**57 <= 9**36 * 16**57
    assert 2**11 * 29**57 <= 8**38 * 21**19 * 20**21
    for l in range(1, 17):
        n, r, s = 57 * l, 21 * l, 19 * l
        main = sum(comb(n, i) * comb(r + s - i, r) * 8 ** (s - i) for i in range(s + 1))
        rem = sum(
            comb(n, i) * comb(i - s - 1, r) * 8 ** (n - i) for i in range(s + 1, n + 1)
        )
        direct = sum(
            (-1) ** i * comb(n, i) * 9 ** (n - i) * comb(r + s - i, s)
            for i in range(r + 1)
        )
        assert direct == 8 ** (n - s) * main + (-1) ** r * rem
        assert direct % 9 ** (n - r) == 0
        assert 0 < main * 2 ** (11 * l) <= 9 ** (n - r)
        assert 0 <= rem * 2 ** (11 * l) <= 8 ** (n - s)
    print("Asymmetric Pade identity and size bounds passed at scales 1 to 16")


def excess(q, length):
    # The least nonnegative integer d with 3^q <= 2^(length+d).
    return max(0, (3**q - 1).bit_length() - length)


def translated():
    cases = wraps = 0
    for k, p in [(5, 2), (8, 3), (10, 4)]:
        period = 1 << (k + p)
        for lo in (
            0,
            1,
            period - (1 << (k - 1)),
            period - 1,
            5 * period + 11,
            10**80 + 75,
        ):
            heads = {lo // 2**k % 2**p, (lo // 2**k + 1) % 2**p}
            for x in range(lo, lo + 2**k):
                states, counts = trajectory(x, k + p)
                head = x // 2**k % 2**p
                wraps += int(head != lo // 2**k % 2**p)
                assert head in heads
                g = max(
                    0, max(i - (3**q).bit_length() + 1 for i, q in enumerate(counts))
                )
                assert all(2**i <= 3**q * 2**g for i, q in enumerate(counts))
                for cut in range(p, k - p + 1):
                    edges = [0, p, cut, cut + p, k, k + p]
                    total = high = 0
                    for i, j in zip(edges, edges[1:]):
                        v = j - i
                        q = counts[j] - counts[i]
                        b = 2**v * states[j] - 3**q * states[i]
                        assert 0 <= b < 3**v
                        residue = (
                            -b
                            * pow(3 ** counts[j], -1, 2 ** (k + p - i))
                            % 2 ** (k + p - i)
                        )
                        total += 2**i * residue
                        high += residue // 2 ** (k - i)
                        if v == p:
                            d = max(
                                excess(counts[j] - counts[t], j - t)
                                for t in range(i, j + 1)
                            )
                            assert b <= p * 2 ** (p + d)
                            if i == 0:
                                assert b <= p * 3**q * 2**g
                    q, r = divmod(total, period)
                    assert r == x % period and q < 5
                    assert 0 <= q * 2**p + head - high < 5
                    costs = [(counts[p] - counts[t], p - t) for t in range(p + 1)]
                    other = [
                        (counts[cut + p] - counts[t], cut + p - t)
                        for t in range(cut, cut + p + 1)
                    ]
                    d1 = max(excess(*pair) for pair in costs)
                    d2 = max(excess(*pair) for pair in other)
                    joint = max(
                        excess(q + s, u + v) for q, u in costs for s, v in other
                    )
                    assert d1 + d2 <= joint + 1
                    cases += 1
    print(
        f"Checked {cases} translated start and cut pairs, including {wraps} changes of high digits"
    )


if __name__ == "__main__":
    powers()
    deadline()
    coefficients()
    translated()
