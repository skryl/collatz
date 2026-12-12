"""Exact rational certificate for the ternary launch bound and parity survival."""

from fractions import Fraction as F
from math import comb

S, X, E, D = 128, 16, 14, 64
C, b = F(37, 10), F(8, 5)
K = 9 * 10**18


def ceil(x):
    return -(-x.numerator // x.denominator)


def price():
    assert b > F(1, 3) and E % 2 == 0 and 2 ** (E + 1) >= (3 * X + 1) * S
    assert sum(F(3, (2**e * X + 3 * b - 1) ** 2) for e in range(1, E + 1)) + F(
        1, (2**E * X) ** 2
    ) <= F(1, (X + b) ** 2)
    W = S * X
    lookup = []
    for i in range(1, W):
        for y in (1, 2):
            subsidy = F((12 if y == 2 else 3) * C * S * S, 5 * (2**E * i) ** 2)
            child = []
            for e in range(3 - y, E + 1, 2):
                j = (2**e * i - S) // 3
                if j < 0:
                    subsidy += 1
                elif j >= W:
                    subsidy += C / (F(j, S) + b) ** 2
                else:
                    child.append((j, e))
            lookup.append(
                (
                    i,
                    y,
                    ceil(K * subsidy),
                    [j for j, e in child],
                    [
                        [(j, ((y0 * 2**e - 1) // 3) % 3) for j, e in child]
                        for y0 in range(y, 9, 3)
                    ],
                )
            )
    p = [2 * K // 3] * W
    for _ in range(D):
        v = [[0, K, K] for _ in p]
        for i, y, u, js, _ in lookup:
            v[i][y] = min(K, u + sum(p[j] for j in js))
        z = [0] * W
        for i, y, u, _, leads in lookup:
            for row in leads:
                z[i] += min(K, 3 * u + sum(v[j][r] for j, r in row))
        for i in range(1, W):
            p[i] = min(p[i], (sum(v[i]) + 2) // 3, (z[i] + 8) // 9)
    ratios = [
        F(p[i], K) * (b + F(i + 1, S)) ** 2 for i in range((2 * X - 1) * S // 3, X * S)
    ]
    print("price test in 1e-10", ceil(10**10 * max(ratios)), ceil(10**10 * C))
    assert max(ratios) <= C


def survival(M, t, r):
    """Expected rth power of the running minimum from Spitzer's recursion."""
    d = [0]
    h = [1]
    for n in range(1, t + 1):
        d.append(
            sum(
                comb(n, j) * min((2 * M) ** n, (3 * M + 1) ** j * M ** (n - j)) ** r
                for j in range(n + 1)
            )
        )
        total = sum(d[i] * h[n - i] for i in range(1, n + 1))
        assert total % n == 0
        h.append(total // n)
    return F(h[t], 2**t * (2 * M) ** (t * r))


def coefficient(m):
    M, t = 2**m, m - 3
    r = F(2**t, M)
    assert r == F(1, 8)
    assert (3 * M + 1) ** 147 < M**147 * 2**233
    A, B = survival(M, t, 1), survival(M, t, 2)
    h = F(2, 3) * A + F(5, 7) * r * B
    bound = F(9, 8) * C * h / M
    target = bound * F(233, 147)
    places = {13: 10, 18: 11, 24: 14, 35: 16, 71: 28}[m]
    expected = {
        13: (953539, 1511391),
        18: (198399, 314469),
        24: (2019684, 3201268),
        35: (49111, 77842),
        71: (104425, 165516),
    }
    assert (ceil(bound * 10**places), ceil(target * 10**places)) == expected[m]
    if m == 35:
        assert 128465352894 * F(77842, 10**16) < 1
    print(
        "m",
        m,
        "A, B in 1e-10",
        ceil(A * 10**10),
        ceil(B * 10**10),
        "binary, odd in 1e-" + str(places),
        ceil(bound * 10**places),
        ceil(target * 10**places),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires Python assertions")
    price()
    for m in (13, 18, 24, 35, 71):
        coefficient(m)
