"""Rational endpoint checks for CutTailStrong.lean. Python 3, standard library."""

from fractions import Fraction as F

LINES = [
    (0, 200000),
    (64300, 167850),
    (76500, 148330),
    (79920, 138412),
    (81060, 132883),
    (81500, 129363),
    (81660, 127123),
]
# Each string gives the line indices for the child denominators.
# Four indices use the gap-1/gap-3 overlap bound, five the ordinary bound.
CERT = [
    (F(1, 2), "0124"),
    (F(27, 32), "2456"),
    (F(8, 5), "12356"),
    (F(43, 16), "13466"),
    (F(29, 10), "23566"),
    (F(145, 32), "24566"),
    (F(97, 20), "34666"),
    (F(237, 32), "35666"),
    (F(8), "46666"),
    (F(415, 32), "56666"),
    (F(23), "66666"),
]


def line(i, u, v):
    a, b = LINES[int(i)]
    return a * u + b * v


def endpoint(u, v, digits):
    scale = max(line(i, u, v) for i in range(len(LINES)))
    base, slope = LINES[0][1], LINES[-1][0]
    terms = [(1, 32 * slope * u)]
    if len(digits) == 4:
        # Class 2 or 8 mod 9. The other terms for gaps 3 then 2,
        # and gaps 3 then at least 4, use separate denominators.
        terms.extend(
            [
                (F(1, 3), base * v),
                (9, line(digits[1], 32 * u - 7 * v, 9 * v)),
                (F(3, 64), slope * (8 * u - v)),
            ]
        )
        digits = "-" + digits[0] + "-" + digits[2:]
    assert len(digits) == 5
    for gap, i in enumerate(digits, 1):
        if i != "-":
            terms.append((3, line(i, (2**gap) * u - v, 3 * v)))
    assert scale > 0 and all(q > 0 for _, q in terms)
    return scale**2 * sum(F(p, q * q) for p, q in terms)


def check():
    assert CERT[0][0] == F(1, 2)
    cap, tail = LINES[0][1], LINES[-1][0]
    assert max(a + 2 * b for a, b in LINES) == 2 * cap
    assert all(a >= 0 and b > 0 for a, b in LINES)
    assert 2 * LINES[-1][1] >= 3 * tail
    assert 2 * cap**2 < 12 * tail**2
    for i, (x, digits) in enumerate(CERT):
        l = endpoint(x, 1, digits)
        if i + 1 < len(CERT):
            y = CERT[i + 1][0]
            assert y > x
            r = endpoint(y, 1, digits)
        else:
            r = endpoint(1, 0, digits)
        assert max(l, r) <= 1
        print(x, digits, "endpoint test passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires Python assertions")
    check()
