"""Independent arithmetic replay of eight-step jumps and the first-drop range."""

from fractions import Fraction as F
from math import prod
from pathlib import Path
from re import findall


def step(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def eighth(n):
    for _ in range(8):
        n = step(n)
    return n


def main():
    if not __debug__:
        raise RuntimeError("Verification requires Python assertions")
    level = 24
    source = Path(__file__).resolve().parents[1] / "formal/Collatz/DropVerify.lean"
    text = source.read_text()
    tables = findall(r"0x[0-9a-f]+", text)
    assert len(tables) == 2
    assert "sweep 0 " + str(level - 8) + " 8 = true" in text
    value = [eighth(n) for n in range(256)]
    slope = [eighth(n + 256) - value[n] for n in range(256)]
    for row, raw in zip((slope, value), tables):
        assert all(0 <= x < 8192 for x in row)
        assert int(raw, 16) == sum(x << (13 * i) for i, x in enumerate(row))

    largest = 0
    first = None
    count = 1
    assert step(2) < 2
    for start in range(3, 2**level + 2):
        n = start
        jumps = 0
        while n >= start:
            i = n & 255
            n = value[i] + slope[i] * (n >> 8)
            jumps += 1
            assert jumps <= 128
        if jumps > largest:
            largest, first = jumps, start
        count += 1
    print("positive starts through", count + 1)
    print("maximum eight-step blocks needed for starts above 2", largest)
    print("first start attaining maximum", first)
    rho = F(233, 147) * F(225, 32 * (2**level + 2) + 44)
    L = (rho.denominator - 1) // rho.numerator
    assert L == 1505389 and 1 - L * rho > F(1, 3700000)
    print("upper density", rho, "run length", L)
    cycle(2**level)


def cycle(M):
    """Rational comparison with every possible position of the least odd input."""
    K = 10**4
    B = 22400000

    def weight(i):
        h = abs(i)
        P = 2 ** ((3**h).bit_length() - 1)
        assert P <= 3**h <= F(3 * M + 1, M) ** h < 2 * P
        assert not h or P < 3**h
        w = F(P, 3**h) if i >= 0 else F(3 * M + 1, M) ** h / (2 * P)
        return -(-K * w // 1)

    costs = [prod(3 * M * K + weight(i - j) for i in range(12)) for j in range(12)]
    assert max(costs) * B**12 <= ((3 * B + 1) * M * K) ** 12
    p, q, r, s = 12941, 20511, 665, 1054
    assert (3 * B + 1) ** p < 2**q * B**p and 2**s < 3**r
    assert q * r - p * s == 1
    print(
        "least odd positions checked",
        len(costs),
        "largest product at",
        costs.index(max(costs)),
    )
    print("effective height for twelve odd inputs", B)
    print("period minima (odd, shortcut, ordinary)", p + r, q + s, p + q + r + s)
    print("simultaneous denominator", (q + s) * (p + q + r + s))


if __name__ == "__main__":
    main()
