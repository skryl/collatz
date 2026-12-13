"""Exact finite checks for the closed interval [M, 3M] in notes/Corridor.md."""

from argparse import ArgumentParser


def step(n):
    return (3 * n + 1) >> 1 if n & 1 else n >> 1


def first_exit(wall, n, t=0):
    upper = 3 * wall
    deadline = 2 * (2 * wall).bit_length() + 1
    while wall <= n <= upper:
        assert t < deadline, (t, wall.bit_length())
        n = step(n)
        t += 1
    return t, "high" if n > upper else "low"


def candidates(width):
    """Lift the single permissible residue one bit at a time."""
    r, carry, scale = 0, 0, 1
    for k in range(width):
        if k:
            yield k + 1, (1 << k) + r, carry + scale
        odd = scale.bit_length() <= k + 1
        high = (carry & 1) ^ odd
        if high:
            r += 1 << k
            carry += scale
        assert (carry & 1) == odd
        carry = step(carry)
        if odd:
            scale *= 3
        assert 0 <= carry < scale


def direct(max_width, max_wall):
    for width, candidate, height in candidates(max_width):
        living = []
        for n in range(1 << (width - 1), 1 << width):
            t, _ = first_exit(n, n)
            if t >= width:
                living.append(n)
        assert living == [candidate]
        x = candidate
        for _ in range(width - 1):
            x = step(x)
        assert x == height
    for wall in range(2, max_wall + 1):
        k = (2 * wall).bit_length()
        survivors = sum(first_exit(wall, n)[0] > k for n in range(wall, 3 * wall + 1))
        assert survivors <= k + 1


def records(width):
    best = -1
    print("bits,first_exit,exit_minus_bits,side")
    for bits, n, height in candidates(width):
        t, side = first_exit(n, height, bits - 1)
        if t - bits > best:
            best = t - bits
            print(bits, t, best, side, sep=",", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=100_000)
    parser.add_argument("--direct", type=int, default=18)
    parser.add_argument("--wall", type=int, default=512)
    args = parser.parse_args()
    if not (2 <= args.direct <= args.bits <= 10**15) or args.wall < 2:
        parser.error("require 2 <= direct <= bits <= 10^15 and wall >= 2")
    if not __debug__:
        parser.error("use Python with assertions enabled")
    direct(args.direct, args.wall)
    records(args.bits)
