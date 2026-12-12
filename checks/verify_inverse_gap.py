"""Reproduce the small depth costs and the two dyadic growth tests."""


def cost(y, n):
    if n == 0:
        return 0
    # n legal moves of at most four steps always suffice.
    choices = []
    for a in range(1, 4 * n + 1):
        z, r = divmod((1 << a) * y - 1, 3)
        if r == 0 and z % 3:
            choices.append(a + cost(z, n - 1))
    return min(choices)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    f = 0
    w = 0
    for n, expected in enumerate((4, 7, 10, 12, 14), start=1):
        w = max(cost(y, n) for y in range(3**(n+1)) if y % 3)
        f = 3*f + (1 << w)
        assert w == expected and f < 32 * (1 << w)
        print("depth", n, "cost", w)

    assert 96**65 < 31**65 * 2**106
    assert (106*215 + 154)*10**6 < 65*1641794*215
    assert (106*125 + 89)*10**6 < 65*1641794*125
    v = 33
    for i in range(55):
        assert v**55 < 64**55 * (1 << (89 * i))
        v = 3 * v + (1 << ((3*v//31).bit_length() - 1))
    assert v == 20397238872739723526417794757
    assert v < 33 * (1 << 89)
    assert (89 * 58 + 3 * 55) * 10**6 < 1641794 * 55 * 59
    print("growth tests passed, final value", v)


if __name__ == "__main__":
    main()
