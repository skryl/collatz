"""Exact constants for the inverse tail and the resulting lengths of clean runs."""

from fractions import Fraction as Q

from verify_phases import times


def scaled(t, clipped):
    """Upper bound on the transferred tail divided by its proposed majorant."""

    def term(q):
        return 3 / (q + (23 - 9 * q) * t) ** 2

    first = 1 / (675 * t**2) if clipped else term(2)
    return first + sum(term(2**e) for e in range(2, 6)) + 1 / (32 - 288 * t) ** 2


def scalar():
    print("t clipped transfer_ratio")
    for t, clipped in [
        (Q(0), False),
        (Q(1, 20), False),
        (Q(1, 20), True),
        (Q(1, 15), True),
    ]:
        ratio = scaled(t, clipped)
        assert ratio <= 1
        print(t, int(clipped), ratio)
    assert scaled(Q(1, 20), False) == scaled(Q(1, 20), True)
    assert (3 * 8192 + 1) ** 147 < 2**233 * 8192**147
    # Paper extension through depth 1.0971 log_3 U.
    assert 3**7 * 10**120 < 1468901**20
    assert 2**27 * 10**120 > 2549121**20
    assert Q(971, 10000) * Q(27, 20) < Q(1311, 10000)
    assert 1468901**10000 * 3**1311 < 1549121**10000 * 2**1311


def rates():
    t, _ = times(8193)
    print("initial(8194)", sum(t), "waitTime(8194)", max(t))
    print("M upper_density maximal_length_from_this_estimate")
    for M in (8194, 2**35, 2**35 + 2**20):
        rho = Q(233 * 225, 147 * 4 * (8 * M + 11))
        width = (rho.denominator - 1) // rho.numerator
        assert width * rho < 1 <= (width + 1) * rho
        if M == 8194:
            assert width == 735 and 1 - width * rho > Q(1, 2100)
        else:
            assert rho < Q(32436, 10**14)
        print(M, rho, width)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires Python assertions")
    scalar()
    rates()
