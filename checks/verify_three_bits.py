"""Integer certificates for the three-bit inverse gap estimate."""

def table(q, p, denominator):
    """Check an entire q-step table including bounds needed at a restart."""
    a, b, k = 16, 16, 0
    for i in range(q):
        u = 1 << k
        assert 16*u <= a < 40*u and a <= 2*b <= 2*a
        assert a**q <= (32**q << (p*i))
        x = max(3*a + 2*u, 3*b + 4*u)
        if 64*u <= x:
            a, b, k = x, 3*a + 2*u, k+2
        else:
            a, b, k = 3*a + 2*u, 3*a + u, k+1
    assert k <= p and b <= a <= 16 << p
    assert (q*1641794 - 10**6*p)*denominator > (3*q-p)*10**6
    print(q, p, denominator, a, b, k)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    f = 0
    for w in (4, 7, 10, 12, 14):  # Verify these independently in verify_inverse_gap.py.
        f = 3*f + (1 << w)
        assert f < 16 << w
    table(53, 87, 4774)
    table(131, 215, 2373)


if __name__ == "__main__":
    main()
