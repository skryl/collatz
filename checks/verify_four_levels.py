"""Check the four-level Collatz holding-time savings using integer arithmetic."""
from fractions import Fraction


def saving(offset):
    """Guaranteed integer saving for the next even-odd pair."""
    if offset % 4:
        return 3
    if offset % 8:
        return 2
    return 0


def score8(i, u):
    """Eight times a lower bound for the expected saving at levels i-2,i-3."""
    a, b = 3**(i-1), 3**(i-2)
    total = 0
    for v in (2*u, (12*u + 1 - 3**i)//2):
        assert v % 4 == 2
        for offset in (v//2, (3*v + 1 - 3**i)//2):
            assert offset % 2
            y = (offset - a)//2
            if y % 2:
                total += 2*saving((y-b)//2)
            else:
                odd = [z for z in (y//2, (3*y + 1 - a)//2) if z % 2]
                assert len(odd) == 1
                total += saving((odd[0]-b)//2)
    return total


if __name__ == "__main__":
    assert pow(3, 64, 256) == 1
    minima = [min(score8(i, u) for u in range(1, 64, 2))
              for i in range(4, 65, 4)]
    assert minima == [9, 3, 9, 7, 6, 7, 10, 6, 9, 3, 9, 7, 8, 6, 12, 6]
    rate = 4 - Fraction(sum(minima), 8*64)
    assert rate == Fraction(1931, 512) < Fraction(378, 100)
    print("Minima, in eighths, for i = 4, 8, ..., 64", minima)
    print("Sum in eighths", sum(minima))
    print("Mean upper coefficient", rate, "=", float(rate))
