"""Exact integer checks for the factorial quotient in the charged slide."""
from fractions import Fraction
from math import prod

# Each row gives lower endpoint, upper endpoint, H, A, w, J,
# and the lists of factorial indices P, Q. Q contains one extra A.
ROWS = (
    (0, 600, 5040, 1869, 24, 926,
     [1, 3, 8, 20, 21, 30, 45, 48, 70, 112, 168, 280, 420, 630, 1008, 2520],
     [1869, 15, 24, 40, 56, 90, 140, 210, 336, 504, 840, 1260]),
    (600, 832, 5040, 1833, 22, 1022,
     [1, 1, 2, 2, 2, 2, 3, 5, 5, 7, 8, 12, 12, 12, 12, 16, 18, 18, 20, 30, 30, 30, 42, 42, 45,
      63, 70, 70, 105, 112, 120, 168, 180, 252, 420, 630, 1008, 2520],
     [1833, 6, 6, 6, 10, 10, 10, 14, 14, 15, 15, 24, 24, 35, 35, 36, 40, 56, 60, 60, 84, 90,
      126, 126, 210, 210, 336, 504, 840, 1260]),
    (832, 895, 8400, 3017, 21, 1603,
     [1, 1, 1, 1, 1, 5, 5, 6, 6, 7, 7, 8, 8, 12, 12, 20, 20, 20, 20, 20, 28, 28, 30, 30, 42, 48,
      48, 48, 50, 50, 50, 70, 70, 70, 80, 112, 120, 120, 120, 168, 168, 175, 200, 280, 280, 300,
      420, 420, 700, 700, 1050, 1680, 4200],
     [3017, 4, 10, 10, 10, 16, 16, 24, 24, 24, 24, 25, 25, 25, 40, 40, 40, 40, 56, 56, 60, 60,
      60, 84, 100, 100, 140, 140, 140, 140, 150, 210, 210, 240, 336, 350, 350, 560, 840, 840,
      1400, 2100]),
    (895, 1000, 12600, 4493, 21, 2579,
     [1, 1, 1, 1, 1, 2, 3, 3, 3, 5, 5, 5, 7, 8, 8, 8, 9, 12, 12, 12, 12, 12, 18, 18, 18, 18, 21,
      21, 28, 30, 30, 30, 30, 30, 42, 42, 42, 42, 45, 72, 72, 75, 75, 75, 75, 100, 105, 105,
      105, 120, 140, 168, 175, 180, 180, 180, 252, 252, 252, 300, 420, 420, 450, 630, 630, 1050,
      1050, 1575, 2520, 6300],
     [4493, 6, 6, 6, 6, 10, 10, 14, 14, 15, 15, 15, 15, 20, 24, 24, 25, 35, 35, 35, 36, 36, 36,
      36, 40, 60, 60, 60, 84, 84, 84, 84, 90, 90, 90, 126, 126, 150, 150, 150, 200, 210, 210,
      210, 225, 315, 350, 360, 504, 525, 525, 840, 1260, 1260, 2100, 3150]),
)


def verify(row):
    lo, hi, h, a, w, j, positive, negative = row
    s, loss = sum(positive), len(negative) + 1
    assert h <= s == sum(negative)
    assert negative[0] == a and a % 2 and 0 < 2*a < h and w > 0
    assert all(k > 0 and h % k == 0 for k in positive + negative[1:])
    for i in range(h):
        score = sum(i*k // h for k in positive) - sum(i*k // h for k in negative[1:])
        b = ((h-2*a)*(i+1)-1) // h
        assert score <= max(a*i // h, (i-b) // 2)
    assert 2**j * prod(k**k for k in negative) <= prod(k**k for k in positive)
    p = h-a
    t = (3**(4*p)-1).bit_length()
    m = (9**p * (7*6)**a * 104**h // (13**(2*a) * 8**a * 110**h)).bit_length() - 1
    e = (8**p * (w*(w+1))**a // (w+9)**h).bit_length() - 1
    assert t >= 6*p and 3**(4*p) <= 2**t
    assert m >= 0 and 2**m * 13**(2*a) * 8**a * 110**h <= 9**p * (7*6)**a * 104**h
    assert e >= 0 and 2**e * (w+9)**h <= 8**p * (w*(w+1))**a
    g = Fraction(j) - Fraction(s*loss, 20000)
    assert g > 0
    for d in [lo, hi]:
        r = Fraction(100 * (4492+d), 317*p) - Fraction(2, 100000)
        assert r > 0
        assert g*r >= Fraction(15*loss, 100000)
        assert (m+g)*r >= d + Fraction(15*loss+3, 100000)
        assert (e+g)*r >= 1002 + Fraction(15*loss+t+13, 100000)
    print(lo, hi, h, a, p, t, w, m, e, j, s, loss)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    print('low high H A p T w M E J S loss')
    stop = 0
    for item in ROWS:
        assert item[0] == stop < item[1]
        verify(item)
        stop = item[1]
    assert stop == 1000
