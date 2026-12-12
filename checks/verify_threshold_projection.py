#!/usr/bin/env python3
"""Finite deterministic audit of multi-stage Collatz slope projection.

Run python verify_threshold_projection.py (Python 3.8+, standard library).
Use the shortcut map T(n)=n/2 on evens and (3n+1)/2 on odds. An initial
slope c=3**s / 2**t satisfies 1/(2Q)<c<=1/Q. Keep the anchor n fixed.
Restart at y=floor(c*n)+d; stop on the first local time u for which the
combined slope is <=1/(QW). All calculations and comparisons are integer.
"""

from collections import Counter


def check(ok, context):
    if not ok:
        raise AssertionError(context)


def floor_log3_integer(integer):
    """floor(log_3(integer)) for positive integer, by binary search."""
    low, high = 0, integer.bit_length()
    while high - low > 1:
        mid = (high + low) // 2
        if 3**mid <= integer:
            low = mid
        else:
            high = mid
    return low


def helper_exponent(t, s, q, width):
    """Ceiling of log_2((3**s / 2**t) * q * width), including zero."""
    denominator = 1 << t
    numerator = 3**s * q * width
    ceiling_ratio = (numerator + denominator - 1) // denominator
    return (ceiling_ratio - 1).bit_length()


def projection(anchor, t, s, q, width, offset, stats, helper=False):
    power = 3**s
    denom = 1 << t
    center, remainder = divmod(power * anchor, denom)
    context = (anchor, t, s, q, width, offset, helper)
    check(denom < 2*q*power and q*power <= denom, context)
    check(0 <= offset < (2*width if helper else width), context)
    value = center + offset
    check(value >= 1, context)
    ell = helper_exponent(t, s, q, width)
    if helper:
        check(value % (1 << ell) == 0, context)
    extra_odds = 0
    u = 0
    while q * width * power > denom:
        if value % 2:
            value = (3*value + 1) // 2
            extra_odds += 1
            power *= 3
        else:
            value //= 2
        denom *= 2
        u += 1
        if u > 100000:
            raise RuntimeError(f"finite audit step limit reached for {context}")

    new_t = t + u
    new_s = s + extra_odds
    check(power == 3**new_s and denom == 1 << new_t, context)
    check(q*width*power <= denom < 2*q*width*power, context)
    # Taking the integer part of a real number >=1 leaves floor(log_3) unchanged.
    check(new_s == floor_log3_integer(denom // (q*width)), context)
    difference = value - (anchor * power // denom)
    check(0 <= difference < u+6, context)
    if helper:
        check(u == ell and extra_odds == 0, context)
        stats['helper trials'] += 1
        stats['helper outside ordinary window'] += offset >= width
    else:
        stats['ordinary trials'] += 1
    stats['zero elapsed steps'] += u == 0
    stats['landed exactly at threshold'] += q*width*power == denom
    stats['zero initial floor remainder'] += remainder == 0
    stats['maximal nonzero floor remainder'] += remainder > 0 and remainder == (1 << t)-1
    stats['strictly positive endpoint excess'] += difference > 0
    stats['longest elapsed time'] = max(stats['longest elapsed time'], u)
    stats['largest endpoint excess'] = max(stats['largest endpoint excess'], difference)
    stats['largest anchor bit length'] = max(stats['largest anchor bit length'], anchor.bit_length())
    return new_t, new_s, value


def check_window(anchor,t,s,q,width,stats):
    center = anchor * 3**s // (1<<t)
    for offset in range(width):
        projection(anchor,t,s,q,width,offset,stats)
    ell = helper_exponent(t, s, q, width)
    offset = (-center) % (1<<ell)
    projection(anchor,t,s,q,width,offset,stats,helper=True)


def initial_pairs(depth_limit, q):
    for t in range(depth_limit+1):
        for s in range(t+1):
            if q*3**s <= 1<<t < 2*q*3**s:
                yield t,s


def test_grid(stats):
    # Test every admissible (t,s) within these caps, whether or not it is the
    # first crossing along the anchor. Include all sites in each finite window.
    for depth_limit,q in [(4,1),(9,2),(12,3),(15,4),(17,7),(18,8),(19,9),
                          (20,15),(21,16),(22,17),(24,31)]:
        for t,s in initial_pairs(depth_limit,q):
            den,power = 1<<t,3**s
            anchors = {2*q,2*q+1,17*q+3,(1<<31)-1,(1<<89)+13}
            if den > 1:
                inv = pow(power,-1,den)
                # Multiples of the denominator, and residues giving fractional
                # parts 1/2^t and 1−1/2^t, even at large anchors.
                anchors.update((1<<100) + ((r*inv) % den) for r in (0,1,den-1))
            for width in (1,2,3,4,5,7,8,9,16,17):
                for anchor in sorted(anchors):
                    check_window(anchor,t,s,q,width,stats)
    # Force floor(c*n) just below, at, and just above a large power of two.
    for q in (1,3,13,32):
        t,s = next(initial_pairs(12,q))
        for m in (64,255,521):
            for sign in (-1,0,1):
                target = (1<<m)+sign
                anchor = ((target<<t)+3**s-1)//3**s
                check((3**s*anchor)//(1<<t) == target, (t,s,target))
                for width in (3,8,15,17,32,33):
                    check_window(anchor,t,s,q,width,stats)


def test_long_passages(stats):
    # Keep the linearized slope in [1,3) for L steps, then force a crossing.
    # This exercises accumulated intercepts that are much larger than a unit.
    for length in (16, 64, 256, 1024):
        power = denominator = 1
        bits = []
        for _ in range(length):
            odd = power < 2 * denominator
            bits.append(odd)
            if odd:
                power *= 3
            denominator *= 2
        while 2 * power > denominator:
            bits.append(False)
            denominator *= 2

        # Build a residue realizing these bits. The two lifts modulo 2^(i+1)
        # of an i-bit class have i-th iterates differing by the odd value 3^s.
        seed = terminal = 0
        modulus = power = 1
        for odd in bits:
            if (terminal % 2) != odd:
                seed += modulus
                terminal += power
            if odd:
                terminal = (3 * terminal + 1) // 2
                power *= 3
            else:
                terminal //= 2
            modulus *= 2
        new_t, new_s, value = projection(seed,0,0,1,2,0,stats)
        check((new_t,new_s,value) == (len(bits),sum(bits),terminal), ('long passage', length))
        excess = value - seed * power // modulus
        check(24 * excess >= sum(bits), ('small intercept', length, excess))
        stats['constructed long passages'] += 1


def test_chains(stats):
    # These chains start with the actual orbit of anchor. Retain its endpoint
    # and anchor at every restart; enlarge the next window if needed to retain
    # the incoming endpoint. Check the dyadically aligned helper separately.
    anchors = [27,97,871,6171,77031,837799,9780657630,2**89-1,2**521+1]
    for anchor in anchors:
        t=s=0
        q=1
        value=anchor
        for proposed_width in (3,5,2,9,1,4):
            center=(3**s * anchor)//(1<<t)
            if center < 1:
                break
            offset = value-center
            width = max(proposed_width,offset+1)
            ell=helper_exponent(t,s,q,width)
            projection(anchor,t,s,q,width,(-center)%(1<<ell),stats,helper=True)
            t,s,value = projection(anchor,t,s,q,width,offset,stats)
            q*=width
            stats['chained stages']+=1


if __name__=='__main__':
    statistics=Counter()
    test_grid(statistics)
    test_chains(statistics)
    test_long_passages(statistics)
    for required in ('helper outside ordinary window','landed exactly at threshold',
                     'maximal nonzero floor remainder','strictly positive endpoint excess',
                     'zero elapsed steps','chained stages'):
        check(statistics[required]>0, f"missing boundary test: {required}")
    for label, value in sorted(statistics.items()):
        print(f"{label}: {value}")
