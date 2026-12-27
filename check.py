"""Author dIHlHIb. Created and checked with AI. No human review.

python3 check.py
python3 check.py gain K L B PFA
Numbers may be integers, finite decimals or fractions. Use positive gain.
"""
import sys
from fractions import Fraction as F
from math import ceil, isqrt, log10
from random import Random


def race(a, w, t, unit, up):
    """One-sided bound on Pr(X > tZ), on a grid of step 1/unit.

    Both lists contain stage means. If their current means are x and y,
    the reference stage finishes first with probability x/(x+y).
    Memorylessness leaves the other stage unchanged. A finished reference
    wins, a finished test loses. Each update rounds in the same direction.
    """
    z = [t*v for v in w if v]
    row = [unit] + [0]*len(z)
    for x in a:
        if not x:
            continue
        for j, y in enumerate(z, 1):
            # x/(x+y) = m/(m+n)
            m = x.numerator*y.denominator
            n = y.numerator*x.denominator
            row[j] = (m*row[j-1] + n*row[j] + (m+n-1 if up else 0)) // (m+n)
    return F(row[-1], unit)


def radical(q, unit):
    v = isqrt(q.numerator * unit**2 // q.denominator)
    return F(v, unit), F(v + (v*v*q.denominator != q.numerator*unit**2), unit)


def model(k, L, B, unit):
    """Componentwise lower and upper bounds. Endpoints may have unequal sums."""
    cl, ch = radical((k/L-1)/(k-1), unit)
    al = [1+(k-1)*cl] + [1-ch]*(k-1)
    ah = [1+(k-1)*ch] + [1-cl]*(k-1)
    n = ceil(B)
    rl, rh = radical((n-1)*(n/B-1), unit)
    dl, dh = F(k,n)*(1-rh), F(k,n)*(1-rl)
    wl = [dl]+[(k-dh)/(n-1)]*(n-1)
    wh = [dh]+[(k-dl)/(n-1)]*(n-1)
    return al, ah, wl, wh


def bounds(pair, t, unit):
    # Couple both sums term by term. Bigger test and smaller reference
    # weights can only raise the tail.
    al, ah, wl, wh = pair
    return race(al, wh, t, unit, False), race(ah, wl, t, unit, True)


def above(k, x):
    z = x-k-2
    return z > 0 and z*z > k+2


def locate(pair, p, unit, grid):
    """Return adjacent multiples of 1/grid strictly bracketing the root,
    allowing equality at the upper end. Fail closed on ambiguous comparisons.
    """
    def too_small(m):
        lower, upper = bounds(pair, F(m, grid), unit)
        if lower > p:
            return True
        if upper <= p:
            return False
        raise ValueError("tail too close to target for the working precision")

    lo, hi = 0, grid
    while too_small(hi):
        lo, hi = hi, hi*2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if too_small(mid):
            lo = mid
        else:
            hi = mid
    return F(lo, grid), F(hi, grid)


def gain(k, L, B, p):
    L, B, p = F(L), F(B), F(p)
    if k < 2 or not 1 <= L <= k or B < 1 or not 0 < p < 1:
        raise ValueError("need integer K >= 2, 1 <= L <= K, B >= 1 and 0 < PFA < 1")
    if not above(k, B):
        raise ValueError("B is too small for the theorem at any positive gain")
    unit = 10**max(36, len(str(p.denominator))+20)
    pair = model(k, L, B, unit)
    lo, hi = locate(pair, p, unit, 10**6)
    A_upper = pair[1][0]
    if not above(k, lo*k/(A_upper+lo*k/B)):
        raise ValueError("cannot certify the strict gain condition at the lower bracket")
    return hi


def digits(value, places=6):
    m = value*10**places
    assert m.denominator == 1
    whole, frac = divmod(m.numerator, 10**places)
    return f"{whole}.{frac:0{places}d}"


def examples():
    k, L = 4, F(3)
    unit = 10**36
    # Two uncorrelated strips of 16, adjacent correlations -2/3 and 1/6
    # at lags 1 and 2. Both triangular halves contribute to the squared norm.
    tr2 = 2*(16+2*(15*F(2,3)**2+14*F(1,6)**2))
    B = 3*32**2/tr2
    assert B == F(13824,271)
    pair = model(k, L, F(128), unit)
    equal = [F(4,3)]*3
    shortcut = (equal, equal, pair[2], pair[3])
    print("Hann B =", B, "=", f"{float(B):.4f}")
    print("target   shortcut root    worst/target    safe gain    cost dB    Hann safe gain")
    for exp in (4,6):
        p = F(1,10**exp)
        s0, s1 = locate(shortcut, p, unit, 10**10)
        g0, g1 = locate(pair, p, unit, 10**10)
        assert round(s0, 6) == round(s1, 6)
        assert above(k, s0*k/(pair[1][0]+s0*k/128))
        # Evaluate at the unrounded shortcut root by enclosing it.
        r0 = bounds(pair, s1, unit)[0]/p
        r1 = bounds(pair, s0, unit)[1]/p
        assert round(r0, 1) == round(r1, 1)
        cost = [10*log10(float(x)) for x in (g0/s1, g1/s0)]
        assert round(cost[0], 2) == round(cost[1], 2)
        g = gain(k,L,128,p)
        h = gain(k,L,B,p)
        assert g0 <= g1 <= g and g-g0 <= F(1,10**6)
        print(f"1e-{exp}     {digits(round(s1, 6))}         {digits(round(r0, 1), 1)}             "
              f"{digits(g)}     {cost[0]:.2f}       {digits(h)}")
    low = bounds(pair, F(1), unit)
    high = bounds(shortcut, F(1), unit)
    assert low[1] < high[0]
    print(f"gain 1, spike {float(low[1]):.6f}, three equal {float(high[0]):.6f}")


def search():
    # All weights in these trials are rationals. Transfer a random amount
    # between two entries and retain a move only inside the square bound.
    rng = Random(5)
    def walk(start):
        x = start[:]
        limit = sum(v*v for v in x)
        for _ in range(8):
            i,j = rng.sample(range(len(x)), 2)
            step = x[i]*F(rng.randint(1,100), 100*10**rng.randrange(5))
            x[i] -= step
            x[j] += step
            if sum(v*v for v in x) > limit:
                x[i] += step
                x[j] -= step
        return x

    unit = 10**48
    comparisons = 0
    for k in range(2,6):
        for c in (F(0), F(1,3), F(3,4), F(1)):
            a = [1+(k-1)*c] + [1-c]*(k-1)
            for n in (k+7, k+10):
                for d in (F(k,n), F(k,3*n)):
                    w = [d]+[(k-d)/(n-1)]*(n-1)+[F(0)]*2
                    B = k*k/sum(v*v for v in w)
                    def ok(t):
                        return above(k, t*k/(max(a)+t*k/B))
                    lo, hi = 0, 1
                    while not ok(F(hi,1000)):
                        hi *= 2
                    while hi-lo > 1:
                        m = (lo+hi)//2
                        if ok(F(m,1000)):
                            hi = m
                        else:
                            lo = m
                    for t in (F(hi,1000), F(3*hi,1000)):
                        assert ok(t)
                        best = race(a,w,t,unit,False)
                        for j in range(100):
                            x = a if j%3 == 0 else walk(a)
                            y = w if j%3 == 1 else walk(w)
                            if sorted(x) == sorted(a) and sorted(y) == sorted(w):
                                continue
                            assert sum(x)==sum(y)==k
                            assert sum(v*v for v in x) <= sum(v*v for v in a)
                            assert sum(v*v for v in y) <= k*k/B
                            assert race(x,y,t,unit,True) <= best, (k,a,w,t,x,y)
                            comparisons += 1
    print("strictly different spectra compared, K = 2..5:", comparisons)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("enable assertions for this check")
    if len(sys.argv) == 1:
        examples()
        search()
        print("PASS")
    elif len(sys.argv) == 6 and sys.argv[1] == "gain":
        try:
            g = gain(int(sys.argv[2]), *map(F, sys.argv[3:]))
            print("safe gain", digits(g))
        except (ValueError, ZeroDivisionError) as err:
            sys.exit("REFUSED: " + str(err))
    else:
        sys.exit("usage: python3 check.py [gain K L B PFA]")
