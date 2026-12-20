#!/usr/bin/env python3
"""check_relaxed_2_slow.py -- independent exact checker for an hn-relaxed-1 certificate.

Written (20 Dec 2026) from the specification in FORMATS.md only,
without reading the first checker.  Standard library; integers and Fractions only
in every step the verdict depends on.

Usage: python3 -I check_relaxed_2_slow.py CERT.json RELAXED.json [LMAX]

THEOREM checked.  Colouring: tiles (certificate, trusted for disjointness, same-
colour distance >= 1, q0; diameters re-checked here) plus convex patches.  If
n*q + M(n)*p < 1 with M(n) = n(1+sqrt(8n-7))/4, every unit-distance graph on n
vertices is 6-colourable (random rigid motion, union bound).

INEQUALITIES relied on (all exact):
 (I1) For directions e(theta) on an arc A of the unit circle of angular width
      w < pi, A is contained in the triangle H = conv(e0, e1, X), X the
      intersection of the tangents at the end points e0, e1 (X.e0 = X.e1 = 1).
      Hence for every e in A:  P + e  is contained in  P (+) H  (Minkowski sum,
      convex), so  area((P+e) & B) <= area(B & (P (+) H) & R)  for any set R
      that contains P+e for all e in A (we use R = P (+) H_ancestor).
 (I2) Angular width of the t-interval [t0,t1] (e = ((1-t^2),2t)/(1+t^2), t=tan(theta/2)):
      w = 2(atan t1 - atan t0) = 2 atan((t1-t0)/(1+t0 t1)) <= 2(t1-t0)/(1+t0 t1)
      when 1 + t0 t1 > 0 (true for every interval of level >= 1).
 (I3) pi > 3141592653589793/10^15 ;  sqrt(x) <= (isqrt(x*10^12)+1)/10^6.
 (I4) Sutherland-Hodgman clipping of a closed (possibly non-convex) polygon by a
      convex polygon gives a closed chain whose winding number equals the
      original's inside the clip region and 0 outside; so its signed area is
      (orientation) x area of the intersection.
 (I5) p <= [2 * sum_{patch P, same-colour tile T+L} I(P,T+L)
             + sum_{ordered same-colour patch pairs (P1, P2+L) != (P1,P1)} I(P1,P2+L)]
            / (2 pi |det|),   I(A,B) = int_0^{2pi} area((A+e)&B) dtheta.
      Factor 2: the order tile->patch with direction e equals patch->tile with -e.
      Tile-tile pairs contribute 0 (diameter <= 1, same-colour distance >= 1:
      a positive-area set of x with x, x+e in one closed tile or two such
      tiles would contain a ball, giving two points at distance > 1 / < 1).
      Points of overlaps/boundaries: colour classes are subsets of
      (tiles of c) u (patches of c), so the union bound over pieces is an upper bound.
 (I6) Lattice translates within reach: dist(A, B+L) <= 1 implies
      L in box = [minx(A)-maxx(B)-1, maxx(A)-minx(B)+1] x [same in y]; the
      coefficients (m,n) = M^-1 L are linear in L, so their extremes over the box
      are taken at its corners; we loop over the integer ranges between floor/ceil.
 (I7) q <= q0 - U/|det|, U = sum area(P_i) - sum_{pairs of distinct pieces} area(P_i & (P_j+L))
      (Bonferroni), counting translate pairs of one patch with both signs (conservative).
Added 20 December 2026 after review: full convexity test, colour range (where the patches are read).
"""
import json, sys
from fractions import Fraction as F
from math import isqrt

if not __debug__:      # added 20 December 2026 after review
    raise SystemExit("run this program without -O: its checks are assert statements")

PI_LO = F(3141592653589793, 10**15)


def area2(poly):
    s = 0
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]; x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return s


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def hull(pts):
    pts = sorted(set(pts))
    if len(pts) <= 2:
        return pts
    lo, up = [], []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0:
            lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0:
            up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]  # CCW


def clip(subj, conv):
    """Sutherland-Hodgman: subject (any closed polygon), conv CCW convex."""
    out = subj
    n = len(conv)
    for i in range(n):
        if not out:
            return out
        ax, ay = conv[i]; bx, by = conv[(i + 1) % n]
        dx, dy = bx - ax, by - ay
        inp = out; out = []
        m = len(inp)
        px, py = inp[-1]
        sp = dx * (py - ay) - dy * (px - ax)
        for j in range(m):
            cx, cy = inp[j]
            sc = dx * (cy - ay) - dy * (cx - ax)
            if sc >= 0:
                if sp < 0:
                    t = sp / (sp - sc)
                    out.append((px + t * (cx - px), py + t * (cy - py)))
                out.append((cx, cy))
            elif sp >= 0 and sp > 0:
                t = sp / (sp - sc)
                out.append((px + t * (cx - px), py + t * (cy - py)))
            px, py, sp = cx, cy, sc
    return out


def tval(lv, ix):
    return F(-1) + F(2 * ix, 2 ** lv), F(-1) + F(2 * (ix + 1), 2 ** lv)


def unit(s, t):
    d = 1 + t * t
    return (s * (1 - t * t) / d, s * 2 * t / d)


HCACHE = {}


def arc_tri(s, lv, ix):
    key = (s, lv, ix)
    if key in HCACHE:
        return HCACHE[key]
    t0, t1 = tval(lv, ix)
    e0, e1 = unit(s, t0), unit(s, t1)
    det = e0[0] * e1[1] - e0[1] * e1[0]
    assert det > 0  # arc width in (0, pi)
    X = ((e1[1] - e0[1]) / det, (e0[0] - e1[0]) / det)
    assert X[0] * e0[0] + X[1] * e0[1] == 1 and X[0] * e1[0] + X[1] * e1[1] == 1
    assert 1 + t0 * t1 > 0
    w = 2 * (t1 - t0) / (1 + t0 * t1)
    HCACHE[key] = ((e0, e1, X), w)
    return HCACHE[key]


def msum(P, Htri):
    return hull([(p[0] + h[0], p[1] + h[1]) for p in P for h in Htri])


def bbox(poly):
    xs = [p[0] for p in poly]; ys = [p[1] for p in poly]
    return min(xs), max(xs), min(ys), max(ys)


def floor_f(x):
    return x.numerator // x.denominator


def lattice_in_box(a, b, box):
    """All (m,n) with m a + n b in box (closed)  -- (I6)."""
    x0, x1, y0, y1 = box
    det = a[0] * b[1] - a[1] * b[0]
    ms, ns = [], []
    for X in (x0, x1):
        for Y in (y0, y1):
            ms.append((X * b[1] - Y * b[0]) / det)
            ns.append((a[0] * Y - a[1] * X) / det)
    res = []
    for m in range(floor_f(min(ms)), floor_f(max(ms)) + 2):
        for n in range(floor_f(min(ns)), floor_f(max(ns)) + 2):
            Lx = m * a[0] + n * b[0]; Ly = m * a[1] + n * b[1]
            if x0 <= Lx <= x1 and y0 <= Ly <= y1:
                res.append((m, n))
    return res


def reach(A, B, a, b, r=1):
    ax0, ax1, ay0, ay1 = bbox(A); bx0, bx1, by0, by1 = bbox(B)
    return lattice_in_box(a, b, (ax0 - bx1 - r, ax1 - bx0 + r, ay0 - by1 - r, ay1 - by0 + r))


def shift(poly, a, b, m, n):
    Lx = m * a[0] + n * b[0]; Ly = m * a[1] + n * b[1]
    return [(x + Lx, y + Ly) for x, y in poly]


class Stats:
    def __init__(self):
        self.charged_cert = 0; self.charged_own = 0; self.own_nonzero_area = 0
        self.zero_skipped_cert = 0; self.nodes = 0


def charge_pair(P, B, orient, C, lmax, st):
    """Upper bound of int over all directions of area((P+e)&B), as sum w*area.
    C: set of certificate intervals (s,lv,ix) offered for this pair (may be empty)."""
    anc = set()
    for (s, lv, ix) in C:
        while lv >= 1:
            anc.add((s, lv, ix)); lv -= 1; ix //= 2
    total = F(0)

    def rec(s, lv, ix, poly):
        nonlocal total
        st.nodes += 1
        Htri, w = arc_tri(s, lv, ix)
        R = msum(P, Htri)
        cp = clip(poly, R)
        A = orient * area2(cp) / 2 if len(cp) >= 3 else F(0)
        assert A >= 0
        incert = (s, lv, ix) in C
        if A == 0:
            if incert: st.zero_skipped_cert += 1
            return
        if incert:
            total += w * A; st.charged_cert += 1; return
        if (s, lv, ix) in anc:
            rec(s, lv + 1, 2 * ix, cp); rec(s, lv + 1, 2 * ix + 1, cp); return
        # not offered by the certificate and area not 0: own subdivision
        if lv < lmax:
            rec(s, lv + 1, 2 * ix, cp); rec(s, lv + 1, 2 * ix + 1, cp); return
        total += w * A; st.charged_own += 1
        if C is not None and len(C):
            st.own_nonzero_area += 1

    for s in (1, -1):
        for ix in (0, 1):
            rec(s, 1, ix, B)
    return total


def isqrt_up(x, scale=10 ** 6):
    r = isqrt(x * scale * scale)
    return F(r + 1, scale)


def main():
    cert = json.load(open(sys.argv[1])); rel = json.load(open(sys.argv[2]))
    lmax = int(sys.argv[3]) if len(sys.argv) > 3 else 10
    P2 = lambda pts: [(F(x), F(y)) for x, y in pts]
    a = (F(cert['lattice'][0][0]), F(cert['lattice'][0][1]))
    b = (F(cert['lattice'][1][0]), F(cert['lattice'][1][1]))
    det = abs(a[0] * b[1] - a[1] * b[0])
    q0 = F(cert['uncoloured_fraction'])
    tiles = [(t['colour'], P2(t['points'])) for t in cert['tiles']]
    torient = []
    for c, T in tiles:
        A2 = area2(T); assert A2 != 0
        torient.append(1 if A2 > 0 else -1)
        d2 = max((p[0] - r[0]) ** 2 + (p[1] - r[1]) ** 2 for p in T for r in T)
        assert d2 <= 1, 'tile diameter > 1'
    print('tiles', len(tiles), 'diameters <= 1 (exact); |det| ~', float(det))
    patches = []
    for ti, (col, _) in enumerate(tiles):       # added after review: six colours 0..5, for tiles and (below) patches
        assert type(col) is int and col in (0, 1, 2, 3, 4, 5), ('tile colour not an integer 0..5', ti)
    for k, pa in enumerate(rel['patches']):
        P = P2(pa['points'])
        if area2(P) < 0: P = P[::-1]
        n = len(P)
        for i in range(n):
            assert cross(P[i], P[(i + 1) % n], P[(i + 2) % n]) > 0, ('patch not strictly convex', k)
        for i in range(n):          # added after review: no corner right of any edge, no corner twice
            for j in range(n):
                assert cross(P[i], P[(i + 1) % n], P[j]) >= 0, ('patch not convex', k)
                assert i == j or P[i] != P[j], ('patch corner repeated', k)
        assert type(pa['colour']) is int and pa['colour'] in (0, 1, 2, 3, 4, 5), ('patch colour not an integer 0..5', k)
        assert area2(P) > 0
        assert max((p[0] - r[0]) ** 2 + (p[1] - r[1]) ** 2 for p in P for r in P) < 1, ('patch diam', k)
        C = {}
        for part in pa['parts']:
            key = (part['tile'], part['m'], part['n'])
            C.setdefault(key, set()).update(tuple(iv) for iv in part['intervals'])
            assert tiles[part['tile']][0] == pa['colour'], ('part with tile of other colour', k)
        patches.append((pa['colour'], P, C))
    print('patches', len(patches), 'convex, area>0, diameter<1 (exact)')

    # 1. patches meet no tile in positive area; 2. union area (Bonferroni)
    for k, (c, P, C) in enumerate(patches):
        for ti, (tc, T) in enumerate(tiles):
            for (m, n) in reach(P, T, a, b, r=0):
                cp = clip(shift(T, a, b, m, n), P)
                if len(cp) >= 3 and area2(cp) != 0:
                    raise SystemExit('REFUSED: patch %d meets tile %d (%d,%d) in area %s' % (k, ti, m, n, float(abs(area2(cp)) / 2)))
    U = sum(area2(P) / 2 for _, P, _ in patches)
    over = F(0); novl = 0
    for i, (ci, Pi, _) in enumerate(patches):
        for j, (cj, Pj, _) in enumerate(patches):
            if j < i: continue
            for (m, n) in reach(Pi, Pj, a, b, r=0):
                if i == j and m == 0 and n == 0: continue
                cp = clip(shift(Pj, a, b, m, n), Pi)
                if len(cp) >= 3:
                    ar = area2(cp) / 2
                    if ar > 0: over += ar; novl += 1
    U -= over
    q = q0 - U / det
    print('patch overlaps subtracted: %d pairs, area %.6e' % (novl, float(over)))
    print('q =', q.numerator, '/', q.denominator)
    print('q ~ %.10e' % float(q))

    st = Stats()
    S_pt = F(0); offered = 0; used_keys = set(); perpatch = []
    for k, (c, P, C) in enumerate(patches):
        S_before = S_pt
        for ti, (tc, T) in enumerate(tiles):
            if tc != c: continue
            for (m, n) in reach(P, T, a, b, r=1):
                key = (ti, m, n); used_keys.add((k,) + key)
                S_pt += charge_pair(P, shift(T, a, b, m, n), torient[ti], C.get(key, set()), lmax, st)
        perpatch.append(float(S_pt - S_before))
        for key in C:
            if (k,) + key not in used_keys:
                print('note: certificate part out of reach', k, key)
    print('patch-tile: cert intervals charged %d, own intervals charged %d (of which in pairs the cert offered %d), cert intervals with area 0 %d, nodes %d'
          % (st.charged_cert, st.charged_own, st.own_nonzero_area, st.zero_skipped_cert, st.nodes))
    st2 = Stats(); S_pp = F(0); npp = 0
    for i, (ci, Pi, _) in enumerate(patches):
        for j, (cj, Pj, _) in enumerate(patches):
            if ci != cj: continue
            for (m, n) in reach(Pi, Pj, a, b, r=1):
                if i == j and m == 0 and n == 0: continue
                v = charge_pair(Pi, shift(Pj, a, b, m, n), 1, set(), lmax, st2)
                if v > 0: npp += 1
                S_pp += v
    print('patch-patch ordered pairs with nonzero charge %d, intervals charged %d' % (npp, st2.charged_own))
    denom = 2 * PI_LO * det
    p_pt = 2 * S_pt / denom; p_pp = S_pp / denom
    p = p_pt + p_pp
    print('p_patch_tile <= %.10e  p_patch_patch <= %.10e  p <= %.10e' % (float(p_pt), float(p_pp), float(p)))

    def ok(N):
        M = F(N) * (1 + isqrt_up(8 * N - 7)) / 4
        return N * q + M * p < 1
    lo, hi = 1, 1
    while ok(hi): lo = hi; hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid): lo = mid
        else: hi = mid
    assert ok(lo) and not ok(lo + 1)
    import os
    if os.environ.get('CHK_PERPATCH'):
        json.dump(perpatch, open(os.environ['CHK_PERPATCH'], 'w'))
    print('N =', lo, '(largest N with N q + M(N) p < 1, exact)')


if __name__ == '__main__':
    main()
