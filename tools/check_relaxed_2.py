#!/usr/bin/env python3
"""check_relaxed_2.py -- fast version of check_relaxed_2_slow.py (20 Dec 2026).

Same theorem, same bounds, same certificate semantics as check_relaxed_2_slow.py (whose header
I1-I7 holds unchanged); written without code from the first program.
Usage: python3 -I check_relaxed_2.py CERT.json RELAXED.json [--lmax 10] [--procs 2] [--exact]

What changed, and why each change gives the SAME bound (or, for rounding, a larger one):
 (F1) Integer coordinates: every coordinate of tiles, patches and lattice is multiplied by
      D = lcm of all their denominators; all inputs become integers.  Areas are divided by
      D^2 at the end.  Exact scaling, nothing changes.
 (F2) P (+) H as half-planes: for convex polygons P, H, the Minkowski sum equals the
      intersection over the outward edge normals n of P and of H of {x : n.x <= h_P(n) + h_H(n)}
      (support functions add; the sum's edge normals are the union of the summands').
      Each half-plane is written a x + b y <= c with integers a, b, c (multiplied by the
      denominator of c).  Same region as the hull of the pairwise sums used before.
 (F3) Sutherland-Hodgman in homogeneous integer coordinates (X, Y, W), W > 0, reduced by
      gcd: the intersection of segment p q with the line s(x) = a X + b Y - c W = 0, with
      s(p), s(q) of opposite signs, is s(q) p - s(p) q (sign fixed so that W > 0); exact.
      Areas are summed exactly as Fractions from these points; equal to the old Fractions.
 (F4) Spatial index: lattice translates of patches are bucketed by the integer cells
      floor(x / D), floor(y / D) of their boxes; a pair whose boxes (widened by the reach r)
      meet is always found because the query visits every cell its widened box touches.
      The final test is the exact box test of check_relaxed_2_slow.py (I6).  The translates used
      are all (m, n) whose shift brings the box of all patches and tiles within r of itself
      (I6 applied to that global box), so no translate within reach is missed.
 (F5) At most 2 processes, split by patch; the partial sums are exact Fractions (or exact
      integers over 2^-K), added in the parent: the same sum in any order.
 (F7) Added later: the trivial cap area((P+e) & B) <= area(P), and <= area(B)
      when B is a patch, is applied to every charge (the clip bound alone is very loose for
      long thin strips).  A strengthening, sound by inclusion; --nocap gives the old bound.
 (F8) Optional (--refine-pt E, --refine-pp E, --tau T): below an interval that would be
      charged, the bound may be replaced by min(bound, sum of the two children's bounds),
      recursively E levels deep, only where the bound exceeds T.  Sound: the children's arcs
      partition the parent's arc, the integral is additive, and each child's bound is a
      bound by I1 (a child's region is clipped again from the parent's clipped polygon,
      which is a superset of what the child needs since the child's arc lies in the parent's).
 (F6) Default (without --exact): each charge w*A is rounded UP to a multiple of 2^-K,
      K = 320 (in units of the scaled area); this can only increase p, by at most
      (number of charges) * 2^-320 relative to the unit; --exact gives exactly the old sum.
 (F9) added 20 December 2026 after review: full convexity test, colour range (in load(); a failure stops the run).
"""
import json, sys, os
from fractions import Fraction as F
from math import gcd, isqrt

if not __debug__:      # added 20 December 2026 after review
    raise SystemExit("run this program without -O: its checks are assert statements")

PI_LO = F(3141592653589793, 10 ** 15)
K = 320
REF_PT = 0; REF_PP = 0; TAU = F(0)   # (F8) extra refinement levels below a charged interval, only where the charge > TAU
CAP = True   # (F7) area((P+e) & B) <= area(P) (and <= area(B) for a patch B); --nocap reproduces check_relaxed_2_slow.py

# ---------------------------------------------------------------- geometry, integers


def lcm(a, b):
    return a * b // gcd(a, b)


def area2_int(poly):
    s = 0
    n = len(poly)
    for i in range(n):
        x1, y1 = poly[i]; x2, y2 = poly[(i + 1) % n]
        s += x1 * y2 - x2 * y1
    return s


def area2_h(poly):
    """twice the signed area of a polygon in homogeneous integer coordinates (exact Fraction)"""
    n = len(poly)
    if n < 3:
        return F(0)
    # group by product of W's: sum (Xi Yj - Xj Yi) / (Wi Wj)
    acc = {}
    for i in range(n):
        X1, Y1, W1 = poly[i]; X2, Y2, W2 = poly[(i + 1) % n]
        num = X1 * Y2 - X2 * Y1
        if num:
            d = W1 * W2
            acc[d] = acc.get(d, 0) + num
    s = F(0)
    for d, v in acc.items():
        s += F(v, d)
    return s


def clip_h(poly, lines):
    """poly: list of (X,Y,W), W>0 (any closed polygon); keep a X + b Y <= c W for every line."""
    for a, b, c in lines:
        if not poly:
            return poly
        out = []
        pX, pY, pW = poly[-1]
        sp = a * pX + b * pY - c * pW
        for cur in poly:
            cX, cY, cW = cur
            sc = a * cX + b * cY - c * cW
            if sc <= 0:
                if sp > 0:
                    X = sp * cX - sc * pX; Y = sp * cY - sc * pY; W = sp * cW - sc * pW
                    g = gcd(gcd(X, Y), W)
                    out.append((X // g, Y // g, W // g))
                out.append(cur)
            elif sp < 0:
                X = sc * pX - sp * cX; Y = sc * pY - sp * cY; W = sc * pW - sp * cW
                g = gcd(gcd(X, Y), W)
                out.append((X // g, Y // g, W // g))
            pX, pY, pW, sp = cX, cY, cW, sc
        poly = out
    return poly


def convex_lines(P):
    """P: CCW convex polygon of integer points -> half-planes a x + b y <= c (integers)"""
    L = []
    n = len(P)
    for i in range(n):
        (x1, y1), (x2, y2) = P[i], P[(i + 1) % n]
        a, b = y2 - y1, -(x2 - x1)
        L.append((a, b, a * x1 + b * y1))
    return L


# ---------------------------------------------------------------- arcs


def tval(lv, ix):
    return F(-1) + F(2 * ix, 2 ** lv), F(-1) + F(2 * (ix + 1), 2 ** lv)


def unit(s, t):
    d = 1 + t * t
    return (s * (1 - t * t) / d, s * 2 * t / d)


HC = {}


def arc(s, lv, ix):
    """(normals of H with integer coefficients and h_H(n) as Fraction, all normals list), width bound"""
    key = (s, lv, ix)
    r = HC.get(key)
    if r is not None:
        return r
    t0, t1 = tval(lv, ix)
    e0, e1 = unit(s, t0), unit(s, t1)
    det = e0[0] * e1[1] - e0[1] * e1[0]
    assert det > 0
    X = ((e1[1] - e0[1]) / det, (e0[0] - e1[0]) / det)
    assert X[0] * e0[0] + X[1] * e0[1] == 1 and X[0] * e1[0] + X[1] * e1[1] == 1
    assert 1 + t0 * t1 > 0
    w = 2 * (t1 - t0) / (1 + t0 * t1)
    H = [e0, e1, X]
    if (H[1][0] - H[0][0]) * (H[2][1] - H[0][1]) - (H[1][1] - H[0][1]) * (H[2][0] - H[0][0]) < 0:
        H = [e0, X, e1]
    hn = []
    for i in range(3):
        p, q = H[i], H[(i + 1) % 3]
        a, b = q[1] - p[1], -(q[0] - p[0])
        m = lcm(a.denominator, b.denominator)
        a, b = int(a * m), int(b * m)
        g = gcd(a, b); a //= g; b //= g
        hn.append((a, b))
    r = (H, hn, w)
    HC[key] = r
    return r


def region_lines(Pint, Pnorm, H, hn, D):
    """half-planes of P (+) H in scaled integer coordinates (F2)"""
    lines = []
    for (a, b) in Pnorm + hn:
        hP = max(a * x + b * y for x, y in Pint)
        hH = max(a * v[0] + b * v[1] for v in H)
        c = hP + D * hH
        m = c.denominator
        lines.append((a * m, b * m, c.numerator))
    return lines


# ---------------------------------------------------------------- lattice / boxes


def bbox(poly):
    xs = [p[0] for p in poly]; ys = [p[1] for p in poly]
    return min(xs), max(xs), min(ys), max(ys)


def lattice_in_box(a, b, box):
    x0, x1, y0, y1 = box
    det = a[0] * b[1] - a[1] * b[0]
    ms, ns = [], []
    for X in (x0, x1):
        for Y in (y0, y1):
            ms.append(F(X * b[1] - Y * b[0], det))
            ns.append(F(a[0] * Y - a[1] * X, det))
    fl = lambda z: z.numerator // z.denominator
    res = []
    for m in range(fl(min(ms)), fl(max(ms)) + 2):
        for n in range(fl(min(ns)), fl(max(ns)) + 2):
            Lx = m * a[0] + n * b[0]; Ly = m * a[1] + n * b[1]
            if x0 <= Lx <= x1 and y0 <= Ly <= y1:
                res.append((m, n, Lx, Ly))
    return res


def box_near(b1, b2, r):
    return b2[0] - r <= b1[1] and b1[0] - r <= b2[1] and b2[2] - r <= b1[3] and b1[2] - r <= b2[3]


# ---------------------------------------------------------------- data (global, inherited by fork)
G = {}


def load(certf, relf):
    cert = json.load(open(certf)); rel = json.load(open(relf))
    fr = lambda pts: [(F(x), F(y)) for x, y in pts]
    lat = [(F(cert['lattice'][0][0]), F(cert['lattice'][0][1])), (F(cert['lattice'][1][0]), F(cert['lattice'][1][1]))]
    tiles = [(t['colour'], fr(t['points'])) for t in cert['tiles']]
    pats = [(p['colour'], fr(p['points']), p['parts']) for p in rel['patches']]
    D = 1
    for v in [c for p in lat for c in p] + [c for _, T in tiles for p in T for c in p] + [c for _, P, _ in pats for p in P for c in p]:
        D = lcm(D, v.denominator)
    I = lambda pts: [(int(x * D), int(y * D)) for x, y in pts]
    a = (int(lat[0][0] * D), int(lat[0][1] * D)); b = (int(lat[1][0] * D), int(lat[1][1] * D))
    G.update(D=D, a=a, b=b, q0=F(cert['uncoloured_fraction']))
    G['tiles'] = []
    for c, T in tiles:
        Ti = I(T); A2 = area2_int(Ti); assert A2 != 0
        d2 = max((p[0] - r[0]) ** 2 + (p[1] - r[1]) ** 2 for p in Ti for r in Ti)
        assert d2 <= D * D, 'tile diameter > 1'
        G['tiles'].append((c, Ti, 1 if A2 > 0 else -1, bbox(Ti)))
    G['pats'] = []
    for tk, t in enumerate(G['tiles']):    # (F9)
        assert isinstance(t[0], int) and not isinstance(t[0], bool) and t[0] in range(6), ('tile colour not an integer 0..5', tk)
    for k, (c, P, parts) in enumerate(pats):
        Pi = I(P)
        if area2_int(Pi) < 0: Pi = Pi[::-1]
        n = len(Pi)
        for i in range(n):
            (x0, y0), (x1, y1), (x2, y2) = Pi[i], Pi[(i + 1) % n], Pi[(i + 2) % n]
            assert (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0) > 0, ('patch not strictly convex', k)
        # (F9) corners distinct and every corner in every edge's closed left half-plane: with the strict left
        # turns above, the corners run once around their hull, so the patch is that convex polygon
        assert len(set(Pi)) == n, ('patch with a repeated corner', k)
        for (ea, eb, ec) in convex_lines(Pi):
            assert max(ea * px + eb * py for px, py in Pi) <= ec, ('patch not convex', k)
        assert isinstance(c, int) and not isinstance(c, bool) and c in range(6), ('patch colour not an integer 0..5', k)
        assert max((p[0] - r[0]) ** 2 + (p[1] - r[1]) ** 2 for p in Pi for r in Pi) < D * D, ('patch diam', k)
        C = {}
        for part in parts:
            assert G['tiles'][part['tile']][0] == c, ('part with tile of other colour', k)
            C.setdefault((part['tile'], part['m'], part['n']), set()).update(tuple(iv) for iv in part['intervals'])
        norms = [(a_, b_) for a_, b_, _ in convex_lines(Pi)]
        G['pats'].append((c, Pi, C, bbox(Pi), norms))
    # global translate set (F4): boxes of everything, reach r = D (=1)
    allb = [t[3] for t in G['tiles']] + [p[3] for p in G['pats']]
    gb = (min(x[0] for x in allb), max(x[1] for x in allb), min(x[2] for x in allb), max(x[3] for x in allb))
    r = D
    G['shifts'] = lattice_in_box(a, b, (gb[0] - gb[1] - r, gb[1] - gb[0] + r, gb[2] - gb[3] - r, gb[3] - gb[2] + r))
    # spatial index of translated patches
    grid = {}
    for j, (c, Pi, C, bb, nm) in enumerate(G['pats']):
        for (m, n, Lx, Ly) in G['shifts']:
            tb = (bb[0] + Lx, bb[1] + Lx, bb[2] + Ly, bb[3] + Ly)
            for gx in range(tb[0] // D, tb[1] // D + 1):
                for gy in range(tb[2] // D, tb[3] // D + 1):
                    grid.setdefault((gx, gy), []).append((j, m, n, Lx, Ly, tb))
    G['grid'] = grid


def patch_neighbours(i, r):
    """all (j, m, n, Lx, Ly) with box of P_j + L within r of box of P_i (exact final test)"""
    D = G['D']; bb = G['pats'][i][3]
    seen = set(); res = []
    for gx in range((bb[0] - r) // D, (bb[1] + r) // D + 1):
        for gy in range((bb[2] - r) // D, (bb[3] + r) // D + 1):
            for e in G['grid'].get((gx, gy), ()):
                key = e[:3]
                if key in seen: continue
                seen.add(key)
                if box_near(bb, e[5], r):
                    res.append(e[:5])
    return res


def tile_translates(i, r):
    bb = G['pats'][i][3]
    res = []
    for ti, (tc, Ti, orient, tb) in enumerate(G['tiles']):
        for (m, n, Lx, Ly) in G['shifts']:
            if box_near(bb, (tb[0] + Lx, tb[1] + Lx, tb[2] + Ly, tb[3] + Ly), r):
                res.append((ti, m, n, Lx, Ly))
    return res


# ---------------------------------------------------------------- the charge


def charge_pair(Pint, Pnorm, B, orient, C, lmax, st, exact, cap2, extra=0):
    D = G['D']
    anc = set()
    for (s, lv, ix) in C:
        while lv >= 1:
            anc.add((s, lv, ix)); lv -= 1; ix //= 2
    total = [F(0) if exact else 0]
    D2 = D * D

    def add(v):
        if exact:
            total[0] += v
        else:
            n = v.numerator << K
            total[0] += -((-n) // v.denominator)    # ceil

    def val(w, A2):
        return w * (A2 if cap2 is None else min(A2, cap2)) / (2 * D2)

    def refine(s, lv, ix, cp, v, extra):
        """(F8) min(v, sum of the children's bounds): the children's arcs partition the arc"""
        if extra <= 0 or v <= TAU:
            return v
        st['refined'] = st.get('refined', 0) + 1
        tot = F(0)
        for cix in (2 * ix, 2 * ix + 1):
            H, hn, w = arc(s, lv + 1, cix)
            c2 = clip_h(cp, region_lines(Pint, Pnorm, H, hn, D))
            A2 = orient * area2_h(c2) if len(c2) >= 3 else F(0)
            assert A2 >= 0
            if A2 > 0:
                tot += refine(s, lv + 1, cix, c2, val(w, A2), extra - 1)
            if tot >= v:
                return v
        return min(v, tot)

    def rec(s, lv, ix, poly):
        st['nodes'] += 1
        H, hn, w = arc(s, lv, ix)
        cp = clip_h(poly, region_lines(Pint, Pnorm, H, hn, D))
        A2 = orient * area2_h(cp) if len(cp) >= 3 else F(0)
        assert A2 >= 0
        key = (s, lv, ix)
        incert = key in C
        if A2 == 0:
            if incert: st['zero_cert'] += 1
            return
        if incert:
            add(refine(s, lv, ix, cp, val(w, A2), extra)); st['cert'] += 1; return
        if key in anc or lv < lmax:
            rec(s, lv + 1, 2 * ix, cp); rec(s, lv + 1, 2 * ix + 1, cp); return
        add(refine(s, lv, ix, cp, val(w, A2), extra)); st['own'] += 1

    Bh = [(x, y, 1) for x, y in B]
    for s in (1, -1):
        for ix in (0, 1):
            rec(s, 1, ix, Bh)
    return total[0]


def work(args):
    i, lmax, exact = args
    st = dict(nodes=0, cert=0, own=0, zero_cert=0, own_pp=0, notes=[])
    c, Pi, C, bb, norms = G['pats'][i]
    D = G['D']
    Plines = convex_lines(Pi)
    # patch meets no tile in positive area
    for (ti, m, n, Lx, Ly) in tile_translates(i, 0):
        T = [(x + Lx, y + Ly, 1) for x, y in G['tiles'][ti][1]]
        cp = clip_h(T, Plines)
        if len(cp) >= 3 and area2_h(cp) != 0:
            return ('REFUSED', 'patch %d meets tile %d (%d,%d)' % (i, ti, m, n))
    # overlaps with other patches (Bonferroni, each ordered pair i<j or i==j & L!=0: conservative as before)
    over = F(0); novl = 0
    for (j, m, n, Lx, Ly) in patch_neighbours(i, 0):
        if j < i or (j == i and m == 0 and n == 0): continue
        Q = [(x + Lx, y + Ly, 1) for x, y in G['pats'][j][1]]
        cp = clip_h(Q, Plines)
        if len(cp) >= 3:
            ar = area2_h(cp)
            if ar > 0: over += ar / (2 * D * D); novl += 1
    # patch-tile
    S_pt = F(0) if exact else 0
    used = set()
    capP = area2_int(Pi) if CAP else None
    for (ti, m, n, Lx, Ly) in tile_translates(i, D):
        tc, Ti, orient, tb = G['tiles'][ti]
        if tc != c: continue
        used.add((ti, m, n))
        S_pt += charge_pair(Pi, norms, [(x + Lx, y + Ly) for x, y in Ti], orient, C.get((ti, m, n), set()), lmax, st, exact, capP, REF_PT)
    for key in C:
        if key not in used: st['notes'].append('certificate part out of reach %d %s' % (i, key))
    # patch-patch, ordered
    S_pp = F(0) if exact else 0; npp = 0
    st2 = dict(nodes=0, cert=0, own=0, zero_cert=0)
    for (j, m, n, Lx, Ly) in patch_neighbours(i, D):
        if j == i and m == 0 and n == 0: continue
        if G['pats'][j][0] != c: continue
        v = charge_pair(Pi, norms, [(x + Lx, y + Ly) for x, y in G['pats'][j][1]], 1, set(), lmax, st2, exact,
                         min(capP, area2_int(G['pats'][j][1])) if CAP else None, REF_PP)
        if v > 0: npp += 1
        S_pp += v
    st['own_pp'] = st2['own']; st['npp'] = npp; st['nodes'] += st2['nodes']
    return ('OK', i, over, novl, S_pt, S_pp, st)


def isqrt_up(x, scale=10 ** 6):
    return F(isqrt(x * scale * scale) + 1, scale)


def main():
    args = sys.argv[1:]
    lmax = 10; procs = 2; exact = False
    if '--lmax' in args: lmax = int(args[args.index('--lmax') + 1])
    if '--procs' in args: procs = int(args[args.index('--procs') + 1])
    if '--exact' in args: exact = True
    global CAP
    if '--nocap' in args: CAP = False
    global REF_PT, REF_PP, TAU
    if '--refine-pt' in args: REF_PT = int(args[args.index('--refine-pt') + 1])
    if '--refine-pp' in args: REF_PP = int(args[args.index('--refine-pp') + 1])
    if '--tau' in args: TAU = F(args[args.index('--tau') + 1])
    load(args[0], args[1])
    D = G['D']; a, b = G['a'], G['b']
    det = F(abs(a[0] * b[1] - a[1] * b[0]), D * D)
    print('tiles %d diameters <= 1 (exact); patches %d convex, diameter < 1 (exact); D = 2^%d; translates %d; mode %s; lmax %d'
          % (len(G['tiles']), len(G['pats']), D.bit_length() - 1, len(G['shifts']), 'exact' if exact else 'round-up 2^-%d' % K, lmax) + ' refine pt %d pp %d tau %s' % (REF_PT, REF_PP, TAU), flush=True)
    jobs = [(i, lmax, exact) for i in range(len(G['pats']))]
    if procs > 1:
        import multiprocessing as mp
        with mp.get_context('fork').Pool(procs) as pool:
            res = list(pool.imap_unordered(work, jobs, chunksize=4))
    else:
        res = [work(j) for j in jobs]
    for r in res:
        if r[0] == 'REFUSED':
            raise SystemExit('REFUSED: ' + r[1])
    res.sort(key=lambda r: r[1])
    U = F(0)
    for (c, Pi, C, bb, nm) in G['pats']:
        U += F(area2_int(Pi), 2 * D * D)
    over = sum((r[2] for r in res), F(0)); novl = sum(r[3] for r in res)
    U -= over
    q = G['q0'] - U / det
    if exact:
        S_pt = sum((r[4] for r in res), F(0)); S_pp = sum((r[5] for r in res), F(0))
    else:
        S_pt = F(sum(r[4] for r in res), 1 << K); S_pp = F(sum(r[5] for r in res), 1 << K)
    tot = lambda k: sum(r[6][k] for r in res)
    for r in res:
        for nte in r[6]['notes']: print('note:', nte)
    print('patch overlaps subtracted: %d pairs, area %.6e' % (novl, float(over)))
    print('q =', q.numerator, '/', q.denominator)
    print('q ~ %.10e' % float(q))
    print('patch-tile: cert intervals charged %d, own intervals charged %d, cert intervals with area 0 %d; nodes %d'
          % (tot('cert'), tot('own'), tot('zero_cert'), tot('nodes')))
    print('patch-patch ordered pairs with nonzero charge %d, intervals charged %d' % (tot('npp'), tot('own_pp')))
    denom = 2 * PI_LO * det
    p_pt = 2 * S_pt / denom; p_pp = S_pp / denom; p = p_pt + p_pp
    print('p_patch_tile <= %.10e  p_patch_patch <= %.10e  p <= %.10e' % (float(p_pt), float(p_pp), float(p)))
    if exact:
        import hashlib; sys.set_int_max_str_digits(0)
        print('p exact: sha256 %s (%d digits in denominator)' % (hashlib.sha256(('%d/%d' % (p.numerator, p.denominator)).encode()).hexdigest()[:24], len(str(p.denominator))))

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
    print('N =', lo, '(largest N with N q + M(N) p < 1, exact)')


if __name__ == '__main__':
    main()
