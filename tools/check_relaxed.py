#!/usr/bin/env python3
"""Exact check of a vertex bound from a certified pattern with some of its holes coloured.
Stand-alone: Python standard library only, every number an integer or a Fraction;
imports nothing of the other programs or of the generator.

Input.  CERT.json (hn-certificate-1: lattice a, b; tiles = rational polygons with colours; its claim
uncoloured_fraction = q0).  This program does NOT re-check that certificate: run tools/check_certificate.py on it
(tiles pairwise disjoint, diameter <= 1, tiles of one colour at distance >= 1).  It checks again that every tile
has squared diameter <= 1 and says whether strictly.  Unit pairs inside a tile or between two tiles of one colour
can then only have both ends on tile boundaries (diameter <= 1, distance >= 1: move both ends inwards), a set of
placements of probability 0; so they add nothing to p.
RELAXED.json (hn-relaxed-1): patches = convex rational polygons, each with a colour, and for every placed tile of
that colour that can have a point at distance 1 from the patch, a list of intervals of directions.

The colouring.  A point of a tile has the tile's colour; a point of a patch (in no tile) the patch's colour; every
other point is blank.  It is periodic under the lattice.

Checked, exactly:
 1. every patch is a convex polygon of positive area, and has diameter < 1;
 2. every patch meets every placed tile in area 0; the areas in which two different placed patches meet are added
    up (they are 0, or rounding slivers of triangles cut in two); so the blank density is at most
    q = q0 - (sum of patch areas - sum of these overlaps) / |det(a, b)|;
 3. two different placed patches L, L' of one colour: either no two of their points are at distance exactly 1
    (all corner distances below 1, or the smallest corner-to-side distance above 1), or the pair is charged
    1.01 (diam L + diam L') min(area L, area L') in U (an upper bound of the integral of area((L + e) meet L')
    over the directions e: such e lie in L' - L, of diameter at most diam L + diam L');
 4. for every patch L and every placed tile T of its colour (all translates within reach; reach proved from bounding
    boxes), unless all corners of T and L are less than 1 apart or their boxes are more than 1 apart: the intervals
    cover the directions e = s ((1-t^2)/(1+t^2), 2t/(1+t^2)), s = +-1, -1 <= t <= 1, exactly once; for an interval
    [t1, t2] with midpoint tc and r = t2 - t1:  |e(t) - e(tc)| <= r on it, so for every t in it
        area((L + e(t)) meet T)  <=  B := min(area(L), area(T meet W)),
    W = the polygon cut out by the box of L + e(tc) widened by r and by the sides of L + e(tc) moved outwards by r
    (W contains every point within r of L + e(tc)).  The angle of the interval is at most 2 (t2 - t1) / (1 + tmin^2).
    U = sum over patches, tiles and intervals of angle * B.
 5. p <= U / (pi |det|) (pi > 3.1415926), the probability that a unit segment, placed with uniform rotation and
    uniform translation modulo the lattice, has both ends of one colour: tile-tile pairs do not occur (certificate,
    strict), patch-patch pairs are excluded or charged (1, 3), and patch-tile pairs are counted in U (both orders: the factor 2
    against the 2 pi of the directions).
 6. the largest N with  N q + M(N) p < 1,  M(n) = n (1 + sqrt(8n - 7)) / 4  (sqrt rounded up).

The theorem this proves (elementary, no cited fact): every unit-distance graph in the plane with at most N vertices
has a proper 6-colouring.  Proof: let the graph have n <= N vertices and m edges.  Two unit circles share at most two
points, so two vertices have at most two common neighbours: sum_v C(deg v, 2) <= 2 C(n, 2), hence m <= M(n) <= M(N).
Place the graph at random as in 5.  The expected number of blank vertices is n q, of edges with both ends of one
colour m p; n q + m p < 1, so some placement has neither, and the colours of its vertices are a proper 6-colouring.

TWO SHARPER BOUNDS (this program = an integer-arithmetic version of the first program of the development with
two sharper bounds; same input format, same theorem; the older bounds stay valid and give a smaller N).
 3'. A charged pair of patches L, L' is charged  1.01 min(area(L) diam(L'), area(L') diam(L))  instead of
    1.01 (diam L + diam L') min(area L, area L').  Proof: the integral of area((L + e) meet L') over the unit
    vectors e is the integral over x in L of the angle of {e : x + e in L'}; these e lie in L' - x, a set of
    diameter diam L' <= 1/5, so they lie in an arc of angle 2 asin(diam L' / 2) <= 1.01 diam L'.  The same with L
    and L' exchanged (e to -e).
 4'. The window W of an interval.  Let nu = e(tc), tau = nu turned by a right angle (both rational unit vectors).
    For t in the interval, e(t) = cos(phi) nu + sin(phi) tau with |phi| <= 2 |t - tc| <= r, so
    e(t) - e(tc) = x tau - y nu with |x| <= r and 0 <= y <= r^2 / 2.  So for every vector n and every point z of
    L + e(t):   n.z  <=  max over L of n.(w + e(tc))  +  r |n.tau|  +  (r^2 / 2) max(0, -n.nu).        (*)
    W = the box of L + e(tc) widened by r (as before: |e(t) - e(tc)| <= r), cut by (*) for the outward normals n of
    the sides of L and for n = nu, -nu, tau, -tau.  W contains L + e(t) for every t of the interval, which is all
    that step 4 uses:  area((L + e(t)) meet T) <= min(area(L), area(T meet W)).

VERSION 3 (the bound 3'' for pairs of patches added; nothing else is changed).
 3''. A charged pair of placed patches L, L' (one colour).  J = the integral over all unit vectors e of
    area((L + e) meet L').  The CHECKER covers the directions by dyadic intervals of its own, nothing of it is
    read from the certificate: it starts from the four intervals of level 1 (s = +-1, t in [-1, 0] and [0, 1]) and
    treats every interval in one of three ways.  With W the window of 4' for the patch L and the interval, and
    Q = L' cut by the windows of the interval and of all the intervals above it (each of these windows contains
    L + e(t) for every t of the interval, so (L + e(t)) meet L' lies in Q):
      (a) area(Q) = 0: the interval adds nothing;
      (b) the interval is charged  angle * min(area L, area L', area Q)  (angle bound as in step 4);
      (c) the interval is cut in two halves, each treated in turn with Q.
    (b) is taken when the charge is at most 1/16 of the charge of 3' or the level is 24, and never above level 24.
    The intervals of kinds (a) and (b) cover every direction, so their sum is an upper bound of J.  The pair is
    charged the smaller of this sum and the charge of 3'.  Every term is rounded UP to a multiple of 2^-240.

Speed.  All coordinates are integers after multiplication by one power of two; a point of a clipped polygon is
kept as three integers (X, Y, Z) for (X / Z, Y / Z).  For intervals below width 2 / 2^9 the tile is first cut to a
box around the widened box of the interval's ancestor of width 2 / 2^9 (it contains the widened box of every
interval inside the ancestor, so the area of T meet W is unchanged).  U is the sum of the intervals' terms, each
rounded UP to a multiple of 2^-240.
Added 20 December 2026 after review: full convexity test, colour range (both in step 1; a failure stops the program).

usage: python3 -I check_relaxed.py CERT.json RELAXED.json [K: print B of every K-th interval, for dir_control.py,
       and the charge of every charged pair, for pair_control.py]
"""
import json
import sys
import time
from fractions import Fraction as F
from math import isqrt, gcd

if not __debug__:      # added 20 December 2026 after review
    raise SystemExit("run this program without -O: its checks are assert statements")


def area2(P):
    return sum(P[i][0] * P[(i + 1) % len(P)][1] - P[(i + 1) % len(P)][0] * P[i][1] for i in range(len(P)))


def clip(P, a, b, c):
    """the part of the polygon P in the half-plane a x + b y <= c (Sutherland-Hodgman; exact; the signed area of the
    result is the area of the part also when P is not convex)"""
    out = []
    n = len(P)
    if n == 0:
        return out
    f = [a * p[0] + b * p[1] - c for p in P]
    for i in range(n):
        j = (i + 1) % n
        if f[i] <= 0:
            out.append(P[i])
        if (f[i] < 0 and f[j] > 0) or (f[i] > 0 and f[j] < 0):
            t = f[i] / (f[i] - f[j])
            out.append((P[i][0] + t * (P[j][0] - P[i][0]), P[i][1] + t * (P[j][1] - P[i][1])))
    return out


def clipH(P, A, B, C):
    """as clip, for points (X, Y, Z) that stand for (X / Z, Y / Z), Z > 0, and integers A, B, C: the part with
    A x + B y <= C.  The crossing point of a side from p to q is (fp q - fq p), fp = A Xp + B Yp - C Zp."""
    out = []
    n = len(P)
    f = [A * X + B * Y - C * Z for X, Y, Z in P]
    for i in range(n):
        j = i + 1 if i + 1 < n else 0
        fi, fj = f[i], f[j]
        if fi <= 0:
            out.append(P[i])
        if (fi < 0 and fj > 0) or (fi > 0 and fj < 0):
            X, Y, Z = fi * P[j][0] - fj * P[i][0], fi * P[j][1] - fj * P[i][1], fi * P[j][2] - fj * P[i][2]
            if Z < 0:
                X, Y, Z = -X, -Y, -Z
            g = gcd(gcd(X, Y), Z)
            out.append((X // g, Y // g, Z // g))
    return out


def bbox(P):
    return (min(p[0] for p in P), min(p[1] for p in P), max(p[0] for p in P), max(p[1] for p in P))


def clip_box(P, bb):
    for a, b, c in ((1, 0, bb[2]), (-1, 0, -bb[0]), (0, 1, bb[3]), (0, -1, -bb[1])):
        P = clip(P, a, b, c)
        if not P:
            return P
    return P


def sqrt_up(x):
    """a rational s with s >= sqrt(x), x a non-negative Fraction"""
    n, d = x.numerator, x.denominator
    k = 10 ** 30
    s = F(isqrt(n * k * k // d) + 1, k)
    assert s * s >= x
    return s


def d2_point_seg(p, a, b):
    ux, uy = b[0] - a[0], b[1] - a[1]
    wx, wy = p[0] - a[0], p[1] - a[1]
    t = wx * ux + wy * uy
    uu = ux * ux + uy * uy
    if t <= 0:
        return wx * wx + wy * wy
    if t >= uu:
        return (p[0] - b[0]) ** 2 + (p[1] - b[1]) ** 2
    return (ux * wy - uy * wx) ** 2 / uu


def gap2(b1, b2):
    gx = max(b2[0] - b1[2], b1[0] - b2[2], 0)
    gy = max(b2[1] - b1[3], b1[1] - b2[3], 0)
    return gx * gx + gy * gy


def main():
    t00 = time.time()
    cert = json.load(open(sys.argv[1]))
    rel = json.load(open(sys.argv[2]))
    assert cert["format"] == "hn-certificate-1" and rel["format"] == "hn-relaxed-1"
    a = tuple(F(s) for s in cert["lattice"][0])
    b = tuple(F(s) for s in cert["lattice"][1])
    det = abs(a[0] * b[1] - a[1] * b[0])
    assert det > 0 and a[1] == 0 and a[0] > 0 and b[1] > 0, "lattice is expected as a = (ax, 0), b = (bx, by > 0)"
    tiles = [(t["colour"], [(F(x), F(y)) for x, y in t["points"]]) for t in cert["tiles"]]
    q0 = F(cert["uncoloured_fraction"])
    assert 1 - sum(F(area2(P), 2) for _, P in tiles) / det == q0, "the certificate's own claim does not match its tiles"
    strict = True
    for k, (c, P) in enumerate(tiles):
        assert area2(P) > 0
        D = 1
        for x, y in P:
            D = D * x.denominator // gcd(D, x.denominator)
            D = D * y.denominator // gcd(D, y.denominator)
        I = [(int(x * D), int(y * D)) for x, y in P]           # integers, for speed (tiles of many corners)
        dmax = max((px - qx) ** 2 + (py - qy) ** 2 for px, py in I for qx, qy in I)
        assert dmax <= D * D, f"tile {k}: diameter above 1"
        strict = strict and dmax < D * D
    patches = [(pa["colour"], [(F(x), F(y)) for x, y in pa["points"]], pa) for pa in rel["patches"]]
    print(f"certificate: {len(tiles)} tiles, q0 = {float(q0):.10e}; every tile of diameter {'below' if strict else 'at most'} 1; relaxed: {len(patches)} patches")
    # 1
    assert all(type(ck) is int and 0 <= ck <= 5 for ck, _ in tiles), "a tile colour is not an integer 0..5"      # added after review
    for i, (c, L, _) in enumerate(patches):
        n = len(L)
        assert n >= 3 and area2(L) > 0, f"patch {i}"
        for j in range(n):
            u, v, w = L[j], L[(j + 1) % n], L[(j + 2) % n]
            assert (v[0] - u[0]) * (w[1] - v[1]) - (v[1] - u[1]) * (w[0] - v[0]) > 0, f"patch {i} is not strictly convex"
            # added after review: no corner on the right of the side u v (with the left turns above and distinct corners: convex)
            assert all((v[0] - u[0]) * (z[1] - u[1]) - (v[1] - u[1]) * (z[0] - u[0]) >= 0 for z in L), f"patch {i} is not convex"
        assert len(set(L)) == n, f"patch {i}: a corner occurs twice"
        assert type(c) is int and 0 <= c <= 5, f"patch {i}: colour {c!r} is not an integer 0..5"
        assert max((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 for p in L for q in L) < 1
    # reach: all base tiles and patches lie in one box; a translate by m a + n b with |n| > nmax or |m| > mmax is
    # more than 1 away from that box in y or in x
    allb = [bbox(P) for _, P in tiles] + [bbox(L) for _, L, _ in patches]
    X0, Y0, X1, Y1 = min(x[0] for x in allb), min(x[1] for x in allb), max(x[2] for x in allb), max(x[3] for x in allb)
    nmax = 0
    while (nmax + 1) * b[1] - (Y1 - Y0) <= 1:
        nmax += 1
    mmax = 0
    while (mmax + 1) * a[0] - nmax * abs(b[0]) - (X1 - X0) <= 1:
        mmax += 1
    shifts = [(m, n, m * a[0] + n * b[0], n * b[1]) for m in range(-mmax, mmax + 1) for n in range(-nmax, nmax + 1)]
    print(f"reach: |m| <= {mmax}, |n| <= {nmax} ({len(shifts)} translates)")
    tb = [bbox(P) for _, P in tiles]
    # 2, 3
    parea = F(0)
    overlap = F(0)
    Upp = F(0)
    npp = 0
    pairs = []
    for i, (c, L, _) in enumerate(patches):
        lb = bbox(L)
        parea += F(area2(L), 2)
        half = [(v[1] - u[1], -(v[0] - u[0]), (v[1] - u[1]) * u[0] - (v[0] - u[0]) * u[1]) for u, v in zip(L, L[1:] + L[:1])]
        for k, (ck, P) in enumerate(tiles):
            for m, n, sx, sy in shifts:
                bb = (tb[k][0] + sx, tb[k][1] + sy, tb[k][2] + sx, tb[k][3] + sy)
                if bb[0] > lb[2] or bb[2] < lb[0] or bb[1] > lb[3] or bb[3] < lb[1]:
                    continue
                Q = clip_box([(x + sx, y + sy) for x, y in P], lb)
                for ha, hb, hc in half:
                    Q = clip(Q, ha, hb, hc)
                assert not Q or area2(Q) == 0, f"patch {i} overlaps tile {k}+({m},{n})"
        for j, (cj, L2, _) in enumerate(patches):
            for m, n, sx, sy in shifts:
                if j < i or (j == i and (m, n) <= (0, 0)):
                    continue
                M2 = [(x + sx, y + sy) for x, y in L2]
                mb = bbox(M2)
                if not (mb[0] > lb[2] or mb[2] < lb[0] or mb[1] > lb[3] or mb[3] < lb[1]):
                    Q = M2
                    for ha, hb, hc in half:
                        Q = clip(Q, ha, hb, hc)
                    if Q and area2(Q) != 0:
                        assert area2(Q) > 0
                        overlap += F(area2(Q), 2)
                if cj != c or gap2(lb, mb) > 1:
                    continue
                if max((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 for p in L for q in M2) < 1:
                    continue
                dmin = min(min(d2_point_seg(p, M2[e], M2[(e + 1) % len(M2)]) for p in L for e in range(len(M2))),
                           min(d2_point_seg(p, L[e], L[(e + 1) % len(L)]) for p in M2 for e in range(len(L))))
                if dmin > 1:
                    continue
                # unit pairs between these two patches are possible: (L + e) meets L' only for e in L' - L, a set
                # see 3' of the header
                d1 = sqrt_up(max((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 for p in L for q in L))
                d2 = sqrt_up(max((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2 for p in M2 for q in M2))
                assert d1 <= F(1, 5) and d2 <= F(1, 5)
                pairs.append((i, j, m, n, sx, sy, F(101, 100) * min(F(area2(L), 2) * d2, F(area2(M2), 2) * d1)))        # 3' of the header
    q = q0 - (parea - overlap) / det        # blank density <= q0 - (sum of areas - sum of pairwise overlaps) / det
    print(f"1-3: patches convex, in the blank set; patch pairs of one colour that may hold a unit pair: {len(pairs)};  t={time.time()-t00:.0f}s")
    print(f"q <= {q.numerator}/{q.denominator} = {float(q):.10e} (exact; patch area {float(parea):.6e}, pairwise overlaps {float(overlap):.3e})")
    # 4  (in integers; see 4' and "Speed" in the header)
    D0 = 1
    for v in list(a) + list(b) + [x for _, P in tiles for p in P for x in p] + [x for _, L, _ in patches for p in L for x in p]:
        D0 = D0 * v.denominator // gcd(D0, v.denominator)

    def I(x):
        v = x * D0
        assert v.denominator == 1
        return int(v)
    tilesI = [[(I(x), I(y), 1) for x, y in P] for _, P in tiles]
    ACC = 1 << 240
    DUMP = int(sys.argv[3]) if len(sys.argv) > 3 else 0      # control only: print B of every DUMP-th interval
    Unum = 0
    nint = 0
    LB = 9

    def window(Q, lbI, LI, edges, s, lv, ix):
        """Q (polygon, integer homogeneous points) cut by the window of 4' for the patch (lbI, LI, edges) and the
        interval (s, lv, ix); the same half-planes as in step 4 below"""
        two = 1 << lv
        an = 2 * ix + 1 - two
        den = two * two + an * an
        EX, EY = s * (two * two - an * an), s * 2 * an * two
        r = F(2, two)
        ex, ey = F(EX, den), F(EY, den)
        W = Q
        for A_, B_, rhs in ((1, 0, lbI[2] + D0 * (ex + r)), (-1, 0, -(lbI[0] + D0 * (ex - r))),
                            (0, 1, lbI[3] + D0 * (ey + r)), (0, -1, -(lbI[1] + D0 * (ey - r)))):
            W = clipH(W, A_ * rhs.denominator, B_ * rhs.denominator, rhs.numerator)
            if not W:
                return W
        for NA, NB, K0, NU in edges:
            dn = NA * EX + NB * EY
            rhs = K0 + F(D0 * dn, den) + F(D0 * abs(NB * EX - NA * EY), den) * r + F(D0 * max(0, -dn), den) * r * r / 2
            W = clipH(W, NA * rhs.denominator, NB * rhs.denominator, rhs.numerator)
            if not W:
                return W
        for NA, NB, ext in ((EX, EY, 0), (-EX, -EY, r * r / 2), (-EY, EX, r), (EY, -EX, r)):
            rhs = F(max(NA * X + NB * Y for X, Y in LI) + D0 * (NA * EX + NB * EY) // den + D0 * den * ext)
            W = clipH(W, NA * rhs.denominator, NB * rhs.denominator, rhs.numerator)
            if not W:
                return W
        return W

    def geometry(L):
        lb = bbox(L)
        ed = []
        for u, v in zip(L, L[1:] + L[:1]):
            na, nb_ = v[1] - u[1], -(v[0] - u[0])
            NA, NB = I(na), I(nb_)
            ed.append((NA, NB, NA * I(u[0]) + NB * I(u[1]), 0))
        return tuple(I(v) for v in lb), [(I(x), I(y)) for x, y in L], ed

    # 3'' of the header: the pairs of patches, by direction intervals of the checker's own
    LPMAX = 24
    nown = 0
    for i, j, m, n, sx, sy, crude in pairs:
        L, L2 = patches[i][1], patches[j][1]
        lbI, LI, ed = geometry(L)
        sxI, syI = I(sx), I(sy)
        cap = min(F(area2(L), 2), F(area2(L2), 2))
        tot = 0
        stack = [(s, 1, ix, [(I(x) + sxI, I(y) + syI, 1) for x, y in L2]) for s in (1, -1) for ix in (0, 1)]
        while stack:
            s, lv, ix, Q = stack.pop()
            W = window(Q, lbI, LI, ed, s, lv, ix)
            if not W:
                continue
            B = sum(F(W[k][0] * W[(k + 1) % len(W)][1] - W[(k + 1) % len(W)][0] * W[k][1], W[k][2] * W[(k + 1) % len(W)][2])
                    for k in range(len(W))) / (2 * D0 * D0)
            assert B >= 0
            if B == 0:
                continue
            two = 1 << lv
            an = 2 * ix + 1 - two
            t1, t2 = F(an - 1, two), F(an + 1, two)
            tmin2 = 0 if t1 < 0 < t2 else min(t1 * t1, t2 * t2)
            term = 2 * (t2 - t1) / (1 + tmin2) * min(cap, B)
            if lv >= LPMAX or 16 * term <= crude:
                tot += -((-term.numerator * ACC) // term.denominator)
                nown += 1
            else:
                stack.append((s, lv + 1, 2 * ix, W))
                stack.append((s, lv + 1, 2 * ix + 1, W))
        ch = min(crude, F(tot, ACC))
        if DUMP:
            print(f"PAIR {i} {j} {m} {n} {float(ch):.17e} {float(crude):.17e}")
        Upp += ch
        npp += 1
    print(f"3'': {npp} charged pairs of patches bounded by {nown} intervals of the checker's own: {float(Upp):.6e} (charge of 3' alone: {float(sum(c[6] for c in pairs)):.6e});  t={time.time()-t00:.0f}s", flush=True)
    for i, (c, L, pa) in enumerate(patches):
        lb = bbox(L)
        lbI = tuple(I(v) for v in lb)
        LI = [(I(x), I(y)) for x, y in L]
        aL = F(area2(L), 2)
        edges = []
        for u, v in zip(L, L[1:] + L[:1]):
            na, nb_ = v[1] - u[1], -(v[0] - u[0])
            NA, NB = I(na), I(nb_)
            edges.append((NA, NB, NA * I(u[0]) + NB * I(u[1]), sqrt_up(na * na + nb_ * nb_) * D0 * D0))
        parts = {(pt["tile"], pt["m"], pt["n"]): pt["intervals"] for pt in pa["parts"]}
        for k, (ck, P) in enumerate(tiles):
            if ck != c:
                continue
            for m, n, sx, sy in shifts:
                bb = (tb[k][0] + sx, tb[k][1] + sy, tb[k][2] + sx, tb[k][3] + sy)
                if gap2(lb, bb) > 1:
                    continue
                T = [(x + sx, y + sy) for x, y in P]
                if max((p[0] - z[0]) ** 2 + (p[1] - z[1]) ** 2 for p in T for z in L) < 1:
                    continue
                assert (k, m, n) in parts, f"patch {i}: no intervals for tile {k}+({m},{n})"
                iv = parts[(k, m, n)]
                sxI, syI = I(sx), I(sy)
                TI = [(x + sxI, y + syI, 1) for x, y, _ in tilesI[k]]
                lmax = max(lv for _, lv, _ in iv)
                for s in (1, -1):
                    # the intervals cover t in [-1, 1] exactly once: in units of 2 / 2^lmax they tile [0, 2^lmax)
                    lst = sorted((ix << (lmax - lv), (ix + 1) << (lmax - lv)) for ss, lv, ix in iv if ss == s)
                    assert lst and lst[0][0] == 0 and lst[-1][1] == 1 << lmax and all(lst[r][1] == lst[r + 1][0] for r in range(len(lst) - 1)), \
                        f"patch {i}, tile {k}+({m},{n}), s={s}: the intervals do not cover [-1, 1] once"
                cache = {}
                for s, lv, ix in iv:
                    assert s in (1, -1) and lv >= 1 and 0 <= ix < 1 << lv
                    nint += 1
                    two = 1 << lv
                    an = 2 * ix + 1 - two                       # tc = an / 2^lv,  r = 2 / 2^lv
                    den = two * two + an * an                   # 1 + tc^2 = den / 4^lv
                    EX, EY = s * (two * two - an * an), s * 2 * an * two          # e(tc) = (EX, EY) / den
                    if lv > LB:
                        key = (s, ix >> (lv - LB))
                        Q = cache.get(key)
                        if Q is None:                           # the tile cut to a box that contains every window of this bucket
                            t9 = 1 << LB
                            a9 = 2 * key[1] + 1 - t9
                            d9 = t9 * t9 + a9 * a9
                            ex9, ey9 = F(s * (t9 * t9 - a9 * a9), d9), F(s * 2 * a9 * t9, d9)
                            r9 = F(4, t9)                       # twice the radius of the bucket's interval
                            Q = TI
                            for A_, B_, rhs in ((1, 0, lbI[2] + D0 * (ex9 + r9)), (-1, 0, -(lbI[0] + D0 * (ex9 - r9))),
                                                (0, 1, lbI[3] + D0 * (ey9 + r9)), (0, -1, -(lbI[1] + D0 * (ey9 - r9)))):
                                Q = clipH(Q, A_ * rhs.denominator, B_ * rhs.denominator, rhs.numerator)
                                if not Q:
                                    break
                            cache[key] = Q
                    else:
                        Q = TI
                    if not Q:
                        continue
                    r = F(2, two)
                    ex, ey = F(EX, den), F(EY, den)
                    W = Q
                    for A_, B_, rhs in ((1, 0, lbI[2] + D0 * (ex + r)), (-1, 0, -(lbI[0] + D0 * (ex - r))),
                                        (0, 1, lbI[3] + D0 * (ey + r)), (0, -1, -(lbI[1] + D0 * (ey - r)))):
                        W = clipH(W, A_ * rhs.denominator, B_ * rhs.denominator, rhs.numerator)
                        if not W:
                            break
                    # 4' of the header: (*) for the sides of L and for nu, -nu, tau, -tau; (EX, EY) = den nu, (-EY, EX) = den tau
                    for NA, NB, K0, NU in edges:
                        if not W:
                            break
                        dn = NA * EX + NB * EY
                        rhs = K0 + F(D0 * dn, den) + F(D0 * abs(NB * EX - NA * EY), den) * r + F(D0 * max(0, -dn), den) * r * r / 2
                        W = clipH(W, NA * rhs.denominator, NB * rhs.denominator, rhs.numerator)
                    for NA, NB, ext in ((EX, EY, 0), (-EX, -EY, r * r / 2), (-EY, EX, r), (EY, -EX, r)):
                        if not W:
                            break
                        rhs = max(NA * X + NB * Y for X, Y in LI) + D0 * (NA * EX + NB * EY) // den + D0 * den * ext
                        rhs = F(rhs)
                        W = clipH(W, NA * rhs.denominator, NB * rhs.denominator, rhs.numerator)
                    if not W:
                        continue
                    B = sum(F(W[j][0] * W[(j + 1) % len(W)][1] - W[(j + 1) % len(W)][0] * W[j][1], W[j][2] * W[(j + 1) % len(W)][2])
                            for j in range(len(W))) / (2 * D0 * D0)
                    assert B >= 0
                    if DUMP and nint % DUMP == 0:
                        print(f"DUMP {i} {k} {m} {n} {s} {lv} {ix} {float(B):.17e}")
                    if B == 0:
                        continue
                    t1, t2 = F(an - 1, two), F(an + 1, two)
                    tmin2 = 0 if t1 < 0 < t2 else min(t1 * t1, t2 * t2)
                    term = 2 * (t2 - t1) / (1 + tmin2) * min(aL, B)
                    Unum += -((-term.numerator * ACC) // term.denominator)      # rounded UP to a multiple of 1 / ACC
        if i % 50 == 49:
            print(f"  patch {i + 1} of {len(patches)}: intervals so far {nint}, U <= {Unum / ACC:.6e}, t={time.time()-t00:.0f}s", flush=True)
    U = F(Unum, ACC)
    # 5
    print(f"patch-patch pairs of one colour that may be 1 apart: {npp}; their share of U: {float(Upp):.6e} of {float(U + Upp):.6e}")
    U += Upp
    p = U / det * F(10 ** 7, 31415926)
    print(f"4-5: {nint} intervals; U = {float(U):.10e};  p <= {float(p):.10e} (exact rational bound, shown rounded)")
    # 6

    def ok(n):
        s = F(isqrt(8 * n - 7) + 1)
        return n * q + F(n) * (1 + s) / 4 * p < 1
    lo, hi = 1, 10 ** 6
    assert ok(lo) and not ok(hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ok(mid):
            lo = mid
        else:
            hi = mid
    N = lo
    s = isqrt(8 * N - 7) + 1
    print(f"6: N q + M(N) p < 1 for N = {N}:  N q = {float(N * q):.8f},  M(N) <= {float(F(N) * (1 + s) / 4):.1f},  M(N) p <= {float(F(N) * (1 + s) / 4 * p):.8f}")
    print(f"VERIFIED (given that tools/check_certificate.py certifies {sys.argv[1]}): every unit-distance graph with at most {N} vertices is 6-colourable")
    return 0


if __name__ == "__main__":
    sys.exit(main())
