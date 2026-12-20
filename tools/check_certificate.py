#!/usr/bin/env python3
"""Exact check of a certificate for a periodic colouring with holes.

Stand-alone: imports nothing from the optimiser, only the Python standard library;
all arithmetic is with integers and fractions.Fraction.

Certificate (JSON, "format": "hn-certificate-1"):
    lattice: [[ax, ay], [bx, by]]            rationals as strings "p/q"
    tiles:   [{"colour": c, "points": [[x, y], ...]}, ...]
             polygons, counter-clockwise, rational corners; the coloured set
             is the union of all tiles and all their translates by m*a + n*b
    uncoloured_fraction: "p/q"               the claim

Checked, exactly:
  1. every tile is a simple polygon (counter-clockwise, positive area);
  2. placed tiles (every tile and every lattice translate within reach) have
     pairwise disjoint interiors;
  3. (R1) every tile has squared diameter <= 1;
  4. (R2) two different placed tiles of one colour have squared distance
     >= 1, or their union has squared diameter <= 1;
  5. 1 - (sum of tile areas) / (cell area) equals the claim.

Reach: a translate T + v of a tile can come within distance 1 of a tile S
(or overlap it) only if their bounding boxes are less than 1 apart in both
x and y; this puts v in a rectangle, hence (m, n) in a box computed exactly
from the rectangle's corners.  Every (m, n) in that box is then tested.

Since 4. is checked after 3., the distance of two tiles that do not meet is
the smallest distance between their boundaries (a tile of diameter <= 1
cannot contain a point at distance >= 1 from its boundary), and the
diameter of a polygon or of a union of two is the largest distance between
corners.

Usage: python3 tools/check_certificate.py CERT.json
Prints "CERTIFIED uncoloured fraction = p/q (≈ ...), rho ≈ ..." and exits 0,
or "FAILED: ..." with the first failure and exits 1.
"""
import json
import sys
from fractions import Fraction
from math import lcm

FORMAT = "hn-certificate-1"


class Failure(Exception):
    pass


# ------------------------------------------------------------- arithmetic
def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_segment(a, b, p):
    """p collinear with a, b: is it within the closed segment?"""
    return min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= p[1] <= max(a[1], b[1])


def seg_intersect(p1, p2, q1, q2):
    """Do the closed segments p1p2 and q1q2 meet?"""
    o1, o2 = orient(p1, p2, q1), orient(p1, p2, q2)
    o3, o4 = orient(q1, q2, p1), orient(q1, q2, p2)
    if ((o1 > 0 and o2 < 0) or (o1 < 0 and o2 > 0)) and ((o3 > 0 and o4 < 0) or (o3 < 0 and o4 > 0)):
        return True
    if o1 == 0 and on_segment(p1, p2, q1):
        return True
    if o2 == 0 and on_segment(p1, p2, q2):
        return True
    if o3 == 0 and on_segment(q1, q2, p1):
        return True
    if o4 == 0 and on_segment(q1, q2, p2):
        return True
    return False


def d2_point_seg(p, a, b):
    """Squared distance from p to the segment ab, as (num, den) integers."""
    vx, vy = b[0] - a[0], b[1] - a[1]
    wx, wy = p[0] - a[0], p[1] - a[1]
    t = wx * vx + wy * vy
    vv = vx * vx + vy * vy
    if t <= 0:
        return wx * wx + wy * wy, 1
    if t >= vv:
        ux, uy = p[0] - b[0], p[1] - b[1]
        return ux * ux + uy * uy, 1
    cr = vx * wy - vy * wx
    return cr * cr, vv


def less(a, b):
    """a < b for (num, den) pairs with den > 0."""
    return a[0] * b[1] < b[0] * a[1]


def area2(P):
    s = 0
    n = len(P)
    for i in range(n):
        x0, y0 = P[i]
        x1, y1 = P[(i + 1) % n]
        s += x0 * y1 - x1 * y0
    return s


def bbox(P):
    xs = [p[0] for p in P]
    ys = [p[1] for p in P]
    return min(xs), max(xs), min(ys), max(ys)


def diam2(P):
    best = 0
    for i in range(len(P)):
        for j in range(i + 1, len(P)):
            dx, dy = P[i][0] - P[j][0], P[i][1] - P[j][1]
            best = max(best, dx * dx + dy * dy)
    return best


def cross_diam2(P, Q):
    best = 0
    for p in P:
        for q in Q:
            dx, dy = p[0] - q[0], p[1] - q[1]
            best = max(best, dx * dx + dy * dy)
    return best


# ---------------------------------------------------------------- polygons
def check_simple(P):
    n = len(P)
    if n < 3:
        return "fewer than 3 corners"
    for i in range(n):
        if P[i] == P[(i + 1) % n]:
            return f"corners {i} and {(i + 1) % n} coincide"
    for i in range(n):
        a, b, c = P[i - 1], P[i], P[(i + 1) % n]
        if orient(a, b, c) == 0 and (a[0] - b[0]) * (c[0] - b[0]) + (a[1] - b[1]) * (c[1] - b[1]) > 0:
            return f"edges at corner {i} fold back on each other"
    for i in range(n):
        for j in range(i + 1, n):
            if j == i + 1 or (i == 0 and j == n - 1):
                continue
            if seg_intersect(P[i], P[(i + 1) % n], P[j], P[(j + 1) % n]):
                return f"edges {i} and {j} meet"
    if area2(P) <= 0:
        return "area is not positive (loop not counter-clockwise?)"
    return None


def classify(pt, Q):
    """+1 strictly inside polygon Q, 0 on its boundary, -1 outside (pt may be Fractions)."""
    n = len(Q)
    for i in range(n):
        a, b = Q[i], Q[(i + 1) % n]
        if orient(a, b, pt) == 0 and on_segment(a, b, pt):
            return 0
    x, y = pt
    inside = False
    for i in range(n):
        (x0, y0), (x1, y1) = Q[i], Q[(i + 1) % n]
        if (y0 > y) != (y1 > y):
            # x-coordinate of the crossing compared with x, without division
            lhs = (x - x0) * (y1 - y0)
            rhs = (x1 - x0) * (y - y0)
            if (y1 - y0 > 0 and lhs < rhs) or (y1 - y0 < 0 and lhs > rhs):
                inside = not inside
    return 1 if inside else -1


def boundary_vs(P, Q):
    """'inside' if part of P's boundary lies in the interior of Q; 'on' if all of
    it lies on Q's boundary; 'out' otherwise."""
    all_on = True
    qb = bbox(Q)
    n, m = len(P), len(Q)
    for i in range(n):
        p0, p1 = P[i], P[(i + 1) % n]
        if max(p0[0], p1[0]) < qb[0] or min(p0[0], p1[0]) > qb[1] or \
           max(p0[1], p1[1]) < qb[2] or min(p0[1], p1[1]) > qb[3]:
            all_on = False
            continue
        dx, dy = p1[0] - p0[0], p1[1] - p0[1]
        dd = dx * dx + dy * dy
        ts = {Fraction(0), Fraction(1)}
        for j in range(m):
            q0, q1 = Q[j], Q[(j + 1) % m]
            if not seg_intersect(p0, p1, q0, q1):
                continue
            ex, ey = q1[0] - q0[0], q1[1] - q0[1]
            den = dx * ey - dy * ex
            if den == 0:  # collinear overlap
                for q in (q0, q1):
                    t = Fraction((q[0] - p0[0]) * dx + (q[1] - p0[1]) * dy, dd)
                    if 0 < t < 1:
                        ts.add(t)
            else:
                t = Fraction((q0[0] - p0[0]) * ey - (q0[1] - p0[1]) * ex, den)
                if 0 < t < 1:
                    ts.add(t)
        ts = sorted(ts)
        for ta, tb in zip(ts, ts[1:]):
            tm = (ta + tb) / 2
            c = classify((p0[0] + tm * dx, p0[1] + tm * dy), Q)
            if c > 0:
                return "inside"
            if c < 0:
                all_on = False
    return "on" if all_on else "out"


def interiors_meet(P, Q):
    a = boundary_vs(P, Q)
    if a != "out":
        return True  # 'inside', or P's boundary on Q's: the same polygon
    return boundary_vs(Q, P) == "inside"


def dmin2(P, Q):
    """Smallest squared distance between the boundaries, as (num, den); (0, 1) if they meet."""
    best = None
    n, m = len(P), len(Q)
    for i in range(n):
        p0, p1 = P[i], P[(i + 1) % n]
        for j in range(m):
            q0, q1 = Q[j], Q[(j + 1) % m]
            if seg_intersect(p0, p1, q0, q1):
                return (0, 1)
    for A, B in ((P, Q), (Q, P)):
        k = len(B)
        for p in A:
            for j in range(k):
                d = d2_point_seg(p, B[j], B[(j + 1) % k])
                if best is None or less(d, best):
                    best = d
    return best


# ------------------------------------------------------------------- check
def _frac(s):
    return Fraction(str(s))


def check(cert):
    """Check a certificate (a dict).  Returns a dict with keys ok, message,
    and on success fraction (Fraction), rho (float), slack_r1, slack_r2
    (smallest exact slacks in squared units over the pairs within reach),
    pairs_disjoint, pairs_r2."""
    try:
        return _check(cert)
    except Failure as e:
        return {"ok": False, "message": f"FAILED: {e}"}


def _check(cert):
    if cert.get("format") != FORMAT:
        raise Failure(f"unknown format {cert.get('format')!r}")
    L = [[_frac(x) for x in row] for row in cert["lattice"]]
    tiles = [(int(t["colour"]), [(_frac(x), _frac(y)) for x, y in t["points"]]) for t in cert["tiles"]]
    claim = _frac(cert["uncoloured_fraction"])
    # common denominator: work in integers
    dens = [x.denominator for row in L for x in row]
    dens += [c.denominator for _, P in tiles for p in P for c in p]
    D = 1
    for d in dens:
        D = lcm(D, d)
    a = (int(L[0][0] * D), int(L[0][1] * D))
    b = (int(L[1][0] * D), int(L[1][1] * D))
    det = a[0] * b[1] - a[1] * b[0]
    if det == 0:
        raise Failure("the lattice is degenerate")
    T = [(c, [(int(x * D), int(y * D)) for x, y in P]) for c, P in tiles]
    one = D * D  # squared length 1 in integer units
    # 1. simple
    for i, (c, P) in enumerate(T):
        why = check_simple(P)
        if why:
            raise Failure(f"tile {i} (colour {c}) is not a simple counter-clockwise polygon: {why}")
    # 3. R1
    slack_r1 = None
    for i, (c, P) in enumerate(T):
        d2 = diam2(P)
        if d2 > one:
            raise Failure(f"R1: tile {i} (colour {c}) has squared diameter "
                          f"{Fraction(d2, one)} ≈ {d2 / one:.12g} > 1")
        s = Fraction(one - d2, one)
        slack_r1 = s if slack_r1 is None else min(slack_r1, s)
    # reach
    boxes = [bbox(P) for _, P in T]

    def translates(i, j):
        bi, bj = boxes[i], boxes[j]
        X0, X1 = bi[0] - bj[1] - D, bi[1] - bj[0] + D
        Y0, Y1 = bi[2] - bj[3] - D, bi[3] - bj[2] + D
        ms, ns = [], []
        for vx in (X0, X1):
            for vy in (Y0, Y1):
                ms.append(Fraction(vx * b[1] - vy * b[0], det))
                ns.append(Fraction(a[0] * vy - a[1] * vx, det))
        out = []
        for m in range(_floor(min(ms)), _ceil(max(ms)) + 1):
            for n in range(_floor(min(ns)), _ceil(max(ns)) + 1):
                vx = m * a[0] + n * b[0]
                vy = m * a[1] + n * b[1]
                if X0 <= vx <= X1 and Y0 <= vy <= Y1:
                    out.append((m, n, vx, vy))
        return out

    pairs_disjoint = 0
    pairs_r2 = 0
    slack_r2 = None
    for i in range(len(T)):
        ci, P = T[i]
        bi = boxes[i]
        for j in range(i, len(T)):
            cj, Q0 = T[j]
            bj = boxes[j]
            for m, n, vx, vy in translates(i, j):
                if i == j and (m, n) <= (0, 0):
                    continue  # the tile itself, or the mirror pair (j, i, -v)
                Q = [(x + vx, y + vy) for x, y in Q0]
                where = f"tile {i} and tile {j} + ({m})a + ({n})b"
                # 2. interiors (only if the open boxes overlap)
                if bi[0] < bj[1] + vx and bj[0] + vx < bi[1] and bi[2] < bj[3] + vy and bj[2] + vy < bi[3]:
                    pairs_disjoint += 1
                    if interiors_meet(P, Q):
                        raise Failure(f"overlap: {where}: interiors meet")
                # 4. R2
                if ci == cj:
                    pairs_r2 += 1
                    dn, dd = dmin2(P, Q)
                    if dn >= one * dd:
                        s = Fraction(dn, dd * one) - 1
                    else:
                        du = cross_diam2(P, Q)
                        du = max(du, diam2(P), diam2(Q))
                        if du > one:
                            raise Failure(
                                f"R2: {where} (colour {ci}): squared distance "
                                f"{Fraction(dn, dd * one)} ≈ {dn / (dd * one):.12g} < 1 and squared "
                                f"diameter of the union ≈ {du / one:.12g} > 1")
                        s = Fraction(one - du, one)
                    slack_r2 = s if slack_r2 is None else min(slack_r2, s)
    # 5. the fraction
    tot2 = sum(area2(P) for _, P in T)   # twice the area, in units 1/D^2
    cell2 = 2 * abs(det)
    frac = 1 - Fraction(tot2, cell2)
    if frac < 0:
        raise Failure("tile areas exceed the cell area")
    if frac != claim:
        raise Failure(f"claimed uncoloured fraction {claim} ≈ {float(claim):.12g} but the tiles give "
                      f"{frac} ≈ {float(frac):.12g}")
    rho = float("inf") if frac == 0 else float(1 / frac)
    msg = (f"CERTIFIED uncoloured fraction = {frac.numerator}/{frac.denominator} "
           f"(≈ {float(frac):.12g}), rho ≈ {rho:.10f}")
    return {"ok": True, "message": msg, "fraction": frac, "rho": rho,
            "slack_r1": slack_r1, "slack_r2": slack_r2,
            "pairs_disjoint": pairs_disjoint, "pairs_r2": pairs_r2,
            "tiles": len(T), "colours": len({c for c, _ in T})}


def _floor(q):
    return q.numerator // q.denominator


def _ceil(q):
    return -((-q.numerator) // q.denominator)


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if len(argv) != 1:
        print("usage: python3 tools/check_certificate.py CERT.json")
        return 2
    with open(argv[0]) as fh:
        cert = json.load(fh)
    res = check(cert)
    print(res["message"])
    if res["ok"]:
        def f(s):
            return "none" if s is None else f"{float(s):.6g}"
        print(f"(exact) tiles {res['tiles']}, colours {res['colours']}; pairs within reach: "
              f"{res['pairs_disjoint']} checked for overlap, {res['pairs_r2']} of one colour; "
              f"smallest squared slack R1 {f(res['slack_r1'])}, R2 {f(res['slack_r2'])}")
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
