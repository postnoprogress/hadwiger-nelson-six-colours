#!/usr/bin/env python3
"""Turn a certificate (JSON, format hn-certificate-1) into a Lean file.

Usage (from the folder lean/):
    python3 scripts/cert_to_lean.py CERT.json [--name NAME] [--colours 6] [--out HN/Certs/NAME.lean]

What it does, exactly, with rational arithmetic (fractions.Fraction):
  1. reads the lattice, the tiles (simple counter-clockwise polygons) and the claimed
     uncoloured fraction;
  2. cuts every tile into strictly convex pieces, because the Lean checker takes only strictly
     convex tiles: corners where the boundary goes straight on are dropped (same set), then the
     polygon is cut into triangles by ear clipping and neighbouring pieces are merged again as
     long as the result stays strictly convex (Hertel-Mehlhorn). A piece lies in its tile and
     all pieces of one tile have the tile's colour, so the pieces pass every check the tiles
     pass; the areas add up to the tile's area, so the fraction does not change;
  3. writes a Lean file with the certificate as a term, the check by `native_decide`, and the
     theorem `PartialColouring K (q : ℝ)` with q the claimed fraction (with --refuse, for a
     must-refuse test, only the theorem `check K = false`).

This script is not trusted: whatever it writes is checked by Lean (`Certificate.check`), and
the final theorem mentions only `PartialColouring` and the number.
"""
import argparse
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

FORMAT = "hn-certificate-1"


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def area2(P):
    return sum(P[i][0] * P[(i + 1) % len(P)][1] - P[(i + 1) % len(P)][0] * P[i][1] for i in range(len(P)))


def strictly_convex(P):
    n = len(P)
    if n < 3 or len(set(P)) != n:
        return False
    for i in range(n):
        a, b = P[i], P[(i + 1) % n]
        for p in P:
            if p != a and p != b and orient(a, b, p) <= 0:
                return False
    return True


def drop_straight(P):
    """Drop corners where the boundary goes straight on (the set is the same)."""
    P = list(P)
    changed = True
    while changed and len(P) > 3:
        changed = False
        for i in range(len(P)):
            a, b, c = P[i - 1], P[i], P[(i + 1) % len(P)]
            if orient(a, b, c) == 0:
                del P[i]
                changed = True
                break
    return P


def in_closed_triangle(p, a, b, c):
    return orient(a, b, p) >= 0 and orient(b, c, p) >= 0 and orient(c, a, p) >= 0


def triangulate(P):
    """Ear clipping of a simple counter-clockwise polygon without straight corners. An ear is
    a strictly convex corner whose triangle contains no other corner (closed triangle)."""
    idx = list(range(len(P)))
    tris = []
    while len(idx) > 3:
        for k in range(len(idx)):
            i0, i1, i2 = idx[k - 1], idx[k], idx[(k + 1) % len(idx)]
            a, b, c = P[i0], P[i1], P[i2]
            if orient(a, b, c) <= 0:
                continue
            if any(in_closed_triangle(P[j], a, b, c) for j in idx if j not in (i0, i1, i2)):
                continue
            tris.append([i0, i1, i2])
            del idx[k]
            break
        else:
            raise SystemExit("ear clipping failed (polygon not simple, or degenerate)")
    tris.append(idx)
    return tris


def merge(P, pieces):
    """Merge pieces (lists of corner indices, counter-clockwise) across shared edges while the
    union stays strictly convex."""
    pieces = [list(q) for q in pieces]
    changed = True
    while changed:
        changed = False
        for x in range(len(pieces)):
            for y in range(x + 1, len(pieces)):
                A, B = pieces[x], pieces[y]
                for i in range(len(A)):
                    u, v = A[i], A[(i + 1) % len(A)]      # edge u -> v of A
                    if any(B[j] == v and B[(j + 1) % len(B)] == u for j in range(len(B))):
                        a = A[i + 1:] + A[:i + 1]          # v ... u
                        j = B.index(u)
                        b = B[j:] + B[:j]                  # u ... v
                        cand = a + b[1:-1]
                        if strictly_convex([P[t] for t in cand]):
                            pieces[x] = cand
                            del pieces[y]
                            changed = True
                        break
                if changed:
                    break
            if changed:
                break
    return pieces


def convex_pieces(P):
    P = drop_straight(P)
    if area2(P) <= 0:
        raise SystemExit("a tile is not counter-clockwise")
    if strictly_convex(P):
        return [P]
    pieces = merge(P, triangulate(P))
    out = [[P[t] for t in q] for q in pieces]
    assert all(strictly_convex(q) for q in out)
    assert sum(area2(q) for q in out) == area2(P)
    return out


def lean_q(q):
    q = Fraction(q)
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} / {q.denominator} : ℚ)"


def lean_pt(p):
    return f"⟨{lean_q(p[0])}, {lean_q(p[1])}⟩"


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("cert")
    ap.add_argument("--name", help="Lean name (default: from the file name)")
    ap.add_argument("--colours", type=int, default=6)
    ap.add_argument("--out", help="output file (default HN/Certs/<Name>.lean)")
    ap.add_argument("--refuse", action="store_true",
                    help="a must-refuse certificate: write the theorem `check K = false` instead")
    args = ap.parse_args(argv)
    cert = json.load(open(args.cert))
    if cert.get("format") != FORMAT:
        raise SystemExit(f"unknown format {cert.get('format')!r}")
    stem = Path(args.cert).name.split(".")[0]
    name = args.name or "cert_" + re.sub(r"[^A-Za-z0-9]", "_", stem)
    module = name[0].upper() + name[1:]
    out = Path(args.out or f"HN/Certs/{module}.lean")
    F = lambda s: Fraction(str(s))
    a = [F(x) for x in cert["lattice"][0]]
    b = [F(x) for x in cert["lattice"][1]]
    claim = F(cert["uncoloured_fraction"])
    tiles = []
    for t in cert["tiles"]:
        P = [(F(x), F(y)) for x, y in t["points"]]
        for q in convex_pieces(P):
            tiles.append((int(t["colour"]), q))
    k = args.colours
    lines = [
        f"/- Generated by scripts/cert_to_lean.py from {Path(args.cert).name}; do not edit.",
        f"   {len(cert['tiles'])} tiles, cut into {len(tiles)} strictly convex pieces. -/",
        "import HN.Soundness",
        "",
        "namespace HN.Certs",
        "",
        "-- long corner lists need a deeper elaboration recursion (an elaboration limit only)",
        "set_option maxRecDepth 100000",
        "",
        f"/-- The certificate {stem}. -/",
        f"def {name} : Certificate where",
        f"  a := {lean_pt(a)}",
        f"  b := {lean_pt(b)}",
        f"  claim := {lean_q(claim)}",
        "  tiles := [",
    ]
    for i, (c, q) in enumerate(tiles):
        sep = "," if i + 1 < len(tiles) else ""
        pts = ", ".join(lean_pt(p) for p in q)
        lines.append(f"    {{ colour := {c}, corners := [{pts}] }}{sep}")
    lines += ["  ]", ""]
    if args.refuse:
        lines += [
            f"/-- The checker REFUSES {stem} (a must-refuse certificate; `native_decide`). -/",
            f"theorem {name}_refused : {name}.check {k} = false := by native_decide",
            "",
        ]
    else:
        lines += [
            f"/-- The checker accepts {stem} (evaluated by compiled code: `native_decide`). -/",
            f"theorem {name}_check : {name}.check {k} = true := by native_decide",
            "",
            f"/-- The plane has a periodic partial {k}-colouring with uncoloured density",
            f"`{claim.numerator}/{claim.denominator}` (≈ {float(claim):.10g}, rho ≈ {float(1 / claim) if claim else float('inf'):.6f}). -/",
            f"theorem partial_colouring_{name} :",
            f"    PartialColouring {k} ({lean_q(claim)} : ℝ) :=",
            f"  Certificate.check_sound_claim {name} {name}_check",
            "",
        ]
    lines += ["end HN.Certs", ""]
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text("\n".join(lines))
    print(f"wrote {out}: {len(cert['tiles'])} tiles -> {len(tiles)} convex pieces; module HN.Certs.{module}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
