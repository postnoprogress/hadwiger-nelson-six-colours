#!/usr/bin/env python3
"""Draw the periodic partial 6-colouring and its coloured patches.

Usage: python3 tools/draw_pattern.py data/i2-16931.cert.json data/i2-16931.relaxed.json figures/i2-16931.png
       python3 tools/draw_pattern.py --cols 2 data/i2-16931.cert.json data/i2-16931.relaxed.json figures/i2-16931-2x2.png
(--cols 2: the same four panels in two rows of two, sized for a text column about 166 mm wide at 300 dpi)

Needs matplotlib.  Only a picture: nothing in it is used by any proof or check.
Left: the 12 tiles of one period cell and their translates (one colour per colour class),
the period cell outlined, the 18 holes of each cell marked by circles.
Other panels: a slit-shaped hole, its tip, and a small hole, enlarged; white = blank
(uncoloured), the convex patches drawn in their colour with a black outline.
"""
import json
import sys
from collections import defaultdict
from fractions import Fraction

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Polygon, Circle  # noqa: E402

# Okabe-Ito colours (distinguishable with the common colour-vision deficiencies)
PALETTE = ["#E69F00", "#56B4E9", "#009E73", "#F0E442", "#0072B2", "#D55E00"]


def num(s):
    return float(Fraction(s))


def load(cert_path, relaxed_path):
    cert = json.load(open(cert_path))
    a = [num(v) for v in cert["lattice"][0]]
    b = [num(v) for v in cert["lattice"][1]]
    tiles = [(t["colour"], [(num(x), num(y)) for x, y in t["points"]]) for t in cert["tiles"]]
    rel = json.load(open(relaxed_path))
    patches = [(p["face"], p["colour"], [(num(x), num(y)) for x, y in p["points"]]) for p in rel["patches"]]
    return a, b, tiles, patches


def placed(a, b, polys, rng=3):
    for m in range(-rng, rng + 1):
        for n in range(-rng, rng + 1):
            dx, dy = m * a[0] + n * b[0], m * a[1] + n * b[1]
            for item in polys:
                yield item[:-1], [(x + dx, y + dy) for x, y in item[-1]]


def draw(ax, a, b, tiles, patches, box, edge_lw, patch_lw):
    x0, y0, x1, y1 = box
    for (c,), P in placed(a, b, tiles):
        xs = [p[0] for p in P]
        ys = [p[1] for p in P]
        if max(xs) < x0 or min(xs) > x1 or max(ys) < y0 or min(ys) > y1:
            continue
        ax.add_patch(Polygon(P, closed=True, facecolor=PALETTE[c], edgecolor="#333333", lw=edge_lw))
    if patches is not None:
        for (face, c), P in placed(a, b, patches):
            xs = [p[0] for p in P]
            ys = [p[1] for p in P]
            if max(xs) < x0 or min(xs) > x1 or max(ys) < y0 or min(ys) > y1:
                continue
            ax.add_patch(Polygon(P, closed=True, facecolor=PALETTE[c], edgecolor="black", lw=patch_lw))
    ax.set_xlim(x0, x1)
    ax.set_ylim(y0, y1)
    ax.set_aspect("equal")
    ax.set_facecolor("white")


def main():
    args = sys.argv[1:]
    cols = 4
    if "--cols" in args:
        i = args.index("--cols")
        cols = int(args[i + 1])
        del args[i:i + 2]
        if cols not in (2, 4):
            sys.exit("--cols must be 2 or 4")
    cert_path, relaxed_path, out = args[:3]
    a, b, tiles, patches = load(cert_path, relaxed_path)
    faces = defaultdict(list)
    for face, c, P in patches:
        faces[face].extend(P)
    boxes = {}
    for f, pts in faces.items():
        xs = [p[0] for p in pts]
        ys = [p[1] for p in pts]
        boxes[f] = (min(xs), min(ys), max(xs), max(ys))
    size = {f: max(bx[2] - bx[0], bx[3] - bx[1]) for f, bx in boxes.items()}
    big = max(size, key=size.get)
    small = min(size, key=size.get)

    if cols == 4:
        fig, axes = plt.subplots(1, 4, figsize=(20, 5.6), gridspec_kw={"width_ratios": [1.6, 1, 1, 1]})
        lw, title0, title, ticks, dpi, pad = 1.0, {}, 10, 7, 130, {}
    else:
        fig, axes = plt.subplots(2, 2, figsize=(6.6, 6.9))
        axes = axes.ravel()
        lw, title0, title, ticks, dpi, pad = 0.6, {"fontsize": 9}, 9, 8, 300, {"w_pad": 1.5}
    # overview
    cx = (a[0] + b[0]) / 2
    cy = (a[1] + b[1]) / 2
    w = 1.25 * max(a[0], b[1])
    box = (cx - w / 2 - 0.6, cy - w / 2.6, cx + w / 2 + 0.6, cy + w / 2.6)
    draw(axes[0], a, b, tiles, None, box, 0.3 * lw, 0)
    cell = [(0, 0), (a[0], a[1]), (a[0] + b[0], a[1] + b[1]), (b[0], b[1])]
    axes[0].add_patch(Polygon(cell, closed=True, fill=False, edgecolor="black", lw=1.5 * lw, ls="--"))
    for f, bx in boxes.items():
        r = 0.06 if f == big else 0.04
        for m in range(-2, 3):
            for n in range(-2, 3):
                x = (bx[0] + bx[2]) / 2 + m * a[0] + n * b[0]
                y = (bx[1] + bx[3]) / 2 + m * a[1] + n * b[1]
                axes[0].add_patch(Circle((x, y), r, fill=False, edgecolor="black", lw=0.6 * lw))
    axes[0].set_title("12 tiles per period cell (dashed); holes circled", **title0)
    # the patch of the slit-shaped hole that lies farthest from the hole's centre: its tip
    bx = boxes[big]
    mx, my = (bx[0] + bx[2]) / 2, (bx[1] + bx[3]) / 2
    tip = max((P for f, c, P in patches if f == big),
              key=lambda P: (sum(p[0] for p in P) / len(P) - mx) ** 2 + (sum(p[1] for p in P) / len(P) - my) ** 2)
    tx = [p[0] for p in tip]
    ty = [p[1] for p in tip]
    tbox = (min(tx), min(ty), max(tx), max(ty))
    views = ((axes[1], bx, 0.6, "a slit-shaped hole"), (axes[2], tbox, 2.5, "the tip of that hole"),
             (axes[3], boxes[small], 0.6, "a small hole"))
    for ax, bx, factor, name in views:
        mx, my = (bx[0] + bx[2]) / 2, (bx[1] + bx[3]) / 2
        h = factor * max(bx[2] - bx[0], bx[3] - bx[1])
        draw(ax, a, b, tiles, patches, (mx - h, my - h, mx + h, my + h), 0.4 * lw, 0.4 * lw)
        ax.set_title(f"{name}, enlarged (view {2 * h:.2g} wide)\nwhite: uncoloured; outlined: coloured patches", fontsize=title)
        ax.ticklabel_format(useOffset=False)
        ax.tick_params(labelsize=ticks)
    if cols == 2:
        axes[0].tick_params(labelsize=ticks)
    fig.tight_layout(**pad)
    fig.savefig(out, dpi=dpi)
    print("wrote", out)


if __name__ == "__main__":
    main()
