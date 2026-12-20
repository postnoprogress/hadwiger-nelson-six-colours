# File formats

All rational numbers are strings `"p/q"` (or integers as strings). Coordinates are in units of the
forbidden distance 1. Two formats are specified here. The floating-point pattern file
`data/i2-16931.json` (format `hn-pattern-1`) is read by no check and is not specified.

## `hn-certificate-1` (`data/*.cert.json`)

```
{"format": "hn-certificate-1",
 "lattice": [[ax, ay], [bx, by]],               the period lattice Z a + Z b
 "tiles": [{"colour": c, "points": [[x, y], ...]}, ...],
                                                 simple polygons, counter-clockwise
 "uncoloured_fraction": "p/q",                   the claim q0
 ...}                                            other keys are informative only
```

The colouring: a point in the interior of a tile, or of a translate of a tile by `m a + n b`, gets
the tile's colour; every other point is uncoloured. `tools/check_certificate.py` checks exactly:
tiles are simple polygons; placed tiles have disjoint interiors; every tile has diameter at most 1;
two different placed tiles of one colour are at distance at least 1 (or their union has diameter at
most 1); and `q0 = 1 − (sum of tile areas) / |det(a, b)|`.

## `hn-relaxed-1` (`data/i2-16931.relaxed.json`)

```
{"format": "hn-relaxed-1",
 "pattern": ..., "certificate": ...,             names of the files it was made from (informative)
 "patches": [{"face": f, "colour": c, "points": [[x, y], ...],
              "parts": [{"tile": k, "m": m, "n": n, "intervals": [[s, lv, ix], ...]}, ...]}, ...]}
```

- `points`: a convex polygon (counter-clockwise) inside a hole of the certificate; `face` numbers
  the hole (informative). A point of a patch, or of a lattice translate of it, that lies in no tile
  gets the patch's colour. Points in no tile and no patch are blank.
- `parts`: for the patch and the placed tile number `tile` translated by `m a + n b`, a list of
  direction intervals. `[s, lv, ix]` is the set of unit vectors
  `e = s ((1 − t²)/(1 + t²), 2t/(1 + t²))` with `t ∈ [−1 + 2 ix / 2^lv, −1 + 2 (ix + 1) / 2^lv]`,
  `s = ±1`. They are a subdivision offered to the checker; a checker must make sure that every
  direction and every placed tile of the patch's colour within reach is accounted for.

What a checker of a relaxed certificate must establish, in exact arithmetic:

1. every patch is convex (tested in full, with pairwise distinct corners), has positive area and
   diameter below 1, has a colour in 0..5 (as have the tiles), and meets no placed tile in positive area;
2. an upper bound `q` of the blank density: `q0` minus a lower bound for the area of the union of
   the patches in one cell (the sum of their areas minus their pairwise overlaps), divided by
   `|det(a, b)|`;
3. an upper bound `p` of the probability that a unit segment, placed with uniform rotation and
   uniform translation modulo the lattice, has both ends of one colour: pairs inside one tile or
   between two tiles of one colour have probability 0 by the certificate; pairs patch–tile (both
   orders) and patch–patch of one colour (including translates of one patch) must be bounded for
   every direction;
4. the largest `N` with `N q + M(N) p < 1`, `M(n) = n (1 + √(8n − 7)) / 4`, with the square root and
   π rounded in the safe direction.

The two checkers in `tools/` do this with different bounds for `p`; both bounds are valid upper
bounds, so the two `N` may differ, and the claimed `N` is the smaller one. The two values of `q`
must agree exactly. The two checkers share no code. The first version of the second checker
(`tools/check_relaxed_2_slow.py`) was written from this specification alone; its fast version
(`tools/check_relaxed_2.py`), which gives the verdict, was written after its author had seen the
first version of the first checker.
