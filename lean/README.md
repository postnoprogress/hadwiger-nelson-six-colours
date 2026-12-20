# Lean 4 proof for the pattern i2-16931

This folder is a Lean 4 project (Lean `v4.34.1`, Mathlib `v4.34.1`, pinned in `lean-toolchain` and
`lake-manifest.json`). It proves that the plane has a periodic partial 6-colouring with uncoloured
density

at most δ = 217113033206852707823570117347257 / 3676027907734493559065647795524861952 ≈ 5.9061856617·10⁻⁵ (1/δ ≈ 16931.40),

and the corollary that every unit-distance graph in the plane with at most 16,931 vertices is
6-colourable (`HN/Main.lean`). Separately, `HN/Relaxed/` proves the counting argument of the main
theorem of this deposit (Theorem 2 of `../NOTE.md`), from two hypotheses on the colouring. For the
concrete colouring these two hypotheses follow from what the exact Python programs in `../tools/`
compute, by a step that is proved on paper in `../NOTE.md` and not in Lean (see "The counting
argument" below).

## Build

```
cd lean
lake exe cache get        # Mathlib's compiled files; never build Mathlib from source
lake build                # the pattern: HN.lean and everything it imports
lake build HN.Relaxed.Numbers18132   # the counting argument (not imported by HN.lean)
bash scripts/print_axioms.sh   # the axioms of the main theorems
```

Expected (measured on a 4-core Linux machine, one module at a time): every module builds; the
slowest, `HN/Certs/Cert_i2_16931.lean`, takes about 2.5 minutes and 3.1 GB of memory, the whole
project well under 15 minutes after the Mathlib download, peak memory about 3.3 GB (most of it the
Mathlib import); the six counting modules build in about a minute. `Statement.lean` produces two `declaration uses 'sorry'` warnings (the lemmas S1,
S2 described below); nothing else does.

## Files

- `HN/Statement.lean`: the definitions `Plane`, `AvoidsUnitDistance`, `PeriodicPartialColouring k d`,
  `PartialColouring k d`, `UnitDistanceColourable`. Must a reader trust it? **Yes: read it.**
- `HN/Main.lean`: the main theorems, stated without certificates. Trust: **yes: read the statements.**
- `HN/Certificate.lean`: the certificate format and the computable checker `Certificate.check`. Trust: no
  (proved sound).
- `HN/Geometry.lean`, `HN/Reach.lean`, `HN/Area.lean`, `HN/Soundness.lean`: `check = true` implies a periodic
  partial colouring with the certificate's density. Trust: no (proved).
- `HN/Corollary.lean`: the averaging argument: `PartialColouring k d` and `n·d < 1` imply that every `n` points
  are `k`-colourable. Trust: no (proved, no `sorry`).
- `HN/Published.lean`: the certificates through the checker: Pritikin's bound 6,197 and Parts's 6,992 (as
  controls), the hexagonal 7-colouring, and i2-16931. Trust: no.
- `HN/Certs/Cert_i2_16931.lean`: the certificate of `../data/i2-16931.cert.json` as Lean data, cut into 195 convex
  pieces, checked by `native_decide`. Trust: see "What a reader must trust".
- `HN/Certs/Cert_pritikin.lean`, `Cert_parts_n16.lean`, `Cert_hex7.lean`: controls: our rational encodings of the
  constructions of Pritikin (1998), Parts (2020) and the hexagonal 7-colouring. Trust: no.
- `HN/Certs/Refuse_i2_16931_shrunk.lean`: control: the certificate with its lattice shrunk; Lean proves
  `check = false`. Trust: no.
- `HN/Relaxed/EdgeBound.lean`, `Counting.lean`, `Placement.lean`, `Explicit.lean`, `Numbers.lean`,
  `Numbers18132.lean`: the counting argument (below). Trust: the statements of `Explicit.lean` and
  `Numbers18132.lean`.
- `scripts/cert_to_lean.py`: turns a JSON certificate into a Lean file (not trusted: Lean checks its output).
  Trust: no.
- `scripts/print_axioms.sh`: prints the axioms of the main theorems. Trust: no.

Regenerating a certificate file from the JSON gives the same file byte for byte:
`python3 scripts/cert_to_lean.py ../data/i2-16931.cert.json --name Cert_i2_16931 --out /tmp/Cert_i2_16931.lean`
(then compare with `HN/Certs/Cert_i2_16931.lean`).

## The definitions (`HN/Statement.lean`), in words

- `Plane` is `EuclideanSpace ℝ (Fin 2)`; `volume` is Lebesgue measure.
- A set *avoids unit distance* if no two of its points are at distance exactly 1.
- `PeriodicPartialColouring k d`: a basis `b₀, b₁` of the plane and `k` sets `C 0, …, C (k-1)`, each
  Lebesgue measurable, each invariant under the lattice `ℤ b₀ + ℤ b₁`, each avoiding unit distance,
  such that the points of the cell `{s b₀ + t b₁ : s, t ∈ [0, 1)}` in no `C i` have area at most `d`
  times the area of the cell. The classes need not be disjoint; `HN/Main.lean` proves the disjoint form.
- `PartialColouring k d`: such an object exists.
- `UnitDistanceColourable k p` for points `p₁, …, pₙ`: a map to `k` colours with different colours
  at distance exactly 1.

`Statement.lean` also contains a non-periodic notion (upper density) and two lemmas about it whose
proofs are open (`sorry`, marked S1 and S2). No main theorem uses them; `#print axioms` shows this.
The corollary used here is proved directly for periodic colourings in `HN/Corollary.lean`.

## The main theorems (`HN/Main.lean`)

- `HN.Main.six_colouring_up_to_density`: there are a basis of the plane and six pairwise disjoint
  measurable sets, none containing two points at distance exactly 1, each invariant under the
  lattice, such that the points of the period cell in none of them have area at most δ times the
  area of the cell.
- `HN.Main.sixteen_thousand_lt`: `16931 · δ < 1`.
- `HN.Main.unit_distance_graphs_le_16931`: every finite set of at most 16931 points of the plane has
  a colouring with six colours in which points at distance exactly 1 get different colours.

## What a reader must trust

1. That the statements in `HN/Statement.lean` and `HN/Main.lean` mean what is said above.
2. Lean's kernel and Mathlib.
3. **`native_decide`**: the checker is run as compiled code on the 195-piece certificate. In Lean
   v4.34.1 this adds one axiom per use, here
   `HN.Certs.Cert_i2_16931_check._native.native_decide.ax_1_1 : decide (HN.Certificate.check 6 HN.Certs.Cert_i2_16931 = true) = true`.
   `#print axioms` of the main theorems lists `propext`, `Classical.choice`, `Quot.sound` and this
   one axiom. A reader therefore trusts the Lean compiler and runtime (including GMP arithmetic)
   to evaluate this one Boolean function correctly on this one input. The soundness theorem
   (`check = true` implies the colouring) uses only the three standard axioms. A kernel-only check
   (`decide +kernel`) of this certificate is out of reach of the present checker (estimated at
   hundreds of hours).

## The counting argument (`HN/Relaxed/`)

Every theorem in these six modules uses only the three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`): no `sorry`, no `native_decide`.

- `EdgeBound.lean`: `SimpleGraph.edge_bound_real`: a finite simple graph with `n` vertices and `m`
  edges in which two distinct vertices have at most two common neighbours has `m ≤ n(1 + √(8n − 7))/4`
  (double counting of paths of length two, Cauchy–Schwarz); `HN.Relaxed.common_unit_le_two`: two
  distinct points of the plane have at most two points at distance 1 from both;
  `HN.Relaxed.unit_pairs_le`: the bound for the unit-distance graph of a finite point set.
- `Counting.lean`: `HN.Relaxed.exists_good`: the union bound on a probability space (outer measure,
  no measurability needed); `colourable_of_counting`: the same for a point set and its unit pairs.
- `Placement.lean`: the uniform rotation (on `AddCircle (2π)`) times the uniform translation in the
  cell; `blank_prob_le`: a placed point is blank with probability at most the blank density;
  `mono_prob_le`: a placed unit pair lies in one class with probability at most the segment
  integral (rotation invariance included).
- `Explicit.lean`: `HN.Relaxed.colourable_explicit_le`: for measurable lattice-periodic sets
  `C 0, …, C (k−1)` (overlaps and unit pairs inside a set allowed) with
  (hq) `area(F ∖ ⋃ C i) ≤ q · area F`,
  (hp) `∫_{(0, 2π]} area{s ∈ F : s, s + (cos θ, sin θ) ∈ C i for some i} dθ ≤ 2π p · area F`,
  and `N q + M(N) p < 1`, every set of at most `N` points of the plane is `k`-colourable without
  monochromatic unit pairs.
- `Numbers18132.lean` (the certificate of this deposit): upper bounds `q₁ ≥ q` (exact `q` of both programs,
  rounded up) and `p₁ ≥ p` (program 1's printed `p` plus one unit in its last digit), the inequality
  `18132 q₁ + M(18132) p₁ < 1` checked exactly (`numbers_18132`), and `vertex_bound_18132`: for any six
  measurable lattice-periodic sets satisfying (hq) and (hp) with these numbers, every unit-distance graph with at
  most 18,132 vertices is 6-colourable. **Conditional:** `vertex_bound_18561_of_AP` assumes, as a hypothesis
  `hAP`, the cited bound of Ágoston and Pálvölgyi (at most `1.94 n^{4/3}` unit pairs among `n` points; not proved
  in Lean or here) and gives 18,561 under the same (hq), (hp).
- `Numbers.lean`: the same for the smaller example certificate `../data/examples/i2-16931.all.relaxed.json`
  (`vertex_bound_17396`).

**What Lean has checked and what it has not.** Lean has checked the whole argument from the two
numbers to the vertex bound: the edge bound for unit-distance graphs including the geometric fact
behind it; the probability space of a uniformly rotated and uniformly translated copy of the graph;
that each vertex is blank with probability at most the blank density; that each edge is
monochromatic with probability at most the segment integral divided by 2π times the area of the cell;
the union bound; and the final arithmetic. Lean has **not** checked that the concrete colouring (the
12 tiles of `../data/i2-16931.cert.json` plus the patches of `../data/i2-16931.relaxed.json`,
repeated over the lattice) satisfies (hq) and (hp). These two inequalities rest on two things outside
Lean. First, the two exact programs `../tools/check_relaxed.py` and `../tools/check_relaxed_2.py`,
which share no code, bound sums of areas of polygons (and, for the tiles,
`../tools/check_certificate.py`; the tiles' own density is also checked in Lean in
`HN/Certs/Cert_i2_16931.lean`, the patches are not). Second, the step from these sums to (hq) and (hp)
(inclusion–exclusion for the overlaps of patches, Lemma B and the case analysis of Lemma C of
`../NOTE.md`) is proved in the note on paper only. A reader of this deposit therefore trusts the
Python computations and that paper step, and Lean for the rest. Turning (hq) and (hp) into Lean
theorems would need a Lean checker for the patches and for the interval bound of the segment
integral, and a Lean proof of that step; that was not attempted.

## Tests that were run on this checker (not part of the proof)

- Must-refuse certificates are refused: here the certificate of i2-16931 with its lattice shrunk
  (`HN/Certs/Refuse_i2_16931_shrunk.lean`); during development also a filled hole and two merged
  colours in other patterns (not included).
- A differential test against the Python checker `../tools/check_certificate.py` on 210 mutated
  certificates: in no case did the Python checker refuse and Lean accept. Lean refuses some
  certificates the Python checker accepts, all of kinds it is designed to refuse (non-convex
  pieces, collinear corners, colours ≥ k).
