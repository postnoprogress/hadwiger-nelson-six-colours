/-
# Certificates and their checker

A certificate is a period lattice `ℤ a + ℤ b` with rational `a`, `b`, a finite list of tiles,
each given by rational corners (a convex polygon, listed counter-clockwise) and a colour, and
the claimed uncoloured fraction. The colouring it describes (see `HN/Soundness.lean`): colour
class `i` is the union of the *open* tiles of colour `i` and of all their translates by
`m a + n b`, where the open tile of a list of corners is the interior of their convex hull.

`Certificate.check k` decides, in exact rational arithmetic:

1. the lattice is not degenerate (`det ≠ 0`), and no tile is listed twice;
2. every tile has a colour `< k`, at least 3 distinct corners, is strictly convex and
   counter-clockwise (every other corner strictly left of every edge), and lies in its
   bounding box (checked corner by corner);
3. (R1) every tile has squared diameter `≤ 1` (all pairs of corners);
4. (area) the fan triangles `c₀ cᵢ cᵢ₊₁` of every tile are positively oriented and pairwise
   separated; the tile's area is taken as the fan sum `Σ orient / 2`;
5. for every ordered pair of tiles `S`, `T` and every `(m, n)` in an integer box that contains
   every lattice vector `v = m a + n b` that can bring `T + v` within distance 1 of `S`
   (except `S = T`, `v = 0`):
   * (overlap) `S` and `T + v` are separated: there is a direction `u ≠ 0` with
     `⟪u, p⟫ ≤ ⟪u, q⟫` for every corner `p` of `S` and `q` of `T + v`;
   * (R2) if the colours agree: either there are `u` and `g > 0` with `|u|² ≤ g²` and
     `g ≤ ⟪u, q⟫ - ⟪u, p⟫` for all corners (then the tiles are at distance `≥ 1`), or all
     corners of `S` and `T + v` are pairwise at squared distance `≤ 1` (a "Siamese" pair);
6. the uncoloured fraction `1 - (sum of tile areas) / |det|` is `≥ 0` and equals the claim.

The directions `u` are tried from a list: the two axes with both signs, both normals of every
edge, and every difference of two corners. For convex polygons this list is complete: two convex
polygons with disjoint interiors are separated by an axis parallel to an edge, and the distance of
two disjoint convex polygons is attained in the direction of an edge normal or of two corners.
Soundness does not depend on how the list is made: every condition is checked corner by corner.

Relation to `tools/check_certificate.py`: the same rules R1, R2, overlap, and fraction, but
* tiles must be strictly convex (the cutting script `scripts/cert_to_lean.py` cuts simple
  polygons into convex pieces; pieces pass every check their tiles pass);
* colours are checked to be `< k`, and duplicate tiles are refused;
* the box of translates is the Python checker's, without its filter, and every ordered pair is
  checked (twice the work, no symmetry argument in the proof).

Everything here is computable; `native_decide` runs it compiled. Nothing in this file is trusted
by a reader of the final theorem: `Certificate.check_sound` proves what a `true` means.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Floor

namespace HN

/-- A point with rational coordinates. -/
structure Pt where
  x : ℚ
  y : ℚ
deriving Repr, DecidableEq, Inhabited

namespace Pt

/-- Translation. -/
def add (p q : Pt) : Pt := ⟨p.x + q.x, p.y + q.y⟩

/-- Difference `q - p`. -/
def sub (q p : Pt) : Pt := ⟨q.x - p.x, q.y - p.y⟩

end Pt

/-- A tile: a colour and the corners of a strictly convex polygon, counter-clockwise. -/
structure Tile where
  colour : ℕ
  corners : List Pt
deriving Repr, DecidableEq, Inhabited

/-- A certificate: period vectors `a`, `b`, tiles, and the claimed uncoloured fraction. -/
structure Certificate where
  a : Pt
  b : Pt
  tiles : List Tile
  claim : ℚ
deriving Repr, Inhabited

/-! ## Exact geometry on rational points -/

/-- Twice the signed area of the triangle `a b c`: positive iff `c` is strictly left of `a → b`. -/
def orient (a b c : Pt) : ℚ :=
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

/-- Squared distance. -/
def dist2 (p q : Pt) : ℚ :=
  (p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y)

/-- The linear form `⟪u, p⟫`. -/
def lin (u p : Pt) : ℚ := u.x * p.x + u.y * p.y

/-- `|u|²`. -/
def norm2 (u : Pt) : ℚ := u.x * u.x + u.y * u.y

/-- The edges of a closed polygon `[p₀, …, pₙ₋₁]`: `(p₀, p₁), …, (pₙ₋₁, p₀)`. -/
def edges (P : List Pt) : List (Pt × Pt) :=
  P.zip (P.rotate 1)

/-- Strictly convex, counter-clockwise, at least 3 distinct corners: for every edge, every
other corner is strictly on its left. (Not needed for soundness; it keeps the checker close to
the Python checker.) -/
def strictlyConvex (P : List Pt) : Bool :=
  decide (3 ≤ P.length) && decide P.Nodup &&
  (edges P).all fun e => P.all fun p => p == e.1 || p == e.2 || decide (0 < orient e.1 e.2 p)

/-- All pairs of points of `P` at squared distance `≤ 1`. -/
def diamOK (P : List Pt) : Bool :=
  P.all fun p => P.all fun q => decide (dist2 p q ≤ 1)

/-- Directions to try for separating `P` from `Q`. -/
def candidates (P Q : List Pt) : List Pt :=
  [⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩] ++
  ((edges P ++ edges Q).flatMap fun e =>
    [⟨e.2.y - e.1.y, e.1.x - e.2.x⟩, ⟨e.1.y - e.2.y, e.2.x - e.1.x⟩]) ++
  (P.flatMap fun p => Q.map fun q => q.sub p)

/-- The largest `⟪u, p⟫` over `p ∈ P` (`0` if `P` is empty). Only a computational shortcut:
the checks below verify against it corner by corner, so how it is computed does not matter for
soundness. -/
def maxLin (u : Pt) : List Pt → ℚ
  | [] => 0
  | p :: ps => ps.foldl (fun a q => max a (lin u q)) (lin u p)

/-- The smallest `⟪u, q⟫` over `q ∈ Q` (`0` if `Q` is empty); a shortcut like `maxLin`. -/
def minLin (u : Pt) : List Pt → ℚ
  | [] => 0
  | q :: qs => qs.foldl (fun a p => min a (lin u p)) (lin u q)

/-- `P` lies in `⟪u, ·⟫ ≤ M` and `Q` in `⟪u, ·⟫ ≥ M`, checked corner by corner. -/
def sepWith (M : ℚ) (u : Pt) (P Q : List Pt) : Bool :=
  (Q.all fun q => decide (M ≤ lin u q)) && P.all fun p => decide (lin u p ≤ M)

/-- `u ≠ 0` separates `P` (below) from `Q` (above). -/
def sepBy (u : Pt) (P Q : List Pt) : Bool :=
  decide (0 < norm2 u) && sepWith (maxLin u P) u P Q

/-- Interiors of the hulls of `P` and `Q` are disjoint (some candidate separates them). -/
def disjointB (P Q : List Pt) : Bool :=
  (candidates P Q).any fun u => sepBy u P Q

/-- `P` lies in `⟪u, ·⟫ ≤ M`, `Q` in `⟪u, ·⟫ ≥ M + g`, with `g > 0` and `|u|² ≤ g²`,
checked corner by corner. -/
def farWith (M g : ℚ) (u : Pt) (P Q : List Pt) : Bool :=
  decide (0 < g) && decide (norm2 u ≤ g * g) &&
  (Q.all fun q => decide (M + g ≤ lin u q)) && P.all fun p => decide (lin u p ≤ M)

/-- Along `u` the hulls of `P` and `Q` are at distance `≥ 1`. -/
def farBy (u : Pt) (P Q : List Pt) : Bool :=
  farWith (maxLin u P) (minLin u Q - maxLin u P) u P Q

/-- The closest pair of corners `(p, q)`, `p ∈ P`, `q ∈ Q` (a heuristic: only used to order the
directions tried first; soundness does not depend on it). -/
def closestPair (P Q : List Pt) : Pt × Pt :=
  match P.flatMap fun p => Q.map fun q => (p, q) with
  | [] => (⟨0, 0⟩, ⟨1, 0⟩)
  | e :: es => es.foldl (fun a b => if dist2 b.1 b.2 < dist2 a.1 a.2 then b else a) e

/-- Directions likely to show distance `≥ 1`: the difference of the closest corners and the
normals of the edges at them. -/
def nearCandidates (P Q : List Pt) : List Pt :=
  let pq := closestPair P Q
  pq.2.sub pq.1 ::
    (((edges P).filter fun e => decide (e.1 = pq.1) || decide (e.2 = pq.1)) ++
      ((edges Q).filter fun e => decide (e.1 = pq.2) || decide (e.2 = pq.2))).flatMap fun e =>
      [⟨e.2.y - e.1.y, e.1.x - e.2.x⟩, ⟨e.1.y - e.2.y, e.2.x - e.1.x⟩]

/-- The hulls of `P` and `Q` are at distance `≥ 1`. -/
def farB (P Q : List Pt) : Bool :=
  (nearCandidates P Q ++ candidates P Q).any fun u => farBy u P Q

/-- The union of `P` and `Q` has squared diameter `≤ 1`. -/
def siameseB (P Q : List Pt) : Bool :=
  diamOK (P ++ Q)

/-- The fan triangles `(c₀, cᵢ, cᵢ₊₁)`. -/
def fan : List Pt → List (Pt × Pt × Pt)
  | [] => []
  | c :: rest => (rest.zip rest.tail).map fun e => (c, e.1, e.2)

/-- The corners of a triangle as a list. -/
def triList (t : Pt × Pt × Pt) : List Pt := [t.1, t.2.1, t.2.2]

/-- Fan triangles positively oriented and pairwise separated. -/
def fanOK (P : List Pt) : Bool :=
  (fan P).all (fun t => decide (0 < orient t.1 t.2.1 t.2.2)) &&
  decide ((fan P).Pairwise fun s t => disjointB (triList s) (triList t) = true)

/-- Twice the area: the fan sum. (For a convex counter-clockwise polygon it equals the
shoelace sum.) -/
def area2 (P : List Pt) : ℚ :=
  ((fan P).map fun t => orient t.1 t.2.1 t.2.2).sum

/-! ## Bounding boxes and reach -/

/-- Bounding box `(xmin, xmax, ymin, ymax)`. -/
structure Box where
  x0 : ℚ
  x1 : ℚ
  y0 : ℚ
  y1 : ℚ
deriving Repr, Inhabited

def bbox (P : List Pt) : Box :=
  match P with
  | [] => ⟨0, 0, 0, 0⟩
  | p :: rest => rest.foldl (fun bx q => ⟨min bx.x0 q.x, max bx.x1 q.x, min bx.y0 q.y, max bx.y1 q.y⟩)
      ⟨p.x, p.x, p.y, p.y⟩

/-- Every corner lies in the box (checked, so that the proof need not reason about `bbox`). -/
def inBox (bx : Box) (P : List Pt) : Bool :=
  P.all fun p => decide (bx.x0 ≤ p.x ∧ p.x ≤ bx.x1 ∧ bx.y0 ≤ p.y ∧ p.y ≤ bx.y1)

/-- The integers `lo, lo+1, …, hi`. -/
def intRange (lo hi : ℤ) : List ℤ :=
  (List.range (hi - lo + 1).toNat).map fun i : ℕ => lo + (i : ℤ)

def min4 (a b c d : ℚ) : ℚ := min (min a b) (min c d)
def max4 (a b c d : ℚ) : ℚ := max (max a b) (max c d)

/-- A tile's check: colour, shape, box, R1, fan. -/
def tileOK (k : ℕ) (t : Tile) : Bool :=
  decide (t.colour < k) && strictlyConvex t.corners && inBox (bbox t.corners) t.corners &&
  diamOK t.corners && fanOK t.corners

/-- Overlap and R2 for `P` (colour `ci`) and `Q` (colour `cj`, already translated). -/
def pairOK (ci : ℕ) (P : List Pt) (cj : ℕ) (Q : List Pt) : Bool :=
  disjointB P Q && (ci != cj || siameseB P Q || farB P Q)

namespace Certificate

/-- `det (a, b)`. -/
def det (c : Certificate) : ℚ := c.a.x * c.b.y - c.a.y * c.b.x

/-- The translation vector `m a + n b`. -/
def vec (c : Certificate) (m n : ℤ) : Pt :=
  ⟨m * c.a.x + n * c.b.x, m * c.a.y + n * c.b.y⟩

/-- The coordinates `(m, n)` of a vector `(x, y)` in the basis `a, b` (Cramer). -/
def coordM (c : Certificate) (x y : ℚ) : ℚ := (x * c.b.y - y * c.b.x) / c.det
def coordN (c : Certificate) (x y : ℚ) : ℚ := (c.a.x * y - c.a.y * x) / c.det

/-- The box of `(m, n)` such that `m a + n b` may bring a tile with box `bj` within distance 1 of
a tile with box `bi`: the vector must lie in `[X0, X1] × [Y0, Y1]`. -/
def translates (c : Certificate) (bi bj : Box) : List (ℤ × ℤ) :=
  let X0 := bi.x0 - bj.x1 - 1
  let X1 := bi.x1 - bj.x0 + 1
  let Y0 := bi.y0 - bj.y1 - 1
  let Y1 := bi.y1 - bj.y0 + 1
  let mlo := ⌊min4 (c.coordM X0 Y0) (c.coordM X0 Y1) (c.coordM X1 Y0) (c.coordM X1 Y1)⌋
  let mhi := ⌈max4 (c.coordM X0 Y0) (c.coordM X0 Y1) (c.coordM X1 Y0) (c.coordM X1 Y1)⌉
  let nlo := ⌊min4 (c.coordN X0 Y0) (c.coordN X0 Y1) (c.coordN X1 Y0) (c.coordN X1 Y1)⌋
  let nhi := ⌈max4 (c.coordN X0 Y0) (c.coordN X0 Y1) (c.coordN X1 Y0) (c.coordN X1 Y1)⌉
  (intRange mlo mhi).flatMap fun m => (intRange nlo nhi).map fun n => (m, n)

/-- Check 5 for every ordered pair of tiles and every `(m, n)` in the box. -/
def pairsOK (c : Certificate) : Bool :=
  c.tiles.all fun s => c.tiles.all fun t =>
    (c.translates (bbox s.corners) (bbox t.corners)).all fun mn =>
      (s == t && mn.1 == 0 && mn.2 == 0) ||
      pairOK s.colour s.corners t.colour (t.corners.map fun q => q.add (c.vec mn.1 mn.2))

/-- The uncoloured fraction `1 - (sum of tile areas) / |det|`. -/
def uncolouredFraction (c : Certificate) : ℚ :=
  1 - (c.tiles.map fun t => area2 t.corners).sum / (2 * |c.det|)

/-- **The checker.** `true` iff the certificate passes checks 1 to 6 with `k` colours. -/
def check (k : ℕ) (c : Certificate) : Bool :=
  c.det != 0 && decide c.tiles.Nodup &&
  c.tiles.all (tileOK k) &&
  c.pairsOK &&
  decide (0 ≤ c.uncolouredFraction) &&
  c.uncolouredFraction == c.claim

end Certificate

end HN
