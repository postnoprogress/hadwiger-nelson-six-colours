/-
# Partial colourings of the plane: the statement

This file is the part a reader has to trust. It says, independently of any tiles or
certificates, what "the plane has a partial `k`-colouring whose uncoloured set has density
at most `d`" means. Everything else in this project (the certificate format, the checker,
the soundness theorem) only serves to prove instances of `PartialColouring 6 d`.

Literature: D. Pritikin, "All unit-distance graphs of order 6197 are 6-colorable" (JCTB 1998);
J. Parts, "What percent of the plane can be properly 5- and 6-colored?" (arXiv:2010.12668).
Both colour all of the plane except a set of small density with `k` colours, so that no two
points at distance exactly `1` get the same colour, and both use periodic patterns, where the
density of the uncoloured set is its area in one period cell divided by the cell's area.
They quote `rho = 1 / d`: every unit-distance graph on fewer than `rho` points is then
`k`-colourable (`PartialColouring.colourable` below).

Choices made here (see the README for the attack on them):
* `PartialColouring` is the periodic notion (what a certificate produces, and what the papers
  compute). The general notion, with the upper density of the uncoloured set around the
  origin, is `PartialColouringUpperDensity`; the periodic one implies it
  (`PartialColouring.toUpperDensity`).
* A colouring is given by `k` colour classes `C i`, each a set with no two points at distance
  exactly `1`. Points in no class are uncoloured. Classes need not be disjoint: a point in two
  classes can be given either colour. (Equivalent to a function `Plane → Option (Fin k)`.)
* Each class must be Lebesgue measurable. Without this the "density" of the uncoloured set
  would be an outer measure and not what the literature means; all known patterns are unions
  of polygons or regions bounded by arcs, hence measurable.
* The period lattice is `ℤ • basis 0 + ℤ • basis 1` for a basis `basis` of the plane (two
  linearly independent vectors, so the lattice is not degenerate). The cell is Mathlib's
  `ZSpan.fundamentalDomain basis = {s • basis 0 + t • basis 1 | s, t ∈ [0, 1)}`; its volume
  is `|det|`, positive and finite.
-/
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Filter

namespace HN

/-- The Euclidean plane `ℝ²` with the Euclidean distance; `volume` is Lebesgue measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- No two points of `S` are at distance exactly `1`. -/
def AvoidsUnitDistance (S : Set Plane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

/-- The uncoloured set: the points in no colour class. -/
def uncoloured {k : ℕ} (C : Fin k → Set Plane) : Set Plane :=
  (⋃ i, C i)ᶜ

/-- A periodic partial `k`-colouring of the plane whose uncoloured set has density at most
`d`: `k` measurable colour classes, each avoiding distance `1`, each invariant under the
lattice `ℤ • basis 0 + ℤ • basis 1`, and the uncoloured part of one period cell has area at
most `d` times the area of the cell. -/
structure PeriodicPartialColouring (k : ℕ) (d : ℝ) where
  /-- The two period vectors `basis 0`, `basis 1` (linearly independent). -/
  basis : Module.Basis (Fin 2) ℝ Plane
  /-- The colour classes. -/
  C : Fin k → Set Plane
  measurable : ∀ i, MeasurableSet (C i)
  periodic : ∀ i, ∀ v ∈ Submodule.span ℤ (Set.range basis), ∀ x, x + v ∈ C i ↔ x ∈ C i
  avoids : ∀ i, AvoidsUnitDistance (C i)
  density : volume (ZSpan.fundamentalDomain basis ∩ uncoloured C)
      ≤ ENNReal.ofReal d * volume (ZSpan.fundamentalDomain basis)

/-- **The main notion.** The plane has a periodic partial `k`-colouring whose uncoloured set
has density at most `d`. Parts (2020) shows `PartialColouring 6 d` for `d ≈ 1.43017e-4`
(`rho ≈ 6992.17`). -/
def PartialColouring (k : ℕ) (d : ℝ) : Prop :=
  Nonempty (PeriodicPartialColouring k d)

/-- `U` has upper density at most `d`, measured on discs around the origin:
`limsup_{R → ∞} vol (U ∩ B(0, R)) / vol (B(0, R)) ≤ d`. -/
def HasUpperDensityAtMost (U : Set Plane) (d : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ R in atTop,
    volume (U ∩ Metric.ball (0 : Plane) R) ≤ ENNReal.ofReal (d + ε) * volume (Metric.ball (0 : Plane) R)

/-- The general (not necessarily periodic) notion: `k` measurable colour classes avoiding
distance `1` whose uncoloured set has upper density at most `d`. -/
def PartialColouringUpperDensity (k : ℕ) (d : ℝ) : Prop :=
  ∃ C : Fin k → Set Plane, (∀ i, MeasurableSet (C i)) ∧ (∀ i, AvoidsUnitDistance (C i)) ∧
    HasUpperDensityAtMost (uncoloured C) d

/-- A finite unit-distance graph on the points `p` is `k`-colourable: there is a colouring of
the points with `k` colours such that points at distance exactly `1` get different colours. -/
def UnitDistanceColourable (k : ℕ) {n : ℕ} (p : Fin n → Plane) : Prop :=
  ∃ f : Fin n → Fin k, ∀ i j, dist (p i) (p j) = 1 → f i ≠ f j

/-! ## Facts about the notion -/

/-- Monotone in `d`. -/
theorem PartialColouring.mono {k : ℕ} {d d' : ℝ} (h : PartialColouring k d) (hd : d ≤ d') :
    PartialColouring k d' := by
  obtain ⟨c⟩ := h
  have hle : ENNReal.ofReal d * volume (ZSpan.fundamentalDomain c.basis)
      ≤ ENNReal.ofReal d' * volume (ZSpan.fundamentalDomain c.basis) :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal hd) _
  exact ⟨{ c with density := c.density.trans hle }⟩

/-- Sanity check: `d = 1` is trivial (colour nothing), as it should be. -/
theorem partialColouring_one (k : ℕ) : PartialColouring k 1 := by
  refine ⟨{
    basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    C := fun _ => ∅
    measurable := fun _ => MeasurableSet.empty
    periodic := fun _ _ _ _ => Iff.rfl
    avoids := fun _ _ hx => hx.elim
    density := ?_ }⟩
  simp [uncoloured]

/-- Sanity check: for `d < 1` no colouring with all classes empty satisfies the definition
(the cell has positive finite area), so `PartialColouring k d` with `d < 1` says that a
positive fraction of the plane is really coloured. -/
theorem PeriodicPartialColouring.exists_nonempty {k : ℕ} {d : ℝ}
    (c : PeriodicPartialColouring k d) (hd : d < 1) : ∃ i, (c.C i).Nonempty := by
  by_contra hne
  push Not at hne
  have hU : uncoloured c.C = Set.univ := by
    simp [uncoloured, hne]
  have h := c.density
  rw [hU, Set.inter_univ] at h
  have h0 : volume (ZSpan.fundamentalDomain c.basis) ≠ 0 :=
    ZSpan.measure_fundamentalDomain_ne_zero c.basis
  have htop : volume (ZSpan.fundamentalDomain c.basis) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded c.basis).measure_lt_top.ne
  have hlt : ENNReal.ofReal d < 1 := by
    rcases le_or_gt d 0 with h' | h'
    · rw [ENNReal.ofReal_of_nonpos h']; exact zero_lt_one
    · exact (ENNReal.ofReal_lt_one).2 hd
  have h2 : ENNReal.ofReal d * volume (ZSpan.fundamentalDomain c.basis)
      < volume (ZSpan.fundamentalDomain c.basis) := by
    calc ENNReal.ofReal d * volume (ZSpan.fundamentalDomain c.basis)
        < 1 * volume (ZSpan.fundamentalDomain c.basis) :=
          by simpa only [mul_comm] using ENNReal.mul_lt_mul_right h0 htop hlt
      _ = _ := one_mul _
  exact absurd (h.trans_lt h2) (lt_irrefl _)

/-- The periodic notion implies the general one. (Proof open: `sorry` S1.) -/
theorem PartialColouring.toUpperDensity {k : ℕ} {d : ℝ} (h : PartialColouring k d) :
    PartialColouringUpperDensity k d := by
  sorry -- S1

/-- The corollary used in the literature (random placement): if the uncoloured set has upper
density `d` with `n * d < 1`, then every unit-distance graph on `n` points of the plane is
`k`-colourable. So `rho = 1 / d` is a lower bound for the order of a unit-distance graph of
chromatic number `> k`. (Proof open: `sorry` S2.) -/
theorem PartialColouringUpperDensity.colourable {k n : ℕ} {d : ℝ}
    (h : PartialColouringUpperDensity k d) (hn : (n : ℝ) * d < 1) (p : Fin n → Plane) :
    UnitDistanceColourable k p := by
  sorry -- S2

/-- The corollary for periodic colourings. -/
theorem PartialColouring.colourable {k n : ℕ} {d : ℝ} (h : PartialColouring k d)
    (hn : (n : ℝ) * d < 1) (p : Fin n → Plane) : UnitDistanceColourable k p :=
  h.toUpperDensity.colourable hn p

end HN
