import HN.Published

/-!
# The main results, stated without certificates

This file restates the result of `HN/Published.lean` in plain mathematical terms: nothing below
mentions tiles, certificates or the checker. The proofs only unpack the definitions of
`HN/Statement.lean` (`PartialColouring`, `PeriodicPartialColouring`, `uncoloured`,
`AvoidsUnitDistance`) and, for disjointness, replace the colour classes `C i` by
`C i \ (C 0 ∪ … ∪ C (i-1))` (Mathlib's `disjointed`), which keeps every property and the union.

See `lean/README.md` for the statements in words.
-/

open MeasureTheory

namespace HN.Main

/-- The uncoloured density of the pattern, `δ ≈ 5.9061856617e-5`, `1 / δ ≈ 16931.40`. -/
noncomputable def δ : ℝ :=
  ((217113033206852707823570117347257 / 3676027907734493559065647795524861952 : ℚ) : ℝ)

/-- Disjointification keeps all properties of a periodic partial colouring. -/
theorem disjoint_classes {k : ℕ} {d : ℝ} (c : PeriodicPartialColouring k d) :
    ∃ D : Fin k → Set Plane,
      (∀ i, MeasurableSet (D i)) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      (∀ i, AvoidsUnitDistance (D i)) ∧
      (∀ i, ∀ v ∈ Submodule.span ℤ (Set.range c.basis), ∀ x, x + v ∈ D i ↔ x ∈ D i) ∧
      (⋃ i, D i) = ⋃ i, c.C i := by
  refine ⟨disjointed c.C, ?_, ?_, ?_, ?_, iUnion_disjointed⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact (c.measurable i).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (c.measurable j).compl)
  · exact disjoint_disjointed c.C
  · intro i x hx y hy
    exact c.avoids i x (disjointed_subset _ _ hx) y (disjointed_subset _ _ hy)
  · intro i v hv x
    simp only [disjointed_eq_inter_compl, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      c.periodic _ v hv x]

/-- **Main theorem.** There are a lattice `L = ℤ b₀ + ℤ b₁` (`b₀, b₁` linearly independent) and
six pairwise disjoint, Lebesgue-measurable sets `D 0, …, D 5` in the Euclidean plane such that
no set contains two points at distance exactly `1`, every set is invariant under translation by
`L`, and the points of the period cell `{s b₀ + t b₁ | s, t ∈ [0, 1)}` that lie in none of the
sets have area at most `δ` times the area of the cell, with
`δ = 217113033206852707823570117347257 / 3676027907734493559065647795524861952 ≈ 5.906e-5`. -/
theorem six_colouring_up_to_density :
    ∃ (b : Module.Basis (Fin 2) ℝ Plane) (D : Fin 6 → Set Plane),
      (∀ i, MeasurableSet (D i)) ∧
      Pairwise (fun i j => Disjoint (D i) (D j)) ∧
      (∀ i, ∀ x ∈ D i, ∀ y ∈ D i, dist x y ≠ 1) ∧
      (∀ i, ∀ v ∈ Submodule.span ℤ (Set.range b), ∀ x, x + v ∈ D i ↔ x ∈ D i) ∧
      volume (ZSpan.fundamentalDomain b ∩ (⋃ i, D i)ᶜ)
        ≤ ENNReal.ofReal δ * volume (ZSpan.fundamentalDomain b) := by
  obtain ⟨c⟩ := HN.Published.i2_16931_partialColouring
  obtain ⟨D, hm, hd, ha, hp, hU⟩ := disjoint_classes c
  refine ⟨c.basis, D, hm, hd, ha, hp, ?_⟩
  have h := c.density
  simp only [uncoloured] at h
  rw [hU]
  exact h

/-- `1 / δ > 16931`: the ratio `ρ = 1 / δ ≈ 16931.40`. -/
theorem sixteen_thousand_lt : (16931 : ℝ) * δ < 1 := by
  have := HN.Published.i2_16931_bound
  simpa [δ] using this

/-- **Corollary.** Every set of at most 16931 points of the Euclidean plane can be coloured with
six colours so that no two points at distance exactly `1` get the same colour. Equivalently,
every unit-distance graph in the plane with at most 16931 vertices is 6-colourable. -/
theorem unit_distance_graphs_le_16931 (X : Finset Plane) (hX : X.card ≤ 16931) :
    ∃ c : Plane → Fin 6, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y :=
  HN.Published.i2_16931_sets X hX

end HN.Main
