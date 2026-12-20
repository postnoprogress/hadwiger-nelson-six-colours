import HN.Statement

/-!
# The corollary for periodic colourings, proved directly (no `sorry`)

`HN.PartialColouring.colourable` in `HN/Statement.lean` goes through the general notion and
still rests on the open sorries S1 and S2. Here the same statement is proved directly, by
averaging over one period cell (the argument of Pritikin and Parts): pick the translation `t`
uniformly in the cell `F`. For each point `p i`, the set of `t ∈ F` with `p i + t` uncoloured has
area `vol (U ∩ (F + p i)) = vol (U ∩ F) ≤ d · vol F`, because `U` is periodic and `F + p i` is
again a fundamental domain of the lattice. If `n · d < 1` these `n` sets do not cover `F`, so
some translate puts all `p i` on coloured points, and the colour classes avoid distance 1.
-/

open MeasureTheory

namespace HN

/-- The uncoloured set is invariant under the period lattice. -/
lemma PeriodicPartialColouring.uncoloured_periodic {k : ℕ} {d : ℝ}
    (c : PeriodicPartialColouring k d) (g : Submodule.span ℤ (Set.range c.basis)) :
    (fun x => g +ᵥ x) ⁻¹' uncoloured c.C = uncoloured c.C := by
  ext x
  simp only [Set.mem_preimage, uncoloured, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  have hg : g +ᵥ x = x + (g : Plane) := by
    rw [Submodule.vadd_def, vadd_eq_add, add_comm]
  rw [hg]
  exact forall_congr' fun i => not_congr (c.periodic i g g.2 x)

lemma PeriodicPartialColouring.measurableSet_uncoloured {k : ℕ} {d : ℝ}
    (c : PeriodicPartialColouring k d) : MeasurableSet (uncoloured c.C) :=
  (MeasurableSet.iUnion c.measurable).compl

/-- For every shift `p`, the translations `t` in the cell with `t + p` uncoloured have area at
most `d` times the cell's area. -/
lemma PeriodicPartialColouring.shift_density {k : ℕ} {d : ℝ}
    (c : PeriodicPartialColouring k d) (p : Plane) :
    volume (ZSpan.fundamentalDomain c.basis ∩ {t | t + p ∈ uncoloured c.C})
      ≤ ENNReal.ofReal d * volume (ZSpan.fundamentalDomain c.basis) := by
  set F := ZSpan.fundamentalDomain c.basis
  set U := uncoloured c.C
  have hF := ZSpan.isAddFundamentalDomain c.basis volume
  have : VAddInvariantMeasure (Submodule.span ℤ (Set.range c.basis)) Plane volume :=
    inferInstanceAs <|
      VAddInvariantMeasure (Submodule.span ℤ (Set.range c.basis)).toAddSubgroup Plane volume
  -- the cell shifted by `p` is again a fundamental domain
  have hF' : IsAddFundamentalDomain (Submodule.span ℤ (Set.range c.basis))
      ((· + -p) ⁻¹' F) volume :=
    hF.preimage_of_equiv (measurePreserving_add_right volume (-p)).quasiMeasurePreserving
      Function.bijective_id fun g => by
        intro x
        simp only [id, Submodule.vadd_def, vadd_eq_add, add_assoc]
  have heq : F ∩ {t | t + p ∈ U} = (· + p) ⁻¹' (U ∩ (· + -p) ⁻¹' F) := by
    ext t
    simp [and_comm]
  rw [heq, measure_preimage_add_right,
    hF'.measure_set_eq hF c.measurableSet_uncoloured c.uncoloured_periodic, Set.inter_comm]
  exact c.density

/-- **The corollary, proved.** A periodic partial `k`-colouring with uncoloured density `d`
and `n · d < 1` colours every unit-distance graph on `n` points of the plane with `k` colours.
Same statement as `PartialColouring.colourable` (which still depends on S1, S2), without
`sorry`. -/
theorem PartialColouring.colourable_of_cell {k n : ℕ} {d : ℝ} (h : PartialColouring k d)
    (hn : (n : ℝ) * d < 1) (p : Fin n → Plane) : UnitDistanceColourable k p := by
  obtain ⟨c⟩ := h
  set F := ZSpan.fundamentalDomain c.basis
  set U := uncoloured c.C
  have h0 : volume F ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero c.basis
  have htop : volume F ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded c.basis).measure_lt_top.ne
  -- the bad translations in the cell
  set B := ⋃ i, F ∩ {t | t + p i ∈ U}
  have hlt : (n : ENNReal) * ENNReal.ofReal d < 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    exact ENNReal.ofReal_lt_one.2 hn
  have hB : volume B < volume F := by
    calc volume B ≤ ∑ i, volume (F ∩ {t | t + p i ∈ U}) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin n, ENNReal.ofReal d * volume F :=
          Finset.sum_le_sum fun i _ => c.shift_density (p i)
      _ = ((n : ENNReal) * ENNReal.ofReal d) * volume F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ < 1 * volume F := ENNReal.mul_lt_mul_left h0 htop hlt
      _ = volume F := one_mul _
  -- a good translation
  have hex : ∃ t ∈ F, t ∉ B := by
    by_contra hcon
    push Not at hcon
    exact absurd (measure_mono (μ := volume) fun t ht => hcon t ht) (not_le.2 hB)
  obtain ⟨t, htF, htB⟩ := hex
  have hcol : ∀ i, ∃ j, p i + t ∈ c.C j := by
    intro i
    by_contra hno
    push Not at hno
    apply htB
    refine Set.mem_iUnion.2 ⟨i, htF, ?_⟩
    show t + p i ∈ U
    simp only [U, uncoloured, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro j
    rw [add_comm]
    exact hno j
  choose f hf using hcol
  refine ⟨f, fun i j hij hfij => ?_⟩
  have h1 := hf i
  have h2 := hf j
  rw [hfij] at h1
  exact c.avoids (f j) _ h1 _ h2 (by rw [dist_add_right]; exact hij)

/-- The bound in the form of the literature: `PartialColouring k d` with `N · d < 1` makes
every unit-distance graph on at most `N` points `k`-colourable. -/
theorem PartialColouring.colourable_le {k N : ℕ} {d : ℝ} (h : PartialColouring k d)
    (hN : (N : ℝ) * d < 1) {n : ℕ} (hn : n ≤ N) (p : Fin n → Plane) :
    UnitDistanceColourable k p := by
  refine h.colourable_of_cell ?_ p
  rcases le_or_gt 0 d with h0 | h0
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h0) hN
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h0.le) zero_lt_one

end HN
