import HN.Relaxed.Counting

/-!
# Random placement: rotation and translation modulo the lattice

The probability space of the counting argument, made concrete:
`Ω = (circle of angles) × (plane)`, with the probability measure
`placementMeasure b = angleMeasure × cellMeasure b`, where

* `angleMeasure` is the normalised Haar (Lebesgue) measure on `AddCircle (2π)` (= `Real.Angle`):
  the angle is uniform;
* `cellMeasure b` is Lebesgue measure restricted to the cell `F` of the lattice of the basis `b`
  and divided by `area F`: the translation is uniform modulo the lattice.

The point `x` is placed at `R_θ x + t` (`R_θ = o.rotation θ` for an orientation `o` of the plane).

A *periodic partial colouring* here is a family `C : Fin k → Set Plane` of measurable sets,
invariant under the lattice. The classes may meet each other and may contain two points at
distance 1 (this is the relaxed setting). A point in no class is blank.

* `blank_prob_le`: a placed point is blank with probability `area(F ∖ ⋃ C) / area F`
  (at most; in fact equal), for every point and every rotation.
* `mono_prob_le`: for `dist x y = 1`, the probability that the placed `x` and `y` lie in one class
  is at most the probability that a unit segment with uniform direction and uniform translation
  has both ends in one class:
  `∫ θ, cellMeasure b {s | ∃ i, s ∈ C i ∧ s + R_θ e ∈ C i} d(angleMeasure)` (`e` any unit
  vector). Written out:
  `(1 / (2π · area F)) ∫₀^{2π} area {s ∈ F : s, s + (cos θ, sin θ) in one class} dθ`.
* `colourable_of_placement`: the theorem of the counting route. If `area(F ∖ ⋃ C) ≤ q · area F`,
  the segment probability above is at most `p`, and `n q + M(n) p < 1`, then every set of `n`
  points of the plane has a proper `k`-colouring of its unit-distance graph.
-/

open MeasureTheory ProbabilityTheory Finset

namespace HN.Relaxed

noncomputable section

instance factFinrankPlane : Fact (Module.finrank ℝ Plane = 2) := ⟨by simp⟩

instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Uniform probability on the angles. -/
def angleMeasure : Measure (AddCircle (2 * Real.pi)) := volume[|Set.univ]

/-- Uniform probability on the cell of the lattice of `b` (translation modulo the lattice). -/
def cellMeasure (b : Module.Basis (Fin 2) ℝ Plane) : Measure Plane :=
  volume[|ZSpan.fundamentalDomain b]

instance : IsProbabilityMeasure angleMeasure := by
  unfold angleMeasure
  exact cond_isProbabilityMeasure (by
    rw [AddCircle.measure_univ]; simp [Real.pi_pos])

instance (b : Module.Basis (Fin 2) ℝ Plane) : IsProbabilityMeasure (cellMeasure b) := by
  unfold cellMeasure
  exact cond_isProbabilityMeasure_of_finite (ZSpan.measure_fundamentalDomain_ne_zero b)
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne

/-- The placement measure: uniform rotation, uniform translation modulo the lattice. -/
def placementMeasure (b : Module.Basis (Fin 2) ℝ Plane) :
    Measure (AddCircle (2 * Real.pi) × Plane) :=
  angleMeasure.prod (cellMeasure b)

instance (b : Module.Basis (Fin 2) ℝ Plane) : IsProbabilityMeasure (placementMeasure b) := by
  unfold placementMeasure; infer_instance

/-- An element of `AddCircle (2π)` read as an angle (`Real.Angle` is `AddCircle (2π)`). -/
def toAngle (θ : AddCircle (2 * Real.pi)) : Real.Angle := θ

/-- An angle read as an element of `AddCircle (2π)`. -/
def ofAngle (θ : Real.Angle) : AddCircle (2 * Real.pi) := θ

lemma toAngle_add (a c : AddCircle (2 * Real.pi)) : toAngle (a + c) = toAngle a + toAngle c := rfl

lemma toAngle_ofAngle (θ : Real.Angle) : toAngle (ofAngle θ) = θ := rfl

lemma continuous_toAngle : Continuous toAngle := continuous_id

variable (o : Orientation ℝ Plane (Fin 2))

/-- The placed position of `x` under `ω = (θ, t)`. -/
def place (ω : AddCircle (2 * Real.pi) × Plane) (x : Plane) : Plane :=
  o.rotation (toAngle ω.1) x + ω.2

lemma continuous_place (x : Plane) : Continuous fun ω : AddCircle (2 * Real.pi) × Plane =>
    place o ω x := by
  unfold place
  simp only [Orientation.rotation_apply]
  have hc : Continuous fun θ : AddCircle (2 * Real.pi) => Real.Angle.cos (toAngle θ) :=
    Real.Angle.continuous_cos.comp continuous_toAngle
  have hs : Continuous fun θ : AddCircle (2 * Real.pi) => Real.Angle.sin (toAngle θ) :=
    Real.Angle.continuous_sin.comp continuous_toAngle
  have hc' : Continuous fun ω : AddCircle (2 * Real.pi) × Plane => Real.Angle.cos (toAngle ω.1) :=
    hc.comp continuous_fst
  have hs' : Continuous fun ω : AddCircle (2 * Real.pi) × Plane => Real.Angle.sin (toAngle ω.1) :=
    hs.comp continuous_fst
  fun_prop

lemma measurable_place (x : Plane) : Measurable fun ω : AddCircle (2 * Real.pi) × Plane =>
    place o ω x :=
  (continuous_place o x).measurable

/-- Translation modulo the lattice preserves the cell probability of a periodic measurable set. -/
lemma cellMeasure_shift (b : Module.Basis (Fin 2) ℝ Plane) {A : Set Plane} (hA : MeasurableSet A)
    (hper : ∀ v ∈ Submodule.span ℤ (Set.range b), ∀ x, x + v ∈ A ↔ x ∈ A) (a : Plane) :
    cellMeasure b {t | t + a ∈ A} = cellMeasure b A := by
  unfold cellMeasure
  rw [cond_apply (ZSpan.fundamentalDomain_measurableSet b),
    cond_apply (ZSpan.fundamentalDomain_measurableSet b)]
  congr 1
  set F := ZSpan.fundamentalDomain b
  have hF := ZSpan.isAddFundamentalDomain b volume
  have : VAddInvariantMeasure (Submodule.span ℤ (Set.range b)) Plane volume :=
    inferInstanceAs <|
      VAddInvariantMeasure (Submodule.span ℤ (Set.range b)).toAddSubgroup Plane volume
  have hF' : IsAddFundamentalDomain (Submodule.span ℤ (Set.range b))
      ((· + -a) ⁻¹' F) volume :=
    hF.preimage_of_equiv (measurePreserving_add_right volume (-a)).quasiMeasurePreserving
      Function.bijective_id fun g => by
        intro x
        simp only [id, Submodule.vadd_def, vadd_eq_add, add_assoc]
  have hAper : ∀ g : Submodule.span ℤ (Set.range b), (fun x => g +ᵥ x) ⁻¹' A = A := by
    intro g
    ext x
    simp only [Set.mem_preimage]
    have hg : g +ᵥ x = x + (g : Plane) := by
      rw [Submodule.vadd_def, vadd_eq_add, add_comm]
    rw [hg]
    exact hper _ g.2 x
  have heq : F ∩ {t | t + a ∈ A} = (· + a) ⁻¹' (A ∩ (· + -a) ⁻¹' F) := by
    ext t
    simp [and_comm]
  rw [heq, measure_preimage_add_right, hF'.measure_set_eq hF hA hAper, Set.inter_comm]

/-- The colour of a point (`none` = blank; a point in several classes gets one of them). -/
def colourOf {k : ℕ} (C : Fin k → Set Plane) (x : Plane) : Option (Fin k) :=
  open Classical in
  if h : ∃ i, x ∈ C i then some h.choose else none

lemma colourOf_eq_none {k : ℕ} (C : Fin k → Set Plane) (x : Plane) :
    colourOf C x = none ↔ x ∈ (⋃ i, C i)ᶜ := by
  unfold colourOf
  split_ifs with h
  · simp only [false_iff, Set.mem_compl_iff, not_not, Set.mem_iUnion]
    exact h
  · simp only [true_iff, Set.mem_compl_iff, Set.mem_iUnion]
    exact h

lemma colourOf_same {k : ℕ} (C : Fin k → Set Plane) {x y : Plane}
    (h : colourOf C x ≠ none ∧ colourOf C x = colourOf C y) : ∃ i, x ∈ C i ∧ y ∈ C i := by
  unfold colourOf at h
  split_ifs at h with hx hy
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, Option.some.injEq, true_and] at h
    refine ⟨hx.choose, hx.choose_spec, ?_⟩
    rw [h]; exact hy.choose_spec
  · simp at h
  · simp at h
  · simp at h

variable {k : ℕ} (b : Module.Basis (Fin 2) ℝ Plane) (C : Fin k → Set Plane)
  (hmeas : ∀ i, MeasurableSet (C i))
  (hper : ∀ i, ∀ v ∈ Submodule.span ℤ (Set.range b), ∀ x, x + v ∈ C i ↔ x ∈ C i)

include hmeas hper in
/-- A placed point is blank with probability (at most) the blank density. -/
theorem blank_prob_le {q : ℝ}
    (hq : volume (ZSpan.fundamentalDomain b ∩ (⋃ i, C i)ᶜ)
      ≤ ENNReal.ofReal q * volume (ZSpan.fundamentalDomain b)) (x : Plane) :
    placementMeasure b {ω | colourOf C (place o ω x) = none} ≤ ENNReal.ofReal q := by
  set U := (⋃ i, C i)ᶜ
  have hU : MeasurableSet U := (MeasurableSet.iUnion hmeas).compl
  have hUper : ∀ v ∈ Submodule.span ℤ (Set.range b), ∀ x, x + v ∈ U ↔ x ∈ U := by
    intro v hv x
    simp only [U, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact forall_congr' fun i => not_congr (hper i v hv x)
  have hS : {ω | colourOf C (place o ω x) = none} = (fun ω => place o ω x) ⁻¹' U := by
    ext ω; simp [colourOf_eq_none, U]
  have hSm : MeasurableSet ((fun ω => place o ω x) ⁻¹' U) := measurable_place o x hU
  have hcell : cellMeasure b U ≤ ENNReal.ofReal q := by
    unfold cellMeasure
    rw [cond_apply (ZSpan.fundamentalDomain_measurableSet b)]
    have h0 : volume (ZSpan.fundamentalDomain b) ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero b
    have ht : volume (ZSpan.fundamentalDomain b) ≠ ⊤ :=
      (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
    calc (volume (ZSpan.fundamentalDomain b))⁻¹ * volume (ZSpan.fundamentalDomain b ∩ U)
        ≤ (volume (ZSpan.fundamentalDomain b))⁻¹ *
            (ENNReal.ofReal q * volume (ZSpan.fundamentalDomain b)) := by gcongr
      _ = ENNReal.ofReal q := by
          rw [mul_comm (ENNReal.ofReal q), ← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul]
  rw [hS, placementMeasure, Measure.prod_apply hSm]
  calc ∫⁻ θ, cellMeasure b (Prod.mk θ ⁻¹' ((fun ω => place o ω x) ⁻¹' U)) ∂angleMeasure
      = ∫⁻ _θ, cellMeasure b U ∂angleMeasure := by
        refine lintegral_congr fun θ => ?_
        have : Prod.mk θ ⁻¹' ((fun ω => place o ω x) ⁻¹' U)
            = {t | t + o.rotation (toAngle θ) x ∈ U} := by
          ext t; simp [place, add_comm]
        rw [this, cellMeasure_shift b hU hUper]
    _ ≤ ∫⁻ _θ, ENNReal.ofReal q ∂angleMeasure := lintegral_mono fun _ => hcell
    _ = ENNReal.ofReal q := by simp

/-- The set of points `s` such that `s` and `s + w` lie in one class. -/
def sameClass (w : Plane) : Set Plane := {s | ∃ i, s ∈ C i ∧ s + w ∈ C i}

/-- Translation invariance of the angle measure. -/
lemma angle_shift (f : AddCircle (2 * Real.pi) → ENNReal) (φ : AddCircle (2 * Real.pi)) :
    ∫⁻ θ, f (θ + φ) ∂angleMeasure = ∫⁻ θ, f θ ∂angleMeasure := by
  unfold angleMeasure
  rw [ProbabilityTheory.cond, Measure.restrict_univ, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_add_right_eq_self f φ]

include hmeas hper in
/-- For `dist x y = 1`: the placed `x` and `y` lie in one class with probability at most the
segment probability `∫ θ, cellMeasure b (sameClass C (R_θ e))` (`e` any unit vector). -/
theorem mono_prob_le (e : Plane) (he : ‖e‖ = 1) {p : ℝ}
    (hp : ∫⁻ θ, cellMeasure b (sameClass C (o.rotation (toAngle θ) e)) ∂angleMeasure
      ≤ ENNReal.ofReal p)
    {x y : Plane} (hxy : dist x y = 1) :
    placementMeasure b {ω | colourOf C (place o ω x) ≠ none ∧
      colourOf C (place o ω x) = colourOf C (place o ω y)} ≤ ENNReal.ofReal p := by
  set S : Set (AddCircle (2 * Real.pi) × Plane) :=
    ⋃ i, (fun ω => place o ω x) ⁻¹' C i ∩ (fun ω => place o ω y) ⁻¹' C i
  have hSm : MeasurableSet S := MeasurableSet.iUnion fun i =>
    (measurable_place o x (hmeas i)).inter (measurable_place o y (hmeas i))
  have hsub : {ω | colourOf C (place o ω x) ≠ none ∧
      colourOf C (place o ω x) = colourOf C (place o ω y)} ⊆ S := by
    intro ω hω
    obtain ⟨i, hi⟩ := colourOf_same C hω
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  refine (measure_mono hsub).trans ?_
  -- the direction of the segment
  set w := y - x
  have hw : ‖w‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hxy
  set φ : AddCircle (2 * Real.pi) := ofAngle (o.oangle e w)
  have hφ : o.rotation (toAngle φ) e = w := (o.rotation_oangle_eq_iff_norm_eq e w).2 (by rw [he, hw])
  have hAm : ∀ v, MeasurableSet (sameClass C v) := fun v => by
    have : sameClass C v = ⋃ i, C i ∩ (· + v) ⁻¹' C i := by ext; simp [sameClass]
    rw [this]
    exact MeasurableSet.iUnion fun i => (hmeas i).inter ((measurable_add_const v) (hmeas i))
  have hAper : ∀ v', ∀ v ∈ Submodule.span ℤ (Set.range b), ∀ s,
      s + v ∈ sameClass C v' ↔ s ∈ sameClass C v' := by
    intro v' v hv s
    simp only [sameClass, Set.mem_ofPred_eq]
    refine exists_congr fun i => ?_
    rw [hper i v hv s, show s + v + v' = (s + v') + v by abel, hper i v hv]
  rw [placementMeasure, Measure.prod_apply hSm]
  calc ∫⁻ θ, cellMeasure b (Prod.mk θ ⁻¹' S) ∂angleMeasure
      = ∫⁻ θ, (fun θ' : AddCircle (2 * Real.pi) =>
          cellMeasure b (sameClass C (o.rotation (toAngle θ') e))) (θ + φ) ∂angleMeasure := by
        refine lintegral_congr fun θ => ?_
        have hrot : o.rotation (toAngle (θ + φ)) e = o.rotation (toAngle θ) w := by
          rw [← hφ, Orientation.rotation_rotation, toAngle_add]
        have : Prod.mk θ ⁻¹' S
            = {t | t + o.rotation (toAngle θ) x ∈
                sameClass C (o.rotation (toAngle θ) w)} := by
          ext t
          simp only [S, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, place,
            sameClass, Set.mem_ofPred_eq]
          refine exists_congr fun i => ?_
          have : o.rotation (toAngle θ) y + t
              = t + o.rotation (toAngle θ) x + o.rotation (toAngle θ) w := by
            simp only [w, map_sub]; abel
          rw [this, add_comm t]
        simp only
        rw [this, cellMeasure_shift b (hAm _) (hAper _), hrot]
    _ = ∫⁻ θ, cellMeasure b (sameClass C (o.rotation (toAngle θ) e)) ∂angleMeasure :=
        angle_shift (fun θ' => cellMeasure b (sameClass C (o.rotation (toAngle θ') e))) φ
    _ ≤ ENNReal.ofReal p := hp

include hmeas hper in
/-- **The counting route, from the colouring to the vertex bound.** Let `C : Fin k → Set Plane`
(`k ≥ 1`) be measurable sets invariant under the lattice of `b` (they may overlap and may contain
unit pairs). Suppose the blank part of the cell has area at most `q · area F`, and a unit segment
with uniform direction (`R_θ e`, `θ` uniform) and uniform translation modulo the lattice has both
ends in one class with probability at most `p`. If `n q + M(n) p < 1`,
`M(n) = n (1 + √(8n − 7)) / 4`, then every set `X` of `n` points of the plane has a colouring
`f : Plane → Fin k` with `f x ≠ f y` whenever `x, y ∈ X` and `dist x y = 1`. -/
theorem colourable_of_placement [NeZero k] (e : Plane) (he : ‖e‖ = 1) {q p : ℝ}
    (hq0 : 0 ≤ q) (hp0 : 0 ≤ p)
    (hq : volume (ZSpan.fundamentalDomain b ∩ (⋃ i, C i)ᶜ)
      ≤ ENNReal.ofReal q * volume (ZSpan.fundamentalDomain b))
    (hp : ∫⁻ θ, cellMeasure b (sameClass C (o.rotation (toAngle θ) e)) ∂angleMeasure
      ≤ ENNReal.ofReal p)
    (X : Finset Plane) (h : (#X : ℝ) * q + #X * (1 + Real.sqrt (8 * #X - 7)) / 4 * p < 1) :
    ∃ f : Plane → Fin k, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → f x ≠ f y :=
  colourable_of_counting (placementMeasure b) (fun ω x => colourOf C (place o ω x)) X hq0 hp0
    (fun x _ => blank_prob_le o b C hmeas hper hq x)
    (fun _ _ _ _ hxy => mono_prob_le o b C hmeas hper e he hp hxy) h

end

end HN.Relaxed
