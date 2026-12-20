import HN.Relaxed.Placement

/-!
# The counting route with its hypotheses written out

`HN.Relaxed.colourable_explicit` is `colourable_of_placement` for the standard orientation and the
unit vector `(1, 0)`, with the segment probability written as an ordinary integral over
`θ ∈ (0, 2π]`:

Let `b` be a basis of the plane, `F` its cell, and `C 0, …, C (k−1)` measurable sets invariant
under the lattice `ℤ b₀ + ℤ b₁` (they may overlap and may contain two points at distance 1).
If
* `area (F ∖ ⋃ C i) ≤ q · area F`, and
* `∫_{(0, 2π]} area {s ∈ F : s ∈ C i and s + (cos θ, sin θ) ∈ C i for some i} dθ
     ≤ 2π p · area F`,
* `0 ≤ q`, `0 ≤ p`, `n q + M(n) p < 1` with `M(n) = n (1 + √(8n − 7)) / 4`,

then every set `X` of `n` points of the plane has a map `f : Plane → Fin k` with `f x ≠ f y`
whenever `x, y ∈ X` and `dist x y = 1`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace HN.Relaxed

noncomputable section

/-- The standard orientation of the plane (the one of the coordinate basis). -/
def stdOrientation : Orientation ℝ Plane (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- The unit vector `(cos θ, sin θ)`. -/
def unitVec (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

lemma rightAngleRotation_e0 :
    stdOrientation.rightAngleRotation (EuclideanSpace.single 0 1 : Plane)
      = EuclideanSpace.single 1 1 := by
  set B := EuclideanSpace.basisFun (Fin 2) ℝ
  have hvol : stdOrientation.volumeForm = B.toBasis.det :=
    stdOrientation.volumeForm_robust B rfl
  have h0 : inner ℝ (stdOrientation.rightAngleRotation (EuclideanSpace.single 0 1 : Plane))
      (EuclideanSpace.single 0 1 : Plane) = 0 := stdOrientation.inner_rightAngleRotation_self _
  have h1 : inner ℝ (stdOrientation.rightAngleRotation (EuclideanSpace.single 0 1 : Plane))
      (EuclideanSpace.single 1 1 : Plane) = 1 := by
    rw [stdOrientation.inner_rightAngleRotation_left, stdOrientation.areaForm_to_volumeForm,
      hvol]
    have : ![(EuclideanSpace.single 0 1 : Plane), EuclideanSpace.single 1 1] = ⇑B.toBasis := by
      funext i
      fin_cases i <;> simp [B]
    rw [this, Module.Basis.det_self]
  ext i
  fin_cases i
  · have := h0
    rw [real_inner_comm, EuclideanSpace.inner_single_left] at this
    simpa using this
  · have := h1
    rw [real_inner_comm, EuclideanSpace.inner_single_left] at this
    simpa using this

lemma rotation_e0 (θ : ℝ) :
    stdOrientation.rotation (θ : Real.Angle) (EuclideanSpace.single 0 1 : Plane) = unitVec θ := by
  rw [Orientation.rotation_apply, rightAngleRotation_e0, Real.Angle.cos_coe, Real.Angle.sin_coe]
  ext i
  fin_cases i <;> simp [unitVec]

variable {k : ℕ} (b : Module.Basis (Fin 2) ℝ Plane) (C : Fin k → Set Plane)

/-- The segment probability of `Placement.lean`, written as an integral over `(0, 2π]`. -/
lemma segment_prob_le {p : ℝ}
    (hp : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        volume (ZSpan.fundamentalDomain b ∩ {s | ∃ i, s ∈ C i ∧ s + unitVec θ ∈ C i})
      ≤ ENNReal.ofReal (2 * Real.pi * p) * volume (ZSpan.fundamentalDomain b)) :
    ∫⁻ θ, cellMeasure b (sameClass C (stdOrientation.rotation (toAngle θ)
        (EuclideanSpace.single 0 1 : Plane))) ∂angleMeasure ≤ ENNReal.ofReal p := by
  set F := ZSpan.fundamentalDomain b
  have hF0 : volume F ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero b
  have hFt : volume F ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hFm : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet b
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hA0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by simp [Real.pi_pos]
  have hAt : ENNReal.ofReal (2 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
  -- the integrand as a function on `AddCircle (2π)`
  set g : AddCircle (2 * Real.pi) → ENNReal := fun θ => cellMeasure b
    (sameClass C (stdOrientation.rotation (toAngle θ) (EuclideanSpace.single 0 1 : Plane)))
  have hg : ∀ a : ℝ, g (a : AddCircle (2 * Real.pi))
      = (volume F)⁻¹ * volume (F ∩ {s | ∃ i, s ∈ C i ∧ s + unitVec a ∈ C i}) := by
    intro a
    simp only [g, cellMeasure]
    rw [cond_apply hFm]
    have : toAngle (a : AddCircle (2 * Real.pi)) = (a : Real.Angle) := rfl
    rw [this, rotation_e0]
    rfl
  have hint : ∫⁻ θ, g θ ∂angleMeasure
      = (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ a in Set.Ioc 0 (2 * Real.pi), g a := by
    unfold angleMeasure
    rw [ProbabilityTheory.cond, Measure.restrict_univ, lintegral_smul_measure,
      AddCircle.measure_univ]
    congr 1
    have := AddCircle.lintegral_preimage (T := 2 * Real.pi) 0 g
    rw [zero_add] at this
    exact this.symm
  show ∫⁻ θ, g θ ∂angleMeasure ≤ ENNReal.ofReal p
  rw [hint]
  simp_rw [hg]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hF0)]
  calc (ENNReal.ofReal (2 * Real.pi))⁻¹ * ((volume F)⁻¹ *
        ∫⁻ a in Set.Ioc 0 (2 * Real.pi), volume (F ∩ {s | ∃ i, s ∈ C i ∧ s + unitVec a ∈ C i}))
      ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ * ((volume F)⁻¹ *
          (ENNReal.ofReal (2 * Real.pi * p) * volume F)) := by gcongr
    _ = ENNReal.ofReal p := by
        rw [ENNReal.ofReal_mul h2pi.le]
        calc (ENNReal.ofReal (2 * Real.pi))⁻¹ * ((volume F)⁻¹ *
              (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal p * volume F))
            = ((ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal (2 * Real.pi)) *
                ((volume F)⁻¹ * volume F) * ENNReal.ofReal p := by ring
          _ = ENNReal.ofReal p := by
              rw [ENNReal.inv_mul_cancel hA0 hAt, ENNReal.inv_mul_cancel hF0 hFt, one_mul,
                one_mul]

/-- **The counting route, all hypotheses explicit.** See the module docstring. -/
theorem colourable_explicit [NeZero k] (hmeas : ∀ i, MeasurableSet (C i))
    (hper : ∀ i, ∀ v ∈ Submodule.span ℤ (Set.range b), ∀ x, x + v ∈ C i ↔ x ∈ C i)
    {q p : ℝ} (hq0 : 0 ≤ q) (hp0 : 0 ≤ p)
    (hq : volume (ZSpan.fundamentalDomain b ∩ (⋃ i, C i)ᶜ)
      ≤ ENNReal.ofReal q * volume (ZSpan.fundamentalDomain b))
    (hp : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        volume (ZSpan.fundamentalDomain b ∩ {s | ∃ i, s ∈ C i ∧ s + unitVec θ ∈ C i})
      ≤ ENNReal.ofReal (2 * Real.pi * p) * volume (ZSpan.fundamentalDomain b))
    (X : Finset Plane) (h : (#X : ℝ) * q + #X * (1 + Real.sqrt (8 * #X - 7)) / 4 * p < 1) :
    ∃ f : Plane → Fin k, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → f x ≠ f y :=
  colourable_of_placement stdOrientation b C hmeas hper (EuclideanSpace.single 0 1)
    (by simp) hq0 hp0 hq (segment_prob_le b C hp) X h

/-- `M(n) = n (1 + √(8n − 7)) / 4` is monotone on the natural numbers. -/
lemma edgeBound_mono {n N : ℕ} (h : n ≤ N) :
    (n : ℝ) * (1 + Real.sqrt (8 * n - 7)) / 4 ≤ (N : ℝ) * (1 + Real.sqrt (8 * N - 7)) / 4 := by
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast h
  have hs : Real.sqrt (8 * n - 7) ≤ Real.sqrt (8 * N - 7) :=
    Real.sqrt_le_sqrt (by linarith)
  have : (n : ℝ) * (1 + Real.sqrt (8 * n - 7)) ≤ N * (1 + Real.sqrt (8 * N - 7)) :=
    mul_le_mul hnN (by linarith) (by positivity) (by positivity)
  linarith

/-- **Theorem A of the counting route** (Theorem 2 of the note `NOTE.md`), with "at most `N`
vertices": under the hypotheses of `colourable_explicit`, if `N q + M(N) p < 1` then every set of
at most `N` points of the plane has a proper `k`-colouring of its unit-distance graph. -/
theorem colourable_explicit_le [NeZero k] (hmeas : ∀ i, MeasurableSet (C i))
    (hper : ∀ i, ∀ v ∈ Submodule.span ℤ (Set.range b), ∀ x, x + v ∈ C i ↔ x ∈ C i)
    {q p : ℝ} (hq0 : 0 ≤ q) (hp0 : 0 ≤ p)
    (hq : volume (ZSpan.fundamentalDomain b ∩ (⋃ i, C i)ᶜ)
      ≤ ENNReal.ofReal q * volume (ZSpan.fundamentalDomain b))
    (hp : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        volume (ZSpan.fundamentalDomain b ∩ {s | ∃ i, s ∈ C i ∧ s + unitVec θ ∈ C i})
      ≤ ENNReal.ofReal (2 * Real.pi * p) * volume (ZSpan.fundamentalDomain b))
    {N : ℕ} (hN : (N : ℝ) * q + N * (1 + Real.sqrt (8 * N - 7)) / 4 * p < 1)
    (X : Finset Plane) (hX : #X ≤ N) :
    ∃ f : Plane → Fin k, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → f x ≠ f y := by
  refine colourable_explicit b C hmeas hper hq0 hp0 hq hp X ?_
  have h1 : (#X : ℝ) * q ≤ N * q :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hX) hq0
  have h2 := mul_le_mul_of_nonneg_right (edgeBound_mono hX) hp0
  linarith

end

end HN.Relaxed
