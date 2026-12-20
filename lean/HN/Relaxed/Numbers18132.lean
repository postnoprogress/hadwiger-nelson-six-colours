import HN.Relaxed.Numbers

/-!
# The numbers of the frozen certificate `i2-16931.relaxed.json` (N = 18,132)

Certificate: `data/i2-16931.cert.json` with the patches of
`data/i2-16931.relaxed.json`.

* `q₁ = 52393358858 / 10^15`: an upper bound for the exact blank density `q` printed (as a fraction)
  in line 4 of `expected/check_relaxed.out` (first program, `check_relaxed.py`); the second program
  prints the identical fraction. `q ≤ q₁` was checked exactly with Python `fractions`
  (`q₁ − q ≈ 1.45e-15`).
* `p₁ = 28868682665 / 10^18`: the first program prints its exact rational bound `p` only rounded,
  `p ≤ 2.8868682664e-08` (`float(p)` formatted `.10e`, i.e. rounded to nearest). `p₁` is one unit
  higher in the last printed digit, so `p < printed + half a unit < p₁` whatever the rounding to
  nearest did (U and the determinant are printed only rounded too, so the comparison was not
  recomputed). The second program's bound is smaller (`2.8514029730e-08`).

`vertex_bound_18132` (unconditional, standard axioms only): any six measurable lattice-periodic
classes with blank part `≤ q₁ · area F` and segment integral `≤ 2π p₁ · area F` give: every
unit-distance graph with at most 18,132 vertices is 6-colourable. Lean checks
`18132 q₁ + M(18132) p₁ < 1` (≈ 0.99996725).

`vertex_bound_18561_of_AP` is **CONDITIONAL**: it assumes, as the hypothesis `hAP`, the bound
"every finite set of `n` points of the plane has at most `1.94 n^{4/3}` unit pairs" of Ágoston and
Pálvölgyi (arXiv:2006.06285). Lean does NOT prove that bound; it is a cited result. Under it the
same two inequalities give 18,561 vertices.

What is not in Lean: that the concrete tiles and patches satisfy the two inequalities `hq`, `hp`
(computed by the two Python programs).
-/

open MeasureTheory Finset

namespace HN.Relaxed

/-- Upper bound for the exact blank density of `i2-16931.relaxed.json`. -/
noncomputable def q₁ : ℝ := ((52393358858 / 1000000000000000 : ℚ) : ℝ)

/-- Upper bound for the segment probability of `i2-16931.relaxed.json`. -/
noncomputable def p₁ : ℝ := ((28868682665 / 1000000000000000000 : ℚ) : ℝ)

lemma q₁_nonneg : 0 ≤ q₁ := by unfold q₁; positivity
lemma p₁_nonneg : 0 ≤ p₁ := by unfold p₁; positivity

theorem numbers_18132 :
    ((18132 : ℕ) : ℝ) * q₁ + (18132 : ℕ) * (1 + Real.sqrt (8 * (18132 : ℕ) - 7)) / 4 * p₁ < 1 := by
  have hs : Real.sqrt (8 * ((18132 : ℕ) : ℝ) - 7) ≤ 38086 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have : ((18132 : ℕ) : ℝ) * (1 + Real.sqrt (8 * ((18132 : ℕ) : ℝ) - 7)) / 4 * p₁
      ≤ (18132 : ℝ) * (1 + 38086 / 100) / 4 * p₁ := by
    have := p₁_nonneg
    gcongr
    norm_num
  have h2 : (18132 : ℝ) * q₁ + (18132 : ℝ) * (1 + 38086 / 100) / 4 * p₁ < 1 := by
    unfold q₁ p₁; push_cast; norm_num
  push_cast at this ⊢
  linarith

/-- **N = 18,132** (unconditional). -/
theorem vertex_bound_18132 (b : Module.Basis (Fin 2) ℝ Plane) (C : Fin 6 → Set Plane)
    (hmeas : ∀ i, MeasurableSet (C i))
    (hper : ∀ i, ∀ v ∈ Submodule.span ℤ (Set.range b), ∀ x, x + v ∈ C i ↔ x ∈ C i)
    (hq : volume (ZSpan.fundamentalDomain b ∩ (⋃ i, C i)ᶜ)
      ≤ ENNReal.ofReal q₁ * volume (ZSpan.fundamentalDomain b))
    (hp : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        volume (ZSpan.fundamentalDomain b ∩ {s | ∃ i, s ∈ C i ∧ s + unitVec θ ∈ C i})
      ≤ ENNReal.ofReal (2 * Real.pi * p₁) * volume (ZSpan.fundamentalDomain b))
    (X : Finset Plane) (hX : #X ≤ 18132) :
    ∃ f : Plane → Fin 6, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → f x ≠ f y :=
  colourable_explicit_le b C hmeas hper q₁_nonneg p₁_nonneg hq hp (N := 18132) numbers_18132 X hX

/-! ### The counting theorem with any bound on the number of unit pairs -/

/-- `colourable_of_counting` with the actual number of unit pairs of `X` in place of `M(n)`. -/
theorem colourable_of_counting_pairs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} [NeZero k] (c : Ω → Plane → Option (Fin k))
    (X : Finset Plane) {q p : ℝ} (hq0 : 0 ≤ q) (hp0 : 0 ≤ p)
    (hq : ∀ x ∈ X, μ {ω | c ω x = none} ≤ ENNReal.ofReal q)
    (hp : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 →
      μ {ω | c ω x ≠ none ∧ c ω x = c ω y} ≤ ENNReal.ofReal p)
    (h : (#X : ℝ) * q + unitPairs X * p < 1) :
    ∃ f : Plane → Fin k, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → f x ≠ f y := by
  classical
  set G := unitGraph X
  set E : Finset (Sym2 X) := G.edgeFinset
  set s : Sym2 X → Plane := fun e => ((Quot.out e).1 : Plane)
  set t : Sym2 X → Plane := fun e => ((Quot.out e).2 : Plane)
  have hout : ∀ e : Sym2 X, s((Quot.out e).1, (Quot.out e).2) = e := fun e => by
    have := Quot.out_eq e
    rcases h : Quot.out e with ⟨a, b⟩
    rw [h] at this
    exact this
  have hadj : ∀ e ∈ E, dist (s e) (t e) = 1 := by
    intro e he
    have : e ∈ G.edgeSet := (SimpleGraph.mem_edgeFinset).1 he
    rw [← hout e, SimpleGraph.mem_edgeSet] at this
    exact this
  obtain ⟨ω, hA, hM⟩ := exists_good μ c X E s t (fun e _ => (Quot.out e).1.2) hq0 hp0 hq
    (fun e he => hp _ (Quot.out e).1.2 _ (Quot.out e).2.2 (hadj e he)) h
  refine ⟨fun x => (c ω x).getD 0, fun x hx y hy hxy hf => ?_⟩
  have hmem : s(⟨x, hx⟩, ⟨y, hy⟩) ∈ E := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hxy
  have hne := hM _ hmem
  have hpair := hout (s(⟨x, hx⟩, ⟨y, hy⟩))
  rw [Sym2.eq_iff] at hpair
  obtain ⟨cx, hcx⟩ := Option.ne_none_iff_exists'.1 (hA x hx)
  obtain ⟨cy, hcy⟩ := Option.ne_none_iff_exists'.1 (hA y hy)
  simp only [hcx, hcy, Option.getD_some] at hf
  apply hne
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [s, t, h1, h2, hcx, hcy, hf]
  · simp only [s, t, h1, h2, hcx, hcy, hf]

/-- `colourable_explicit` with the actual number of unit pairs of `X` in place of `M(n)`. -/
theorem colourable_explicit_pairs {k : ℕ} [NeZero k] (b : Module.Basis (Fin 2) ℝ Plane)
    (C : Fin k → Set Plane) (hmeas : ∀ i, MeasurableSet (C i))
    (hper : ∀ i, ∀ v ∈ Submodule.span ℤ (Set.range b), ∀ x, x + v ∈ C i ↔ x ∈ C i)
    {q p : ℝ} (hq0 : 0 ≤ q) (hp0 : 0 ≤ p)
    (hq : volume (ZSpan.fundamentalDomain b ∩ (⋃ i, C i)ᶜ)
      ≤ ENNReal.ofReal q * volume (ZSpan.fundamentalDomain b))
    (hp : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        volume (ZSpan.fundamentalDomain b ∩ {s | ∃ i, s ∈ C i ∧ s + unitVec θ ∈ C i})
      ≤ ENNReal.ofReal (2 * Real.pi * p) * volume (ZSpan.fundamentalDomain b))
    (X : Finset Plane) (h : (#X : ℝ) * q + unitPairs X * p < 1) :
    ∃ f : Plane → Fin k, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → f x ≠ f y :=
  colourable_of_counting_pairs (placementMeasure b)
    (fun ω x => colourOf C (place stdOrientation ω x)) X hq0 hp0
    (fun x _ => blank_prob_le stdOrientation b C hmeas hper hq x)
    (fun _ _ _ _ hxy => mono_prob_le stdOrientation b C hmeas hper (EuclideanSpace.single 0 1)
      (by simp) (segment_prob_le b C hp) hxy) h

/-! ### Conditional on the edge bound of Ágoston and Pálvölgyi -/

/-- `1.94 · 18561^{4/3} ≤ 953500` (exact; cube both sides). -/
lemma ap_numbers : (194 / 100 : ℝ) * ((18561 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) ≤ 953500 := by
  have h0 : (0 : ℝ) ≤ (194 / 100 : ℝ) * ((18561 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) := by positivity
  have hcube : ((194 / 100 : ℝ) * ((18561 : ℕ) : ℝ) ^ ((4 : ℝ) / 3)) ^ 3
      = (194 / 100 : ℝ) ^ 3 * ((18561 : ℕ) : ℝ) ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast (((18561 : ℕ) : ℝ) ^ ((4 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [← pow_le_pow_iff_left₀ h0 (by norm_num) (by norm_num : (3 : ℕ) ≠ 0), hcube]
  norm_num

lemma numbers_18561 : ((18561 : ℕ) : ℝ) * q₁ + 953500 * p₁ < 1 := by
  unfold q₁ p₁; push_cast; norm_num

/-- **CONDITIONAL on a cited result that Lean does not prove.** `hAP` is the bound of Ágoston and
Pálvölgyi (arXiv:2006.06285): every finite set of `n` points of the plane has at most
`1.94 n^{4/3}` pairs at distance 1. Under `hAP`, the hypotheses of `vertex_bound_18132` give:
every unit-distance graph with at most 18,561 vertices is 6-colourable. -/
theorem vertex_bound_18561_of_AP
    (hAP : ∀ Y : Finset Plane, (unitPairs Y : ℝ) ≤ (194 / 100) * (#Y : ℝ) ^ ((4 : ℝ) / 3))
    (b : Module.Basis (Fin 2) ℝ Plane) (C : Fin 6 → Set Plane)
    (hmeas : ∀ i, MeasurableSet (C i))
    (hper : ∀ i, ∀ v ∈ Submodule.span ℤ (Set.range b), ∀ x, x + v ∈ C i ↔ x ∈ C i)
    (hq : volume (ZSpan.fundamentalDomain b ∩ (⋃ i, C i)ᶜ)
      ≤ ENNReal.ofReal q₁ * volume (ZSpan.fundamentalDomain b))
    (hp : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        volume (ZSpan.fundamentalDomain b ∩ {s | ∃ i, s ∈ C i ∧ s + unitVec θ ∈ C i})
      ≤ ENNReal.ofReal (2 * Real.pi * p₁) * volume (ZSpan.fundamentalDomain b))
    (X : Finset Plane) (hX : #X ≤ 18561) :
    ∃ f : Plane → Fin 6, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → f x ≠ f y := by
  refine colourable_explicit_pairs b C hmeas hper q₁_nonneg p₁_nonneg hq hp X ?_
  have hXr : (#X : ℝ) ≤ ((18561 : ℕ) : ℝ) := by exact_mod_cast hX
  have hm : (unitPairs X : ℝ) ≤ 953500 :=
    calc (unitPairs X : ℝ) ≤ (194 / 100) * (#X : ℝ) ^ ((4 : ℝ) / 3) := hAP X
      _ ≤ (194 / 100) * ((18561 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) := by
          gcongr
      _ ≤ 953500 := ap_numbers
  have h1 : (#X : ℝ) * q₁ ≤ ((18561 : ℕ) : ℝ) * q₁ :=
    mul_le_mul_of_nonneg_right hXr q₁_nonneg
  have h2 : (unitPairs X : ℝ) * p₁ ≤ 953500 * p₁ := mul_le_mul_of_nonneg_right hm p₁_nonneg
  linarith [numbers_18561]

end HN.Relaxed
