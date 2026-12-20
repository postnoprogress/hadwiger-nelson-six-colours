import HN.Relaxed.Explicit

/-!
# The numbers of the certificate `i2-16931.all.relaxed.json` (N = 17,396)

`q₀` is the exact blank density printed by `check_relaxed.py` (and, identically, by the second
checker `check_relaxed_2_slow.py`) for `data/i2-16931.cert.json` with the 120 patches of `i2-16931.all.relaxed.json`.
`p₀ = 1.734499 · 10⁻⁸` is the first checker's exact bound `p ≤ 1.7344989920e-08` (printed rounded to
ten digits) rounded up; the second checker's bound is smaller (`1.5341e-08`).

Lean checks here only the arithmetic `17396 q₀ + M(17396) p₀ < 1` and combines it with
`colourable_explicit_le`. The two inequalities `hq`, `hp` for the concrete colouring (tiles and
patches) remain hypotheses: they are what the two Python programs compute.
-/

open MeasureTheory Finset

namespace HN.Relaxed

/-- The blank density of the coloured pattern (exact, from `check_relaxed.py`). -/
noncomputable def q₀ : ℝ :=
  ((410657020497049031030333541276829 / 7352055815468987118131295591049723904 : ℚ) : ℝ)

/-- An upper bound for the segment probability (rounded up from `check_relaxed.py`'s bound). -/
noncomputable def p₀ : ℝ := ((1734499 / 100000000000000 : ℚ) : ℝ)

theorem numbers_17396 :
    (17396 : ℝ) * q₀ + (17396 : ℕ) * (1 + Real.sqrt (8 * (17396 : ℕ) - 7)) / 4 * p₀ < 1 := by
  have hs : Real.sqrt (8 * ((17396 : ℕ) : ℝ) - 7) ≤ 37305 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hp : (0 : ℝ) ≤ p₀ := by unfold p₀; positivity
  have : ((17396 : ℕ) : ℝ) * (1 + Real.sqrt (8 * ((17396 : ℕ) : ℝ) - 7)) / 4 * p₀
      ≤ (17396 : ℝ) * (1 + 37305 / 100) / 4 * p₀ := by
    gcongr
    norm_num
  have h2 : (17396 : ℝ) * q₀ + (17396 : ℝ) * (1 + 37305 / 100) / 4 * p₀ < 1 := by
    unfold q₀ p₀; push_cast; norm_num
  linarith

/-- **N = 17,396 from the two certified inequalities.** For any lattice basis `b` and six
measurable lattice-periodic sets `C 0, …, C 5` (overlaps and unit pairs allowed): if the blank
part of the cell has area at most `q₀ · area F` and
`∫_{(0, 2π]} area {s ∈ F : s, s + (cos θ, sin θ) in one class} dθ ≤ 2π p₀ · area F`, then every
unit-distance graph in the plane with at most 17,396 vertices is 6-colourable. -/
theorem vertex_bound_17396 (b : Module.Basis (Fin 2) ℝ Plane) (C : Fin 6 → Set Plane)
    (hmeas : ∀ i, MeasurableSet (C i))
    (hper : ∀ i, ∀ v ∈ Submodule.span ℤ (Set.range b), ∀ x, x + v ∈ C i ↔ x ∈ C i)
    (hq : volume (ZSpan.fundamentalDomain b ∩ (⋃ i, C i)ᶜ)
      ≤ ENNReal.ofReal q₀ * volume (ZSpan.fundamentalDomain b))
    (hp : ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        volume (ZSpan.fundamentalDomain b ∩ {s | ∃ i, s ∈ C i ∧ s + unitVec θ ∈ C i})
      ≤ ENNReal.ofReal (2 * Real.pi * p₀) * volume (ZSpan.fundamentalDomain b))
    (X : Finset Plane) (hX : #X ≤ 17396) :
    ∃ f : Plane → Fin 6, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → f x ≠ f y :=
  colourable_explicit_le b C hmeas hper (by unfold q₀; positivity) (by unfold p₀; positivity)
    hq hp (N := 17396) (by exact_mod_cast numbers_17396) X hX

end HN.Relaxed
