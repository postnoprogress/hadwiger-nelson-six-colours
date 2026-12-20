import HN.Relaxed.EdgeBound

/-!
# The counting argument (union bound)

`HN.Relaxed.exists_good`: let `(Ω, μ)` be a probability space, `X` a finite set of vertices,
`E` a finite set of edges with ends `s e`, `t e`, and for each `ω` a colouring
`c ω : V → Option (Fin k)` (`none` = blank). If every vertex of `X` is blank with probability at
most `q`, every edge of `E` has two ends of one (non-blank) colour with probability at most `p`,
and `|X| q + |E| p < 1`, then some `ω` colours every vertex of `X` and gives no edge of `E` two
ends of one colour.

No measurability is assumed: the union bound holds for the outer measure `μ`, so the events need
not be measurable.

`HN.Relaxed.colourable_of_counting`: the same for a finite set `X` of points of the plane and its
unit-distance pairs, with `|E|` replaced by `M(n) = n (1 + √(8n − 7)) / 4` (`EdgeBound.lean`).
-/

open MeasureTheory Finset

namespace HN.Relaxed

/-- **Counting theorem** (abstract form). -/
theorem exists_good {Ω V ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} (c : Ω → V → Option (Fin k)) (X : Finset V) (E : Finset ι) (s t : ι → V)
    (hs : ∀ e ∈ E, s e ∈ X) {q p : ℝ} (hq0 : 0 ≤ q) (hp0 : 0 ≤ p)
    (hq : ∀ v ∈ X, μ {ω | c ω v = none} ≤ ENNReal.ofReal q)
    (hp : ∀ e ∈ E, μ {ω | c ω (s e) ≠ none ∧ c ω (s e) = c ω (t e)} ≤ ENNReal.ofReal p)
    (h : (#X : ℝ) * q + #E * p < 1) :
    ∃ ω, (∀ v ∈ X, c ω v ≠ none) ∧ ∀ e ∈ E, c ω (s e) ≠ c ω (t e) := by
  set A : V → Set Ω := fun v => {ω | c ω v = none}
  set M : ι → Set Ω := fun e => {ω | c ω (s e) ≠ none ∧ c ω (s e) = c ω (t e)}
  set B := (⋃ v ∈ X, A v) ∪ ⋃ e ∈ E, M e
  have hB : μ B < 1 := by
    calc μ B ≤ μ (⋃ v ∈ X, A v) + μ (⋃ e ∈ E, M e) := measure_union_le _ _
      _ ≤ (∑ v ∈ X, μ (A v)) + ∑ e ∈ E, μ (M e) :=
          add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)
      _ ≤ (∑ _v ∈ X, ENNReal.ofReal q) + ∑ _e ∈ E, ENNReal.ofReal p :=
          add_le_add (sum_le_sum hq) (sum_le_sum hp)
      _ = ENNReal.ofReal (#X * q + #E * p) := by
          rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ < 1 := ENNReal.ofReal_lt_one.2 h
  have hne : Bᶜ.Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hc
    rw [hc, measure_univ] at hB
    exact lt_irrefl _ hB
  obtain ⟨ω, hω⟩ := hne
  have hA : ∀ v ∈ X, c ω v ≠ none := fun v hv h0 =>
    hω (Or.inl (Set.mem_biUnion hv (show ω ∈ A v from h0)))
  refine ⟨ω, hA, fun e he heq => ?_⟩
  exact hω (Or.inr (Set.mem_biUnion he (show ω ∈ M e from ⟨hA _ (hs e he), heq⟩)))

/-- **Counting theorem for unit-distance graphs.** Let `(Ω, μ)` be a probability space and
`c ω : Plane → Option (Fin k)` a partial colouring of the plane for each `ω` (`none` = blank).
Let `X` be a finite set of `n` points. If each point of `X` is blank with probability at most
`q`, each pair `x, y ∈ X` with `dist x y = 1` gets one (non-blank) colour at both ends with
probability at most `p`, and `n q + M(n) p < 1` with `M(n) = n (1 + √(8n − 7)) / 4`, then the
unit-distance graph on `X` is `k`-colourable. -/
theorem colourable_of_counting {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {k : ℕ} [NeZero k] (c : Ω → Plane → Option (Fin k)) (X : Finset Plane)
    {q p : ℝ} (hq0 : 0 ≤ q) (hp0 : 0 ≤ p)
    (hq : ∀ x ∈ X, μ {ω | c ω x = none} ≤ ENNReal.ofReal q)
    (hp : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 →
      μ {ω | c ω x ≠ none ∧ c ω x = c ω y} ≤ ENNReal.ofReal p)
    (h : (#X : ℝ) * q + #X * (1 + Real.sqrt (8 * #X - 7)) / 4 * p < 1) :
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
  have hE : (#E : ℝ) * p ≤ #X * (1 + Real.sqrt (8 * #X - 7)) / 4 * p :=
    mul_le_mul_of_nonneg_right (unit_pairs_le X) hp0
  obtain ⟨ω, hA, hM⟩ := exists_good μ c X E s t (fun e _ => (Quot.out e).1.2) hq0 hp0 hq
    (fun e he => hp _ (Quot.out e).1.2 _ (Quot.out e).2.2 (hadj e he)) (by linarith)
  refine ⟨fun x => (c ω x).getD 0, fun x hx y hy hxy hf => ?_⟩
  have hmem : s(⟨x, hx⟩, ⟨y, hy⟩) ∈ E := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hxy
  have hne := hM _ hmem
  -- the chosen ends of this edge are `x, y` in some order
  have hpair := hout (s(⟨x, hx⟩, ⟨y, hy⟩))
  rw [Sym2.eq_iff] at hpair
  obtain ⟨cx, hcx⟩ := Option.ne_none_iff_exists'.1 (hA x hx)
  obtain ⟨cy, hcy⟩ := Option.ne_none_iff_exists'.1 (hA y hy)
  simp only [hcx, hcy, Option.getD_some] at hf
  apply hne
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [s, t, h1, h2, hcx, hcy, hf]
  · simp only [s, t, h1, h2, hcx, hcy, hf]

end HN.Relaxed
