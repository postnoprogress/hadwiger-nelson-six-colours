import Mathlib
import HN.Statement

/-!
# The edge bound for unit-distance graphs

A unit-distance graph in the plane with `n` vertices has at most
`M(n) = n (1 + √(8n − 7)) / 4` edges.

* Combinatorial half (`SimpleGraph.edge_bound_nat`): in a finite simple graph in which two
  distinct vertices have at most two common neighbours, with `n` vertices and `m` edges,
  `2 m² ≤ m n + n² (n − 1)`, i.e. (multiply by 8 and add `n²`) `(4m − n)² ≤ n² (8n − 7)`.
  Proof: `∑_v deg(v)² = ∑_{a,b} |N(a) ∩ N(b)| ≤ ∑_a (deg a + 2 (n − 1)) = 2m + 2n(n − 1)`
  (double counting of paths of length two), and `(2m)² = (∑ deg)² ≤ n ∑ deg²`
  (Cauchy–Schwarz).
* Geometric half (`HN.Relaxed.common_unit_le_two`): two distinct points of the plane have at most
  two points at distance 1 from both (two circles meet in at most two points).
* `HN.Relaxed.unit_pairs_le`: for a finite set `X` of `n` points of the plane, the number `m` of
  unordered pairs `{x, y} ⊆ X` with `dist x y = 1` satisfies `2 m² ≤ m n + n² (n − 1)` and
  `m ≤ n (1 + √(8n − 7)) / 4`.
-/

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `deg(v)² = ∑_a ∑_b [a ~ v ∧ b ~ v]`. -/
lemma degree_sq_eq (v : V) :
    G.degree v ^ 2 = ∑ a, ∑ b, if G.Adj v a ∧ G.Adj v b then 1 else 0 := by
  have h : G.degree v = ∑ a, if G.Adj v a then 1 else 0 := by
    rw [← card_neighborFinset_eq_degree, sum_boole, Nat.cast_id]
    congr 1
    ext a; simp
  rw [h, sq, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs <;> simp_all

/-- Double counting of paths of length two, in the form `∑ deg² ≤ 2m + 2n(n − 1)`. -/
lemma sum_degree_sq_le [DecidableEq V]
    (h2 : ∀ a b, a ≠ b → #{v | G.Adj a v ∧ G.Adj b v} ≤ 2) :
    ∑ v, G.degree v ^ 2 ≤ 2 * #G.edgeFinset + 2 * (Fintype.card V * (Fintype.card V - 1)) := by
  simp_rw [degree_sq_eq]
  rw [sum_comm]
  rw [sum_congr rfl fun a _ => sum_comm]
  -- now: ∑ a, ∑ b, ∑ v, [v ~ a ∧ v ~ b]
  have hc : ∀ a b : V, (∑ v, if G.Adj v a ∧ G.Adj v b then 1 else 0)
      = #{v | G.Adj a v ∧ G.Adj b v} := by
    intro a b
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext v; simp [G.adj_comm]
  simp_rw [hc]
  have hrow : ∀ a : V, ∑ b, #{v | G.Adj a v ∧ G.Adj b v}
      ≤ G.degree a + 2 * (Fintype.card V - 1) := by
    intro a
    rw [← add_sum_erase _ _ (mem_univ a)]
    gcongr
    · apply le_of_eq
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext v; simp
    · calc ∑ b ∈ univ.erase a, #{v | G.Adj a v ∧ G.Adj b v}
          ≤ #(univ.erase a) • 2 :=
            sum_le_card_nsmul _ _ _ fun b hb => h2 a b (ne_of_mem_erase hb).symm
        _ = 2 * (Fintype.card V - 1) := by
            rw [card_erase_of_mem (mem_univ a), card_univ, smul_eq_mul, mul_comm]
  calc ∑ a, ∑ b, #{v | G.Adj a v ∧ G.Adj b v}
      ≤ ∑ a, (G.degree a + 2 * (Fintype.card V - 1)) := sum_le_sum fun a _ => hrow a
    _ = 2 * #G.edgeFinset + 2 * (Fintype.card V * (Fintype.card V - 1)) := by
        rw [sum_add_distrib, sum_degrees_eq_twice_card_edges, sum_const, card_univ,
          smul_eq_mul]
        ring

/-- **Combinatorial edge bound.** If two distinct vertices have at most two common neighbours,
then with `n` vertices and `m` edges: `2 m² ≤ m n + n² (n − 1)`. -/
theorem edge_bound_nat [DecidableEq V]
    (h2 : ∀ a b, a ≠ b → #{v | G.Adj a v ∧ G.Adj b v} ≤ 2) :
    2 * #G.edgeFinset ^ 2 ≤
      #G.edgeFinset * Fintype.card V + Fintype.card V ^ 2 * (Fintype.card V - 1) := by
  set m := #G.edgeFinset
  set n := Fintype.card V
  have hcs : (∑ v, G.degree v) ^ 2 ≤ n * ∑ v, G.degree v ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => G.degree v)
    simpa [card_univ] using this
  rw [sum_degrees_eq_twice_card_edges] at hcs
  have hsq := G.sum_degree_sq_le h2
  have h4 : 4 * m ^ 2 ≤ n * (2 * m + 2 * (n * (n - 1))) :=
    calc 4 * m ^ 2 = (2 * m) ^ 2 := by ring
      _ ≤ n * ∑ v, G.degree v ^ 2 := hcs
      _ ≤ n * (2 * m + 2 * (n * (n - 1))) := Nat.mul_le_mul_left _ hsq
  have : 2 * (2 * m ^ 2) ≤ 2 * (m * n + n ^ 2 * (n - 1)) := by
    calc 2 * (2 * m ^ 2) = 4 * m ^ 2 := by ring
      _ ≤ n * (2 * m + 2 * (n * (n - 1))) := h4
      _ = 2 * (m * n + n ^ 2 * (n - 1)) := by ring
  omega

/-- The same bound as an inequality of reals: `m ≤ n (1 + √(8n − 7)) / 4` (for `n ≥ 1`; for
`n = 0` there are no edges). -/
theorem edge_bound_real [DecidableEq V]
    (h2 : ∀ a b, a ≠ b → #{v | G.Adj a v ∧ G.Adj b v} ≤ 2) :
    (#G.edgeFinset : ℝ) ≤
      Fintype.card V * (1 + Real.sqrt (8 * Fintype.card V - 7)) / 4 := by
  have hnat := G.edge_bound_nat h2
  set m := #G.edgeFinset
  set n := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- no vertices, no edges
    have : m = 0 := by
      have : IsEmpty V := Fintype.card_eq_zero_iff.1 hn
      simp [m, edgeFinset_eq_empty.2 (Subsingleton.elim _ _)]
    simp [this, hn]
  have hR : 2 * (m : ℝ) ^ 2 ≤ m * n + n ^ 2 * (n - 1) := by
    have : ((2 * m ^ 2 : ℕ) : ℝ) ≤ ((m * n + n ^ 2 * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub hn] at this
    linarith
  -- (4m − n)² ≤ n² (8n − 7)
  have hsq : (4 * (m : ℝ) - n) ^ 2 ≤ (n * Real.sqrt (8 * n - 7)) ^ 2 := by
    have h8 : (0 : ℝ) ≤ 8 * n - 7 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [mul_pow, Real.sq_sqrt h8]
    nlinarith
  have hpos : 0 ≤ (n : ℝ) * Real.sqrt (8 * n - 7) := by positivity
  have := abs_le_of_sq_le_sq' hsq hpos
  linarith [this.2]

end SimpleGraph

namespace HN.Relaxed

open HN

/-- Two distinct points of the plane have at most two common points at distance 1. -/
theorem common_unit_le_two (S : Finset Plane) {a b : Plane} (hab : a ≠ b) :
    #{x ∈ S | dist a x = 1 ∧ dist b x = 1} ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 h
  simp only [mem_filter] at hx hy hz
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (r₁ := 1) (r₂ := 1)
      hd hab hxy
      (by rw [dist_comm]; exact hx.2.1) (by rw [dist_comm]; exact hy.2.1)
      (by rw [dist_comm]; exact hz.2.1) (by rw [dist_comm]; exact hx.2.2)
      (by rw [dist_comm]; exact hy.2.2) (by rw [dist_comm]; exact hz.2.2) with h | h
  · exact hxz h.symm
  · exact hyz h.symm

/-- The unit-distance graph on a finite set `X` of points of the plane. -/
def unitGraph (X : Finset Plane) : SimpleGraph X where
  Adj x y := dist (x : Plane) y = 1
  symm := ⟨fun x y (h : dist (x : Plane) y = 1) => by
    show dist (y : Plane) x = 1
    rw [dist_comm]; exact h⟩
  loopless := ⟨fun x (h : dist (x : Plane) x = 1) => by simp at h⟩

noncomputable instance (X : Finset Plane) : DecidableRel (unitGraph X).Adj :=
  Classical.decRel _

lemma unitGraph_common (X : Finset Plane) (a b : X) (hab : a ≠ b) :
    #{v | (unitGraph X).Adj a v ∧ (unitGraph X).Adj b v} ≤ 2 := by
  have hab' : (a : Plane) ≠ b := fun h => hab (Subtype.ext h)
  calc #{v | (unitGraph X).Adj a v ∧ (unitGraph X).Adj b v}
      = #(({v | (unitGraph X).Adj a v ∧ (unitGraph X).Adj b v} : Finset X).map
          (Function.Embedding.subtype _)) := (card_map _).symm
    _ ≤ #{x ∈ X | dist (a : Plane) x = 1 ∧ dist (b : Plane) x = 1} := by
        apply card_le_card
        intro x hx
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
          at hx
        obtain ⟨v, hv, rfl⟩ := hx
        exact mem_filter.2 ⟨v.2, hv⟩
    _ ≤ 2 := common_unit_le_two X hab'

/-- The number of unordered pairs `{x, y} ⊆ X` with `dist x y = 1`, as the number of edges of
`unitGraph X`. -/
noncomputable def unitPairs (X : Finset Plane) : ℕ := #(unitGraph X).edgeFinset

/-- **Edge bound for unit-distance graphs**, integer form: `2 m² ≤ m n + n² (n − 1)`. -/
theorem unit_pairs_le_nat (X : Finset Plane) :
    2 * unitPairs X ^ 2 ≤ unitPairs X * #X + #X ^ 2 * (#X - 1) := by
  have := (unitGraph X).edge_bound_nat (unitGraph_common X)
  simpa [unitPairs, Fintype.card_coe] using this

/-- **Edge bound for unit-distance graphs**: `m ≤ M(n) = n (1 + √(8n − 7)) / 4`. -/
theorem unit_pairs_le (X : Finset Plane) :
    (unitPairs X : ℝ) ≤ #X * (1 + Real.sqrt (8 * #X - 7)) / 4 := by
  have := (unitGraph X).edge_bound_real (unitGraph_common X)
  simpa [unitPairs, Fintype.card_coe] using this

end HN.Relaxed
