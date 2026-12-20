/-
# Geometry of the tiles: what the checks mean in the plane

The open tile of a list of corners `P` is `region P = interior (convexHull (corners))`.
This file proves what the corner-wise checks of `HN/Certificate.lean` say about such regions:
* `region_disjoint`: a separating direction makes two regions disjoint;
* `farBy_dist`: a direction with gap `g`, `|u|² ≤ g²`, puts the hulls at distance `≥ 1`;
* `hull_dist_le`: corner-wise squared distances `≤ 1` bound all distances in the hull by 1;
* `push_out`, `push_in`: points of an *open* tile are never at distance exactly 1 from a point
  of a set of diameter `≤ 1` containing both, or of a set at distance `≥ 1`;
* `pairOK_good`: the pair check gives disjointness and, for one colour, no distance 1;
* `mem_region_add`: translating the corners translates the region.
-/
import HN.Statement
import HN.Certificate
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Affine.Convex

open Set Metric
open scoped Pointwise

namespace HN

/-- A rational point as a point of the plane. -/
noncomputable def Pt.toPlane (p : Pt) : Plane := !₂[(p.x : ℝ), (p.y : ℝ)]

@[simp] lemma Pt.toPlane_zero (p : Pt) : p.toPlane 0 = p.x := by simp [Pt.toPlane]
@[simp] lemma Pt.toPlane_one (p : Pt) : p.toPlane 1 = p.y := by simp [Pt.toPlane]

lemma Pt.toPlane_add (p q : Pt) : (p.add q).toPlane = p.toPlane + q.toPlane := by
  ext i; fin_cases i <;> simp [Pt.add]

/-- The corners of a tile as a set of points of the plane. -/
def cornerSet (P : List Pt) : Set Plane := Pt.toPlane '' {p | p ∈ P}

/-- The open tile of a list of corners: the interior of their convex hull. -/
def region (P : List Pt) : Set Plane := interior (convexHull ℝ (cornerSet P))

/-- The convex hull of the corners. -/
def hull (P : List Pt) : Set Plane := convexHull ℝ (cornerSet P)

lemma region_subset_hull (P : List Pt) : region P ⊆ hull P := interior_subset

lemma isOpen_region (P : List Pt) : IsOpen (region P) := isOpen_interior

lemma hull_mono {P Q : List Pt} (h : ∀ p ∈ P, p ∈ Q) : hull P ⊆ hull Q :=
  convexHull_mono (image_mono fun p hp => h p hp)

lemma region_mono {P Q : List Pt} (h : ∀ p ∈ P, p ∈ Q) : region P ⊆ region Q :=
  interior_mono (hull_mono h)

/-! ## Linear forms -/

/-- The linear form `⟪u, z⟫` on the plane. -/
noncomputable def linR (u : Pt) (z : Plane) : ℝ := (u.x : ℝ) * z 0 + (u.y : ℝ) * z 1

lemma linR_toPlane (u p : Pt) : linR u p.toPlane = ((lin u p : ℚ) : ℝ) := by
  simp [linR, lin]

lemma isLinearMap_linR (u : Pt) : IsLinearMap ℝ (linR u) :=
  ⟨fun x y => by simp [linR]; ring, fun c x => by simp [linR]; ring⟩

lemma linR_add_smul (u : Pt) (z : Plane) (t : ℝ) :
    linR u (z + t • u.toPlane) = linR u z + t * ((norm2 u : ℚ) : ℝ) := by
  simp [linR, norm2]; ring

lemma hull_linR_le {P : List Pt} {u : Pt} {M : ℝ} (h : ∀ p ∈ P, ((lin u p : ℚ) : ℝ) ≤ M) :
    ∀ z ∈ hull P, linR u z ≤ M := by
  intro z hz
  have hsub : hull P ⊆ {w | linR u w ≤ M} :=
    convexHull_min (by rintro _ ⟨p, hp, rfl⟩; simpa [linR_toPlane] using h p hp)
      (convex_halfSpace_le (isLinearMap_linR u) M)
  exact hsub hz

lemma hull_le_linR {P : List Pt} {u : Pt} {M : ℝ} (h : ∀ p ∈ P, M ≤ ((lin u p : ℚ) : ℝ)) :
    ∀ z ∈ hull P, M ≤ linR u z := by
  intro z hz
  have hsub : hull P ⊆ {w | M ≤ linR u w} :=
    convexHull_min (by rintro _ ⟨p, hp, rfl⟩; simpa [linR_toPlane] using h p hp)
      (convex_halfSpace_ge (isLinearMap_linR u) M)
  exact hsub hz

/-- A corner-wise gap along `u` holds on the hulls. -/
lemma hull_gap {P Q : List Pt} {u : Pt} {g : ℝ}
    (h : ∀ p ∈ P, ∀ q ∈ Q, g ≤ ((lin u q : ℚ) : ℝ) - ((lin u p : ℚ) : ℝ)) :
    ∀ z ∈ hull P, ∀ w ∈ hull Q, g ≤ linR u w - linR u z := by
  intro z hz w hw
  have h1 : ∀ q ∈ Q, linR u z + g ≤ ((lin u q : ℚ) : ℝ) := fun q hq => by
    have := hull_linR_le (M := ((lin u q : ℚ) : ℝ) - g) (fun p hp => by linarith [h p hp q hq]) z hz
    linarith
  linarith [hull_le_linR h1 w hw]

/-! ## Distances -/

lemma dist_sq_eq (z w : Plane) : dist z w ^ 2 = (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma dist_toPlane_le {p q : Pt} (h : dist2 p q ≤ 1) : dist p.toPlane q.toPlane ≤ 1 := by
  have h' : ((dist2 p q : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h
  simp only [dist2, Rat.cast_add, Rat.cast_mul, Rat.cast_sub] at h'
  have h2 : dist p.toPlane q.toPlane ^ 2 ≤ 1 := by
    rw [dist_sq_eq]; simp only [Pt.toPlane_zero, Pt.toPlane_one]; nlinarith
  nlinarith [dist_nonneg (x := p.toPlane) (y := q.toPlane)]

/-- Corner-wise squared distances `≤ 1` bound every distance in the hull by 1. -/
lemma hull_dist_le {P : List Pt} (h : diamOK P = true) :
    ∀ z ∈ hull P, ∀ w ∈ hull P, dist z w ≤ 1 := by
  simp only [diamOK, List.all_eq_true, decide_eq_true_eq] at h
  have hb : Bornology.IsBounded (cornerSet P) := (P.finite_toSet.image _).isBounded
  have hd : Metric.diam (cornerSet P) ≤ 1 :=
    Metric.diam_le_of_forall_dist_le zero_le_one (by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; exact dist_toPlane_le (h p hp q hq))
  intro z hz w hw
  have := Metric.dist_le_diam_of_mem (isBounded_convexHull.2 hb) hz hw
  rw [convexHull_diam] at this
  linarith

/-- A point of an open set inside a set of diameter `≤ 1` is never at distance exactly 1
from a point of that set. -/
lemma push_out {O S : Set Plane} (hO : IsOpen O) (hOS : O ⊆ S)
    (hS : ∀ z ∈ S, ∀ w ∈ S, dist z w ≤ 1) {x y : Plane} (hx : x ∈ O) (hy : y ∈ S) :
    dist x y ≠ 1 := by
  intro hxy
  obtain ⟨ε, εpos, hε⟩ := Metric.isOpen_iff.1 hO x hx
  have hx' : x + (ε / 2) • (x - y) ∈ O := by
    apply hε
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, hxy,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have h1 : dist (x + (ε / 2) • (x - y)) y = 1 + ε / 2 := by
    rw [dist_eq_norm, show x + (ε / 2) • (x - y) - y = (1 + ε / 2) • (x - y) by module,
      norm_smul, ← dist_eq_norm, hxy, Real.norm_eq_abs, abs_of_pos (by linarith), mul_one]
  have := hS _ (hOS hx') y hy
  linarith

/-- A point of an open set inside `S₁` is never at distance exactly 1 from a point of `S₂`
when all distances between `S₁` and `S₂` are `≥ 1`. -/
lemma push_in {O S₁ S₂ : Set Plane} (hO : IsOpen O) (hOS : O ⊆ S₁)
    (hS : ∀ z ∈ S₁, ∀ w ∈ S₂, 1 ≤ dist z w) {x y : Plane} (hx : x ∈ O) (hy : y ∈ S₂) :
    dist x y ≠ 1 := by
  intro hxy
  obtain ⟨ε, εpos, hε⟩ := Metric.isOpen_iff.1 hO x hx
  set t := min (ε / 2) (1 / 2) with ht
  have t0 : 0 < t := lt_min (by linarith) (by norm_num)
  have t1 : t ≤ 1 / 2 := min_le_right _ _
  have t2 : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx' : x + t • (y - x) ∈ O := by
    apply hε
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, ← dist_eq_norm, dist_comm,
      hxy, Real.norm_eq_abs, abs_of_pos t0, mul_one]
    exact t2
  have h1 : dist (x + t • (y - x)) y = 1 - t := by
    rw [dist_eq_norm, show x + t • (y - x) - y = (1 - t) • (x - y) by module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← dist_eq_norm, hxy, mul_one]
  have := hS _ (hOS hx') y hy
  linarith

/-! ## Separation and distance from a direction -/

/-- A separating direction makes the regions disjoint. -/
lemma region_disjoint {P Q : List Pt} {u : Pt} (hu : 0 < norm2 u)
    (h : ∀ p ∈ P, ∀ q ∈ Q, lin u p ≤ lin u q) : Disjoint (region P) (region Q) := by
  rw [Set.disjoint_left]
  intro z hzP hzQ
  have hgap := hull_gap (P := P) (Q := Q) (u := u) (g := 0) (fun p hp q hq => by
    have h0 : ((lin u p : ℚ) : ℝ) ≤ lin u q := by exact_mod_cast h p hp q hq
    linarith)
  have hu' : (0 : ℝ) < ((norm2 u : ℚ) : ℝ) := by exact_mod_cast hu
  obtain ⟨ε1, ε1pos, h1⟩ := Metric.isOpen_iff.1 (isOpen_region P) z hzP
  obtain ⟨ε2, ε2pos, h2⟩ := Metric.isOpen_iff.1 (isOpen_region Q) z hzQ
  set ε := min ε1 ε2
  have εpos : 0 < ε := lt_min ε1pos ε2pos
  set δ := ε / (2 * (‖u.toPlane‖ + 1))
  have hn : 0 ≤ ‖u.toPlane‖ := norm_nonneg _
  have δpos : 0 < δ := div_pos εpos (by positivity)
  have hδ : δ * ‖u.toPlane‖ < ε := by
    have : δ * (‖u.toPlane‖ + 1) = ε / 2 := by
      simp only [δ]; field_simp
    nlinarith
  have hA : z + δ • u.toPlane ∈ hull P := region_subset_hull P (h1 (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos δpos]
    exact lt_of_lt_of_le hδ (min_le_left _ _)))
  have hB : z + (-δ) • u.toPlane ∈ hull Q := region_subset_hull Q (h2 (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos δpos]
    exact lt_of_lt_of_le hδ (min_le_right _ _)))
  have := hgap _ hA _ hB
  rw [linR_add_smul, linR_add_smul] at this
  nlinarith

lemma sepBy_disjoint {u : Pt} {P Q : List Pt} (h : sepBy u P Q = true) :
    Disjoint (region P) (region Q) := by
  simp only [sepBy, sepWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hu, hQ, hP⟩ := h
  exact region_disjoint hu fun p hp q hq => (hP p hp).trans (hQ q hq)

lemma disjointB_disjoint {P Q : List Pt} (h : disjointB P Q = true) :
    Disjoint (region P) (region Q) := by
  simp only [disjointB, List.any_eq_true] at h
  obtain ⟨u, -, hu⟩ := h
  exact sepBy_disjoint hu

/-- A corner-wise gap `g > 0` along `u` with `|u|² ≤ g²` puts the hulls at distance `≥ 1`. -/
lemma gap_dist {P Q : List Pt} {u : Pt} {g : ℝ} (hg : 0 < g) (hug : ((norm2 u : ℚ) : ℝ) ≤ g * g)
    (h : ∀ p ∈ P, ∀ q ∈ Q, g ≤ ((lin u q : ℚ) : ℝ) - ((lin u p : ℚ) : ℝ)) :
    ∀ z ∈ hull P, ∀ w ∈ hull Q, 1 ≤ dist z w := by
  intro z hz w hw
  have hL := hull_gap h z hz w hw
  have hD := dist_sq_eq z w
  simp only [linR, norm2, Rat.cast_add, Rat.cast_mul] at hL hug
  set D := dist z w
  have hD0 : 0 ≤ D := dist_nonneg
  -- Cauchy–Schwarz in coordinates
  have cs : ((u.x : ℝ) * (w 0 - z 0) + (u.y : ℝ) * (w 1 - z 1)) ^ 2 ≤
      ((u.x : ℝ) * u.x + (u.y : ℝ) * u.y) * ((z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2) := by
    nlinarith [sq_nonneg ((u.x : ℝ) * (w 1 - z 1) - (u.y : ℝ) * (w 0 - z 0))]
  have hL' : g ≤ (u.x : ℝ) * (w 0 - z 0) + (u.y : ℝ) * (w 1 - z 1) := by linarith
  have hsq : g * g ≤ ((u.x : ℝ) * (w 0 - z 0) + (u.y : ℝ) * (w 1 - z 1)) ^ 2 := by nlinarith
  by_contra hlt
  push Not at hlt
  have hD1 : D ^ 2 < 1 := by nlinarith
  rw [hD] at hD1
  have hS0 : 0 ≤ (z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2 := by positivity
  have h1 := le_trans hsq cs
  have h2 := mul_le_mul_of_nonneg_right hug hS0
  have h3 : g * g * ((z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2) < g * g := by
    have := mul_pos hg hg
    nlinarith
  linarith

lemma farBy_dist {u : Pt} {P Q : List Pt} (h : farBy u P Q = true) :
    ∀ z ∈ hull P, ∀ w ∈ hull Q, 1 ≤ dist z w := by
  unfold farBy at h
  generalize maxLin u P = M at h
  generalize minLin u Q - M = g at h
  simp only [farWith, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hg, hug⟩, hQ⟩, hP⟩ := h
  refine gap_dist (g := ((g : ℚ) : ℝ)) (by exact_mod_cast hg) (by exact_mod_cast hug)
    fun p hp q hq => ?_
  have h1 := hP p hp
  have h2 := hQ q hq
  have : ((g : ℚ) : ℝ) ≤ ((lin u q - lin u p : ℚ) : ℝ) := by
    exact_mod_cast (show g ≤ lin u q - lin u p by linarith)
  simpa using this

lemma farB_dist {P Q : List Pt} (h : farB P Q = true) :
    ∀ z ∈ hull P, ∀ w ∈ hull Q, 1 ≤ dist z w := by
  simp only [farB, List.any_eq_true] at h
  obtain ⟨u, -, hu⟩ := h
  exact farBy_dist hu

/-! ## The pair check -/

/-- What the pair check guarantees: disjoint open tiles, and for one colour no two points at
distance exactly 1. -/
def PairGood (same : Prop) (P Q : List Pt) : Prop :=
  Disjoint (region P) (region Q) ∧ (same → ∀ x ∈ region P, ∀ y ∈ region Q, dist x y ≠ 1)

lemma pairOK_good {ci cj : ℕ} {P Q : List Pt} (h : pairOK ci P cj Q = true) :
    PairGood (ci = cj) P Q := by
  simp only [pairOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hd, hr⟩ := h
  refine ⟨disjointB_disjoint hd, fun hc x hx y hy => ?_⟩
  rcases hr with (hne | hsiam) | hfar
  · exact absurd hc hne
  · have hS := hull_dist_le hsiam
    exact push_out (isOpen_region P)
      ((region_subset_hull P).trans (hull_mono fun p hp => List.mem_append_left _ hp)) hS hx
      (hull_mono (fun q hq => List.mem_append_right _ hq) (region_subset_hull Q hy))
  · exact push_in (isOpen_region P) (region_subset_hull P) (farB_dist hfar) hx
      (region_subset_hull Q hy)

/-- R1: inside one open tile with corner-wise squared diameter `≤ 1`, no distance 1. -/
lemma region_avoids {P : List Pt} (h : diamOK P = true) :
    ∀ x ∈ region P, ∀ y ∈ region P, dist x y ≠ 1 := fun _ hx _ hy =>
  push_out (isOpen_region P) (region_subset_hull P) (hull_dist_le h) hx (region_subset_hull P hy)

/-! ## Translation -/

lemma cornerSet_add (Q : List Pt) (v : Pt) :
    cornerSet (Q.map fun q => q.add v) = v.toPlane +ᵥ cornerSet Q := by
  ext x
  simp only [cornerSet, mem_image, List.mem_map, mem_setOf_eq, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q.toPlane, ⟨q, hq, rfl⟩, by rw [Pt.toPlane_add, add_comm]⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q.add v, ⟨q, hq, rfl⟩, by rw [Pt.toPlane_add, add_comm]⟩

lemma region_add (Q : List Pt) (v : Pt) :
    region (Q.map fun q => q.add v) = v.toPlane +ᵥ region Q := by
  rw [region, region, cornerSet_add, convexHull_vadd, interior_vadd]

lemma mem_region_add {Q : List Pt} {v : Pt} {x : Plane} :
    x ∈ region (Q.map fun q => q.add v) ↔ x - v.toPlane ∈ region Q := by
  rw [region_add, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

end HN
