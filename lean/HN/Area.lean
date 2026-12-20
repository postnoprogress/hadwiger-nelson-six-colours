/-
# Area: the open tile has at least the fan area

`region_area`: if the fan triangles of `P` are positively oriented and pairwise separated
(`fanOK`), the open tile `region P` has Lebesgue measure at least `area2 P / 2`.

The open triangle `openTri a b c` (strictly left of all three edges) lies in the interior of the
hull of `a, b, c`, and its measure is `orient a b c / 2`: it is the preimage of the standard
open triangle under an affine map with linear part of determinant `1 / orient a b c`.
-/
import HN.Geometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set

namespace HN

/-- The standard open triangle in `Fin 2 → ℝ`. -/
def stdTri : Set (Fin 2 → ℝ) := {y | 0 < y 0 ∧ 0 < y 1 ∧ y 0 + y 1 < 1}

lemma isOpen_stdTri : IsOpen stdTri := by
  have h0 : Continuous fun y : Fin 2 → ℝ => y 0 := continuous_apply 0
  have h1 : Continuous fun y : Fin 2 → ℝ => y 1 := continuous_apply 1
  rw [show stdTri = {y | 0 < y 0} ∩ ({y | 0 < y 1} ∩ {y | y 0 + y 1 < 1}) by ext; simp [stdTri]]
  exact (isOpen_lt continuous_const h0).inter ((isOpen_lt continuous_const h1).inter
    (isOpen_lt (h0.add h1) continuous_const))

lemma volume_stdTri : volume stdTri = ENNReal.ofReal (1 / 2) := by
  have hR : MeasurableSet (regionBetween (fun _ => (0 : ℝ)) (fun s => 1 - s) (Ioo 0 1)) :=
    measurableSet_regionBetween measurable_const (measurable_const.sub measurable_id)
      measurableSet_Ioo
  have heq : stdTri = (MeasurableEquiv.finTwoArrow) ⁻¹'
      regionBetween (fun _ => (0 : ℝ)) (fun s => 1 - s) (Ioo 0 1) := by
    ext y
    simp only [stdTri, regionBetween, mem_setOf_eq, mem_preimage, MeasurableEquiv.finTwoArrow_apply,
      mem_Ioo]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, by linarith⟩, h1, by linarith⟩
    · rintro ⟨⟨h0, -⟩, h1, h2⟩; exact ⟨h0, h1, by linarith⟩
  rw [heq, (volume_preserving_finTwoArrow ℝ).measure_preimage hR.nullMeasurableSet,
    Measure.volume_eq_prod, volume_regionBetween_eq_integral (f := fun _ => (0 : ℝ)) (g := fun s => 1 - s)
      ((continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (((continuous_const.sub continuous_id).integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo (fun x hx => by linarith [hx.2])]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [Pi.sub_apply, sub_zero]
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id]
  norm_num

/-- `orient a b z` over the reals. -/
noncomputable def orientR (a b : Pt) (z : Plane) : ℝ :=
  ((b.x : ℝ) - a.x) * (z 1 - a.y) - ((b.y : ℝ) - a.y) * (z 0 - a.x)

lemma continuous_orientR (a b : Pt) : Continuous (orientR a b) := by
  unfold orientR
  have h0 : Continuous fun x : Plane => x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : Plane => x 1 := PiLp.continuous_apply 2 _ 1
  fun_prop

lemma orientR_sum (a b c : Pt) (z : Plane) :
    orientR a b z + orientR b c z + orientR c a z = ((orient a b c : ℚ) : ℝ) := by
  simp only [orientR, orient, Rat.cast_sub, Rat.cast_mul]; ring

/-- The open triangle: strictly left of the three edges. -/
def openTri (a b c : Pt) : Set Plane :=
  {z | 0 < orientR a b z ∧ 0 < orientR b c z ∧ 0 < orientR c a z}

lemma isOpen_openTri (a b c : Pt) : IsOpen (openTri a b c) := by
  rw [show openTri a b c = {z | 0 < orientR a b z} ∩ ({z | 0 < orientR b c z} ∩
    {z | 0 < orientR c a z}) by ext; simp [openTri]]
  exact (isOpen_lt continuous_const (continuous_orientR a b)).inter
    ((isOpen_lt continuous_const (continuous_orientR b c)).inter
    (isOpen_lt continuous_const (continuous_orientR c a)))

lemma openTri_subset_hull {a b c : Pt} (hD : 0 < orient a b c) : openTri a b c ⊆ hull [a, b, c] := by
  rintro z ⟨h1, h2, h3⟩
  set D : ℝ := ((orient a b c : ℚ) : ℝ) with hDdef
  have hD' : 0 < D := by rw [hDdef]; exact_mod_cast hD
  have hs := orientR_sum a b c z
  have k0 : orientR b c z * a.x + orientR c a z * b.x + orientR a b z * c.x = D * z 0 := by
    simp only [hDdef, orientR, orient, Rat.cast_sub, Rat.cast_mul]; ring
  have k1 : orientR b c z * a.y + orientR c a z * b.y + orientR a b z * c.y = D * z 1 := by
    simp only [hDdef, orientR, orient, Rat.cast_sub, Rat.cast_mul]; ring
  have hz : z = (orientR b c z / D) • a.toPlane + (orientR c a z / D) • b.toPlane +
      (orientR a b z / D) • c.toPlane := by
    ext i; fin_cases i
    · simp; field_simp; linarith
    · simp; field_simp; linarith
  rw [hz]
  have hmem : ∀ p ∈ [a, b, c], p.toPlane ∈ hull [a, b, c] := fun p hp =>
    subset_convexHull ℝ _ ⟨p, hp, rfl⟩
  have conv := convex_convexHull ℝ (cornerSet [a, b, c])
  have key := conv.sum_mem (t := (Finset.univ : Finset (Fin 3)))
    (w := ![orientR b c z / D, orientR c a z / D, orientR a b z / D])
    (z := ![a.toPlane, b.toPlane, c.toPlane])
    (fun i _ => by
      fin_cases i
      · exact (div_pos h2 hD').le
      · exact (div_pos h3 hD').le
      · exact (div_pos h1 hD').le)
    (by simp only [Fin.sum_univ_three]; simp; field_simp; linarith)
    (fun i _ => by
      fin_cases i
      · exact hmem a (by simp)
      · exact hmem b (by simp)
      · exact hmem c (by simp))
  simpa [Fin.sum_univ_three, hull] using key

lemma volume_openTri {a b c : Pt} (hD : 0 < orient a b c) :
    volume (openTri a b c) = ENNReal.ofReal (((orient a b c : ℚ) : ℝ) / 2) := by
  set D : ℝ := ((orient a b c : ℚ) : ℝ) with hDdef
  have hD' : 0 < D := by rw [hDdef]; exact_mod_cast hD
  set A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![-((a.y : ℝ) - c.y) / D, ((a.x : ℝ) - c.x) / D; -((b.y : ℝ) - a.y) / D, ((b.x : ℝ) - a.x) / D]
  set w : Fin 2 → ℝ := ![(((a.y : ℝ) - c.y) * c.x - ((a.x : ℝ) - c.x) * c.y) / D,
    (((b.y : ℝ) - a.y) * a.x - ((b.x : ℝ) - a.x) * a.y) / D]
  have e0 : ∀ z : Plane, (Matrix.toLin' A (WithLp.ofLp z) + w) 0 = orientR c a z / D := by
    intro z
    simp [A, w, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, orientR]
    field_simp; ring
  have e1 : ∀ z : Plane, (Matrix.toLin' A (WithLp.ofLp z) + w) 1 = orientR a b z / D := by
    intro z
    simp [A, w, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two, orientR]
    field_simp; ring
  have hset : openTri a b c =
      WithLp.ofLp ⁻¹' (Matrix.toLin' A ⁻¹' ((fun y => y + w) ⁻¹' stdTri)) := by
    ext z
    simp only [mem_preimage, stdTri, mem_setOf_eq, e0, e1, openTri]
    have hs := orientR_sum a b c z
    rw [← hDdef] at hs
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨div_pos h3 hD', div_pos h1 hD', ?_⟩
      rw [← add_div, div_lt_one hD']; linarith
    · rintro ⟨h1, h2, h3⟩
      rw [← add_div, div_lt_one hD'] at h3
      have h1' := (div_pos_iff_of_pos_right hD').1 h1
      have h2' := (div_pos_iff_of_pos_right hD').1 h2
      exact ⟨h2', by linarith, h1'⟩
  have hdet : LinearMap.det (Matrix.toLin' A) = 1 / D := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two_of]
    field_simp
    simp only [hDdef, orient, Rat.cast_sub, Rat.cast_mul]; ring
  have hmeas : MeasurableSet (Matrix.toLin' A ⁻¹' ((fun y => y + w) ⁻¹' stdTri)) :=
    ((isOpen_stdTri.preimage (continuous_id.add continuous_const)).preimage
      (LinearMap.continuous_of_finiteDimensional _)).measurableSet
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet,
    Measure.addHaar_preimage_linearMap _ (by rw [hdet]; positivity),
    measure_preimage_add_right, volume_stdTri, hdet, one_div, inv_inv, abs_of_pos hD',
    ← ENNReal.ofReal_mul hD'.le]
  ring_nf

lemma openTri_subset_region {a b c : Pt} (hD : 0 < orient a b c) :
    openTri a b c ⊆ region [a, b, c] :=
  interior_maximal (openTri_subset_hull hD) (isOpen_openTri a b c)

/-! ## The fan -/

lemma mem_fan {P : List Pt} {t : Pt × Pt × Pt} (ht : t ∈ fan P) :
    ∀ p ∈ triList t, p ∈ P := by
  match P, ht with
  | c :: rest, ht =>
    simp only [fan, List.mem_map] at ht
    obtain ⟨e, he, rfl⟩ := ht
    have h1 := List.of_mem_zip he
    intro p hp
    simp only [triList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h1.1
    · exact List.mem_cons_of_mem _ (List.mem_of_mem_tail h1.2)

/-- Measure of a finite union of pairwise disjoint measurable sets indexed by a list. -/
lemma measure_biUnion_list {α : Type*} (l : List α) (f : α → Set Plane)
    (hm : ∀ a ∈ l, MeasurableSet (f a)) (hd : l.Pairwise fun a b => Disjoint (f a) (f b)) :
    volume (⋃ a ∈ l, f a) = (l.map fun a => volume (f a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, iUnion_iUnion_eq_or_left, List.map_cons, List.sum_cons]
    rw [List.pairwise_cons] at hd
    have hmU : MeasurableSet (⋃ x ∈ l, f x) := by
      simpa using Set.Finite.measurableSet_biUnion l.finite_toSet
        (fun b hb => hm b (List.mem_cons_of_mem _ hb))
    rw [measure_union _ hmU,
      ih (fun b hb => hm b (List.mem_cons_of_mem _ hb)) hd.2]
    rw [Set.disjoint_iUnion₂_right]
    exact fun b hb => hd.1 b hb

lemma sum_ofReal_list {α : Type*} (l : List α) (r : α → ℝ) (hr : ∀ a ∈ l, 0 ≤ r a) :
    (l.map fun a => ENNReal.ofReal (r a)).sum = ENNReal.ofReal (l.map r).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun b hb => hr b (List.mem_cons_of_mem _ hb), ENNReal.ofReal_add (hr a List.mem_cons_self)
      (List.sum_nonneg fun x hx => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx; exact hr b (List.mem_cons_of_mem _ hb))]

/-- **Area.** The open tile has measure at least the fan sum. -/
lemma region_area {P : List Pt} (h : fanOK P = true) :
    ENNReal.ofReal (((area2 P : ℚ) : ℝ) / 2) ≤ volume (region P) := by
  simp only [fanOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hpos, hpw⟩ := h
  let T : Pt × Pt × Pt → Set Plane := fun t => openTri t.1 t.2.1 t.2.2
  have hsub : (⋃ t ∈ fan P, T t) ⊆ region P := by
    refine Set.iUnion₂_subset fun t ht => ?_
    exact (openTri_subset_region (hpos t ht)).trans (region_mono (mem_fan ht))
  have hdisj : (fan P).Pairwise fun s t => Disjoint (T s) (T t) := by
    refine hpw.imp_of_mem fun {s t} hs ht hst => ?_
    exact (disjointB_disjoint hst).mono (openTri_subset_region (hpos s hs))
      (openTri_subset_region (hpos t ht))
  have hvol := measure_biUnion_list (fan P) T
    (fun t _ => (isOpen_openTri _ _ _).measurableSet) hdisj
  calc ENNReal.ofReal (((area2 P : ℚ) : ℝ) / 2)
      = ((fan P).map fun t => ENNReal.ofReal (((orient t.1 t.2.1 t.2.2 : ℚ) : ℝ) / 2)).sum := by
        rw [sum_ofReal_list _ _ fun t ht => by
          have := hpos t ht
          have : (0 : ℝ) < ((orient t.1 t.2.1 t.2.2 : ℚ) : ℝ) := by exact_mod_cast this
          positivity]
        congr 1
        simp only [area2, Rat.cast_list_sum, List.map_map, Function.comp_def]
        generalize fan P = l
        induction l with
        | nil => simp
        | cons x l ih => simp only [List.map_cons, List.sum_cons, add_div, ih]
    _ = ((fan P).map fun t => volume (T t)).sum := by
        congr 1
        refine List.map_congr_left fun t ht => ?_
        exact (volume_openTri (hpos t ht)).symm
    _ = volume (⋃ t ∈ fan P, T t) := hvol.symm
    _ ≤ volume (region P) := measure_mono hsub

end HN
