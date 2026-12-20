/-
# Soundness of the checker: a certificate that passes gives a partial colouring

`check_sound : c.check k = true → PartialColouring k c.uncolouredFraction`.

The witness is explicit: colour class `i` is the union of the *open* tiles of colour `i` and of
their lattice translates (`Certificate.colourClass`). Open tiles matter: the checker allows
equality (squared diameter `= 1`, squared distance `= 1`), and two closed tiles at distance
exactly `1` would contain a pair of points at distance `1`; the interiors never do (move a
point a little inside its tile). Boundaries have area zero, so nothing is lost.

The proof is complete (no `sorry`): periodicity (S3) by re-indexing the union; no distance 1
(S4) from `placed_good` in `HN/Reach.lean` and the lemmas of `HN/Geometry.lean`; the measure
bound (S5) from the fan areas (`HN/Area.lean`), the disjointness of the placed tiles, and the
fundamental domain `ZSpan.fundamentalDomain` (Mathlib), whose volume is `|det|`.
-/
import HN.Reach
import HN.Area

open MeasureTheory
open scoped Pointwise

namespace HN

/-- The open region of a tile. -/
def Tile.openRegion (t : Tile) : Set Plane := region t.corners

namespace Certificate

/-- The translation vector `m a + n b` as a point of the plane. -/
noncomputable def vecR (c : Certificate) (m n : ℤ) : Plane :=
  (m : ℝ) • c.a.toPlane + (n : ℝ) • c.b.toPlane

/-- Colour class `i` of the certificate: the open tiles of colour `i` and all their translates
by `m a + n b`. -/
def colourClass (c : Certificate) (i : ℕ) : Set Plane :=
  ⋃ t ∈ {t | t ∈ c.tiles ∧ t.colour = i}, ⋃ m : ℤ, ⋃ n : ℤ,
    (fun x => x - c.vecR m n) ⁻¹' t.openRegion

lemma det_ne_zero_of_check {k : ℕ} {c : Certificate} (h : c.check k = true) : c.det ≠ 0 :=
  (check_facts h).det

lemma claim_eq_of_check {k : ℕ} {c : Certificate} (h : c.check k = true) :
    c.uncolouredFraction = c.claim :=
  (check_facts h).claim

lemma vec_toPlane (c : Certificate) (m n : ℤ) : (c.vec m n).toPlane = c.vecR m n := by
  ext i; fin_cases i <;> simp [vec, vecR]

lemma vecR_add (c : Certificate) (m n p q : ℤ) :
    c.vecR m n + c.vecR p q = c.vecR (m + p) (n + q) := by
  simp only [vecR]; push_cast; module

/-- The period vectors are linearly independent when `det ≠ 0`. -/
lemma linearIndependent_of_det_ne_zero {c : Certificate} (h : c.det ≠ 0) :
    LinearIndependent ℝ ![c.a.toPlane, c.b.toPlane] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrArg (fun v : Plane => v 0) hst
  have h1 := congrArg (fun v : Plane => v 1) hst
  simp [Pt.toPlane] at h0 h1
  have hd : (c.det : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [det, Rat.cast_sub, Rat.cast_mul] at hd
  constructor
  · have : s * ((c.a.x : ℝ) * c.b.y - c.a.y * c.b.x) = 0 := by linear_combination (c.b.y : ℝ) * h0 - (c.b.x : ℝ) * h1
    rcases mul_eq_zero.1 this with hs | hs
    · exact hs
    · exact absurd hs hd
  · have : t * ((c.a.x : ℝ) * c.b.y - c.a.y * c.b.x) = 0 := by linear_combination (c.a.x : ℝ) * h1 - (c.a.y : ℝ) * h0
    rcases mul_eq_zero.1 this with ht | ht
    · exact ht
    · exact absurd ht hd

/-- The period lattice of the certificate as a basis of the plane. -/
noncomputable def latticeBasis (c : Certificate) (h : c.det ≠ 0) : Module.Basis (Fin 2) ℝ Plane :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_det_ne_zero h)
    (by simp)

lemma isOpen_openRegion (t : Tile) : IsOpen t.openRegion := isOpen_interior

/-- Colour classes are measurable (proved). -/
lemma colourClass_measurable (c : Certificate) (i : ℕ) : MeasurableSet (c.colourClass i) := by
  refine Set.Finite.measurableSet_biUnion ?_ fun t _ => ?_
  · exact c.tiles.finite_toSet.subset fun t ht => ht.1
  · refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun n => ?_
    exact ((isOpen_openRegion t).preimage (continuous_id.sub continuous_const)).measurableSet

/-- S3. Colour classes are invariant under the lattice: a lattice vector is `m a + n b` with
integers `m`, `n`; re-index the union. -/
lemma colourClass_periodic {k : ℕ} (c : Certificate) (h : c.check k = true) (i : ℕ) :
    ∀ v ∈ Submodule.span ℤ (Set.range (c.latticeBasis (det_ne_zero_of_check h))), ∀ x,
      x + v ∈ c.colourClass i ↔ x ∈ c.colourClass i := by
  intro v hv x
  rw [latticeBasis, coe_basisOfLinearIndependentOfCardEqFinrank,
    Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨f, rfl⟩ := hv
  have hv : ∑ j, f j • (![c.a.toPlane, c.b.toPlane] : Fin 2 → Plane) j = c.vecR (f 0) (f 1) := by
    simp [Fin.sum_univ_two, vecR, ← Int.cast_smul_eq_zsmul ℝ]
  rw [hv]
  simp only [colourClass, Set.mem_iUnion, Set.mem_preimage, exists_prop]
  constructor
  · rintro ⟨t, ht, m, n, hm⟩
    refine ⟨t, ht, m - f 0, n - f 1, ?_⟩
    have : x + c.vecR (f 0) (f 1) - c.vecR m n = x - c.vecR (m - f 0) (n - f 1) := by
      rw [show c.vecR m n = c.vecR (f 0) (f 1) + c.vecR (m - f 0) (n - f 1) by
        rw [vecR_add]; congr 1 <;> ring]
      abel
    rwa [this] at hm
  · rintro ⟨t, ht, m, n, hm⟩
    refine ⟨t, ht, m + f 0, n + f 1, ?_⟩
    have : x + c.vecR (f 0) (f 1) - c.vecR (m + f 0) (n + f 1) = x - c.vecR m n := by
      rw [← vecR_add]; abel
    rwa [this]

/-- S4. **Geometry.** A colour class of a certificate that passes avoids distance 1. -/
lemma colourClass_avoids {k : ℕ} (c : Certificate) (h : c.check k = true) (i : ℕ) :
    AvoidsUnitDistance (c.colourClass i) := by
  intro x hx y hy hxy
  simp only [colourClass, Set.mem_iUnion, Set.mem_preimage, exists_prop, Set.mem_setOf_eq]
    at hx hy
  obtain ⟨s, ⟨hs, hsc⟩, m1, n1, hx⟩ := hx
  obtain ⟨t, ⟨ht, htc⟩, m2, n2, hy⟩ := hy
  have hd : dist (x - c.vecR m1 n1) (y - c.vecR m1 n1) = 1 := by rw [dist_sub_right]; exact hxy
  by_cases heq : s = t ∧ m2 - m1 = 0 ∧ n2 - n1 = 0
  · obtain ⟨rfl, hm, hn⟩ := heq
    obtain rfl : m2 = m1 := by omega
    obtain rfl : n2 = n1 := by omega
    exact region_avoids (tile_facts ((check_facts h).tiles s hs)).diam _ hx _ hy hd
  · have hy' : y - c.vecR m1 n1 ∈
        region (t.corners.map fun q => q.add (c.vec (m2 - m1) (n2 - n1))) := by
      rw [mem_region_add, vec_toPlane]
      have : y - c.vecR m1 n1 - c.vecR (m2 - m1) (n2 - n1) = y - c.vecR m2 n2 := by
        rw [sub_sub, vecR_add]; simp
      rw [this]; exact hy
    exact (placed_good h hs ht _ _ heq).2 (by rw [hsc, htc]) _ hx _ hy' hd

/-- The placed tile `t + m a + n b`. -/
def placed (c : Certificate) (t : Tile) (m n : ℤ) : Set Plane :=
  (fun x => x - c.vecR m n) ⁻¹' region t.corners

lemma placed_eq_vadd (c : Certificate) (t : Tile) (m n : ℤ) :
    c.placed t m n = c.vecR m n +ᵥ region t.corners := by
  ext x
  rw [placed, Set.mem_preimage, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

lemma measurableSet_placed (c : Certificate) (t : Tile) (m n : ℤ) :
    MeasurableSet (c.placed t m n) :=
  ((isOpen_region _).preimage (continuous_id.sub continuous_const)).measurableSet

/-- Distinct placed tiles are disjoint. -/
lemma placed_disjoint {k : ℕ} {c : Certificate} (h : c.check k = true) {s t : Tile}
    (hs : s ∈ c.tiles) (ht : t ∈ c.tiles) {m1 n1 m2 n2 : ℤ}
    (hne : ¬ (s = t ∧ m1 = m2 ∧ n1 = n2)) :
    Disjoint (c.placed s m1 n1) (c.placed t m2 n2) := by
  rw [Set.disjoint_left]
  intro z hzs hzt
  have hne' : ¬ (s = t ∧ m2 - m1 = 0 ∧ n2 - n1 = 0) := fun ⟨h1, h2, h3⟩ =>
    hne ⟨h1, by omega, by omega⟩
  have hz' : z - c.vecR m1 n1 ∈
      region (t.corners.map fun q => q.add (c.vec (m2 - m1) (n2 - n1))) := by
    rw [mem_region_add, vec_toPlane]
    have : z - c.vecR m1 n1 - c.vecR (m2 - m1) (n2 - n1) = z - c.vecR m2 n2 := by
      rw [sub_sub, vecR_add]; simp
    rw [this]; exact hzt
  exact Set.disjoint_left.1 (placed_good h hs ht _ _ hne').1 hzs hz'

lemma vecR_mem_span (c : Certificate) (hdet : c.det ≠ 0) (m n : ℤ) :
    c.vecR m n ∈ Submodule.span ℤ (Set.range (c.latticeBasis hdet)) := by
  rw [latticeBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  have ha : c.a.toPlane ∈ Submodule.span ℤ (Set.range ![c.a.toPlane, c.b.toPlane]) :=
    Submodule.subset_span ⟨0, rfl⟩
  have hb : c.b.toPlane ∈ Submodule.span ℤ (Set.range ![c.a.toPlane, c.b.toPlane]) :=
    Submodule.subset_span ⟨1, rfl⟩
  have := Submodule.add_mem _ (Submodule.smul_mem _ m ha) (Submodule.smul_mem _ n hb)
  simpa [vecR, ← Int.cast_smul_eq_zsmul ℝ] using this

lemma exists_vecR (c : Certificate) (hdet : c.det ≠ 0) {v : Plane}
    (hv : v ∈ Submodule.span ℤ (Set.range (c.latticeBasis hdet))) : ∃ m n : ℤ, v = c.vecR m n := by
  rw [latticeBasis, coe_basisOfLinearIndependentOfCardEqFinrank,
    Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨f, rfl⟩ := hv
  exact ⟨f 0, f 1, by simp [Fin.sum_univ_two, vecR, ← Int.cast_smul_eq_zsmul ℝ]⟩

/-- The period cell has area `|det|`. -/
lemma volume_cell (c : Certificate) (hdet : c.det ≠ 0) :
    volume (ZSpan.fundamentalDomain (c.latticeBasis hdet)) = ENNReal.ofReal |((c.det : ℚ) : ℝ)| := by
  rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume),
    ← (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume, Measure.addHaar_parallelepiped,
    Module.Basis.det_apply, Matrix.det_fin_two]
  congr 2
  simp [Module.Basis.toMatrix_apply, latticeBasis, coe_basisOfLinearIndependentOfCardEqFinrank,
    det]
  ring

/-- Each tile's translates cover the cell with at least the tile's area. -/
lemma tile_cell_volume {k : ℕ} {c : Certificate} (h : c.check k = true) {t : Tile}
    (ht : t ∈ c.tiles) :
    ENNReal.ofReal (((area2 t.corners : ℚ) : ℝ) / 2) ≤
      volume (⋃ mn : ℤ × ℤ, ZSpan.fundamentalDomain (c.latticeBasis (det_ne_zero_of_check h)) ∩
        c.placed t mn.1 mn.2) := by
  set hdet := det_ne_zero_of_check h
  set b := c.latticeBasis hdet
  set F := ZSpan.fundamentalDomain b
  have hF := ZSpan.isAddFundamentalDomain b volume
  have : VAddInvariantMeasure (Submodule.span ℤ (Set.range b)) Plane volume :=
    inferInstanceAs <| VAddInvariantMeasure (Submodule.span ℤ (Set.range b)).toAddSubgroup Plane volume
  have hFm : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet b
  have hdisj : Pairwise (Function.onFun Disjoint fun mn : ℤ × ℤ => F ∩ c.placed t mn.1 mn.2) := by
    intro mn mn' hne
    refine ((placed_disjoint h ht ht (m1 := mn.1) (n1 := mn.2) (m2 := mn'.1) (n2 := mn'.2)
      fun ⟨_, h1, h2⟩ => hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right)
  rw [measure_iUnion hdisj fun mn => hFm.inter (measurableSet_placed _ _ _ _)]
  -- the surjection `ℤ² → lattice`
  let G := Submodule.span ℤ (Set.range b)
  let φ : ℤ × ℤ → G := fun mn => ⟨c.vecR mn.1 mn.2, vecR_mem_span c hdet mn.1 mn.2⟩
  have hφ : Function.Surjective φ := by
    rintro ⟨v, hv⟩
    obtain ⟨m, n, rfl⟩ := exists_vecR c hdet hv
    exact ⟨(m, n), rfl⟩
  have hfun : ∀ mn : ℤ × ℤ, volume (F ∩ c.placed t mn.1 mn.2) =
      volume ((φ mn +ᵥ region t.corners) ∩ F) := by
    intro mn
    rw [Set.inter_comm, placed_eq_vadd]
    congr 2
  calc ENNReal.ofReal (((area2 t.corners : ℚ) : ℝ) / 2)
      ≤ volume (region t.corners) :=
        region_area (tile_facts ((check_facts h).tiles t ht)).fan
    _ = ∑' g : G, volume ((g +ᵥ region t.corners) ∩ F) := hF.measure_eq_tsum _
    _ = ∑' g : G, volume ((φ (Function.surjInv hφ g) +ᵥ region t.corners) ∩ F) := by
        congr 1; ext g; rw [Function.surjInv_eq hφ]
    _ ≤ ∑' mn : ℤ × ℤ, volume ((φ mn +ᵥ region t.corners) ∩ F) :=
        ENNReal.tsum_comp_le_tsum_of_injective (Function.injective_surjInv hφ)
          (fun mn => volume ((φ mn +ᵥ region t.corners) ∩ F))
    _ = ∑' mn : ℤ × ℤ, volume (F ∩ c.placed t mn.1 mn.2) := by
        congr 1; ext mn; rw [hfun]

/-- S5. **Measure.** The uncoloured part of a period cell has area at most
`uncolouredFraction * |det|`. -/
lemma uncoloured_density {k : ℕ} (c : Certificate) (h : c.check k = true) :
    volume (ZSpan.fundamentalDomain (c.latticeBasis (det_ne_zero_of_check h)) ∩
        uncoloured (fun i : Fin k => c.colourClass i))
      ≤ ENNReal.ofReal (c.uncolouredFraction : ℝ) *
        volume (ZSpan.fundamentalDomain (c.latticeBasis (det_ne_zero_of_check h))) := by
  have Fc := check_facts h
  set hdet := det_ne_zero_of_check h
  set F := ZSpan.fundamentalDomain (c.latticeBasis hdet)
  have hFm : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet _
  let f : Tile → Set Plane := fun t => ⋃ mn : ℤ × ℤ, F ∩ c.placed t mn.1 mn.2
  let K := ⋃ t ∈ c.tiles, f t
  have hfm : ∀ t, MeasurableSet (f t) := fun t =>
    MeasurableSet.iUnion fun mn => hFm.inter (measurableSet_placed _ _ _ _)
  have hKm : MeasurableSet K := by
    simpa using Set.Finite.measurableSet_biUnion c.tiles.finite_toSet fun t _ => hfm t
  -- the coloured part of the cell contains `K`
  have hKsub : K ⊆ F ∩ ⋃ i : Fin k, c.colourClass i := by
    refine Set.iUnion₂_subset fun t ht => Set.iUnion_subset fun mn => ?_
    rintro x ⟨hxF, hx⟩
    refine ⟨hxF, Set.mem_iUnion.2 ⟨⟨t.colour, (tile_facts (Fc.tiles t ht)).colour⟩, ?_⟩⟩
    simp only [colourClass, Set.mem_iUnion, exists_prop, Set.mem_setOf_eq]
    exact ⟨t, ⟨ht, rfl⟩, mn.1, mn.2, hx⟩
  have hU : F ∩ uncoloured (fun i : Fin k => c.colourClass i) ⊆ F \ K := by
    rintro x ⟨hxF, hxU⟩
    refine ⟨hxF, fun hxK => hxU (hKsub hxK).2⟩
  -- the area of `K`
  set A : ℝ := (c.tiles.map fun t => ((area2 t.corners : ℚ) : ℝ) / 2).sum with hA
  have hA0 : 0 ≤ A := List.sum_nonneg fun x hx => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
    have hf := (tile_facts (Fc.tiles t ht)).fan
    simp only [fanOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
    have : (0 : ℚ) ≤ area2 t.corners := List.sum_nonneg fun y hy => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy; exact (hf.1 u hu).le
    have : (0 : ℝ) ≤ ((area2 t.corners : ℚ) : ℝ) := by exact_mod_cast this
    positivity
  have hKvol : ENNReal.ofReal A ≤ volume K := by
    have hpw : c.tiles.Pairwise fun s t => Disjoint (f s) (f t) := by
      refine Fc.nodup.imp_of_mem fun {s t} hs ht hst => ?_
      refine Set.disjoint_iUnion_left.2 fun mn => Set.disjoint_iUnion_right.2 fun mn' => ?_
      exact (placed_disjoint h hs ht fun ⟨h1, _⟩ => hst h1).mono Set.inter_subset_right
        Set.inter_subset_right
    rw [measure_biUnion_list c.tiles f (fun t _ => hfm t) hpw, hA,
      ← sum_ofReal_list _ _ fun t ht => by
        have hf := (tile_facts (Fc.tiles t ht)).fan
        simp only [fanOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
        have : (0 : ℚ) ≤ area2 t.corners := List.sum_nonneg fun y hy => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy; exact (hf.1 u hu).le
        have : (0 : ℝ) ≤ ((area2 t.corners : ℚ) : ℝ) := by exact_mod_cast this
        positivity]
    refine List.sum_le_sum fun t ht => tile_cell_volume h ht
  -- the arithmetic
  have hFfin : volume F ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hsplit := measure_inter_add_sdiff (μ := volume) F hKm
  have hFK : F ∩ K = K := Set.inter_eq_right.2 fun x hx => (hKsub hx).1
  rw [hFK] at hsplit
  have hKfin : volume K ≠ ⊤ := ne_top_of_le_ne_top hFfin (measure_mono fun x hx => (hKsub hx).1)
  have hdiff : volume (F \ K) = volume F - volume K := by
    rw [← hsplit, ENNReal.add_sub_cancel_left hKfin]
  have hdet' : (0 : ℝ) < |((c.det : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast hdet)
  have hfrac : ((c.uncolouredFraction : ℚ) : ℝ) * |((c.det : ℚ) : ℝ)| = |((c.det : ℚ) : ℝ)| - A := by
    have hS : A = ((c.tiles.map fun t => area2 t.corners).sum : ℚ) / 2 := by
      rw [hA, Rat.cast_list_sum, List.map_map]
      simp only [Function.comp_def]
      generalize c.tiles = l
      induction l with
      | nil => simp
      | cons x l ih => simp only [List.map_cons, List.sum_cons, add_div, ih]
    rw [hS, uncolouredFraction]
    push_cast
    field_simp
  have hfrac0 : (0 : ℝ) ≤ ((c.uncolouredFraction : ℚ) : ℝ) := by exact_mod_cast Fc.frac_nonneg
  calc volume (F ∩ uncoloured (fun i : Fin k => c.colourClass i))
      ≤ volume (F \ K) := measure_mono hU
    _ = volume F - volume K := hdiff
    _ ≤ ENNReal.ofReal |((c.det : ℚ) : ℝ)| - ENNReal.ofReal A := by
        rw [volume_cell c hdet]; exact tsub_le_tsub_left hKvol _
    _ = ENNReal.ofReal (|((c.det : ℚ) : ℝ)| - A) := (ENNReal.ofReal_sub _ hA0).symm
    _ = ENNReal.ofReal ((c.uncolouredFraction : ℝ)) * volume F := by
        rw [volume_cell c hdet, ← ENNReal.ofReal_mul hfrac0, hfrac]

/-- **Soundness.** A certificate that passes the checker with `k` colours gives a periodic
partial `k`-colouring of the plane with uncoloured density `uncolouredFraction`. -/
theorem check_sound {k : ℕ} (c : Certificate) (h : c.check k = true) :
    PartialColouring k (c.uncolouredFraction : ℝ) :=
  ⟨{ basis := c.latticeBasis (det_ne_zero_of_check h)
     C := fun i => c.colourClass i
     measurable := fun i => c.colourClass_measurable i
     periodic := fun i => c.colourClass_periodic h i
     avoids := fun i => c.colourClass_avoids h i
     density := c.uncoloured_density h }⟩

/-- Soundness with the certificate's claimed fraction. -/
theorem check_sound_claim {k : ℕ} (c : Certificate) (h : c.check k = true) :
    PartialColouring k (c.claim : ℝ) := by
  rw [← claim_eq_of_check h]
  exact c.check_sound h

end Certificate

end HN
