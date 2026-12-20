/-
# Reach: every pair of placed tiles is covered by the check

`placed_good`: for tiles `s`, `t` of a certificate that passes, and any integers `m`, `n`
(except `s = t`, `m = n = 0`), the tile `s` and the translate `t + m a + n b` have disjoint open
regions, and if they have one colour, no two points at distance exactly 1.
Either `(m, n)` lies in the box `translates` of the checker (then the pair was checked), or the
translation vector lies outside the reach rectangle, and then the bounding boxes are more than
1 apart along an axis.
-/
import HN.Geometry

namespace HN

/-- The facts a passing check gives. -/
structure CheckFacts (k : ℕ) (c : Certificate) : Prop where
  det : c.det ≠ 0
  nodup : c.tiles.Nodup
  tiles : ∀ t ∈ c.tiles, tileOK k t = true
  pairs : c.pairsOK = true
  frac_nonneg : 0 ≤ c.uncolouredFraction
  claim : c.uncolouredFraction = c.claim

lemma check_facts {k : ℕ} {c : Certificate} (h : c.check k = true) : CheckFacts k c := by
  simp only [Certificate.check, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hdet, hnd⟩, ht⟩, hp⟩, hf⟩, hc⟩ := h
  exact ⟨hdet, hnd, ht, hp, hf, hc⟩

structure TileFacts (k : ℕ) (t : Tile) : Prop where
  colour : t.colour < k
  box : inBox (bbox t.corners) t.corners = true
  diam : diamOK t.corners = true
  fan : fanOK t.corners = true

lemma tile_facts {k : ℕ} {t : Tile} (h : tileOK k t = true) : TileFacts k t := by
  simp only [tileOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc, -⟩, hb⟩, hd⟩, hf⟩ := h
  exact ⟨hc, hb, hd, hf⟩

lemma mem_intRange {m lo hi : ℤ} : m ∈ intRange lo hi ↔ lo ≤ m ∧ m ≤ hi := by
  simp only [intRange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi', rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨(m - lo).toNat, by omega, by omega⟩

/-- A linear function on a rectangle lies between its smallest and largest corner value. -/
lemma lin_rect {α β X0 X1 Y0 Y1 x y : ℚ} (hx0 : X0 ≤ x) (hx1 : x ≤ X1) (hy0 : Y0 ≤ y)
    (hy1 : y ≤ Y1) :
    min4 (α * X0 + β * Y0) (α * X0 + β * Y1) (α * X1 + β * Y0) (α * X1 + β * Y1) ≤ α * x + β * y ∧
    α * x + β * y ≤ max4 (α * X0 + β * Y0) (α * X0 + β * Y1) (α * X1 + β * Y0) (α * X1 + β * Y1) := by
  have ax : min (α * X0) (α * X1) ≤ α * x ∧ α * x ≤ max (α * X0) (α * X1) := by
    rcases le_total 0 α with ha | ha
    · exact ⟨(min_le_left _ _).trans (by nlinarith), (by nlinarith : α * x ≤ α * X1).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (by nlinarith), (by nlinarith : α * x ≤ α * X0).trans (le_max_left _ _)⟩
  have bx : min (β * Y0) (β * Y1) ≤ β * y ∧ β * y ≤ max (β * Y0) (β * Y1) := by
    rcases le_total 0 β with hb | hb
    · exact ⟨(min_le_left _ _).trans (by nlinarith), (by nlinarith : β * y ≤ β * Y1).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (by nlinarith), (by nlinarith : β * y ≤ β * Y0).trans (le_max_left _ _)⟩
  simp only [min4, max4]
  constructor
  · rcases min_choice (α * X0) (α * X1) with h1 | h1 <;>
    rcases min_choice (β * Y0) (β * Y1) with h2 | h2 <;> rw [h1] at ax <;> rw [h2] at bx
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  · rcases max_choice (α * X0) (α * X1) with h1 | h1 <;>
    rcases max_choice (β * Y0) (β * Y1) with h2 | h2 <;> rw [h1] at ax <;> rw [h2] at bx
    · exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
    · exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
    · exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
    · exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))

namespace Certificate

lemma coordM_eq (c : Certificate) (x y : ℚ) :
    c.coordM x y = (c.b.y / c.det) * x + (-c.b.x / c.det) * y := by
  simp only [coordM]; ring

lemma coordN_eq (c : Certificate) (x y : ℚ) :
    c.coordN x y = (-c.a.y / c.det) * x + (c.a.x / c.det) * y := by
  simp only [coordN]; ring

lemma coordM_vec (c : Certificate) (h : c.det ≠ 0) (m n : ℤ) :
    c.coordM (c.vec m n).x (c.vec m n).y = m := by
  simp only [coordM, vec]; field_simp; simp only [det]; ring

lemma coordN_vec (c : Certificate) (h : c.det ≠ 0) (m n : ℤ) :
    c.coordN (c.vec m n).x (c.vec m n).y = n := by
  simp only [coordN, vec]; field_simp; simp only [det]; ring

/-- A translation vector inside the reach rectangle has its `(m, n)` in the checked box. -/
lemma mem_translates {c : Certificate} (h : c.det ≠ 0) (bi bj : Box) (m n : ℤ)
    (hx0 : bi.x0 - bj.x1 - 1 ≤ (c.vec m n).x) (hx1 : (c.vec m n).x ≤ bi.x1 - bj.x0 + 1)
    (hy0 : bi.y0 - bj.y1 - 1 ≤ (c.vec m n).y) (hy1 : (c.vec m n).y ≤ bi.y1 - bj.y0 + 1) :
    (m, n) ∈ c.translates bi bj := by
  simp only [translates, List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_intRange]
  have hM := lin_rect (α := c.b.y / c.det) (β := -c.b.x / c.det) hx0 hx1 hy0 hy1
  have hN := lin_rect (α := -c.a.y / c.det) (β := c.a.x / c.det) hx0 hx1 hy0 hy1
  simp only [← coordM_eq, ← coordN_eq, coordM_vec c h, coordN_vec c h] at hM hN
  refine ⟨m, ⟨?_, ?_⟩, n, ⟨?_, ?_⟩, rfl, rfl⟩
  · exact (Int.floor_le_floor hM.1).trans (Int.floor_intCast m).le
  · exact (Int.ceil_intCast m).ge.trans (Int.ceil_le_ceil hM.2)
  · exact (Int.floor_le_floor hN.1).trans (Int.floor_intCast n).le
  · exact (Int.ceil_intCast n).ge.trans (Int.ceil_le_ceil hN.2)

end Certificate

/-- Distance `≥ 1` between the hulls gives a good pair. -/
lemma far_good {same : Prop} {P Q : List Pt}
    (hfar : ∀ z ∈ hull P, ∀ w ∈ hull Q, 1 ≤ dist z w) : PairGood same P Q := by
  refine ⟨Set.disjoint_left.2 fun z hzP hzQ => ?_, fun _ x hx y hy =>
    push_in (isOpen_region P) (region_subset_hull P) hfar hx (region_subset_hull Q hy)⟩
  have := hfar z (region_subset_hull P hzP) z (region_subset_hull Q hzQ)
  rw [dist_self] at this
  linarith

/-- A gap `> 1` along a unit axis direction gives a good pair. -/
lemma axis_good {same : Prop} {P Q : List Pt} (u : Pt) (hu : norm2 u = 1)
    (h : ∀ p ∈ P, ∀ q ∈ Q, 1 ≤ lin u q - lin u p) : PairGood same P Q :=
  far_good (gap_dist (g := 1) one_pos (by rw [hu]; norm_num) fun p hp q hq => by
    have := h p hp q hq
    have : ((1 : ℚ) : ℝ) ≤ ((lin u q - lin u p : ℚ) : ℝ) := by exact_mod_cast this
    simpa using this)

lemma inBox_iff {bx : Box} {P : List Pt} :
    inBox bx P = true ↔ ∀ p ∈ P, bx.x0 ≤ p.x ∧ p.x ≤ bx.x1 ∧ bx.y0 ≤ p.y ∧ p.y ≤ bx.y1 := by
  simp [inBox]

/-- Outside the reach rectangle the pair is good. -/
lemma outside_good {same : Prop} {P Q : List Pt} {bi bj : Box} (v : Pt)
    (hP : inBox bi P = true) (hQ : inBox bj Q = true)
    (hout : ¬ (bi.x0 - bj.x1 - 1 ≤ v.x ∧ v.x ≤ bi.x1 - bj.x0 + 1 ∧
      bi.y0 - bj.y1 - 1 ≤ v.y ∧ v.y ≤ bi.y1 - bj.y0 + 1)) :
    PairGood same P (Q.map fun q => q.add v) := by
  rw [inBox_iff] at hP hQ
  have hQ' : ∀ q' ∈ Q.map (fun q => q.add v), ∃ q ∈ Q, q' = q.add v := by
    intro q' hq'; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'; exact ⟨q, hq, rfl⟩
  simp only [not_and_or, not_le] at hout
  rcases hout with h | h | h | h
  · refine axis_good ⟨-1, 0⟩ (by simp [norm2]) fun p hp q' hq' => ?_
    obtain ⟨q, hq, rfl⟩ := hQ' q' hq'
    have := hP p hp; have := hQ q hq
    simp only [lin, Pt.add]; linarith
  · refine axis_good ⟨1, 0⟩ (by simp [norm2]) fun p hp q' hq' => ?_
    obtain ⟨q, hq, rfl⟩ := hQ' q' hq'
    have := hP p hp; have := hQ q hq
    simp only [lin, Pt.add]; linarith
  · refine axis_good ⟨0, -1⟩ (by simp [norm2]) fun p hp q' hq' => ?_
    obtain ⟨q, hq, rfl⟩ := hQ' q' hq'
    have := hP p hp; have := hQ q hq
    simp only [lin, Pt.add]; linarith
  · refine axis_good ⟨0, 1⟩ (by simp [norm2]) fun p hp q' hq' => ?_
    obtain ⟨q, hq, rfl⟩ := hQ' q' hq'
    have := hP p hp; have := hQ q hq
    simp only [lin, Pt.add]; linarith

/-- **Every pair of distinct placed tiles is good.** -/
theorem placed_good {k : ℕ} {c : Certificate} (h : c.check k = true) {s t : Tile}
    (hs : s ∈ c.tiles) (ht : t ∈ c.tiles) (m n : ℤ) (hne : ¬ (s = t ∧ m = 0 ∧ n = 0)) :
    PairGood (s.colour = t.colour) s.corners (t.corners.map fun q => q.add (c.vec m n)) := by
  have F := check_facts h
  have Fs := tile_facts (F.tiles s hs)
  have Ft := tile_facts (F.tiles t ht)
  by_cases hin : (bbox s.corners).x0 - (bbox t.corners).x1 - 1 ≤ (c.vec m n).x ∧
      (c.vec m n).x ≤ (bbox s.corners).x1 - (bbox t.corners).x0 + 1 ∧
      (bbox s.corners).y0 - (bbox t.corners).y1 - 1 ≤ (c.vec m n).y ∧
      (c.vec m n).y ≤ (bbox s.corners).y1 - (bbox t.corners).y0 + 1
  · have hmem := Certificate.mem_translates F.det _ _ m n hin.1 hin.2.1 hin.2.2.1 hin.2.2.2
    have hp := F.pairs
    simp only [Certificate.pairsOK, List.all_eq_true] at hp
    have := hp s hs t ht (m, n) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with ⟨⟨h1, h2⟩, h3⟩ | hok
    · exact absurd ⟨h1, h2, h3⟩ hne
    · exact pairOK_good hok
  · exact outside_good _ Fs.box Ft.box hin

end HN
