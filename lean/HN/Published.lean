import HN.Corollary
import HN.Certs.Cert_pritikin
import HN.Certs.Cert_parts_n16
import HN.Certs.Cert_hex7
import HN.Certs.Cert_i2_16931

/-!
# Published bounds through the checker

Each certificate below is checked by `Certificate.check` (by `native_decide`, see the README for
what that trusts), turned into `PartialColouring k d` by the soundness theorem, and then into
the bound of the literature by the corollary `PartialColouring.colourable_le`
(`HN/Corollary.lean`, no `sorry`).

* Pritikin (1998), "All unit-distance graphs of order 6197 are 6-colorable": his pattern
  (`data/controls/pritikin-shrink1e-9.cert.json`), every tile shrunk by `1e-9` and rounded to
  rationals, gives `rho ≈ 6197.50`, so order `≤ 6197`.
* Parts (2020), `rho ≈ 6992.17`: a polygonal version of his pattern
  (`data/controls/parts-record-eps1e-09-n16.cert.json`) gives `rho ≈ 6992.135`, so
  order `≤ 6992`.
* The hexagonal 7-colouring (`data/controls/hex7-0.45.cert.json`, hexagons of circumradius 0.45, rounded
  to rationals): uncoloured fraction `0` with 7 colours.
* The pattern `data/i2-16931.cert.json` (12 tiles with 834 corners in all, counted tile by
  tile as the certificate lists them: nine tiles with 69 corners, three with 71; the pattern has
  654 different vertices modulo the lattice, a vertex of several tiles counted once; the tiles
  are cut into 195 convex pieces): uncoloured density
  `δ = 217113033206852707823570117347257/3676027907734493559065647795524861952 ≈ 5.906e-5`,
  `rho ≈ 16931.40`, so order `≤ 16931`.
-/

namespace HN.Published

open HN.Certs

/-- Pritikin's bound: every unit-distance graph on at most 6197 points is 6-colourable. -/
theorem pritikin_6197 {n : ℕ} (hn : n ≤ 6197) (p : Fin n → Plane) :
    UnitDistanceColourable 6 p :=
  partial_colouring_Cert_pritikin.colourable_le (by norm_num) hn p

/-- Parts' bound: every unit-distance graph on at most 6992 points is 6-colourable. -/
theorem parts_6992 {n : ℕ} (hn : n ≤ 6992) (p : Fin n → Plane) :
    UnitDistanceColourable 6 p :=
  partial_colouring_Cert_parts_n16.colourable_le (by norm_num) hn p

/-- The hexagonal pattern: a periodic 7-colouring with uncoloured density 0. -/
theorem hex7_density_zero : PartialColouring 7 0 := by
  simpa using partial_colouring_Cert_hex7

/-- The pattern i2-16931: the plane has a periodic partial 6-colouring with uncoloured density `δ`. -/
theorem i2_16931_partialColouring :
    PartialColouring 6
      ((217113033206852707823570117347257 / 3676027907734493559065647795524861952 : ℚ) : ℝ) :=
  partial_colouring_Cert_i2_16931

/-- `16931 · δ < 1`, exactly. -/
theorem i2_16931_bound :
    ((16931 : ℕ) : ℝ) *
      ((217113033206852707823570117347257 / 3676027907734493559065647795524861952 : ℚ) : ℝ) < 1 := by
  norm_num

/-- The pattern i2-16931: every unit-distance graph on at most 16931 points is 6-colourable. -/
theorem i2_16931 {n : ℕ} (hn : n ≤ 16931) (p : Fin n → Plane) :
    UnitDistanceColourable 6 p :=
  i2_16931_partialColouring.colourable_le i2_16931_bound hn p

/-- The same in the form "every finite point set of size `≤ N`" (the form used by
O'Neill et al. for their 10,689 bound, whose plane is the same type). -/
theorem sets_of_families {k N : ℕ} [NeZero k]
    (h : ∀ {n : ℕ}, n ≤ N → ∀ p : Fin n → Plane, UnitDistanceColourable k p)
    (X : Finset Plane) (hX : X.card ≤ N) :
    ∃ c : Plane → Fin k, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y := by
  classical
  obtain ⟨f, hf⟩ := h hX (fun i => (X.equivFin.symm i).1)
  refine ⟨fun x => if hx : x ∈ X then f (X.equivFin ⟨x, hx⟩) else 0, ?_⟩
  intro x hx y hy hxy
  simp only [hx, hy, dite_true]
  apply hf
  simpa using hxy

/-- Every set of at most 16931 points of the plane can be 6-coloured without two points at
distance 1 of one colour. -/
theorem i2_16931_sets (X : Finset Plane) (hX : X.card ≤ 16931) :
    ∃ c : Plane → Fin 6, ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → c x ≠ c y :=
  sets_of_families (fun hn p => i2_16931 hn p) X hX

end HN.Published
