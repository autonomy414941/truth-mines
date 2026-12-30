module

public import TruthMines.Results.BorsukLowDimension.EquilateralCylinderCoverCertificate
public import TruthMines.Results.BorsukLowDimension.SimplePolytopeCert
public import TruthMines.Core.Geometry.QuaternionRotation

/-!
# Five-Part Borsuk Cover of the Equilateral 3-Contact Cylinder `H₃(1/3) ∩ {|v| ≤ 43/100}`

For the canonical equilateral 3-contact simplex `p₀, p₁, p₂ ∈ ℝ⁴` on the sphere of squared
radius `1/3`, let
`H₃(1/3) = {x ∈ ℝ⁴ | ‖x‖² ≤ 1/3 ∧ ∀ i : Fin 3, dist x (pᵢ)² ≤ 1}`
and let `v(x) = (x₂, x₃)` be the projection onto the 2-plane orthogonal to `span{p₀, p₁, p₂}`.

We prove that the entire region
`H₃(1/3) ∩ {x ∈ ℝ⁴ | x₂² + x₃² ≤ (43/100)²}`
(Base Case 1 of the `m = 3` circumradius-`1/3` regime of Borsuk's conjecture in `ℝ⁴`) admits an
explicit `C₃ × ℤ/2`-symmetric 5-part affine Voronoi partition whose parts all have squared
diameter at most `998/1000` (and hence Euclidean diameter at most `999/1000 < 1`).

The proof passes to the square-root-free coordinates `z = (√3 x₀, x₁, x₂, x₃)` with diagonal
metric `g = (1/3, 1, 1, 1)`. Under exact rational `C₃ × ℤ/2` symmetries (`ρ` cycling Parts
`0 → 1 → 2 → 0` and `τ` swapping Parts `3 ↔ 4`), ONLY TWO simple polytope certificates
(`sidePartCert` with 41 facets and 190 vertices, and `polarPartCert` with 31 facets and 126 vertices)
certify all 5 parts via pure kernel `decide` (no `sorry`, no `native_decide`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension

open TruthMines.Core.Geometry.QuaternionRotation (mk4 mk4_0 mk4_1 mk4_2 mk4_3 norm_sq_eq_four)
open TruthMines.BorsukLowDimension.SimplePolytopeCert
open TruthMines.BorsukLowDimension.EquilateralCylinderCoverCertificate

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ## Canonical Equilateral 3-Contact Body and Square-Root-Free Coordinate Map -/

/-- Canonical equilateral 3-contact simplex on the sphere `‖x‖² = 1/3` in `ℝ⁴`. -/
noncomputable def equilateralContact : Fin 3 → E4 := ![
  mk4 (1 / Real.sqrt 3) 0 0 0,
  mk4 (-1 / (2 * Real.sqrt 3)) (1 / 2) 0 0,
  mk4 (-1 / (2 * Real.sqrt 3)) (-1 / 2) 0 0]

/-- Outer 3-contact body restricted to the orthogonal-plane cylinder `x₂² + x₃² ≤ r₀²`. -/
def EquilateralCyl (r0 : ℝ) : Set E4 :=
  {x : E4 | ‖x‖ ^ 2 ≤ 1 / 3 ∧ (∀ i : Fin 3, dist x (equilateralContact i) ^ 2 ≤ 1) ∧
    x 2 ^ 2 + x 3 ^ 2 ≤ r0 ^ 2}

/-- Square-root-free coordinate embedding `z = (√3 x₀, x₁, x₂, x₃)`. -/
private noncomputable def toZ (x : E4) : R4 :=
  ![Real.sqrt 3 * x 0, x 1, x 2, x 3]

/-- Diagonal metric `g = (1/3, 1, 1, 1)` with target squared-diameter bound `998/1000`. -/

private lemma dist_sq_eq_distSqG (x y : E4) :
    dist x y ^ 2 = distSqG equilateralMetric.gR4 (toZ x) (toZ y) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_eq_norm_sub, norm_sq_eq_four]
  simp only [PiLp.sub_apply, distSqG, equilateralMetric, MetricBoundZ.gR4, toZ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_one, Nat.cast_ofNat]
  nlinarith only [hs]

/-- Exact cleared-integer quadratic constraints defining `toZ '' EquilateralCyl (43/100)`. -/
private def EquilateralCylZ (z : R4) : Prop :=
  z 0 ^ 2 + 3 * z 1 ^ 2 + 3 * z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 1 ∧
  (z 0 - 1) ^ 2 + 3 * z 1 ^ 2 + 3 * z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 3 ∧
  (z 0 + 1 / 2) ^ 2 + 3 * (z 1 - 1 / 2) ^ 2 + 3 * z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 3 ∧
  (z 0 + 1 / 2) ^ 2 + 3 * (z 1 + 1 / 2) ^ 2 + 3 * z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 3 ∧
  10000 * z 2 ^ 2 + 10000 * z 3 ^ 2 ≤ 1849

private lemma mem_EquilateralCylZ_of_mem_EquilateralCyl {x : E4} (hx : x ∈ EquilateralCyl (43 / 100)) :
    EquilateralCylZ (toZ x) := by
  obtain ⟨hnorm, hdist, hcyl⟩ := hx
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hsq_pos
  have h0 : ‖x‖ ^ 2 ≤ 1 / 3 := hnorm
  rw [norm_sq_eq_four] at h0
  have hd0 := hdist 0
  have hd1 := hdist 1
  have hd2 := hdist 2
  rw [dist_eq_norm_sub, norm_sq_eq_four] at hd0 hd1 hd2
  simp only [PiLp.sub_apply, equilateralContact, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mk4_0, mk4_1, mk4_2, mk4_3] at hd0 hd1 hd2
  have hx0_sq : (Real.sqrt 3 * x 0) ^ 2 = 3 * x 0 ^ 2 := by nlinarith only [hs]
  have hterm0 : (Real.sqrt 3 * x 0 - 1) ^ 2 = 3 * (x 0 - 1 / Real.sqrt 3) ^ 2 := by
    field_simp [hs_ne]; nlinarith only [hs]
  have hterm1 : (Real.sqrt 3 * x 0 + 1 / 2) ^ 2 = 3 * (x 0 - -1 / (2 * Real.sqrt 3)) ^ 2 := by
    field_simp [hs_ne]; nlinarith only [hs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [toZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  · simp only [toZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  · simp only [toZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  · simp only [toZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  · simp only [toZ, Matrix.cons_val]
    linarith

/-! ## `C₃ × ℤ/2`-Symmetric 5-Part Affine Partition and Symmetries -/

/-- Cleared-integer affine score functions defining the 5 Voronoi parts in `z`-space. -/
private def scoreF : Fin 5 → R4 → ℝ
  | ⟨0, _⟩, z => 100 * z 0 - 150 * z 2 + 9
  | ⟨1, _⟩, z => -50 * z 0 + 150 * z 1 - 150 * z 2 + 9
  | ⟨2, _⟩, z => -50 * z 0 - 150 * z 1 - 150 * z 2 + 9
  | ⟨3, _⟩, z => 150 * z 3
  | ⟨4, _⟩, z => -150 * z 3

/-- Exact rational `C₃` isometry in `z`-space (`120°` rotation in the `u`-plane). -/
private noncomputable def rho (z : R4) : R4 :=
  ![-(1 / 2 : ℝ) * z 0 - (3 / 2 : ℝ) * z 1,
     (1 / 2 : ℝ) * z 0 - (1 / 2 : ℝ) * z 1,
     z 2, z 3]

/-- Reflection across `z₃ = 0` in `z`-space. -/
private def tau (z : R4) : R4 :=
  ![z 0, z 1, z 2, -z 3]

private lemma rho_distSqG (z w : R4) :
    distSqG equilateralMetric.gR4 (rho z) (rho w) = distSqG equilateralMetric.gR4 z w := by
  simp only [distSqG, equilateralMetric, MetricBoundZ.gR4, rho,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma tau_distSqG (z w : R4) :
    distSqG equilateralMetric.gR4 (tau z) (tau w) = distSqG equilateralMetric.gR4 z w := by
  simp only [distSqG, equilateralMetric, MetricBoundZ.gR4, tau,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma rho_EquilateralCylZ {z : R4} (hz : EquilateralCylZ z) : EquilateralCylZ (rho z) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [rho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    linarith

private lemma tau_EquilateralCylZ {z : R4} (hz : EquilateralCylZ z) : EquilateralCylZ (tau z) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [tau, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    linarith

private lemma scoreF_rho (z : R4) :
    scoreF 0 (rho z) = scoreF 2 z ∧
    scoreF 1 (rho z) = scoreF 0 z ∧
    scoreF 2 (rho z) = scoreF 1 z ∧
    scoreF 3 (rho z) = scoreF 3 z ∧
    scoreF 4 (rho z) = scoreF 4 z := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [scoreF, rho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

private lemma scoreF_tau (z : R4) :
    scoreF 0 (tau z) = scoreF 0 z ∧
    scoreF 1 (tau z) = scoreF 1 z ∧
    scoreF 2 (tau z) = scoreF 2 z ∧
    scoreF 3 (tau z) = scoreF 4 z ∧
    scoreF 4 (tau z) = scoreF 3 z := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [scoreF, tau, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

/-! ## Decidable Facet Provenance Checker -/

private structure QuadZ where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  p0 : Int
  p1 : Int
  p2 : Int
  p3 : Int
  pq : Nat
  rNum : Nat
  deriving Repr, DecidableEq

private def equilateralQuad : Fin 5 → QuadZ
  | ⟨0, _⟩ => ⟨1, 3, 3, 3, 0, 0, 0, 0, 1, 1⟩
  | ⟨1, _⟩ => ⟨1, 3, 3, 3, 1, 0, 0, 0, 1, 3⟩
  | ⟨2, _⟩ => ⟨1, 3, 3, 3, -1, 1, 0, 0, 2, 3⟩
  | ⟨3, _⟩ => ⟨1, 3, 3, 3, -1, -1, 0, 0, 2, 3⟩
  | ⟨4, _⟩ => ⟨0, 0, 10000, 10000, 0, 0, 0, 0, 1, 1849⟩

private def quadTangentHS (q : QuadZ) (y0 y1 y2 y3 : Int) (yq : Nat) : HalfspaceZ :=
  let pqI : Int := (q.pq : Int)
  let yqI : Int := (yq : Int)
  let ppy : Int := pqI * yqI
  { a0 := 2 * (q.c0 : Int) * ppy * (y0 * pqI - q.p0 * yqI),
    a1 := 2 * (q.c1 : Int) * ppy * (y1 * pqI - q.p1 * yqI),
    a2 := 2 * (q.c2 : Int) * ppy * (y2 * pqI - q.p2 * yqI),
    a3 := 2 * (q.c3 : Int) * ppy * (y3 * pqI - q.p3 * yqI),
    d := (q.rNum : Int) * (ppy * ppy) +
         (q.c0 : Int) * ((y0 * pqI) * (y0 * pqI) - (q.p0 * yqI) * (q.p0 * yqI)) +
         (q.c1 : Int) * ((y1 * pqI) * (y1 * pqI) - (q.p1 * yqI) * (q.p1 * yqI)) +
         (q.c2 : Int) * ((y2 * pqI) * (y2 * pqI) - (q.p2 * yqI) * (q.p2 * yqI)) +
         (q.c3 : Int) * ((y3 * pqI) * (y3 * pqI) - (q.p3 * yqI) * (q.p3 * yqI)) }

private lemma quadTangentHS_holds_of_quad (q : QuadZ) (hpq : q.pq > 0)
    (y0 y1 y2 y3 : Int) (yq : Nat) (hyq : yq > 0) {z : R4}
    (hQ : (q.c0 : ℝ) * (z 0 - (q.p0 : ℝ) / (q.pq : ℝ)) ^ 2 +
          (q.c1 : ℝ) * (z 1 - (q.p1 : ℝ) / (q.pq : ℝ)) ^ 2 +
          (q.c2 : ℝ) * (z 2 - (q.p2 : ℝ) / (q.pq : ℝ)) ^ 2 +
          (q.c3 : ℝ) * (z 3 - (q.p3 : ℝ) / (q.pq : ℝ)) ^ 2 ≤ (q.rNum : ℝ)) :
    (quadTangentHS q y0 y1 y2 y3 yq).holds z := by
  let c : R4 := ![(q.c0 : ℝ), (q.c1 : ℝ), (q.c2 : ℝ), (q.c3 : ℝ)]
  let p : R4 := ![(q.p0 : ℝ) / (q.pq : ℝ), (q.p1 : ℝ) / (q.pq : ℝ),
                  (q.p2 : ℝ) / (q.pq : ℝ), (q.p3 : ℝ) / (q.pq : ℝ)]
  let y : R4 := ![(y0 : ℝ) / (yq : ℝ), (y1 : ℝ) / (yq : ℝ),
                  (y2 : ℝ) / (yq : ℝ), (y3 : ℝ) / (yq : ℝ)]
  have hc : ∀ j, 0 ≤ c j := by
    intro j; fin_cases j <;> simp [c]
  have hqt := quad_tangent_le hc (p := p) (y := y) (z := z) (R2 := (q.rNum : ℝ)) (by
    simpa [c, p] using hQ)
  have hpqR : (0 : ℝ) < (q.pq : ℝ) := Nat.cast_pos.mpr hpq
  have hyqR : (0 : ℝ) < (yq : ℝ) := Nat.cast_pos.mpr hyq
  have hscale : (0 : ℝ) < ((q.pq : ℝ) * (yq : ℝ)) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hqt (le_of_lt hscale)
  unfold HalfspaceZ.holds HalfspaceZ.normalR dotR quadTangentHS
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  simp only [c, p, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hmul
  have hlhs :
      ((q.pq : ℝ) * (yq : ℝ)) ^ 2 *
        (2 * ((q.c0 : ℝ) * ((y0 : ℝ) / (yq : ℝ) - (q.p0 : ℝ) / (q.pq : ℝ)) * (z 0 - (q.p0 : ℝ) / (q.pq : ℝ)) +
              (q.c1 : ℝ) * ((y1 : ℝ) / (yq : ℝ) - (q.p1 : ℝ) / (q.pq : ℝ)) * (z 1 - (q.p1 : ℝ) / (q.pq : ℝ)) +
              (q.c2 : ℝ) * ((y2 : ℝ) / (yq : ℝ) - (q.p2 : ℝ) / (q.pq : ℝ)) * (z 2 - (q.p2 : ℝ) / (q.pq : ℝ)) +
              (q.c3 : ℝ) * ((y3 : ℝ) / (yq : ℝ) - (q.p3 : ℝ) / (q.pq : ℝ)) * (z 3 - (q.p3 : ℝ) / (q.pq : ℝ)))) -
      ((q.pq : ℝ) * (yq : ℝ)) ^ 2 *
        ((q.rNum : ℝ) +
          ((q.c0 : ℝ) * ((y0 : ℝ) / (yq : ℝ) - (q.p0 : ℝ) / (q.pq : ℝ)) ^ 2 +
           (q.c1 : ℝ) * ((y1 : ℝ) / (yq : ℝ) - (q.p1 : ℝ) / (q.pq : ℝ)) ^ 2 +
           (q.c2 : ℝ) * ((y2 : ℝ) / (yq : ℝ) - (q.p2 : ℝ) / (q.pq : ℝ)) ^ 2 +
           (q.c3 : ℝ) * ((y3 : ℝ) / (yq : ℝ) - (q.p3 : ℝ) / (q.pq : ℝ)) ^ 2)) =
      (2 * (q.c0 : ℝ) * ((q.pq : ℝ) * (yq : ℝ)) * ((y0 : ℝ) * (q.pq : ℝ) - (q.p0 : ℝ) * (yq : ℝ)) * z 0 +
       2 * (q.c1 : ℝ) * ((q.pq : ℝ) * (yq : ℝ)) * ((y1 : ℝ) * (q.pq : ℝ) - (q.p1 : ℝ) * (yq : ℝ)) * z 1 +
       2 * (q.c2 : ℝ) * ((q.pq : ℝ) * (yq : ℝ)) * ((y2 : ℝ) * (q.pq : ℝ) - (q.p2 : ℝ) * (yq : ℝ)) * z 2 +
       2 * (q.c3 : ℝ) * ((q.pq : ℝ) * (yq : ℝ)) * ((y3 : ℝ) * (q.pq : ℝ) - (q.p3 : ℝ) * (yq : ℝ)) * z 3) -
      ((q.rNum : ℝ) * (((q.pq : ℝ) * (yq : ℝ)) * ((q.pq : ℝ) * (yq : ℝ))) +
       (q.c0 : ℝ) * (((y0 : ℝ) * (q.pq : ℝ)) * ((y0 : ℝ) * (q.pq : ℝ)) - ((q.p0 : ℝ) * (yq : ℝ)) * ((q.p0 : ℝ) * (yq : ℝ))) +
       (q.c1 : ℝ) * (((y1 : ℝ) * (q.pq : ℝ)) * ((y1 : ℝ) * (q.pq : ℝ)) - ((q.p1 : ℝ) * (yq : ℝ)) * ((q.p1 : ℝ) * (yq : ℝ))) +
       (q.c2 : ℝ) * (((y2 : ℝ) * (q.pq : ℝ)) * ((y2 : ℝ) * (q.pq : ℝ)) - ((q.p2 : ℝ) * (yq : ℝ)) * ((q.p2 : ℝ) * (yq : ℝ))) +
       (q.c3 : ℝ) * (((y3 : ℝ) * (q.pq : ℝ)) * ((y3 : ℝ) * (q.pq : ℝ)) - ((q.p3 : ℝ) * (yq : ℝ)) * ((q.p3 : ℝ) * (yq : ℝ)))) := by
    field_simp [ne_of_gt hpqR, ne_of_gt hyqR]
    ring
  linarith

private lemma equilateralQuad_tangent_holds (m : Fin 5) (y0 y1 y2 y3 : Int) (yq : Nat) (hyq : yq > 0)
    {z : R4} (hz : EquilateralCylZ z) :
    (quadTangentHS (equilateralQuad m) y0 y1 y2 y3 yq).holds z := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hz
  fin_cases m
  · exact quadTangentHS_holds_of_quad (equilateralQuad 0) (by decide) y0 y1 y2 y3 yq hyq (by
      simp only [equilateralQuad, Nat.cast_one, Nat.cast_ofNat, Int.cast_zero, zero_div, sub_zero]; linarith)
  · exact quadTangentHS_holds_of_quad (equilateralQuad 1) (by decide) y0 y1 y2 y3 yq hyq (by
      simp only [equilateralQuad, Nat.cast_one, Nat.cast_ofNat, Int.cast_zero, Int.cast_one,
        div_one, sub_zero]; linarith)
  · exact quadTangentHS_holds_of_quad (equilateralQuad 2) (by decide) y0 y1 y2 y3 yq hyq (by
      simp only [equilateralQuad, Nat.cast_one, Nat.cast_ofNat, Int.cast_zero, Int.cast_one,
        Int.cast_neg, zero_div, sub_zero]
      have : z 0 - -(1 : ℝ) / 2 = z 0 + 1 / 2 := by ring
      rw [this]; linarith)
  · exact quadTangentHS_holds_of_quad (equilateralQuad 3) (by decide) y0 y1 y2 y3 yq hyq (by
      simp only [equilateralQuad, Nat.cast_one, Nat.cast_ofNat, Int.cast_zero, Int.cast_one,
        Int.cast_neg, zero_div, sub_zero]
      have hA : z 0 - -(1 : ℝ) / 2 = z 0 + 1 / 2 := by ring
      have hB : z 1 - -(1 : ℝ) / 2 = z 1 + 1 / 2 := by ring
      rw [hA, hB]; linarith)
  · exact quadTangentHS_holds_of_quad (equilateralQuad 4) (by decide) y0 y1 y2 y3 yq hyq (by
      simp only [equilateralQuad, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Int.cast_zero,
        zero_div, sub_zero, zero_mul, zero_add]; linarith)

private def scoreRow : Fin 5 → Int × Int × Int × Int × Int
  | ⟨0, _⟩ => (100, 0, -150, 0, 9)
  | ⟨1, _⟩ => (-50, 150, -150, 0, 9)
  | ⟨2, _⟩ => (-50, -150, -150, 0, 9)
  | ⟨3, _⟩ => (0, 0, 0, 150, 0)
  | ⟨4, _⟩ => (0, 0, 0, -150, 0)

private def wallHS (k j : Fin 5) : HalfspaceZ :=
  let (k0, k1, k2, k3, kc) := scoreRow k
  let (j0, j1, j2, j3, jc) := scoreRow j
  ⟨j0 - k0, j1 - k1, j2 - k2, j3 - k3, kc - jc⟩

private lemma wallHS_holds (k j : Fin 5) {z : R4} (h : scoreF j z ≤ scoreF k z) :
    (wallHS k j).holds z := by
  fin_cases k <;> fin_cases j <;>
    simp only [wallHS, scoreRow, HalfspaceZ.holds, HalfspaceZ.normalR, dotR, scoreF,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢ <;>
    norm_num at h ⊢ <;> linarith

private def checkScaledHS (src dst : HalfspaceZ) (s t : Nat) : Bool :=
  (s != 0) && (t != 0) &&
  ((s : Int) * dst.a0 == (t : Int) * src.a0) &&
  ((s : Int) * dst.a1 == (t : Int) * src.a1) &&
  ((s : Int) * dst.a2 == (t : Int) * src.a2) &&
  ((s : Int) * dst.a3 == (t : Int) * src.a3) &&
  decide ((t : Int) * src.d ≤ (s : Int) * dst.d)

private lemma checkScaledHS_sound {src dst : HalfspaceZ} {s t : Nat}
    (hc : checkScaledHS src dst s t = true) {z : R4} (hsrc : src.holds z) :
    dst.holds z := by
  unfold checkScaledHS at hc
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hs0, ht0⟩, ha0⟩, ha1⟩, ha2⟩, ha3⟩, hd⟩ := hc
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
  have ha0R : (s : ℝ) * (dst.a0 : ℝ) = (t : ℝ) * (src.a0 : ℝ) := by exact_mod_cast ha0
  have ha1R : (s : ℝ) * (dst.a1 : ℝ) = (t : ℝ) * (src.a1 : ℝ) := by exact_mod_cast ha1
  have ha2R : (s : ℝ) * (dst.a2 : ℝ) = (t : ℝ) * (src.a2 : ℝ) := by exact_mod_cast ha2
  have ha3R : (s : ℝ) * (dst.a3 : ℝ) = (t : ℝ) * (src.a3 : ℝ) := by exact_mod_cast ha3
  have hdR : (t : ℝ) * (src.d : ℝ) ≤ (s : ℝ) * (dst.d : ℝ) := by
    exact_mod_cast (of_decide_eq_true hd)
  unfold HalfspaceZ.holds HalfspaceZ.normalR dotR at hsrc ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsrc ⊢
  have hmul : (t : ℝ) * ((src.a0 : ℝ) * z 0 + (src.a1 : ℝ) * z 1 +
      (src.a2 : ℝ) * z 2 + (src.a3 : ℝ) * z 3) ≤ (t : ℝ) * (src.d : ℝ) :=
    mul_le_mul_of_nonneg_left hsrc (le_of_lt htR)
  have heq : (s : ℝ) * ((dst.a0 : ℝ) * z 0 + (dst.a1 : ℝ) * z 1 +
      (dst.a2 : ℝ) * z 2 + (dst.a3 : ℝ) * z 3) =
      (t : ℝ) * ((src.a0 : ℝ) * z 0 + (src.a1 : ℝ) * z 1 +
      (src.a2 : ℝ) * z 2 + (src.a3 : ℝ) * z 3) := by
    calc (s : ℝ) * ((dst.a0 : ℝ) * z 0 + (dst.a1 : ℝ) * z 1 +
            (dst.a2 : ℝ) * z 2 + (dst.a3 : ℝ) * z 3)
        = ((s : ℝ) * (dst.a0 : ℝ)) * z 0 + ((s : ℝ) * (dst.a1 : ℝ)) * z 1 +
          ((s : ℝ) * (dst.a2 : ℝ)) * z 2 + ((s : ℝ) * (dst.a3 : ℝ)) * z 3 := by ring
      _ = ((t : ℝ) * (src.a0 : ℝ)) * z 0 + ((t : ℝ) * (src.a1 : ℝ)) * z 1 +
          ((t : ℝ) * (src.a2 : ℝ)) * z 2 + ((t : ℝ) * (src.a3 : ℝ)) * z 3 := by
            rw [ha0R, ha1R, ha2R, ha3R]
      _ = (t : ℝ) * ((src.a0 : ℝ) * z 0 + (src.a1 : ℝ) * z 1 +
            (src.a2 : ℝ) * z 2 + (src.a3 : ℝ) * z 3) := by ring
  nlinarith only [hsR, hmul, hdR, heq]

private inductive FacetWit where
  | wall (j : Fin 5) (s t : Nat) : FacetWit
  | quad (m : Fin 5) (y0 y1 y2 y3 : Int) (yq s t : Nat) : FacetWit
  deriving Repr, DecidableEq

private def checkFacetWit (k : Fin 5) (h : HalfspaceZ) : FacetWit → Bool
  | .wall j s t => checkScaledHS (wallHS k j) h s t
  | .quad m y0 y1 y2 y3 yq s t => (yq != 0) && checkScaledHS (quadTangentHS (equilateralQuad m) y0 y1 y2 y3 yq) h s t

private def checkFacetWits (k : Fin 5) : List HalfspaceZ → List FacetWit → Bool
  | [], [] => true
  | h :: hs, w :: ws => checkFacetWit k h w && checkFacetWits k hs ws
  | _, _ => false

private lemma checkFacetWits_sound {k : Fin 5} {hs : List HalfspaceZ} {ws : List FacetWit}
    (hc : checkFacetWits k hs ws = true) {z : R4}
    (hz : EquilateralCylZ z) (hpart : ∀ j : Fin 5, scoreF j z ≤ scoreF k z) :
    ∀ h ∈ hs, h.holds z := by
  induction hs generalizing ws with
  | nil => intro h hm; cases hm
  | cons a tl ih =>
      cases ws with
      | nil => cases hc
      | cons w wtl =>
          simp only [checkFacetWits, Bool.and_eq_true] at hc
          intro h hm
          cases hm with
          | head =>
              cases w with
              | wall j s t =>
                  exact checkScaledHS_sound hc.1 (wallHS_holds k j (hpart j))
              | quad m y0 y1 y2 y3 yq s t =>
                  simp only [checkFacetWit, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
                  have hyq : yq > 0 := Nat.pos_of_ne_zero hc.1.1
                  exact checkScaledHS_sound hc.1.2 (equilateralQuad_tangent_holds m y0 y1 y2 y3 yq hyq hz)
          | tail _ hmem =>
              exact ih hc.2 h hmem

/-! ## Exact Simple Polytope Certificates for Part 0 and Part 3 -/


private def sidePartWits : List FacetWit := [
  .wall 1 150 1,
  .quad 2 63 (-13) 41 (-8) 100 2 125,
  .quad 0 58 33 (-33) 0 100 1 100,
  .quad 4 0 0 (-37) 21 100 20 1,
  .quad 3 28 28 (-15) (-40) 100 3 250,
  .quad 3 83 0 28 (-28) 100 1 250,
  .quad 4 0 0 43 0 100 50 1,
  .quad 2 66 (-11) 10 41 100 1 125,
  .quad 3 40 29 0 32 100 3 250,
  .quad 4 0 0 0 (-43) 100 40 1,
  .quad 2 33 (-32) 31 0 100 1 50,
  .wall 3 1 1,
  .quad 3 63 14 40 9 100 1 250,
  .quad 2 40 (-29) 0 32 100 3 25,
  .quad 4 0 0 (-37) (-21) 100 10 1,
  .quad 3 32 32 (-31) 0 100 1 125,
  .quad 4 0 0 0 43 100 50 1,
  .quad 2 66 (-11) 10 (-41) 100 1 250,
  .quad 3 83 0 28 28 100 8 125,
  .quad 0 1 0 0 0 1 1 10000000,
  .quad 0 37 0 19 5 50 1 800,
  .wall 2 150 1,
  .quad 3 63 14 40 (-9) 100 1 250,
  .quad 2 40 (-29) 0 (-32) 100 3 5,
  .quad 4 0 0 (-43) 0 100 10 1,
  .quad 2 32 (-32) (-31) 0 100 1 250,
  .quad 4 0 0 22 37 100 50 1,
  .quad 3 66 11 10 (-41) 100 1 125,
  .quad 2 83 0 28 28 100 4 125,
  .quad 4 0 0 22 (-37) 100 40 1,
  .quad 0 39 0 18 0 50 1 800,
  .wall 4 1 1,
  .quad 3 66 11 10 41 100 1 250,
  .quad 3 40 29 0 (-32) 100 3 250,
  .quad 4 0 0 (-22) (-37) 100 40 1,
  .quad 3 33 32 31 0 100 1 125,
  .quad 4 0 0 (-21) 37 100 20 1,
  .quad 2 28 (-28) (-15) (-40) 100 3 250,
  .quad 2 83 0 28 (-28) 100 4 125,
  .quad 0 58 (-33) (-33) 0 100 1 1000,
  .quad 0 37 0 19 (-5) 50 1 1000
]


private def polarPartWits : List FacetWit := [
  .wall 0 1 1,
  .quad 1 (-30) (-8) 9 15 50 1 400,
  .quad 4 0 0 (-21) 37 100 20 1,
  .quad 3 68 11 37 16 100 1 250,
  .quad 4 0 0 43 0 100 50 1,
  .quad 2 12 (-35) 38 2 100 1 250,
  .quad 2 35 (-31) 4 32 100 2 125,
  .quad 2 28 (-28) (-15) 40 100 3 50,
  .wall 2 1 1,
  .quad 1 (-60) (-12) 9 34 100 1 100,
  .quad 0 (-58) 33 33 0 100 1 1000,
  .quad 1 (-57) 13 40 0 100 1 500,
  .quad 4 0 0 22 37 100 50 1,
  .quad 2 (-2) (-19) 19 5 50 1 125,
  .quad 3 47 25 9 34 100 1 250,
  .quad 0 (-25) 37 40 11 100 1 200,
  .wall 1 1 1,
  .quad 1 (-60) 12 9 34 100 1 20,
  .quad 0 (-58) (-33) 33 0 100 1 1000,
  .quad 1 (-57) (-13) 40 0 100 1 1000,
  .quad 4 0 0 37 21 100 50 1,
  .quad 3 (-2) 19 19 5 50 2 125,
  .quad 2 47 (-25) 9 34 100 2 125,
  .quad 3 28 28 (-15) 40 100 3 50,
  .wall 4 300 1,
  .quad 3 12 35 38 2 100 1 250,
  .quad 3 35 31 4 32 100 2 125,
  .quad 1 (-57) 0 (-14) 40 100 1 500,
  .quad 4 0 0 0 43 100 20 1,
  .quad 2 68 (-11) 37 16 100 8 125,
  .quad 1 (-30) 8 9 15 50 1 4000
]

private theorem sidePartWits_ok : checkFacetWits 0 sidePartCert.facets.toList sidePartWits = true := by
  decide +kernel

private theorem polarPartWits_ok : checkFacetWits 3 polarPartCert.facets.toList polarPartWits = true := by
  decide +kernel



/-! ## Main Theorem -/

private lemma sidePart_diam_sq {z w : R4}
    (hz : EquilateralCylZ z) (hzp : ∀ j : Fin 5, scoreF j z ≤ scoreF 0 z)
    (hw : EquilateralCylZ w) (hwp : ∀ j : Fin 5, scoreF j w ≤ scoreF 0 w) :
    distSqG equilateralMetric.gR4 z w ≤ 998 / 1000 :=
  sidePartCert.diam_le sidePartCert_ok
    (checkFacetWits_sound sidePartWits_ok hz hzp)
    (checkFacetWits_sound sidePartWits_ok hw hwp)

private lemma polarPart_diam_sq {z w : R4}
    (hz : EquilateralCylZ z) (hzp : ∀ j : Fin 5, scoreF j z ≤ scoreF 3 z)
    (hw : EquilateralCylZ w) (hwp : ∀ j : Fin 5, scoreF j w ≤ scoreF 3 w) :
    distSqG equilateralMetric.gR4 z w ≤ 998 / 1000 :=
  polarPartCert.diam_le polarPartCert_ok
    (checkFacetWits_sound polarPartWits_ok hz hzp)
    (checkFacetWits_sound polarPartWits_ok hw hwp)

private lemma part_diam_sq (k : Fin 5) {z w : R4}
    (hz : EquilateralCylZ z) (hzp : ∀ j : Fin 5, scoreF j z ≤ scoreF k z)
    (hw : EquilateralCylZ w) (hwp : ∀ j : Fin 5, scoreF j w ≤ scoreF k w) :
    distSqG equilateralMetric.gR4 z w ≤ 998 / 1000 := by
  fin_cases k
  · exact sidePart_diam_sq hz hzp hw hwp
  · have hstep : ∀ u, (∀ j : Fin 5, scoreF j u ≤ scoreF 1 u) →
        ∀ j : Fin 5, scoreF j (rho (rho u)) ≤ scoreF 0 (rho (rho u)) := by
      intro u hu j
      have hr1 := scoreF_rho u
      have hr2 := scoreF_rho (rho u)
      match j with
      | ⟨0, _⟩ => exact le_refl _
      | ⟨1, _⟩ => change scoreF 1 _ ≤ scoreF 0 _; rw [hr2.2.1, hr1.1, hr2.1, hr1.2.2.1]; exact hu 2
      | ⟨2, _⟩ => change scoreF 2 _ ≤ scoreF 0 _; rw [hr2.2.2.1, hr1.2.1, hr2.1, hr1.2.2.1]; exact hu 0
      | ⟨3, _⟩ => change scoreF 3 _ ≤ scoreF 0 _; rw [hr2.2.2.2.1, hr1.2.2.2.1, hr2.1, hr1.2.2.1]; exact hu 3
      | ⟨4, _⟩ => change scoreF 4 _ ≤ scoreF 0 _; rw [hr2.2.2.2.2, hr1.2.2.2.2, hr2.1, hr1.2.2.1]; exact hu 4
    rw [← rho_distSqG z w, ← rho_distSqG (rho z) (rho w)]
    exact sidePart_diam_sq (rho_EquilateralCylZ (rho_EquilateralCylZ hz)) (hstep z hzp)
      (rho_EquilateralCylZ (rho_EquilateralCylZ hw)) (hstep w hwp)
  · have hstep : ∀ u, (∀ j : Fin 5, scoreF j u ≤ scoreF 2 u) →
        ∀ j : Fin 5, scoreF j (rho u) ≤ scoreF 0 (rho u) := by
      intro u hu j
      have hr := scoreF_rho u
      match j with
      | ⟨0, _⟩ => exact le_refl _
      | ⟨1, _⟩ => change scoreF 1 _ ≤ scoreF 0 _; rw [hr.2.1, hr.1]; exact hu 0
      | ⟨2, _⟩ => change scoreF 2 _ ≤ scoreF 0 _; rw [hr.2.2.1, hr.1]; exact hu 1
      | ⟨3, _⟩ => change scoreF 3 _ ≤ scoreF 0 _; rw [hr.2.2.2.1, hr.1]; exact hu 3
      | ⟨4, _⟩ => change scoreF 4 _ ≤ scoreF 0 _; rw [hr.2.2.2.2, hr.1]; exact hu 4
    rw [← rho_distSqG z w]
    exact sidePart_diam_sq (rho_EquilateralCylZ hz) (hstep z hzp) (rho_EquilateralCylZ hw) (hstep w hwp)
  · exact polarPart_diam_sq hz hzp hw hwp
  · have hstep : ∀ u, (∀ j : Fin 5, scoreF j u ≤ scoreF 4 u) →
        ∀ j : Fin 5, scoreF j (tau u) ≤ scoreF 3 (tau u) := by
      intro u hu j
      have ht := scoreF_tau u
      match j with
      | ⟨0, _⟩ => change scoreF 0 _ ≤ scoreF 3 _; rw [ht.1, ht.2.2.2.1]; exact hu 0
      | ⟨1, _⟩ => change scoreF 1 _ ≤ scoreF 3 _; rw [ht.2.1, ht.2.2.2.1]; exact hu 1
      | ⟨2, _⟩ => change scoreF 2 _ ≤ scoreF 3 _; rw [ht.2.2.1, ht.2.2.2.1]; exact hu 2
      | ⟨3, _⟩ => exact le_refl _
      | ⟨4, _⟩ => change scoreF 4 _ ≤ scoreF 3 _; rw [ht.2.2.2.2, ht.2.2.2.1]; exact hu 3
    rw [← tau_distSqG z w]
    exact polarPart_diam_sq (tau_EquilateralCylZ hz) (hstep z hzp) (tau_EquilateralCylZ hw) (hstep w hwp)

/-- **Five-Part Borsuk Cover of `H₃(1/3) ∩ {x₂² + x₃² ≤ (43/100)²}`**:
Every subset `K` of the equilateral 3-contact cylinder `EquilateralCyl (43/100)` admits a 5-part partition
whose parts each have squared diameter at most `998/1000` and hence Euclidean diameter at most
`999/1000 < 1`. -/
theorem equilateral_cylinder_five_cover
    (K : Set E4) (hK : ∀ x ∈ K, x ∈ EquilateralCyl (43 / 100)) :
    ∃ parts : Fin 5 → Set E4,
      (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ 999 / 1000 := by
  refine ⟨fun k => {x : E4 | x ∈ EquilateralCyl (43 / 100) ∧ ∀ j : Fin 5, scoreF j (toZ x) ≤ scoreF k (toZ x)},
    ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := affine_argmax_cover (by decide : 0 < 5) scoreF (toZ x)
    exact Set.mem_iUnion.mpr ⟨k, hK x hx, hk⟩
  · intro k x ⟨hx, hxp⟩ y ⟨hy, hyp⟩
    have hd2 : dist x y ^ 2 ≤ 998 / 1000 := by
      rw [dist_sq_eq_distSqG]
      exact part_diam_sq k (mem_EquilateralCylZ_of_mem_EquilateralCyl hx) hxp (mem_EquilateralCylZ_of_mem_EquilateralCyl hy) hyp
    have hnn : 0 ≤ dist x y := dist_nonneg
    nlinarith only [hd2, hnn]

end TruthMines.BorsukLowDimension
