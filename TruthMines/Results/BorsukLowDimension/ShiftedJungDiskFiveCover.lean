module

public import TruthMines.Results.BorsukLowDimension.ShiftedJungDiskCoverCertificate
public import TruthMines.Results.BorsukLowDimension.SimplePolytopeCert
public import TruthMines.Results.BorsukLowDimension.EquilateralCylinderFiveCover
public import TruthMines.Core.Geometry.QuaternionRotation

/-!
# Five-Part Borsuk Cover of Shifted 2D Jung Disks in `H₃(1/3)` (`‖c_V‖ ≥ 6/25`, `ρ_V ≤ 1/√3`)

For the canonical equilateral 3-contact simplex `equilateralContact` on the sphere `‖x‖² = 1/3` in `ℝ⁴`,
let `v(x) = (x₂, x₃)` denote the projection onto the orthogonal 2-plane. By Jung's theorem in `ℝ²`,
every diameter-1 subset `K ⊆ H₃(1/3)` has its projection `v '' K` enclosed in a minimal 2D disk
`B₂((c₂, c₃), ρ)` of radius `ρ ≤ 1/√3`.

We prove that whenever the 2D Jung center satisfies `c₂² + c₃² ≥ (6/25)²` (for ANY radius
`ρ ≤ 1/√3` and ANY angle in the `v`-plane), `K` admits a 5-part partition whose parts all have
Euclidean diameter at most `999/1000 < 1`.

The proof combines:
1. An exact orthogonal rotation in the `v`-plane aligning `(c₂, c₃)` with `(‖c‖, 0)`;
2. A convexity monotonicity identity showing that `|v|² ≤ 1/3` and `|v - (r_c, 0)|² ≤ 1/3`
   with `r_c ≥ 6/25` automatically imply `|v - (6/25, 0)|² ≤ 1/3`;
3. An exact `C₃ × ℤ/2`-symmetric 5-part affine Voronoi partition in square-root-free coordinates
   `z = (√3 x₀, x₁, x₂, x₃)`, certified by ONLY TWO simple polytope certificates (`sidePartCert` with
   70 facets and 328 vertices, and `polarPartCert` with 28 facets and 111 vertices) via pure
   kernel `decide +kernel` (zero `sorry`, zero `native_decide`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension

open TruthMines.Core.Geometry.QuaternionRotation (mk4 mk4_0 mk4_1 mk4_2 mk4_3 norm_sq_eq_four)
open TruthMines.BorsukLowDimension.SimplePolytopeCert
open TruthMines.BorsukLowDimension.ShiftedJungDiskCoverCertificate

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ## Canonical Shifted 2D Jung Body and Square-Root-Free Coordinate Map -/

/-- Outer 3-contact body restricted to the shifted 2D Jung disk `(x₂ - c₀)² + x₃² ≤ 1/3`. -/
def EquilateralShift (c0 : ℝ) : Set E4 :=
  {x : E4 | ‖x‖ ^ 2 ≤ 1 / 3 ∧ (∀ i : Fin 3, dist x (equilateralContact i) ^ 2 ≤ 1) ∧
    (x 2 - c0) ^ 2 + x 3 ^ 2 ≤ 1 / 3}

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

/-- Exact cleared-integer quadratic constraints defining `toZ '' EquilateralShift (6/25)`. -/
private def EquilateralShiftZ (z : R4) : Prop :=
  z 0 ^ 2 + 3 * z 1 ^ 2 + 3 * z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 1 ∧
  (z 0 - 1) ^ 2 + 3 * z 1 ^ 2 + 3 * z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 3 ∧
  (z 0 + 1 / 2) ^ 2 + 3 * (z 1 - 1 / 2) ^ 2 + 3 * z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 3 ∧
  (z 0 + 1 / 2) ^ 2 + 3 * (z 1 + 1 / 2) ^ 2 + 3 * z 2 ^ 2 + 3 * z 3 ^ 2 ≤ 3 ∧
  3 * (z 2 - 6 / 25) ^ 2 + 3 * z 3 ^ 2 ≤ 1

private lemma mem_EquilateralShiftZ_of_mem_EquilateralShift {x : E4} (hx : x ∈ EquilateralShift (6 / 25)) :
    EquilateralShiftZ (toZ x) := by
  obtain ⟨hnorm, hdist, hshift⟩ := hx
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

/-- Cleared-integer affine score functions (`β = 6/100, δ = 53/100` at `c₀ = 6/25`). -/
private def scoreF : Fin 5 → R4 → ℝ
  | ⟨0, _⟩, z => 100 * z 0 - 53 * z 2 - 6
  | ⟨1, _⟩, z => -50 * z 0 + 150 * z 1 - 53 * z 2 - 6
  | ⟨2, _⟩, z => -50 * z 0 - 150 * z 1 - 53 * z 2 - 6
  | ⟨3, _⟩, z => 100 * z 3
  | ⟨4, _⟩, z => -100 * z 3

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

private lemma rho_EquilateralShiftZ {z : R4} (hz : EquilateralShiftZ z) : EquilateralShiftZ (rho z) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [rho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · simp only [rho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · simp only [rho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · simp only [rho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · simp only [rho, Matrix.cons_val]; exact h4

private lemma tau_EquilateralShiftZ {z : R4} (hz : EquilateralShiftZ z) : EquilateralShiftZ (tau z) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [tau, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · simp only [tau, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · simp only [tau, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · simp only [tau, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · simp only [tau, Matrix.cons_val]; linarith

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
  | ⟨4, _⟩ => ⟨0, 0, 3, 3, 0, 0, 6, 0, 25, 1⟩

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
    {z : R4} (hz : EquilateralShiftZ z) :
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
        Int.cast_ofNat, zero_div, sub_zero, zero_mul, zero_add]; linarith)

private def scoreRow : Fin 5 → Int × Int × Int × Int × Int
  | ⟨0, _⟩ => (100, 0, -53, 0, -6)
  | ⟨1, _⟩ => (-50, 150, -53, 0, -6)
  | ⟨2, _⟩ => (-50, -150, -53, 0, -6)
  | ⟨3, _⟩ => (0, 0, 0, 100, 0)
  | ⟨4, _⟩ => (0, 0, 0, -100, 0)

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
    (hz : EquilateralShiftZ z) (hpart : ∀ j : Fin 5, scoreF j z ≤ scoreF k z) :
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
  .wall 1 1 267,
  .quad 0 25 8 (-3) (-23) 50 1 6,
  .quad 3 24 8 23 (-9) 50 1 1,
  .quad 4 0 0 (-4) 24 50 1250 11,
  .quad 3 16 16 (-17) 3 50 8 7,
  .quad 3 25 6 18 (-20) 50 10 11,
  .quad 0 29 (-5) 13 19 50 1 7,
  .quad 2 15 (-15) (-17) (-9) 50 40 33,
  .quad 0 16 (-11) 25 0 50 2 11,
  .quad 0 10 0 0 0 10 1 200,
  .quad 3 24 9 (-5) 23 50 1 1,
  .quad 2 18 (-12) (-8) (-20) 50 8 7,
  .quad 0 26 (-5) (-2) 24 50 1 6,
  .quad 0 16 10 25 0 50 1 5,
  .quad 3 16 10 26 (-1) 50 1 1,
  .quad 2 16 (-16) (-17) (-3) 50 8 7,
  .quad 2 29 (-7) 9 (-21) 50 24 25,
  .quad 0 27 (-8) 1 (-23) 50 1 6,
  .wall 3 1 400,
  .quad 0 24 (-9) (-5) (-23) 50 1 6,
  .quad 3 15 14 (-10) (-18) 50 20 17,
  .quad 4 0 0 (-4) (-24) 50 1250 11,
  .quad 0 29 5 12 (-19) 50 1 7,
  .quad 4 0 0 (-12) 16 50 1250 11,
  .quad 3 14 14 (-10) 18 50 48 41,
  .quad 2 23 (-9) 23 8 50 1 1,
  .quad 0 28 7 4 (-23) 50 1 6,
  .quad 2 22 (-9) 18 18 50 1 1,
  .quad 4 0 0 (-16) (-8) 50 2500 19,
  .quad 2 18 (-13) (-9) 20 50 8 7,
  .quad 0 24 8 (-5) (-23) 50 5 29,
  .quad 4 0 0 (-17) 0 50 3125 23,
  .quad 0 28 (-6) 5 (-23) 50 1 6,
  .quad 2 28 (-7) 8 22 50 25 26,
  .quad 0 25 8 (-3) 23 50 1 6,
  .wall 2 1 267,
  .quad 0 26 0 (-3) (-24) 50 1 6,
  .quad 0 22 8 24 7 50 1 6,
  .quad 0 25 0 22 (-11) 50 20 121,
  .quad 3 16 16 (-17) (-3) 50 8 7,
  .quad 4 0 0 (-12) (-16) 50 1250 11,
  .quad 0 24 (-8) (-4) 23 50 1 6,
  .quad 0 28 4 16 17 50 1 8,
  .quad 3 26 8 1 23 50 1 1,
  .quad 3 22 9 18 18 50 1 1,
  .quad 0 25 (-8) (-3) 23 50 1 6,
  .quad 4 0 0 (-16) 8 50 2500 19,
  .quad 3 27 8 7 22 50 80 81,
  .quad 0 24 8 (-5) 23 50 5 29,
  .quad 0 29 0 22 7 50 20 121,
  .quad 2 16 (-16) (-17) 3 50 8 7,
  .quad 3 15 15 (-17) 9 50 40 33,
  .quad 0 26 (-8) (-1) 23 50 1 6,
  .wall 4 1 400,
  .quad 0 24 (-9) (-5) 23 50 1 6,
  .quad 0 22 (-8) 24 (-7) 50 1 6,
  .quad 0 18 6 26 (-2) 50 4 21,
  .quad 2 23 (-9) (-5) 23 50 1 1,
  .quad 2 16 (-10) 26 (-2) 50 16 15,
  .quad 0 24 (-8) (-4) (-24) 50 2 11,
  .quad 0 26 6 (-2) (-24) 50 2 11,
  .quad 3 26 8 0 (-23) 50 60 61,
  .quad 2 27 (-3) 20 (-20) 50 16 19,
  .quad 2 24 (-8) (-4) (-24) 50 1 1,
  .quad 0 26 6 (-2) 24 50 2 11,
  .quad 0 28 7 4 23 50 1 6,
  .quad 3 23 8 (-5) (-24) 50 1 1,
  .quad 0 28 (-6) 5 23 50 1 6,
  .quad 0 29 (-4) 14 (-18) 50 1 7,
  .quad 0 26 (-8) (-2) (-23) 50 1 6
]

private def polarPartWits : List FacetWit := [
  .wall 0 1 400,
  .quad 2 15 (-15) (-10) 18 50 16 13,
  .quad 3 9 13 26 0 50 8 7,
  .quad 0 (-7) (-9) 27 0 50 1 5,
  .quad 4 0 0 (-12) 17 50 625 6,
  .quad 0 (-1) 11 27 0 50 1 5,
  .quad 3 26 5 (-3) 27 50 60 67,
  .wall 2 1 267,
  .quad 0 17 (-7) 26 0 50 4 21,
  .quad 0 25 0 22 11 50 20 121,
  .quad 0 (-10) 8 27 0 50 1 5,
  .quad 1 (-24) (-1) 26 0 50 1 5,
  .quad 1 (-29) 0 (-10) 18 50 1 5,
  .quad 0 (-16) (-12) (-2) 25 50 25 133,
  .wall 1 1 267,
  .quad 0 17 7 26 0 50 4 21,
  .quad 0 (-10) 13 22 11 50 1 6,
  .quad 4 0 0 (-6) 23 50 625 6,
  .quad 0 (-15) (-13) 19 15 50 1 7,
  .quad 0 (-16) (-6) 27 0 50 1 5,
  .quad 0 (-21) 10 (-2) 24 50 1 6,
  .wall 4 1 200,
  .quad 0 (-19) 5 26 0 50 4 21,
  .quad 2 26 (-5) (-3) 27 50 60 67,
  .quad 0 0 (-11) 27 0 50 50 247,
  .quad 2 15 (-11) 27 0 50 100 93,
  .quad 0 17 0 27 0 50 1 5,
  .quad 3 15 15 (-10) 18 50 16 13
]

private theorem sidePartWits_ok : checkFacetWits 0 sidePartCert.facets.toList sidePartWits = true := by
  decide +kernel

private theorem polarPartWits_ok : checkFacetWits 3 polarPartCert.facets.toList polarPartWits = true := by
  decide +kernel



/-! ## Main Theorems -/

private lemma sidePart_diam_sq {z w : R4}
    (hz : EquilateralShiftZ z) (hzp : ∀ j : Fin 5, scoreF j z ≤ scoreF 0 z)
    (hw : EquilateralShiftZ w) (hwp : ∀ j : Fin 5, scoreF j w ≤ scoreF 0 w) :
    distSqG equilateralMetric.gR4 z w ≤ 998 / 1000 :=
  sidePartCert.diam_le sidePartCert_ok
    (checkFacetWits_sound sidePartWits_ok hz hzp)
    (checkFacetWits_sound sidePartWits_ok hw hwp)

private lemma polarPart_diam_sq {z w : R4}
    (hz : EquilateralShiftZ z) (hzp : ∀ j : Fin 5, scoreF j z ≤ scoreF 3 z)
    (hw : EquilateralShiftZ w) (hwp : ∀ j : Fin 5, scoreF j w ≤ scoreF 3 w) :
    distSqG equilateralMetric.gR4 z w ≤ 998 / 1000 :=
  polarPartCert.diam_le polarPartCert_ok
    (checkFacetWits_sound polarPartWits_ok hz hzp)
    (checkFacetWits_sound polarPartWits_ok hw hwp)

private lemma part_diam_sq (k : Fin 5) {z w : R4}
    (hz : EquilateralShiftZ z) (hzp : ∀ j : Fin 5, scoreF j z ≤ scoreF k z)
    (hw : EquilateralShiftZ w) (hwp : ∀ j : Fin 5, scoreF j w ≤ scoreF k w) :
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
    exact sidePart_diam_sq (rho_EquilateralShiftZ (rho_EquilateralShiftZ hz)) (hstep z hzp)
      (rho_EquilateralShiftZ (rho_EquilateralShiftZ hw)) (hstep w hwp)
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
    exact sidePart_diam_sq (rho_EquilateralShiftZ hz) (hstep z hzp) (rho_EquilateralShiftZ hw) (hstep w hwp)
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
    exact polarPart_diam_sq (tau_EquilateralShiftZ hz) (hstep z hzp) (tau_EquilateralShiftZ hw) (hstep w hwp)

/-- **Canonical Shifted 2D Jung Five-Cover**: every subset `K ⊆ EquilateralShift (6/25)` admits a 5-part
partition of Euclidean diameter at most `999/1000 < 1`. -/
theorem shifted_jung_canonical_five_cover
    (K : Set E4) (hK : ∀ x ∈ K, x ∈ EquilateralShift (6 / 25)) :
    ∃ parts : Fin 5 → Set E4,
      (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ 999 / 1000 := by
  refine ⟨fun k => {x : E4 | x ∈ EquilateralShift (6 / 25) ∧ ∀ j : Fin 5, scoreF j (toZ x) ≤ scoreF k (toZ x)},
    ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := affine_argmax_cover (by decide : 0 < 5) scoreF (toZ x)
    exact Set.mem_iUnion.mpr ⟨k, hK x hx, hk⟩
  · intro k x ⟨hx, hxp⟩ y ⟨hy, hyp⟩
    have hd2 : dist x y ^ 2 ≤ 998 / 1000 := by
      rw [dist_sq_eq_distSqG]
      exact part_diam_sq k (mem_EquilateralShiftZ_of_mem_EquilateralShift hx) hxp (mem_EquilateralShiftZ_of_mem_EquilateralShift hy) hyp
    have hnn : 0 ≤ dist x y := dist_nonneg
    nlinarith only [hd2, hnn]

/-- **General Rotated & Monotonic Shifted 2D Jung Five-Cover**:
Every subset `K ⊆ H₃(1/3)` whose orthogonal projection `(x₂, x₃)` is contained in ANY 2D disk of
squared radius `ρ² ≤ 1/3` centered at ANY point `(c₂, c₃)` with `c₂² + c₃² ≥ (6/25)²` admits a
5-part partition of Euclidean diameter at most `999/1000 < 1`. -/
theorem shifted_jung_five_cover
    (c2 c3 rho : ℝ) (hc : (6 / 25 : ℝ) ^ 2 ≤ c2 ^ 2 + c3 ^ 2) (hrho : rho ^ 2 ≤ 1 / 3)
    (K : Set E4)
    (hK : ∀ x ∈ K, ‖x‖ ^ 2 ≤ 1 / 3 ∧ (∀ i : Fin 3, dist x (equilateralContact i) ^ 2 ≤ 1) ∧
      (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2 ≤ rho ^ 2) :
    ∃ parts : Fin 5 → Set E4,
      (K ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i, dist x y ≤ 999 / 1000 := by
  set rc : ℝ := Real.sqrt (c2 ^ 2 + c3 ^ 2)
  have hrc_sq : rc ^ 2 = c2 ^ 2 + c3 ^ 2 := Real.sq_sqrt (by positivity)
  have hrc_ge : (6 / 25 : ℝ) ≤ rc := by
    have hnn : 0 ≤ rc := Real.sqrt_nonneg _
    nlinarith only [hc, hrc_sq, hnn]
  have hrc_pos : (0 : ℝ) < rc := by linarith only [hrc_ge]
  have hrc_ne : rc ≠ 0 := ne_of_gt hrc_pos
  let rotV : E4 → E4 := fun x =>
    mk4 (x 0) (x 1) ((c2 * x 2 + c3 * x 3) / rc) ((-c3 * x 2 + c2 * x 3) / rc)
  have hrot_dist : ∀ x y : E4, dist (rotV x) (rotV y) = dist x y := by
    intro x y
    have hsq : dist (rotV x) (rotV y) ^ 2 = dist x y ^ 2 := by
      rw [dist_eq_norm_sub, dist_eq_norm_sub, norm_sq_eq_four, norm_sq_eq_four]
      simp only [PiLp.sub_apply, rotV, mk4_0, mk4_1, mk4_2, mk4_3]
      have h23 : ((c2 * x 2 + c3 * x 3) / rc - (c2 * y 2 + c3 * y 3) / rc) ^ 2 +
          ((-c3 * x 2 + c2 * x 3) / rc - (-c3 * y 2 + c2 * y 3) / rc) ^ 2 =
          (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 := by
        field_simp [hrc_ne]
        rw [hrc_sq]
        ring
      linarith only [h23]
    nlinarith only [dist_nonneg (x := rotV x) (y := rotV y), dist_nonneg (x := x) (y := y), hsq]
  have hrot_mem : ∀ x ∈ K, rotV x ∈ EquilateralShift (6 / 25) := by
    intro x hx
    obtain ⟨hnorm, hdist, hdisk⟩ := hK x hx
    have hv_eq : ((c2 * x 2 + c3 * x 3) / rc) ^ 2 + ((-c3 * x 2 + c2 * x 3) / rc) ^ 2 =
        x 2 ^ 2 + x 3 ^ 2 := by
      field_simp [hrc_ne]
      rw [hrc_sq]
      ring
    have hnorm_rot : ‖rotV x‖ ^ 2 ≤ 1 / 3 := by
      rw [norm_sq_eq_four] at hnorm ⊢
      simp only [rotV, mk4_0, mk4_1, mk4_2, mk4_3]
      linarith only [hnorm, hv_eq]
    have hdist_rot : ∀ i : Fin 3, dist (rotV x) (equilateralContact i) ^ 2 ≤ 1 := by
      have hfix0 : (equilateralContact 0) 2 = 0 ∧ (equilateralContact 0) 3 = 0 := by simp [equilateralContact, mk4_2, mk4_3]
      have hfix1 : (equilateralContact 1) 2 = 0 ∧ (equilateralContact 1) 3 = 0 := by simp [equilateralContact, mk4_2, mk4_3]
      have hfix2 : (equilateralContact 2) 2 = 0 ∧ (equilateralContact 2) 3 = 0 := by simp [equilateralContact, mk4_2, mk4_3]
      have hfix : ∀ i : Fin 3, (equilateralContact i) 2 = 0 ∧ (equilateralContact i) 3 = 0 := by
        intro i
        match i with
        | ⟨0, _⟩ => exact hfix0
        | ⟨1, _⟩ => exact hfix1
        | ⟨2, _⟩ => exact hfix2
      intro i
      have hi := hdist i
      obtain ⟨h2, h3⟩ := hfix i
      rw [dist_eq_norm_sub, norm_sq_eq_four] at hi ⊢
      simp only [PiLp.sub_apply, rotV, mk4_0, mk4_1, mk4_2, mk4_3, h2, h3, sub_zero] at hi ⊢
      linarith only [hi, hv_eq]
    have hshift_rc : ((c2 * x 2 + c3 * x 3) / rc - rc) ^ 2 +
        ((-c3 * x 2 + c2 * x 3) / rc) ^ 2 ≤ 1 / 3 := by
      have heq : ((c2 * x 2 + c3 * x 3) / rc - rc) ^ 2 +
          ((-c3 * x 2 + c2 * x 3) / rc) ^ 2 = (x 2 - c2) ^ 2 + (x 3 - c3) ^ 2 := by
        field_simp [hrc_ne]
        rw [hrc_sq]
        ring
      linarith only [heq, hdisk, hrho]
    have hv_bound : x 2 ^ 2 + x 3 ^ 2 ≤ 1 / 3 := by
      rw [norm_sq_eq_four] at hnorm
      nlinarith only [hnorm, sq_nonneg (x 0), sq_nonneg (x 1)]
    have hshift_c0 : ((c2 * x 2 + c3 * x 3) / rc - 6 / 25) ^ 2 +
        ((-c3 * x 2 + c2 * x 3) / rc) ^ 2 ≤ 1 / 3 := by
      set v1 : ℝ := (c2 * x 2 + c3 * x 3) / rc
      set v2 : ℝ := (-c3 * x 2 + c2 * x 3) / rc
      set t : ℝ := (6 / 25 : ℝ) / rc
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := (div_le_one hrc_pos).mpr hrc_ge
      have htrc : t * rc = 6 / 25 := div_mul_cancel₀ _ hrc_ne
      have hident : (v1 - 6 / 25) ^ 2 + v2 ^ 2 =
          (1 - t) * (v1 ^ 2 + v2 ^ 2) + t * ((v1 - rc) ^ 2 + v2 ^ 2) - t * (1 - t) * rc ^ 2 := by
        rw [← htrc]; ring
      have hv12 : v1 ^ 2 + v2 ^ 2 ≤ 1 / 3 := by linarith only [hv_eq, hv_bound]
      have hdrop : 0 ≤ t * (1 - t) * rc ^ 2 :=
        mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg rc)
      have h1 : (1 - t) * (v1 ^ 2 + v2 ^ 2) ≤ (1 - t) * (1 / 3) :=
        mul_le_mul_of_nonneg_left hv12 (sub_nonneg.mpr ht1)
      have h2 : t * ((v1 - rc) ^ 2 + v2 ^ 2) ≤ t * (1 / 3) :=
        mul_le_mul_of_nonneg_left hshift_rc ht0
      linarith only [hident, h1, h2, hdrop]
    exact ⟨hnorm_rot, hdist_rot, by simp only [rotV, mk4_2, mk4_3]; exact hshift_c0⟩
  obtain ⟨parts, hcov, hdiam⟩ := shifted_jung_canonical_five_cover (rotV '' K) (by
    rintro y ⟨x, hx, rfl⟩; exact hrot_mem x hx)
  refine ⟨fun i => rotV ⁻¹' parts i, ?_, ?_⟩
  · intro x hx
    have hmem : rotV x ∈ ⋃ i, parts i := hcov ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · intro i x hx y hy
    rw [← hrot_dist x y]
    exact hdiam i (rotV x) hx (rotV y) hy

end TruthMines.BorsukLowDimension
