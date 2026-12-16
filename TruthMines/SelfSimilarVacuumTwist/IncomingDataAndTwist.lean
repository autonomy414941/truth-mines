import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TruthMines.SelfSimilarVacuumTwist.LinearizedAndIncomingData

/-!
# Double-Null Incoming Data Realization, Gauge-Invariant Axial Adjoint Annihilation, and Outgoing Twist

This module completes the formal bridge connecting the 4D Cartesian seed wave `fgAxialQuadrupoleWave`
(`g^(1)_FG`), Shlapentokh-Rothman's global `v`-shift double-null gauge (`arXiv:2205.11715`, eq. (41)),
the pure-gauge `PT`-parity structure, and the gauge-invariant axial `ℓ = 2` third-order outgoing
cone twist amplitude `32 / 99`:

1. **4D Cartesian to Double-Null Incoming Characteristic Data**:
   Contracts `fgAxialQuadrupoleWave` against the double-null frame `(∂_u, ∂_v, ∂_θ, ∂_φ)` (`t = u + v`,
   `r = v - u > 0`), applies the smooth `K`-homogeneous azimuthal coordinate shift `fgVShiftAngle` into
   Shlapentokh-Rothman's global `v`-shift double-null gauge (`g_{uu} = g_{uθ} = g_{uφ} = 0`), and proves:
   - the linearized shift `fgVDN_shiftPhi` vanishes on **both** `{v = 0}` and `{u = 0}`;
   - the linearized angular metric `fgVDN_thphi` vanishes on `{v = 0}` (round unit-sphere Dirichlet
     data on `H_in`) and equals `-2 v² sin³ θ` on `{u = 0}`;
   - the gauge-invariant incoming trace-free Neumann shear datum at `(u, v) = (-1, 0)` equals
     `-3 sin³ θ` (`= -3 ≠ 0` on the equator `θ = π / 2`).
2. **Pure-Gauge `PT`-Parity Structure and Gauge-Invariant Axial `ℓ = 2` Operators**:
   Exhibits both the 4D `PT`-even homothetic pure-gauge generator `X = P₂(z / r) K` (preserving both
   null cones `{t = ±r}`) and 1D `PT`-even axial pure-gauge triples `(β', -s β', β)`, proves pointwise
   gauge invariance of the cone twist scalar `B(s) = s h₀(s) + h₁(s)`, and proves identical pure-gauge
   annihilation of `(axialDRic03, axialDRic13, axialR23Proj)`.
3. **Zero-Boundary-Condition `axialLambdaIBP1D` Annihilation, Bianchi Source Equivalence, and `32 / 99`
   Outgoing Cone Twist Limit**:
   Proves via an exact 4-term primitive `axialAdjointPrimitive` that `axialLambdaIBP1D` annihilates
   every `C²([-1, 1])` axial triple `(h₀, h₁, h₂)` in any gauge with zero boundary assumptions,
   identifies `axialLambdaIBP1D` on any Bianchi-consistent source with the Regge–Wheeler Wronskian
   pairing `∫_{-1}^1 P₂(s) Source₂(s) ds`, rules out any `C²([-1, 1])` bi-cone axial solution for
   `fgThirdOrderAxialSource2`, and establishes via an exact second-derivative-free pointwise identity
   that any incoming `C²([-1, 1))` axial solution with vanishing boundary remainder as `s → 1⁻`
   acquires the gauge-invariant outgoing cone twist jump `lim_{s → 1⁻} (B(s) - B(-1)) = 32 / 99`.
-/

set_option autoImplicit false

namespace TruthMines.SelfSimilarVacuumTwist

/-! ## Part 1: 4D Cartesian to Global `v`-Shift Double-Null Incoming Characteristic Data -/

/-- Double-null embedding `(u, v, θ, φ) ↦ (u + v, (v - u) sin θ cos φ, (v - u) sin θ sin φ, (v - u) cos θ)`
on `{u < v}` (`t = u + v`, `r = v - u > 0`). -/
noncomputable def doubleNullEmbed (u v θ φ : ℝ) : Spacetime4 :=
  fin4Select (u + v) ((v - u) * Real.sin θ * Real.cos φ)
    ((v - u) * Real.sin θ * Real.sin φ) ((v - u) * Real.cos θ)

/-- Coordinate tangent vector `∂_u = (1, -sin θ cos φ, -sin θ sin φ, -cos θ)`. -/
noncomputable def duVec (θ φ : ℝ) : Spacetime4 :=
  fin4Select 1 (-Real.sin θ * Real.cos φ) (-Real.sin θ * Real.sin φ) (-Real.cos θ)

/-- Coordinate tangent vector `∂_v = (1, sin θ cos φ, sin θ sin φ, cos θ)`. -/
noncomputable def dvVec (θ φ : ℝ) : Spacetime4 :=
  fin4Select 1 (Real.sin θ * Real.cos φ) (Real.sin θ * Real.sin φ) (Real.cos θ)

/-- Coordinate tangent vector `∂_θ = (0, (v - u) cos θ cos φ, (v - u) cos θ sin φ, -(v - u) sin θ)`. -/
noncomputable def dthetaVec (u v θ φ : ℝ) : Spacetime4 :=
  fin4Select 0 ((v - u) * Real.cos θ * Real.cos φ)
    ((v - u) * Real.cos θ * Real.sin φ) (-(v - u) * Real.sin θ)

theorem spatialRadiusSq_doubleNullEmbed (u v θ φ : ℝ) :
    spatialRadiusSq (doubleNullEmbed u v θ φ) = (v - u) ^ 2 := by
  simp only [spatialRadiusSq, doubleNullEmbed,
    fin4Select_one, fin4Select_two, fin4Select_three]
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc
    ((v - u) * Real.sin θ * Real.cos φ) ^ 2 +
        ((v - u) * Real.sin θ * Real.sin φ) ^ 2 +
        ((v - u) * Real.cos θ) ^ 2
      = (v - u) ^ 2 * Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) +
          (v - u) ^ 2 * Real.cos θ ^ 2 := by ring
    _ = (v - u) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [hcs]; ring
    _ = (v - u) ^ 2 := by rw [hsc]; ring

theorem spatialRadius_doubleNullEmbed {u v : ℝ} (huv : u < v) (θ φ : ℝ) :
    spatialRadius (doubleNullEmbed u v θ φ) = v - u := by
  unfold spatialRadius
  rw [spatialRadiusSq_doubleNullEmbed]
  exact Real.sqrt_sq (le_of_lt (sub_pos.mpr huv))

theorem bilinearEval_fgAxialQuadrupoleWave (x vec1 vec2 : Spacetime4) :
    bilinearEval (fgAxialQuadrupoleWave x) vec1 vec2 =
      ((∑ μ : Fin 4, vec1 μ * fgWaveFactor1Num μ x) * (∑ ν : Fin 4, azimCoord ν x * vec2 ν) +
        (∑ μ : Fin 4, vec1 μ * azimCoord μ x) * (∑ ν : Fin 4, fgWaveFactor1Num ν x * vec2 ν)) /
        (2 * spatialRadius x ^ 5) := by
  unfold bilinearEval
  simp only [Fin.sum_univ_four, fgAxialQuadrupoleWave_eq_num_div, fgQuadrupoleNum]
  ring

private theorem azimCoord_dot_azimuthalKilling (u v θ φ : ℝ) :
    (∑ ν : Fin 4, azimCoord ν (doubleNullEmbed u v θ φ) *
      azimuthalKillingVec (doubleNullEmbed u v θ φ) ν) =
      (v - u) ^ 2 * Real.sin θ ^ 2 := by
  simp_rw [azimuthalKillingVec_eq_azimCoord]
  simp only [Fin.sum_univ_four, azimCoord, doubleNullEmbed,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  calc
    _ = (v - u) ^ 2 * Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = (v - u) ^ 2 * Real.sin θ ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring

private theorem du_dot_azimCoord (u v θ φ : ℝ) :
    (∑ μ : Fin 4, duVec θ φ μ * azimCoord μ (doubleNullEmbed u v θ φ)) = 0 ∧
    (∑ ν : Fin 4, azimCoord ν (doubleNullEmbed u v θ φ) * duVec θ φ ν) = 0 := by
  constructor <;>
    (simp only [Fin.sum_univ_four, azimCoord, doubleNullEmbed, duVec,
       fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
     ring)

private theorem dv_dot_azimCoord (u v θ φ : ℝ) :
    (∑ μ : Fin 4, dvVec θ φ μ * azimCoord μ (doubleNullEmbed u v θ φ)) = 0 := by
  simp only [Fin.sum_univ_four, azimCoord, doubleNullEmbed, dvVec,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  ring

private theorem dtheta_dot_azimCoord (u v θ φ : ℝ) :
    (∑ μ : Fin 4, dthetaVec u v θ φ μ * azimCoord μ (doubleNullEmbed u v θ φ)) = 0 ∧
    (∑ ν : Fin 4, azimCoord ν (doubleNullEmbed u v θ φ) * dthetaVec u v θ φ ν) = 0 := by
  constructor <;>
    (simp only [Fin.sum_univ_four, azimCoord, doubleNullEmbed, dthetaVec,
       fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
     ring)

private theorem du_dot_fgWaveFactor1Num (u v θ φ : ℝ) :
    (∑ μ : Fin 4, duVec θ φ μ * fgWaveFactor1Num μ (doubleNullEmbed u v θ φ)) =
      -12 * v * (u ^ 2 - 2 * u * v - v ^ 2) * (v - u) * Real.cos θ := by
  simp only [Fin.sum_univ_four, fgWaveFactor1Num, fgPolyA, fgPolyB,
    spatialRadiusSq_doubleNullEmbed,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  simp only [doubleNullEmbed, duVec,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  calc
    _ = 3 * (v - u) * Real.cos θ *
          ((u + v) * ((u + v) ^ 2 + (v - u) ^ 2) +
            (3 * (u + v) ^ 2 - (v - u) ^ 2) * (v - u) *
              (Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2)) := by
      ring
    _ = 3 * (v - u) * Real.cos θ *
          ((u + v) * ((u + v) ^ 2 + (v - u) ^ 2) +
            (3 * (u + v) ^ 2 - (v - u) ^ 2) * (v - u) *
              (Real.sin θ ^ 2 + Real.cos θ ^ 2)) := by
      rw [Real.cos_sq_add_sin_sq, mul_one]
    _ = -12 * v * (u ^ 2 - 2 * u * v - v ^ 2) * (v - u) * Real.cos θ := by
      rw [Real.sin_sq_add_cos_sq]
      ring

private theorem dv_dot_fgWaveFactor1Num (u v θ φ : ℝ) :
    (∑ μ : Fin 4, dvVec θ φ μ * fgWaveFactor1Num μ (doubleNullEmbed u v θ φ)) =
      12 * u * (u ^ 2 + 2 * u * v - v ^ 2) * (v - u) * Real.cos θ := by
  simp only [Fin.sum_univ_four, fgWaveFactor1Num, fgPolyA, fgPolyB,
    spatialRadiusSq_doubleNullEmbed,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  simp only [doubleNullEmbed, dvVec,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  calc
    _ = 3 * (v - u) * Real.cos θ *
          ((u + v) * ((u + v) ^ 2 + (v - u) ^ 2) -
            (3 * (u + v) ^ 2 - (v - u) ^ 2) * (v - u) *
              (Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2)) := by
      ring
    _ = 3 * (v - u) * Real.cos θ *
          ((u + v) * ((u + v) ^ 2 + (v - u) ^ 2) -
            (3 * (u + v) ^ 2 - (v - u) ^ 2) * (v - u) *
              (Real.sin θ ^ 2 + Real.cos θ ^ 2)) := by
      rw [Real.cos_sq_add_sin_sq, mul_one]
    _ = 12 * u * (u ^ 2 + 2 * u * v - v ^ 2) * (v - u) * Real.cos θ := by
      rw [Real.sin_sq_add_cos_sq]
      ring

private theorem dtheta_dot_fgWaveFactor1Num (u v θ φ : ℝ) :
    (∑ μ : Fin 4, dthetaVec u v θ φ μ * fgWaveFactor1Num μ (doubleNullEmbed u v θ φ)) = 0 := by
  simp only [Fin.sum_univ_four, fgWaveFactor1Num, fgPolyA, fgPolyB,
    spatialRadiusSq_doubleNullEmbed,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  simp only [doubleNullEmbed, dthetaVec,
    fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
  calc
    _ = -3 * (v - u) ^ 3 * (3 * (u + v) ^ 2 - (v - u) ^ 2) * Real.sin θ * Real.cos θ ^ 2 *
          ((Real.cos φ ^ 2 + Real.sin φ ^ 2) - 1) := by
      ring
    _ = 0 := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Raw Cartesian-gauge double-null component `g^(1)_{uφ}(u, v, θ)` of `fgAxialQuadrupoleWave`. -/
noncomputable def fgDoubleNullRaw_uphi (u v θ : ℝ) : ℝ :=
  -6 * v * (u ^ 2 - 2 * u * v - v ^ 2) * Real.sin θ ^ 2 * Real.cos θ / (v - u) ^ 2

/-- Raw Cartesian-gauge double-null component `g^(1)_{vφ}(u, v, θ)` of `fgAxialQuadrupoleWave`. -/
noncomputable def fgDoubleNullRaw_vphi (u v θ : ℝ) : ℝ :=
  6 * u * (u ^ 2 + 2 * u * v - v ^ 2) * Real.sin θ ^ 2 * Real.cos θ / (v - u) ^ 2

/-- Exact contraction `(g^(1)_FG)_{uφ}` from the 4D Cartesian tensor `fgAxialQuadrupoleWave`. -/
theorem fgCartesian_contract_du_dphi {u v : ℝ} (huv : u < v) (θ φ : ℝ) :
    bilinearEval (fgAxialQuadrupoleWave (doubleNullEmbed u v θ φ)) (duVec θ φ)
      (azimuthalKillingVec (doubleNullEmbed u v θ φ)) = fgDoubleNullRaw_uphi u v θ := by
  have hr : v - u ≠ 0 := ne_of_gt (sub_pos.mpr huv)
  rw [bilinearEval_fgAxialQuadrupoleWave, spatialRadius_doubleNullEmbed huv,
    du_dot_fgWaveFactor1Num, azimCoord_dot_azimuthalKilling, (du_dot_azimCoord u v θ φ).1,
    zero_mul, add_zero]
  unfold fgDoubleNullRaw_uphi
  field_simp [hr]
  ring

/-- Exact contraction `(g^(1)_FG)_{vφ}` from the 4D Cartesian tensor `fgAxialQuadrupoleWave`. -/
theorem fgCartesian_contract_dv_dphi {u v : ℝ} (huv : u < v) (θ φ : ℝ) :
    bilinearEval (fgAxialQuadrupoleWave (doubleNullEmbed u v θ φ)) (dvVec θ φ)
      (azimuthalKillingVec (doubleNullEmbed u v θ φ)) = fgDoubleNullRaw_vphi u v θ := by
  have hr : v - u ≠ 0 := ne_of_gt (sub_pos.mpr huv)
  rw [bilinearEval_fgAxialQuadrupoleWave, spatialRadius_doubleNullEmbed huv,
    dv_dot_fgWaveFactor1Num, azimCoord_dot_azimuthalKilling, dv_dot_azimCoord,
    zero_mul, add_zero]
  unfold fgDoubleNullRaw_vphi
  field_simp [hr]
  ring

/-- Vanishing raw Cartesian double-null contractions `(g^(1)_FG)_{θφ} = 0`, `(g^(1)_FG)_{uu} = 0`,
and `(g^(1)_FG)_{uθ} = 0`. -/
theorem fgCartesian_contract_dtheta_dphi {u v : ℝ} (_huv : u < v) (θ φ : ℝ) :
    bilinearEval (fgAxialQuadrupoleWave (doubleNullEmbed u v θ φ)) (dthetaVec u v θ φ)
      (azimuthalKillingVec (doubleNullEmbed u v θ φ)) = 0 := by
  rw [bilinearEval_fgAxialQuadrupoleWave, dtheta_dot_fgWaveFactor1Num,
    (dtheta_dot_azimCoord u v θ φ).1]
  ring

theorem fgCartesian_contract_du_du {u v : ℝ} (_huv : u < v) (θ φ : ℝ) :
    bilinearEval (fgAxialQuadrupoleWave (doubleNullEmbed u v θ φ)) (duVec θ φ) (duVec θ φ) = 0 := by
  rw [bilinearEval_fgAxialQuadrupoleWave, (du_dot_azimCoord u v θ φ).1,
    (du_dot_azimCoord u v θ φ).2, mul_zero, zero_mul, add_zero, zero_div]

theorem fgCartesian_contract_du_dtheta {u v : ℝ} (_huv : u < v) (θ φ : ℝ) :
    bilinearEval (fgAxialQuadrupoleWave (doubleNullEmbed u v θ φ)) (duVec θ φ)
      (dthetaVec u v θ φ) = 0 := by
  rw [bilinearEval_fgAxialQuadrupoleWave, (du_dot_azimCoord u v θ φ).1,
    (dtheta_dot_azimCoord u v θ φ).2, mul_zero, zero_mul, add_zero, zero_div]

/-- Smooth `K`-homogeneous azimuthal shift `φ ↦ φ + ε fgVShiftAngle(u, v, θ)` transforming
`η + ε g^(1)_FG` into Shlapentokh-Rothman's global `v`-shift double-null gauge (`arXiv:2205.11715`,
eq. (41), `g_{uu} = g_{uθ} = g_{uφ} = 0`) across `{u < v}`. -/
noncomputable def fgVShiftAngle (u v θ : ℝ) : ℝ :=
  2 * v * (3 * u ^ 2 - 6 * u * v + v ^ 2) * Real.cos θ / (v - u) ^ 3

/-- Transformed `v`-shift double-null angular metric component `g^(1),vDN_{θφ}(u, v, θ)`. -/
noncomputable def fgVDN_thphi (u v θ : ℝ) : ℝ :=
  -2 * v * (3 * u ^ 2 - 6 * u * v + v ^ 2) * Real.sin θ ^ 3 / (v - u)

/-- Transformed `v`-shift double-null shift component `b_1^φ(u, v, θ) = -g^(1),vDN_{vφ} / (r² sin² θ)`. -/
noncomputable def fgVDN_shiftPhi (u v θ : ℝ) : ℝ :=
  -24 * u ^ 2 * v * Real.cos θ / (v - u) ^ 4

/-- Exact `g^(1),vDN_{uφ} = 0` gauge condition across `{u < v}`. -/
theorem fgVDN_uphi_eq_zero {u v : ℝ} (huv : u < v) (θ : ℝ) :
    fgDoubleNullRaw_uphi u v θ +
      (v - u) ^ 2 * Real.sin θ ^ 2 * deriv (fun u' => fgVShiftAngle u' v θ) u = 0 := by
  have hr : v - u ≠ 0 := ne_of_gt (sub_pos.mpr huv)
  have hnum : HasDerivAt (fun u' : ℝ => 2 * v * (3 * u' ^ 2 - 6 * u' * v + v ^ 2) * Real.cos θ)
      (2 * v * (6 * u - 6 * v) * Real.cos θ) u := by
    have h1 : HasDerivAt (fun u' : ℝ => 3 * u' ^ 2) (6 * u) u :=
      ((hasDerivAt_pow 2 u).const_mul 3).congr_deriv (by norm_num; ring)
    have h2 : HasDerivAt (fun u' : ℝ => 6 * u' * v) (6 * v) u :=
      (((hasDerivAt_id u).const_mul 6).mul_const v).congr_deriv (by ring)
    have hq : HasDerivAt (fun u' : ℝ => 3 * u' ^ 2 - 6 * u' * v + v ^ 2) (6 * u - 6 * v) u :=
      (h1.sub h2).add_const (v ^ 2)
    exact (hq.const_mul (2 * v)).mul_const (Real.cos θ)
  have hden : HasDerivAt (fun u' : ℝ => (v - u') ^ 3) (3 * (v - u) ^ 2 * (-1)) u := by
    have hsub : HasDerivAt (fun u' : ℝ => v - u') (-1) u :=
      ((hasDerivAt_const u v).sub (hasDerivAt_id u)).congr_deriv (by ring)
    exact (hsub.pow 3).congr_deriv (by norm_num)
  have hden_ne : (v - u) ^ 3 ≠ 0 := pow_ne_zero 3 hr
  have hd : deriv (fun u' => fgVShiftAngle u' v θ) u =
      ((2 * v * (6 * u - 6 * v) * Real.cos θ) * (v - u) ^ 3 -
        (2 * v * (3 * u ^ 2 - 6 * u * v + v ^ 2) * Real.cos θ) * (3 * (v - u) ^ 2 * (-1))) /
        ((v - u) ^ 3) ^ 2 := by
    unfold fgVShiftAngle
    exact (hnum.div hden hden_ne).deriv
  rw [hd]
  unfold fgDoubleNullRaw_uphi
  field_simp [hr]
  ring

/-- Exact `g^(1),vDN_{vφ}` transformation formula and induced shift `fgVDN_shiftPhi` across `{u < v}`. -/
theorem fgVDN_vphi_eq {u v : ℝ} (huv : u < v) (θ : ℝ) :
    fgDoubleNullRaw_vphi u v θ +
      (v - u) ^ 2 * Real.sin θ ^ 2 * deriv (fun v' => fgVShiftAngle u v' θ) v =
      -(v - u) ^ 2 * Real.sin θ ^ 2 * fgVDN_shiftPhi u v θ := by
  have hr : v - u ≠ 0 := ne_of_gt (sub_pos.mpr huv)
  have hnum : HasDerivAt (fun v' : ℝ => 2 * v' * (3 * u ^ 2 - 6 * u * v' + v' ^ 2) * Real.cos θ)
      ((6 * u ^ 2 - 24 * u * v + 6 * v ^ 2) * Real.cos θ) v := by
    have hpoly : (fun v' : ℝ => 2 * v' * (3 * u ^ 2 - 6 * u * v' + v' ^ 2) * Real.cos θ) =
        fun v' : ℝ => ((6 * u ^ 2) * v' - (12 * u) * v' ^ 2 + 2 * v' ^ 3) * Real.cos θ := by
      funext v'; ring
    rw [hpoly]
    have h1 : HasDerivAt (fun v' : ℝ => (6 * u ^ 2) * v') (6 * u ^ 2) v :=
      ((hasDerivAt_id v).const_mul (6 * u ^ 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun v' : ℝ => (12 * u) * v' ^ 2) (24 * u * v) v :=
      ((hasDerivAt_pow 2 v).const_mul (12 * u)).congr_deriv (by norm_num; ring)
    have h3 : HasDerivAt (fun v' : ℝ => 2 * v' ^ 3) (6 * v ^ 2) v :=
      ((hasDerivAt_pow 3 v).const_mul 2).congr_deriv (by norm_num; ring)
    exact ((h1.sub h2).add h3).mul_const (Real.cos θ)
  have hden : HasDerivAt (fun v' : ℝ => (v' - u) ^ 3) (3 * (v - u) ^ 2) v := by
    have hsub : HasDerivAt (fun v' : ℝ => v' - u) 1 v := (hasDerivAt_id v).sub_const u
    exact (hsub.pow 3).congr_deriv (by norm_num)
  have hden_ne : (v - u) ^ 3 ≠ 0 := pow_ne_zero 3 hr
  have hd : deriv (fun v' => fgVShiftAngle u v' θ) v =
      (((6 * u ^ 2 - 24 * u * v + 6 * v ^ 2) * Real.cos θ) * (v - u) ^ 3 -
        (2 * v * (3 * u ^ 2 - 6 * u * v + v ^ 2) * Real.cos θ) * (3 * (v - u) ^ 2)) /
        ((v - u) ^ 3) ^ 2 := by
    unfold fgVShiftAngle
    exact (hnum.div hden hden_ne).deriv
  rw [hd]
  unfold fgDoubleNullRaw_vphi fgVDN_shiftPhi
  field_simp [hr]
  ring

/-- Exact `g^(1),vDN_{θφ}` transformation formula across `{u < v}`. -/
theorem fgVDN_thphi_eq {u v : ℝ} (huv : u < v) (θ : ℝ) :
    (v - u) ^ 2 * Real.sin θ ^ 2 * deriv (fun θ' => fgVShiftAngle u v θ') θ =
      fgVDN_thphi u v θ := by
  have hr : v - u ≠ 0 := ne_of_gt (sub_pos.mpr huv)
  have hd : deriv (fun θ' => fgVShiftAngle u v θ') θ =
      (2 * v * (3 * u ^ 2 - 6 * u * v + v ^ 2) / (v - u) ^ 3) * (-Real.sin θ) := by
    have hfun : (fun θ' => fgVShiftAngle u v θ') =
        fun θ' => (2 * v * (3 * u ^ 2 - 6 * u * v + v ^ 2) / (v - u) ^ 3) * Real.cos θ' := by
      funext θ'; unfold fgVShiftAngle; ring
    rw [hfun]
    exact ((Real.hasDerivAt_cos θ).const_mul _).deriv
  rw [hd]
  unfold fgVDN_thphi
  field_simp [hr]

/-- In Shlapentokh-Rothman's global `v`-shift double-null gauge, `fgVDN_shiftPhi` vanishes on
**both** the incoming null cone `{v = 0}` and the outgoing null cone `{u = 0}`, while
`fgVDN_thphi` vanishes on `{v = 0}` (exact round unit-sphere Dirichlet metric on `H_in`) and
equals `-2 v² sin³ θ` on `{u = 0}`. -/
theorem fgVDN_cone_boundary_traces (u v θ : ℝ) :
    fgVDN_shiftPhi u 0 θ = 0 ∧
    fgVDN_shiftPhi 0 v θ = 0 ∧
    fgVDN_thphi u 0 θ = 0 ∧
    (0 < v → fgVDN_thphi 0 v θ = -2 * v ^ 2 * Real.sin θ ^ 3) := by
  refine ⟨by simp [fgVDN_shiftPhi], by simp [fgVDN_shiftPhi], by simp [fgVDN_thphi], ?_⟩
  intro hv
  have hv_ne : v ≠ 0 := ne_of_gt hv
  unfold fgVDN_thphi
  field_simp [hv_ne]
  ring

/-- Non-zero smooth incoming trace-free Neumann shear datum (`arXiv:2205.11715`, Corollary 6.1)
induced by `fgAxialQuadrupoleWave` on the unit incoming sphere `(u, v) = (-1, 0)`:
`χ̂^(1)_{θφ}|_{(-1, 0)} = -3 sin³ θ`, taking value `-3 ≠ 0` on the equator `θ = π / 2`. -/
theorem fgVDN_incoming_neumann_shear_eq (θ : ℝ) :
    (1 / 2 : ℝ) * (deriv (fun v' => fgVDN_thphi (-1) v' θ) 0 +
      Real.sin θ ^ 2 * deriv (fun θ' => fgVDN_shiftPhi (-1) 0 θ') θ) =
      -3 * Real.sin θ ^ 3 := by
  have hnum : HasDerivAt
      (fun v' : ℝ => -2 * v' * (3 * (-1 : ℝ) ^ 2 - 6 * (-1 : ℝ) * v' + v' ^ 2) * Real.sin θ ^ 3)
      (-6 * Real.sin θ ^ 3) 0 := by
    have hpoly :
        (fun v' : ℝ => -2 * v' * (3 * (-1 : ℝ) ^ 2 - 6 * (-1 : ℝ) * v' + v' ^ 2) * Real.sin θ ^ 3) =
        fun v' : ℝ => (-6 * v' - 12 * v' ^ 2 - 2 * v' ^ 3) * Real.sin θ ^ 3 := by
      funext v'; ring
    rw [hpoly]
    have h1 : HasDerivAt (fun v' : ℝ => -6 * v') (-6) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (-6)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun v' : ℝ => 12 * v' ^ 2) 0 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 12).congr_deriv (by norm_num)
    have h3 : HasDerivAt (fun v' : ℝ => 2 * v' ^ 3) 0 0 :=
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 2).congr_deriv (by norm_num)
    exact (((h1.sub h2).sub h3).mul_const (Real.sin θ ^ 3)).congr_deriv (by ring)
  have hden : HasDerivAt (fun v' : ℝ => v' - (-1 : ℝ)) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).sub_const (-1 : ℝ)
  have hd1 : deriv (fun v' => fgVDN_thphi (-1) v' θ) 0 = -6 * Real.sin θ ^ 3 := by
    unfold fgVDN_thphi
    exact ((hnum.div hden (by norm_num)).congr_deriv (by norm_num)).deriv
  have hd2 : deriv (fun θ' => fgVDN_shiftPhi (-1) 0 θ') θ = 0 := by
    have hzero : (fun θ' => fgVDN_shiftPhi (-1) 0 θ') = fun _ => 0 := by
      funext θ'; simp [fgVDN_shiftPhi]
    rw [hzero, deriv_const]
  rw [hd1, hd2]
  ring

theorem fgVDN_incoming_neumann_shear_equator_ne_zero :
    -3 * Real.sin (Real.pi / 2) ^ 3 = (-3 : ℝ) ∧ (-3 : ℝ) ≠ 0 := by
  rw [Real.sin_pi_div_two]
  norm_num

/-! ## Part 2: Pure-Gauge `PT`-Parity Structure and Gauge-Invariant Axial `ℓ = 2` Operators -/

/-- 4D polar `ℓ = 2` homothetic pure-gauge generator `X(x) = P₂(x₃ / r) K(x)` on `{r > 0}`.
Since `X(-x) = -X(x)` is `PT`-odd while first derivatives flip sign under `x ↦ -x`, the pure-gauge
linearized solution `h = L_X η` is **`PT`-even** (`h(-x) = +h(x)`) and preserves both null cones
`{t = -r}` and `{t = +r}` because `X` is proportional to the cone-tangent homothetic generator `K`. -/
noncomputable def polarHomotheticGaugeVec (x : Spacetime4) : Spacetime4 :=
  ((3 * x 3 ^ 2 - spatialRadiusSq x) / (2 * spatialRadiusSq x)) • homotheticVec x

theorem polarHomotheticGaugeVec_neg (x : Spacetime4) :
    polarHomotheticGaugeVec (-x) = -polarHomotheticGaugeVec x := by
  ext μ
  dsimp [polarHomotheticGaugeVec, homotheticVec, spatialRadiusSq]
  ring

/-- `polarHomotheticGaugeVec` is null-orthogonal (`η(K, X) = 0`) everywhere on both
`IncomingNullCone` and `OutgoingNullCone`, hence tangent to both null hypersurfaces. -/
theorem polarHomotheticGaugeVec_tangent_incomingCone {x : Spacetime4}
    (hx : x ∈ IncomingNullCone) :
    bilinearEval minkowskiMetric (homotheticVec x) (polarHomotheticGaugeVec x) = 0 := by
  rcases hx with ⟨hr, ht⟩
  have hsq : x 0 ^ 2 = spatialRadiusSq x := by
    rw [ht, neg_sq, spatialRadius, Real.sq_sqrt (le_of_lt hr)]
  unfold bilinearEval polarHomotheticGaugeVec
  simp [Fin.sum_univ_four, minkowskiMetric, homotheticVec]
  have hcone : -x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 0 := by
    unfold spatialRadiusSq at hsq; linarith
  calc
    _ = ((3 * x 3 ^ 2 - spatialRadiusSq x) / (2 * spatialRadiusSq x)) *
          (-x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by ring
    _ = 0 := by rw [hcone, mul_zero]

theorem polarHomotheticGaugeVec_tangent_outgoingCone {x : Spacetime4}
    (hx : x ∈ OutgoingNullCone) :
    bilinearEval minkowskiMetric (homotheticVec x) (polarHomotheticGaugeVec x) = 0 := by
  rcases hx with ⟨hr, ht⟩
  have hsq : x 0 ^ 2 = spatialRadiusSq x := by
    rw [ht, spatialRadius, Real.sq_sqrt (le_of_lt hr)]
  unfold bilinearEval polarHomotheticGaugeVec
  simp [Fin.sum_univ_four, minkowskiMetric, homotheticVec]
  have hcone : -x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 0 := by
    unfold spatialRadiusSq at hsq; linarith
  calc
    _ = ((3 * x 3 ^ 2 - spatialRadiusSq x) / (2 * spatialRadiusSq x)) *
          (-x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by ring
    _ = 0 := by rw [hcone, mul_zero]

/-- Gauge-invariant axial `ℓ = 2` cone twist scalar `B(s) = s h₀(s) + h₁(s)` (`= g(K, ∂_φ) / (r² S₂(θ))`). -/
def axialConeTwist (h₀ h₁ : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * h₀ s + h₁ s

/-- Axial `ℓ = 2` linearized Ricci `(t, φ)` amplitude `R₀₃(s)` in arbitrary angular gauge `(h₀, h₁, h₂)`. -/
noncomputable def axialDRic03Explicit (h₀ d2h₀ dh₁ d2h₁ dh₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * s ^ 2 * d2h₀ s - (1 / 2 : ℝ) * s * d2h₁ s + 3 * h₀ s + dh₁ s - 2 * dh₂ s

/-- Axial `ℓ = 2` linearized Ricci `(r, φ)` amplitude `R₁₃(s)` (`= r13Proj(D Ric_η(h))(s)`). -/
noncomputable def axialDRic13Explicit (dh₀ d2h₀ h₁ d2h₁ dh₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * s * d2h₀ s + (1 / 2 : ℝ) * d2h₁ s + dh₀ s + 2 * h₁ s + 2 * s * dh₂ s

/-- Axial `ℓ = 2` `(1 - u²) ∂_u`-projected linearized Ricci amplitude `r23Proj(D Ric_η(h))(s)`. -/
noncomputable def axialR23ProjExplicit (dh₀ h₁ dh₁ d2h₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (1 - s ^ 2) * d2h₂ s + (1 / 2 : ℝ) * s * dh₁ s -
    (1 / 2 : ℝ) * h₁ s + (1 / 2 : ℝ) * dh₀ s

/-- Pointwise invariance of `axialConeTwist` under all axial diffeomorphisms
`(h₀, h₁, h₂) ↦ (h₀ + β', h₁ - s β', h₂ + β)`. -/
theorem axialConeTwist_gauge_invariant (h₀ h₁ dβ : ℝ → ℝ) (s : ℝ) :
    axialConeTwist (fun x => h₀ x + dβ x) (fun x => h₁ x - x * dβ x) s =
      axialConeTwist h₀ h₁ s := by
  unfold axialConeTwist
  ring

theorem axialConeTwist_pureGauge_eq_zero (dβ : ℝ → ℝ) (s : ℝ) :
    axialConeTwist dβ (fun x => -x * dβ x) s = 0 := by
  unfold axialConeTwist
  ring

/-- Derivative of the pure-gauge radial component `h₁(s) = -s β'(s)` and its second derivative. -/
theorem hasDerivAt_axialPureGauge_h1 {dβ d2β d3β : ℝ → ℝ} {s : ℝ}
    (hd1 : HasDerivAt dβ (d2β s) s) (hd2 : HasDerivAt d2β (d3β s) s) :
    HasDerivAt (fun x => -x * dβ x) (-dβ s - s * d2β s) s ∧
    HasDerivAt (fun x => -dβ x - x * d2β x) (-2 * d2β s - s * d3β s) s := by
  have hneg_id : HasDerivAt (fun x : ℝ => -x) (-1) s := (hasDerivAt_id s).neg
  have h1 : HasDerivAt (fun x => -x * dβ x) ((-1) * dβ s + (-s) * d2β s) s :=
    hneg_id.mul hd1
  have h2 : HasDerivAt (fun x => -dβ x - x * d2β x)
      (-d2β s - (1 * d2β s + s * d3β s)) s :=
    hd1.neg.sub ((hasDerivAt_id s).mul hd2)
  constructor
  · convert h1 using 1; ring
  · convert h2 using 1; ring

/-- Identical pure-gauge kernel vanishing `R₀₃ = R₁₃ = r23Proj = 0` for every `C³` axial gauge
potential `β(s)` (`h₀ = β'`, `h₁ = -s β'`, `h₂ = β`). -/
theorem axialDRic_pureGauge_eq_zero (dβ d2β d3β : ℝ → ℝ) (s : ℝ) :
    axialDRic03Explicit dβ d3β (fun x => -dβ x - x * d2β x)
      (fun x => -2 * d2β x - x * d3β x) dβ s = 0 ∧
    axialDRic13Explicit d2β d3β (fun x => -x * dβ x)
      (fun x => -2 * d2β x - x * d3β x) dβ s = 0 ∧
    axialR23ProjExplicit d2β (fun x => -x * dβ x)
      (fun x => -dβ x - x * d2β x) d2β s = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [axialDRic03Explicit, axialDRic13Explicit, axialR23ProjExplicit]; ring)

/-- Explicit `PT`-even cone-preserving axial pure-gauge potential `β(s) = s (1 - s²)` (`β(±1) = 0`),
whose induced metric amplitudes `h₀(s) = 1 - 3 s²` (even in `s`) and `h₁(s) = -s (1 - 3 s²)` (odd in `s`)
have the **opposite** `(t, r)`-parity to `fgAxialQuadrupoleWave`, illustrating why `PT`-parity
uniqueness applies only modulo pure gauge while gauge-invariant functionals annihilate both parities. -/
def ptEvenAxialGaugeBeta (s : ℝ) : ℝ := s * (1 - s ^ 2)
def ptEvenAxialGaugeH0 (s : ℝ) : ℝ := 1 - 3 * s ^ 2
def ptEvenAxialGaugeH1 (s : ℝ) : ℝ := -s * (1 - 3 * s ^ 2)

theorem ptEvenAxialGauge_properties (s : ℝ) :
    ptEvenAxialGaugeBeta 1 = 0 ∧
    ptEvenAxialGaugeBeta (-1) = 0 ∧
    ptEvenAxialGaugeH0 (-s) = ptEvenAxialGaugeH0 s ∧
    ptEvenAxialGaugeH1 (-s) = -ptEvenAxialGaugeH1 s ∧
    axialConeTwist ptEvenAxialGaugeH0 ptEvenAxialGaugeH1 s = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [ptEvenAxialGaugeBeta, ptEvenAxialGaugeH0, ptEvenAxialGaugeH1, axialConeTwist]; ring)

/-! ## Part 3: Zero-Boundary-Condition `axialLambdaIBP1D` Annihilation, Bianchi Source Equivalence, and `32 / 99` Outgoing Cone Twist -/

/-- 1D axial mode form of the pole-free `C²` functional `axialLambdaIBP` from `SpacetimeRicci.lean`. -/
noncomputable def axialLambdaIBP1D (r13 r23 : ℝ → ℝ) : ℝ :=
  (∫ s in (-1 : ℝ)..1,
    (legendreP2 s * r13 s + ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) * r23 s)) -
    (r23 1 + r23 (-1))

/-- Exact 4-term first-order primitive `F(s)` for the gauge-invariant axial `ℓ = 2` integrand. -/
noncomputable def axialAdjointPrimitiveExplicit (dh₀ h₁ dh₁ dh₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (s * (3 * s ^ 2 - 5) / 4) * h₁ s +
    (s * (3 * s ^ 2 - 1) / 4) * dh₀ s +
    ((3 * s ^ 2 - 1) / 4) * dh₁ s +
    ((3 * s ^ 4 - 2 * s ^ 2 - 1) / 4) * dh₂ s

theorem hasDerivAt_axialAdjointPrimitiveExplicit {dh₀ d2h₀ h₁ dh₁ d2h₁ dh₂ d2h₂ : ℝ → ℝ} {s : ℝ}
    (hdh₀ : HasDerivAt dh₀ (d2h₀ s) s)
    (hh₁ : HasDerivAt h₁ (dh₁ s) s)
    (hdh₁ : HasDerivAt dh₁ (d2h₁ s) s)
    (hdh₂ : HasDerivAt dh₂ (d2h₂ s) s) :
    HasDerivAt (axialAdjointPrimitiveExplicit dh₀ h₁ dh₁ dh₂)
      (legendreP2 s * axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂ s +
        ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
          axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ s) s := by
  unfold axialAdjointPrimitiveExplicit legendreP2 axialDRic13Explicit axialR23ProjExplicit
  have hc1 : HasDerivAt (fun x : ℝ => x * (3 * x ^ 2 - 5) / 4) ((9 * s ^ 2 - 5) / 4) s := by
    have hpoly : (fun x : ℝ => x * (3 * x ^ 2 - 5) / 4) =
        fun x : ℝ => (3 * x ^ 3 - 5 * x) / 4 := by funext x; ring
    rw [hpoly]
    have hp3 : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (9 * s ^ 2) s :=
      ((hasDerivAt_pow 3 s).const_mul 3).congr_deriv (by norm_num; ring)
    have hp1 : HasDerivAt (fun x : ℝ => 5 * x) 5 s :=
      ((hasDerivAt_id s).const_mul 5).congr_deriv (by ring)
    exact (hp3.sub hp1).div_const 4
  have hc2 : HasDerivAt (fun x : ℝ => x * (3 * x ^ 2 - 1) / 4) ((9 * s ^ 2 - 1) / 4) s := by
    have hpoly : (fun x : ℝ => x * (3 * x ^ 2 - 1) / 4) =
        fun x : ℝ => (3 * x ^ 3 - x) / 4 := by funext x; ring
    rw [hpoly]
    have hp3 : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (9 * s ^ 2) s :=
      ((hasDerivAt_pow 3 s).const_mul 3).congr_deriv (by norm_num; ring)
    exact (hp3.sub (hasDerivAt_id s)).div_const 4
  have hc3 : HasDerivAt (fun x : ℝ => (3 * x ^ 2 - 1) / 4) (3 * s / 2) s := by
    have hp2 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (6 * s) s :=
      ((hasDerivAt_pow 2 s).const_mul 3).congr_deriv (by norm_num; ring)
    exact ((hp2.sub_const 1).div_const 4).congr_deriv (by ring)
  have hc4 : HasDerivAt (fun x : ℝ => (3 * x ^ 4 - 2 * x ^ 2 - 1) / 4) (3 * s ^ 3 - s) s := by
    have hp4 : HasDerivAt (fun x : ℝ => 3 * x ^ 4) (12 * s ^ 3) s :=
      ((hasDerivAt_pow 4 s).const_mul 3).congr_deriv (by norm_num; ring)
    have hp2 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * s) s :=
      ((hasDerivAt_pow 2 s).const_mul 2).congr_deriv (by norm_num; ring)
    exact (((hp4.sub hp2).sub_const 1).div_const 4).congr_deriv (by ring)
  exact ((((hc1.mul hh₁).add (hc2.mul hdh₀)).add (hc3.mul hdh₁)).add (hc4.mul hdh₂)).congr_deriv
    (by ring)

theorem axialAdjointPrimitiveExplicit_boundary_cancel
    (dh₀ h₁ dh₁ dh₂ d2h₂ : ℝ → ℝ) :
    (axialAdjointPrimitiveExplicit dh₀ h₁ dh₁ dh₂ 1 -
      axialAdjointPrimitiveExplicit dh₀ h₁ dh₁ dh₂ (-1)) -
      (axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ 1 +
        axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ (-1)) = 0 := by
  unfold axialAdjointPrimitiveExplicit axialR23ProjExplicit
  ring

/-- **Zero-Boundary-Condition Gauge-Invariant Axial `ℓ = 2` Adjoint Annihilation**:
for every `C²([-1, 1])` axial triple `(h₀, h₁, h₂)` in **any** angular gauge (including all
`PT`-even and `PT`-odd pure-gauge modes) and with **no boundary conditions** at `s = ±1`,
`axialLambdaIBP1D` annihilates `(axialDRic13, axialR23Proj)` identically. -/
theorem axialLambdaIBP1D_annihilates_all_C2
    {dh₀ d2h₀ h₁ dh₁ d2h₁ dh₂ d2h₂ : ℝ → ℝ}
    (hdh₀ : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt dh₀ (d2h₀ s) s)
    (hh₁ : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt h₁ (dh₁ s) s)
    (hdh₁ : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt dh₁ (d2h₁ s) s)
    (hdh₂ : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt dh₂ (d2h₂ s) s)
    (hint : IntervalIntegrable
      (fun s =>
        legendreP2 s * axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂ s +
          ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
            axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ s)
      MeasureTheory.volume (-1 : ℝ) 1) :
    axialLambdaIBP1D (axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂)
      (axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂) = 0 := by
  unfold axialLambdaIBP1D
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_axialAdjointPrimitiveExplicit
      (hdh₀ s hs) (hh₁ s hs) (hdh₁ s hs) (hdh₂ s hs)) hint]
  exact axialAdjointPrimitiveExplicit_boundary_cancel dh₀ h₁ dh₁ dh₂ d2h₂

/-- Contracted linearized Bianchi relation `r23Proj_S(s) = -(1/4)(S₁₃(s) - S₀₃'(s) - s S₁₃'(s))`
for any divergence-free self-similar axial `ℓ = 2` source `(S₀₃, S₁₃)`. -/
noncomputable def axialBianchiR23ProjExplicit (dS₀₃ S₁₃ dS₁₃ : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * (S₁₃ s - dS₀₃ s - s * dS₁₃ s)

/-- Effective Regge–Wheeler `ℓ = 2` source scalar generated by `(S₀₃, S₁₃)`. -/
noncomputable def effectiveReggeWheelerSource2Explicit
    (dS₀₃ d2S₀₃ S₁₃ dS₁₃ d2S₁₃ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (3 / 2 : ℝ) * S₁₃ s - (1 / 2 : ℝ) * dS₀₃ s - (1 / 2 : ℝ) * s * dS₁₃ s -
    (1 / 4 : ℝ) * s * d2S₀₃ s - (1 / 4 : ℝ) * s ^ 2 * d2S₁₃ s

theorem axialDRic_satisfies_bianchi {h₀ dh₀ d2h₀ d3h₀ h₁ dh₁ d2h₁ d3h₁ dh₂ d2h₂ : ℝ → ℝ} {s : ℝ}
    (hh₀ : HasDerivAt h₀ (dh₀ s) s) (hd2h₀ : HasDerivAt d2h₀ (d3h₀ s) s)
    (hh₁ : HasDerivAt h₁ (dh₁ s) s) (hdh₁ : HasDerivAt dh₁ (d2h₁ s) s)
    (hd2h₁ : HasDerivAt d2h₁ (d3h₁ s) s) (hdh₂ : HasDerivAt dh₂ (d2h₂ s) s)
    (hdh₀ : HasDerivAt dh₀ (d2h₀ s) s) :
    HasDerivAt (axialDRic03Explicit h₀ d2h₀ dh₁ d2h₁ dh₂)
      (-s * d2h₀ s - (1 / 2 : ℝ) * s ^ 2 * d3h₀ s - (1 / 2 : ℝ) * d2h₁ s -
        (1 / 2 : ℝ) * s * d3h₁ s + 3 * dh₀ s + d2h₁ s - 2 * d2h₂ s) s ∧
    HasDerivAt (axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂)
      ((1 / 2 : ℝ) * d2h₀ s + (1 / 2 : ℝ) * s * d3h₀ s + (1 / 2 : ℝ) * d3h₁ s +
        d2h₀ s + 2 * dh₁ s + 2 * dh₂ s + 2 * s * d2h₂ s) s ∧
    axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ s =
      axialBianchiR23ProjExplicit
        (fun x => -x * d2h₀ x - (1 / 2 : ℝ) * x ^ 2 * d3h₀ x - (1 / 2 : ℝ) * d2h₁ x -
          (1 / 2 : ℝ) * x * d3h₁ x + 3 * dh₀ x + d2h₁ x - 2 * d2h₂ x)
        (axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂)
        (fun x => (1 / 2 : ℝ) * d2h₀ x + (1 / 2 : ℝ) * x * d3h₀ x + (1 / 2 : ℝ) * d3h₁ x +
          d2h₀ x + 2 * dh₁ x + 2 * dh₂ x + 2 * x * d2h₂ x) s := by
  refine ⟨?_, ?_, ?_⟩
  · unfold axialDRic03Explicit
    have ht1 : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x ^ 2 * d2h₀ x)
        ((-s) * d2h₀ s + (-(1 / 2 : ℝ) * s ^ 2) * d3h₀ s) s := by
      have hp : HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * x ^ 2) (-s) s :=
        ((hasDerivAt_pow 2 s).const_mul (-(1 / 2 : ℝ))).congr_deriv (by norm_num; ring)
      exact hp.mul hd2h₀
    have ht2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x * d2h₁ x)
        ((1 / 2 : ℝ) * d2h₁ s + (1 / 2 : ℝ) * s * d3h₁ s) s := by
      have hp : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x) (1 / 2 : ℝ) s :=
        ((hasDerivAt_id s).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      exact hp.mul hd2h₁
    exact ((((ht1.sub ht2).add (hh₀.const_mul 3)).add hdh₁).sub (hdh₂.const_mul 2)).congr_deriv
      (by ring)
  · unfold axialDRic13Explicit
    have ht1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x * d2h₀ x)
        ((1 / 2 : ℝ) * d2h₀ s + (1 / 2 : ℝ) * s * d3h₀ s) s := by
      have hp : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x) (1 / 2 : ℝ) s :=
        ((hasDerivAt_id s).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      exact hp.mul hd2h₀
    have ht5 : HasDerivAt (fun x : ℝ => 2 * x * dh₂ x) (2 * dh₂ s + 2 * s * d2h₂ s) s := by
      have hp : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) 2 s :=
        ((hasDerivAt_id s).const_mul (2 : ℝ)).congr_deriv (by ring)
      exact hp.mul hdh₂
    exact (((((ht1.add (hd2h₁.const_mul (1 / 2 : ℝ))).add hdh₀).add (hh₁.const_mul 2)).add
      ht5)).congr_deriv (by ring)
  · unfold axialR23ProjExplicit axialBianchiR23ProjExplicit axialDRic13Explicit
    ring

/-- Exact derivative of the Bianchi boundary-flux bridge `s P₂(s) r23Proj_S(s)`. -/
theorem hasDerivAt_axialBianchiFlux {dS₀₃ d2S₀₃ S₁₃ dS₁₃ d2S₁₃ : ℝ → ℝ} {s : ℝ}
    (hdS₀₃ : HasDerivAt dS₀₃ (d2S₀₃ s) s)
    (hS₁₃ : HasDerivAt S₁₃ (dS₁₃ s) s)
    (hdS₁₃ : HasDerivAt dS₁₃ (d2S₁₃ s) s) :
    HasDerivAt (fun x => x * legendreP2 x * axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ x)
      (legendreP2 s * S₁₃ s +
        ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
          axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ s -
        legendreP2 s * effectiveReggeWheelerSource2Explicit dS₀₃ d2S₀₃ S₁₃ dS₁₃ d2S₁₃ s) s := by
  have hsp2 : HasDerivAt (fun x : ℝ => x * legendreP2 x) ((9 * s ^ 2 - 1) / 2) s := by
    have hpoly : (fun x : ℝ => x * legendreP2 x) = fun x : ℝ => (3 * x ^ 3 - x) / 2 := by
      funext x; unfold legendreP2; ring
    rw [hpoly]
    have hp3 : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (9 * s ^ 2) s :=
      ((hasDerivAt_pow 3 s).const_mul 3).congr_deriv (by norm_num; ring)
    exact (hp3.sub (hasDerivAt_id s)).div_const 2
  have hr23 : HasDerivAt (axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃)
      (-(1 / 4 : ℝ) * (dS₁₃ s - d2S₀₃ s - (1 * dS₁₃ s + s * d2S₁₃ s))) s := by
    unfold axialBianchiR23ProjExplicit
    exact ((hS₁₃.sub hdS₀₃).sub ((hasDerivAt_id s).mul hdS₁₃)).const_mul (-(1 / 4 : ℝ))
  refine (hsp2.mul hr23).congr_deriv ?_
  unfold legendreP2 axialBianchiR23ProjExplicit effectiveReggeWheelerSource2Explicit
  ring

/-- **Exact Bianchi Equivalence Theorem**:
for every `C²([-1, 1])` Bianchi-consistent axial source `(S₀₃, S₁₃)`, the boundary-free IBP
functional `axialLambdaIBP1D` equals the Regge–Wheeler Wronskian pairing
`∫_{-1}^1 P₂(s) Source₂(s) ds`. -/
theorem axialLambdaIBP1D_bianchi_eq_wronskian
    {dS₀₃ d2S₀₃ S₁₃ dS₁₃ d2S₁₃ : ℝ → ℝ}
    (hdS₀₃ : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt dS₀₃ (d2S₀₃ s) s)
    (hS₁₃ : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt S₁₃ (dS₁₃ s) s)
    (hdS₁₃ : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt dS₁₃ (d2S₁₃ s) s)
    (hint1 : IntervalIntegrable
      (fun s =>
        legendreP2 s * S₁₃ s +
          ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
            axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ s)
      MeasureTheory.volume (-1 : ℝ) 1)
    (hint2 : IntervalIntegrable
      (fun s => legendreP2 s * effectiveReggeWheelerSource2Explicit dS₀₃ d2S₀₃ S₁₃ dS₁₃ d2S₁₃ s)
      MeasureTheory.volume (-1 : ℝ) 1) :
    axialLambdaIBP1D S₁₃ (axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃) =
      ∫ s in (-1 : ℝ)..1,
        legendreP2 s * effectiveReggeWheelerSource2Explicit dS₀₃ d2S₀₃ S₁₃ dS₁₃ d2S₁₃ s := by
  have hsub_int :
      ∫ s in (-1 : ℝ)..1,
        ((legendreP2 s * S₁₃ s +
            ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
              axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ s) -
          legendreP2 s * effectiveReggeWheelerSource2Explicit dS₀₃ d2S₀₃ S₁₃ dS₁₃ d2S₁₃ s) =
      (1 : ℝ) * legendreP2 1 * axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ 1 -
        (-1 : ℝ) * legendreP2 (-1) * axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ (-1) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hasDerivAt_axialBianchiFlux (hdS₀₃ s hs) (hS₁₃ s hs) (hdS₁₃ s hs))
      (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hsub_int
  have hp1 : legendreP2 1 = 1 := by unfold legendreP2; norm_num
  have hpm1 : legendreP2 (-1) = 1 := by unfold legendreP2; norm_num
  rw [hp1, hpm1] at hsub_int
  unfold axialLambdaIBP1D
  linarith

/-- **No `C²([-1, 1])` Bi-Cone Smooth Axial Solution for `fgThirdOrderAxialSource2`**:
for any `C²([-1, 1])` Bianchi-consistent source `(S₀₃, S₁₃)` realizing `fgThirdOrderAxialSource2`,
no `C²([-1, 1])` axial triple `(h₀, h₁, h₂)` in any gauge can solve the third-order axial
inhomogeneous equations `R₁₃ = -S₁₃`, `r23Proj = -r23Proj_S` across both null cones `[-1, 1]`. -/
theorem no_C2_bicone_axial_solution_for_fgThirdOrder
    {dh₀ d2h₀ h₁ dh₁ d2h₁ dh₂ d2h₂ dS₀₃ d2S₀₃ S₁₃ dS₁₃ d2S₁₃ : ℝ → ℝ}
    (hdh₀ : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt dh₀ (d2h₀ s) s)
    (hh₁ : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt h₁ (dh₁ s) s)
    (hdh₁ : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt dh₁ (d2h₁ s) s)
    (hdh₂ : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt dh₂ (d2h₂ s) s)
    (hdS₀₃ : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt dS₀₃ (d2S₀₃ s) s)
    (hS₁₃ : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt S₁₃ (dS₁₃ s) s)
    (hdS₁₃ : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt dS₁₃ (d2S₁₃ s) s)
    (hintS : IntervalIntegrable
      (fun s =>
        legendreP2 s * S₁₃ s +
          ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
            axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ s)
      MeasureTheory.volume (-1 : ℝ) 1)
    (hSrc : ∀ s : ℝ,
      effectiveReggeWheelerSource2Explicit dS₀₃ d2S₀₃ S₁₃ dS₁₃ d2S₁₃ s =
        fgThirdOrderAxialSource2 s)
    (hEq13 : ∀ s : ℝ, axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂ s = -S₁₃ s)
    (hEq23 : ∀ s : ℝ,
      axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ s =
        -axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ s) :
    False := by
  have hintH : IntervalIntegrable
      (fun s =>
        legendreP2 s * axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂ s +
          ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
            axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ s)
      MeasureTheory.volume (-1 : ℝ) 1 := by
    have hfun :
        (fun s =>
          legendreP2 s * axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂ s +
            ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
              axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ s) =
        fun s =>
          -(legendreP2 s * S₁₃ s +
            ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
              axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ s) := by
      funext s; rw [hEq13 s, hEq23 s]; ring
    rw [hfun]
    exact hintS.neg
  have hzero := axialLambdaIBP1D_annihilates_all_C2 hdh₀ hh₁ hdh₁ hdh₂ hintH
  have hneg :
      axialLambdaIBP1D (axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂)
        (axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂) =
        -axialLambdaIBP1D S₁₃ (axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃) := by
    unfold axialLambdaIBP1D
    have hinteg :
        (fun s =>
          legendreP2 s * axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂ s +
            ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
              axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ s) =
        fun s =>
          -(legendreP2 s * S₁₃ s +
            ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
              axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ s) := by
      funext s; rw [hEq13 s, hEq23 s]; ring
    rw [hinteg, intervalIntegral.integral_neg, hEq23 1, hEq23 (-1)]
    ring
  have hint2 : IntervalIntegrable
      (fun s => legendreP2 s * effectiveReggeWheelerSource2Explicit dS₀₃ d2S₀₃ S₁₃ dS₁₃ d2S₁₃ s)
      MeasureTheory.volume (-1 : ℝ) 1 := by
    simp_rw [hSrc]
    exact (show Continuous (fun s => legendreP2 s * fgThirdOrderAxialSource2 s) by
      unfold legendreP2 fgThirdOrderAxialSource2; continuity).intervalIntegrable (-1 : ℝ) 1
  have hbianchi := axialLambdaIBP1D_bianchi_eq_wronskian hdS₀₃ hS₁₃ hdS₁₃ hintS hint2
  simp_rw [hSrc] at hbianchi
  rw [fg_thirdOrder_wronskian_l2_eq] at hbianchi
  linarith

/-- Concrete `PT`-odd polynomial Bianchi witness `(S₀₃, S₁₃)` realizing `fgThirdOrderAxialSource2`
with vanishing cone source boundary trace at `s = ±1` (verifying non-vacuity of the source hypotheses). -/
noncomputable def fgThirdOrderWitnessS03 (s : ℝ) : ℝ :=
  -(13 / 112 : ℝ) * s + (55 / 7 : ℝ) * s ^ 3 + (1765 / 672 : ℝ) * s ^ 5 -
    (12603 / 3136 : ℝ) * s ^ 7 - (257 / 1680 : ℝ) * s ^ 9

noncomputable def fgThirdOrderWitnessS03Deriv1 (s : ℝ) : ℝ :=
  -(13 / 112 : ℝ) + 3 * (55 / 7 : ℝ) * s ^ 2 + 5 * (1765 / 672 : ℝ) * s ^ 4 -
    7 * (12603 / 3136 : ℝ) * s ^ 6 - 9 * (257 / 1680 : ℝ) * s ^ 8

noncomputable def fgThirdOrderWitnessS03Deriv2 (s : ℝ) : ℝ :=
  6 * (55 / 7 : ℝ) * s + 20 * (1765 / 672 : ℝ) * s ^ 3 -
    42 * (12603 / 3136 : ℝ) * s ^ 5 - 72 * (257 / 1680 : ℝ) * s ^ 7

noncomputable def fgThirdOrderWitnessS13 (s : ℝ) : ℝ :=
  (fgThirdOrderWitnessS03Deriv1 1 - 2 * fgThirdOrderWitnessS03 1) * s ^ 2

theorem fgThirdOrderWitness_realizes_source (s : ℝ) :
    fgThirdOrderWitnessS03 (-s) = -fgThirdOrderWitnessS03 s ∧
    fgThirdOrderWitnessS13 (-s) = fgThirdOrderWitnessS13 s ∧
    effectiveReggeWheelerSource2Explicit
      fgThirdOrderWitnessS03Deriv1 fgThirdOrderWitnessS03Deriv2
      fgThirdOrderWitnessS13
      (fun x => 2 * (fgThirdOrderWitnessS03Deriv1 1 - 2 * fgThirdOrderWitnessS03 1) * x)
      (fun _ => 2 * (fgThirdOrderWitnessS03Deriv1 1 - 2 * fgThirdOrderWitnessS03 1)) s =
      fgThirdOrderAxialSource2 s := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [fgThirdOrderWitnessS03, fgThirdOrderWitnessS03Deriv1, fgThirdOrderWitnessS03Deriv2,
       fgThirdOrderWitnessS13, effectiveReggeWheelerSource2Explicit, fgThirdOrderAxialSource2]
     ring)

/-! ### Exact Second-Derivative-Free Pointwise Cone-Twist Identity and `32 / 99` Outgoing Limit -/

/-- Modified first-order primitive `F̃(s) = F(s) - s P₂(s) r23Proj(s)` which vanishes identically
at **both** `s = -1` and `s = +1` and satisfies `F̃'(s) = -P₂(s) Source₂(s)` along any solution
of `R₁₃ = -S₁₃`, `r23Proj = -r23Proj_S`. -/
noncomputable def axialModifiedPrimitiveExplicit (dh₀ h₁ dh₁ dh₂ d2h₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  axialAdjointPrimitiveExplicit dh₀ h₁ dh₁ dh₂ s -
    s * legendreP2 s * axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ s

/-- Second-derivative-free boundary remainder `(1 - s²) Q(h₁, h₀', h₁', h₂')` in the exact
pointwise cone-twist formula. Note that `-s² h₀'(s) - s h₁'(s) = -s (B'(s) - h₀(s))`, so the
`(1 - s)⁻¹` logarithmic derivatives of `h₀` and `h₁` cancel and `(1 - s²) O(ln(1 - s)) → 0`
as `s → 1⁻`. -/
noncomputable def axialTwistRemainder (dh₀ h₁ dh₁ dh₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (1 - s ^ 2) *
    ((2 - s ^ 2) * h₁ s - s ^ 2 * dh₀ s - s * dh₁ s + s * (1 - s ^ 2) * dh₂ s)

/-- Pole-cancellation rewrite showing `-s² h₀'(s) - s h₁'(s) = s h₀(s) - s B'(s)` where
`B'(s) = h₀(s) + s h₀'(s) + h₁'(s)` is the derivative of the gauge-invariant cone twist `B(s)`. -/
theorem axialTwistRemainder_eq_using_coneTwistDeriv (h₀ dh₀ h₁ dh₁ dh₂ : ℝ → ℝ) (s : ℝ) :
    axialTwistRemainder dh₀ h₁ dh₁ dh₂ s =
      (3 / 2 : ℝ) * (1 - s ^ 2) *
        ((2 - s ^ 2) * h₁ s + s * h₀ s - s * (h₀ s + s * dh₀ s + dh₁ s) +
          s * (1 - s ^ 2) * dh₂ s) := by
  unfold axialTwistRemainder
  ring

theorem axialModifiedPrimitiveExplicit_at_neg_one (dh₀ h₁ dh₁ dh₂ d2h₂ : ℝ → ℝ) :
    axialModifiedPrimitiveExplicit dh₀ h₁ dh₁ dh₂ d2h₂ (-1) = 0 := by
  unfold axialModifiedPrimitiveExplicit axialAdjointPrimitiveExplicit legendreP2
    axialR23ProjExplicit
  ring

theorem axialModifiedPrimitiveExplicit_at_one (dh₀ h₁ dh₁ dh₂ d2h₂ : ℝ → ℝ) :
    axialModifiedPrimitiveExplicit dh₀ h₁ dh₁ dh₂ d2h₂ 1 = 0 := by
  unfold axialModifiedPrimitiveExplicit axialAdjointPrimitiveExplicit legendreP2
    axialR23ProjExplicit
  ring

/-- **Exact Second-Derivative-Free Pointwise Cone-Twist Identity** (valid in **every** gauge
`(h₀, h₁, h₂)` at every `s ∈ ℝ`, with zero second derivatives in `axialTwistRemainder`). -/
theorem axialConeTwist_pointwise_identity (h₀ dh₀ d2h₀ h₁ dh₁ d2h₁ dh₂ d2h₂ : ℝ → ℝ) (s : ℝ) :
    3 * axialConeTwist h₀ h₁ s =
      -2 * s * axialModifiedPrimitiveExplicit dh₀ h₁ dh₁ dh₂ d2h₂ s +
        (s * (axialDRic03Explicit h₀ d2h₀ dh₁ d2h₁ dh₂ s +
          s * axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂ s) -
          2 * s ^ 2 * legendreP2 s * axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ s) +
        axialTwistRemainder dh₀ h₁ dh₁ dh₂ s := by
  unfold axialConeTwist axialModifiedPrimitiveExplicit axialAdjointPrimitiveExplicit
    axialDRic03Explicit axialDRic13Explicit axialR23ProjExplicit legendreP2 axialTwistRemainder
  ring

/-- Source boundary trace `src₀(s) = -s(S₀₃(s) + s S₁₃(s)) + 2 s² P₂(s) r23Proj_S(s)` whose
values at `s = -1` and `s = +1` coincide identically for every `PT`-odd source
(`S₀₃(-1) = -S₀₃(1)`, `S₁₃(-1) = S₁₃(1)`). -/
noncomputable def axialSourceConeTrace (S₀₃ dS₀₃ S₁₃ dS₁₃ : ℝ → ℝ) (s : ℝ) : ℝ :=
  -s * (S₀₃ s + s * S₁₃ s) +
    2 * s ^ 2 * legendreP2 s * axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ s

theorem axialSourceConeTrace_ptOdd_eq {S₀₃ dS₀₃ S₁₃ dS₁₃ : ℝ → ℝ}
    (hS₀₃_odd : S₀₃ (-1) = -S₀₃ 1)
    (hdS₀₃_even : dS₀₃ (-1) = dS₀₃ 1)
    (hS₁₃_even : S₁₃ (-1) = S₁₃ 1)
    (hdS₁₃_odd : dS₁₃ (-1) = -dS₁₃ 1) :
    axialSourceConeTrace S₀₃ dS₀₃ S₁₃ dS₁₃ 1 =
      axialSourceConeTrace S₀₃ dS₀₃ S₁₃ dS₁₃ (-1) := by
  unfold axialSourceConeTrace legendreP2 axialBianchiR23ProjExplicit
  rw [hS₀₃_odd, hdS₀₃_even, hS₁₃_even, hdS₁₃_odd]
  ring

/-- Polynomial antiderivative of `P₂(s) * fgThirdOrderAxialSource2(s)` from `SpacetimeRicci.lean`. -/
noncomputable def fgWronskianL2Antideriv (s : ℝ) : ℝ :=
  (4626 * s ^ 11 / 11 + 74076 * s ^ 9 / 9 - 51681 * s ^ 7 / 7 -
    22855 * s ^ 5 / 5 + 10638 * s ^ 3 / 3 - 26 * s) / 896

theorem hasDerivAt_fgWronskianL2Antideriv (s : ℝ) :
    HasDerivAt fgWronskianL2Antideriv (legendreP2 s * fgThirdOrderAxialSource2 s) s := by
  unfold fgWronskianL2Antideriv legendreP2 fgThirdOrderAxialSource2
  have hd :
      HasDerivAt
        (fun x : ℝ =>
          (4626 * x ^ 11 / 11 + 74076 * x ^ 9 / 9 - 51681 * x ^ 7 / 7 -
            22855 * x ^ 5 / 5 + 10638 * x ^ 3 / 3 - 26 * x) / 896)
        ((4626 * (11 * s ^ 10) / 11 + 74076 * (9 * s ^ 8) / 9 -
          51681 * (7 * s ^ 6) / 7 - 22855 * (5 * s ^ 4) / 5 +
          10638 * (3 * s ^ 2) / 3 - 26 * 1) / 896) s := by
    refine (((((((hasDerivAt_pow 11 s).const_mul 4626).div_const 11).add
      (((hasDerivAt_pow 9 s).const_mul 74076).div_const 9)).sub
      (((hasDerivAt_pow 7 s).const_mul 51681).div_const 7)).sub
      (((hasDerivAt_pow 5 s).const_mul 22855).div_const 5)).add
      (((hasDerivAt_pow 3 s).const_mul 10638).div_const 3) |>.sub
      ((hasDerivAt_id s).const_mul 26)).div_const 896
  convert hd using 1
  ring

/-- **Exact Gauge-Invariant Outgoing Cone Twist Jump Theorem (`32 / 99`)**:
for any `PT`-odd `C²` Bianchi source `(S₀₃, S₁₃)` realizing `fgThirdOrderAxialSource2` and any
incoming `C²` solution `(h₀, h₁, h₂)` of `(R₀₃, R₁₃, r23Proj) = (-S₀₃, -S₁₃, -r23Proj_S)` on
`[-1, 1)` (smooth up to the incoming null cone `s = -1`, possibly logarithmically singular as
`s → 1⁻`) in **any** angular gauge whose boundary remainder `axialTwistRemainder` tends to `0` as
`s → 1⁻`, the gauge-invariant cone twist jump across `[-1, 1)` equals `32 / 99`:
`lim_{s → 1⁻} (B(s) - B(-1)) = 32 / 99` (and when `B(-1) = 0`, `lim_{s → 1⁻} B(s) = 32 / 99 ≠ 0`). -/
theorem outgoing_coneTwist_tendsto_32_div_99
    {h₀ dh₀ d2h₀ h₁ dh₁ d2h₁ dh₂ d2h₂ S₀₃ dS₀₃ d2S₀₃ S₁₃ dS₁₃ d2S₁₃ : ℝ → ℝ}
    (hdh₀ : ∀ s ∈ Set.Ico (-1 : ℝ) 1, HasDerivAt dh₀ (d2h₀ s) s)
    (hh₁ : ∀ s ∈ Set.Ico (-1 : ℝ) 1, HasDerivAt h₁ (dh₁ s) s)
    (hdh₁ : ∀ s ∈ Set.Ico (-1 : ℝ) 1, HasDerivAt dh₁ (d2h₁ s) s)
    (hdh₂ : ∀ s ∈ Set.Ico (-1 : ℝ) 1, HasDerivAt dh₂ (d2h₂ s) s)
    (hdS₀₃ : ∀ s ∈ Set.Ico (-1 : ℝ) 1, HasDerivAt dS₀₃ (d2S₀₃ s) s)
    (hS₁₃ : ∀ s ∈ Set.Ico (-1 : ℝ) 1, HasDerivAt S₁₃ (dS₁₃ s) s)
    (hdS₁₃ : ∀ s ∈ Set.Ico (-1 : ℝ) 1, HasDerivAt dS₁₃ (d2S₁₃ s) s)
    (hEq03 : ∀ s ∈ Set.Ico (-1 : ℝ) 1,
      axialDRic03Explicit h₀ d2h₀ dh₁ d2h₁ dh₂ s = -S₀₃ s)
    (hEq13 : ∀ s ∈ Set.Ico (-1 : ℝ) 1,
      axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂ s = -S₁₃ s)
    (hEq23 : ∀ s ∈ Set.Ico (-1 : ℝ) 1,
      axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ s =
        -axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ s)
    (hSrc : ∀ s ∈ Set.Ico (-1 : ℝ) 1,
      effectiveReggeWheelerSource2Explicit dS₀₃ d2S₀₃ S₁₃ dS₁₃ d2S₁₃ s =
        fgThirdOrderAxialSource2 s)
    (hS₀₃_odd : S₀₃ (-1) = -S₀₃ 1)
    (hdS₀₃_even : dS₀₃ (-1) = dS₀₃ 1)
    (hS₁₃_even : S₁₃ (-1) = S₁₃ 1)
    (hdS₁₃_odd : dS₁₃ (-1) = -dS₁₃ 1)
    (hSrcCont : Filter.Tendsto (axialSourceConeTrace S₀₃ dS₀₃ S₁₃ dS₁₃)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (axialSourceConeTrace S₀₃ dS₀₃ S₁₃ dS₁₃ 1)))
    (hRem : Filter.Tendsto (axialTwistRemainder dh₀ h₁ dh₁ dh₂)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) :
    Filter.Tendsto (fun s => axialConeTwist h₀ h₁ s - axialConeTwist h₀ h₁ (-1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((32 : ℝ) / 99)) := by
  -- 1. Evaluate `3 * B(-1)` from `axialConeTwist_pointwise_identity` at `s = -1`:
  have hmem_neg1 : (-1 : ℝ) ∈ Set.Ico (-1 : ℝ) 1 := ⟨le_refl _, by norm_num⟩
  have hB_neg1 :
      3 * axialConeTwist h₀ h₁ (-1) = axialSourceConeTrace S₀₃ dS₀₃ S₁₃ dS₁₃ (-1) := by
    have hid := axialConeTwist_pointwise_identity h₀ dh₀ d2h₀ h₁ dh₁ d2h₁ dh₂ d2h₂ (-1)
    rw [axialModifiedPrimitiveExplicit_at_neg_one,
      hEq03 (-1) hmem_neg1, hEq13 (-1) hmem_neg1, hEq23 (-1) hmem_neg1] at hid
    have hrem0 : axialTwistRemainder dh₀ h₁ dh₁ dh₂ (-1) = 0 := by
      unfold axialTwistRemainder; ring
    rw [hrem0] at hid
    rw [hid]
    unfold axialSourceConeTrace
    ring
  -- 2. On `[-1, 1)`, `(F_S(x) + fgWronskianL2Antideriv(x))' = 0`, so `F̃(s) = -(A(s) - A(-1))`:
  let F_S : ℝ → ℝ := fun x =>
    axialAdjointPrimitiveExplicit dh₀ h₁ dh₁ dh₂ x +
      x * legendreP2 x * axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ x
  have hFS_eq : ∀ x ∈ Set.Ico (-1 : ℝ) 1,
      axialModifiedPrimitiveExplicit dh₀ h₁ dh₁ dh₂ d2h₂ x = F_S x := by
    intro x hx
    unfold axialModifiedPrimitiveExplicit
    dsimp [F_S]
    rw [hEq23 x hx]
    ring
  have hFS_neg1 : F_S (-1) = 0 := by
    rw [← hFS_eq (-1) hmem_neg1]
    exact axialModifiedPrimitiveExplicit_at_neg_one dh₀ h₁ dh₁ dh₂ d2h₂
  have hFtilde_eq : ∀ s ∈ Set.Ico (-1 : ℝ) 1,
      axialModifiedPrimitiveExplicit dh₀ h₁ dh₁ dh₂ d2h₂ s =
        -(fgWronskianL2Antideriv s - fgWronskianL2Antideriv (-1)) := by
    intro s hs
    rw [hFS_eq s hs]
    let G : ℝ → ℝ := fun x => F_S x + fgWronskianL2Antideriv x
    have hG_deriv : ∀ x ∈ Set.uIcc (-1 : ℝ) s, HasDerivAt G 0 x := by
      intro x hx
      rw [Set.uIcc_of_le hs.1] at hx
      have hxIco : x ∈ Set.Ico (-1 : ℝ) 1 := ⟨hx.1, lt_of_le_of_lt hx.2 hs.2⟩
      have hF_d := hasDerivAt_axialAdjointPrimitiveExplicit
        (hdh₀ x hxIco) (hh₁ x hxIco) (hdh₁ x hxIco) (hdh₂ x hxIco)
      have hB_d := hasDerivAt_axialBianchiFlux
        (hdS₀₃ x hxIco) (hS₁₃ x hxIco) (hdS₁₃ x hxIco)
      have hA_d := hasDerivAt_fgWronskianL2Antideriv x
      have htot : HasDerivAt G
          ((legendreP2 x * axialDRic13Explicit dh₀ d2h₀ h₁ d2h₁ dh₂ x +
              ((9 * x ^ 2 - 1) / 2 - 2 * legendreP2 x) *
                axialR23ProjExplicit dh₀ h₁ dh₁ d2h₂ x) +
            (legendreP2 x * S₁₃ x +
              ((9 * x ^ 2 - 1) / 2 - 2 * legendreP2 x) *
                axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ x -
              legendreP2 x *
                effectiveReggeWheelerSource2Explicit dS₀₃ d2S₀₃ S₁₃ dS₁₃ d2S₁₃ x) +
            legendreP2 x * fgThirdOrderAxialSource2 x) x :=
        (hF_d.add hB_d).add hA_d
      convert htot using 1
      rw [hEq13 x hxIco, hEq23 x hxIco, hSrc x hxIco]
      ring
    have hint0 : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume (-1 : ℝ) s :=
      continuous_const.intervalIntegrable (-1 : ℝ) s
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint0
    rw [intervalIntegral.integral_zero] at hftc
    dsimp [G] at hftc
    linarith [hFS_neg1, hftc]
  -- 3. Combine with `axialConeTwist_pointwise_identity` and pass to the limit `s → 1⁻`:
  have hDiff_eq :
      (fun s =>
        (2 / 3 : ℝ) * s * (fgWronskianL2Antideriv s - fgWronskianL2Antideriv (-1)) +
          (1 / 3 : ℝ) * (axialSourceConeTrace S₀₃ dS₀₃ S₁₃ dS₁₃ s -
            axialSourceConeTrace S₀₃ dS₀₃ S₁₃ dS₁₃ (-1)) +
          (1 / 3 : ℝ) * axialTwistRemainder dh₀ h₁ dh₁ dh₂ s) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      (fun s => axialConeTwist h₀ h₁ s - axialConeTwist h₀ h₁ (-1)) := by
    have hlt1 : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Iio 1), s < 1 := self_mem_nhdsWithin
    have hgt_neg1 : ∀ᶠ s in nhdsWithin (1 : ℝ) (Set.Iio 1), (-1 : ℝ) < s :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
    filter_upwards [hlt1, hgt_neg1] with s hs1 hs2
    have hs : s ∈ Set.Ico (-1 : ℝ) 1 := ⟨le_of_lt hs2, hs1⟩
    have hid := axialConeTwist_pointwise_identity h₀ dh₀ d2h₀ h₁ dh₁ d2h₁ dh₂ d2h₂ s
    rw [hFtilde_eq s hs, hEq03 s hs, hEq13 s hs, hEq23 s hs] at hid
    have hsrc_def :
        s * (-S₀₃ s + s * (-S₁₃ s)) -
          2 * s ^ 2 * legendreP2 s * (-axialBianchiR23ProjExplicit dS₀₃ S₁₃ dS₁₃ s) =
        axialSourceConeTrace S₀₃ dS₀₃ S₁₃ dS₁₃ s := by
      unfold axialSourceConeTrace; ring
    rw [hsrc_def] at hid
    linarith [hid, hB_neg1]
  have ht1 : Filter.Tendsto
      (fun s : ℝ => (2 / 3 : ℝ) * s * (fgWronskianL2Antideriv s - fgWronskianL2Antideriv (-1)))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((2 / 3 : ℝ) * 1 * (fgWronskianL2Antideriv 1 - fgWronskianL2Antideriv (-1)))) := by
    have hc : Continuous (fun s : ℝ =>
        (2 / 3 : ℝ) * s * (fgWronskianL2Antideriv s - fgWronskianL2Antideriv (-1))) := by
      unfold fgWronskianL2Antideriv; continuity
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Filter.Tendsto
      (fun s : ℝ => (1 / 3 : ℝ) * (axialSourceConeTrace S₀₃ dS₀₃ S₁₃ dS₁₃ s -
        axialSourceConeTrace S₀₃ dS₀₃ S₁₃ dS₁₃ (-1)))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((1 / 3 : ℝ) * (axialSourceConeTrace S₀₃ dS₀₃ S₁₃ dS₁₃ 1 -
        axialSourceConeTrace S₀₃ dS₀₃ S₁₃ dS₁₃ (-1)))) :=
    (hSrcCont.sub tendsto_const_nhds).const_mul (1 / 3 : ℝ)
  have ht3 : Filter.Tendsto
      (fun s : ℝ => (1 / 3 : ℝ) * axialTwistRemainder dh₀ h₁ dh₁ dh₂ s)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds ((1 / 3 : ℝ) * 0)) :=
    hRem.const_mul (1 / 3 : ℝ)
  have hlim_val :
      (2 / 3 : ℝ) * 1 * (fgWronskianL2Antideriv 1 - fgWronskianL2Antideriv (-1)) +
        (1 / 3 : ℝ) * (axialSourceConeTrace S₀₃ dS₀₃ S₁₃ dS₁₃ 1 -
          axialSourceConeTrace S₀₃ dS₀₃ S₁₃ dS₁₃ (-1)) +
        (1 / 3 : ℝ) * 0 = (32 : ℝ) / 99 := by
    rw [axialSourceConeTrace_ptOdd_eq hS₀₃_odd hdS₀₃_even hS₁₃_even hdS₁₃_odd]
    unfold fgWronskianL2Antideriv
    norm_num
  have htot := ((ht1.add ht2).add ht3).congr' hDiff_eq
  rwa [hlim_val] at htot

end TruthMines.SelfSimilarVacuumTwist
