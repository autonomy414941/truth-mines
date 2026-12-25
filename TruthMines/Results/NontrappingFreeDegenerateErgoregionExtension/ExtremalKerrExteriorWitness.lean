/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.CoreCausalityBridge
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.ExtremalKerrWitness

/-!
# Global Pole-Free 4D Kerr–Schild Extremal Kerr Exterior Non-Vacuity Witness

Constructs a concrete inhabitant
`extremalKerrNontrappingFreeExterior4 (a : ℝ) (ha : 0 < a) :
  NontrappingFreeRotatingDegenerateVacuumExterior4`
showing that all entry hypotheses of
`Claim.nontrapping_free_rotating_degenerate_ergoregion_killing_extension` are simultaneously
satisfiable by an honest smooth (`C^∞`, pole-free) rotating degenerate (`κ = 0`) 4D pure-vacuum
black hole domain of outer communications (`REVIEW.md` Item 3):

1. **Oblate spheroidal spatial collar & exterior diffeomorphism**
   `ekPsi3 a : exteriorBall3 (1/2) ↔ {q ∈ ℝ³ | a / 2 < r_KS(0, q)}` satisfying
   `r_KS(t, ekPsi3 a u) = a * ‖u‖`, mapping `unitSphere2` onto the ellipsoidal horizon section
   `{r_KS = a}` and `exteriorBall3 1` onto the exterior `Q = {r_KS > a}`.
2. **Coordinate-free rotating mean-degenerate horizon data** inherited directly from
   `kerrSchildExtremalKerr_horizonData`.
3. **Single `O₂(r⁻¹)` stationary asymptotically flat outer end** `Q_end = exteriorBall3 (2 * a)`
   with `Φ_end = id`, `τ_end = 0`, and explicit `C_af = 120000 * a` bounds up to second spatial
   derivatives.
4. **Global hyperbolicity on `E = {x ∈ ℝ⁴ | a < r_KS(x)}`** with temporal function `ϑ(x) = x 0`
   (`gradNormSq4 g_KS ϑ = -1 - 2 H < 0`), confining every `causalDiamond4` to a compact shell via
   the Minkowski light-cone bound and the outgoing tortoise temporal barrier
   `f_out(x) = x 0 + 2 a² / (r_KS - a) - 2 a log((r_KS - a) / a)`, upgraded to `IsCompact` via
   `isCompact_causalDiamond4_of_precompact`.
5. **Domain-of-outer-communications visibility (`exterior_in_doc`)** via exact Kerr–Schild
   straight-line principal ingoing null rays and ZAMO-corotating outgoing timelike rays.
6. **Condition `(E)` (`ergosurface_nondegenerate_gradient`)**: exact evaluation
   `gradNormSq4 g_KS (g_KS(T, T)) = (r_KS - a)² / (2 a r_KS³) > 0` at every exterior ergosurface
   point `{r_KS > a, g_KS(T, T) = 0}`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset Matrix Set
open scoped ContDiff Real
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension

/-! ### 1. Basic Coordinate Helpers and Oblate Spheroidal Exterior Diffeomorphism -/

lemma contDiff_vec3_coord (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun u : Vec3 => u i) :=
  (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff

lemma contDiff_to_vec3 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {f : α → Vec3}
    (h : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => f x i)) :
    ContDiff ℝ (⊤ : ℕ∞) f :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr h)

lemma contDiffOn_to_vec3 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f : α → Vec3} {S : Set α}
    (h : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f x i) S) :
    ContDiffOn ℝ (⊤ : ℕ∞) f S :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr h)

lemma contDiff_to_vec4 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {f : α → Vec4}
    (h : ∀ μ : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun x => f x μ)) :
    ContDiff ℝ (⊤ : ℕ∞) f :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr h)

lemma hasDerivAt_to_vec4 {f : ℝ → Vec4} {v : Vec4} {s : ℝ}
    (h : ∀ μ : Fin 4, HasDerivAt (fun t => f t μ) (v μ) s) :
    HasDerivAt f v s := by
  have hf_eq : f = fun t => ∑ μ : Fin 4, (f t μ) • basisVec4 μ := by
    funext t
    exact vec4_eq_sum_basisVec4 (f t)
  have hv_eq : v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := vec4_eq_sum_basisVec4 v
  rw [hf_eq, hv_eq]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => (h μ).smul_const (basisVec4 μ)

lemma vec3_norm_sq_eq (u : Vec3) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

@[simp]
lemma mkVec3_apply_zero (a b c : ℝ) : mkVec3 a b c 0 = a := rfl
@[simp]
lemma mkVec3_apply_one (a b c : ℝ) : mkVec3 a b c 1 = b := rfl
@[simp]
lemma mkVec3_apply_two (a b c : ℝ) : mkVec3 a b c 2 = c := rfl

@[simp]
lemma spacetimePoint4_zero (t : ℝ) (q : Vec3) : spacetimePoint4 t q 0 = t := rfl
@[simp]
lemma spacetimePoint4_one (t : ℝ) (q : Vec3) : spacetimePoint4 t q 1 = q 0 := rfl
@[simp]
lemma spacetimePoint4_two (t : ℝ) (q : Vec3) : spacetimePoint4 t q 2 = q 1 := rfl
@[simp]
lemma spacetimePoint4_three (t : ℝ) (q : Vec3) : spacetimePoint4 t q 3 = q 2 := rfl

@[simp]
lemma spatialProj4_spacetimePoint4 (t : ℝ) (q : Vec3) :
    spatialProj4 (spacetimePoint4 t q) = q := by
  ext i
  fin_cases i <;> rfl

@[simp]
lemma spacetimePoint4_spatialProj4 (x : Vec4) :
    spacetimePoint4 (x 0) (spatialProj4 x) = x := by
  ext μ
  fin_cases μ <;> rfl

lemma contDiff_spacetimePoint4_zero :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => spacetimePoint4 0 q) := by
  apply contDiff_to_vec4
  intro μ
  fin_cases μ
  · exact contDiff_const
  · exact contDiff_vec3_coord 0
  · exact contDiff_vec3_coord 1
  · exact contDiff_vec3_coord 2

lemma contDiff_spatialProj4 : ContDiff ℝ (⊤ : ℕ∞) spatialProj4 := by
  apply contDiff_to_vec3
  intro i
  fin_cases i
  · exact contDiff_vec4_coord 1
  · exact contDiff_vec4_coord 2
  · exact contDiff_vec4_coord 3

lemma kerrSchildRadius4_time_indep (a t : ℝ) (q : Vec3) :
    kerrSchildRadius4 a (spacetimePoint4 t q) =
      kerrSchildRadius4 a (spacetimePoint4 0 q) := by
  unfold kerrSchildRadius4 kerrSchildRadiusSq4
  rfl

lemma kerrSchildRadius4_eq_spatial (a : ℝ) (x : Vec4) :
    kerrSchildRadius4 a x = kerrSchildRadius4 a (spacetimePoint4 0 (spatialProj4 x)) := by
  conv_lhs => rw [← spacetimePoint4_spatialProj4 x]
  exact kerrSchildRadius4_time_indep a (x 0) (spatialProj4 x)

/-- Spatial collar-plus-exterior domain `Ω₃(a) = {q ∈ ℝ³ | a / 2 < r_KS(0, q)}`. -/
def ekOmega3 (a : ℝ) : Set Vec3 :=
  {q : Vec3 | a / 2 < kerrSchildRadius4 a (spacetimePoint4 0 q)}

/-- Spatial exterior domain `Q(a) = {q ∈ ℝ³ | a < r_KS(0, q)}`. -/
def ekExterior3 (a : ℝ) : Set Vec3 :=
  {q : Vec3 | a < kerrSchildRadius4 a (spacetimePoint4 0 q)}

/-- Oblate spheroidal spatial diffeomorphism `Ψ₃(a) : {u ∈ ℝ³ | 0 < ‖u‖} → ℝ³` satisfying
`r_KS(t, Ψ₃(a)(u)) = a ‖u‖`. -/
def ekPsi3 (a : ℝ) (u : Vec3) : Vec3 :=
  let c := a * Real.sqrt (1 + (‖u‖ ^ 2)⁻¹)
  mkVec3 (c * u 0) (c * u 1) (a * u 2)

/-- Inverse oblate spheroidal spatial diffeomorphism `Ψ₃(a)⁻¹ : {q ∈ ℝ³ | 0 < r_KS(0, q)} → ℝ³`. -/
def ekPsi3Inv (a : ℝ) (q : Vec3) : Vec3 :=
  let r := kerrSchildRadius4 a (spacetimePoint4 0 q)
  let c := r / (a * Real.sqrt (r ^ 2 + a ^ 2))
  mkVec3 (c * q 0) (c * q 1) (q 2 / a)

/-- Exact radial calibration `r_KS(t, ekPsi3 a u) = a * ‖u‖` for all `a > 0` and `u ≠ 0`. -/
lemma kerrSchildRadius4_ekPsi3 {a : ℝ} (ha : 0 < a) (t : ℝ) {u : Vec3} (hu : 0 < ‖u‖) :
    kerrSchildRadius4 a (spacetimePoint4 t (ekPsi3 a u)) = a * ‖u‖ := by
  set R2 : ℝ := ‖u‖ ^ 2
  have hR2_pos : 0 < R2 := sq_pos_of_pos hu
  have hsum : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = R2 := (vec3_norm_sq_eq u).symm
  have h1inv : 0 ≤ 1 + R2⁻¹ := by positivity
  have hsq_c : (Real.sqrt (1 + R2⁻¹)) ^ 2 = 1 + R2⁻¹ := Real.sq_sqrt h1inv
  unfold kerrSchildRadius4 kerrSchildRadiusSq4 ekPsi3
  simp only [spacetimePoint4_one, spacetimePoint4_two, spacetimePoint4_three,
    mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
  have hρ2 :
      (a * Real.sqrt (1 + R2⁻¹) * u 0) ^ 2 +
        (a * Real.sqrt (1 + R2⁻¹) * u 1) ^ 2 + (a * u 2) ^ 2 - a ^ 2 =
      a ^ 2 * (R2 - (u 2) ^ 2 / R2) := by
    have h01 : (u 0) ^ 2 + (u 1) ^ 2 = R2 - (u 2) ^ 2 := by linarith
    calc (a * Real.sqrt (1 + R2⁻¹) * u 0) ^ 2 +
            (a * Real.sqrt (1 + R2⁻¹) * u 1) ^ 2 + (a * u 2) ^ 2 - a ^ 2
        = a ^ 2 * (Real.sqrt (1 + R2⁻¹)) ^ 2 * ((u 0) ^ 2 + (u 1) ^ 2) +
            a ^ 2 * (u 2) ^ 2 - a ^ 2 := by ring
      _ = a ^ 2 * (1 + R2⁻¹) * (R2 - (u 2) ^ 2) + a ^ 2 * (u 2) ^ 2 - a ^ 2 := by
            rw [hsq_c, h01]
      _ = a ^ 2 * (R2 - (u 2) ^ 2 / R2) := by
            field_simp [hR2_pos.ne']
            ring
  rw [hρ2]
  have hdisc :
      (a ^ 2 * (R2 - (u 2) ^ 2 / R2)) ^ 2 + 4 * a ^ 2 * (a * u 2) ^ 2 =
        (a ^ 2 * (R2 + (u 2) ^ 2 / R2)) ^ 2 := by
    field_simp [hR2_pos.ne']
    ring
  rw [hdisc, Real.sqrt_sq (by positivity)]
  have hhalf :
      (a ^ 2 * (R2 - (u 2) ^ 2 / R2) + a ^ 2 * (R2 + (u 2) ^ 2 / R2)) / 2 =
        (a * ‖u‖) ^ 2 := by
    dsimp [R2]; ring
  rw [hhalf]
  exact Real.sqrt_sq (by positivity)

lemma norm_ekPsi3Inv {a : ℝ} (ha : 0 < a) {q : Vec3}
    (hq : 0 < kerrSchildRadius4 a (spacetimePoint4 0 q)) :
    ‖ekPsi3Inv a q‖ = kerrSchildRadius4 a (spacetimePoint4 0 q) / a := by
  set r := kerrSchildRadius4 a (spacetimePoint4 0 q)
  have hr_pos : 0 < r := hq
  have hra_pos : 0 < r ^ 2 + a ^ 2 := by positivity
  have hpoly := kerrSchild_oblate_poly_eq a (spacetimePoint4 0 q)
  dsimp only at hpoly
  change r ^ 2 * (r ^ 2 + a ^ 2) =
    r ^ 2 * ((q 0) ^ 2 + (q 1) ^ 2) + (r ^ 2 + a ^ 2) * (q 2) ^ 2 at hpoly
  have hsq : ‖ekPsi3Inv a q‖ ^ 2 = (r / a) ^ 2 := by
    rw [vec3_norm_sq_eq]
    unfold ekPsi3Inv
    simp only [mkVec3_apply_zero, mkVec3_apply_one, mkVec3_apply_two]
    change (r / (a * Real.sqrt (r ^ 2 + a ^ 2)) * q 0) ^ 2 +
      (r / (a * Real.sqrt (r ^ 2 + a ^ 2)) * q 1) ^ 2 + (q 2 / a) ^ 2 = (r / a) ^ 2
    have hsqrt_ne : Real.sqrt (r ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hra_pos).ne'
    have hsqrt_sq : (Real.sqrt (r ^ 2 + a ^ 2)) ^ 2 = r ^ 2 + a ^ 2 :=
      Real.sq_sqrt hra_pos.le
    calc (r / (a * Real.sqrt (r ^ 2 + a ^ 2)) * q 0) ^ 2 +
            (r / (a * Real.sqrt (r ^ 2 + a ^ 2)) * q 1) ^ 2 + (q 2 / a) ^ 2
        = r ^ 2 * ((q 0) ^ 2 + (q 1) ^ 2) / (a ^ 2 * (Real.sqrt (r ^ 2 + a ^ 2)) ^ 2) +
            (q 2) ^ 2 / a ^ 2 := by ring
      _ = (r ^ 2 * ((q 0) ^ 2 + (q 1) ^ 2) + (r ^ 2 + a ^ 2) * (q 2) ^ 2) /
            (a ^ 2 * (r ^ 2 + a ^ 2)) := by
            rw [hsqrt_sq]
            field_simp [ha.ne', hra_pos.ne']
      _ = r ^ 2 * (r ^ 2 + a ^ 2) / (a ^ 2 * (r ^ 2 + a ^ 2)) := by rw [← hpoly]
      _ = (r / a) ^ 2 := by field_simp [ha.ne', hra_pos.ne']
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  exact Real.sqrt_sq (by positivity)

lemma ekPsi3_maps_ambient {a : ℝ} (ha : 0 < a) :
    MapsTo (ekPsi3 a) (exteriorBall3 (1 / 2)) (ekOmega3 a) := by
  intro u hu
  have hu_half : (1 / 2 : ℝ) < ‖u‖ := hu
  have hu_pos : 0 < ‖u‖ := by linarith
  change a / 2 < kerrSchildRadius4 a (spacetimePoint4 0 (ekPsi3 a u))
  rw [kerrSchildRadius4_ekPsi3 ha 0 hu_pos]
  nlinarith

lemma ekPsi3Inv_maps_ambient {a : ℝ} (ha : 0 < a) :
    MapsTo (ekPsi3Inv a) (ekOmega3 a) (exteriorBall3 (1 / 2)) := by
  intro q hq
  have hr_half : a / 2 < kerrSchildRadius4 a (spacetimePoint4 0 q) := hq
  have hr_pos : 0 < kerrSchildRadius4 a (spacetimePoint4 0 q) := by linarith
  change (1 / 2 : ℝ) < ‖ekPsi3Inv a q‖
  rw [norm_ekPsi3Inv ha hr_pos]
  rw [lt_div_iff₀ ha]
  linarith

lemma ekPsi3_left_inv {a : ℝ} (ha : 0 < a) :
    ∀ u ∈ exteriorBall3 (1 / 2), ekPsi3Inv a (ekPsi3 a u) = u := by
  intro u hu
  have hu_half : (1 / 2 : ℝ) < ‖u‖ := hu
  have hu_pos : 0 < ‖u‖ := by linarith
  have hr_eq := kerrSchildRadius4_ekPsi3 ha 0 hu_pos
  have hc_prod :
      ((a * ‖u‖) / (a * Real.sqrt ((a * ‖u‖) ^ 2 + a ^ 2))) *
        (a * Real.sqrt (1 + (‖u‖ ^ 2)⁻¹)) = 1 := by
    have hinside : (a * ‖u‖) ^ 2 + a ^ 2 = (a * ‖u‖) ^ 2 * (1 + (‖u‖ ^ 2)⁻¹) := by
      field_simp [hu_pos.ne']
    rw [hinside, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq_pos : 0 < Real.sqrt (1 + (‖u‖ ^ 2)⁻¹) := Real.sqrt_pos.mpr (by positivity)
    field_simp [ha.ne', hu_pos.ne', hsq_pos.ne']
  ext i
  unfold ekPsi3Inv
  rw [hr_eq]
  unfold ekPsi3
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [mkVec3_apply_zero]
    calc ((a * ‖u‖) / (a * Real.sqrt ((a * ‖u‖) ^ 2 + a ^ 2))) *
            (a * Real.sqrt (1 + (‖u‖ ^ 2)⁻¹) * u 0)
        = (((a * ‖u‖) / (a * Real.sqrt ((a * ‖u‖) ^ 2 + a ^ 2))) *
            (a * Real.sqrt (1 + (‖u‖ ^ 2)⁻¹))) * u 0 := by ring
      _ = u 0 := by rw [hc_prod, one_mul]
  · simp only [mkVec3_apply_one]
    calc ((a * ‖u‖) / (a * Real.sqrt ((a * ‖u‖) ^ 2 + a ^ 2))) *
            (a * Real.sqrt (1 + (‖u‖ ^ 2)⁻¹) * u 1)
        = (((a * ‖u‖) / (a * Real.sqrt ((a * ‖u‖) ^ 2 + a ^ 2))) *
            (a * Real.sqrt (1 + (‖u‖ ^ 2)⁻¹))) * u 1 := by ring
      _ = u 1 := by rw [hc_prod, one_mul]
  · simp only [mkVec3_apply_two]
    field_simp [ha.ne']

lemma ekPsi3_right_inv {a : ℝ} (ha : 0 < a) :
    ∀ q ∈ ekOmega3 a, ekPsi3 a (ekPsi3Inv a q) = q := by
  intro q hq
  have hr_half : a / 2 < kerrSchildRadius4 a (spacetimePoint4 0 q) := hq
  have hr_pos : 0 < kerrSchildRadius4 a (spacetimePoint4 0 q) := by linarith
  set r := kerrSchildRadius4 a (spacetimePoint4 0 q)
  have hnorm := norm_ekPsi3Inv ha hr_pos
  have hra_pos : 0 < r ^ 2 + a ^ 2 := by positivity
  have hc_prod :
      (a * Real.sqrt (1 + (‖ekPsi3Inv a q‖ ^ 2)⁻¹)) *
        (r / (a * Real.sqrt (r ^ 2 + a ^ 2))) = 1 := by
    rw [hnorm]
    have hinside : 1 + ((r / a) ^ 2)⁻¹ = (r ^ 2 + a ^ 2) / r ^ 2 := by
      field_simp [ha.ne', hr_pos.ne']
    rw [hinside, Real.sqrt_div hra_pos.le, Real.sqrt_sq hr_pos.le]
    have hsq_pos : 0 < Real.sqrt (r ^ 2 + a ^ 2) := Real.sqrt_pos.mpr hra_pos
    field_simp [ha.ne', hr_pos.ne', hsq_pos.ne']
  ext i
  unfold ekPsi3 ekPsi3Inv
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [mkVec3_apply_zero]
    calc (a * Real.sqrt (1 + (‖ekPsi3Inv a q‖ ^ 2)⁻¹)) *
            ((r / (a * Real.sqrt (r ^ 2 + a ^ 2))) * q 0)
        = ((a * Real.sqrt (1 + (‖ekPsi3Inv a q‖ ^ 2)⁻¹)) *
            (r / (a * Real.sqrt (r ^ 2 + a ^ 2)))) * q 0 := by ring
      _ = q 0 := by rw [hc_prod, one_mul]
  · simp only [mkVec3_apply_one]
    calc (a * Real.sqrt (1 + (‖ekPsi3Inv a q‖ ^ 2)⁻¹)) *
            ((r / (a * Real.sqrt (r ^ 2 + a ^ 2))) * q 1)
        = ((a * Real.sqrt (1 + (‖ekPsi3Inv a q‖ ^ 2)⁻¹)) *
            (r / (a * Real.sqrt (r ^ 2 + a ^ 2)))) * q 1 := by ring
      _ = q 1 := by rw [hc_prod, one_mul]
  · simp only [mkVec3_apply_two]
    field_simp [ha.ne']

lemma contDiffOn_ekPsi3 (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ekPsi3 a) (exteriorBall3 (1 / 2)) := by
  have hnsq_eq : (fun u : Vec3 => ‖u‖ ^ 2) = fun u => (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
    ext u; exact vec3_norm_sq_eq u
  have hnsq_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun u : Vec3 => ‖u‖ ^ 2) (exteriorBall3 (1 / 2)) := by
    rw [hnsq_eq]
    exact (((contDiff_vec3_coord 0).pow 2).add ((contDiff_vec3_coord 1).pow 2) |>.add
      ((contDiff_vec3_coord 2).pow 2)).contDiffOn
  have hnsq_ne : ∀ u ∈ exteriorBall3 (1 / 2), ‖u‖ ^ 2 ≠ 0 := by
    intro u hu
    have h1 : (1 / 2 : ℝ) < ‖u‖ := hu
    have h2 : 0 < ‖u‖ := by linarith
    exact (sq_pos_of_pos h2).ne'
  have hrad_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => 1 + (‖u‖ ^ 2)⁻¹) (exteriorBall3 (1 / 2)) :=
    contDiffOn_const.add (hnsq_sm.inv hnsq_ne)
  have hsqrt_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => Real.sqrt (1 + (‖u‖ ^ 2)⁻¹)) (exteriorBall3 (1 / 2)) := by
    intro u hu
    have hpos : 1 + (‖u‖ ^ 2)⁻¹ ≠ 0 := by positivity
    exact (( Real.contDiffAt_sqrt hpos ).contDiffWithinAt).comp u (hrad_sm u hu) (mapsTo_univ _ _)
  have hc_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u : Vec3 => a * Real.sqrt (1 + (‖u‖ ^ 2)⁻¹)) (exteriorBall3 (1 / 2)) :=
    contDiffOn_const.mul hsqrt_sm
  apply contDiffOn_to_vec3
  intro i
  rcases fin3_cases i with rfl | rfl | rfl
  · exact hc_sm.mul (contDiff_vec3_coord 0).contDiffOn
  · exact hc_sm.mul (contDiff_vec3_coord 1).contDiffOn
  · exact contDiffOn_const.mul (contDiff_vec3_coord 2).contDiffOn

lemma contDiffOn_ekPsi3Inv {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ekPsi3Inv a) (ekOmega3 a) := by
  have hmaps_pos : MapsTo (fun q : Vec3 => spacetimePoint4 0 q) (ekOmega3 a)
      (kerrSchildPosDomain4 a) := by
    intro q hq
    have h1 : a / 2 < kerrSchildRadius4 a (spacetimePoint4 0 q) := hq
    change 0 < kerrSchildRadius4 a (spacetimePoint4 0 q)
    linarith
  have hr_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 => kerrSchildRadius4 a (spacetimePoint4 0 q)) (ekOmega3 a) :=
    (contDiffOn_kerrSchildRadius4 a).comp contDiff_spacetimePoint4_zero.contDiffOn hmaps_pos
  have hra_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 => (kerrSchildRadius4 a (spacetimePoint4 0 q)) ^ 2 + a ^ 2) (ekOmega3 a) :=
    (hr_sm.pow 2).add contDiffOn_const
  have hsqrt_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 => Real.sqrt ((kerrSchildRadius4 a (spacetimePoint4 0 q)) ^ 2 + a ^ 2))
      (ekOmega3 a) := by
    intro q hq
    have hne : (kerrSchildRadius4 a (spacetimePoint4 0 q)) ^ 2 + a ^ 2 ≠ 0 := by positivity
    exact ((Real.contDiffAt_sqrt hne).contDiffWithinAt).comp q (hra_sm q hq) (mapsTo_univ _ _)
  have hden_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 => a * Real.sqrt ((kerrSchildRadius4 a (spacetimePoint4 0 q)) ^ 2 + a ^ 2))
      (ekOmega3 a) :=
    contDiffOn_const.mul hsqrt_sm
  have hden_ne : ∀ q ∈ ekOmega3 a,
      a * Real.sqrt ((kerrSchildRadius4 a (spacetimePoint4 0 q)) ^ 2 + a ^ 2) ≠ 0 := by
    intro q _
    have h1 : 0 < Real.sqrt ((kerrSchildRadius4 a (spacetimePoint4 0 q)) ^ 2 + a ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    positivity
  have hc_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Vec3 =>
        kerrSchildRadius4 a (spacetimePoint4 0 q) /
          (a * Real.sqrt ((kerrSchildRadius4 a (spacetimePoint4 0 q)) ^ 2 + a ^ 2)))
      (ekOmega3 a) :=
    hr_sm.div hden_sm hden_ne
  apply contDiffOn_to_vec3
  intro i
  rcases fin3_cases i with rfl | rfl | rfl
  · exact hc_sm.mul (contDiff_vec3_coord 0).contDiffOn
  · exact hc_sm.mul (contDiff_vec3_coord 1).contDiffOn
  · exact (contDiff_vec3_coord 2).contDiffOn.div_const a

lemma ekExterior3_eq_image {a : ℝ} (ha : 0 < a) :
    ekExterior3 a = ekPsi3 a '' exteriorBall3 1 := by
  ext q
  constructor
  · intro hq
    have hr_gt : a < kerrSchildRadius4 a (spacetimePoint4 0 q) := hq
    have hq_om : q ∈ ekOmega3 a := by
      change a / 2 < kerrSchildRadius4 a (spacetimePoint4 0 q); linarith
    have hr_pos : 0 < kerrSchildRadius4 a (spacetimePoint4 0 q) := by linarith
    refine ⟨ekPsi3Inv a q, ?_, ekPsi3_right_inv ha q hq_om⟩
    change (1 : ℝ) < ‖ekPsi3Inv a q‖
    rw [norm_ekPsi3Inv ha hr_pos, one_lt_div ha]
    exact hr_gt
  · rintro ⟨u, hu, rfl⟩
    have hu1 : (1 : ℝ) < ‖u‖ := hu
    have hu_pos : 0 < ‖u‖ := by linarith
    change a < kerrSchildRadius4 a (spacetimePoint4 0 (ekPsi3 a u))
    rw [kerrSchildRadius4_ekPsi3 ha 0 hu_pos]
    nlinarith

lemma stationaryCylinder4_ekOmega3_eq (a : ℝ) :
    stationaryCylinder4 (ekOmega3 a) = kerrSchildDomain4 a := by
  ext x
  change a / 2 < kerrSchildRadius4 a (spacetimePoint4 0 (spatialProj4 x)) ↔
    a / 2 < kerrSchildRadius4 a x
  rw [← kerrSchildRadius4_eq_spatial a x]

lemma stationaryCylinder4_ekExterior3_eq (a : ℝ) :
    stationaryCylinder4 (ekExterior3 a) = {x : Vec4 | a < kerrSchildRadius4 a x} := by
  ext x
  change a < kerrSchildRadius4 a (spacetimePoint4 0 (spatialProj4 x)) ↔
    a < kerrSchildRadius4 a x
  rw [← kerrSchildRadius4_eq_spatial a x]

lemma stationaryCylinder4_ekSphere_eq {a : ℝ} (ha : 0 < a) :
    stationaryCylinder4 (ekPsi3 a '' unitSphere2) = kerrSchildHorizon4 a := by
  ext x
  constructor
  · rintro ⟨u, hu, hux⟩
    have hu1 : ‖u‖ = 1 := hu
    have hu_pos : 0 < ‖u‖ := by linarith
    have hr_x : kerrSchildRadius4 a x = a := by
      rw [kerrSchildRadius4_eq_spatial a x, ← hux, kerrSchildRadius4_ekPsi3 ha 0 hu_pos, hu1,
        mul_one]
    refine ⟨?_, ?_⟩
    · change a / 2 < kerrSchildRadius4 a x; linarith
    · unfold kerrSchildHorizonDefFn4; linarith
  · rintro ⟨hx_dom, hx_def⟩
    unfold kerrSchildHorizonDefFn4 at hx_def
    have hr_x : kerrSchildRadius4 a x = a := by linarith
    have hr_sp : kerrSchildRadius4 a (spacetimePoint4 0 (spatialProj4 x)) = a := by
      rwa [← kerrSchildRadius4_eq_spatial a x]
    have hq_om : spatialProj4 x ∈ ekOmega3 a := by
      change a / 2 < kerrSchildRadius4 a (spacetimePoint4 0 (spatialProj4 x)); linarith
    have hr_pos : 0 < kerrSchildRadius4 a (spacetimePoint4 0 (spatialProj4 x)) := by linarith
    refine ⟨ekPsi3Inv a (spatialProj4 x), ?_, ekPsi3_right_inv ha (spatialProj4 x) hq_om⟩
    change ‖ekPsi3Inv a (spatialProj4 x)‖ = 1
    rw [norm_ekPsi3Inv ha hr_pos, hr_sp, div_self ha.ne']

lemma ekHorizonData {a : ℝ} (ha : 0 < a) :
    RotatingMeanDegenerateHorizonData4
      (kerrSchildExtremalKerrMetric4 a)
      stationaryVec4
      stationaryFlow4
      (stationaryCylinder4 (ekOmega3 a))
      (stationaryCylinder4 (ekPsi3 a '' unitSphere2))
      (kerrSchildHorizonDefFn4 a)
      (kerrSchildSphereEmbed4 a) := by
  rw [stationaryCylinder4_ekOmega3_eq a, stationaryCylinder4_ekSphere_eq ha]
  exact kerrSchildExtremalKerr_horizonData ha

/-! ### 2. Asymptotic End Geometry and `O₂(r⁻¹)` Decay of Kerr–Schild Extremal Kerr -/

lemma pderiv4_congr_nhds {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (h : f₁ =ᶠ[nhds x] f₂) (μ : Fin 4) :
    pderiv4 μ f₁ x = pderiv4 μ f₂ x := by
  unfold pderiv4
  rw [h.fderiv_eq]

lemma abs_pderiv4_div_le {N D : Vec4 → ℝ} {x : Vec4} (μ : Fin 4)
    (hN : DifferentiableAt ℝ N x) (hD : DifferentiableAt ℝ D x) (hD_pos : 0 < D x)
    {B_N B_dN B_dD D_lo D_hi : ℝ}
    (hD_lo : 0 < D_lo) (hlo : D_lo ≤ D x) (hhi : D x ≤ D_hi)
    (hBN : |N x| ≤ B_N) (hBdN : |pderiv4 μ N x| ≤ B_dN) (hBdD : |pderiv4 μ D x| ≤ B_dD) :
    |pderiv4 μ (fun z => N z / D z) x| ≤ (B_dN * D_hi + B_N * B_dD) / D_lo ^ 2 := by
  have hB_N_nn : 0 ≤ B_N := (abs_nonneg _).trans hBN
  have hB_dN_nn : 0 ≤ B_dN := (abs_nonneg _).trans hBdN
  have hB_dD_nn : 0 ≤ B_dD := (abs_nonneg _).trans hBdD
  rw [pderiv4_div hN hD hD_pos.ne' μ, abs_div, abs_of_pos (sq_pos_of_pos hD_pos)]
  have hnum : |pderiv4 μ N x * D x - N x * pderiv4 μ D x| ≤ B_dN * D_hi + B_N * B_dD := by
    calc |pderiv4 μ N x * D x - N x * pderiv4 μ D x|
        ≤ |pderiv4 μ N x * D x| + |N x * pderiv4 μ D x| := abs_sub _ _
      _ = |pderiv4 μ N x| * D x + |N x| * |pderiv4 μ D x| := by
            rw [abs_mul, abs_mul, abs_of_pos hD_pos]
      _ ≤ B_dN * D_hi + B_N * B_dD := by
            have h1 : |pderiv4 μ N x| * D x ≤ B_dN * D_hi :=
              mul_le_mul hBdN hhi hD_pos.le hB_dN_nn
            have h2 : |N x| * |pderiv4 μ D x| ≤ B_N * B_dD :=
              mul_le_mul hBN hBdD (abs_nonneg _) hB_N_nn
            linarith
  have hden : D_lo ^ 2 ≤ (D x) ^ 2 := sq_le_sq' (by linarith) hlo
  have hD_hi_nn : 0 ≤ D_hi := (hD_lo.le.trans hlo).trans hhi
  exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hD_lo) hden

lemma kerrSchildRadius4_bounds_vs_spatialNorm (a : ℝ) (x : Vec4) :
    let R := ‖spatialProj4 x‖
    let r := kerrSchildRadius4 a x
    R ^ 2 - a ^ 2 ≤ r ^ 2 ∧ r ≤ R := by
  intro R r
  have hR2 : R ^ 2 = (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    dsimp [R]
    rw [vec3_norm_sq_eq]
    rfl
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hR_nn : 0 ≤ R := norm_nonneg _
  have hpoly := kerrSchild_oblate_poly_eq a x
  dsimp only at hpoly
  change r ^ 2 * (r ^ 2 + a ^ 2) =
    r ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) + (r ^ 2 + a ^ 2) * (x 3) ^ 2 at hpoly
  have hlo : R ^ 2 - a ^ 2 ≤ r ^ 2 := by
    rw [show r ^ 2 = kerrSchildRadiusSq4 a x from sq_kerrSchildRadius4 a x]
    unfold kerrSchildRadiusSq4
    dsimp only
    set ρ2 : ℝ := (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a ^ 2
    have hρ2_eq : R ^ 2 - a ^ 2 = ρ2 := by dsimp [ρ2]; linarith
    rw [hρ2_eq]
    have hle : |ρ2| ≤ Real.sqrt (ρ2 ^ 2 + 4 * a ^ 2 * (x 3) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs ρ2]
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (a * x 3)]
    have hself : ρ2 ≤ |ρ2| := le_abs_self ρ2
    linarith
  have hhi : r ≤ R := by
    have hr2_le : r ^ 2 ≤ R ^ 2 := by
      have hra_pos_or : 0 ≤ r ^ 2 + a ^ 2 := by positivity
      by_cases hra0 : r ^ 2 + a ^ 2 = 0
      · have hr2_0 : r ^ 2 = 0 := by nlinarith [sq_nonneg r, sq_nonneg a]
        rw [hr2_0]; positivity
      · have hra_pos : 0 < r ^ 2 + a ^ 2 := lt_of_le_of_ne hra_pos_or (Ne.symm hra0)
        have hineq : r ^ 2 * (r ^ 2 + a ^ 2) ≤ R ^ 2 * (r ^ 2 + a ^ 2) := by
          rw [hpoly, hR2]
          nlinarith [sq_nonneg (a * x 1), sq_nonneg (a * x 2)]
        exact le_of_mul_le_mul_right hineq hra_pos
    rw [← Real.sqrt_sq hr_nn, ← Real.sqrt_sq hR_nn]
    exact Real.sqrt_le_sqrt hr2_le
  exact ⟨hlo, hhi⟩

lemma ekEnd_sub_ekExterior3 {a : ℝ} (ha : 0 < a) :
    exteriorBall3 (2 * a) ⊆ ekExterior3 a := by
  intro q hq
  have hR : 2 * a < ‖q‖ := hq
  have hb := kerrSchildRadius4_bounds_vs_spatialNorm a (spacetimePoint4 0 q)
  simp only [spatialProj4_spacetimePoint4] at hb
  have hr2 : a ^ 2 < (kerrSchildRadius4 a (spacetimePoint4 0 q)) ^ 2 := by
    nlinarith [hb.1, hR, ha]
  have hr_nn : 0 ≤ kerrSchildRadius4 a (spacetimePoint4 0 q) := Real.sqrt_nonneg _
  change a < kerrSchildRadius4 a (spacetimePoint4 0 q)
  nlinarith

lemma isOpen_exteriorBall3 (R : ℝ) : IsOpen (exteriorBall3 R) :=
  isOpen_lt continuous_const continuous_norm

lemma ekEnd_covers_outer {a : ℝ} (ha : 0 < a) :
    ∃ R_cov > (1 : ℝ),
      ∀ q ∈ ekExterior3 a, R_cov < ‖ekPsi3Inv a q‖ → q ∈ exteriorBall3 (2 * a) := by
  refine ⟨3, by norm_num, ?_⟩
  intro q hq hnorm
  have hr_gt : a < kerrSchildRadius4 a (spacetimePoint4 0 q) := hq
  have hr_pos : 0 < kerrSchildRadius4 a (spacetimePoint4 0 q) := by linarith
  rw [norm_ekPsi3Inv ha hr_pos, lt_div_iff₀ ha] at hnorm
  have hb := (kerrSchildRadius4_bounds_vs_spatialNorm a (spacetimePoint4 0 q)).2
  simp only [spatialProj4_spacetimePoint4] at hb
  change 2 * a < ‖q‖
  linarith

lemma ekEnd_proper_at_infinity {a : ℝ} (ha : 0 < a) :
    ∀ B > 2 * a, ∃ R_B > (1 : ℝ),
      ∀ q ∈ exteriorBall3 (2 * a), ‖q‖ ≤ B → ‖ekPsi3Inv a q‖ ≤ R_B := by
  intro B hB
  refine ⟨B / a + 2, ?_, ?_⟩
  · have : 2 < B / a := (lt_div_iff₀ ha).mpr hB
    linarith
  · intro q hq hle
    have hq_ext := ekEnd_sub_ekExterior3 ha hq
    have hr_gt : a < kerrSchildRadius4 a (spacetimePoint4 0 q) := hq_ext
    have hr_pos : 0 < kerrSchildRadius4 a (spacetimePoint4 0 q) := by linarith
    rw [norm_ekPsi3Inv ha hr_pos]
    have hb := (kerrSchildRadius4_bounds_vs_spatialNorm a (spacetimePoint4 0 q)).2
    simp only [spatialProj4_spacetimePoint4] at hb
    have hdiv : kerrSchildRadius4 a (spacetimePoint4 0 q) / a ≤ B / a :=
      div_le_div_of_nonneg_right (hb.trans hle) ha.le
    linarith

lemma stationaryEndMap4_zero_id :
    stationaryEndMap4 (fun _ => 0) id = (fun x : Vec4 => x) := by
  ext x μ
  unfold stationaryEndMap4
  simp [spacetimePoint4_spatialProj4]

lemma pullbackSym2_4_id (g : Sym2Field4) :
    pullbackSym2_4 (fun x : Vec4 => x) g = g := by
  ext x μ ν
  have hJ : jacobianMat4 (fun z : Vec4 => z) x = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext m b
    unfold jacobianMat4
    rw [pderiv4_coord b m x, Matrix.one_apply]
    by_cases h : b = m
    · subst h; simp
    · have h' : m ≠ b := Ne.symm h
      simp [h, h']
  unfold pullbackSym2_4
  rw [hJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

lemma ekOuter_basic_bounds {a : ℝ} (ha : 0 < a) {x : Vec4}
    (hx : x ∈ stationaryCylinder4 (exteriorBall3 (2 * a))) :
    let R := ‖spatialProj4 x‖
    let r := kerrSchildRadius4 a x
    let S_KS := r ^ 4 + a ^ 2 * (x 3) ^ 2
    x ∈ kerrSchildPosDomain4 a ∧
    R / 2 < r ∧ r ≤ R ∧ a < r ∧
    |x 1| ≤ 2 * r ∧ |x 2| ≤ 2 * r ∧ |x 3| ≤ r ∧
    r ^ 4 ≤ S_KS ∧ S_KS ≤ 2 * r ^ 4 ∧
    (∀ μ : Fin 4, |pderiv4 μ (kerrSchildRadius4 a) x| ≤ 2) := by
  intro R r S_KS
  have hR_gt : 2 * a < R := hx
  have hb := kerrSchildRadius4_bounds_vs_spatialNorm a x
  dsimp only at hb
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr2_gt : (R / 2) ^ 2 < r ^ 2 := by nlinarith [hb.1, hR_gt, ha]
  have hR2_lt_r : R / 2 < r := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ R / 2), ← Real.sqrt_sq hr_nn]
    exact Real.sqrt_lt_sqrt (by positivity) hr2_gt
  have ha_lt_r : a < r := by linarith
  have hr_pos : 0 < r := by linarith
  have hx_pos : x ∈ kerrSchildPosDomain4 a := hr_pos
  have hR2_eq : R ^ 2 = (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    dsimp [R]; rw [vec3_norm_sq_eq]; rfl
  have hx1 : |x 1| ≤ 2 * r := by
    have h1 : (x 1) ^ 2 ≤ (2 * r) ^ 2 := by
      have : (x 1) ^ 2 ≤ R ^ 2 := by nlinarith [hR2_eq, sq_nonneg (x 2), sq_nonneg (x 3)]
      nlinarith [this, hR2_lt_r]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * r)]
    exact Real.sqrt_le_sqrt h1
  have hx2 : |x 2| ≤ 2 * r := by
    have h1 : (x 2) ^ 2 ≤ (2 * r) ^ 2 := by
      have : (x 2) ^ 2 ≤ R ^ 2 := by nlinarith [hR2_eq, sq_nonneg (x 1), sq_nonneg (x 3)]
      nlinarith [this, hR2_lt_r]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * r)]
    exact Real.sqrt_le_sqrt h1
  have hx3 : |x 3| ≤ r := by
    have hpoly := kerrSchild_oblate_poly_eq a x
    dsimp only at hpoly
    change r ^ 2 * (r ^ 2 + a ^ 2) =
      r ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) + (r ^ 2 + a ^ 2) * (x 3) ^ 2 at hpoly
    have hra_pos : 0 < r ^ 2 + a ^ 2 := by positivity
    have hx3_sq : (x 3) ^ 2 ≤ r ^ 2 := by
      have : (r ^ 2 + a ^ 2) * (x 3) ^ 2 ≤ (r ^ 2 + a ^ 2) * r ^ 2 := by
        nlinarith [hpoly, sq_nonneg (r * x 1), sq_nonneg (r * x 2)]
      exact le_of_mul_le_mul_left this hra_pos
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr_nn]
    exact Real.sqrt_le_sqrt hx3_sq
  have hS_lo : r ^ 4 ≤ S_KS := by
    dsimp [S_KS]; nlinarith [sq_nonneg (a * x 3)]
  have hS_hi : S_KS ≤ 2 * r ^ 4 := by
    dsimp [S_KS]
    have ha2 : a ^ 2 ≤ r ^ 2 := by nlinarith [ha, ha_lt_r]
    have hx3_2 : (x 3) ^ 2 ≤ r ^ 2 := by
      have := sq_le_sq.mpr (by rwa [abs_of_pos hr_pos] : |x 3| ≤ |r|)
      exact this
    nlinarith [mul_le_mul ha2 hx3_2 (sq_nonneg (x 3)) (sq_nonneg r)]
  have hdr_bd : ∀ μ : Fin 4, |pderiv4 μ (kerrSchildRadius4 a) x| ≤ 2 := by
    rcases pderiv4_kerrSchildRadius4 a hx_pos with ⟨hdr0, hdr1, hdr2, hdr3⟩
    have hS_pos : 0 < S_KS := by nlinarith [pow_pos hr_pos 4, hS_lo]
    intro μ
    rcases fin4_cases μ with rfl | rfl | rfl | rfl
    · rw [hdr0]; norm_num
    · rw [hdr1, abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos (pow_pos hr_pos 3)]
      rw [div_le_iff₀ hS_pos]
      nlinarith [hx1, hS_lo, pow_pos hr_pos 3]
    · rw [hdr2, abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos (pow_pos hr_pos 3)]
      rw [div_le_iff₀ hS_pos]
      nlinarith [hx2, hS_lo, pow_pos hr_pos 3]
    · rw [hdr3, abs_div, abs_of_pos hS_pos, abs_mul, abs_mul, abs_of_pos hr_pos,
        abs_of_pos (by positivity : 0 < r ^ 2 + a ^ 2)]
      rw [div_le_iff₀ hS_pos]
      have hra_le : r ^ 2 + a ^ 2 ≤ 2 * r ^ 2 := by nlinarith [ha, ha_lt_r]
      have h1 : r * (r ^ 2 + a ^ 2) * |x 3| ≤ r * (2 * r ^ 2) * r := by
        have hm1 : r * (r ^ 2 + a ^ 2) ≤ r * (2 * r ^ 2) :=
          mul_le_mul_of_nonneg_left hra_le hr_pos.le
        exact mul_le_mul hm1 hx3 (abs_nonneg _) (by positivity)
      nlinarith [h1, hS_lo]
  exact ⟨hx_pos, hR2_lt_r, hb.2, ha_lt_r, hx1, hx2, hx3, hS_lo, hS_hi, hdr_bd⟩

lemma ekOuter_second_deriv_radius_le {a : ℝ} (ha : 0 < a) {x : Vec4}
    (hx : x ∈ stationaryCylinder4 (exteriorBall3 (2 * a))) (j k : Fin 3) :
    |pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x| ≤
      46 / kerrSchildRadius4 a x := by
  obtain ⟨hx_pos, _, _, ha_lt_r, hx1, hx2, hx3, hS_lo, hS_hi, hdr_bd⟩ :=
    ekOuter_basic_bounds ha hx
  set r := kerrSchildRadius4 a x
  have hr_pos : 0 < r := hx_pos
  let S_fn : Vec4 → ℝ := fun z => (kerrSchildRadius4 a z) ^ 4 + a ^ 2 * (z 3) ^ 2
  have hS_pos : 0 < S_fn x := by dsimp [S_fn]; nlinarith [pow_pos hr_pos 4, hS_lo]
  have hrd : DifferentiableAt ℝ (kerrSchildRadius4 a) x :=
    ((contDiffOn_kerrSchildRadius4 a).contDiffAt
      ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos)).differentiableAt (by simp)
  have hcd : ∀ ν : Fin 4, DifferentiableAt ℝ (fun z : Vec4 => z ν) x :=
    fun ν => (contDiff_vec4_coord ν).contDiffAt.differentiableAt (by simp)
  have hS_d : DifferentiableAt ℝ S_fn x :=
    (hrd.pow 4).fun_add ((differentiableAt_const (a ^ 2)).fun_mul ((hcd 3).pow 2))
  have hdS_bd : |pderiv4 j.succ S_fn x| ≤ 10 * r ^ 3 := by
    have hdS_eq : pderiv4 j.succ S_fn x =
        4 * r ^ 3 * pderiv4 j.succ (kerrSchildRadius4 a) x +
          a ^ 2 * (2 * (x 3) ^ 1 * pderiv4 j.succ (fun z => z 3) x) := by
      dsimp [S_fn]
      rw [pderiv4_add (f₁ := fun z => (kerrSchildRadius4 a z) ^ 4)
            (f₂ := fun z : Vec4 => a ^ 2 * (z 3) ^ 2)
            (hrd.pow 4) ((differentiableAt_const (a ^ 2)).fun_mul ((hcd 3).pow 2)),
          pderiv4_pow hrd 3,
          pderiv4_const_mul (a ^ 2) (f := fun z : Vec4 => (z 3) ^ 2) ((hcd 3).pow 2),
          pderiv4_pow (hcd 3) 1]
      dsimp [r]
    rw [hdS_eq, pderiv4_coord]
    have hdel : |(if j.succ = (3 : Fin 4) then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    calc |4 * r ^ 3 * pderiv4 j.succ (kerrSchildRadius4 a) x +
            a ^ 2 * (2 * (x 3) ^ 1 * (if j.succ = 3 then 1 else 0))|
        ≤ |4 * r ^ 3 * pderiv4 j.succ (kerrSchildRadius4 a) x| +
            |a ^ 2 * (2 * (x 3) ^ 1 * (if j.succ = 3 then 1 else 0))| := abs_add_le _ _
      _ = 4 * r ^ 3 * |pderiv4 j.succ (kerrSchildRadius4 a) x| +
            2 * a ^ 2 * |x 3| * |(if j.succ = (3 : Fin 4) then (1 : ℝ) else 0)| := by
            simp only [pow_one, abs_mul]
            rw [abs_of_pos (by positivity : 0 < (4 : ℝ)), abs_of_pos (pow_pos hr_pos 3),
                abs_of_pos (sq_pos_of_pos ha), abs_of_pos (by positivity : 0 < (2 : ℝ))]
            ring
      _ ≤ 4 * r ^ 3 * 2 + 2 * r ^ 2 * r * 1 := by
            have h1 : 4 * r ^ 3 * |pderiv4 j.succ (kerrSchildRadius4 a) x| ≤ 4 * r ^ 3 * 2 :=
              mul_le_mul_of_nonneg_left (hdr_bd j.succ) (by positivity)
            have ha2 : 2 * a ^ 2 ≤ 2 * r ^ 2 := by nlinarith [ha, ha_lt_r]
            have h2 : 2 * a ^ 2 * |x 3| ≤ 2 * r ^ 2 * r :=
              mul_le_mul ha2 hx3 (abs_nonneg _) (by positivity)
            have h3 : 2 * a ^ 2 * |x 3| * |(if j.succ = (3 : Fin 4) then (1 : ℝ) else 0)| ≤
                (2 * r ^ 2 * r) * 1 :=
              mul_le_mul h2 hdel (abs_nonneg _) (by positivity)
            linarith
      _ = 10 * r ^ 3 := by ring
  have h46 : (13 * r ^ 3 * (2 * r ^ 4) + 2 * r ^ 4 * (10 * r ^ 3)) / (r ^ 4) ^ 2 = 46 / r := by
    field_simp [hr_pos.ne']
    ring
  rcases fin3_cases k with rfl | rfl | rfl
  · -- k = 0 (μ = 1)
    let N : Vec4 → ℝ := fun z => (kerrSchildRadius4 a z) ^ 3 * z 1
    have hev : pderiv4 (0 : Fin 3).succ (kerrSchildRadius4 a) =ᶠ[nhds x]
        fun z => N z / S_fn z := by
      filter_upwards [(isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos] with z hz
      exact (pderiv4_kerrSchildRadius4 a hz).2.1
    rw [pderiv4_congr_nhds hev j.succ, ← h46]
    have hN_d : DifferentiableAt ℝ N x := (hrd.pow 3).fun_mul (hcd 1)
    have hBN : |N x| ≤ 2 * r ^ 4 := by
      dsimp [N]; rw [abs_mul, abs_of_pos (pow_pos hr_pos 3)]
      nlinarith [hx1, pow_pos hr_pos 3]
    have hBdN : |pderiv4 j.succ N x| ≤ 13 * r ^ 3 := by
      have hdN : pderiv4 j.succ N x =
          3 * r ^ 2 * pderiv4 j.succ (kerrSchildRadius4 a) x * x 1 +
            r ^ 3 * pderiv4 j.succ (fun z => z 1) x := by
        dsimp [N]
        rw [pderiv4_mul (f₁ := fun z => (kerrSchildRadius4 a z) ^ 3)
              (f₂ := fun z : Vec4 => z 1) (hrd.pow 3) (hcd 1),
            pderiv4_pow hrd 2]
        dsimp [r]
      rw [hdN, pderiv4_coord]
      have hdel : |(if j.succ = (1 : Fin 4) then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      calc |3 * r ^ 2 * pderiv4 j.succ (kerrSchildRadius4 a) x * x 1 +
              r ^ 3 * (if j.succ = 1 then 1 else 0)|
          ≤ |3 * r ^ 2 * pderiv4 j.succ (kerrSchildRadius4 a) x * x 1| +
              |r ^ 3 * (if j.succ = 1 then 1 else 0)| := abs_add_le _ _
        _ = 3 * r ^ 2 * |pderiv4 j.succ (kerrSchildRadius4 a) x| * |x 1| +
              r ^ 3 * |(if j.succ = (1 : Fin 4) then (1 : ℝ) else 0)| := by
              simp only [abs_mul, abs_of_pos (by positivity : 0 < (3 : ℝ)),
                abs_of_pos (sq_pos_of_pos hr_pos), abs_of_pos (pow_pos hr_pos 3)]
        _ ≤ 3 * r ^ 2 * 2 * (2 * r) + r ^ 3 * 1 := by
              have h1 : 3 * r ^ 2 * |pderiv4 j.succ (kerrSchildRadius4 a) x| ≤ 3 * r ^ 2 * 2 :=
                mul_le_mul_of_nonneg_left (hdr_bd j.succ) (by positivity)
              have h2 := mul_le_mul h1 hx1 (abs_nonneg _) (by positivity)
              have h3 := mul_le_mul_of_nonneg_left hdel (pow_pos hr_pos 3).le
              linarith
        _ = 13 * r ^ 3 := by ring
    exact abs_pderiv4_div_le j.succ hN_d hS_d hS_pos (pow_pos hr_pos 4) hS_lo hS_hi hBN hBdN hdS_bd
  · -- k = 1 (μ = 2)
    let N : Vec4 → ℝ := fun z => (kerrSchildRadius4 a z) ^ 3 * z 2
    have hev : pderiv4 (1 : Fin 3).succ (kerrSchildRadius4 a) =ᶠ[nhds x]
        fun z => N z / S_fn z := by
      filter_upwards [(isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos] with z hz
      exact (pderiv4_kerrSchildRadius4 a hz).2.2.1
    rw [pderiv4_congr_nhds hev j.succ, ← h46]
    have hN_d : DifferentiableAt ℝ N x := (hrd.pow 3).fun_mul (hcd 2)
    have hBN : |N x| ≤ 2 * r ^ 4 := by
      dsimp [N]; rw [abs_mul, abs_of_pos (pow_pos hr_pos 3)]
      nlinarith [hx2, pow_pos hr_pos 3]
    have hBdN : |pderiv4 j.succ N x| ≤ 13 * r ^ 3 := by
      have hdN : pderiv4 j.succ N x =
          3 * r ^ 2 * pderiv4 j.succ (kerrSchildRadius4 a) x * x 2 +
            r ^ 3 * pderiv4 j.succ (fun z => z 2) x := by
        dsimp [N]
        rw [pderiv4_mul (f₁ := fun z => (kerrSchildRadius4 a z) ^ 3)
              (f₂ := fun z : Vec4 => z 2) (hrd.pow 3) (hcd 2),
            pderiv4_pow hrd 2]
        dsimp [r]
      rw [hdN, pderiv4_coord]
      have hdel : |(if j.succ = (2 : Fin 4) then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      calc |3 * r ^ 2 * pderiv4 j.succ (kerrSchildRadius4 a) x * x 2 +
              r ^ 3 * (if j.succ = 2 then 1 else 0)|
          ≤ |3 * r ^ 2 * pderiv4 j.succ (kerrSchildRadius4 a) x * x 2| +
              |r ^ 3 * (if j.succ = 2 then 1 else 0)| := abs_add_le _ _
        _ = 3 * r ^ 2 * |pderiv4 j.succ (kerrSchildRadius4 a) x| * |x 2| +
              r ^ 3 * |(if j.succ = (2 : Fin 4) then (1 : ℝ) else 0)| := by
              simp only [abs_mul, abs_of_pos (by positivity : 0 < (3 : ℝ)),
                abs_of_pos (sq_pos_of_pos hr_pos), abs_of_pos (pow_pos hr_pos 3)]
        _ ≤ 3 * r ^ 2 * 2 * (2 * r) + r ^ 3 * 1 := by
              have h1 : 3 * r ^ 2 * |pderiv4 j.succ (kerrSchildRadius4 a) x| ≤ 3 * r ^ 2 * 2 :=
                mul_le_mul_of_nonneg_left (hdr_bd j.succ) (by positivity)
              have h2 := mul_le_mul h1 hx2 (abs_nonneg _) (by positivity)
              have h3 := mul_le_mul_of_nonneg_left hdel (pow_pos hr_pos 3).le
              linarith
        _ = 13 * r ^ 3 := by ring
    exact abs_pderiv4_div_le j.succ hN_d hS_d hS_pos (pow_pos hr_pos 4) hS_lo hS_hi hBN hBdN hdS_bd
  · -- k = 2 (μ = 3)
    let P3 : Vec4 → ℝ := fun z =>
      (kerrSchildRadius4 a z) ^ 3 + a ^ 2 * kerrSchildRadius4 a z
    let N : Vec4 → ℝ := fun z => P3 z * z 3
    have hev : pderiv4 (2 : Fin 3).succ (kerrSchildRadius4 a) =ᶠ[nhds x]
        fun z => N z / S_fn z := by
      filter_upwards [(isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos] with z hz
      have h3 := (pderiv4_kerrSchildRadius4 a hz).2.2.2
      dsimp only at h3
      change pderiv4 3 (kerrSchildRadius4 a) z = _
      rw [h3]
      dsimp [N, P3, S_fn]
      ring
    rw [pderiv4_congr_nhds hev j.succ, ← h46]
    have hP3_d : DifferentiableAt ℝ P3 x :=
      (hrd.pow 3).fun_add ((differentiableAt_const (a ^ 2)).fun_mul hrd)
    have hN_d : DifferentiableAt ℝ N x := hP3_d.fun_mul (hcd 3)
    have hBP3 : |P3 x| ≤ 2 * r ^ 3 := by
      have hP3_pos : 0 < P3 x := by dsimp [P3]; positivity
      rw [abs_of_pos hP3_pos]
      dsimp [P3]
      have : a ^ 2 ≤ r ^ 2 := by nlinarith [ha, ha_lt_r]
      nlinarith [mul_le_mul_of_nonneg_right this hr_pos.le]
    have hBN : |N x| ≤ 2 * r ^ 4 := by
      dsimp [N]; rw [abs_mul]
      calc |P3 x| * |x 3| ≤ (2 * r ^ 3) * r :=
            mul_le_mul hBP3 hx3 (abs_nonneg _) (by positivity)
        _ = 2 * r ^ 4 := by ring
    have hBdN : |pderiv4 j.succ N x| ≤ 13 * r ^ 3 := by
      have hdP3 : pderiv4 j.succ P3 x =
          (3 * r ^ 2 + a ^ 2) * pderiv4 j.succ (kerrSchildRadius4 a) x := by
        dsimp [P3]
        rw [pderiv4_add (f₁ := fun z => (kerrSchildRadius4 a z) ^ 3)
              (f₂ := fun z => a ^ 2 * kerrSchildRadius4 a z)
              (hrd.pow 3) ((differentiableAt_const (a ^ 2)).fun_mul hrd),
            pderiv4_pow hrd 2, pderiv4_const_mul (a ^ 2) hrd]
        dsimp [r]; ring
      have hdN : pderiv4 j.succ N x =
          pderiv4 j.succ P3 x * x 3 + P3 x * pderiv4 j.succ (fun z => z 3) x :=
        pderiv4_mul hP3_d (hcd 3) j.succ
      rw [hdN, hdP3, pderiv4_coord]
      have hdel : |(if j.succ = (3 : Fin 4) then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      have h3r2 : 3 * r ^ 2 + a ^ 2 ≤ 4 * r ^ 2 := by nlinarith [ha, ha_lt_r]
      calc |(3 * r ^ 2 + a ^ 2) * pderiv4 j.succ (kerrSchildRadius4 a) x * x 3 +
              P3 x * (if j.succ = 3 then 1 else 0)|
          ≤ |(3 * r ^ 2 + a ^ 2) * pderiv4 j.succ (kerrSchildRadius4 a) x * x 3| +
              |P3 x * (if j.succ = 3 then 1 else 0)| := abs_add_le _ _
        _ = (3 * r ^ 2 + a ^ 2) * |pderiv4 j.succ (kerrSchildRadius4 a) x| * |x 3| +
              |P3 x| * |(if j.succ = (3 : Fin 4) then (1 : ℝ) else 0)| := by
              simp only [abs_mul, abs_of_pos (by positivity : 0 < 3 * r ^ 2 + a ^ 2)]
        _ ≤ (4 * r ^ 2) * 2 * r + (2 * r ^ 3) * 1 := by
              have h1 := mul_le_mul h3r2 (hdr_bd j.succ) (abs_nonneg _) (by positivity)
              have h2 := mul_le_mul h1 hx3 (abs_nonneg _) (by positivity)
              have h3 := mul_le_mul hBP3 hdel (abs_nonneg _) (by positivity)
              linarith
        _ ≤ 13 * r ^ 3 := by nlinarith [pow_pos hr_pos 3]
    exact abs_pderiv4_div_le j.succ hN_d hS_d hS_pos (pow_pos hr_pos 4) hS_lo hS_hi hBN hBdN hdS_bd

lemma differentiableAt_pderiv4_radius (a : ℝ) {x : Vec4} (hx : x ∈ kerrSchildPosDomain4 a)
    (μ : Fin 4) :
    DifferentiableAt ℝ (pderiv4 μ (kerrSchildRadius4 a)) x := by
  have hr_sm : ContDiffAt ℝ (⊤ : ℕ∞) (kerrSchildRadius4 a) x :=
    (contDiffOn_kerrSchildRadius4 a).contDiffAt ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx)
  have hdf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (kerrSchildRadius4 a)) x :=
    hr_sm.fderiv_right (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.contDiffAt.comp x
    hdf).differentiableAt (by simp)

lemma ekOuter_profile_bounds {a : ℝ} (ha : 0 < a) {x : Vec4}
    (hx : x ∈ stationaryCylinder4 (exteriorBall3 (2 * a))) :
    let r := kerrSchildRadius4 a x
    |kerrSchildProfile4 a x| ≤ a / r ∧
    (∀ k : Fin 3, |pderiv4 k.succ (kerrSchildProfile4 a) x| ≤ 22 * a / r ^ 2) ∧
    (∀ j k : Fin 3,
      |pderiv4 j.succ (pderiv4 k.succ (kerrSchildProfile4 a)) x| ≤ 1432 * a / r ^ 3) := by
  obtain ⟨hx_pos, _, _, ha_lt_r, _, _, hx3, hS_lo, hS_hi, hdr_bd⟩ :=
    ekOuter_basic_bounds ha hx
  intro r
  have hr_pos : 0 < r := hx_pos
  have ha2_le : a ^ 2 ≤ r ^ 2 := by nlinarith [ha, ha_lt_r]
  have hx3_2 : (x 3) ^ 2 ≤ r ^ 2 := by
    have := sq_le_sq.mpr (by rwa [abs_of_pos hr_pos] : |x 3| ≤ |r|)
    exact this
  let S_fn : Vec4 → ℝ := fun z => (kerrSchildRadius4 a z) ^ 4 + a ^ 2 * (z 3) ^ 2
  have hS_pos : 0 < S_fn x := by dsimp [S_fn]; nlinarith [pow_pos hr_pos 4, hS_lo]
  have hrd : DifferentiableAt ℝ (kerrSchildRadius4 a) x :=
    ((contDiffOn_kerrSchildRadius4 a).contDiffAt
      ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos)).differentiableAt (by simp)
  have hcd : ∀ ν : Fin 4, DifferentiableAt ℝ (fun z : Vec4 => z ν) x :=
    fun ν => (contDiff_vec4_coord ν).contDiffAt.differentiableAt (by simp)
  have hS_d : DifferentiableAt ℝ S_fn x :=
    (hrd.pow 4).fun_add ((differentiableAt_const (a ^ 2)).fun_mul ((hcd 3).pow 2))
  have hdS_bd : ∀ j : Fin 3, |pderiv4 j.succ S_fn x| ≤ 10 * r ^ 3 := by
    intro j
    have hdS_eq : pderiv4 j.succ S_fn x =
        4 * r ^ 3 * pderiv4 j.succ (kerrSchildRadius4 a) x +
          a ^ 2 * (2 * (x 3) ^ 1 * pderiv4 j.succ (fun z => z 3) x) := by
      dsimp [S_fn]
      rw [pderiv4_add (f₁ := fun z => (kerrSchildRadius4 a z) ^ 4)
            (f₂ := fun z : Vec4 => a ^ 2 * (z 3) ^ 2)
            (hrd.pow 4) ((differentiableAt_const (a ^ 2)).fun_mul ((hcd 3).pow 2)),
          pderiv4_pow hrd 3,
          pderiv4_const_mul (a ^ 2) (f := fun z : Vec4 => (z 3) ^ 2) ((hcd 3).pow 2),
          pderiv4_pow (hcd 3) 1]
      dsimp [r]
    rw [hdS_eq, pderiv4_coord]
    have hdel : |(if j.succ = (3 : Fin 4) then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    calc |4 * r ^ 3 * pderiv4 j.succ (kerrSchildRadius4 a) x +
            a ^ 2 * (2 * (x 3) ^ 1 * (if j.succ = 3 then 1 else 0))|
        ≤ |4 * r ^ 3 * pderiv4 j.succ (kerrSchildRadius4 a) x| +
            |a ^ 2 * (2 * (x 3) ^ 1 * (if j.succ = 3 then 1 else 0))| := abs_add_le _ _
      _ = 4 * r ^ 3 * |pderiv4 j.succ (kerrSchildRadius4 a) x| +
            2 * a ^ 2 * |x 3| * |(if j.succ = (3 : Fin 4) then (1 : ℝ) else 0)| := by
            simp only [pow_one, abs_mul, abs_of_pos (by positivity : 0 < (4 : ℝ)),
              abs_of_pos (pow_pos hr_pos 3), abs_of_pos (sq_pos_of_pos ha),
              abs_of_pos (by positivity : 0 < (2 : ℝ))]
            ring
      _ ≤ 4 * r ^ 3 * 2 + 2 * r ^ 2 * r * 1 := by
            have h1 := mul_le_mul_of_nonneg_left (hdr_bd j.succ) (by positivity : 0 ≤ 4 * r ^ 3)
            have h2 := mul_le_mul (by nlinarith : 2 * a ^ 2 ≤ 2 * r ^ 2) hx3 (abs_nonneg _)
              (by positivity)
            have h3 := mul_le_mul h2 hdel (abs_nonneg _) (by positivity)
            linarith
      _ = 10 * r ^ 3 := by ring
  refine ⟨?_, ?_, ?_⟩
  · -- |H| ≤ a / r
    unfold kerrSchildProfile4
    rw [abs_div, abs_of_pos (by positivity : 0 < a * r ^ 3), abs_of_pos hS_pos]
    rw [div_le_div_iff₀ hS_pos hr_pos]
    nlinarith [hS_lo, ha]
  · -- |∂_k H| ≤ 22 * a / r ^ 2
    intro k
    have hdH := (pderiv4_kerrSchildProfile_and_nullCov ha hx_pos k.succ).1
    dsimp only at hdH
    rw [hdH, abs_div, abs_of_pos (sq_pos_of_pos hS_pos), div_le_div_iff₀ (sq_pos_of_pos hS_pos)
      (sq_pos_of_pos hr_pos)]
    have hdel : |(if k.succ = (3 : Fin 4) then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have hterm1 : |-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2| ≤ 4 * r ^ 4 := by
      calc |-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2|
          ≤ |-r ^ 4| + |3 * a ^ 2 * (x 3) ^ 2| := abs_add_le _ _
        _ = r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2 := by
              rw [abs_neg, abs_of_pos (pow_pos hr_pos 4), abs_of_nonneg (by positivity)]
        _ ≤ 4 * r ^ 4 := by nlinarith [mul_le_mul ha2_le hx3_2 (sq_nonneg _) (sq_nonneg _)]
    have hnum_bd :
        |a * r ^ 2 * ((-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) * pderiv4 k.succ (kerrSchildRadius4 a) x -
          2 * a ^ 2 * r * x 3 * (if k.succ = 3 then 1 else 0))| ≤ 10 * a * r ^ 6 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < a * r ^ 2)]
      have hinner :
          |(-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) * pderiv4 k.succ (kerrSchildRadius4 a) x -
            2 * a ^ 2 * r * x 3 * (if k.succ = 3 then 1 else 0)| ≤ 10 * r ^ 4 := by
        calc |(-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) * pderiv4 k.succ (kerrSchildRadius4 a) x -
                2 * a ^ 2 * r * x 3 * (if k.succ = 3 then 1 else 0)|
            ≤ |(-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) * pderiv4 k.succ (kerrSchildRadius4 a) x| +
                |2 * a ^ 2 * r * x 3 * (if k.succ = 3 then 1 else 0)| := abs_sub _ _
          _ = |-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2| * |pderiv4 k.succ (kerrSchildRadius4 a) x| +
                2 * a ^ 2 * r * |x 3| * |(if k.succ = (3 : Fin 4) then (1 : ℝ) else 0)| := by
                simp only [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)),
                  abs_of_pos (sq_pos_of_pos ha), abs_of_pos hr_pos]
          _ ≤ (4 * r ^ 4) * 2 + (2 * r ^ 2 * r) * r * 1 := by
                have h1 := mul_le_mul hterm1 (hdr_bd k.succ) (abs_nonneg _) (by positivity)
                have h2 : 2 * a ^ 2 * r ≤ 2 * r ^ 2 * r :=
                  mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
                have h3 := mul_le_mul h2 hx3 (abs_nonneg _) (by positivity)
                have h4 := mul_le_mul h3 hdel (abs_nonneg _) (by positivity)
                linarith
          _ = 10 * r ^ 4 := by ring
      calc a * r ^ 2 *
              |(-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) * pderiv4 k.succ (kerrSchildRadius4 a) x -
                2 * a ^ 2 * r * x 3 * (if k.succ = 3 then 1 else 0)|
          ≤ a * r ^ 2 * (10 * r ^ 4) := mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = 10 * a * r ^ 6 := by ring
    have hS2 : (r ^ 4) ^ 2 ≤ (S_fn x) ^ 2 := sq_le_sq' (by nlinarith [pow_pos hr_pos 4]) hS_lo
    calc |a * kerrSchildRadius4 a x ^ 2 *
            ((-kerrSchildRadius4 a x ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) *
              pderiv4 k.succ (kerrSchildRadius4 a) x -
              2 * a ^ 2 * kerrSchildRadius4 a x * x 3 * (if k.succ = 3 then 1 else 0))| * r ^ 2
        ≤ (10 * a * r ^ 6) * r ^ 2 := mul_le_mul_of_nonneg_right hnum_bd (sq_nonneg r)
      _ ≤ 22 * a * (r ^ 4) ^ 2 := by nlinarith [ha, pow_pos hr_pos 8]
      _ ≤ 22 * a * (S_fn x) ^ 2 := mul_le_mul_of_nonneg_left hS2 (by positivity)
  · -- |∂_j ∂_k H| ≤ 1432 * a / r ^ 3
    intro j k
    have hdd_r := ekOuter_second_deriv_radius_le ha hx j k
    let c3 : ℝ := if k.succ = (3 : Fin 4) then 1 else 0
    have hc3_bd : |c3| ≤ 1 := by dsimp [c3]; split_ifs <;> norm_num
    let Q1 : Vec4 → ℝ := fun z =>
      -(kerrSchildRadius4 a z) ^ 6 + 3 * a ^ 2 * (kerrSchildRadius4 a z) ^ 2 * (z 3) ^ 2
    let Q2 : Vec4 → ℝ := fun z => 2 * a ^ 2 * (kerrSchildRadius4 a z) ^ 3 * z 3 * c3
    let N_H : Vec4 → ℝ := fun z =>
      a * (Q1 z * pderiv4 k.succ (kerrSchildRadius4 a) z - Q2 z)
    let D_H : Vec4 → ℝ := fun z => (S_fn z) ^ 2
    have hev : pderiv4 k.succ (kerrSchildProfile4 a) =ᶠ[nhds x] fun z => N_H z / D_H z := by
      filter_upwards [(isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos] with z hz
      have hdHz := (pderiv4_kerrSchildProfile_and_nullCov ha hz k.succ).1
      dsimp only at hdHz
      rw [hdHz]
      dsimp [N_H, Q1, Q2, D_H, S_fn, c3]
      ring
    rw [pderiv4_congr_nhds hev j.succ]
    have h1432 :
        (258 * a * r ^ 5 * (4 * r ^ 8) + 10 * a * r ^ 6 * (40 * r ^ 7)) / (r ^ 8) ^ 2 =
          1432 * a / r ^ 3 := by
      field_simp [hr_pos.ne']
      ring
    rw [← h1432]
    have hQ1_d : DifferentiableAt ℝ Q1 x :=
      (hrd.pow 6).neg.fun_add
        (((differentiableAt_const (3 * a ^ 2)).fun_mul (hrd.pow 2)).fun_mul ((hcd 3).pow 2))
    have hQ2_d : DifferentiableAt ℝ Q2 x :=
      (((differentiableAt_const (2 * a ^ 2)).fun_mul (hrd.pow 3)).fun_mul (hcd 3)).fun_mul
        (differentiableAt_const c3)
    have hdrk_d : DifferentiableAt ℝ (pderiv4 k.succ (kerrSchildRadius4 a)) x :=
      differentiableAt_pderiv4_radius a hx_pos k.succ
    have hN_d : DifferentiableAt ℝ N_H x :=
      (differentiableAt_const a).fun_mul ((hQ1_d.fun_mul hdrk_d).fun_sub hQ2_d)
    have hD_d : DifferentiableAt ℝ D_H x := hS_d.pow 2
    have hD_pos : 0 < D_H x := sq_pos_of_pos hS_pos
    have hD_lo : r ^ 8 ≤ D_H x := by
      have : (r ^ 4) ^ 2 ≤ (S_fn x) ^ 2 := sq_le_sq' (by nlinarith [pow_pos hr_pos 4]) hS_lo
      linarith [show (r ^ 4) ^ 2 = r ^ 8 by ring]
    have hD_hi : D_H x ≤ 4 * r ^ 8 := by
      have : (S_fn x) ^ 2 ≤ (2 * r ^ 4) ^ 2 := sq_le_sq' (by nlinarith [hS_pos]) hS_hi
      linarith [show (2 * r ^ 4) ^ 2 = 4 * r ^ 8 by ring]
    have hBQ1 : |Q1 x| ≤ 4 * r ^ 6 := by
      dsimp [Q1]
      calc |-r ^ 6 + 3 * a ^ 2 * r ^ 2 * (x 3) ^ 2|
          ≤ |-r ^ 6| + |3 * a ^ 2 * r ^ 2 * (x 3) ^ 2| := abs_add_le _ _
        _ = r ^ 6 + 3 * a ^ 2 * r ^ 2 * (x 3) ^ 2 := by
              rw [abs_neg, abs_of_pos (pow_pos hr_pos 6), abs_of_nonneg (by positivity)]
        _ ≤ 4 * r ^ 6 := by
              have : a ^ 2 * (x 3) ^ 2 ≤ r ^ 2 * r ^ 2 :=
                mul_le_mul ha2_le hx3_2 (sq_nonneg _) (sq_nonneg _)
              nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg r)]
    have hBQ2 : |Q2 x| ≤ 2 * r ^ 6 := by
      change |2 * a ^ 2 * r ^ 3 * x 3 * c3| ≤ 2 * r ^ 6
      simp only [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)),
        abs_of_pos (sq_pos_of_pos ha), abs_of_pos (pow_pos hr_pos 3)]
      have h1 : 2 * a ^ 2 * r ^ 3 ≤ 2 * r ^ 2 * r ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 := mul_le_mul h1 hx3 (abs_nonneg _) (by positivity)
      have h3 := mul_le_mul h2 hc3_bd (abs_nonneg _) (by positivity)
      linarith [show 2 * r ^ 2 * r ^ 3 * r * 1 = 2 * r ^ 6 by ring]
    have hBN : |N_H x| ≤ 10 * a * r ^ 6 := by
      dsimp [N_H]; rw [abs_mul, abs_of_pos ha]
      have h1 : |Q1 x * pderiv4 k.succ (kerrSchildRadius4 a) x - Q2 x| ≤ 10 * r ^ 6 := by
        calc |Q1 x * pderiv4 k.succ (kerrSchildRadius4 a) x - Q2 x|
            ≤ |Q1 x * pderiv4 k.succ (kerrSchildRadius4 a) x| + |Q2 x| := abs_sub _ _
          _ = |Q1 x| * |pderiv4 k.succ (kerrSchildRadius4 a) x| + |Q2 x| := by rw [abs_mul]
          _ ≤ (4 * r ^ 6) * 2 + 2 * r ^ 6 := by
                have := mul_le_mul hBQ1 (hdr_bd k.succ) (abs_nonneg _) (by positivity)
                linarith
          _ = 10 * r ^ 6 := by ring
      nlinarith [h1, ha]
    have hBdQ1 : |pderiv4 j.succ Q1 x| ≤ 30 * r ^ 5 := by
      have hQ1_eq : Q1 = fun z => (-1 : ℝ) * (kerrSchildRadius4 a z) ^ 6 +
          (3 * a ^ 2 * (kerrSchildRadius4 a z) ^ 2) * (z 3) ^ 2 := by
        ext z; dsimp [Q1]; ring
      have hdQ1 : pderiv4 j.succ Q1 x =
          (-6 * r ^ 5 + 6 * a ^ 2 * r * (x 3) ^ 2) * pderiv4 j.succ (kerrSchildRadius4 a) x +
            6 * a ^ 2 * r ^ 2 * x 3 * pderiv4 j.succ (fun z => z 3) x := by
        rw [hQ1_eq,
            pderiv4_add (f₁ := fun z => (-1 : ℝ) * (kerrSchildRadius4 a z) ^ 6)
              (f₂ := fun z => (3 * a ^ 2 * (kerrSchildRadius4 a z) ^ 2) * (z 3) ^ 2)
              ((differentiableAt_const (-1)).fun_mul (hrd.pow 6))
              (((differentiableAt_const (3 * a ^ 2)).fun_mul (hrd.pow 2)).fun_mul ((hcd 3).pow 2)),
            pderiv4_const_mul (-1) (f := fun z => (kerrSchildRadius4 a z) ^ 6) (hrd.pow 6),
            pderiv4_pow hrd 5,
            pderiv4_mul (f₁ := fun z => 3 * a ^ 2 * (kerrSchildRadius4 a z) ^ 2)
              (f₂ := fun z : Vec4 => (z 3) ^ 2)
              ((differentiableAt_const (3 * a ^ 2)).fun_mul (hrd.pow 2)) ((hcd 3).pow 2),
            pderiv4_const_mul (3 * a ^ 2) (f := fun z => (kerrSchildRadius4 a z) ^ 2) (hrd.pow 2),
            pderiv4_pow hrd 1, pderiv4_pow (hcd 3) 1]
        dsimp [r]; ring
      rw [hdQ1, pderiv4_coord]
      have hdel : |(if j.succ = (3 : Fin 4) then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      have hc1 : |-6 * r ^ 5 + 6 * a ^ 2 * r * (x 3) ^ 2| ≤ 12 * r ^ 5 := by
        calc |-6 * r ^ 5 + 6 * a ^ 2 * r * (x 3) ^ 2|
            ≤ |-6 * r ^ 5| + |6 * a ^ 2 * r * (x 3) ^ 2| := abs_add_le _ _
          _ = 6 * r ^ 5 + 6 * a ^ 2 * r * (x 3) ^ 2 := by
                rw [show -6 * r ^ 5 = -(6 * r ^ 5) by ring, abs_neg,
                    abs_of_pos (by positivity), abs_of_nonneg (by positivity)]
          _ ≤ 12 * r ^ 5 := by
                have : a ^ 2 * (x 3) ^ 2 ≤ r ^ 2 * r ^ 2 :=
                  mul_le_mul ha2_le hx3_2 (sq_nonneg _) (sq_nonneg _)
                nlinarith [mul_le_mul_of_nonneg_right this hr_pos.le]
      calc |(-6 * r ^ 5 + 6 * a ^ 2 * r * (x 3) ^ 2) * pderiv4 j.succ (kerrSchildRadius4 a) x +
              6 * a ^ 2 * r ^ 2 * x 3 * (if j.succ = 3 then 1 else 0)|
          ≤ |(-6 * r ^ 5 + 6 * a ^ 2 * r * (x 3) ^ 2) * pderiv4 j.succ (kerrSchildRadius4 a) x| +
              |6 * a ^ 2 * r ^ 2 * x 3 * (if j.succ = 3 then 1 else 0)| := abs_add_le _ _
        _ = |-6 * r ^ 5 + 6 * a ^ 2 * r * (x 3) ^ 2| * |pderiv4 j.succ (kerrSchildRadius4 a) x| +
              6 * a ^ 2 * r ^ 2 * |x 3| * |(if j.succ = (3 : Fin 4) then (1 : ℝ) else 0)| := by
              simp only [abs_mul, abs_of_pos (by positivity : 0 < (6 : ℝ)),
                abs_of_pos (sq_pos_of_pos ha), abs_of_pos (sq_pos_of_pos hr_pos)]
        _ ≤ (12 * r ^ 5) * 2 + (6 * r ^ 2 * r ^ 2) * r * 1 := by
              have h1 := mul_le_mul hc1 (hdr_bd j.succ) (abs_nonneg _) (by positivity)
              have h2 : 6 * a ^ 2 * r ^ 2 ≤ 6 * r ^ 2 * r ^ 2 :=
                mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)
              have h3 := mul_le_mul h2 hx3 (abs_nonneg _) (by positivity)
              have h4 := mul_le_mul h3 hdel (abs_nonneg _) (by positivity)
              linarith
        _ = 30 * r ^ 5 := by ring
    have hBdQ2 : |pderiv4 j.succ Q2 x| ≤ 14 * r ^ 5 := by
      have hQ2_eq : Q2 = fun z => c3 * ((2 * a ^ 2 * (kerrSchildRadius4 a z) ^ 3) * z 3) := by
        ext z; dsimp [Q2]; ring
      have hdQ2 : pderiv4 j.succ Q2 x =
          c3 * (6 * a ^ 2 * r ^ 2 * pderiv4 j.succ (kerrSchildRadius4 a) x * x 3 +
            2 * a ^ 2 * r ^ 3 * pderiv4 j.succ (fun z => z 3) x) := by
        rw [hQ2_eq,
            pderiv4_const_mul c3
              (f := fun z => (2 * a ^ 2 * (kerrSchildRadius4 a z) ^ 3) * z 3)
              (((differentiableAt_const (2 * a ^ 2)).fun_mul (hrd.pow 3)).fun_mul (hcd 3)),
            pderiv4_mul (f₁ := fun z => 2 * a ^ 2 * (kerrSchildRadius4 a z) ^ 3)
              (f₂ := fun z : Vec4 => z 3)
              ((differentiableAt_const (2 * a ^ 2)).fun_mul (hrd.pow 3)) (hcd 3),
            pderiv4_const_mul (2 * a ^ 2) (f := fun z => (kerrSchildRadius4 a z) ^ 3) (hrd.pow 3),
            pderiv4_pow hrd 2]
        dsimp [r]; ring
      rw [hdQ2, pderiv4_coord, abs_mul]
      have hdel : |(if j.succ = (3 : Fin 4) then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      have hinner :
          |6 * a ^ 2 * r ^ 2 * pderiv4 j.succ (kerrSchildRadius4 a) x * x 3 +
            2 * a ^ 2 * r ^ 3 * (if j.succ = 3 then 1 else 0)| ≤ 14 * r ^ 5 := by
        calc |6 * a ^ 2 * r ^ 2 * pderiv4 j.succ (kerrSchildRadius4 a) x * x 3 +
                2 * a ^ 2 * r ^ 3 * (if j.succ = 3 then 1 else 0)|
            ≤ |6 * a ^ 2 * r ^ 2 * pderiv4 j.succ (kerrSchildRadius4 a) x * x 3| +
                |2 * a ^ 2 * r ^ 3 * (if j.succ = 3 then 1 else 0)| := abs_add_le _ _
          _ = 6 * a ^ 2 * r ^ 2 * |pderiv4 j.succ (kerrSchildRadius4 a) x| * |x 3| +
                2 * a ^ 2 * r ^ 3 * |(if j.succ = (3 : Fin 4) then (1 : ℝ) else 0)| := by
                simp only [abs_mul, abs_of_pos (by positivity : 0 < (6 : ℝ)),
                  abs_of_pos (by positivity : 0 < (2 : ℝ)), abs_of_pos (sq_pos_of_pos ha),
                  abs_of_pos (sq_pos_of_pos hr_pos), abs_of_pos (pow_pos hr_pos 3)]
          _ ≤ (6 * r ^ 2 * r ^ 2) * 2 * r + (2 * r ^ 2 * r ^ 3) * 1 := by
                have h1 : 6 * a ^ 2 * r ^ 2 ≤ 6 * r ^ 2 * r ^ 2 :=
                  mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)
                have h2 := mul_le_mul h1 (hdr_bd j.succ) (abs_nonneg _) (by positivity)
                have h3 := mul_le_mul h2 hx3 (abs_nonneg _) (by positivity)
                have h4 : 2 * a ^ 2 * r ^ 3 ≤ 2 * r ^ 2 * r ^ 3 :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                have h5 := mul_le_mul h4 hdel (abs_nonneg _) (by positivity)
                linarith
          _ = 14 * r ^ 5 := by ring
      calc |c3| * |6 * a ^ 2 * r ^ 2 * pderiv4 j.succ (kerrSchildRadius4 a) x * x 3 +
              2 * a ^ 2 * r ^ 3 * (if j.succ = 3 then 1 else 0)|
          ≤ 1 * (14 * r ^ 5) := mul_le_mul hc3_bd hinner (abs_nonneg _) zero_le_one
        _ = 14 * r ^ 5 := one_mul _
    have hBdN : |pderiv4 j.succ N_H x| ≤ 258 * a * r ^ 5 := by
      have hdN : pderiv4 j.succ N_H x =
          a * ((pderiv4 j.succ Q1 x * pderiv4 k.succ (kerrSchildRadius4 a) x +
            Q1 x * pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x) -
              pderiv4 j.succ Q2 x) := by
        have hNH_eq : N_H = fun z => a * ((Q1 z * pderiv4 k.succ (kerrSchildRadius4 a) z) - Q2 z) := rfl
        rw [hNH_eq,
            pderiv4_const_mul a (f := fun z => (Q1 z * pderiv4 k.succ (kerrSchildRadius4 a) z) - Q2 z)
              ((hQ1_d.fun_mul hdrk_d).fun_sub hQ2_d),
            pderiv4_sub (f₁ := fun z => Q1 z * pderiv4 k.succ (kerrSchildRadius4 a) z) (f₂ := Q2)
              (hQ1_d.fun_mul hdrk_d) hQ2_d,
            pderiv4_mul (f₁ := Q1) (f₂ := pderiv4 k.succ (kerrSchildRadius4 a)) hQ1_d hdrk_d]
      rw [hdN, abs_mul, abs_of_pos ha]
      have hinner :
          |(pderiv4 j.succ Q1 x * pderiv4 k.succ (kerrSchildRadius4 a) x +
              Q1 x * pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x) -
            pderiv4 j.succ Q2 x| ≤ 258 * r ^ 5 := by
        calc |(pderiv4 j.succ Q1 x * pderiv4 k.succ (kerrSchildRadius4 a) x +
                Q1 x * pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x) -
              pderiv4 j.succ Q2 x|
            ≤ |pderiv4 j.succ Q1 x * pderiv4 k.succ (kerrSchildRadius4 a) x +
                Q1 x * pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x| +
              |pderiv4 j.succ Q2 x| := abs_sub _ _
          _ ≤ |pderiv4 j.succ Q1 x| * |pderiv4 k.succ (kerrSchildRadius4 a) x| +
                |Q1 x| * |pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x| +
                |pderiv4 j.succ Q2 x| := by
                have := abs_add_le
                  (pderiv4 j.succ Q1 x * pderiv4 k.succ (kerrSchildRadius4 a) x)
                  (Q1 x * pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x)
                rw [abs_mul, abs_mul] at this
                linarith
          _ ≤ (30 * r ^ 5) * 2 + (4 * r ^ 6) * (46 / r) + 14 * r ^ 5 := by
                have h1 := mul_le_mul hBdQ1 (hdr_bd k.succ) (abs_nonneg _) (by positivity)
                have h2 := mul_le_mul hBQ1 hdd_r (abs_nonneg _) (by positivity)
                have h2' : 4 * r ^ 6 * (46 / kerrSchildRadius4 a x) = 4 * r ^ 6 * (46 / r) := rfl
                linarith
          _ = 258 * r ^ 5 := by field_simp [hr_pos.ne']; ring
      calc a * |(pderiv4 j.succ Q1 x * pderiv4 k.succ (kerrSchildRadius4 a) x +
              Q1 x * pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x) -
            pderiv4 j.succ Q2 x|
          ≤ a * (258 * r ^ 5) := mul_le_mul_of_nonneg_left hinner ha.le
        _ = 258 * a * r ^ 5 := by ring
    have hBdD : |pderiv4 j.succ D_H x| ≤ 40 * r ^ 7 := by
      have hdD : pderiv4 j.succ D_H x = 2 * (S_fn x) ^ 1 * pderiv4 j.succ S_fn x := by
        dsimp [D_H]
        simpa using pderiv4_pow hS_d 1 j.succ
      rw [hdD, pow_one, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)),
          abs_of_pos hS_pos]
      have h1 : 2 * S_fn x ≤ 2 * (2 * r ^ 4) := by linarith
      have h2 := mul_le_mul h1 (hdS_bd j) (abs_nonneg _) (by positivity)
      linarith [show 2 * (2 * r ^ 4) * (10 * r ^ 3) = 40 * r ^ 7 by ring]
    exact abs_pderiv4_div_le (N := N_H) (D := D_H) j.succ hN_d hD_d hD_pos
      (pow_pos hr_pos 8) hD_lo hD_hi hBN hBdN hBdD

lemma ekOuter_nullCov12_helper {a : ℝ} (ha : 0 < a) {x : Vec4}
    (hx : x ∈ stationaryCylinder4 (exteriorBall3 (2 * a)))
    {u v : Vec4 → ℝ} {c₁ c₂ : ℝ} (j k : Fin 3)
    (hu_d : DifferentiableAt ℝ u x) (hv_d : DifferentiableAt ℝ v x)
    (hu_bd : |u x| ≤ 2 * kerrSchildRadius4 a x)
    (hv_bd : |v x| ≤ 2 * kerrSchildRadius4 a x)
    (hdu_bd : |pderiv4 j.succ u x| ≤ 1) (hdv_bd : |pderiv4 j.succ v x| ≤ 1)
    (hc1_bd : |c₁| ≤ 1) (hc2_bd : |c₂| ≤ 1) :
    let r := kerrSchildRadius4 a x
    let N : Vec4 → ℝ := fun z =>
      (((a ^ 2 - (kerrSchildRadius4 a z) ^ 2) * u z -
        2 * a * kerrSchildRadius4 a z * v z) * pderiv4 k.succ (kerrSchildRadius4 a) z +
        ((kerrSchildRadius4 a z) ^ 2 + a ^ 2) * (kerrSchildRadius4 a z * c₁ + a * c₂))
    let D : Vec4 → ℝ := fun z => ((kerrSchildRadius4 a z) ^ 2 + a ^ 2) ^ 2
    |N x / D x| ≤ 16 / r ∧
    |pderiv4 j.succ (fun z => N z / D z) x| ≤ 1560 / r ^ 2 := by
  obtain ⟨hx_pos, _, _, ha_lt_r, _, _, _, _, _, hdr_bd⟩ := ekOuter_basic_bounds ha hx
  have hdd_r := ekOuter_second_deriv_radius_le ha hx j k
  intro r N D
  have hr_pos : 0 < r := hx_pos
  have ha2_le : a ^ 2 ≤ r ^ 2 := by nlinarith only [ha, ha_lt_r]
  have hrd : DifferentiableAt ℝ (kerrSchildRadius4 a) x :=
    ((contDiffOn_kerrSchildRadius4 a).contDiffAt
      ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos)).differentiableAt (by simp)
  have hdrk_d : DifferentiableAt ℝ (pderiv4 k.succ (kerrSchildRadius4 a)) x :=
    differentiableAt_pderiv4_radius a hx_pos k.succ
  let A : Vec4 → ℝ := fun z =>
    (a ^ 2 - (kerrSchildRadius4 a z) ^ 2) * u z - 2 * a * kerrSchildRadius4 a z * v z
  let B : Vec4 → ℝ := fun z =>
    ((kerrSchildRadius4 a z) ^ 2 + a ^ 2) * (kerrSchildRadius4 a z * c₁ + a * c₂)
  have hN_eq : N = fun z => A z * pderiv4 k.succ (kerrSchildRadius4 a) z + B z := rfl
  have hA_d : DifferentiableAt ℝ A x :=
    (((differentiableAt_const (a ^ 2)).fun_sub (hrd.pow 2)).fun_mul hu_d).fun_sub
      (((differentiableAt_const (2 * a)).fun_mul hrd).fun_mul hv_d)
  have hB_d : DifferentiableAt ℝ B x :=
    ((hrd.pow 2).fun_add (differentiableAt_const (a ^ 2))).fun_mul
      ((hrd.fun_mul (differentiableAt_const c₁)).fun_add (differentiableAt_const (a * c₂)))
  have hN_d : DifferentiableAt ℝ N x := (hA_d.fun_mul hdrk_d).fun_add hB_d
  have hD_base_d : DifferentiableAt ℝ (fun z => (kerrSchildRadius4 a z) ^ 2 + a ^ 2) x :=
    (hrd.pow 2).fun_add (differentiableAt_const (a ^ 2))
  have hD_d : DifferentiableAt ℝ D x := hD_base_d.pow 2
  have hD_pos : 0 < D x := by dsimp [D]; positivity
  have hD_lo : r ^ 4 ≤ D x := by
    dsimp [D]; nlinarith only [sq_nonneg a, sq_pos_of_pos hr_pos]
  have hD_hi : D x ≤ 4 * r ^ 4 := by
    dsimp [D]
    have : (r ^ 2 + a ^ 2) ^ 2 ≤ (2 * r ^ 2) ^ 2 :=
      sq_le_sq' (by nlinarith only [sq_pos_of_pos hr_pos, ha2_le]) (by linarith only [ha2_le])
    linarith only [this, show (2 * r ^ 2) ^ 2 = 4 * r ^ 4 by ring]
  have har_abs : |a ^ 2 - r ^ 2| ≤ r ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith only [sq_nonneg a, ha2_le]
  have hrc_abs : |r * c₁ + a * c₂| ≤ 2 * r := by
    calc |r * c₁ + a * c₂|
        ≤ |r * c₁| + |a * c₂| := abs_add_le _ _
      _ = r * |c₁| + a * |c₂| := by rw [abs_mul, abs_mul, abs_of_pos hr_pos, abs_of_pos ha]
      _ ≤ r * 1 + r * 1 := by
            have h1 := mul_le_mul_of_nonneg_left hc1_bd hr_pos.le
            have h2 := mul_le_mul (le_of_lt ha_lt_r) hc2_bd (abs_nonneg _) hr_pos.le
            linarith only [h1, h2]
      _ = 2 * r := by ring
  have hBA : |A x| ≤ 6 * r ^ 3 := by
    dsimp [A]
    calc |(a ^ 2 - r ^ 2) * u x - 2 * a * r * v x|
        ≤ |(a ^ 2 - r ^ 2) * u x| + |2 * a * r * v x| := abs_sub _ _
      _ = |a ^ 2 - r ^ 2| * |u x| + 2 * a * r * |v x| := by
            simp only [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)),
              abs_of_pos ha, abs_of_pos hr_pos]
      _ ≤ r ^ 2 * (2 * r) + (2 * r * r) * (2 * r) := by
            have h1 := mul_le_mul har_abs hu_bd (abs_nonneg _) (sq_nonneg r)
            have h2 : 2 * a * r ≤ 2 * r * r := by nlinarith only [ha_lt_r, hr_pos]
            have h3 := mul_le_mul h2 hv_bd (abs_nonneg _) (by positivity)
            linarith only [h1, h3]
      _ = 6 * r ^ 3 := by ring
  have hBB : |B x| ≤ 4 * r ^ 3 := by
    dsimp [B]
    rw [abs_mul, abs_of_pos (by positivity : 0 < r ^ 2 + a ^ 2)]
    calc (r ^ 2 + a ^ 2) * |r * c₁ + a * c₂|
        ≤ (2 * r ^ 2) * (2 * r) :=
          mul_le_mul (by linarith only [ha2_le]) hrc_abs (abs_nonneg _) (by positivity)
      _ = 4 * r ^ 3 := by ring
  have hBN : |N x| ≤ 16 * r ^ 3 := by
    rw [hN_eq]
    calc |A x * pderiv4 k.succ (kerrSchildRadius4 a) x + B x|
        ≤ |A x * pderiv4 k.succ (kerrSchildRadius4 a) x| + |B x| := abs_add_le _ _
      _ = |A x| * |pderiv4 k.succ (kerrSchildRadius4 a) x| + |B x| := by rw [abs_mul]
      _ ≤ (6 * r ^ 3) * 2 + 4 * r ^ 3 := by
            have h1 := mul_le_mul hBA (hdr_bd k.succ) (abs_nonneg _) (by positivity)
            linarith only [h1, hBB]
      _ = 16 * r ^ 3 := by ring
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos hD_pos, div_le_div_iff₀ hD_pos hr_pos]
    have h1 := mul_le_mul_of_nonneg_right hBN hr_pos.le
    have h2 : (16 * r ^ 3) * r = 16 * r ^ 4 := by ring
    linarith only [h1, h2, hD_lo, ha]
  · have h1560 :
        (326 * r ^ 2 * (4 * r ^ 4) + 16 * r ^ 3 * (16 * r ^ 3)) / (r ^ 4) ^ 2 = 1560 / r ^ 2 := by
      field_simp [hr_pos.ne']
      ring
    rw [← h1560]
    have hBdA : |pderiv4 j.succ A x| ≤ 19 * r ^ 2 := by
      have hdA : pderiv4 j.succ A x =
          (-2 * r * pderiv4 j.succ (kerrSchildRadius4 a) x * u x +
            (a ^ 2 - r ^ 2) * pderiv4 j.succ u x) -
          (2 * a * pderiv4 j.succ (kerrSchildRadius4 a) x * v x +
            2 * a * r * pderiv4 j.succ v x) := by
        have hA_eq : A = fun z => ((a ^ 2 - (kerrSchildRadius4 a z) ^ 2) * u z) -
            ((2 * a * kerrSchildRadius4 a z) * v z) := rfl
        rw [hA_eq,
            pderiv4_sub (f₁ := fun z => (a ^ 2 - (kerrSchildRadius4 a z) ^ 2) * u z)
              (f₂ := fun z => (2 * a * kerrSchildRadius4 a z) * v z)
              (((differentiableAt_const (a ^ 2)).fun_sub (hrd.pow 2)).fun_mul hu_d)
              (((differentiableAt_const (2 * a)).fun_mul hrd).fun_mul hv_d),
            pderiv4_mul (f₁ := fun z => a ^ 2 - (kerrSchildRadius4 a z) ^ 2) (f₂ := u)
              ((differentiableAt_const (a ^ 2)).fun_sub (hrd.pow 2)) hu_d,
            pderiv4_sub (f₁ := fun _ => a ^ 2) (f₂ := fun z => (kerrSchildRadius4 a z) ^ 2)
              (differentiableAt_const (a ^ 2)) (hrd.pow 2),
            pderiv4_const, pderiv4_pow hrd 1,
            pderiv4_mul (f₁ := fun z => 2 * a * kerrSchildRadius4 a z) (f₂ := v)
              ((differentiableAt_const (2 * a)).fun_mul hrd) hv_d,
            pderiv4_const_mul (2 * a) (f := kerrSchildRadius4 a) hrd]
        dsimp [r]; ring
      rw [hdA]
      have ht1 : |-2 * r * pderiv4 j.succ (kerrSchildRadius4 a) x * u x| ≤ 8 * r ^ 2 := by
        rw [show -2 * r * pderiv4 j.succ (kerrSchildRadius4 a) x * u x =
            -(2 * r * pderiv4 j.succ (kerrSchildRadius4 a) x * u x) by ring, abs_neg,
            abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
        have h1 : 2 * r * |pderiv4 j.succ (kerrSchildRadius4 a) x| ≤ 2 * r * 2 :=
          mul_le_mul_of_nonneg_left (hdr_bd j.succ) (by positivity)
        have h2 := mul_le_mul h1 hu_bd (abs_nonneg _) (by positivity)
        linarith only [h2, show 2 * r * 2 * (2 * r) = 8 * r ^ 2 by ring]
      have ht2 : |(a ^ 2 - r ^ 2) * pderiv4 j.succ u x| ≤ r ^ 2 := by
        rw [abs_mul]
        simpa using mul_le_mul har_abs hdu_bd (abs_nonneg _) (sq_nonneg r)
      have ht3 : |2 * a * pderiv4 j.succ (kerrSchildRadius4 a) x * v x| ≤ 8 * r ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * a)]
        have h1 : 2 * a * |pderiv4 j.succ (kerrSchildRadius4 a) x| ≤ (2 * r) * 2 :=
          mul_le_mul (by linarith only [ha_lt_r]) (hdr_bd j.succ) (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 hv_bd (abs_nonneg _) (by positivity)
        linarith only [h2, show 2 * r * 2 * (2 * r) = 8 * r ^ 2 by ring]
      have ht4 : |2 * a * r * pderiv4 j.succ v x| ≤ 2 * r ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * a * r)]
        have h1 : 2 * a * r ≤ 2 * r ^ 2 := by nlinarith only [ha_lt_r, hr_pos]
        simpa using mul_le_mul h1 hdv_bd (abs_nonneg _) (by positivity)
      have hs12 := abs_add_le (-2 * r * pderiv4 j.succ (kerrSchildRadius4 a) x * u x)
        ((a ^ 2 - r ^ 2) * pderiv4 j.succ u x)
      have hs34 := abs_add_le (2 * a * pderiv4 j.succ (kerrSchildRadius4 a) x * v x)
        (2 * a * r * pderiv4 j.succ v x)
      have hsub := abs_sub
        (-2 * r * pderiv4 j.succ (kerrSchildRadius4 a) x * u x +
          (a ^ 2 - r ^ 2) * pderiv4 j.succ u x)
        (2 * a * pderiv4 j.succ (kerrSchildRadius4 a) x * v x +
          2 * a * r * pderiv4 j.succ v x)
      linarith only [ht1, ht2, ht3, ht4, hs12, hs34, hsub]
    have hBdB : |pderiv4 j.succ B x| ≤ 12 * r ^ 2 := by
      have hdB : pderiv4 j.succ B x =
          2 * r * pderiv4 j.succ (kerrSchildRadius4 a) x * (r * c₁ + a * c₂) +
            (r ^ 2 + a ^ 2) * (pderiv4 j.succ (kerrSchildRadius4 a) x * c₁) := by
        have hB_eq : B = fun z => ((kerrSchildRadius4 a z) ^ 2 + a ^ 2) *
            (c₁ * kerrSchildRadius4 a z + a * c₂) := by ext z; dsimp [B]; ring
        rw [hB_eq,
            pderiv4_mul (f₁ := fun z => (kerrSchildRadius4 a z) ^ 2 + a ^ 2)
              (f₂ := fun z => c₁ * kerrSchildRadius4 a z + a * c₂) hD_base_d
              (((differentiableAt_const c₁).fun_mul hrd).fun_add (differentiableAt_const (a * c₂))),
            pderiv4_add (f₁ := fun z => (kerrSchildRadius4 a z) ^ 2) (f₂ := fun _ => a ^ 2)
              (hrd.pow 2) (differentiableAt_const (a ^ 2)),
            pderiv4_pow hrd 1, pderiv4_const,
            pderiv4_add (f₁ := fun z => c₁ * kerrSchildRadius4 a z) (f₂ := fun _ => a * c₂)
              ((differentiableAt_const c₁).fun_mul hrd) (differentiableAt_const (a * c₂)),
            pderiv4_const_mul c₁ (f := kerrSchildRadius4 a) hrd, pderiv4_const]
        dsimp [r]; ring
      rw [hdB]
      have ht1 : |2 * r * pderiv4 j.succ (kerrSchildRadius4 a) x * (r * c₁ + a * c₂)| ≤
          8 * r ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * r)]
        have h1 : 2 * r * |pderiv4 j.succ (kerrSchildRadius4 a) x| ≤ 2 * r * 2 :=
          mul_le_mul_of_nonneg_left (hdr_bd j.succ) (by positivity)
        have h2 := mul_le_mul h1 hrc_abs (abs_nonneg _) (by positivity)
        linarith only [h2, show 2 * r * 2 * (2 * r) = 8 * r ^ 2 by ring]
      have ht2 : |(r ^ 2 + a ^ 2) * (pderiv4 j.succ (kerrSchildRadius4 a) x * c₁)| ≤
          4 * r ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2 + a ^ 2)]
        have h1 : |pderiv4 j.succ (kerrSchildRadius4 a) x| * |c₁| ≤ 2 * 1 :=
          mul_le_mul (hdr_bd j.succ) hc1_bd (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul (by linarith only [ha2_le] : r ^ 2 + a ^ 2 ≤ 2 * r ^ 2) h1
          (by positivity) (by positivity)
        linarith only [h2]
      have hadd := abs_add_le
        (2 * r * pderiv4 j.succ (kerrSchildRadius4 a) x * (r * c₁ + a * c₂))
        ((r ^ 2 + a ^ 2) * (pderiv4 j.succ (kerrSchildRadius4 a) x * c₁))
      linarith only [ht1, ht2, hadd]
    have hBdN : |pderiv4 j.succ N x| ≤ 326 * r ^ 2 := by
      have hdN : pderiv4 j.succ N x =
          (pderiv4 j.succ A x * pderiv4 k.succ (kerrSchildRadius4 a) x +
            A x * pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x) +
          pderiv4 j.succ B x := by
        rw [hN_eq,
            pderiv4_add (f₁ := fun z => A z * pderiv4 k.succ (kerrSchildRadius4 a) z)
              (f₂ := B) (hA_d.fun_mul hdrk_d) hB_d,
            pderiv4_mul (f₁ := A) (f₂ := pderiv4 k.succ (kerrSchildRadius4 a)) hA_d hdrk_d]
      rw [hdN]
      have h1 := mul_le_mul hBdA (hdr_bd k.succ) (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul hBA hdd_r (abs_nonneg _) (by positivity)
      have h2' : (6 * r ^ 3) * (46 / kerrSchildRadius4 a x) = 276 * r ^ 2 := by
        dsimp [r]; field_simp [hr_pos.ne']; ring
      have ha1 := abs_add_le
        (pderiv4 j.succ A x * pderiv4 k.succ (kerrSchildRadius4 a) x +
          A x * pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x)
        (pderiv4 j.succ B x)
      have ha2 := abs_add_le
        (pderiv4 j.succ A x * pderiv4 k.succ (kerrSchildRadius4 a) x)
        (A x * pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x)
      rw [abs_mul, abs_mul] at ha2
      linarith only [h1, h2, h2', hBdB, ha1, ha2]
    have hBdD : |pderiv4 j.succ D x| ≤ 16 * r ^ 3 := by
      have hdD : pderiv4 j.succ D x =
          2 * (r ^ 2 + a ^ 2) ^ 1 * (2 * r ^ 1 * pderiv4 j.succ (kerrSchildRadius4 a) x + 0) := by
        have hD_eq : D = fun z => ((kerrSchildRadius4 a z) ^ 2 + a ^ 2) ^ 2 := rfl
        rw [hD_eq, pderiv4_pow (f := fun z => (kerrSchildRadius4 a z) ^ 2 + a ^ 2) hD_base_d 1,
            pderiv4_add (f₁ := fun z => (kerrSchildRadius4 a z) ^ 2) (f₂ := fun _ => a ^ 2)
              (hrd.pow 2) (differentiableAt_const (a ^ 2)),
            pderiv4_pow hrd 1, pderiv4_const]
        dsimp [r]
      rw [hdD]
      simp only [pow_one, add_zero, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)),
        abs_of_pos (by positivity : 0 < r ^ 2 + a ^ 2), abs_of_pos hr_pos]
      have h1 : 2 * (r ^ 2 + a ^ 2) * (2 * r) ≤ 2 * (2 * r ^ 2) * (2 * r) := by
        nlinarith only [ha2_le, hr_pos]
      have h2 := mul_le_mul h1 (hdr_bd j.succ) (abs_nonneg _) (by positivity)
      linarith only [h2, show 2 * (2 * r ^ 2) * (2 * r) * 2 = 16 * r ^ 3 by ring]
    exact abs_pderiv4_div_le (N := N) (D := D) j.succ hN_d hD_d hD_pos
      (pow_pos hr_pos 4) hD_lo hD_hi hBN hBdN hBdD

lemma ekOuter_nullCov_bounds {a : ℝ} (ha : 0 < a) {x : Vec4}
    (hx : x ∈ stationaryCylinder4 (exteriorBall3 (2 * a))) (μ : Fin 4) :
    let r := kerrSchildRadius4 a x
    |kerrSchildNullCov4 a x μ| ≤ 1 ∧
    (∀ k : Fin 3, |pderiv4 k.succ (fun z => kerrSchildNullCov4 a z μ) x| ≤ 16 / r) ∧
    (∀ j k : Fin 3,
      |pderiv4 j.succ (pderiv4 k.succ (fun z => kerrSchildNullCov4 a z μ)) x| ≤ 1560 / r ^ 2) := by
  obtain ⟨hx_pos, _, _, _, hx1, hx2, hx3, _, _, hdr_bd⟩ := ekOuter_basic_bounds ha hx
  intro r
  have hr_pos : 0 < r := hx_pos
  have hl_abs := (kerrSchildNullCov4_null_and_abs_le_one ha hr_pos).2 μ
  have hcd : ∀ ν : Fin 4, DifferentiableAt ℝ (fun z : Vec4 => z ν) x :=
    fun ν => (contDiff_vec4_coord ν).contDiffAt.differentiableAt (by simp)
  rcases fin4_cases μ with rfl | rfl | rfl | rfl
  · refine ⟨hl_abs, ?_, ?_⟩
    · intro k
      rw [(pderiv4_kerrSchildProfile_and_nullCov ha hx_pos k.succ).2.1, abs_zero]
      exact div_nonneg (by norm_num) hr_pos.le
    · intro j k
      have hev : pderiv4 k.succ (fun z => kerrSchildNullCov4 a z 0) =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [(isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos] with z hz
        exact (pderiv4_kerrSchildProfile_and_nullCov ha hz k.succ).2.1
      rw [pderiv4_congr_nhds hev j.succ, pderiv4_const, abs_zero]
      exact div_nonneg (by norm_num) (sq_nonneg r)
  · refine ⟨hl_abs, ?_, ?_⟩
    · intro k
      have h12 := ekOuter_nullCov12_helper ha hx 0 k (hcd 1) (hcd 2) hx1 hx2
        (by rw [pderiv4_coord]; split_ifs <;> norm_num)
        (by rw [pderiv4_coord]; split_ifs <;> norm_num)
        (c₁ := if k.succ = (1 : Fin 4) then 1 else 0)
        (c₂ := if k.succ = (2 : Fin 4) then 1 else 0)
        (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      rw [(pderiv4_kerrSchildProfile_and_nullCov ha hx_pos k.succ).2.2.1]
      exact h12.1
    · intro j k
      have h12 := ekOuter_nullCov12_helper ha hx j k (hcd 1) (hcd 2) hx1 hx2
        (by rw [pderiv4_coord]; split_ifs <;> norm_num)
        (by rw [pderiv4_coord]; split_ifs <;> norm_num)
        (c₁ := if k.succ = (1 : Fin 4) then 1 else 0)
        (c₂ := if k.succ = (2 : Fin 4) then 1 else 0)
        (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      have hev : pderiv4 k.succ (fun z => kerrSchildNullCov4 a z 1) =ᶠ[nhds x] fun z =>
          (((a ^ 2 - (kerrSchildRadius4 a z) ^ 2) * z 1 -
            2 * a * kerrSchildRadius4 a z * z 2) *
              pderiv4 k.succ (kerrSchildRadius4 a) z +
            ((kerrSchildRadius4 a z) ^ 2 + a ^ 2) *
              (kerrSchildRadius4 a z * (if k.succ = 1 then 1 else 0) +
                a * (if k.succ = 2 then 1 else 0))) /
            ((kerrSchildRadius4 a z) ^ 2 + a ^ 2) ^ 2 := by
        filter_upwards [(isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos] with z hz
        exact (pderiv4_kerrSchildProfile_and_nullCov ha hz k.succ).2.2.1
      rw [pderiv4_congr_nhds hev j.succ]
      exact h12.2
  · refine ⟨hl_abs, ?_, ?_⟩
    · intro k
      have hneg_d : DifferentiableAt ℝ (fun z : Vec4 => (-1 : ℝ) * z 1) x :=
        (differentiableAt_const (-1)).fun_mul (hcd 1)
      have hneg_bd : |(-1 : ℝ) * x 1| ≤ 2 * r := by
        rw [abs_mul, abs_neg, abs_one, one_mul]; exact hx1
      have hdneg_bd : |pderiv4 (0 : Fin 3).succ (fun z : Vec4 => (-1 : ℝ) * z 1) x| ≤ 1 := by
        rw [pderiv4_const_mul (-1) (hcd 1), pderiv4_coord, abs_mul, abs_neg, abs_one, one_mul]
        split_ifs <;> norm_num
      have h12 := ekOuter_nullCov12_helper ha hx 0 k (hcd 2) hneg_d hx2 hneg_bd
        (by rw [pderiv4_coord]; split_ifs <;> norm_num) hdneg_bd
        (c₁ := if k.succ = (2 : Fin 4) then 1 else 0)
        (c₂ := -(if k.succ = (1 : Fin 4) then (1 : ℝ) else 0))
        (by split_ifs <;> norm_num) (by rw [abs_neg]; split_ifs <;> norm_num)
      have hd2 := (pderiv4_kerrSchildProfile_and_nullCov ha hx_pos k.succ).2.2.2.1
      dsimp only at hd2 h12
      have hmatch :
          (((a ^ 2 - r ^ 2) * x 2 + 2 * a * r * x 1) * pderiv4 k.succ (kerrSchildRadius4 a) x +
            (r ^ 2 + a ^ 2) * (r * (if k.succ = 2 then 1 else 0) -
              a * (if k.succ = 1 then 1 else 0))) / (r ^ 2 + a ^ 2) ^ 2 =
          (((a ^ 2 - r ^ 2) * x 2 - 2 * a * r * ((-1 : ℝ) * x 1)) *
              pderiv4 k.succ (kerrSchildRadius4 a) x +
            (r ^ 2 + a ^ 2) * (r * (if k.succ = 2 then 1 else 0) +
              a * -(if k.succ = 1 then (1 : ℝ) else 0))) / (r ^ 2 + a ^ 2) ^ 2 := by ring
      rw [hd2, hmatch]
      exact h12.1
    · intro j k
      have hneg_d : DifferentiableAt ℝ (fun z : Vec4 => (-1 : ℝ) * z 1) x :=
        (differentiableAt_const (-1)).fun_mul (hcd 1)
      have hneg_bd : |(-1 : ℝ) * x 1| ≤ 2 * r := by
        rw [abs_mul, abs_neg, abs_one, one_mul]; exact hx1
      have hdneg_bd : |pderiv4 j.succ (fun z : Vec4 => (-1 : ℝ) * z 1) x| ≤ 1 := by
        rw [pderiv4_const_mul (-1) (hcd 1), pderiv4_coord, abs_mul, abs_neg, abs_one, one_mul]
        split_ifs <;> norm_num
      have h12 := ekOuter_nullCov12_helper ha hx j k (hcd 2) hneg_d hx2 hneg_bd
        (by rw [pderiv4_coord]; split_ifs <;> norm_num) hdneg_bd
        (c₁ := if k.succ = (2 : Fin 4) then 1 else 0)
        (c₂ := -(if k.succ = (1 : Fin 4) then (1 : ℝ) else 0))
        (by split_ifs <;> norm_num) (by rw [abs_neg]; split_ifs <;> norm_num)
      have hev : pderiv4 k.succ (fun z => kerrSchildNullCov4 a z 2) =ᶠ[nhds x] fun z =>
          (((a ^ 2 - (kerrSchildRadius4 a z) ^ 2) * z 2 -
            2 * a * kerrSchildRadius4 a z * ((-1 : ℝ) * z 1)) *
              pderiv4 k.succ (kerrSchildRadius4 a) z +
            ((kerrSchildRadius4 a z) ^ 2 + a ^ 2) *
              (kerrSchildRadius4 a z * (if k.succ = 2 then 1 else 0) +
                a * -(if k.succ = 1 then (1 : ℝ) else 0))) /
            ((kerrSchildRadius4 a z) ^ 2 + a ^ 2) ^ 2 := by
        filter_upwards [(isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos] with z hz
        have h := (pderiv4_kerrSchildProfile_and_nullCov ha hz k.succ).2.2.2.1
        dsimp only at h
        rw [h]; ring
      rw [pderiv4_congr_nhds hev j.succ]
      exact h12.2
  · -- μ = 3
    refine ⟨hl_abs, ?_, ?_⟩
    · intro k
      have hd3 := (pderiv4_kerrSchildProfile_and_nullCov ha hx_pos k.succ).2.2.2.2
      dsimp only at hd3
      rw [hd3, abs_div, abs_of_pos (sq_pos_of_pos hr_pos),
          div_le_div_iff₀ (sq_pos_of_pos hr_pos) hr_pos]
      have hdel : |(if k.succ = (3 : Fin 4) then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      have hnum : |r * (if k.succ = 3 then 1 else 0) -
          x 3 * pderiv4 k.succ (kerrSchildRadius4 a) x| ≤ 3 * r := by
        calc |r * (if k.succ = 3 then 1 else 0) -
                x 3 * pderiv4 k.succ (kerrSchildRadius4 a) x|
            ≤ |r * (if k.succ = 3 then 1 else 0)| +
                |x 3 * pderiv4 k.succ (kerrSchildRadius4 a) x| := abs_sub _ _
          _ = r * |(if k.succ = (3 : Fin 4) then (1 : ℝ) else 0)| +
                |x 3| * |pderiv4 k.succ (kerrSchildRadius4 a) x| := by
                rw [abs_mul, abs_mul, abs_of_pos hr_pos]
          _ ≤ r * 1 + r * 2 := by
                have h1 := mul_le_mul_of_nonneg_left hdel hr_pos.le
                have h2 := mul_le_mul hx3 (hdr_bd k.succ) (abs_nonneg _) hr_pos.le
                linarith
          _ = 3 * r := by ring
      nlinarith [hnum, hr_pos]
    · intro j k
      have hdd_r := ekOuter_second_deriv_radius_le ha hx j k
      have hrd : DifferentiableAt ℝ (kerrSchildRadius4 a) x :=
        ((contDiffOn_kerrSchildRadius4 a).contDiffAt
          ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos)).differentiableAt (by simp)
      have hdrk_d : DifferentiableAt ℝ (pderiv4 k.succ (kerrSchildRadius4 a)) x :=
        differentiableAt_pderiv4_radius a hx_pos k.succ
      let c3 : ℝ := if k.succ = (3 : Fin 4) then 1 else 0
      have hc3_bd : |c3| ≤ 1 := by dsimp [c3]; split_ifs <;> norm_num
      let N3 : Vec4 → ℝ := fun z =>
        c3 * kerrSchildRadius4 a z - z 3 * pderiv4 k.succ (kerrSchildRadius4 a) z
      let D3 : Vec4 → ℝ := fun z => (kerrSchildRadius4 a z) ^ 2
      have hev : pderiv4 k.succ (fun z => kerrSchildNullCov4 a z 3) =ᶠ[nhds x]
          fun z => N3 z / D3 z := by
        filter_upwards [(isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos] with z hz
        have h := (pderiv4_kerrSchildProfile_and_nullCov ha hz k.succ).2.2.2.2
        dsimp only at h
        rw [h]; dsimp [N3, D3, c3]; ring
      rw [pderiv4_congr_nhds hev j.succ]
      have hN3_d : DifferentiableAt ℝ N3 x :=
        ((differentiableAt_const c3).fun_mul hrd).fun_sub ((hcd 3).fun_mul hdrk_d)
      have hD3_d : DifferentiableAt ℝ D3 x := hrd.pow 2
      have hBN3 : |N3 x| ≤ 3 * r := by
        dsimp [N3]
        calc |c3 * r - x 3 * pderiv4 k.succ (kerrSchildRadius4 a) x|
            ≤ |c3 * r| + |x 3 * pderiv4 k.succ (kerrSchildRadius4 a) x| := abs_sub _ _
          _ = |c3| * r + |x 3| * |pderiv4 k.succ (kerrSchildRadius4 a) x| := by
                rw [abs_mul, abs_mul, abs_of_pos hr_pos]
          _ ≤ 1 * r + r * 2 := by
                have h1 := mul_le_mul_of_nonneg_right hc3_bd hr_pos.le
                have h2 := mul_le_mul hx3 (hdr_bd k.succ) (abs_nonneg _) hr_pos.le
                linarith
          _ = 3 * r := by ring
      have hBdN3 : |pderiv4 j.succ N3 x| ≤ 50 := by
        have hdN3 : pderiv4 j.succ N3 x =
            c3 * pderiv4 j.succ (kerrSchildRadius4 a) x -
              (pderiv4 j.succ (fun z => z 3) x * pderiv4 k.succ (kerrSchildRadius4 a) x +
                x 3 * pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x) := by
          dsimp [N3]
          rw [pderiv4_sub ((differentiableAt_const c3).fun_mul hrd) ((hcd 3).fun_mul hdrk_d),
              pderiv4_const_mul c3 hrd, pderiv4_mul (hcd 3) hdrk_d]
        rw [hdN3, pderiv4_coord]
        have hdel : |(if j.succ = (3 : Fin 4) then (1 : ℝ) else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        have ht1 : |c3 * pderiv4 j.succ (kerrSchildRadius4 a) x| ≤ 2 := by
          rw [abs_mul]
          simpa using mul_le_mul hc3_bd (hdr_bd j.succ) (abs_nonneg _) zero_le_one
        have ht2 : |(if j.succ = (3 : Fin 4) then (1 : ℝ) else 0) *
            pderiv4 k.succ (kerrSchildRadius4 a) x| ≤ 2 := by
          rw [abs_mul]
          simpa using mul_le_mul hdel (hdr_bd k.succ) (abs_nonneg _) zero_le_one
        have ht3 : |x 3 * pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x| ≤ 46 := by
          rw [abs_mul]
          calc |x 3| * |pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x|
              ≤ r * (46 / r) := mul_le_mul hx3 hdd_r (abs_nonneg _) hr_pos.le
            _ = 46 := by field_simp [hr_pos.ne']
        have hs1 := abs_sub (c3 * pderiv4 j.succ (kerrSchildRadius4 a) x)
          ((if j.succ = 3 then 1 else 0) * pderiv4 k.succ (kerrSchildRadius4 a) x +
            x 3 * pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x)
        have hs2 := abs_add_le
          ((if j.succ = (3 : Fin 4) then (1 : ℝ) else 0) *
            pderiv4 k.succ (kerrSchildRadius4 a) x)
          (x 3 * pderiv4 j.succ (pderiv4 k.succ (kerrSchildRadius4 a)) x)
        linarith
      have hBdD3 : |pderiv4 j.succ D3 x| ≤ 4 * r := by
        have hdD3 : pderiv4 j.succ D3 x = 2 * r ^ 1 * pderiv4 j.succ (kerrSchildRadius4 a) x :=
          pderiv4_pow hrd 1 j.succ
        rw [hdD3, pow_one, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ)),
            abs_of_pos hr_pos]
        nlinarith [hdr_bd j.succ, hr_pos]
      have h62 := abs_pderiv4_div_le j.succ hN3_d hD3_d (sq_pos_of_pos hr_pos)
        (sq_pos_of_pos hr_pos) le_rfl le_rfl hBN3 hBdN3 hBdD3
      calc |pderiv4 j.succ (fun z => N3 z / D3 z) x|
          ≤ (50 * r ^ 2 + 3 * r * (4 * r)) / (r ^ 2) ^ 2 := h62
        _ = 62 / r ^ 2 := by field_simp [hr_pos.ne']; ring
        _ ≤ 1560 / r ^ 2 := by
              apply div_le_div_of_nonneg_right (by norm_num) (sq_nonneg r)

lemma ekAsymptoticFlatnessDecay {a : ℝ} (ha : 0 < a) :
    let g_end : Sym2Field4 :=
      pullbackSym2_4 (stationaryEndMap4 (fun _ => 0) id) (kerrSchildExtremalKerrMetric4 a)
    ∀ x ∈ stationaryCylinder4 (exteriorBall3 (2 * a)),
      let R : ℝ := ‖spatialProj4 x‖
      (∀ μ ν : Fin 4,
        |g_end x μ ν -
          TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.minkowskiMat4 μ ν| ≤
          (120000 * a) / R) ∧
      (∀ (k : Fin 3) (μ ν : Fin 4),
        |pderiv4 k.succ (fun z => g_end z μ ν) x| ≤ (120000 * a) / R ^ 2) ∧
      (∀ (j k : Fin 3) (μ ν : Fin 4),
        |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν)) x| ≤ (120000 * a) / R ^ 3) := by
  have hgend :
      pullbackSym2_4 (stationaryEndMap4 (fun _ => 0) id) (kerrSchildExtremalKerrMetric4 a) =
        kerrSchildExtremalKerrMetric4 a := by
    rw [stationaryEndMap4_zero_id, pullbackSym2_4_id]
  dsimp only
  rw [hgend]
  intro x hx
  set R : ℝ := ‖spatialProj4 x‖
  obtain ⟨hx_pos, hR2_lt_r, _, _, _, _, _, _, _, _⟩ := ekOuter_basic_bounds ha hx
  set r := kerrSchildRadius4 a x
  have hR_gt : 2 * a < R := hx
  have hR_pos : 0 < R := by linarith
  have hr_pos : 0 < r := hx_pos
  obtain ⟨hH0, hH1, hH2⟩ := ekOuter_profile_bounds ha hx
  have hinv_r : 1 / r ≤ 2 / R := by
    rw [div_le_div_iff₀ hr_pos hR_pos]; linarith
  have hinv_r2 : 1 / r ^ 2 ≤ 4 / R ^ 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hr_pos) (sq_pos_of_pos hR_pos)]
    nlinarith [hR2_lt_r, hR_pos]
  have hinv_r3 : 1 / r ^ 3 ≤ 8 / R ^ 3 := by
    rw [div_le_div_iff₀ (pow_pos hr_pos 3) (pow_pos hR_pos 3)]
    have h2 : (R / 2) ^ 3 < r ^ 3 :=
      pow_lt_pow_left₀ hR2_lt_r (by positivity) (by decide)
    linarith [show (R / 2) ^ 3 = R ^ 3 / 8 by ring]
  have hmink_eq : ∀ μ ν : Fin 4,
      TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4 μ ν =
        TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.minkowskiMat4 μ ν :=
    fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro μ ν
    obtain ⟨hlμ0, _, _⟩ := ekOuter_nullCov_bounds ha hx μ
    obtain ⟨hlν0, _, _⟩ := ekOuter_nullCov_bounds ha hx ν
    change |TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4 μ ν +
        2 * kerrSchildProfile4 a x * kerrSchildNullCov4 a x μ * kerrSchildNullCov4 a x ν -
        TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.minkowskiMat4 μ ν| ≤ _
    rw [hmink_eq μ ν, add_sub_cancel_left, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < (2 : ℝ))]
    have h1 : |kerrSchildNullCov4 a x μ| * |kerrSchildNullCov4 a x ν| ≤ 1 * 1 :=
      mul_le_mul hlμ0 hlν0 (abs_nonneg _) zero_le_one
    have h2 : 2 * |kerrSchildProfile4 a x| *
        (|kerrSchildNullCov4 a x μ| * |kerrSchildNullCov4 a x ν|) ≤ 2 * (a / r) * 1 := by
      have hm := mul_le_mul (by linarith : 2 * |kerrSchildProfile4 a x| ≤ 2 * (a / r)) h1
        (by positivity) (by positivity)
      linarith
    calc 2 * |kerrSchildProfile4 a x| * |kerrSchildNullCov4 a x μ| * |kerrSchildNullCov4 a x ν|
        = 2 * |kerrSchildProfile4 a x| *
            (|kerrSchildNullCov4 a x μ| * |kerrSchildNullCov4 a x ν|) := by ring
      _ ≤ 2 * a * (1 / r) := by linarith [show 2 * (a / r) * 1 = 2 * a * (1 / r) by ring]
      _ ≤ 2 * a * (2 / R) := mul_le_mul_of_nonneg_left hinv_r (by positivity)
      _ = 4 * a / R := by ring
      _ ≤ (120000 * a) / R := div_le_div_of_nonneg_right (by linarith) hR_pos.le
  · intro k μ ν
    obtain ⟨hlμ0, hlμ1, _⟩ := ekOuter_nullCov_bounds ha hx μ
    obtain ⟨hlν0, hlν1, _⟩ := ekOuter_nullCov_bounds ha hx ν
    have hH_sm : ∀ z ∈ kerrSchildPosDomain4 a, DifferentiableAt ℝ (kerrSchildProfile4 a) z :=
      fun z hz => ((contDiffOn_kerrSchildProfile4 a).contDiffAt
        ((isOpen_kerrSchildPosDomain4 a).mem_nhds hz)).differentiableAt (by simp)
    have hl_sm : ∀ (σ : Fin 4), ∀ z ∈ kerrSchildPosDomain4 a,
        DifferentiableAt ℝ (fun w => kerrSchildNullCov4 a w σ) z :=
      fun σ z hz => ((contDiffOn_kerrSchildNullCov4 ha σ).contDiffAt
        ((isOpen_kerrSchildPosDomain4 a).mem_nhds hz)).differentiableAt (by simp)
    have hd1 : pderiv4 k.succ (fun z => kerrSchildExtremalKerrMetric4 a z μ ν) x =
        2 * ((pderiv4 k.succ (kerrSchildProfile4 a) x * kerrSchildNullCov4 a x μ +
          kerrSchildProfile4 a x * pderiv4 k.succ (fun z => kerrSchildNullCov4 a z μ) x) *
            kerrSchildNullCov4 a x ν +
          (kerrSchildProfile4 a x * kerrSchildNullCov4 a x μ) *
            pderiv4 k.succ (fun z => kerrSchildNullCov4 a z ν) x) := by
      have hfn : (fun z => kerrSchildExtremalKerrMetric4 a z μ ν) = fun z =>
          TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4 μ ν +
            2 * ((kerrSchildProfile4 a z * kerrSchildNullCov4 a z μ) *
              kerrSchildNullCov4 a z ν) := by
        ext z; unfold kerrSchildExtremalKerrMetric4; ring
      rw [hfn,
          pderiv4_add (differentiableAt_const _)
            ((differentiableAt_const 2).fun_mul
              (((hH_sm x hx_pos).fun_mul (hl_sm μ x hx_pos)).fun_mul (hl_sm ν x hx_pos))),
          pderiv4_const, zero_add,
          pderiv4_const_mul 2
            (((hH_sm x hx_pos).fun_mul (hl_sm μ x hx_pos)).fun_mul (hl_sm ν x hx_pos)),
          pderiv4_mul ((hH_sm x hx_pos).fun_mul (hl_sm μ x hx_pos)) (hl_sm ν x hx_pos),
          pderiv4_mul (hH_sm x hx_pos) (hl_sm μ x hx_pos)]
    rw [hd1, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ))]
    have ht1 : |pderiv4 k.succ (kerrSchildProfile4 a) x * kerrSchildNullCov4 a x μ| ≤
        22 * a / r ^ 2 := by
      rw [abs_mul]
      simpa using mul_le_mul (hH1 k) hlμ0 (abs_nonneg _) (by positivity)
    have ht2 : |kerrSchildProfile4 a x *
        pderiv4 k.succ (fun z => kerrSchildNullCov4 a z μ) x| ≤ 16 * a / r ^ 2 := by
      rw [abs_mul]
      calc |kerrSchildProfile4 a x| * |pderiv4 k.succ (fun z => kerrSchildNullCov4 a z μ) x|
          ≤ (a / r) * (16 / r) := mul_le_mul hH0 (hlμ1 k) (abs_nonneg _) (by positivity)
        _ = 16 * a / r ^ 2 := by ring
    have ht12 : |(pderiv4 k.succ (kerrSchildProfile4 a) x * kerrSchildNullCov4 a x μ +
        kerrSchildProfile4 a x * pderiv4 k.succ (fun z => kerrSchildNullCov4 a z μ) x) *
          kerrSchildNullCov4 a x ν| ≤ 38 * a / r ^ 2 := by
      rw [abs_mul]
      have hs := abs_add_le
        (pderiv4 k.succ (kerrSchildProfile4 a) x * kerrSchildNullCov4 a x μ)
        (kerrSchildProfile4 a x * pderiv4 k.succ (fun z => kerrSchildNullCov4 a z μ) x)
      have h38_eq : 22 * a / r ^ 2 + 16 * a / r ^ 2 = 38 * a / r ^ 2 := by ring
      have hsum_le :
          |pderiv4 k.succ (kerrSchildProfile4 a) x * kerrSchildNullCov4 a x μ +
            kerrSchildProfile4 a x * pderiv4 k.succ (fun z => kerrSchildNullCov4 a z μ) x| ≤
            38 * a / r ^ 2 := by
        linarith only [hs, ht1, ht2, h38_eq]
      have hm := mul_le_mul hsum_le hlν0 (abs_nonneg _) (by positivity)
      simpa using hm
    have ht3 : |(kerrSchildProfile4 a x * kerrSchildNullCov4 a x μ) *
        pderiv4 k.succ (fun z => kerrSchildNullCov4 a z ν) x| ≤ 16 * a / r ^ 2 := by
      rw [abs_mul, abs_mul]
      have hm1 : |kerrSchildProfile4 a x| * |kerrSchildNullCov4 a x μ| ≤ (a / r) * 1 :=
        mul_le_mul hH0 hlμ0 (abs_nonneg _) (by positivity)
      calc |kerrSchildProfile4 a x| * |kerrSchildNullCov4 a x μ| *
              |pderiv4 k.succ (fun z => kerrSchildNullCov4 a z ν) x|
          ≤ (a / r) * (16 / r) :=
            mul_le_mul (by linarith) (hlν1 k) (abs_nonneg _) (by positivity)
        _ = 16 * a / r ^ 2 := by ring
    have hsum := abs_add_le
      ((pderiv4 k.succ (kerrSchildProfile4 a) x * kerrSchildNullCov4 a x μ +
        kerrSchildProfile4 a x * pderiv4 k.succ (fun z => kerrSchildNullCov4 a z μ) x) *
          kerrSchildNullCov4 a x ν)
      ((kerrSchildProfile4 a x * kerrSchildNullCov4 a x μ) *
        pderiv4 k.succ (fun z => kerrSchildNullCov4 a z ν) x)
    calc 2 * |(pderiv4 k.succ (kerrSchildProfile4 a) x * kerrSchildNullCov4 a x μ +
            kerrSchildProfile4 a x * pderiv4 k.succ (fun z => kerrSchildNullCov4 a z μ) x) *
              kerrSchildNullCov4 a x ν +
            (kerrSchildProfile4 a x * kerrSchildNullCov4 a x μ) *
              pderiv4 k.succ (fun z => kerrSchildNullCov4 a z ν) x|
        ≤ 108 * a * (1 / r ^ 2) := by
            have : 2 * (38 * a / r ^ 2 + 16 * a / r ^ 2) = 108 * a * (1 / r ^ 2) := by ring
            linarith
      _ ≤ 108 * a * (4 / R ^ 2) := mul_le_mul_of_nonneg_left hinv_r2 (by positivity)
      _ = 432 * a / R ^ 2 := by ring
      _ ≤ (120000 * a) / R ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg R)
  · intro j k μ ν
    obtain ⟨hlμ0, hlμ1, hlμ2⟩ := ekOuter_nullCov_bounds ha hx μ
    obtain ⟨hlν0, hlν1, hlν2⟩ := ekOuter_nullCov_bounds ha hx ν
    have hH_cd : ContDiffOn ℝ (⊤ : ℕ∞) (kerrSchildProfile4 a) (kerrSchildPosDomain4 a) :=
      contDiffOn_kerrSchildProfile4 a
    have hlμ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => kerrSchildNullCov4 a z μ)
        (kerrSchildPosDomain4 a) :=
      contDiffOn_kerrSchildNullCov4 ha μ
    have hlν_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => kerrSchildNullCov4 a z ν)
        (kerrSchildPosDomain4 a) :=
      contDiffOn_kerrSchildNullCov4 ha ν
    have hd_cd : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) f (kerrSchildPosDomain4 a) →
        ∀ σ : Fin 4, DifferentiableAt ℝ (pderiv4 σ f) x := by
      intro f hf σ
      have hfc : ContDiffAt ℝ (⊤ : ℕ∞) f x :=
        hf.contDiffAt ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos)
      have hdf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) x :=
        hfc.fderiv_right (by simp)
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 σ)).contDiff.contDiffAt.comp x
        hdf).differentiableAt (by simp)
    have hH_d : DifferentiableAt ℝ (kerrSchildProfile4 a) x :=
      (hH_cd.contDiffAt ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos)).differentiableAt
        (by simp)
    have hlμ_d : DifferentiableAt ℝ (fun z => kerrSchildNullCov4 a z μ) x :=
      (hlμ_cd.contDiffAt ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos)).differentiableAt
        (by simp)
    have hlν_d : DifferentiableAt ℝ (fun z => kerrSchildNullCov4 a z ν) x :=
      (hlν_cd.contDiffAt ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos)).differentiableAt
        (by simp)
    have hev1 : pderiv4 k.succ (fun z => kerrSchildExtremalKerrMetric4 a z μ ν) =ᶠ[nhds x]
        fun z => 2 * (pderiv4 k.succ (kerrSchildProfile4 a) z *
            (kerrSchildNullCov4 a z μ * kerrSchildNullCov4 a z ν) +
          kerrSchildProfile4 a z *
            (pderiv4 k.succ (fun w => kerrSchildNullCov4 a w μ) z * kerrSchildNullCov4 a z ν +
              kerrSchildNullCov4 a z μ *
                pderiv4 k.succ (fun w => kerrSchildNullCov4 a w ν) z)) := by
      filter_upwards [(isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos] with z hz
      have hHz : DifferentiableAt ℝ (kerrSchildProfile4 a) z :=
        (hH_cd.contDiffAt ((isOpen_kerrSchildPosDomain4 a).mem_nhds hz)).differentiableAt (by simp)
      have hlμz : DifferentiableAt ℝ (fun w => kerrSchildNullCov4 a w μ) z :=
        (hlμ_cd.contDiffAt ((isOpen_kerrSchildPosDomain4 a).mem_nhds hz)).differentiableAt (by simp)
      have hlνz : DifferentiableAt ℝ (fun w => kerrSchildNullCov4 a w ν) z :=
        (hlν_cd.contDiffAt ((isOpen_kerrSchildPosDomain4 a).mem_nhds hz)).differentiableAt (by simp)
      have hfn : (fun w => kerrSchildExtremalKerrMetric4 a w μ ν) = fun w =>
          TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4 μ ν +
            2 * ((kerrSchildProfile4 a w * kerrSchildNullCov4 a w μ) *
              kerrSchildNullCov4 a w ν) := by
        ext w; unfold kerrSchildExtremalKerrMetric4; ring
      rw [hfn,
          pderiv4_add (differentiableAt_const _)
            ((differentiableAt_const 2).fun_mul ((hHz.fun_mul hlμz).fun_mul hlνz)),
          pderiv4_const, zero_add,
          pderiv4_const_mul 2 ((hHz.fun_mul hlμz).fun_mul hlνz),
          pderiv4_mul (hHz.fun_mul hlμz) hlνz, pderiv4_mul hHz hlμz]
      ring
    rw [pderiv4_congr_nhds hev1 j.succ]
    have hdH_k := hd_cd hH_cd k.succ
    have hdlμ_k := hd_cd hlμ_cd k.succ
    have hdlν_k := hd_cd hlν_cd k.succ
    rw [pderiv4_const_mul 2
          ((hdH_k.fun_mul (hlμ_d.fun_mul hlν_d)).fun_add
            (hH_d.fun_mul ((hdlμ_k.fun_mul hlν_d).fun_add (hlμ_d.fun_mul hdlν_k)))),
        pderiv4_add (hdH_k.fun_mul (hlμ_d.fun_mul hlν_d))
          (hH_d.fun_mul ((hdlμ_k.fun_mul hlν_d).fun_add (hlμ_d.fun_mul hdlν_k))),
        pderiv4_mul hdH_k (hlμ_d.fun_mul hlν_d), pderiv4_mul hlμ_d hlν_d,
        pderiv4_mul hH_d ((hdlμ_k.fun_mul hlν_d).fun_add (hlμ_d.fun_mul hdlν_k)),
        pderiv4_add (hdlμ_k.fun_mul hlν_d) (hlμ_d.fun_mul hdlν_k),
        pderiv4_mul hdlμ_k hlν_d, pderiv4_mul hlμ_d hdlν_k]
    set H0 := kerrSchildProfile4 a x
    set dHj := pderiv4 j.succ (kerrSchildProfile4 a) x
    set dHk := pderiv4 k.succ (kerrSchildProfile4 a) x
    set ddH := pderiv4 j.succ (pderiv4 k.succ (kerrSchildProfile4 a)) x
    set lμ := kerrSchildNullCov4 a x μ
    set dlμj := pderiv4 j.succ (fun w => kerrSchildNullCov4 a w μ) x
    set dlμk := pderiv4 k.succ (fun w => kerrSchildNullCov4 a w μ) x
    set ddlμ := pderiv4 j.succ (pderiv4 k.succ (fun w => kerrSchildNullCov4 a w μ)) x
    set lν := kerrSchildNullCov4 a x ν
    set dlνj := pderiv4 j.succ (fun w => kerrSchildNullCov4 a w ν) x
    set dlνk := pderiv4 k.succ (fun w => kerrSchildNullCov4 a w ν) x
    set ddlν := pderiv4 j.succ (pderiv4 k.succ (fun w => kerrSchildNullCov4 a w ν)) x
    have htri :
        |2 * ((ddH * (lμ * lν) + dHk * (dlμj * lν + lμ * dlνj)) +
          (dHj * (dlμk * lν + lμ * dlνk) +
            H0 * ((ddlμ * lν + dlμk * dlνj) + (dlμj * dlνk + lμ * ddlν))))| ≤
        2 * (|ddH| * (|lμ| * |lν|) + |dHk| * (|dlμj| * |lν| + |lμ| * |dlνj|) +
          |dHj| * (|dlμk| * |lν| + |lμ| * |dlνk|) +
          |H0| * ((|ddlμ| * |lν| + |dlμk| * |dlνj|) + (|dlμj| * |dlνk| + |lμ| * |ddlν|))) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ))]
      gcongr
      refine (abs_add_le _ _).trans ?_
      have hA : |ddH * (lμ * lν) + dHk * (dlμj * lν + lμ * dlνj)| ≤
          |ddH| * (|lμ| * |lν|) + |dHk| * (|dlμj| * |lν| + |lμ| * |dlνj|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
        have := abs_add_le (dlμj * lν) (lμ * dlνj)
        rw [abs_mul, abs_mul] at this
        nlinarith [abs_nonneg dHk]
      have hB : |dHj * (dlμk * lν + lμ * dlνk) +
          H0 * ((ddlμ * lν + dlμk * dlνj) + (dlμj * dlνk + lμ * ddlν))| ≤
          |dHj| * (|dlμk| * |lν| + |lμ| * |dlνk|) +
          |H0| * ((|ddlμ| * |lν| + |dlμk| * |dlνj|) + (|dlμj| * |dlνk| + |lμ| * |ddlν|)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := abs_add_le (dlμk * lν) (lμ * dlνk)
        rw [abs_mul, abs_mul] at h1
        have h2 := abs_add_le (ddlμ * lν + dlμk * dlνj) (dlμj * dlνk + lμ * ddlν)
        have h3 := abs_add_le (ddlμ * lν) (dlμk * dlνj)
        have h4 := abs_add_le (dlμj * dlνk) (lμ * ddlν)
        rw [abs_mul, abs_mul] at h3 h4
        nlinarith [abs_nonneg dHj, abs_nonneg H0]
      linarith
    have hb1 : |ddH| * (|lμ| * |lν|) ≤ 1432 * a / r ^ 3 := by
      have : |lμ| * |lν| ≤ 1 * 1 := mul_le_mul hlμ0 hlν0 (abs_nonneg _) zero_le_one
      simpa using mul_le_mul (hH2 j k) this (by positivity) (by positivity)
    have hb2 : |dHk| * (|dlμj| * |lν| + |lμ| * |dlνj|) ≤ 704 * a / r ^ 3 := by
      have h1 : |dlμj| * |lν| ≤ (16 / r) * 1 := mul_le_mul (hlμ1 j) hlν0 (abs_nonneg _) (by positivity)
      have h2 : |lμ| * |dlνj| ≤ 1 * (16 / r) := mul_le_mul hlμ0 (hlν1 j) (abs_nonneg _) zero_le_one
      have h32 : (16 / r) * 1 + 1 * (16 / r) = 32 / r := by ring
      calc |dHk| * (|dlμj| * |lν| + |lμ| * |dlνj|)
          ≤ (22 * a / r ^ 2) * (32 / r) :=
            mul_le_mul (hH1 k) (by linarith only [h1, h2, h32]) (by positivity) (by positivity)
        _ = 704 * a / r ^ 3 := by ring
    have hb3 : |dHj| * (|dlμk| * |lν| + |lμ| * |dlνk|) ≤ 704 * a / r ^ 3 := by
      have h1 : |dlμk| * |lν| ≤ (16 / r) * 1 := mul_le_mul (hlμ1 k) hlν0 (abs_nonneg _) (by positivity)
      have h2 : |lμ| * |dlνk| ≤ 1 * (16 / r) := mul_le_mul hlμ0 (hlν1 k) (abs_nonneg _) zero_le_one
      have h32 : (16 / r) * 1 + 1 * (16 / r) = 32 / r := by ring
      calc |dHj| * (|dlμk| * |lν| + |lμ| * |dlνk|)
          ≤ (22 * a / r ^ 2) * (32 / r) :=
            mul_le_mul (hH1 j) (by linarith only [h1, h2, h32]) (by positivity) (by positivity)
        _ = 704 * a / r ^ 3 := by ring
    have hb4 : |H0| * ((|ddlμ| * |lν| + |dlμk| * |dlνj|) + (|dlμj| * |dlνk| + |lμ| * |ddlν|)) ≤
        3632 * a / r ^ 3 := by
      have h1 : |ddlμ| * |lν| ≤ (1560 / r ^ 2) * 1 :=
        mul_le_mul (hlμ2 j k) hlν0 (abs_nonneg _) (by positivity)
      have h2 : |dlμk| * |dlνj| ≤ (16 / r) * (16 / r) :=
        mul_le_mul (hlμ1 k) (hlν1 j) (abs_nonneg _) (by positivity)
      have h3 : |dlμj| * |dlνk| ≤ (16 / r) * (16 / r) :=
        mul_le_mul (hlμ1 j) (hlν1 k) (abs_nonneg _) (by positivity)
      have h4 : |lμ| * |ddlν| ≤ 1 * (1560 / r ^ 2) :=
        mul_le_mul hlμ0 (hlν2 j k) (abs_nonneg _) zero_le_one
      have hsum4 : (|ddlμ| * |lν| + |dlμk| * |dlνj|) + (|dlμj| * |dlνk| + |lμ| * |ddlν|) ≤
          3632 / r ^ 2 := by
        have : (1560 / r ^ 2) * 1 + (16 / r) * (16 / r) + ((16 / r) * (16 / r) + 1 * (1560 / r ^ 2)) =
            3632 / r ^ 2 := by ring
        linarith
      calc |H0| * ((|ddlμ| * |lν| + |dlμk| * |dlνj|) + (|dlμj| * |dlνk| + |lμ| * |ddlν|))
          ≤ (a / r) * (3632 / r ^ 2) :=
            mul_le_mul hH0 hsum4 (by positivity) (by positivity)
        _ = 3632 * a / r ^ 3 := by ring
    calc |2 * ((ddH * (lμ * lν) + dHk * (dlμj * lν + lμ * dlνj)) +
            (dHj * (dlμk * lν + lμ * dlνk) +
              H0 * ((ddlμ * lν + dlμk * dlνj) + (dlμj * dlνk + lμ * ddlν))))|
        ≤ 12944 * a * (1 / r ^ 3) := by
            have : 2 * (1432 * a / r ^ 3 + 704 * a / r ^ 3 + 704 * a / r ^ 3 + 3632 * a / r ^ 3) =
                12944 * a * (1 / r ^ 3) := by ring
            linarith
      _ ≤ 12944 * a * (8 / R ^ 3) := mul_le_mul_of_nonneg_left hinv_r3 (by positivity)
      _ = 103552 * a / R ^ 3 := by ring
      _ ≤ (120000 * a) / R ^ 3 := div_le_div_of_nonneg_right (by linarith) (pow_nonneg hR_pos.le 3)

/-! ### 3. Temporal Function, Outgoing Rational Tortoise Barrier, and Compact Causal Diamonds -/

/-- Horizon-penetrating Kerr–Schild time coordinate `ϑ_EK(x) = x 0`, globally future-timelike
everywhere (`gradNormSq4 g_KS ϑ_EK = -1 - 2 H < 0`). -/
def ekTemporal4 (x : Vec4) : ℝ :=
  x 0

/-- Purely rational outgoing tortoise barrier `f_out(x) = x 0 + 2 a² / (r_KS(x) - a)` on
`E = {x ∈ ℝ⁴ | a < r_KS(x)}`, also globally future-timelike (`gradNormSq4 g_KS f_out < 0`) and
diverging to `+∞` as `r_KS(x) → a⁺` at bounded `x 0`. -/
def ekOutgoingBarrier4 (a : ℝ) (x : Vec4) : ℝ :=
  x 0 + 2 * a ^ 2 / (kerrSchildRadius4 a x - a)

lemma contDiffOn_ekTemporal4 (E : Set Vec4) :
    ContDiffOn ℝ (⊤ : ℕ∞) ekTemporal4 E :=
  (contDiff_vec4_coord 0).contDiffOn

lemma pderiv4_ekTemporal4 (μ : Fin 4) (x : Vec4) :
    pderiv4 μ ekTemporal4 x = if μ = 0 then 1 else 0 := by
  unfold ekTemporal4
  rw [pderiv4_coord]

lemma dirDeriv4_ekTemporal4 (x v : Vec4) :
    dirDeriv4 ekTemporal4 x v = v 0 := by
  unfold dirDeriv4
  simp [pderiv4_ekTemporal4]

lemma ekTemporal4_stationary_rate (x : Vec4) :
    dirDeriv4 ekTemporal4 x (stationaryVec4 x) = 1 := by
  rw [dirDeriv4_ekTemporal4]
  simp [stationaryVec4, basisVec4, EuclideanSpace.single]

lemma ekTemporal4_gradNormSq {a : ℝ} (ha : 0 < a) {x : Vec4}
    (hx : x ∈ kerrSchildPosDomain4 a) :
    gradNormSq4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4 x =
      -1 - 2 * kerrSchildProfile4 a x := by
  unfold gradNormSq4
  rw [kerrSchildExtremalKerrMetric4_inv ha hx]
  simp only [pderiv4_ekTemporal4, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, add_zero]
  simp [kerrSchildRank1InvMat4, TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4,
    kerrSchildNullCov4]

lemma ekTemporal4_timelike_gradient {a : ℝ} (ha : 0 < a) :
    ∀ x ∈ stationaryCylinder4 (ekExterior3 a),
      gradNormSq4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4 x < 0 := by
  rw [stationaryCylinder4_ekExterior3_eq]
  intro x hx
  have hr_gt : a < kerrSchildRadius4 a x := hx
  have hx_pos : x ∈ kerrSchildPosDomain4 a := by
    change 0 < kerrSchildRadius4 a x; linarith
  rw [ekTemporal4_gradNormSq ha hx_pos]
  have hH_pos : 0 < kerrSchildProfile4 a x := by
    unfold kerrSchildProfile4
    have hr_pos : 0 < kerrSchildRadius4 a x := hx_pos
    positivity
  linarith

lemma contDiffOn_ekOutgoingBarrier4 {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ekOutgoingBarrier4 a) {x : Vec4 | a < kerrSchildRadius4 a x} := by
  have hsub_pos : {x : Vec4 | a < kerrSchildRadius4 a x} ⊆ kerrSchildPosDomain4 a := by
    intro x hx; change 0 < kerrSchildRadius4 a x; linarith [show a < kerrSchildRadius4 a x from hx]
  have hr_sm : ContDiffOn ℝ (⊤ : ℕ∞) (kerrSchildRadius4 a)
      {x : Vec4 | a < kerrSchildRadius4 a x} :=
    (contDiffOn_kerrSchildRadius4 a).mono hsub_pos
  have hden_ne : ∀ x ∈ {x : Vec4 | a < kerrSchildRadius4 a x},
      kerrSchildRadius4 a x - a ≠ 0 := by
    intro x hx; linarith [show a < kerrSchildRadius4 a x from hx]
  unfold ekOutgoingBarrier4
  exact (contDiff_vec4_coord 0).contDiffOn.add
    (contDiffOn_const.div (hr_sm.sub contDiffOn_const) hden_ne)

lemma isOpen_ekExterior4 (a : ℝ) :
    IsOpen {x : Vec4 | a < kerrSchildRadius4 a x} :=
  isOpen_lt continuous_const (continuous_kerrSchildRadius4 a)

lemma pderiv4_ekOutgoingBarrier4 {a : ℝ} (ha : 0 < a) {x : Vec4}
    (hx : a < kerrSchildRadius4 a x) (μ : Fin 4) :
    let r := kerrSchildRadius4 a x
    pderiv4 μ (ekOutgoingBarrier4 a) x =
      (if μ = 0 then 1 else 0) - (2 * a ^ 2 / (r - a) ^ 2) * pderiv4 μ (kerrSchildRadius4 a) x := by
  intro r
  have hr0 : x ∈ kerrSchildPosDomain4 a := by
    change 0 < r; linarith
  have hrd : DifferentiableAt ℝ (kerrSchildRadius4 a) x :=
    ((contDiffOn_kerrSchildRadius4 a).contDiffAt
      ((isOpen_kerrSchildPosDomain4 a).mem_nhds hr0)).differentiableAt (by simp)
  have hcd0 : DifferentiableAt ℝ (fun z : Vec4 => z 0) x :=
    (contDiff_vec4_coord 0).contDiffAt.differentiableAt (by simp)
  have hden_ne : r - a ≠ 0 := by linarith
  have hinv_d : DifferentiableAt ℝ (fun z => (kerrSchildRadius4 a z - a)⁻¹) x :=
    ((hasDerivAt_inv hden_ne).differentiableAt).comp x (hrd.fun_sub (differentiableAt_const a))
  have hdiv_d : DifferentiableAt ℝ (fun z => 2 * a ^ 2 / (kerrSchildRadius4 a z - a)) x := by
    simpa only [div_eq_mul_inv] using (differentiableAt_const (2 * a ^ 2)).fun_mul hinv_d
  unfold ekOutgoingBarrier4
  rw [pderiv4_add hcd0 hdiv_d, pderiv4_coord μ 0 x,
      pderiv4_div (differentiableAt_const (2 * a ^ 2)) (hrd.fun_sub (differentiableAt_const a))
        hden_ne,
      pderiv4_const, pderiv4_sub hrd (differentiableAt_const a), pderiv4_const]
  dsimp [r]; ring

lemma ekOutgoingBarrier4_grad_and_orient {a : ℝ} (ha : 0 < a) {x : Vec4}
    (hx : a < kerrSchildRadius4 a x) :
    gradNormSq4 (kerrSchildExtremalKerrMetric4 a) (ekOutgoingBarrier4 a) x < 0 ∧
    (lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) (ekOutgoingBarrier4 a) x) 0 < 0 := by
  set r := kerrSchildRadius4 a x
  set S_KS := r ^ 4 + a ^ 2 * (x 3) ^ 2
  set ε := r - a
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hr_pos : 0 < r := by linarith
  have hx_pos : x ∈ kerrSchildPosDomain4 a := hr_pos
  have hS_pos : 0 < S_KS := by dsimp [S_KS]; positivity
  set bp : ℝ := -(2 * a ^ 2 / (r - a) ^ 2)
  have hbp_neg : bp < 0 := by
    dsimp [bp]
    have : 0 < 2 * a ^ 2 / (r - a) ^ 2 := by positivity
    linarith
  have hp : ∀ μ : Fin 4,
      pderiv4 μ (ekOutgoingBarrier4 a) x =
        (if μ = 0 then 1 else 0) + bp * pderiv4 μ (kerrSchildRadius4 a) x := by
    intro μ
    rw [pderiv4_ekOutgoingBarrier4 ha hx μ]
    dsimp [bp, r]; ring
  have hinv := kerrSchildExtremalKerrMetric4_inv ha hx_pos
  have hdot := kerrSchild_etal_dot_dr ha hx_pos
  have hgrad_eta := (kerrSchildRadius4_minkowski_grad_and_box a hx_pos).1
  have hdr0 := (pderiv4_kerrSchildRadius4 a hx_pos).1
  have hldot_f :
      (∑ μ : Fin 4,
        TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4 μ μ *
          kerrSchildNullCov4 a x μ * pderiv4 μ (ekOutgoingBarrier4 a) x) = -1 + bp := by
    have h1 : (∑ μ : Fin 4,
        TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4 μ μ *
          kerrSchildNullCov4 a x μ * pderiv4 μ (ekOutgoingBarrier4 a) x) =
        -1 + bp * (∑ μ : Fin 4,
          TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4 μ μ *
            kerrSchildNullCov4 a x μ * pderiv4 μ (kerrSchildRadius4 a) x) := by
      simp only [hp, Fin.sum_univ_four,
        TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4,
        Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, ↓reduceIte, kerrSchildNullCov4]
      ring
    rw [h1, hdot, mul_one]
  have heta_f2 :
      (∑ μ : Fin 4,
        TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4 μ μ *
          (pderiv4 μ (ekOutgoingBarrier4 a) x) ^ 2) =
        -1 + bp ^ 2 * (r ^ 2 * (r ^ 2 + a ^ 2) / S_KS) := by
    have h1 : (∑ μ : Fin 4,
        TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4 μ μ *
          (pderiv4 μ (ekOutgoingBarrier4 a) x) ^ 2) =
        -1 + bp ^ 2 * (∑ μ : Fin 4,
          TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4 μ μ *
            (pderiv4 μ (kerrSchildRadius4 a) x) ^ 2) := by
      simp only [hp, hdr0, Fin.sum_univ_four,
        TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4,
        Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, ↓reduceIte]
      ring
    rw [h1, hgrad_eta]
  refine ⟨?_, ?_⟩
  · have hgns_eq :
        gradNormSq4 (kerrSchildExtremalKerrMetric4 a) (ekOutgoingBarrier4 a) x =
          -1 + bp ^ 2 * (r ^ 2 * (r ^ 2 + a ^ 2) / S_KS) -
            2 * kerrSchildProfile4 a x * (-1 + bp) ^ 2 := by
      unfold gradNormSq4
      simp_rw [hinv]
      have hdecomp :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            kerrSchildRank1InvMat4 (kerrSchildProfile4 a x) (kerrSchildNullCov4 a x) μ ν *
              pderiv4 μ (ekOutgoingBarrier4 a) x * pderiv4 ν (ekOutgoingBarrier4 a) x) =
          (∑ μ : Fin 4,
            TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4 μ μ *
              (pderiv4 μ (ekOutgoingBarrier4 a) x) ^ 2) -
          2 * kerrSchildProfile4 a x *
            (∑ μ : Fin 4,
              TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4 μ μ *
                kerrSchildNullCov4 a x μ * pderiv4 μ (ekOutgoingBarrier4 a) x) ^ 2 := by
        simp only [Fin.sum_univ_four, kerrSchildRank1InvMat4,
          TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4,
          Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.reduceEq, ↓reduceIte]
        ring
      rw [hdecomp, heta_f2, hldot_f]
    rw [hgns_eq]
    unfold kerrSchildProfile4
    dsimp only [bp]
    change -1 + (-(2 * a ^ 2 / (r - a) ^ 2)) ^ 2 * (r ^ 2 * (r ^ 2 + a ^ 2) / S_KS) -
      2 * (a * r ^ 3 / S_KS) * (-1 + -(2 * a ^ 2 / (r - a) ^ 2)) ^ 2 < 0
    have hr_eps : r = a + ε := by dsimp [ε]; ring
    have hS_eps : S_KS = (a + ε) ^ 4 + a ^ 2 * (x 3) ^ 2 := by dsimp [S_KS]; rw [hr_eps]
    have hden_pos : 0 < S_KS * ε ^ 2 := mul_pos hS_pos (sq_pos_of_pos hε_pos)
    have hsub : r - a = ε := rfl
    rw [hsub]
    have hident :
        (-1 + (-(2 * a ^ 2 / ε ^ 2)) ^ 2 * (r ^ 2 * (r ^ 2 + a ^ 2) / S_KS) -
          2 * (a * r ^ 3 / S_KS) * (-1 + -(2 * a ^ 2 / ε ^ 2)) ^ 2) =
        -(4 * a ^ 6 + 16 * a ^ 5 * ε + 23 * a ^ 4 * ε ^ 2 + 18 * a ^ 3 * ε ^ 3 +
          12 * a ^ 2 * ε ^ 4 + 6 * a * ε ^ 5 + ε ^ 6 + ε ^ 2 * (a ^ 2 * (x 3) ^ 2)) /
          (S_KS * ε ^ 2) := by
      field_simp [hS_pos.ne', hε_pos.ne']
      rw [hS_eps, hr_eps]
      ring
    rw [hident, neg_div]
    have hnum_pos :
        0 < 4 * a ^ 6 + 16 * a ^ 5 * ε + 23 * a ^ 4 * ε ^ 2 + 18 * a ^ 3 * ε ^ 3 +
          12 * a ^ 2 * ε ^ 4 + 6 * a * ε ^ 5 + ε ^ 6 + ε ^ 2 * (a ^ 2 * (x 3) ^ 2) := by
      positivity
    exact neg_lt_zero.mpr (div_pos hnum_pos hden_pos)
  · change ∑ ν : Fin 4,
      (kerrSchildExtremalKerrMetric4 a x)⁻¹ 0 ν * pderiv4 ν (ekOutgoingBarrier4 a) x < 0
    rw [hinv]
    have h0 :
        (∑ ν : Fin 4,
          kerrSchildRank1InvMat4 (kerrSchildProfile4 a x) (kerrSchildNullCov4 a x) 0 ν *
            pderiv4 ν (ekOutgoingBarrier4 a) x) =
        -pderiv4 0 (ekOutgoingBarrier4 a) x +
          2 * kerrSchildProfile4 a x *
            (∑ ν : Fin 4,
              TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4 ν ν *
                kerrSchildNullCov4 a x ν * pderiv4 ν (ekOutgoingBarrier4 a) x) := by
      simp only [Fin.sum_univ_four, kerrSchildRank1InvMat4,
        TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4,
        Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, ↓reduceIte, kerrSchildNullCov4]
      ring
    rw [h0, hldot_f, hp 0, hdr0]
    simp only [↓reduceIte, mul_zero, add_zero]
    have hH_pos : 0 < kerrSchildProfile4 a x := by
      unfold kerrSchildProfile4; positivity
    nlinarith [hH_pos, hbp_neg]

lemma ekFutureCausalPiece_bounds {a : ℝ} (ha : 0 < a) {t₁ t₂ : ℝ} {c : ℝ → Vec4}
    (hpc : IsFutureCausalPieceOn4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4
      (stationaryCylinder4 (ekExterior3 a)) t₁ t₂ c) :
    c t₁ 0 ≤ c t₂ 0 ∧
    ‖c t₂ - c t₁‖ ≤ Real.sqrt 2 * (c t₂ 0 - c t₁ 0) ∧
    ekOutgoingBarrier4 a (c t₁) ≤ ekOutgoingBarrier4 a (c t₂) := by
  have hE_eq := stationaryCylinder4_ekExterior3_eq a
  have hE_open : IsOpen (stationaryCylinder4 (ekExterior3 a)) := by
    rw [hE_eq]; exact isOpen_ekExterior4 a
  have hg_sm : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => kerrSchildExtremalKerrMetric4 a x μ ν)
        (stationaryCylinder4 (ekExterior3 a)) := by
    intro μ ν
    refine (contDiffOn_kerrSchildExtremalKerrMetric4 ha μ ν).mono ?_
    rw [hE_eq]
    intro x hx; change a / 2 < kerrSchildRadius4 a x
    linarith [show a < kerrSchildRadius4 a x from hx]
  have hg_lor : IsLorentzianMetric4 (kerrSchildExtremalKerrMetric4 a)
      (stationaryCylinder4 (ekExterior3 a)) := by
    intro x hx
    apply isLorentzianMetric4_kerrSchildExtremalKerr ha
    rw [hE_eq] at hx
    change a / 2 < kerrSchildRadius4 a x
    linarith [show a < kerrSchildRadius4 a x from hx]
  let G := coreLorentzianMetric4 hE_open hg_sm hg_lor
  rcases hpc with ⟨hab, hmaps, hsm, hfc⟩
  have ha_mem : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, hab.le⟩
  have hb_mem : t₂ ∈ Icc t₁ t₂ := ⟨hab.le, le_rfl⟩
  -- 1) Monotonicity of x 0 and Minkowski speed bound ‖c' s‖ ≤ √2 * (c' s) 0
  have hcone : ∀ x ∈ stationaryCylinder4 (ekExterior3 a), ∀ v : Vec4,
      quadForm4 (kerrSchildExtremalKerrMetric4 a x) v ≤ 0 →
      0 ≤ dirDeriv4 ekTemporal4 x v →
      (1 / Real.sqrt 2) * ‖v‖ ≤ dirDeriv4 ekTemporal4 x v := by
    intro x hx v hqv hdv
    rw [dirDeriv4_ekTemporal4] at hdv ⊢
    have hr_gt : a < kerrSchildRadius4 a x := by rwa [hE_eq] at hx
    have hH_nn : 0 ≤ kerrSchildProfile4 a x := by
      unfold kerrSchildProfile4
      have : 0 < kerrSchildRadius4 a x := by linarith
      positivity
    have hqv_eq :
        quadForm4 (kerrSchildExtremalKerrMetric4 a x) v =
          -(v 0) ^ 2 + ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) +
            2 * kerrSchildProfile4 a x *
              (∑ μ : Fin 4, kerrSchildNullCov4 a x μ * v μ) ^ 2 := by
      unfold quadForm4 bilinForm4 kerrSchildExtremalKerrMetric4
      simp only [Fin.sum_univ_four,
        TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4,
        Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, ↓reduceIte]
      ring
    rw [hqv_eq] at hqv
    have hsp_le : (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 ≤ (v 0) ^ 2 := by
      have : 0 ≤ 2 * kerrSchildProfile4 a x *
          (∑ μ : Fin 4, kerrSchildNullCov4 a x μ * v μ) ^ 2 := by positivity
      linarith
    have hv_norm2 : ‖v‖ ^ 2 ≤ 2 * (v 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
      linarith
    have h1 : ‖v‖ ≤ Real.sqrt 2 * v 0 := by
      have hsq2 : 2 * (v 0) ^ 2 = (Real.sqrt 2 * v 0) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      rw [hsq2] at hv_norm2
      rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * v 0)]
      exact Real.sqrt_le_sqrt hv_norm2
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hsq2_pos]
    exact h1
  have hc₀_pos : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
  have hpc_re : IsFutureCausalPieceOn4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4
      (stationaryCylinder4 (ekExterior3 a)) t₁ t₂ c :=
    ⟨hab, hmaps, hsm, hfc⟩
  have hlip := norm_sub_le_temporal_on_ball (B := stationaryCylinder4 (ekExterior3 a))
    hE_open (contDiffOn_ekTemporal4 _) hc₀_pos hcone hpc_re hb_mem (fun u hu => hmaps hu)
  have hlip' : ‖c t₂ - c t₁‖ ≤ Real.sqrt 2 * (c t₂ 0 - c t₁ 0) := by
    have hinv_eq : (1 / Real.sqrt 2 : ℝ)⁻¹ = Real.sqrt 2 := by field_simp
    simpa [ekTemporal4, hinv_eq] using hlip
  have ht_le : c t₁ 0 ≤ c t₂ 0 := by
    have hnn : 0 ≤ Real.sqrt 2 * (c t₂ 0 - c t₁ 0) := (norm_nonneg _).trans hlip'
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  -- 2) Monotonicity of ekOutgoingBarrier4 along c via LorentzianMetric.future_pair_nonpos
  have hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) (ekOutgoingBarrier4 a)
      (stationaryCylinder4 (ekExterior3 a)) := by
    rw [hE_eq]; exact contDiffOn_ekOutgoingBarrier4 ha
  have hf_comp_cont : ContinuousOn ((ekOutgoingBarrier4 a) ∘ c) (Icc t₁ t₂) :=
    hf_sm.continuousOn.comp
      (fun s hs => ((hsm s hs).continuousAt).continuousWithinAt) hmaps
  have hf_deriv : ∀ s ∈ Ioo t₁ t₂,
      HasDerivAt ((ekOutgoingBarrier4 a) ∘ c)
        (dirDeriv4 (ekOutgoingBarrier4 a) (c s) (deriv c s)) s ∧
      0 ≤ dirDeriv4 (ekOutgoingBarrier4 a) (c s) (deriv c s) := by
    intro s hs
    have hs_icc : s ∈ Icc t₁ t₂ := ⟨hs.1.le, hs.2.le⟩
    have hcs_E : c s ∈ stationaryCylinder4 (ekExterior3 a) := hmaps hs_icc
    have hr_gt : a < kerrSchildRadius4 a (c s) := by rwa [hE_eq] at hcs_E
    have hf_diff : DifferentiableAt ℝ (ekOutgoingBarrier4 a) (c s) :=
      (hf_sm.contDiffAt (hE_open.mem_nhds hcs_E)).differentiableAt (by simp)
    have hc_diff : DifferentiableAt ℝ c s := (hsm s hs_icc).differentiableAt (by simp)
    have hhd_f := hf_diff.hasFDerivAt.comp_hasDerivAt s hc_diff.hasDerivAt
    have hfderiv_eq :
        fderiv ℝ (ekOutgoingBarrier4 a) (c s) (deriv c s) =
          dirDeriv4 (ekOutgoingBarrier4 a) (c s) (deriv c s) := by
      have hv_decomp : deriv c s = ∑ μ : Fin 4, (deriv c s μ) • basisVec4 μ := by
        ext ν
        fin_cases ν <;> simp [Fin.sum_univ_four, basisVec4, EuclideanSpace.single]
      conv_lhs => rw [hv_decomp]
      rw [map_sum]
      unfold dirDeriv4 pderiv4
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hfderiv_eq] at hhd_f
    refine ⟨hhd_f, ?_⟩
    -- Apply LorentzianMetric.future_pair_nonpos on G at xU = ⟨c s, hcs_E⟩
    let xU : OpenSpacetime4 (stationaryCylinder4 (ekExterior3 a)) hE_open := ⟨c s, hcs_E⟩
    let T₀v : Vec4 := -lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4 (c s)
    let w₁v : Vec4 := -lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) (ekOutgoingBarrier4 a) (c s)
    let w₂v : Vec4 := deriv c s
    let T₀ : TangentSpace (modelWithCornersSelf ℝ Vec4) xU := T₀v
    let w₁ : TangentSpace (modelWithCornersSelf ℝ Vec4) xU := w₁v
    let w₂ : TangentSpace (modelWithCornersSelf ℝ Vec4) xU := w₂v
    have hlor_cs := hg_lor (c s) hcs_E
    have hT₀_tl : G.form xU T₀ T₀ < 0 := by
      change matrixBilinCLM4 (kerrSchildExtremalKerrMetric4 a (c s)) T₀v T₀v < 0
      rw [matrixBilinCLM4_apply, bilinForm4_neg_lorentzGrad4_self hlor_cs]
      exact ekTemporal4_timelike_gradient ha (c s) hcs_E
    obtain ⟨hf_gns, hf_lg0⟩ := ekOutgoingBarrier4_grad_and_orient ha hr_gt
    have hw₁_fc : @TruthMines.Core.Geometry.Lorentzian.LorentzianMetric.FutureCausalAt
        _ _ _ _ _ _ _ _ _ _ xU G T₀ w₁ := by
      refine ⟨?_, ?_⟩
      · change matrixBilinCLM4 (kerrSchildExtremalKerrMetric4 a (c s)) w₁v w₁v ≤ 0
        rw [matrixBilinCLM4_apply, bilinForm4_neg_lorentzGrad4_self hlor_cs]
        exact hf_gns.le
      · change matrixBilinCLM4 (kerrSchildExtremalKerrMetric4 a (c s)) T₀v w₁v ≤ 0
        rw [matrixBilinCLM4_apply]
        have hneg :
            bilinForm4 (kerrSchildExtremalKerrMetric4 a (c s)) T₀v w₁v =
              -bilinForm4 (kerrSchildExtremalKerrMetric4 a (c s))
                (lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4 (c s)) w₁v := by
          unfold bilinForm4
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ν _ => ?_
          dsimp [T₀v]
          change kerrSchildExtremalKerrMetric4 a (c s) μ ν *
              -(lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4 (c s) μ) * w₁v ν =
            -(kerrSchildExtremalKerrMetric4 a (c s) μ ν *
              lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4 (c s) μ * w₁v ν)
          ring
        rw [hneg, bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor_cs, dirDeriv4_ekTemporal4]
        dsimp [w₁v]
        change - -(lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) (ekOutgoingBarrier4 a) (c s) 0) ≤ 0
        linarith
    have hw₂_fc : @TruthMines.Core.Geometry.Lorentzian.LorentzianMetric.FutureCausalAt
        _ _ _ _ _ _ _ _ _ _ xU G T₀ w₂ := by
      refine ⟨?_, ?_⟩
      · change matrixBilinCLM4 (kerrSchildExtremalKerrMetric4 a (c s)) w₂v w₂v ≤ 0
        rw [matrixBilinCLM4_apply]
        exact (hfc s hs_icc).1
      · change matrixBilinCLM4 (kerrSchildExtremalKerrMetric4 a (c s)) T₀v w₂v ≤ 0
        rw [matrixBilinCLM4_apply]
        have hneg :
            bilinForm4 (kerrSchildExtremalKerrMetric4 a (c s)) T₀v w₂v =
              -bilinForm4 (kerrSchildExtremalKerrMetric4 a (c s))
                (lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4 (c s)) w₂v := by
          unfold bilinForm4
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ν _ => ?_
          dsimp [T₀v]
          change kerrSchildExtremalKerrMetric4 a (c s) μ ν *
              -(lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4 (c s) μ) * w₂v ν =
            -(kerrSchildExtremalKerrMetric4 a (c s) μ ν *
              lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4 (c s) μ * w₂v ν)
          ring
        rw [hneg, bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor_cs]
        linarith [(hfc s hs_icc).2]
    have hpair := TruthMines.Core.Geometry.Lorentzian.LorentzianMetric.future_pair_nonpos
      G hT₀_tl hw₁_fc hw₂_fc
    have hpair' : matrixBilinCLM4 (kerrSchildExtremalKerrMetric4 a (c s)) w₁v w₂v ≤ 0 := hpair
    rw [matrixBilinCLM4_apply] at hpair'
    have hneg :
        bilinForm4 (kerrSchildExtremalKerrMetric4 a (c s)) w₁v w₂v =
          -bilinForm4 (kerrSchildExtremalKerrMetric4 a (c s))
            (lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) (ekOutgoingBarrier4 a) (c s)) w₂v := by
      unfold bilinForm4
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      dsimp [w₁v]
      change kerrSchildExtremalKerrMetric4 a (c s) μ ν *
          -(lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) (ekOutgoingBarrier4 a) (c s) μ) * w₂v ν =
        -(kerrSchildExtremalKerrMetric4 a (c s) μ ν *
          lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) (ekOutgoingBarrier4 a) (c s) μ * w₂v ν)
      ring
    rw [hneg, bilinForm4_lorentzGrad4_eq_dirDeriv4 hlor_cs] at hpair'
    linarith
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) hf_comp_cont
    (fun s hs =>
      (hf_deriv s (by rwa [interior_Icc] at hs)).1.differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hs' : s ∈ Ioo t₁ t₂ := by rwa [interior_Icc] at hs
      rw [(hf_deriv s hs').1.deriv]
      exact (hf_deriv s hs').2)
  exact ⟨ht_le, hlip', hmono ha_mem hb_mem hab.le⟩

lemma ekCausalIn4_bounds {a : ℝ} (ha : 0 < a) {p q : Vec4}
    (hc : CausalIn4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4
      (stationaryCylinder4 (ekExterior3 a)) p q) :
    p 0 ≤ q 0 ∧
    ‖q - p‖ ≤ Real.sqrt 2 * (q 0 - p 0) ∧
    ekOutgoingBarrier4 a p ≤ ekOutgoingBarrier4 a q := by
  rcases hc with ⟨_, _, hrel⟩
  have hgen : ∀ x y : Vec4,
      Relation.ReflTransGen
        (fun u w => ∃ (t₁ t₂ : ℝ) (c : ℝ → Vec4),
          IsFutureCausalPieceOn4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4
            (stationaryCylinder4 (ekExterior3 a)) t₁ t₂ c ∧ c t₁ = u ∧ c t₂ = w) x y →
      x 0 ≤ y 0 ∧
      ‖y - x‖ ≤ Real.sqrt 2 * (y 0 - x 0) ∧
      ekOutgoingBarrier4 a x ≤ ekOutgoingBarrier4 a y := by
    intro x y hxy
    induction hxy with
    | refl =>
      simp [sub_self]
    | @tail _ _ _ hyz ih =>
      rcases ih with ⟨ih1, ih2, ih3⟩
      rcases hyz with ⟨t₁, t₂, c, hpc, rfl, rfl⟩
      obtain ⟨ht, hnorm, hbar⟩ := ekFutureCausalPiece_bounds ha hpc
      refine ⟨ih1.trans ht, ?_, ih3.trans hbar⟩
      calc ‖c t₂ - x‖
          ≤ ‖c t₂ - c t₁‖ + ‖c t₁ - x‖ := by
            simpa [dist_eq_norm] using dist_triangle (c t₂) (c t₁) x
        _ ≤ Real.sqrt 2 * (c t₂ 0 - c t₁ 0) + Real.sqrt 2 * (c t₁ 0 - x 0) :=
            add_le_add hnorm ih2
        _ = Real.sqrt 2 * (c t₂ 0 - x 0) := by ring
  exact hgen p q hrel

lemma ekCausalDiamonds_compact {a : ℝ} (ha : 0 < a) :
    ∀ p ∈ stationaryCylinder4 (ekExterior3 a),
      ∀ q ∈ stationaryCylinder4 (ekExterior3 a),
        IsCompact (causalDiamond4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4
          (stationaryCylinder4 (ekExterior3 a)) p q) := by
  have hE_eq := stationaryCylinder4_ekExterior3_eq a
  have hE_open : IsOpen (stationaryCylinder4 (ekExterior3 a)) := by
    rw [hE_eq]; exact isOpen_ekExterior4 a
  have hg_sm : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => kerrSchildExtremalKerrMetric4 a x μ ν)
        (stationaryCylinder4 (ekExterior3 a)) := by
    intro μ ν
    refine (contDiffOn_kerrSchildExtremalKerrMetric4 ha μ ν).mono ?_
    rw [hE_eq]
    intro x hx; change a / 2 < kerrSchildRadius4 a x
    linarith [show a < kerrSchildRadius4 a x from hx]
  have hg_lor : IsLorentzianMetric4 (kerrSchildExtremalKerrMetric4 a)
      (stationaryCylinder4 (ekExterior3 a)) := by
    intro x hx
    apply isLorentzianMetric4_kerrSchildExtremalKerr ha
    rw [hE_eq] at hx
    change a / 2 < kerrSchildRadius4 a x
    linarith [show a < kerrSchildRadius4 a x from hx]
  apply isCompact_causalDiamond4_of_precompact hE_open hg_sm hg_lor
    (contDiffOn_ekTemporal4 _) (ekTemporal4_timelike_gradient ha)
  intro p hp q hq
  let R_ball : ℝ := max 0 (Real.sqrt 2 * (q 0 - p 0)) + 1
  let M_bar : ℝ := |ekOutgoingBarrier4 a q - p 0| + 1
  have hM_pos : 0 < M_bar := by dsimp [M_bar]; positivity
  let r_min : ℝ := a + 2 * a ^ 2 / M_bar
  have hr_min_gt : a < r_min := by
    dsimp [r_min]
    have : 0 < 2 * a ^ 2 / M_bar := by positivity
    linarith
  let K : Set Vec4 := Metric.closedBall p R_ball ∩ {x : Vec4 | r_min ≤ kerrSchildRadius4 a x}
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall p R_ball).inter_right
      (isClosed_le continuous_const (continuous_kerrSchildRadius4 a))
  have hK_sub : K ⊆ stationaryCylinder4 (ekExterior3 a) := by
    rw [hE_eq]
    intro x hx
    exact lt_of_lt_of_le hr_min_gt hx.2
  refine ⟨K, hK_cpt, hK_sub, ?_⟩
  rintro x ⟨hx_E, hpx, hxq⟩
  obtain ⟨hp0_x0, hnorm_px, _⟩ := ekCausalIn4_bounds ha hpx
  obtain ⟨_, _, hbar_xq⟩ := ekCausalIn4_bounds ha hxq
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm]
    have hle_max : Real.sqrt 2 * (x 0 - p 0) ≤ max 0 (Real.sqrt 2 * (q 0 - p 0)) := by
      refine le_trans ?_ (le_max_right 0 _)
      have : x 0 ≤ q 0 := (ekCausalIn4_bounds ha hxq).1
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)
    dsimp [R_ball]
    linarith
  · have hr_x_gt : a < kerrSchildRadius4 a x := by rwa [hE_eq] at hx_E
    have hdiff_pos : 0 < kerrSchildRadius4 a x - a := by linarith
    have hfrac_le : 2 * a ^ 2 / (kerrSchildRadius4 a x - a) ≤ M_bar := by
      unfold ekOutgoingBarrier4 at hbar_xq
      have h1 : 2 * a ^ 2 / (kerrSchildRadius4 a x - a) ≤ ekOutgoingBarrier4 a q - p 0 := by
        unfold ekOutgoingBarrier4
        linarith
      have h2 : ekOutgoingBarrier4 a q - p 0 ≤ |ekOutgoingBarrier4 a q - p 0| := le_abs_self _
      dsimp [M_bar]
      linarith
    have hmul : 2 * a ^ 2 ≤ M_bar * (kerrSchildRadius4 a x - a) := by
      have hm := mul_le_mul_of_nonneg_right hfrac_le hdiff_pos.le
      rwa [div_mul_cancel₀ _ hdiff_pos.ne'] at hm
    have hdiv : 2 * a ^ 2 / M_bar ≤ kerrSchildRadius4 a x - a := by
      have hm := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hM_pos.le)
      have hl : M_bar⁻¹ * (2 * a ^ 2) = 2 * a ^ 2 / M_bar := by ring
      have hr : M_bar⁻¹ * (M_bar * (kerrSchildRadius4 a x - a)) = kerrSchildRadius4 a x - a := by
        field_simp [hM_pos.ne']
      linarith
    change a + 2 * a ^ 2 / M_bar ≤ kerrSchildRadius4 a x
    linarith

/-! ### 4. Two-Way Asymptotic-End Causal Visibility (`exterior_in_doc`) -/

lemma kerrSchildRadius4_eq_of_oblate_poly {a R : ℝ} {z : Vec4} (hR : 0 < R)
    (hpoly : R ^ 2 * (R ^ 2 + a ^ 2) =
      R ^ 2 * ((z 1) ^ 2 + (z 2) ^ 2) + (R ^ 2 + a ^ 2) * (z 3) ^ 2) :
    kerrSchildRadius4 a z = R := by
  set ρ2 : ℝ := (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 - a ^ 2
  have hquad : R ^ 4 - R ^ 2 * ρ2 = a ^ 2 * (z 3) ^ 2 := by
    dsimp [ρ2]; linarith
  have hpos : 0 < 2 * R ^ 2 - ρ2 := by
    have hmul : R ^ 2 * (2 * R ^ 2 - ρ2) = R ^ 4 + a ^ 2 * (z 3) ^ 2 := by linarith
    exact pos_of_mul_pos_right (by rw [hmul]; positivity) (sq_nonneg R)
  have hdisc : ρ2 ^ 2 + 4 * a ^ 2 * (z 3) ^ 2 = (2 * R ^ 2 - ρ2) ^ 2 := by
    linear_combination -4 * hquad
  unfold kerrSchildRadius4 kerrSchildRadiusSq4
  change Real.sqrt ((ρ2 + Real.sqrt (ρ2 ^ 2 + 4 * a ^ 2 * (z 3) ^ 2)) / 2) = R
  rw [hdisc, Real.sqrt_sq hpos.le]
  have hhalf : (ρ2 + (2 * R ^ 2 - ρ2)) / 2 = R ^ 2 := by ring
  rw [hhalf]
  exact Real.sqrt_sq hR.le

/-- Straight spatial principal Kerr–Schild ray `y(t, u) = (t, p₁ + u ℓ₁(p), p₂ + u ℓ₂(p), p₃ + u ℓ₃(p))`
emanating outward from `p`. -/
def ekPrincipalRay4 (a : ℝ) (p : Vec4) (t u : ℝ) : Vec4 :=
  let l := kerrSchildNullCov4 a p
  mkVec4 t (p 1 + u * l 1) (p 2 + u * l 2) (p 3 + u * l 3)

lemma ekPrincipalRay4_radius_and_nullCov {a : ℝ} (ha : 0 < a) {p : Vec4}
    (hp : 0 < kerrSchildRadius4 a p) (t : ℝ) {u : ℝ} (hu : 0 < kerrSchildRadius4 a p + u) :
    kerrSchildRadius4 a (ekPrincipalRay4 a p t u) = kerrSchildRadius4 a p + u ∧
    kerrSchildNullCov4 a (ekPrincipalRay4 a p t u) = kerrSchildNullCov4 a p := by
  set r0 := kerrSchildRadius4 a p
  set R := r0 + u
  have hr0_pos : 0 < r0 := hp
  have hR_pos : 0 < R := hu
  have hr0a_pos : 0 < r0 ^ 2 + a ^ 2 := by positivity
  have hRa_pos : 0 < R ^ 2 + a ^ 2 := by positivity
  have hpoly0 := kerrSchild_oblate_poly_eq a p
  dsimp only at hpoly0
  change r0 ^ 2 * (r0 ^ 2 + a ^ 2) =
    r0 ^ 2 * ((p 1) ^ 2 + (p 2) ^ 2) + (r0 ^ 2 + a ^ 2) * (p 3) ^ 2 at hpoly0
  have hr_eq : kerrSchildRadius4 a (ekPrincipalRay4 a p t u) = R := by
    apply kerrSchildRadius4_eq_of_oblate_poly hR_pos
    have hp12 : (p 1) ^ 2 + (p 2) ^ 2 = (r0 ^ 2 + a ^ 2) * (r0 ^ 2 - (p 3) ^ 2) / r0 ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hr0_pos.ne')]
      linarith
    unfold ekPrincipalRay4 kerrSchildNullCov4
    simp only [mkVec4_one, mkVec4_two, mkVec4_three, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue]
    change R ^ 2 * (R ^ 2 + a ^ 2) =
      R ^ 2 * ((p 1 + u * ((r0 * p 1 + a * p 2) / (r0 ^ 2 + a ^ 2))) ^ 2 +
        (p 2 + u * ((r0 * p 2 - a * p 1) / (r0 ^ 2 + a ^ 2))) ^ 2) +
      (R ^ 2 + a ^ 2) * (p 3 + u * (p 3 / r0)) ^ 2
    have hxy :
        (p 1 + u * ((r0 * p 1 + a * p 2) / (r0 ^ 2 + a ^ 2))) ^ 2 +
          (p 2 + u * ((r0 * p 2 - a * p 1) / (r0 ^ 2 + a ^ 2))) ^ 2 =
        (1 + 2 * u * r0 / (r0 ^ 2 + a ^ 2) + u ^ 2 / (r0 ^ 2 + a ^ 2)) *
          ((p 1) ^ 2 + (p 2) ^ 2) := by
      field_simp [hr0a_pos.ne']
      ring
    rw [hxy, hp12]
    dsimp [R]
    field_simp [hr0_pos.ne', hr0a_pos.ne']
    ring
  refine ⟨hr_eq, ?_⟩
  ext μ
  fin_cases μ
  · rfl
  · change kerrSchildNullCov4 a (ekPrincipalRay4 a p t u) 1 = kerrSchildNullCov4 a p 1
    unfold kerrSchildNullCov4
    dsimp only
    rw [hr_eq]
    unfold ekPrincipalRay4
    simp only [Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, mkVec4_one, mkVec4_two]
    unfold kerrSchildNullCov4
    simp only [Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    change (R * (p 1 + u * ((r0 * p 1 + a * p 2) / (r0 ^ 2 + a ^ 2))) +
        a * (p 2 + u * ((r0 * p 2 - a * p 1) / (r0 ^ 2 + a ^ 2)))) / (R ^ 2 + a ^ 2) =
      (r0 * p 1 + a * p 2) / (r0 ^ 2 + a ^ 2)
    dsimp [R]
    field_simp [hr0a_pos.ne', hRa_pos.ne']
    ring
  · change kerrSchildNullCov4 a (ekPrincipalRay4 a p t u) 2 = kerrSchildNullCov4 a p 2
    unfold kerrSchildNullCov4
    dsimp only
    rw [hr_eq]
    unfold ekPrincipalRay4
    simp only [Matrix.cons_val, Fin.isValue, mkVec4_one, mkVec4_two]
    unfold kerrSchildNullCov4
    simp only [Matrix.cons_val, Fin.isValue]
    change (R * (p 2 + u * ((r0 * p 2 - a * p 1) / (r0 ^ 2 + a ^ 2))) -
        a * (p 1 + u * ((r0 * p 1 + a * p 2) / (r0 ^ 2 + a ^ 2)))) / (R ^ 2 + a ^ 2) =
      (r0 * p 2 - a * p 1) / (r0 ^ 2 + a ^ 2)
    dsimp [R]
    field_simp [hr0a_pos.ne', hRa_pos.ne']
    ring
  · change kerrSchildNullCov4 a (ekPrincipalRay4 a p t u) 3 = kerrSchildNullCov4 a p 3
    unfold kerrSchildNullCov4
    dsimp only
    rw [hr_eq]
    unfold ekPrincipalRay4
    simp only [Matrix.cons_val, Fin.isValue, mkVec4_three]
    unfold kerrSchildNullCov4
    simp only [Matrix.cons_val, Fin.isValue]
    change (p 3 + u * (p 3 / r0)) / R = p 3 / r0
    have hR_ne : r0 + u ≠ 0 := hR_pos.ne'
    dsimp [R]
    field_simp [hr0_pos.ne', hR_ne]

lemma quadForm4_kerrSchildAxialFlow4 {a : ℝ} (ha : 0 < a) (φ : ℝ) {z : Vec4}
    (hz : 0 < kerrSchildRadius4 a z) (w : Vec4) :
    quadForm4 (kerrSchildExtremalKerrMetric4 a (kerrSchildAxialFlow4 φ z))
      (kerrSchildAxialFlow4 φ w) =
    quadForm4 (kerrSchildExtremalKerrMetric4 a z) w := by
  have hr_rot : kerrSchildRadius4 a (kerrSchildAxialFlow4 φ z) = kerrSchildRadius4 a z :=
    kerrSchildRadius4_axialFlow a φ z
  have hH_rot : kerrSchildProfile4 a (kerrSchildAxialFlow4 φ z) = kerrSchildProfile4 a z := by
    unfold kerrSchildProfile4
    dsimp only
    rw [hr_rot]
    rfl
  have hcs : (Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hcos2 : (Real.cos φ) ^ 2 = 1 - (Real.sin φ) ^ 2 := by linarith
  set r := kerrSchildRadius4 a z
  have hra_ne : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hr_ne : r ≠ 0 := hz.ne'
  have hsp :
      ((kerrSchildAxialFlow4 φ w) 1) ^ 2 + ((kerrSchildAxialFlow4 φ w) 2) ^ 2 =
        (w 1) ^ 2 + (w 2) ^ 2 := by
    unfold kerrSchildAxialFlow4
    simp only [mkVec4_one, mkVec4_two]
    linear_combination ((w 1) ^ 2 + (w 2) ^ 2) * hcs
  have hldot :
      (∑ μ : Fin 4,
        kerrSchildNullCov4 a (kerrSchildAxialFlow4 φ z) μ * (kerrSchildAxialFlow4 φ w) μ) =
      ∑ μ : Fin 4, kerrSchildNullCov4 a z μ * w μ := by
    simp only [Fin.sum_univ_four, kerrSchildNullCov4, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    rw [hr_rot]
    simp only [kerrSchildAxialFlow4, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
    change 1 * w 0 +
      ((r * (Real.cos φ * z 1 - Real.sin φ * z 2) +
        a * (Real.sin φ * z 1 + Real.cos φ * z 2)) / (r ^ 2 + a ^ 2)) *
        (Real.cos φ * w 1 - Real.sin φ * w 2) +
      ((r * (Real.sin φ * z 1 + Real.cos φ * z 2) -
        a * (Real.cos φ * z 1 - Real.sin φ * z 2)) / (r ^ 2 + a ^ 2)) *
        (Real.sin φ * w 1 + Real.cos φ * w 2) +
      (z 3 / r) * w 3 =
      1 * w 0 + ((r * z 1 + a * z 2) / (r ^ 2 + a ^ 2)) * w 1 +
        ((r * z 2 - a * z 1) / (r ^ 2 + a ^ 2)) * w 2 + (z 3 / r) * w 3
    field_simp [hra_ne, hr_ne]
    ring_nf
    rw [hcos2]
    ring
  have hq : ∀ (x₀ v₀ : Vec4),
      quadForm4 (kerrSchildExtremalKerrMetric4 a x₀) v₀ =
        -(v₀ 0) ^ 2 + ((v₀ 1) ^ 2 + (v₀ 2) ^ 2) + (v₀ 3) ^ 2 +
          2 * kerrSchildProfile4 a x₀ * (∑ μ : Fin 4, kerrSchildNullCov4 a x₀ μ * v₀ μ) ^ 2 := by
    intro x₀ v₀
    unfold quadForm4 bilinForm4 kerrSchildExtremalKerrMetric4
    simp only [Fin.sum_univ_four,
      TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4,
      Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.reduceEq, ↓reduceIte]
    ring
  rw [hq, hq, hH_rot, hldot, hsp]
  simp [kerrSchildAxialFlow4]

lemma ekExterior_in_doc {a : ℝ} (ha : 0 < a) :
    ∀ R > 2 * a, ∀ p ∈ stationaryCylinder4 (ekExterior3 a),
      ∃ a_pt ∈ stationaryCylinder4 ((id : Vec3 → Vec3) '' exteriorBall3 R),
      ∃ b_pt ∈ stationaryCylinder4 ((id : Vec3 → Vec3) '' exteriorBall3 R),
        CausalIn4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4
          (stationaryCylinder4 (ekExterior3 a)) a_pt p ∧
        CausalIn4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4
          (stationaryCylinder4 (ekExterior3 a)) p b_pt := by
  have hE_eq := stationaryCylinder4_ekExterior3_eq a
  intro R _hR_gt p hp
  have hr0_gt : a < kerrSchildRadius4 a p := by rwa [hE_eq] at hp
  let r0 : ℝ := kerrSchildRadius4 a p
  have hr0_pos : 0 < r0 := by dsimp [r0]; linarith
  let U : ℝ := max (3 * a) R
  have hU_pos : 0 < U := lt_of_lt_of_le (by positivity : 0 < 3 * a) (le_max_left _ _)
  have hU_ge_R : R ≤ U := le_max_right _ _
  let l : Fin 4 → ℝ := kerrSchildNullCov4 a p
  have hl_null := (kerrSchildNullCov4_null_and_abs_le_one ha hr0_pos).1
  have hl0 : l 0 = 1 := rfl
  have hl_sp : (l 1) ^ 2 + (l 2) ^ 2 + (l 3) ^ 2 = 1 := by
    change -(l 0) ^ 2 + (l 1) ^ 2 + (l 2) ^ 2 + (l 3) ^ 2 = 0 at hl_null
    rw [hl0] at hl_null
    linarith only [hl_null]
  -- 1) Past ray `c_in : [0, U] → E`, `c_in(s) = ekPrincipalRay4 a p (p 0 - (U - s)) (U - s)`
  let c_in : ℝ → Vec4 := fun s => ekPrincipalRay4 a p (p 0 - (U - s)) (U - s)
  let a_pt : Vec4 := c_in 0
  have ha_end : a_pt ∈ stationaryCylinder4 ((id : Vec3 → Vec3) '' exteriorBall3 R) := by
    rw [Set.image_id]
    have hu0 : 0 < kerrSchildRadius4 a p + (U - 0) := by change 0 < r0 + (U - 0); linarith
    have hra : kerrSchildRadius4 a a_pt = r0 + U :=
      (ekPrincipalRay4_radius_and_nullCov ha hr0_pos (p 0 - (U - 0)) hu0).1.trans
        (by dsimp [r0]; ring)
    have hb : kerrSchildRadius4 a a_pt ≤ ‖spatialProj4 a_pt‖ :=
      (kerrSchildRadius4_bounds_vs_spatialNorm a a_pt).2
    change R < ‖spatialProj4 a_pt‖
    linarith
  have hc_in_piece :
      IsFutureCausalPieceOn4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4
        (stationaryCylinder4 (ekExterior3 a)) 0 U c_in := by
    refine ⟨hU_pos, ?_, ?_, ?_⟩
    · intro s hs
      rw [hE_eq]
      change a < kerrSchildRadius4 a (c_in s)
      have hu_pos : 0 < kerrSchildRadius4 a p + (U - s) := by
        change 0 < r0 + (U - s); linarith [hs.2]
      rw [(ekPrincipalRay4_radius_and_nullCov ha hr0_pos (p 0 - (U - s)) hu_pos).1]
      change a < r0 + (U - s)
      linarith [hs.2]
    · intro s _
      have hc_sm : ContDiff ℝ (⊤ : ℕ∞) c_in := by
        apply contDiff_to_vec4
        intro μ
        fin_cases μ
        · change ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => p 0 - (U - s))
          exact contDiff_const.sub (contDiff_const.sub contDiff_id)
        · change ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => p 1 + (U - s) * l 1)
          exact contDiff_const.add ((contDiff_const.sub contDiff_id).mul contDiff_const)
        · change ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => p 2 + (U - s) * l 2)
          exact contDiff_const.add ((contDiff_const.sub contDiff_id).mul contDiff_const)
        · change ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => p 3 + (U - s) * l 3)
          exact contDiff_const.add ((contDiff_const.sub contDiff_id).mul contDiff_const)
      exact hc_sm.contDiffAt
    · intro s hs
      have hderiv : deriv c_in s = mkVec4 1 (-l 1) (-l 2) (-l 3) := by
        have hhd : HasDerivAt c_in (mkVec4 1 (-l 1) (-l 2) (-l 3)) s := by
          apply hasDerivAt_to_vec4
          intro μ
          fin_cases μ
          · change HasDerivAt (fun t : ℝ => p 0 - (U - t)) 1 s
            have h1 := HasDerivAt.sub (hasDerivAt_const s (p 0))
              (HasDerivAt.sub (hasDerivAt_const s U) (hasDerivAt_id' s))
            convert h1 using 1
            ring
          · change HasDerivAt (fun t : ℝ => p 1 + (U - t) * l 1) (-l 1) s
            have h1 := HasDerivAt.add (hasDerivAt_const s (p 1))
              ((HasDerivAt.sub (hasDerivAt_const s U) (hasDerivAt_id' s)).mul_const (l 1))
            convert h1 using 1
            ring
          · change HasDerivAt (fun t : ℝ => p 2 + (U - t) * l 2) (-l 2) s
            have h1 := HasDerivAt.add (hasDerivAt_const s (p 2))
              ((HasDerivAt.sub (hasDerivAt_const s U) (hasDerivAt_id' s)).mul_const (l 2))
            convert h1 using 1
            ring
          · change HasDerivAt (fun t : ℝ => p 3 + (U - t) * l 3) (-l 3) s
            have h1 := HasDerivAt.add (hasDerivAt_const s (p 3))
              ((HasDerivAt.sub (hasDerivAt_const s U) (hasDerivAt_id' s)).mul_const (l 3))
            convert h1 using 1
            ring
        exact hhd.deriv
      rw [hderiv, dirDeriv4_ekTemporal4, mkVec4_zero]
      refine ⟨?_, zero_lt_one⟩
      have hu_pos : 0 < kerrSchildRadius4 a p + (U - s) := by
        change 0 < r0 + (U - s); linarith [hs.2]
      have hl_eq : kerrSchildNullCov4 a (c_in s) = l :=
        (ekPrincipalRay4_radius_and_nullCov ha hr0_pos (p 0 - (U - s)) hu_pos).2
      have hq_eval :
          quadForm4 (kerrSchildExtremalKerrMetric4 a (c_in s)) (mkVec4 1 (-l 1) (-l 2) (-l 3)) =
            -(1 : ℝ) + ((l 1) ^ 2 + (l 2) ^ 2 + (l 3) ^ 2) +
              2 * kerrSchildProfile4 a (c_in s) *
                (l 0 - ((l 1) ^ 2 + (l 2) ^ 2 + (l 3) ^ 2)) ^ 2 := by
        unfold quadForm4 bilinForm4 kerrSchildExtremalKerrMetric4
        simp only [hl_eq, Fin.sum_univ_four,
          TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4,
          Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.reduceEq, ↓reduceIte,
          mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
        dsimp [l]
        ring
      rw [hq_eval, hl0, hl_sp]
      norm_num
  have hc_in_end : c_in U = p := by
    ext μ
    fin_cases μ <;> simp [c_in, ekPrincipalRay4]
  have ha_mem_E : a_pt ∈ stationaryCylinder4 (ekExterior3 a) := by
    rw [hE_eq]
    change a < kerrSchildRadius4 a a_pt
    have hu0 : 0 < kerrSchildRadius4 a p + (U - 0) := by change 0 < r0 + (U - 0); linarith
    have hra : kerrSchildRadius4 a a_pt = r0 + U :=
      (ekPrincipalRay4_radius_and_nullCov ha hr0_pos (p 0 - (U - 0)) hu0).1.trans
        (by dsimp [r0]; ring)
    rw [hra]; linarith
  have hca_p : CausalIn4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4
      (stationaryCylinder4 (ekExterior3 a)) a_pt p :=
    ⟨ha_mem_E, hp, Relation.ReflTransGen.single ⟨0, U, c_in, hc_in_piece, rfl, hc_in_end⟩⟩
  -- 2) Future ZAMO-corotating outgoing ray `c_out : [0, 3 a] → E`
  let tp : ℝ := 16 * (r0 + U) ^ 2 / (r0 - a) ^ 2 + 4
  have htp_pos : 0 < tp := by dsimp [tp]; positivity
  let θ_fn : ℝ → ℝ := fun u => tp * (Real.arctan ((r0 + u) / a) - Real.arctan (r0 / a))
  let y_fn : ℝ → Vec4 := fun u => ekPrincipalRay4 a p (p 0 + tp * u) u
  let c_out : ℝ → Vec4 := fun u => kerrSchildAxialFlow4 (θ_fn u) (y_fn u)
  let b_pt : Vec4 := c_out U
  have hθ0 : θ_fn 0 = 0 := by simp [θ_fn]
  have hc_out_start : c_out 0 = p := by
    ext μ
    fin_cases μ <;> simp [c_out, y_fn, ekPrincipalRay4, kerrSchildAxialFlow4, hθ0]
  have hb_rad : kerrSchildRadius4 a b_pt = r0 + U := by
    dsimp [b_pt, c_out]
    rw [kerrSchildRadius4_axialFlow]
    have huU : 0 < kerrSchildRadius4 a p + U := by change 0 < r0 + U; linarith
    exact (ekPrincipalRay4_radius_and_nullCov ha hr0_pos (p 0 + tp * U) huU).1
  have hb_end : b_pt ∈ stationaryCylinder4 ((id : Vec3 → Vec3) '' exteriorBall3 R) := by
    rw [Set.image_id]
    have hb : kerrSchildRadius4 a b_pt ≤ ‖spatialProj4 b_pt‖ :=
      (kerrSchildRadius4_bounds_vs_spatialNorm a b_pt).2
    change R < ‖spatialProj4 b_pt‖
    linarith
  have hb_mem_E : b_pt ∈ stationaryCylinder4 (ekExterior3 a) := by
    rw [hE_eq]; change a < kerrSchildRadius4 a b_pt; rw [hb_rad]; linarith
  have hc_out_piece :
      IsFutureCausalPieceOn4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4
        (stationaryCylinder4 (ekExterior3 a)) 0 U c_out := by
    have hθ_sm : ContDiff ℝ (⊤ : ℕ∞) θ_fn :=
      contDiff_const.mul
        ((Real.contDiff_arctan.comp ((contDiff_const.add contDiff_id).div_const a)).sub
          contDiff_const)
    have hy_sm : ContDiff ℝ (⊤ : ℕ∞) y_fn := by
      apply contDiff_to_vec4
      intro μ
      fin_cases μ
      · change ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => p 0 + tp * u)
        exact contDiff_const.add (contDiff_const.mul contDiff_id)
      · change ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => p 1 + u * l 1)
        exact contDiff_const.add (contDiff_id.mul contDiff_const)
      · change ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => p 2 + u * l 2)
        exact contDiff_const.add (contDiff_id.mul contDiff_const)
      · change ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => p 3 + u * l 3)
        exact contDiff_const.add (contDiff_id.mul contDiff_const)
    have hc_out_sm : ContDiff ℝ (⊤ : ℕ∞) c_out := by
      apply contDiff_to_vec4
      intro μ
      fin_cases μ
      · change ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => y_fn u 0)
        exact (contDiff_vec4_coord 0).comp hy_sm
      · change ContDiff ℝ (⊤ : ℕ∞)
          (fun u : ℝ => Real.cos (θ_fn u) * y_fn u 1 - Real.sin (θ_fn u) * y_fn u 2)
        exact ((Real.contDiff_cos.comp hθ_sm).mul ((contDiff_vec4_coord 1).comp hy_sm)).sub
          ((Real.contDiff_sin.comp hθ_sm).mul ((contDiff_vec4_coord 2).comp hy_sm))
      · change ContDiff ℝ (⊤ : ℕ∞)
          (fun u : ℝ => Real.sin (θ_fn u) * y_fn u 1 + Real.cos (θ_fn u) * y_fn u 2)
        exact ((Real.contDiff_sin.comp hθ_sm).mul ((contDiff_vec4_coord 1).comp hy_sm)).add
          ((Real.contDiff_cos.comp hθ_sm).mul ((contDiff_vec4_coord 2).comp hy_sm))
      · change ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => y_fn u 3)
        exact (contDiff_vec4_coord 3).comp hy_sm
    refine ⟨hU_pos, ?_, fun u _ => hc_out_sm.contDiffAt, ?_⟩
    · intro u hu
      rw [hE_eq]
      change a < kerrSchildRadius4 a (c_out u)
      dsimp [c_out]
      rw [kerrSchildRadius4_axialFlow]
      have hu_pos : 0 < kerrSchildRadius4 a p + u := by change 0 < r0 + u; linarith [hu.1]
      rw [(ekPrincipalRay4_radius_and_nullCov ha hr0_pos (p 0 + tp * u) hu_pos).1]
      change a < r0 + u
      linarith [hu.1]
    · intro u hu
      let r : ℝ := r0 + u
      have hr_ge : r0 ≤ r := by dsimp [r]; linarith [hu.1]
      have hr_le : r ≤ r0 + U := by dsimp [r]; linarith [hu.2]
      have hr_gt_a : a < r := lt_of_lt_of_le hr0_gt hr_ge
      have hr_pos : 0 < r := by linarith
      have hu_pos : 0 < kerrSchildRadius4 a p + u := hr_pos
      let z : Vec4 := y_fn u
      have hrz : kerrSchildRadius4 a z = r :=
        (ekPrincipalRay4_radius_and_nullCov ha hr0_pos (p 0 + tp * u) hu_pos).1
      have hlz : kerrSchildNullCov4 a z = l :=
        (ekPrincipalRay4_radius_and_nullCov ha hr0_pos (p 0 + tp * u) hu_pos).2
      let om : ℝ := a * tp / (r ^ 2 + a ^ 2)
      have hθ_deriv : HasDerivAt θ_fn om u := by
        have hlin : HasDerivAt (fun s : ℝ => (r0 + s) / a) (1 / a) u := by
          simpa using ((hasDerivAt_const u r0).add (hasDerivAt_id u)).div_const a
        have harc : HasDerivAt (fun s : ℝ => Real.arctan ((r0 + s) / a) - Real.arctan (r0 / a))
            ((1 + ((r0 + u) / a) ^ 2)⁻¹ * (1 / a)) u := by
          simpa using (hlin.arctan.sub_const (Real.arctan (r0 / a)))
        have hmul := harc.const_mul tp
        convert hmul using 1
        dsimp [om, r]
        have hra_ne : (r0 + u) ^ 2 + a ^ 2 ≠ 0 := by positivity
        field_simp [ha.ne', hra_ne]
        ring
      let W : Vec4 := mkVec4 tp (-om * z 2 + l 1) (om * z 1 + l 2) (l 3)
      have hc_deriv : deriv c_out u = kerrSchildAxialFlow4 (θ_fn u) W := by
        have hy1 : HasDerivAt (fun s => y_fn s 1) (l 1) u := by
          change HasDerivAt (fun s : ℝ => p 1 + s * l 1) (l 1) u
          have h1 := HasDerivAt.add (hasDerivAt_const u (p 1)) ((hasDerivAt_id' u).mul_const (l 1))
          convert h1 using 1
          ring
        have hy2 : HasDerivAt (fun s => y_fn s 2) (l 2) u := by
          change HasDerivAt (fun s : ℝ => p 2 + s * l 2) (l 2) u
          have h1 := HasDerivAt.add (hasDerivAt_const u (p 2)) ((hasDerivAt_id' u).mul_const (l 2))
          convert h1 using 1
          ring
        have hcos : HasDerivAt (fun s => Real.cos (θ_fn s)) (-Real.sin (θ_fn u) * om) u :=
          hθ_deriv.cos
        have hsin : HasDerivAt (fun s => Real.sin (θ_fn s)) (Real.cos (θ_fn u) * om) u :=
          hθ_deriv.sin
        have hhd : HasDerivAt c_out (kerrSchildAxialFlow4 (θ_fn u) W) u := by
          apply hasDerivAt_to_vec4
          intro μ
          fin_cases μ
          · change HasDerivAt (fun s : ℝ => p 0 + tp * s) tp u
            have h1 := HasDerivAt.add (hasDerivAt_const u (p 0)) ((hasDerivAt_id' u).const_mul tp)
            convert h1 using 1
            ring
          · change HasDerivAt (fun s => Real.cos (θ_fn s) * y_fn s 1 - Real.sin (θ_fn s) * y_fn s 2)
              (Real.cos (θ_fn u) * (-om * z 2 + l 1) - Real.sin (θ_fn u) * (om * z 1 + l 2)) u
            convert (hcos.mul hy1).sub (hsin.mul hy2) using 1
            dsimp [z]; ring
          · change HasDerivAt (fun s => Real.sin (θ_fn s) * y_fn s 1 + Real.cos (θ_fn s) * y_fn s 2)
              (Real.sin (θ_fn u) * (-om * z 2 + l 1) + Real.cos (θ_fn u) * (om * z 1 + l 2)) u
            convert (hsin.mul hy1).add (hcos.mul hy2) using 1
            dsimp [z]; ring
          · change HasDerivAt (fun s : ℝ => p 3 + s * l 3) (l 3) u
            have h1 := HasDerivAt.add (hasDerivAt_const u (p 3)) ((hasDerivAt_id' u).mul_const (l 3))
            convert h1 using 1
            ring
        exact hhd.deriv
      rw [hc_deriv, dirDeriv4_ekTemporal4]
      have hW0 : (kerrSchildAxialFlow4 (θ_fn u) W) 0 = tp := rfl
      rw [hW0]
      refine ⟨?_, htp_pos⟩
      dsimp [c_out]
      rw [quadForm4_kerrSchildAxialFlow4 ha (θ_fn u) (by rw [hrz]; exact hr_pos) W]
      -- Evaluate `quadForm4 (g_KS z) W` via `(z 1)^2 + (z 2)^2 = (r^2 + a^2)(r^2 - (z 3)^2) / r^2`
      set S_KS : ℝ := r ^ 4 + a ^ 2 * (z 3) ^ 2
      have hS_pos : 0 < S_KS := by dsimp [S_KS]; positivity
      have hra_pos : 0 < r ^ 2 + a ^ 2 := by positivity
      have hpoly_z := kerrSchild_oblate_poly_eq a z
      dsimp only at hpoly_z
      rw [hrz] at hpoly_z
      have hz12 : (z 1) ^ 2 + (z 2) ^ 2 = (r ^ 2 + a ^ 2) * (r ^ 2 - (z 3) ^ 2) / r ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 hr_pos.ne')]
        linarith
      have hW12 :
          (W 1) ^ 2 + (W 2) ^ 2 =
            ((r / (r ^ 2 + a ^ 2)) ^ 2 + (om - a / (r ^ 2 + a ^ 2)) ^ 2) *
              ((z 1) ^ 2 + (z 2) ^ 2) := by
        have hl1_z : l 1 = (r * z 1 + a * z 2) / (r ^ 2 + a ^ 2) := by
          rw [← hlz]; unfold kerrSchildNullCov4; rw [hrz]; rfl
        have hl2_z : l 2 = (r * z 2 - a * z 1) / (r ^ 2 + a ^ 2) := by
          rw [← hlz]; unfold kerrSchildNullCov4; rw [hrz]; rfl
        have hW1 : W 1 = -om * z 2 + l 1 := rfl
        have hW2 : W 2 = om * z 1 + l 2 := rfl
        rw [hW1, hW2, hl1_z, hl2_z]
        have hra_ne : r ^ 2 + a ^ 2 ≠ 0 := hra_pos.ne'
        field_simp [hra_ne]
        ring
      have hldotW :
          (∑ μ : Fin 4, kerrSchildNullCov4 a z μ * W μ) =
            tp + ((1 - a * om) / (r ^ 2 + a ^ 2)) * ((z 1) ^ 2 + (z 2) ^ 2) +
              (z 3) ^ 2 / r ^ 2 := by
        have hl0_z : kerrSchildNullCov4 a z 0 = 1 := rfl
        have hl1_z : kerrSchildNullCov4 a z 1 = (r * z 1 + a * z 2) / (r ^ 2 + a ^ 2) := by
          unfold kerrSchildNullCov4; rw [hrz]; rfl
        have hl2_z : kerrSchildNullCov4 a z 2 = (r * z 2 - a * z 1) / (r ^ 2 + a ^ 2) := by
          unfold kerrSchildNullCov4; rw [hrz]; rfl
        have hl3_z : kerrSchildNullCov4 a z 3 = z 3 / r := by
          unfold kerrSchildNullCov4; rw [hrz]; rfl
        have hl1_l : l 1 = (r * z 1 + a * z 2) / (r ^ 2 + a ^ 2) := by rw [← hlz]; exact hl1_z
        have hl2_l : l 2 = (r * z 2 - a * z 1) / (r ^ 2 + a ^ 2) := by rw [← hlz]; exact hl2_z
        have hl3_l : l 3 = z 3 / r := by rw [← hlz]; exact hl3_z
        have hW0 : W 0 = tp := rfl
        have hW1 : W 1 = -om * z 2 + l 1 := rfl
        have hW2 : W 2 = om * z 1 + l 2 := rfl
        have hW3 : W 3 = l 3 := rfl
        rw [Fin.sum_univ_four, hl0_z, hl1_z, hl2_z, hl3_z, hW0, hW1, hW2, hW3,
          hl1_l, hl2_l, hl3_l]
        have hra_ne : r ^ 2 + a ^ 2 ≠ 0 := hra_pos.ne'
        have hr_ne : r ≠ 0 := hr_pos.ne'
        field_simp [hra_ne, hr_ne]
        ring
      have hq_W :
          quadForm4 (kerrSchildExtremalKerrMetric4 a z) W =
            -(tp ^ 2) + ((W 1) ^ 2 + (W 2) ^ 2) + (z 3 / r) ^ 2 +
              2 * (a * r ^ 3 / S_KS) * (∑ μ : Fin 4, kerrSchildNullCov4 a z μ * W μ) ^ 2 := by
        have hl3_z : W 3 = z 3 / r := by
          change l 3 = z 3 / r
          rw [← hlz]; unfold kerrSchildNullCov4; rw [hrz]; rfl
        have hW0 : W 0 = tp := rfl
        have hH_z : kerrSchildProfile4 a z = a * r ^ 3 / S_KS := by
          unfold kerrSchildProfile4; rw [hrz]
        have hq_gen :
            quadForm4 (kerrSchildExtremalKerrMetric4 a z) W =
              -(W 0) ^ 2 + ((W 1) ^ 2 + (W 2) ^ 2) + (W 3) ^ 2 +
                2 * kerrSchildProfile4 a z *
                  (∑ μ : Fin 4, kerrSchildNullCov4 a z μ * W μ) ^ 2 := by
          unfold quadForm4 bilinForm4 kerrSchildExtremalKerrMetric4
          simp only [Fin.sum_univ_four,
            TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4,
            Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Fin.reduceEq, ↓reduceIte]
          ring
        rw [hq_gen, hW0, hl3_z, hH_z]
      have hq_zamo :
          quadForm4 (kerrSchildExtremalKerrMetric4 a z) W =
            -((r - a) ^ 2 * S_KS / (r ^ 2 * (r ^ 2 + a ^ 2) ^ 2)) * tp ^ 2 +
              (2 * a * (2 * r ^ 3 - a * (r ^ 2 - (z 3) ^ 2)) / (r ^ 2 * (r ^ 2 + a ^ 2))) * tp +
              (S_KS + 2 * a * r ^ 3) / S_KS := by
        rw [hq_W, hW12, hldotW, hz12]
        have hom_def : om = a * tp / (r ^ 2 + a ^ 2) := rfl
        have hS_def : S_KS = r ^ 4 + a ^ 2 * (z 3) ^ 2 := rfl
        have hr_ne : r ≠ 0 := hr_pos.ne'
        have hra_ne : r ^ 2 + a ^ 2 ≠ 0 := hra_pos.ne'
        have hS_ne : r ^ 4 + a ^ 2 * (z 3) ^ 2 ≠ 0 := hS_pos.ne'
        rw [hom_def, hS_def]
        field_simp [hr_ne, hra_ne, hS_ne]
        ring
      rw [hq_zamo]
      -- Abstract the three quadratic coefficients in `tp` into scalar variables
      set cA : ℝ := (r - a) ^ 2 * S_KS / (r ^ 2 * (r ^ 2 + a ^ 2) ^ 2)
      set cB : ℝ := 2 * a * (2 * r ^ 3 - a * (r ^ 2 - (z 3) ^ 2)) / (r ^ 2 * (r ^ 2 + a ^ 2))
      set cC : ℝ := (S_KS + 2 * a * r ^ 3) / S_KS
      set cA0 : ℝ := (r0 - a) ^ 2 / (4 * (r0 + U) ^ 2)
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      have hra2_pos : 0 < (r ^ 2 + a ^ 2) ^ 2 := sq_pos_of_pos hra_pos
      have hr_hra_pos : 0 < r ^ 2 * (r ^ 2 + a ^ 2) := mul_pos hr2_pos hra_pos
      have hr_hra2_pos : 0 < r ^ 2 * (r ^ 2 + a ^ 2) ^ 2 := mul_pos hr2_pos hra2_pos
      have h4r2_pos : 0 < 4 * r ^ 2 := mul_pos (by norm_num) hr2_pos
      have hr0U_pos : 0 < r0 + U := add_pos hr0_pos hU_pos
      have h4r0U2_pos : 0 < 4 * (r0 + U) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hr0U_pos)
      have hz3_le : (z 3) ^ 2 ≤ r ^ 2 := by
        have hz12_nn : 0 ≤ r ^ 2 * ((z 1) ^ 2 + (z 2) ^ 2) :=
          mul_nonneg hr2_pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
        have hmul : (r ^ 2 + a ^ 2) * (z 3) ^ 2 ≤ (r ^ 2 + a ^ 2) * r ^ 2 := by
          linarith only [hpoly_z, hz12_nn]
        exact le_of_mul_le_mul_left hmul hra_pos
      have hS_ge : r ^ 4 ≤ S_KS := by
        have hS_def : S_KS = r ^ 4 + a ^ 2 * (z 3) ^ 2 := rfl
        have hnn : 0 ≤ a ^ 2 * (z 3) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        linarith only [hS_def, hnn]
      have hA_lo : cA0 ≤ cA := by
        have h1 : (r - a) ^ 2 * r ^ 4 ≤ (r - a) ^ 2 * S_KS :=
          mul_le_mul_of_nonneg_left hS_ge (sq_nonneg (r - a))
        have h2 : r ^ 2 * (r ^ 2 + a ^ 2) ^ 2 ≤ 4 * r ^ 6 := by
          have ha2 : r ^ 2 + a ^ 2 ≤ 2 * r ^ 2 := by nlinarith only [ha, hr_gt_a]
          have hsq : (r ^ 2 + a ^ 2) ^ 2 ≤ (2 * r ^ 2) ^ 2 :=
            sq_le_sq' (by linarith only [hra_pos, ha2]) ha2
          calc r ^ 2 * (r ^ 2 + a ^ 2) ^ 2
              ≤ r ^ 2 * (2 * r ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq hr2_pos.le
            _ = 4 * r ^ 6 := by ring
        have hstep1 : (r - a) ^ 2 / (4 * r ^ 2) ≤ cA := by
          change (r - a) ^ 2 / (4 * r ^ 2) ≤ (r - a) ^ 2 * S_KS / (r ^ 2 * (r ^ 2 + a ^ 2) ^ 2)
          rw [div_le_div_iff₀ h4r2_pos hr_hra2_pos]
          calc (r - a) ^ 2 * (r ^ 2 * (r ^ 2 + a ^ 2) ^ 2)
              ≤ (r - a) ^ 2 * (4 * r ^ 6) := mul_le_mul_of_nonneg_left h2 (sq_nonneg (r - a))
            _ = ((r - a) ^ 2 * r ^ 4) * (4 * r ^ 2) := by ring
            _ ≤ ((r - a) ^ 2 * S_KS) * (4 * r ^ 2) :=
                mul_le_mul_of_nonneg_right h1 h4r2_pos.le
        have hstep2 : cA0 ≤ (r - a) ^ 2 / (4 * r ^ 2) := by
          change (r0 - a) ^ 2 / (4 * (r0 + U) ^ 2) ≤ (r - a) ^ 2 / (4 * r ^ 2)
          rw [div_le_div_iff₀ h4r0U2_pos h4r2_pos]
          have hra_sq : (r0 - a) ^ 2 ≤ (r - a) ^ 2 :=
            sq_le_sq' (by linarith only [hr0_gt, hr_ge]) (by linarith only [hr_ge])
          have hr_sq : 4 * r ^ 2 ≤ 4 * (r0 + U) ^ 2 := by
            have : r ^ 2 ≤ (r0 + U) ^ 2 := sq_le_sq' (by linarith only [hr_pos, hr_le]) hr_le
            linarith only [this]
          exact mul_le_mul hra_sq hr_sq h4r2_pos.le (sq_nonneg _)
        exact hstep2.trans hstep1
      have hB_hi : cB ≤ 2 := by
        change 2 * a * (2 * r ^ 3 - a * (r ^ 2 - (z 3) ^ 2)) / (r ^ 2 * (r ^ 2 + a ^ 2)) ≤ 2
        rw [div_le_iff₀ hr_hra_pos]
        have hnn : 0 ≤ a * (r ^ 2 - (z 3) ^ 2) := mul_nonneg ha.le (by linarith only [hz3_le])
        have h2ar : 2 * a * r ≤ r ^ 2 + a ^ 2 := by nlinarith only [sq_nonneg (r - a)]
        have h2a_nn : 0 ≤ 2 * a := mul_nonneg (by norm_num) ha.le
        calc 2 * a * (2 * r ^ 3 - a * (r ^ 2 - (z 3) ^ 2))
            ≤ 2 * a * (2 * r ^ 3) := mul_le_mul_of_nonneg_left (by linarith only [hnn]) h2a_nn
          _ = 2 * (r ^ 2 * (2 * a * r)) := by ring
          _ ≤ 2 * (r ^ 2 * (r ^ 2 + a ^ 2)) := by
              have := mul_le_mul_of_nonneg_left h2ar hr2_pos.le
              linarith only [this]
      have hC_hi : cC ≤ 3 := by
        change (S_KS + 2 * a * r ^ 3) / S_KS ≤ 3
        rw [div_le_iff₀ hS_pos]
        have hr3_nn : 0 ≤ r ^ 3 := (pow_pos hr_pos 3).le
        have har3 : a * r ^ 3 ≤ r ^ 4 := by
          calc a * r ^ 3 ≤ r * r ^ 3 := mul_le_mul_of_nonneg_right hr_gt_a.le hr3_nn
            _ = r ^ 4 := by ring
        linarith only [har3, hS_ge]
      have htp_mul : cA0 * tp ^ 2 ≥ 4 * tp := by
        have hpos_r0a : 0 < r0 - a := by change 0 < kerrSchildRadius4 a p - a; linarith only [hr0_gt]
        have hne1 : r0 - a ≠ 0 := hpos_r0a.ne'
        have hne2 : r0 + U ≠ 0 := hr0U_pos.ne'
        have hpos_coeff : 0 ≤ cA0 :=
          div_nonneg (sq_nonneg _) h4r0U2_pos.le
        have h1 : cA0 * tp ≥ 4 := by
          have hcA0_def : cA0 = (r0 - a) ^ 2 / (4 * (r0 + U) ^ 2) := rfl
          have htp_def : tp = 16 * (r0 + U) ^ 2 / (r0 - a) ^ 2 + 4 := rfl
          have heq4 : cA0 * (16 * (r0 + U) ^ 2 / (r0 - a) ^ 2) = 4 := by
            rw [hcA0_def]; field_simp [hne1, hne2]; ring
          have hpos_c : 0 ≤ cA0 * 4 := mul_nonneg hpos_coeff (by norm_num)
          have hexpand : cA0 * tp = cA0 * (16 * (r0 + U) ^ 2 / (r0 - a) ^ 2) + cA0 * 4 := by
            rw [htp_def]; ring
          linarith only [hexpand, heq4, hpos_c]
        have hm := mul_le_mul_of_nonneg_right h1 htp_pos.le
        have htp_sq : cA0 * tp * tp = cA0 * tp ^ 2 := by ring
        linarith only [hm, htp_sq]
      have hquad_le : -cA * tp ^ 2 + cB * tp + cC ≤ -(cA0 * tp ^ 2) + 2 * tp + 3 := by
        have hm1 : cA0 * tp ^ 2 ≤ cA * tp ^ 2 := mul_le_mul_of_nonneg_right hA_lo (sq_nonneg tp)
        have hm2 : cB * tp ≤ 2 * tp := mul_le_mul_of_nonneg_right hB_hi htp_pos.le
        linarith only [hm1, hm2, hC_hi]
      have htp_ge4 : 4 ≤ tp := by
        have hpos_q : 0 ≤ 16 * (r0 + U) ^ 2 / (r0 - a) ^ 2 :=
          div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
        have htp_def : tp = 16 * (r0 + U) ^ 2 / (r0 - a) ^ 2 + 4 := rfl
        linarith only [hpos_q, htp_def]
      linarith only [hquad_le, htp_mul, htp_ge4]
  have hp_cb : CausalIn4 (kerrSchildExtremalKerrMetric4 a) ekTemporal4
      (stationaryCylinder4 (ekExterior3 a)) p b_pt :=
    ⟨hp, hb_mem_E, Relation.ReflTransGen.single ⟨0, U, c_out, hc_out_piece, hc_out_start, rfl⟩⟩
  exact ⟨a_pt, ha_end, b_pt, hb_end, hca_p, hp_cb⟩

/-! ### 5. Condition `(E)` (`ergosurface_nondegenerate_gradient`) and Witness Assembly -/

lemma ekErgosurfaceNondegenerateGradient {a : ℝ} (ha : 0 < a) :
    ∀ x ∈ stationaryCylinder4 (ekExterior3 a),
      killingNorm4 stationaryVec4 (kerrSchildExtremalKerrMetric4 a) x = 0 →
      gradNormSq4 (kerrSchildExtremalKerrMetric4 a)
        (killingNorm4 stationaryVec4 (kerrSchildExtremalKerrMetric4 a)) x ≠ 0 := by
  rw [stationaryCylinder4_ekExterior3_eq]
  intro x hx hX0
  have hr_gt : a < kerrSchildRadius4 a x := hx
  set r := kerrSchildRadius4 a x
  have hr_pos : 0 < r := by linarith
  have hx_pos : x ∈ kerrSchildPosDomain4 a := hr_pos
  set S_KS := r ^ 4 + a ^ 2 * (x 3) ^ 2
  have hS_pos : 0 < S_KS := by dsimp [S_KS]; positivity
  have hra_pos : 0 < r ^ 2 + a ^ 2 := by positivity
  have hX_fn :
      killingNorm4 stationaryVec4 (kerrSchildExtremalKerrMetric4 a) =
        fun z => -1 + 2 * kerrSchildProfile4 a z := by
    ext z
    unfold killingNorm4 quadForm4 bilinForm4 stationaryVec4 kerrSchildExtremalKerrMetric4
    simp [basisVec4, EuclideanSpace.single,
      TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4, kerrSchildNullCov4]
  have hH_ergo : kerrSchildProfile4 a x = 1 / 2 := by
    have h1 := congr_fun hX_fn x
    rw [hX0] at h1
    linarith
  have hS_ergo : S_KS = 2 * a * r ^ 3 := by
    unfold kerrSchildProfile4 at hH_ergo
    change a * r ^ 3 / S_KS = 1 / 2 at hH_ergo
    rw [div_eq_iff hS_pos.ne'] at hH_ergo
    linarith
  have hx3_sq : (x 3) ^ 2 = (2 * a * r ^ 3 - r ^ 4) / a ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 ha.ne')]
    dsimp [S_KS] at hS_ergo
    linarith
  have hpoly := kerrSchild_oblate_poly_eq a x
  dsimp only at hpoly
  change r ^ 2 * (r ^ 2 + a ^ 2) =
    r ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) + (r ^ 2 + a ^ 2) * (x 3) ^ 2 at hpoly
  have hx12_sq : (x 1) ^ 2 + (x 2) ^ 2 = (r ^ 2 + a ^ 2) * (r ^ 2 - (x 3) ^ 2) / r ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hr_pos.ne')]
    linarith
  have hdX : ∀ μ : Fin 4,
      pderiv4 μ (killingNorm4 stationaryVec4 (kerrSchildExtremalKerrMetric4 a)) x =
        2 * pderiv4 μ (kerrSchildProfile4 a) x := by
    intro μ
    have hH_d : DifferentiableAt ℝ (kerrSchildProfile4 a) x :=
      ((contDiffOn_kerrSchildProfile4 a).contDiffAt
        ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx_pos)).differentiableAt (by simp)
    rw [hX_fn,
        pderiv4_add (differentiableAt_const (-1)) ((differentiableAt_const 2).fun_mul hH_d),
        pderiv4_const, zero_add, pderiv4_const_mul 2 hH_d]
  have hdH0 : pderiv4 0 (kerrSchildProfile4 a) x = 0 := by
    rw [(pderiv4_kerrSchildProfile_and_nullCov ha hx_pos 0).1,
        (pderiv4_kerrSchildRadius4 a hx_pos).1]
    simp
  have hdH1 : pderiv4 1 (kerrSchildProfile4 a) x =
      a * r ^ 5 * (-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) * x 1 / S_KS ^ 3 := by
    rw [(pderiv4_kerrSchildProfile_and_nullCov ha hx_pos 1).1,
        (pderiv4_kerrSchildRadius4 a hx_pos).2.1]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero]
    have hS_ne : r ^ 4 + a ^ 2 * (x 3) ^ 2 ≠ 0 := hS_pos.ne'
    change a * r ^ 2 * ((-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) *
        (r ^ 3 * x 1 / (r ^ 4 + a ^ 2 * (x 3) ^ 2))) /
        (r ^ 4 + a ^ 2 * (x 3) ^ 2) ^ 2 =
      a * r ^ 5 * (-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) * x 1 /
        (r ^ 4 + a ^ 2 * (x 3) ^ 2) ^ 3
    field_simp [hS_ne]
  have hdH2 : pderiv4 2 (kerrSchildProfile4 a) x =
      a * r ^ 5 * (-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) * x 2 / S_KS ^ 3 := by
    rw [(pderiv4_kerrSchildProfile_and_nullCov ha hx_pos 2).1,
        (pderiv4_kerrSchildRadius4 a hx_pos).2.2.1]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero]
    have hS_ne : r ^ 4 + a ^ 2 * (x 3) ^ 2 ≠ 0 := hS_pos.ne'
    change a * r ^ 2 * ((-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) *
        (r ^ 3 * x 2 / (r ^ 4 + a ^ 2 * (x 3) ^ 2))) /
        (r ^ 4 + a ^ 2 * (x 3) ^ 2) ^ 2 =
      a * r ^ 5 * (-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) * x 2 /
        (r ^ 4 + a ^ 2 * (x 3) ^ 2) ^ 3
    field_simp [hS_ne]
  have hdH3 : pderiv4 3 (kerrSchildProfile4 a) x =
      a * r ^ 3 * ((-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) * (r ^ 2 + a ^ 2) - 2 * a ^ 2 * S_KS) *
        x 3 / S_KS ^ 3 := by
    rw [(pderiv4_kerrSchildProfile_and_nullCov ha hx_pos 3).1,
        (pderiv4_kerrSchildRadius4 a hx_pos).2.2.2]
    simp only [↓reduceIte, mul_one]
    have hS_ne : r ^ 4 + a ^ 2 * (x 3) ^ 2 ≠ 0 := hS_pos.ne'
    change a * r ^ 2 * ((-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) *
        (r * (r ^ 2 + a ^ 2) * x 3 / (r ^ 4 + a ^ 2 * (x 3) ^ 2)) -
        2 * a ^ 2 * r * x 3) / (r ^ 4 + a ^ 2 * (x 3) ^ 2) ^ 2 =
      a * r ^ 3 * ((-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) * (r ^ 2 + a ^ 2) -
        2 * a ^ 2 * (r ^ 4 + a ^ 2 * (x 3) ^ 2)) * x 3 /
        (r ^ 4 + a ^ 2 * (x 3) ^ 2) ^ 3
    field_simp [hS_ne]
  have hgns_eval :
      gradNormSq4 (kerrSchildExtremalKerrMetric4 a)
        (killingNorm4 stationaryVec4 (kerrSchildExtremalKerrMetric4 a)) x =
      (r - a) ^ 2 / (2 * a * r ^ 3) := by
    unfold gradNormSq4
    simp_rw [kerrSchildExtremalKerrMetric4_inv ha hx_pos, hdX]
    have hdecomp :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          kerrSchildRank1InvMat4 (kerrSchildProfile4 a x) (kerrSchildNullCov4 a x) μ ν *
            (2 * pderiv4 μ (kerrSchildProfile4 a) x) *
            (2 * pderiv4 ν (kerrSchildProfile4 a) x)) =
        4 * ((pderiv4 1 (kerrSchildProfile4 a) x) ^ 2 +
          (pderiv4 2 (kerrSchildProfile4 a) x) ^ 2 +
          (pderiv4 3 (kerrSchildProfile4 a) x) ^ 2) -
        8 * kerrSchildProfile4 a x *
          (kerrSchildNullCov4 a x 1 * pderiv4 1 (kerrSchildProfile4 a) x +
            kerrSchildNullCov4 a x 2 * pderiv4 2 (kerrSchildProfile4 a) x +
            kerrSchildNullCov4 a x 3 * pderiv4 3 (kerrSchildProfile4 a) x) ^ 2 := by
      simp only [Fin.sum_univ_four, hdH0, kerrSchildRank1InvMat4,
        TruthMines.Results.RotatingDegenerateHawkingRigidity.minkowskiMat4,
        Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceEq, ↓reduceIte, kerrSchildNullCov4]
      ring
    rw [hdecomp, hH_ergo]
    have h12_norm :
        (pderiv4 1 (kerrSchildProfile4 a) x) ^ 2 + (pderiv4 2 (kerrSchildProfile4 a) x) ^ 2 =
          (a * r ^ 5 * (-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) / S_KS ^ 3) ^ 2 *
            ((x 1) ^ 2 + (x 2) ^ 2) := by
      rw [hdH1, hdH2]; ring
    have h12_dot :
        kerrSchildNullCov4 a x 1 * pderiv4 1 (kerrSchildProfile4 a) x +
          kerrSchildNullCov4 a x 2 * pderiv4 2 (kerrSchildProfile4 a) x =
        (a * r ^ 6 * (-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) / ((r ^ 2 + a ^ 2) * S_KS ^ 3)) *
          ((x 1) ^ 2 + (x 2) ^ 2) := by
      have hl1_x : kerrSchildNullCov4 a x 1 = (r * x 1 + a * x 2) / (r ^ 2 + a ^ 2) := rfl
      have hl2_x : kerrSchildNullCov4 a x 2 = (r * x 2 - a * x 1) / (r ^ 2 + a ^ 2) := rfl
      rw [hl1_x, hl2_x, hdH1, hdH2]
      have hra_ne : r ^ 2 + a ^ 2 ≠ 0 := hra_pos.ne'
      have hS_ne : S_KS ≠ 0 := hS_pos.ne'
      field_simp [hra_ne, hS_ne]
      ring
    have h3_norm :
        (pderiv4 3 (kerrSchildProfile4 a) x) ^ 2 =
          (a * r ^ 3 * ((-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) * (r ^ 2 + a ^ 2) - 2 * a ^ 2 * S_KS) /
            S_KS ^ 3) ^ 2 * (x 3) ^ 2 := by
      rw [hdH3]; ring
    have h3_dot :
        kerrSchildNullCov4 a x 3 * pderiv4 3 (kerrSchildProfile4 a) x =
          (a * r ^ 2 * ((-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) * (r ^ 2 + a ^ 2) - 2 * a ^ 2 * S_KS) /
            S_KS ^ 3) * (x 3) ^ 2 := by
      have hl3_x : kerrSchildNullCov4 a x 3 = x 3 / r := rfl
      rw [hl3_x, hdH3]
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hS_ne : S_KS ≠ 0 := hS_pos.ne'
      field_simp [hr_ne, hS_ne]
    rw [h12_norm, h12_dot, h3_norm, h3_dot, hx12_sq, hS_ergo, hx3_sq]
    have ha_ne : a ≠ 0 := ha.ne'
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hra_ne : r ^ 2 + a ^ 2 ≠ 0 := hra_pos.ne'
    field_simp [ha_ne, hr_ne, hra_ne]
    ring
  rw [hgns_eval]
  have hr_sub_pos : 0 < r - a := by linarith
  exact (div_pos (sq_pos_of_pos hr_sub_pos) (by positivity)).ne'

/-- **Full Non-Vacuity & Model-Fidelity Inhabitant**: for every spin parameter `a > 0`, the global
pole-free 4D Kerr–Schild extremal Kerr exterior (`M = a > 0`) on `E = {x ∈ ℝ⁴ | a < r_KS(x)}`
adjoined to `H = {x ∈ ℝ⁴ | r_KS(x) = a}` inside `Ω = {x ∈ ℝ⁴ | a / 2 < r_KS(x)}` satisfies every
entry hypothesis of `NontrappingFreeRotatingDegenerateVacuumExterior4`. -/
def extremalKerrNontrappingFreeExterior4 (a : ℝ) (ha : 0 < a) :
    NontrappingFreeRotatingDegenerateVacuumExterior4 where
  r_in := 1 / 2
  r_in_pos := by norm_num
  r_in_lt_one := by norm_num
  Ω₃ := ekOmega3 a
  Q := ekExterior3 a
  Ψ₃ := ekPsi3 a
  Ψ₃_inv := ekPsi3Inv a
  Ψ₃_smooth := contDiffOn_ekPsi3 a
  Ψ₃_inv_smooth := contDiffOn_ekPsi3Inv ha
  Ψ₃_maps_ambient := ekPsi3_maps_ambient ha
  Ψ₃_inv_maps_ambient := ekPsi3Inv_maps_ambient ha
  Ψ₃_left_inv := ekPsi3_left_inv ha
  Ψ₃_right_inv := ekPsi3_right_inv ha
  Q_eq_image := ekExterior3_eq_image ha
  g := kerrSchildExtremalKerrMetric4 a
  f_H := kerrSchildHorizonDefFn4 a
  ι := kerrSchildSphereEmbed4 a
  horizon_data := ekHorizonData ha
  R_end := 2 * a
  R_end_pos := by positivity
  Q_end := exteriorBall3 (2 * a)
  Q_end_open := isOpen_exteriorBall3 (2 * a)
  Q_end_sub_Q := ekEnd_sub_ekExterior3 ha
  Φ_end := id
  Φ_end_inv := id
  τ_end := fun _ => 0
  Φ_end_smooth := contDiff_id.contDiffOn
  Φ_end_inv_smooth := contDiff_id.contDiffOn
  τ_end_smooth := contDiffOn_const
  Φ_end_maps := mapsTo_id _
  Φ_end_inv_maps := mapsTo_id _
  Φ_end_left_inv := fun _ _ => rfl
  Φ_end_right_inv := fun _ _ => rfl
  end_covers_outer := ekEnd_covers_outer ha
  end_proper_at_infinity := ekEnd_proper_at_infinity ha
  C_af := 120000 * a
  C_af_pos := by positivity
  asymptotic_flatness_decay := ekAsymptoticFlatnessDecay ha
  ϑ := ekTemporal4
  ϑ_smooth := contDiffOn_ekTemporal4 _
  ϑ_stationary_rate := fun x _ => ekTemporal4_stationary_rate x
  ϑ_timelike_gradient := ekTemporal4_timelike_gradient ha
  exterior_causal_diamonds_compact := ekCausalDiamonds_compact ha
  exterior_in_doc := ekExterior_in_doc ha
  ergosurface_nondegenerate_gradient := ekErgosurfaceNondegenerateGradient ha

end TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension
