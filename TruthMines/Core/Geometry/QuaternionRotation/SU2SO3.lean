/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.QuaternionRotation.SU2QuaternionGroup
public import TruthMines.Core.LinearAlgebra.PlaneRotations.Density
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.GroupTheory.Subgroup.Simple
public import TruthMines.Core.AlgebraicTopology.SeifertVanKampen.SphereSimplyConnected
import Mathlib.Tactic

/-! # The classical two-sheeted covering SU(2) → SO(3)

The actual rotation homomorphism has kernel exactly {I,-I}; it is surjective,
continuous and a covering map in the native topological sense. See Hall,
*Lie Groups, Lie Algebras, and Representations*, 2nd ed., Proposition 1.19.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Geometry.QuaternionRotation

open TruthMines.Core.MeasureTheory.GaugeTheory
open Matrix Set Filter Topology
open scoped Matrix

abbrev SO3 := TruthMines.Core.LinearAlgebra.PlaneRotations.SO 3

/-- Algebraic `3 × 3` rotation matrix of a quaternion `q ∈ ℝ⁴` (orthogonal when `‖q‖ = 1`). -/
noncomputable def rotMatOfQuat (q : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 - q 0 * q 3), 2 * (q 1 * q 3 + q 0 * q 2);
    2 * (q 1 * q 2 + q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2, 2 * (q 2 * q 3 - q 0 * q 1);
    2 * (q 1 * q 3 - q 0 * q 2), 2 * (q 2 * q 3 + q 0 * q 1), q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]

/-- The matrix acts by the existing native Hamilton rotation on unit quaternions. -/
theorem rotMatOfQuat_mulVec {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (rotMatOfQuat q *ᵥ v.ofLp) = quatRotMap q v := by
  ext i
  fin_cases i <;> simp [rotMatOfQuat, quatRotMap, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, hq]

private lemma rotMatOfQuat_mul (p q : EuclideanSpace ℝ (Fin 4)) :
    rotMatOfQuat p * rotMatOfQuat q = rotMatOfQuat (qmul p q) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMatOfQuat, qmul, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma rotMatOfQuat_mem_so3 {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1) :
    rotMatOfQuat q ∈ SO3 := by
  have hsq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by rw [← norm_sq_eq_four, hq, one_pow]
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMatOfQuat, Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + 1) * hsq
    · ring
    · ring
    · ring
    · linear_combination (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + 1) * hsq
    · ring
    · ring
    · ring
    · linear_combination (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 + 1) * hsq
  · rw [Matrix.det_fin_three]
    simp only [rotMatOfQuat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination ((q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) ^ 2 +
      (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) + 1) * hsq

/-- Canonical rotation homomorphism of the native matrix groups `SU(2) →* SO(3)`. -/
noncomputable def su2ToSO3 : SUN 2 →* SO3 where
  toFun u := ⟨rotMatOfQuat (qOfSU2 u), rotMatOfQuat_mem_so3 (norm_qOfSU2 u)⟩
  map_one' := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotMatOfQuat, qOfSU2_formula]
  map_mul' u w := by
    apply Subtype.ext
    change rotMatOfQuat (qOfSU2 (u * w)) = rotMatOfQuat (qOfSU2 u) * rotMatOfQuat (qOfSU2 w)
    rw [qOfSU2_mul, rotMatOfQuat_mul]

/-- The native SO(3) matrix is the actual SU(2) conjugation action on the
imaginary quaternion matrices, not just a separately chosen rotation formula. -/
theorem su2ToSO3_conjugation (u : SUN 2) (v : EuclideanSpace ℝ (Fin 3)) :
    let w := WithLp.toLp 2 ((su2ToSO3 u).1 *ᵥ v.ofLp)
    u.1 * qToMat (mk4 0 (v 0) (v 1) (v 2)) * (u⁻¹ : SUN 2).1 =
      qToMat (mk4 0 (w 0) (w 1) (w 2)) := by
  dsimp only
  have huinv : (u⁻¹ : SUN 2).1 = qToMat (qconj (qOfSU2 u)) := by
    calc
      (u⁻¹ : SUN 2).1 = ((qToSU2 (qOfSU2 u) (norm_qOfSU2 u))⁻¹ : SUN 2).1 := by
        rw [qToSU2_qOfSU2]
      _ = qToMat (qconj (qOfSU2 u)) := by rw [qToSU2_inv]; rfl
  have hv : WithLp.toLp 2 ((su2ToSO3 u).1 *ᵥ v.ofLp) = quatRotMap (qOfSU2 u) v :=
    rotMatOfQuat_mulVec (norm_qOfSU2 u) v
  have hv0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hv
  have hv1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hv
  have hv2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hv
  change ((su2ToSO3 u).1 *ᵥ v.ofLp) 0 = quatRotMap (qOfSU2 u) v 0 at hv0
  change ((su2ToSO3 u).1 *ᵥ v.ofLp) 1 = quatRotMap (qOfSU2 u) v 1 at hv1
  change ((su2ToSO3 u).1 *ᵥ v.ofLp) 2 = quatRotMap (qOfSU2 u) v 2 at hv2
  rw [hv0, hv1, hv2, huinv, ← qToMat_qOfSU2 u, qToMat_qmul, qToMat_qmul,
    qmul_conj_pure (norm_qOfSU2 u)]

theorem continuous_rotMatOfQuat : Continuous rotMatOfQuat := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp only [rotMatOfQuat, Matrix.of_apply] <;> fun_prop

theorem continuous_su2ToSO3 : Continuous su2ToSO3 :=
  (continuous_rotMatOfQuat.comp continuous_qOfSU2).subtype_mk
    (fun u => rotMatOfQuat_mem_so3 (norm_qOfSU2 u))

theorem su2ToSO3_eq_one_iff (u : SUN 2) :
    su2ToSO3 u = 1 ↔ u = 1 ∨ u = su2NegOne := by
  constructor
  · intro h
    set q := qOfSU2 u
    have hsq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by
      rw [← norm_sq_eq_four, norm_qOfSU2 u, one_pow]
    have h00 := congr_fun (congr_fun (congrArg Subtype.val h) 0) 0
    have h11 := congr_fun (congr_fun (congrArg Subtype.val h) 1) 1
    have h22 := congr_fun (congr_fun (congrArg Subtype.val h) 2) 2
    simp only [su2ToSO3, MonoidHom.coe_mk, OneHom.coe_mk, rotMatOfQuat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Submonoid.coe_one, Matrix.one_apply_eq] at h00 h11 h22
    change q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2 = 1 at h00
    change q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2 = 1 at h11
    change q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2 = 1 at h22
    have hq0_sq : q 0 ^ 2 = 1 := by linarith
    have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have hq2 : q 2 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have hq3 : q 3 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    rcases sq_eq_one_iff.mp hq0_sq with hc1 | hcm1
    · left
      apply Subtype.ext
      rw [← qToMat_qOfSU2 u, show qOfSU2 u = mk4 1 0 0 0 from eq_of_coords4 hc1 hq1 hq2 hq3]
      ext i j; fin_cases i <;> fin_cases j <;> simp [qToMat_formula]
    · right
      apply Subtype.ext
      rw [← qToMat_qOfSU2 u, show qOfSU2 u = mk4 (-1) 0 0 0 from eq_of_coords4 hcm1 hq1 hq2 hq3]
      ext i j; fin_cases i <;> fin_cases j <;> simp [qToMat_formula, su2NegOne]
  · rintro (rfl | rfl)
    · exact su2ToSO3.map_one
    · apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [su2ToSO3, rotMatOfQuat, qOfSU2_formula, su2NegOne]

private lemma so3_inv_val (A : SO3) : (A⁻¹ : SO3).1 = star A.1 := rfl

private lemma su2ToSO3_qToSU2 (q : EuclideanSpace ℝ (Fin 4)) (hq : ‖q‖ = 1) :
    (su2ToSO3 (qToSU2 q hq)).1 = rotMatOfQuat q := by
  change rotMatOfQuat (qOfSU2 (qToSU2 q hq)) = rotMatOfQuat q
  rw [qOfSU2_qToSU2]

private lemma exists_zRot_so3 (N : SO3) (hN22 : N.1 2 2 = 1) :
    ∃ u_z : SUN 2, su2ToSO3 u_z = N := by
  have hNu := (Matrix.mem_specialUnitaryGroup_iff.mp N.2).1
  have hN_c2 := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp hNu) 2) 2
  have hN_r2 := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp hNu) 2) 2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, star_trivial,
    Matrix.one_apply_eq, hN22] at hN_c2 hN_r2
  have hN02 : N.1 0 2 = 0 := by nlinarith [sq_nonneg (N.1 0 2), sq_nonneg (N.1 1 2)]
  have hN12 : N.1 1 2 = 0 := by nlinarith [sq_nonneg (N.1 0 2), sq_nonneg (N.1 1 2)]
  have hN20 : N.1 2 0 = 0 := by nlinarith [sq_nonneg (N.1 2 0), sq_nonneg (N.1 2 1)]
  have hN21 : N.1 2 1 = 0 := by nlinarith [sq_nonneg (N.1 2 0), sq_nonneg (N.1 2 1)]
  have hN_c0 := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp hNu) 0) 0
  have hN_c01 := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp hNu) 0) 1
  have hN_det := (Matrix.mem_specialUnitaryGroup_iff.mp N.2).2
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, star_trivial,
    Matrix.one_apply, ↓reduceIte, Fin.zero_ne_one, hN20, hN21] at hN_c0 hN_c01
  rw [Matrix.det_fin_three] at hN_det
  simp only [hN02, hN12, hN20, hN21, hN22] at hN_det
  have has : N.1 0 0 ^ 2 + N.1 1 0 ^ 2 = 1 := by linarith [hN_c0]
  have horth01 : N.1 0 0 * N.1 0 1 + N.1 1 0 * N.1 1 1 = 0 := by linarith [hN_c01]
  have hdet2 : N.1 0 0 * N.1 1 1 - N.1 0 1 * N.1 1 0 = 1 := by linarith [hN_det]
  set a := N.1 0 0
  set s := N.1 1 0
  have hN11 : N.1 1 1 = a := by
    linear_combination a * hdet2 + s * horth01 - N.1 1 1 * has
  have hN01 : N.1 0 1 = -s := by
    linear_combination -s * hdet2 + a * horth01 - N.1 0 1 * has
  have ha_le : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩
  obtain ⟨c₀, hc₀_def⟩ : ∃ c₀ : ℝ, c₀ = Real.sqrt ((1 + a) / 2) := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀_def⟩ : ∃ r₀ : ℝ, r₀ = Real.sqrt ((1 - a) / 2) := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀_def⟩ : ∃ s₀ : ℝ, s₀ = (if 0 ≤ s then r₀ else -r₀) := ⟨_, rfl⟩
  have hc₀_sq : c₀ ^ 2 = (1 + a) / 2 := by rw [hc₀_def]; exact Real.sq_sqrt (by linarith)
  have hr₀_sq : r₀ ^ 2 = (1 - a) / 2 := by rw [hr₀_def]; exact Real.sq_sqrt (by linarith)
  have hs₀_sq : s₀ ^ 2 = (1 - a) / 2 := by
    rw [hs₀_def]; by_cases hs : 0 ≤ s <;> simp [hs, hr₀_sq]
  have hqz_norm : ‖mk4 c₀ 0 0 s₀‖ = 1 := norm_mk4_one (by linarith)
  have h2cs : 2 * (c₀ * s₀) = s := by
    have hfac : (2 * (c₀ * s₀) - s) * (2 * (c₀ * s₀) + s) = 0 := by
      linear_combination 4 * s₀ ^ 2 * hc₀_sq + (2 * (1 + a)) * hs₀_sq - has
    have hc₀_nn : 0 ≤ c₀ := by rw [hc₀_def]; exact Real.sqrt_nonneg _
    have hr₀_nn : 0 ≤ r₀ := by rw [hr₀_def]; exact Real.sqrt_nonneg _
    have hcr_nn : 0 ≤ c₀ * r₀ := mul_nonneg hc₀_nn hr₀_nn
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith only [h1]
    · by_cases hs : 0 ≤ s
      · have hprod_nn : 0 ≤ 2 * (c₀ * s₀) := by
          rw [hs₀_def]; simp only [hs, ↓reduceIte]; linarith only [hcr_nn]
        linarith only [h2, hs, hprod_nn]
      · have hs' : s < 0 := not_le.mp hs
        have hprod_np : 2 * (c₀ * s₀) ≤ 0 := by
          rw [hs₀_def]; simp only [hs, ↓reduceIte]; linarith only [hcr_nn]
        linarith only [h2, hs', hprod_np]
  refine ⟨qToSU2 (mk4 c₀ 0 0 s₀) hqz_norm, Subtype.ext ?_⟩
  rw [su2ToSO3_qToSU2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotMatOfQuat, hN01, hN11, hN02, hN12, hN20, hN21, hN22] <;>
    linarith only [hc₀_sq, hs₀_sq, h2cs]

theorem su2ToSO3_surjective : Function.Surjective su2ToSO3 := by
  intro M
  let v : EuclideanSpace ℝ (Fin 3) := mk3 (M.1 0 2) (M.1 1 2) (M.1 2 2)
  have hcol2 : M.1 0 2 ^ 2 + M.1 1 2 ^ 2 + M.1 2 2 ^ 2 = 1 := by
    have hu := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp
      (Matrix.mem_specialUnitaryGroup_iff.mp M.2).1) 2) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, star_trivial,
      Matrix.one_apply_eq] at hu
    nlinarith
  have hv1 : ‖v‖ = 1 := by
    have hv2 : ‖v‖ ^ 2 = 1 := by rw [norm_sq_eq_three]; simpa [v] using hcol2
    nlinarith [norm_nonneg v]
  obtain ⟨p, hp, hpe3⟩ := exists_unitQuat_rot_e3 v hv1
  have hp2 : ‖p‖ ^ 2 = 1 := by rw [hp, one_pow]
  obtain ⟨u_p, hup_def⟩ : ∃ u_p : SUN 2, u_p = qToSU2 p hp := ⟨qToSU2 p hp, rfl⟩
  obtain ⟨P, hP_def⟩ : ∃ P : SO3, P = su2ToSO3 u_p := ⟨su2ToSO3 u_p, rfl⟩
  have hP_col2 : P.1 0 2 = M.1 0 2 ∧ P.1 1 2 = M.1 1 2 ∧ P.1 2 2 = M.1 2 2 := by
    have h0 := congrArg (· 0) hpe3
    have h1 := congrArg (· 1) hpe3
    have h2 := congrArg (· 2) hpe3
    simp only [quatRotMap, e3, hp2, div_one, v, mk3_0, mk3_1, mk3_2] at h0 h1 h2
    have hPmat : P.1 = rotMatOfQuat p := by rw [hP_def, hup_def, su2ToSO3_qToSU2]
    rw [hPmat]
    simp only [rotMatOfQuat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨N, hNP⟩ : ∃ N : SO3, N = P⁻¹ * M := ⟨P⁻¹ * M, rfl⟩
  have hN22 : N.1 2 2 = 1 := by
    rw [hNP]
    change ((P⁻¹ : SO3).1 * M.1) 2 2 = 1
    rw [so3_inv_val P]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, star_trivial,
      hP_col2.1, hP_col2.2.1, hP_col2.2.2]
    nlinarith [hcol2]
  obtain ⟨u_z, huz_eq⟩ := exists_zRot_so3 N hN22
  refine ⟨u_p * u_z, ?_⟩
  rw [su2ToSO3.map_mul, ← hP_def, huz_eq, hNP]
  exact mul_inv_cancel_left P M


theorem su2NegOne_ne_one : su2NegOne ≠ (1 : SUN 2) := by
  intro h
  have hh := congrArg (fun u : SUN 2 => u.1 0 0) h
  norm_num [su2NegOne] at hh

theorem su2ToSO3_ker :
    (su2ToSO3.ker : Set (SUN 2)) = {1, su2NegOne} := by
  ext u
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, su2ToSO3_eq_one_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]

theorem su2ToSO3_isQuotientMap : IsQuotientMap su2ToSO3 :=
  continuous_su2ToSO3.isClosedMap.isQuotientMap continuous_su2ToSO3 su2ToSO3_surjective

/-- Native quotient-group identification of SO(3) with SU(2) modulo its kernel. -/
noncomputable def su2QuotientKerEquivSO3 : (SUN 2 ⧸ su2ToSO3.ker) ≃* SO3 :=
  QuotientGroup.quotientKerEquivOfSurjective su2ToSO3 su2ToSO3_surjective

theorem su2ToSO3_isQuotientCoveringMap : IsQuotientCoveringMap su2ToSO3 su2ToSO3.ker := by
  apply su2ToSO3_isQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
  rw [su2ToSO3_ker]
  exact ((Set.finite_singleton su2NegOne).insert 1).isDiscrete

theorem su2ToSO3_isCoveringMap : IsCoveringMap su2ToSO3 :=
  su2ToSO3_isQuotientCoveringMap.isCoveringMap


/-- SU(2) is simply connected by its actual homeomorphism with the native
unit sphere and the existing Seifert--van Kampen sphere theorem. -/
theorem sun2_simplyConnected : SimplyConnectedSpace (SUN 2) := by
  let : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    TruthMines.Core.AlgebraicTopology.SeifertVanKampen.simplyConnectedSpace_unitSphere_euclidean 1
  exact su2HomeomorphSphere.toHomotopyEquiv.simplyConnectedSpace

/-- The rotation covering has simply connected covering space. -/
theorem su2ToSO3_universalCover :
    Function.Surjective su2ToSO3 ∧ IsCoveringMap su2ToSO3 ∧
      SimplyConnectedSpace (SUN 2) :=
  ⟨su2ToSO3_surjective, su2ToSO3_isCoveringMap, sun2_simplyConnected⟩

/-- Each fibre consists of exactly the two distinct central translates. -/
theorem su2ToSO3_fiber (v : SUN 2) :
    su2ToSO3 ⁻¹' {su2ToSO3 v} = {v, su2NegOne * v} := by
  ext u
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · intro hu
    have hk : su2ToSO3 (u * v⁻¹) = 1 := by rw [map_mul, map_inv, hu, mul_inv_cancel]
    rcases (su2ToSO3_eq_one_iff _).mp hk with hk | hk
    · left
      calc u = (u * v⁻¹) * v := by group
           _ = v := by rw [hk, one_mul]
    · right
      calc u = (u * v⁻¹) * v := by group
           _ = su2NegOne * v := by rw [hk]
  · rintro (rfl | rfl)
    · rfl
    · rw [map_mul, (su2ToSO3_eq_one_iff _).2 (Or.inr rfl), one_mul]

theorem su2ToSO3_fiber_distinct (v : SUN 2) : v ≠ su2NegOne * v := by
  intro h
  apply su2NegOne_ne_one
  exact mul_right_cancel (show su2NegOne * v = 1 * v by rw [← h, one_mul])

theorem so3_connected : ConnectedSpace SO3 := by
  let := sun2_pathConnected
  let := su2ToSO3_surjective.pathConnectedSpace continuous_su2ToSO3
  infer_instance


theorem so3_noncommutative : ∃ g h : SO3, g * h ≠ h * g := by
  let rx : SO3 := su2ToSO3 (qToSU2 (mk4 0 1 0 0) (norm_mk4_one (by norm_num)))
  let c3 : SO3 := su2ToSO3 (qToSU2 (mk4 (1 / 2) (1 / 2) (1 / 2) (1 / 2))
    (norm_mk4_one (by norm_num)))
  refine ⟨rx, c3, fun heq => ?_⟩
  have hrx_q : qOfSU2 (qToSU2 (mk4 0 1 0 0) (norm_mk4_one (by norm_num))) = mk4 0 1 0 0 :=
    qOfSU2_qToSU2 _ _
  have hc3_q : qOfSU2 (qToSU2 (mk4 (1 / 2) (1 / 2) (1 / 2) (1 / 2))
    (norm_mk4_one (by norm_num))) = mk4 (1 / 2) (1 / 2) (1 / 2) (1 / 2) := qOfSU2_qToSU2 _ _
  have h10 := congr_fun (congr_fun (congrArg Subtype.val heq) 1) 0
  simp only [Submonoid.coe_mul, rx, c3, su2ToSO3, MonoidHom.coe_mk, OneHom.coe_mk,
    hrx_q, hc3_q, rotMatOfQuat, mk4_0, mk4_1, mk4_2, mk4_3, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h10
  linarith

/-- SO(3) is an abstract simple group: every normal subgroup, with no
closedness assumption, is trivial or the whole group. -/
theorem so3_normal_eq_bot_or_top (H : Subgroup SO3) (hNorm : H.Normal) :
    H = ⊥ ∨ H = ⊤ := by
  let H' : Subgroup (SUN 2) := H.comap su2ToSO3
  have hNorm' : H'.Normal :=
    ⟨fun u hu g => by
      simp only [H', Subgroup.mem_comap, map_mul, map_inv] at hu ⊢
      exact hNorm.conj_mem _ hu (su2ToSO3 g)⟩
  rcases sun2_normal_eq_top_or_subset H' hNorm' with hTop | hSmall
  · right
    ext M
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨u, rfl⟩ := su2ToSO3_surjective M
    have hu : u ∈ H' := by rw [hTop]; trivial
    exact hu
  · left
    rw [eq_bot_iff]
    intro M hM
    obtain ⟨u, rfl⟩ := su2ToSO3_surjective M
    have hu : u ∈ H' := hM
    have hu' := hSmall hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu'
    rw [Subgroup.mem_bot]
    exact (su2ToSO3_eq_one_iff u).2 (hu'.elim Or.inr Or.inl)

theorem center_so3_eq_bot : Subgroup.center SO3 = ⊥ := by
  rcases so3_normal_eq_bot_or_top (Subgroup.center SO3) inferInstance with h | h
  · exact h
  · obtain ⟨g, k, hne⟩ := so3_noncommutative
    have hk : k ∈ Subgroup.center SO3 := by rw [h]; trivial
    exact False.elim (hne ((Subgroup.mem_center_iff.mp hk) g))


/-- The native Mathlib simple-group predicate on SO(3). -/
theorem so3_isSimpleGroup : IsSimpleGroup SO3 := by
  obtain ⟨a, b, hn⟩ := so3_noncommutative
  have hne : a ≠ 1 := by
    intro h
    apply hn
    simp [h]
  let : Nontrivial SO3 := ⟨a, 1, hne⟩
  exact ⟨fun H => so3_normal_eq_bot_or_top H inferInstance⟩

/-- The kernel of the rotation covering is precisely the centre of SU(2). -/
theorem center_sun2_eq_ker : Subgroup.center (SUN 2) = su2ToSO3.ker := by
  apply le_antisymm
  · intro u hu
    have hc : su2ToSO3 u ∈ Subgroup.center SO3 := by
      rw [Subgroup.mem_center_iff]
      intro M
      obtain ⟨v, rfl⟩ := su2ToSO3_surjective M
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hu v]
    rw [center_so3_eq_bot] at hc
    exact Subgroup.mem_bot.mp hc
  · intro u hu
    change su2ToSO3 u = 1 at hu
    rcases (su2ToSO3_eq_one_iff u).mp hu with rfl | rfl
    · exact (Subgroup.center _).one_mem
    · rw [Subgroup.mem_center_iff]
      intro g
      apply Subtype.ext
      change g.1 * (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * g.1
      simp

end TruthMines.Core.Geometry.QuaternionRotation
end
