/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.Witness
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Polymorphic All-Simple-`G` Bridges and Centerless `SO(3)` Witnesses for `YangMills4DMassGap`

Machine-checked witnesses and polymorphic gauge-theory bridges accompanying
`TruthMines.Results.YangMills4DMassGap.Statement`:
1. **Centerless Adjoint Compact Simple Gauge Group `SO3` (`Z(SO(3)) = {1}`)**:
   * `SO3`, `so3UnitaryInclusion`, `su2ToSO3`, `su2ToSO3_surjective`, `su2ToSO3_eq_one_iff`:
     compact topological group instances on `SO(3)` and the exact double-cover epimorphism
     `SU(2) ↠ SO(3)` with kernel `{1, -1}`.
   * `center_so3_eq_bot`, `so3_normal_closed_eq_bot_or_top`, `isCompactSimpleGaugeGroup_so3`:
     formal proof that `SO(3)` satisfies `IsCompactSimpleGaugeGroup SO3` while having strictly
     trivial group center `Subgroup.center SO3 = ⊥` (so center-twisted partition functions do not
     exist on `wilsonActionG` for general compact simple `G`) and no nontrivial proper closed
     normal subgroups at all.
   * `isOneLoopSlopeG_so3`: exact universal 1-loop asymptotic-freedom slope
     `IsOneLoopSlopeG so3UnitaryInclusion (11 / (8 * Real.pi ^ 2))` (`d = 3`, `C₂(𝔰𝔬(3)) / T(ρ₃) = 1`).
2. **Universal Polymorphic All-`(G, ρ)` Non-Abelian Lie-Corner Curvature Observable**:
   * `lieCornerRaw`, `magneticLieCornerObs`: gauge-invariant finite-stencil `0⁺⁺` 3-plaquette
     commutator-corner trace `Re Tr(ρ(U_{μν}(0) U_{νκ}(0) U_{κμ}(0)) - ρ(U_{κμ}(0) U_{νκ}(0) U_{μν}(0)))`.
   * `lieCornerRaw_gaugeTransformZ4`, `gaugeInvariant_magneticLieCornerObs`,
     `dependsOn_magneticLieCornerObs`: exact `ℤ⁴` gauge invariance and 9-link finite support for
     arbitrary `(G, ρ)`.
   * `magneticLieCornerObs_reflection`, `hasReflectedDoubleOffDiagLimit_magneticLieCornerUnit`:
     exact site-hyperplane time-reflection invariance `Θ₀`-even (`O(reflection u) = O(u)`) with
     zero 1-step lattice shift defect, giving unconditional `HasReflectedDoubleOffDiagLimit`.
   * `lieCornerRaw_eq_zero_of_comm`, `exists_magneticLieCornerObs_sun2_eq_neg_four`,
     `exists_magneticLieCornerObs_so3_eq_neg_two`: vanishes identically on every commutative
     gauge group `[U(1)]^r`, yet takes nonzero values `-4` on `SUN 2` and `-2` on centerless
     real-orthogonal `SO3` (where every imaginary trace vanishes identically).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DMassGap

open Filter Set MeasureTheory TruthMines.Core.Geometry.QuaternionRotation
open TruthMines.Core.MeasureTheory.GaugeTheory TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped BigOperators Matrix Topology NNReal ENNReal

/-! ## 1. Compact Centerless Simple Gauge Group `SO(3)` & Unitary Inclusion `SO(3) ↪ U(3)` -/

/-- The 3D special orthogonal group `SO(3)` realized as `Matrix.specialUnitaryGroup (Fin 3) ℝ`. -/
abbrev SO3 := Matrix.specialUnitaryGroup (Fin 3) ℝ

private lemma so3_entry_abs_le_one (A : SO3) (i j : Fin 3) : |A.1 i j| ≤ 1 := by
  have hu := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.mem_specialUnitaryGroup_iff.mp A.2).1) j) j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, star_trivial,
    Matrix.one_apply_eq] at hu
  have hsq : (A.1 i j) ^ 2 ≤ 1 := by
    fin_cases i
    · change (A.1 0 j) ^ 2 ≤ 1; nlinarith [sq_nonneg (A.1 1 j), sq_nonneg (A.1 2 j)]
    · change (A.1 1 j) ^ 2 ≤ 1; nlinarith [sq_nonneg (A.1 0 j), sq_nonneg (A.1 2 j)]
    · change (A.1 2 j) ^ 2 ≤ 1; nlinarith [sq_nonneg (A.1 0 j), sq_nonneg (A.1 1 j)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

instance instCompactSpaceSO3 : CompactSpace SO3 := by
  have hclosed : IsClosed (Matrix.specialUnitaryGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
    have heq : (Matrix.specialUnitaryGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
        (Matrix.unitaryGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) ∩ Matrix.det ⁻¹' {1} := by
      ext A
      simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, Matrix.mem_specialUnitaryGroup_iff]
    rw [heq]
    exact isClosed_unitary.inter (isClosed_singleton.preimage continuous_id.matrix_det)
  let box : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℝ) 1
  have hsub : (Matrix.specialUnitaryGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) ⊆ box := by
    intro A hA i _ j _
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact so3_entry_abs_le_one ⟨A, hA⟩ i j
  exact isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hclosed hsub)

instance instIsTopologicalGroupSO3 : IsTopologicalGroup SO3 where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

noncomputable instance instMeasurableSpaceSO3 : MeasurableSpace SO3 := borel SO3
instance instBorelSpaceSO3 : BorelSpace SO3 := ⟨rfl⟩

instance instSecondCountableMatrixReal3 :
    SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) := by
  change SecondCountableTopology (Fin 3 → Fin 3 → ℝ)
  infer_instance

instance instSecondCountableSO3 : SecondCountableTopology SO3 :=
  TopologicalSpace.Subtype.secondCountableTopology _

/-- Canonical faithful real-orthogonal unitary representation `SO(3) →* U(3)`. -/
noncomputable def so3UnitaryInclusion : SO3 →* Matrix.unitaryGroup (Fin 3) ℂ where
  toFun A := ⟨A.1.map Complex.ofReal, by
    have hu := (Matrix.mem_specialUnitaryGroup_iff.mp A.2).1
    have h1 := Matrix.mem_unitaryGroup_iff'.mp hu
    have h2 := Matrix.mem_unitaryGroup_iff.mp hu
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have hij := congr_fun (congr_fun h2 i) j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply, Matrix.star_apply,
      Complex.star_def, Complex.conj_ofReal, Matrix.one_apply, star_trivial] at hij ⊢
    split_ifs at hij ⊢ <;> exact_mod_cast hij⟩
  map_one' := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    apply Subtype.ext
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem continuous_so3UnitaryInclusion : Continuous so3UnitaryInclusion := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j => ?_)
  dsimp [so3UnitaryInclusion]
  exact Complex.continuous_ofReal.comp (continuous_subtype_val.matrix_elem i j)

theorem injective_so3UnitaryInclusion : Function.Injective so3UnitaryInclusion := by
  intro A B h
  apply Subtype.ext
  ext i j
  have hij := congr_fun (congr_fun (congrArg Subtype.val h) i) j
  simpa [so3UnitaryInclusion] using congrArg Complex.re hij

/-! ## 2. Double-Cover Epimorphism `SU(2) ↠ SO(3)`, Trivial Center & `IsOneLoopSlopeG` -/

private noncomputable def qToMat2 (q : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q 0 : ℂ) - Complex.I * (q 3 : ℂ), -(q 2 : ℂ) - Complex.I * (q 1 : ℂ);
    (q 2 : ℂ) - Complex.I * (q 1 : ℂ), (q 0 : ℂ) + Complex.I * (q 3 : ℂ)]

noncomputable def qOfSU2' (u : SUN 2) : EuclideanSpace ℝ (Fin 4) :=
  mk4 (u.1 0 0).re (-(u.1 0 1).im) (-(u.1 0 1).re) (-(u.1 0 0).im)

private lemma norm_mk4_one' {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    ‖mk4 a b c d‖ = 1 := by
  have h2 : ‖mk4 a b c d‖ ^ 2 = 1 := by rw [norm_sq_eq_four]; simpa using h
  nlinarith [norm_nonneg (mk4 a b c d)]

private lemma qToMat2_mem_sun2 {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1) :
    qToMat2 q ∈ SUN 2 := by
  have hsq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by rw [← norm_sq_eq_four, hq, one_pow]
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, by
    rw [Matrix.det_fin_two]
    simp only [qToMat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply Complex.ext <;> simp <;> nlinarith⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qToMat2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> nlinarith

private noncomputable def qToSU2' (q : EuclideanSpace ℝ (Fin 4)) (hq : ‖q‖ = 1) : SUN 2 :=
  ⟨qToMat2 q, qToMat2_mem_sun2 hq⟩

private lemma qToMat2_qOfSU2' (u : SUN 2) : qToMat2 (qOfSU2' u) = u.1 := by
  rcases su2_entries_conj u with ⟨h11, h10⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qToMat2, qOfSU2', h11, h10] <;> apply Complex.ext <;> simp

lemma norm_qOfSU2' (u : SUN 2) : ‖qOfSU2' u‖ = 1 := by
  have hd := congrArg Complex.re ((congrArg Matrix.det (qToMat2_qOfSU2' u)).trans
    (Matrix.mem_specialUnitaryGroup_iff.mp u.2).2)
  have hsq : ‖qOfSU2' u‖ ^ 2 = 1 := by
    rw [norm_sq_eq_four]
    simp only [qToMat2, qOfSU2', Matrix.det_fin_two, mk4_0, mk4_1, mk4_2, mk4_3,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hd ⊢
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re] at hd
    nlinarith
  nlinarith [norm_nonneg (qOfSU2' u)]

private lemma qOfSU2'_qToSU2' (q : EuclideanSpace ℝ (Fin 4)) (hq : ‖q‖ = 1) :
    qOfSU2' (qToSU2' q hq) = q := by
  refine eq_of_coords4 ?_ ?_ ?_ ?_ <;> simp [qOfSU2', qToSU2', qToMat2]

private lemma qOfSU2'_mul (u w : SUN 2) : qOfSU2' (u * w) = qmul (qOfSU2' u) (qOfSU2' w) := by
  have hmul : qToMat2 (qmul (qOfSU2' u) (qOfSU2' w)) = (u * w).1 := by
    change qToMat2 (qmul (qOfSU2' u) (qOfSU2' w)) = u.1 * w.1
    rw [← qToMat2_qOfSU2' u, ← qToMat2_qOfSU2' w]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qToMat2, qmul, Matrix.mul_apply, Fin.sum_univ_two] <;>
      apply Complex.ext <;> simp <;> ring
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ =>
    mk4 (M 0 0).re (-(M 0 1).im) (-(M 0 1).re) (-(M 0 0).im)) hmul
  change mk4 _ _ _ _ = qOfSU2' (u * w) at h1
  rw [← h1]
  refine eq_of_coords4 ?_ ?_ ?_ ?_ <;> simp [qToMat2]

/-- Algebraic `3 × 3` rotation matrix of a quaternion `q ∈ ℝ⁴` (orthogonal when `‖q‖ = 1`). -/
noncomputable def rotMatOfQuat (q : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 - q 0 * q 3), 2 * (q 1 * q 3 + q 0 * q 2);
    2 * (q 1 * q 2 + q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2, 2 * (q 2 * q 3 - q 0 * q 1);
    2 * (q 1 * q 3 - q 0 * q 2), 2 * (q 2 * q 3 + q 0 * q 1), q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]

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

/-- Canonical double-cover Lie group homomorphism `SU(2) →* SO(3)`. -/
noncomputable def su2ToSO3 : SUN 2 →* SO3 where
  toFun u := ⟨rotMatOfQuat (qOfSU2' u), rotMatOfQuat_mem_so3 (norm_qOfSU2' u)⟩
  map_one' := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotMatOfQuat, qOfSU2']
  map_mul' u w := by
    apply Subtype.ext
    change rotMatOfQuat (qOfSU2' (u * w)) = rotMatOfQuat (qOfSU2' u) * rotMatOfQuat (qOfSU2' w)
    rw [qOfSU2'_mul, rotMatOfQuat_mul]

theorem continuous_su2ToSO3 : Continuous su2ToSO3 := by
  have hc0 : Continuous (fun u : SUN 2 => (u.1 0 0).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 0)
  have hc1 : Continuous (fun u : SUN 2 => -(u.1 0 1).im) :=
    (Complex.continuous_im.comp (continuous_subtype_val.matrix_elem 0 1)).neg
  have hc2 : Continuous (fun u : SUN 2 => -(u.1 0 1).re) :=
    (Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 1)).neg
  have hc3 : Continuous (fun u : SUN 2 => -(u.1 0 0).im) :=
    (Complex.continuous_im.comp (continuous_subtype_val.matrix_elem 0 0)).neg
  refine continuous_induced_rng.mpr (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;>
    dsimp only [su2ToSO3, MonoidHom.coe_mk, OneHom.coe_mk, rotMatOfQuat, qOfSU2',
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    simp only [mk4_0, mk4_1, mk4_2, mk4_3] <;>
    fun_prop

theorem su2ToSO3_eq_one_iff (u : SUN 2) :
    su2ToSO3 u = 1 ↔ u = 1 ∨ u = su2NegOne := by
  constructor
  · intro h
    set q := qOfSU2' u
    have hsq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by
      rw [← norm_sq_eq_four, norm_qOfSU2' u, one_pow]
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
      rw [← qToMat2_qOfSU2' u, show qOfSU2' u = mk4 1 0 0 0 from eq_of_coords4 hc1 hq1 hq2 hq3]
      ext i j; fin_cases i <;> fin_cases j <;> simp [qToMat2]
    · right
      apply Subtype.ext
      rw [← qToMat2_qOfSU2' u, show qOfSU2' u = mk4 (-1) 0 0 0 from eq_of_coords4 hcm1 hq1 hq2 hq3]
      ext i j; fin_cases i <;> fin_cases j <;> simp [qToMat2, su2NegOne]
  · rintro (rfl | rfl)
    · exact su2ToSO3.map_one
    · apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [su2ToSO3, rotMatOfQuat, qOfSU2', su2NegOne]

private lemma so3_inv_val (A : SO3) : (A⁻¹ : SO3).1 = star A.1 := rfl

private lemma su2ToSO3_qToSU2' (q : EuclideanSpace ℝ (Fin 4)) (hq : ‖q‖ = 1) :
    (su2ToSO3 (qToSU2' q hq)).1 = rotMatOfQuat q := by
  change rotMatOfQuat (qOfSU2' (qToSU2' q hq)) = rotMatOfQuat q
  rw [qOfSU2'_qToSU2']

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
  have hqz_norm : ‖mk4 c₀ 0 0 s₀‖ = 1 := norm_mk4_one' (by linarith)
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
  refine ⟨qToSU2' (mk4 c₀ 0 0 s₀) hqz_norm, Subtype.ext ?_⟩
  rw [su2ToSO3_qToSU2']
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
  obtain ⟨u_p, hup_def⟩ : ∃ u_p : SUN 2, u_p = qToSU2' p hp := ⟨qToSU2' p hp, rfl⟩
  obtain ⟨P, hP_def⟩ : ∃ P : SO3, P = su2ToSO3 u_p := ⟨su2ToSO3 u_p, rfl⟩
  have hP_col2 : P.1 0 2 = M.1 0 2 ∧ P.1 1 2 = M.1 1 2 ∧ P.1 2 2 = M.1 2 2 := by
    have h0 := congrArg (· 0) hpe3
    have h1 := congrArg (· 1) hpe3
    have h2 := congrArg (· 2) hpe3
    simp only [quatRotMap, e3, hp2, div_one, v, mk3_0, mk3_1, mk3_2] at h0 h1 h2
    have hPmat : P.1 = rotMatOfQuat p := by rw [hP_def, hup_def, su2ToSO3_qToSU2']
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

/-- `SO(3)` has strictly trivial group center `Z(SO(3)) = {1}` (no nontrivial center twists). -/
theorem center_so3_eq_bot : Subgroup.center SO3 = ⊥ := by
  rw [eq_bot_iff]
  intro M hM
  rw [Subgroup.mem_center_iff] at hM
  let rx : SO3 := su2ToSO3 (qToSU2' (mk4 0 1 0 0) (norm_mk4_one' (by norm_num)))
  let ry : SO3 := su2ToSO3 (qToSU2' (mk4 0 0 1 0) (norm_mk4_one' (by norm_num)))
  have hx := congrArg Subtype.val (hM rx)
  have hy := congrArg Subtype.val (hM ry)
  have hrx_q : qOfSU2' (qToSU2' (mk4 0 1 0 0) (norm_mk4_one' (by norm_num))) = mk4 0 1 0 0 :=
    qOfSU2'_qToSU2' _ _
  have hry_q : qOfSU2' (qToSU2' (mk4 0 0 1 0) (norm_mk4_one' (by norm_num))) = mk4 0 0 1 0 :=
    qOfSU2'_qToSU2' _ _
  have hx01 := congr_fun (congr_fun hx 0) 1
  have hx02 := congr_fun (congr_fun hx 0) 2
  have hx10 := congr_fun (congr_fun hx 1) 0
  have hx20 := congr_fun (congr_fun hx 2) 0
  have hy01 := congr_fun (congr_fun hy 0) 1
  have hy10 := congr_fun (congr_fun hy 1) 0
  have hy12 := congr_fun (congr_fun hy 1) 2
  have hy21 := congr_fun (congr_fun hy 2) 1
  simp only [Submonoid.coe_mul, rx, ry, su2ToSO3, MonoidHom.coe_mk, OneHom.coe_mk,
    hrx_q, hry_q, rotMatOfQuat, mk4_0, mk4_1, mk4_2, mk4_3, Matrix.mul_apply,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hx01 hx02 hx10 hx20 hy01 hy10 hy12 hy21
  have h01 : M.1 0 1 = 0 := by linarith
  have h02 : M.1 0 2 = 0 := by linarith
  have h10 : M.1 1 0 = 0 := by linarith
  have h20 : M.1 2 0 = 0 := by linarith
  have h12 : M.1 1 2 = 0 := by linarith
  have h21 : M.1 2 1 = 0 := by linarith
  let c3 : SO3 := su2ToSO3 (qToSU2' (mk4 (1 / 2) (1 / 2) (1 / 2) (1 / 2))
    (norm_mk4_one' (by norm_num)))
  have hc3_q : qOfSU2' (qToSU2' (mk4 (1 / 2) (1 / 2) (1 / 2) (1 / 2))
    (norm_mk4_one' (by norm_num))) = mk4 (1 / 2) (1 / 2) (1 / 2) (1 / 2) := qOfSU2'_qToSU2' _ _
  have hc := congrArg Subtype.val (hM c3)
  have hc10 := congr_fun (congr_fun hc 1) 0
  have hc21 := congr_fun (congr_fun hc 2) 1
  simp only [Submonoid.coe_mul, c3, su2ToSO3, MonoidHom.coe_mk, OneHom.coe_mk, hc3_q,
    rotMatOfQuat, mk4_0, mk4_1, mk4_2, mk4_3, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, h01, h10, h20, h12, h21] at hc10 hc21
  have hd01 : M.1 0 0 = M.1 1 1 := by linarith
  have hd12 : M.1 1 1 = M.1 2 2 := by linarith
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp M.2).2
  rw [Matrix.det_fin_three] at hdet
  simp only [h01, h02, h10, h20, h12, h21, ← hd01, ← hd12] at hdet
  have hd0 : M.1 0 0 = 1 := by
    nlinarith [hdet, sq_nonneg (M.1 0 0 + 1 / 2)]
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hd0, ← hd01, ← hd12, h01, h02, h10, h20, h12, h21]

/-- Positive satisfiability witness for a centerless compact simple gauge group: `SO(3)` satisfies
`IsCompactSimpleGaugeGroup SO3` (with `Subgroup.center SO3 = ⊥`). -/
theorem isCompactSimpleGaugeGroup_so3 : IsCompactSimpleGaugeGroup SO3 := by
  rcases isCompactSimpleGaugeGroup_sun2 with ⟨hConn2, _, hSimp2, _⟩
  have hConn3 : ConnectedSpace SO3 := by
    let _ := hConn2
    have himg : su2ToSO3 '' (Set.univ : Set (SUN 2)) = Set.univ := by
      rw [Set.image_univ, Set.range_eq_univ]
      exact su2ToSO3_surjective
    have hU : IsConnected (Set.univ : Set SO3) := by
      rw [← himg]
      exact isConnected_univ.image su2ToSO3 continuous_su2ToSO3.continuousOn
    exact { isPreconnected_univ := hU.isPreconnected, toNonempty := ⟨1⟩ }
  have hNonComm3 : ∃ g h : SO3, g * h ≠ h * g := by
    let rx : SO3 := su2ToSO3 (qToSU2' (mk4 0 1 0 0) (norm_mk4_one' (by norm_num)))
    let c3 : SO3 := su2ToSO3 (qToSU2' (mk4 (1 / 2) (1 / 2) (1 / 2) (1 / 2))
      (norm_mk4_one' (by norm_num)))
    refine ⟨rx, c3, fun heq => ?_⟩
    have hrx_q : qOfSU2' (qToSU2' (mk4 0 1 0 0) (norm_mk4_one' (by norm_num))) = mk4 0 1 0 0 :=
      qOfSU2'_qToSU2' _ _
    have hc3_q : qOfSU2' (qToSU2' (mk4 (1 / 2) (1 / 2) (1 / 2) (1 / 2))
      (norm_mk4_one' (by norm_num))) = mk4 (1 / 2) (1 / 2) (1 / 2) (1 / 2) := qOfSU2'_qToSU2' _ _
    have h10 := congr_fun (congr_fun (congrArg Subtype.val heq) 1) 0
    simp only [Submonoid.coe_mul, rx, c3, su2ToSO3, MonoidHom.coe_mk, OneHom.coe_mk,
      hrx_q, hc3_q, rotMatOfQuat, mk4_0, mk4_1, mk4_2, mk4_3, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h10
    linarith
  refine ⟨hConn3, hNonComm3, fun H hNorm hClosed => ?_, 3, by decide, so3UnitaryInclusion,
    continuous_so3UnitaryInclusion, injective_so3UnitaryInclusion⟩
  let H' : Subgroup (SUN 2) := H.comap su2ToSO3
  have hNorm' : H'.Normal :=
    ⟨fun u hu g => by
      simp only [H', Subgroup.mem_comap, map_mul, map_inv] at hu ⊢
      exact hNorm.conj_mem _ hu (su2ToSO3 g)⟩
  have hClosed' : IsClosed (H' : Set (SUN 2)) := hClosed.preimage continuous_su2ToSO3
  rcases hSimp2 H' hNorm' hClosed' with hTop | hFin
  · left
    ext M
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨u, rfl⟩ := su2ToSO3_surjective M
    have hu : u ∈ H' := by rw [hTop]; trivial
    exact hu
  · right
    refine (hFin.image su2ToSO3).subset (fun M hM => ?_)
    obtain ⟨u, rfl⟩ := su2ToSO3_surjective M
    exact ⟨u, hM, rfl⟩

/-- Every finite normal subgroup of a connected `T2` topological group is contained in `Subgroup.center G`. -/
theorem finite_normal_le_center_of_connected {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] [T2Space G] (H : Subgroup G) (hNorm : H.Normal)
    (hFin : (H : Set G).Finite) : H ≤ Subgroup.center G := by
  intro h hh
  rw [Subgroup.mem_center_iff]
  let φ : G → G := fun g => g * h * g⁻¹
  have hφ_cont : Continuous φ := (continuous_id.mul continuous_const).mul continuous_inv
  let S₁ : Set G := φ ⁻¹' {h}
  let S₂ : Set G := φ ⁻¹' ((H : Set G) \ {h})
  have hClosed₁ : IsClosed S₁ := isClosed_singleton.preimage hφ_cont
  have hClosed₂ : IsClosed S₂ := (hFin.sdiff.isClosed).preimage hφ_cont
  have hOpen₁ : IsOpen S₁ := by
    rw [← isClosed_compl_iff]
    have hcompl : S₁ᶜ = S₂ := by
      ext g
      simp only [Set.mem_compl_iff, S₁, S₂, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff]
      exact ⟨fun hne => ⟨hNorm.conj_mem h hh g, hne⟩, fun hmem => hmem.2⟩
    rwa [hcompl]
  have h1 : (1 : G) ∈ S₁ := by simp [S₁, φ]
  have huniv : S₁ = Set.univ :=
    (isClopen_iff.mp ⟨hClosed₁, hOpen₁⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨1, h1⟩)
  intro g
  have hg : g⁻¹ ∈ S₁ := by rw [huniv]; trivial
  have hconj : g⁻¹ * h * (g⁻¹)⁻¹ = h := hg
  calc g * h = g * (g⁻¹ * h * g) := by simpa using congrArg (g * ·) hconj.symm
    _ = h * g := by group

/-- `SO(3)` has no nontrivial proper closed normal subgroups at all (not even finite ones). -/
theorem so3_normal_closed_eq_bot_or_top (H : Subgroup SO3) (hNorm : H.Normal)
    (hClosed : IsClosed (H : Set SO3)) : H = ⊥ ∨ H = ⊤ := by
  rcases isCompactSimpleGaugeGroup_so3 with ⟨hConn3, _, hSimp3, _⟩
  let _ := hConn3
  rcases hSimp3 H hNorm hClosed with hTop | hFin
  · exact Or.inr hTop
  · left
    rw [eq_bot_iff, ← center_so3_eq_bot]
    exact finite_normal_le_center_of_connected H hNorm hFin

private noncomputable def so3LieLinear : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun v := !![0, -(v 2 : ℂ), (v 1 : ℂ);
    (v 2 : ℂ), 0, -(v 0 : ℂ);
    -(v 1 : ℂ), (v 0 : ℂ), 0]
  map_add' v w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' r v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]

private lemma so3LieLinear_injective : Function.Injective so3LieLinear := by
  intro v w h
  have h21 := congrArg Complex.re (congr_fun (congr_fun h 2) 1)
  have h02 := congrArg Complex.re (congr_fun (congr_fun h 0) 2)
  have h10 := congrArg Complex.re (congr_fun (congr_fun h 1) 0)
  simp only [so3LieLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Complex.ofReal_re] at h21 h02 h10
  funext k; fin_cases k
  · exact h21
  · exact h02
  · exact h10

private def so3Cross (v w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

private lemma so3LieLinear_comm (v w : Fin 3 → ℝ) :
    so3LieLinear v * so3LieLinear w - so3LieLinear w * so3LieLinear v =
      so3LieLinear (so3Cross v w) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [so3LieLinear, so3Cross] <;>
    apply Complex.ext <;> simp <;> ring

/-- Exact universal 1-loop asymptotic-freedom slope `11 / (8 π²)` for centerless `SO(3)` in its
canonical `3 × 3` unitary representation (`d = 3`, `C₂(𝔰𝔬(3)) / T(ρ₃) = 1`). -/
theorem isOneLoopSlopeG_so3 :
    IsOneLoopSlopeG so3UnitaryInclusion (11 / (8 * Real.pi ^ 2)) := by
  let 𝔤 : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ) := LinearMap.range so3LieLinear
  have hLie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤 := by
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    exact ⟨so3Cross v w, (so3LieLinear_comm v w).symm⟩
  refine ⟨𝔤, hLie, ?_, ?_, ?_⟩
  · intro X
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v = 0
      · subst hv
        refine ⟨fun _ => 1, continuous_const, rfl, fun i j => ?_⟩
        rw [map_zero]
        simpa [so3UnitaryInclusion] using
          hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)
      · have hsq_pos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
          by_contra hle; push Not at hle
          have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
          have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
          have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
          apply hv; funext k; fin_cases k
          · exact hv0
          · exact hv1
          · exact hv2
        set r := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
        have hr_sq : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := Real.sq_sqrt hsq_pos.le
        let q_t (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
          mk4 (Real.cos ((r / 2) * t)) (Real.sin ((r / 2) * t) * (v 0 / r))
            (Real.sin ((r / 2) * t) * (v 1 / r)) (Real.sin ((r / 2) * t) * (v 2 / r))
        have hunit (t : ℝ) : ‖q_t t‖ = 1 := by
          refine norm_mk4_one' ?_
          have hdiv : (v 0 / r) ^ 2 + (v 1 / r) ^ 2 + (v 2 / r) ^ 2 = 1 := by
            rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, ← hr_sq,
              div_self (pow_ne_zero 2 hr_pos.ne')]
          linear_combination Real.cos_sq_add_sin_sq ((r / 2) * t) +
            Real.sin ((r / 2) * t) ^ 2 * hdiv
        let γ : ℝ → SO3 := fun t => ⟨rotMatOfQuat (q_t t), rotMatOfQuat_mem_so3 (hunit t)⟩
        have hγ_cont : Continuous γ :=
          continuous_induced_rng.mpr (continuous_matrix fun i j => by
            fin_cases i <;> fin_cases j <;> dsimp [γ, rotMatOfQuat, q_t] <;> fun_prop)
        have hγ0 : γ 0 = 1 := by
          apply Subtype.ext
          ext i j; fin_cases i <;> fin_cases j <;> simp [γ, rotMatOfQuat, q_t]
        have hlin : HasDerivAt (fun t : ℝ => (r / 2) * t) (r / 2) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (r / 2)
        have hdc : HasDerivAt (fun t : ℝ => Real.cos ((r / 2) * t)) 0 0 := by
          have h1 : HasDerivAt (fun t : ℝ => Real.cos ((r / 2) * t))
              (-Real.sin ((r / 2) * 0) * (r / 2)) 0 :=
            HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_cos ((r / 2) * 0)) hlin
          simpa using h1
        have hds (k : Fin 3) :
            HasDerivAt (fun t : ℝ => Real.sin ((r / 2) * t) * (v k / r)) (v k / 2) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => Real.sin ((r / 2) * t) * (v k / r))
              ((Real.cos ((r / 2) * 0) * (r / 2)) * (v k / r)) 0 :=
            (HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_sin ((r / 2) * 0)) hlin).mul_const (v k / r)
          have hval : (Real.cos ((r / 2) * 0) * (r / 2)) * (v k / r) = v k / 2 := by
            simp only [mul_zero, Real.cos_zero, one_mul]
            field_simp [hr_pos.ne']
          rwa [hval] at h1
        refine ⟨γ, hγ_cont, hγ0, fun i j => ?_⟩
        fin_cases i <;> fin_cases j
        · have hdR := ((hdc.mul hdc).add ((hds 0).mul (hds 0))).sub ((hds 1).mul (hds 1)) |>.sub
            ((hds 2).mul (hds 2))
          have hR := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdR
          convert hR using 1
          · funext t; simp [so3UnitaryInclusion, γ, rotMatOfQuat, q_t, sq]
          · simp [so3LieLinear]
        · have hdR := (((hds 0).mul (hds 1)).sub (hdc.mul (hds 2))).const_mul 2
          have hR := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdR
          convert hR using 1
          · funext t; simp [so3UnitaryInclusion, γ, rotMatOfQuat, q_t]
          · simp [so3LieLinear]; ring
        · have hdR := (((hds 0).mul (hds 2)).add (hdc.mul (hds 1))).const_mul 2
          have hR := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdR
          convert hR using 1
          · funext t; simp [so3UnitaryInclusion, γ, rotMatOfQuat, q_t]
          · simp [so3LieLinear]; ring
        · have hdR := (((hds 0).mul (hds 1)).add (hdc.mul (hds 2))).const_mul 2
          have hR := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdR
          convert hR using 1
          · funext t; simp [so3UnitaryInclusion, γ, rotMatOfQuat, q_t]
          · simp [so3LieLinear]; ring
        · have hdR := ((hdc.mul hdc).sub ((hds 0).mul (hds 0))).add ((hds 1).mul (hds 1)) |>.sub
            ((hds 2).mul (hds 2))
          have hR := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdR
          convert hR using 1
          · funext t; simp [so3UnitaryInclusion, γ, rotMatOfQuat, q_t, sq]
          · simp [so3LieLinear]
        · have hdR := (((hds 1).mul (hds 2)).sub (hdc.mul (hds 0))).const_mul 2
          have hR := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdR
          convert hR using 1
          · funext t; simp [so3UnitaryInclusion, γ, rotMatOfQuat, q_t]
          · simp [so3LieLinear]; ring
        · have hdR := (((hds 0).mul (hds 2)).sub (hdc.mul (hds 1))).const_mul 2
          have hR := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdR
          convert hR using 1
          · funext t; simp [so3UnitaryInclusion, γ, rotMatOfQuat, q_t]
          · simp [so3LieLinear]; ring
        · have hdR := (((hds 1).mul (hds 2)).add (hdc.mul (hds 0))).const_mul 2
          have hR := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdR
          convert hR using 1
          · funext t; simp [so3UnitaryInclusion, γ, rotMatOfQuat, q_t]
          · simp [so3LieLinear]; ring
        · have hdR := ((hdc.mul hdc).sub ((hds 0).mul (hds 0))).sub ((hds 1).mul (hds 1)) |>.add
            ((hds 2).mul (hds 2))
          have hR := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdR
          convert hR using 1
          · funext t; simp [so3UnitaryInclusion, γ, rotMatOfQuat, q_t, sq]
          · simp [so3LieLinear]
    · rintro ⟨γ, _, hγ0, hd⟩
      let U (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := (so3UnitaryInclusion (γ t)).1
      have hd' (i j : Fin 3) : HasDerivAt (fun t : ℝ => U t i j) (X i j) 0 := hd i j
      have hd_star (i j : Fin 3) :
          HasDerivAt (fun t : ℝ => star (U t i j)) (star (X i j)) 0 :=
        Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd' i j)
      have him0 (i j : Fin 3) : (X i j).im = 0 := by
        have hreal_t : (fun t : ℝ => star (U t i j)) = fun t : ℝ => U t i j := by
          funext t; simp [U, so3UnitaryInclusion]
        have hst : star (X i j) = X i j := by
          have h1 := hd_star i j
          rw [hreal_t] at h1
          exact h1.unique (hd' i j)
        have hi := congrArg Complex.im hst
        simp at hi
        linarith
      have h0_mat : U 0 = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        dsimp [U]; rw [hγ0, so3UnitaryInclusion.map_one]; rfl
      have hskew (i j : Fin 3) : (X j i).re + (X i j).re = 0 := by
        have hunit_t (t : ℝ) :
            star (U t 0 i) * U t 0 j + star (U t 1 i) * U t 1 j + star (U t 2 i) * U t 2 j =
              (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
          have hu := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp
            (so3UnitaryInclusion (γ t)).2) i) j
          simpa [U, Matrix.mul_apply, Fin.sum_univ_three] using hu
        have hderiv1 := (((hd_star 0 i).mul (hd' 0 j)).add ((hd_star 1 i).mul (hd' 1 j))).add
          ((hd_star 2 i).mul (hd' 2 j))
        have hderiv0 : HasDerivAt
            (fun t : ℝ => star (U t 0 i) * U t 0 j + star (U t 1 i) * U t 1 j +
              star (U t 2 i) * U t 2 j) 0 0 := by
          simpa only [funext hunit_t] using
            hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)
        have heq := hderiv1.unique hderiv0
        rw [h0_mat] at heq
        have hre := congrArg Complex.re heq
        fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] at hre ⊢ <;> linarith
      refine ⟨![(X 2 1).re, (X 0 2).re, (X 1 0).re], ?_⟩
      have h00 : (X 0 0).re = 0 := by linarith [hskew 0 0]
      have h11 : (X 1 1).re = 0 := by linarith [hskew 1 1]
      have h22 : (X 2 2).re = 0 := by linarith [hskew 2 2]
      have h01 : (X 0 1).re = -(X 1 0).re := by linarith [hskew 0 1]
      have h20 : (X 2 0).re = -(X 0 2).re := by linarith [hskew 0 2]
      have h12 : (X 1 2).re = -(X 2 1).re := by linarith [hskew 1 2]
      ext i j; fin_cases i <;> fin_cases j <;>
        apply Complex.ext <;>
        simp [so3LieLinear, him0, h00, h11, h22, h01, h20, h12]
  · refine ⟨so3LieLinear ![0, 0, 1], ⟨![0, 0, 1], rfl⟩, fun h0 => ?_⟩
    have h10 := congrArg Complex.re (congr_fun (congr_fun h0 1) 0)
    simp [so3LieLinear] at h10
  · intro X
    obtain ⟨v, hv⟩ := X.2
    let e : (Fin 3 → ℝ) ≃ₗ[ℝ] 𝔤 := LinearEquiv.ofInjective so3LieLinear so3LieLinear_injective
    have he_apply (w : Fin 3 → ℝ) : (e w : Matrix (Fin 3) (Fin 3) ℂ) = so3LieLinear w := rfl
    have hX_eq : X = e v := Subtype.ext hv.symm
    let ad2 : 𝔤 →ₗ[ℝ] 𝔤 :=
      (lieAdjointSubmodule 𝔤 hLie X).comp (lieAdjointSubmodule 𝔤 hLie X)
    have hconj_apply (w : Fin 3 → ℝ) :
        (e.symm.toLinearMap ∘ₗ ad2 ∘ₗ e.toLinearMap) w = so3Cross v (so3Cross v w) := by
      apply e.injective
      apply Subtype.ext
      have hsymm : e ((e.symm.toLinearMap ∘ₗ ad2 ∘ₗ e.toLinearMap) w) = ad2 (e w) :=
        e.apply_symm_apply (ad2 (e w))
      rw [hsymm]
      change (ad2 (e w)).1 = so3LieLinear (so3Cross v (so3Cross v w))
      dsimp [ad2, lieAdjointSubmodule]
      rw [hX_eq, he_apply, he_apply, so3LieLinear_comm, so3LieLinear_comm]
    have htr_ad : LinearMap.trace ℝ 𝔤 ad2 = -2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
      have hc := LinearMap.trace_conj' ad2 e.symm
      change LinearMap.trace ℝ (Fin 3 → ℝ) (e.symm.toLinearMap ∘ₗ ad2 ∘ₗ e.toLinearMap) =
        LinearMap.trace ℝ 𝔤 ad2 at hc
      rw [← hc, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 3))]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
        Pi.basisFun_repr, hconj_apply, Fin.sum_univ_three]
      simp [so3Cross]
      ring
    have htr_mat : (X.1 * X.1).trace.re = -2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
      rw [← hv]
      simp [so3LieLinear, Matrix.trace, Fin.sum_univ_three]
      ring
    change -(LinearMap.trace ℝ 𝔤 ad2) =
      (24 * Real.pi ^ 2 / (11 * (3 : ℝ))) * (11 / (8 * Real.pi ^ 2)) * (-(X.1 * X.1).trace.re)
    rw [htr_ad, htr_mat]
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp [hpi]
    ring

/-! ## 3. Universal Polymorphic All-`(G, ρ)` Lie-Corner Non-Abelian Curvature Observable -/

/-- Polymorphic 3-plane commutator-corner trace at site `0`:
`Re Tr(ρ(U_{μν}(0) U_{νκ}(0) U_{κμ}(0)) - ρ(U_{κμ}(0) U_{νκ}(0) U_{μν}(0)))`.
Scales in the continuum as `-a⁶ T(ρ) f_{abc} F_{μν}^a F_{νκ}^b F_{κμ}^c + O(a⁸)` for every
compact simple Lie group `G` and every faithful unitary representation `ρ` (including real
orthogonal representations of centerless groups such as `SO(3), G₂, F₄, E₈`), while vanishing
identically on every commutative gauge group `[U(1)]^r`. -/
noncomputable def lieCornerRaw {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (μ ν κ : Fin 4) (u : LinkField G) : ℝ :=
  let U₁ := plaquetteHolonomyZ4 u 0 μ ν
  let U₂ := plaquetteHolonomyZ4 u 0 ν κ
  let U₃ := plaquetteHolonomyZ4 u 0 κ μ
  ((ρ (U₁ * U₂ * U₃)).1.trace).re - ((ρ (U₃ * U₂ * U₁)).1.trace).re

private lemma plaquetteHolonomyZ4_gaugeTransformZ4_zero {G : Type} [Group G]
    (μ ν : Fin 4) (g : SiteZ4 → G) (u : LinkField G) :
    plaquetteHolonomyZ4 (gaugeTransformZ4 g u) 0 μ ν =
      g 0 * plaquetteHolonomyZ4 u 0 μ ν * (g 0)⁻¹ := by
  have hcomm : shiftSiteZ4 (shiftSiteZ4 0 μ) ν = shiftSiteZ4 (shiftSiteZ4 0 ν) μ := by
    by_cases h : μ = ν
    · subst h; rfl
    · ext α
      by_cases hαμ : α = μ
      · subst hαμ; simp [shiftSiteZ4, Function.update_of_ne h]
      · by_cases hαν : α = ν
        · subst hαν; simp [shiftSiteZ4, Function.update_of_ne (Ne.symm h)]
        · simp [shiftSiteZ4, Function.update_of_ne hαμ, Function.update_of_ne hαν]
  unfold plaquetteHolonomyZ4 gaugeTransformZ4
  dsimp only
  rw [hcomm]; group

theorem lieCornerRaw_gaugeTransformZ4 {G : Type} [Group G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (μ ν κ : Fin 4) (g : SiteZ4 → G) (u : LinkField G) :
    lieCornerRaw ρ μ ν κ (gaugeTransformZ4 g u) = lieCornerRaw ρ μ ν κ u := by
  have hmul_inv (x : G) : (ρ x⁻¹).1 * (ρ x).1 = 1 := by
    have hx : ρ x⁻¹ * ρ x = 1 := by rw [← ρ.map_mul, inv_mul_cancel, ρ.map_one]
    exact congrArg Subtype.val hx
  have htr_conj (w : G) : ((ρ (g 0 * w * (g 0)⁻¹)).1.trace).re = ((ρ w).1.trace).re := by
    have hm : (ρ (g 0 * w * (g 0)⁻¹)).1 = (ρ (g 0)).1 * ((ρ w).1 * (ρ (g 0)⁻¹).1) := by
      simp [map_mul, Matrix.mul_assoc]
    rw [hm, Matrix.trace_mul_comm, Matrix.mul_assoc, hmul_inv (g 0), Matrix.mul_one]
  dsimp only [lieCornerRaw]
  rw [plaquetteHolonomyZ4_gaugeTransformZ4_zero, plaquetteHolonomyZ4_gaugeTransformZ4_zero,
    plaquetteHolonomyZ4_gaugeTransformZ4_zero]
  set U₁ := plaquetteHolonomyZ4 u 0 μ ν
  set U₂ := plaquetteHolonomyZ4 u 0 ν κ
  set U₃ := plaquetteHolonomyZ4 u 0 κ μ
  have hg1 : (g 0 * U₁ * (g 0)⁻¹) * (g 0 * U₂ * (g 0)⁻¹) * (g 0 * U₃ * (g 0)⁻¹) =
      g 0 * (U₁ * U₂ * U₃) * (g 0)⁻¹ := by group
  have hg2 : (g 0 * U₃ * (g 0)⁻¹) * (g 0 * U₂ * (g 0)⁻¹) * (g 0 * U₁ * (g 0)⁻¹) =
      g 0 * (U₃ * U₂ * U₁) * (g 0)⁻¹ := by group
  rw [hg1, hg2, htr_conj, htr_conj]

/-- Identical vanishing of `lieCornerRaw` on every commutative gauge group `[U(1)]^r`. -/
theorem lieCornerRaw_eq_zero_of_comm {G : Type} [CommGroup G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (μ ν κ : Fin 4) (u : LinkField G) :
    lieCornerRaw ρ μ ν κ u = 0 := by
  dsimp only [lieCornerRaw]
  set U₁ := plaquetteHolonomyZ4 u 0 μ ν
  set U₂ := plaquetteHolonomyZ4 u 0 ν κ
  set U₃ := plaquetteHolonomyZ4 u 0 κ μ
  have hcomm : U₁ * U₂ * U₃ = U₃ * U₂ * U₁ := by
    rw [mul_comm U₁ U₂, mul_comm (U₂ * U₁) U₃, mul_assoc]
  rw [hcomm, sub_self]

lemma continuous_lieCornerRaw {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ) (μ ν κ : Fin 4) :
    Continuous (lieCornerRaw ρ μ ν κ) := by
  have hcT : Continuous (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace.re) := by
    rw [show (fun M : Matrix.unitaryGroup (Fin d) ℂ => M.1.trace.re) =
      fun M => ∑ i : Fin d, (M.1 i i).re from funext fun _ => map_sum Complex.reAddGroupHom _ _]
    exact continuous_finsetSum _ fun i _ => Complex.continuous_re.comp (continuous_subtype_val.matrix_elem i i)
  unfold lieCornerRaw plaquetteHolonomyZ4
  exact (hcT.comp (hρ.comp (by fun_prop))).sub (hcT.comp (hρ.comp (by fun_prop)))

/-- Spatial `(1, 2, 3)` magnetic Lie-corner continuous observable on `LinkField G` (`Θ₀`-even). -/
noncomputable def magneticLieCornerObs {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ) :
    C(LinkField G, ℝ) :=
  ⟨lieCornerRaw ρ 1 2 3, continuous_lieCornerRaw ρ hρ 1 2 3⟩

theorem gaugeInvariant_magneticLieCornerObs {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ) :
    GaugeInvariant (fun u => (magneticLieCornerObs ρ hρ u : ℂ)) := by
  intro g u
  simp [magneticLieCornerObs, lieCornerRaw_gaugeTransformZ4]

theorem dependsOn_magneticLieCornerObs {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ) :
    ∃ supp : Finset LinkZ4,
      DependsOn (fun u => (magneticLieCornerObs ρ hρ u : ℂ)) (supp : Set LinkZ4) := by
  classical
  let supp : Finset LinkZ4 :=
    {(0, 1), (0, 2), (0, 3),
     (shiftSiteZ4 0 1, 2), (shiftSiteZ4 0 2, 1),
     (shiftSiteZ4 0 2, 3), (shiftSiteZ4 0 3, 2),
     (shiftSiteZ4 0 3, 1), (shiftSiteZ4 0 1, 3)}
  refine ⟨supp, fun u v h => ?_⟩
  have h12 : plaquetteHolonomyZ4 u 0 1 2 = plaquetteHolonomyZ4 v 0 1 2 := by
    unfold plaquetteHolonomyZ4
    rw [h (0, 1) (by simp [supp]), h (shiftSiteZ4 0 1, 2) (by simp [supp]),
      h (shiftSiteZ4 0 2, 1) (by simp [supp]), h (0, 2) (by simp [supp])]
  have h23 : plaquetteHolonomyZ4 u 0 2 3 = plaquetteHolonomyZ4 v 0 2 3 := by
    unfold plaquetteHolonomyZ4
    rw [h (0, 2) (by simp [supp]), h (shiftSiteZ4 0 2, 3) (by simp [supp]),
      h (shiftSiteZ4 0 3, 2) (by simp [supp]), h (0, 3) (by simp [supp])]
  have h31 : plaquetteHolonomyZ4 u 0 3 1 = plaquetteHolonomyZ4 v 0 3 1 := by
    unfold plaquetteHolonomyZ4
    rw [h (0, 3) (by simp [supp]), h (shiftSiteZ4 0 3, 1) (by simp [supp]),
      h (shiftSiteZ4 0 1, 3) (by simp [supp]), h (0, 1) (by simp [supp])]
  simp only [magneticLieCornerObs, ContinuousMap.coe_mk, lieCornerRaw, h12, h23, h31]

theorem magneticLieCornerObs_reflection {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    (u : LinkField G) :
    magneticLieCornerObs ρ hρ (reflection u) = magneticLieCornerObs ρ hρ u := by
  have hr0 : reflectSite (0 : SiteZ4) = 0 := by
    ext α; by_cases hα : α = 0 <;> simp [reflectSite, hα]
  have hr_sp (μ : Fin 4) (hμ : μ ≠ 0) : reflectSite (shiftSiteZ4 0 μ) = shiftSiteZ4 0 μ := by
    ext α; by_cases hα : α = 0
    · subst hα; simp [reflectSite, shiftSiteZ4, Function.update_of_ne (Ne.symm hμ)]
    · simp [reflectSite, shiftSiteZ4, Function.update_of_ne hα]
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have hhol (μ ν : Fin 4) (hμ : μ ≠ 0) (hν : ν ≠ 0) :
      plaquetteHolonomyZ4 (reflection u) 0 μ ν = plaquetteHolonomyZ4 u 0 μ ν := by
    simp [plaquetteHolonomyZ4, reflection, hμ, hν, hr0, hr_sp μ hμ, hr_sp ν hν]
  simp only [magneticLieCornerObs, ContinuousMap.coe_mk, lieCornerRaw,
    hhol 1 2 h10 h20, hhol 2 3 h20 h30, hhol 3 1 h30 h10]

/-- Renormalized single-label `Unit` observable family built from `magneticLieCornerObs ρ hρ`. -/
noncomputable def magneticLieCornerUnitObs {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {d : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    (Z : ℕ → ℝ) (c : ℕ → ℝ) (k : ℕ) (_ : Unit) : C(LinkField G, ℂ) :=
  ⟨fun u => (((Z k) * magneticLieCornerObs ρ hρ u - c k : ℝ) : ℂ),
    Complex.continuous_ofReal.comp
      ((continuous_const.mul (magneticLieCornerObs ρ hρ).continuous).sub continuous_const)⟩

/-- Unconditional `HasReflectedDoubleOffDiagLimit` for any renormalized `magneticLieCornerUnitObs`
family admitting an off-diagonal `Unit` limit `F'` along subsequence `φ` (zero reflection shift). -/
theorem hasReflectedDoubleOffDiagLimit_magneticLieCornerUnit {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {d : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin d) ℂ) (hρ : Continuous ρ)
    {a β : ℕ → ℝ} {L : ℕ → Fin 4 → ℕ} {b₀ : ℝ} (hTr : YangMillsScalingTrajectory a β L b₀)
    (Z : ℕ → ℝ) (c : ℕ → ℝ) (φ : ℕ → ℕ) (F' : Schwinger.Family Unit)
    (hlim : ∀ n w (f : Schwinger.Test n), UniformlyNonCoincident f →
      let _ := hTr.neZero; let _ : Fact (Continuous ρ) := ⟨hρ⟩
      Tendsto (fun k => latticeSchwinger (periodicWilsonLaw ρ (L (φ k)) (β (φ k)))
        (magneticLieCornerUnitObs ρ hρ Z c (φ k)) (a (φ k)) n w f) atTop (𝓝 (F' n w f))) :
    HasReflectedDoubleOffDiagLimit ρ hρ hTr (magneticLieCornerUnitObs ρ hρ Z c) φ F' := by
  refine hasReflectedDoubleOffDiagLimit_of_zeroShiftEq ρ hρ hTr
    (magneticLieCornerUnitObs ρ hρ Z c) φ F' id (fun k _ u => ?_) hlim
  change star (((Z k * magneticLieCornerObs ρ hρ (reflection u) - c k : ℝ) : ℂ)) =
    (((Z k * magneticLieCornerObs ρ hρ u - c k : ℝ) : ℂ))
  rw [Complex.star_def, Complex.conj_ofReal, magneticLieCornerObs_reflection]

/-- Non-vanishing witness on `SUN 2`: setting the three spatial links `(e₁, 2)`, `(e₂, 3)`, `(e₃, 1)`
to unit quaternions `i, j, k` yields `magneticLieCornerObs = -4 ≠ 0`. -/
theorem exists_magneticLieCornerObs_sun2_eq_neg_four :
    ∃ u : LinkField (SUN 2),
      magneticLieCornerObs (CompactGraph.sunUnitaryInclusion 2)
        (CompactGraph.continuous_sunUnitaryInclusion 2) u = -4 := by
  classical
  let qi : SUN 2 := qToSU2' (mk4 0 1 0 0) (norm_mk4_one' (by norm_num))
  let qj : SUN 2 := qToSU2' (mk4 0 0 1 0) (norm_mk4_one' (by norm_num))
  let qk : SUN 2 := qToSU2' (mk4 0 0 0 1) (norm_mk4_one' (by norm_num))
  let eA : LinkZ4 := (shiftSiteZ4 0 1, 2)
  let eB : LinkZ4 := (shiftSiteZ4 0 2, 3)
  let eC : LinkZ4 := (shiftSiteZ4 0 3, 1)
  let u : LinkField (SUN 2) := fun e =>
    if e = eA then qi else if e = eB then qj else if e = eC then qk else 1
  refine ⟨u, ?_⟩
  have hne_dir {x y : SiteZ4} {μ ν : Fin 4} (h : μ ≠ ν) : ((x, μ) : LinkZ4) ≠ (y, ν) :=
    fun heq => h (congrArg Prod.snd heq)
  have h0_ne_s (μ : Fin 4) : (0 : SiteZ4) ≠ shiftSiteZ4 0 μ := fun heq => by
    have h1 := congrArg (fun x : SiteZ4 => x μ) heq
    simp [shiftSiteZ4] at h1
  have hs_ne_s {μ ν : Fin 4} (h : μ ≠ ν) : shiftSiteZ4 0 μ ≠ shiftSiteZ4 0 ν := fun heq => by
    have h1 := congrArg (fun x : SiteZ4 => x μ) heq
    simp [shiftSiteZ4, Function.update_of_ne h] at h1
  have hu01 : u (0, 1) = 1 := by
    simp [u, eA, eB, eC, hne_dir (by decide : (1 : Fin 4) ≠ 2),
      hne_dir (by decide : (1 : Fin 4) ≠ 3), h0_ne_s 3]
  have hu02 : u (0, 2) = 1 := by
    simp [u, eA, eB, eC, h0_ne_s 1,
      hne_dir (by decide : (2 : Fin 4) ≠ 3), hne_dir (by decide : (2 : Fin 4) ≠ 1)]
  have hu03 : u (0, 3) = 1 := by
    simp [u, eA, eB, eC, hne_dir (by decide : (3 : Fin 4) ≠ 2),
      h0_ne_s 2, hne_dir (by decide : (3 : Fin 4) ≠ 1)]
  have huA : u eA = qi := by simp [u]
  have huB : u eB = qj := by
    simp [u, eA, eB, hne_dir (by decide : (3 : Fin 4) ≠ 2)]
  have huC : u eC = qk := by
    simp [u, eA, eB, eC, hne_dir (by decide : (1 : Fin 4) ≠ 2), hne_dir (by decide : (1 : Fin 4) ≠ 3)]
  have hu21 : u (shiftSiteZ4 0 2, 1) = 1 := by
    simp [u, eA, eB, eC, hne_dir (by decide : (1 : Fin 4) ≠ 2),
      hne_dir (by decide : (1 : Fin 4) ≠ 3), hs_ne_s (by decide : (2 : Fin 4) ≠ 3)]
  have hu32 : u (shiftSiteZ4 0 3, 2) = 1 := by
    simp [u, eA, eB, eC, hs_ne_s (by decide : (3 : Fin 4) ≠ 1),
      hne_dir (by decide : (2 : Fin 4) ≠ 3), hne_dir (by decide : (2 : Fin 4) ≠ 1)]
  have hu13 : u (shiftSiteZ4 0 1, 3) = 1 := by
    simp [u, eA, eB, eC, hne_dir (by decide : (3 : Fin 4) ≠ 2),
      hs_ne_s (by decide : (1 : Fin 4) ≠ 2), hne_dir (by decide : (3 : Fin 4) ≠ 1)]
  have hp12 : plaquetteHolonomyZ4 u 0 1 2 = qi := by
    unfold plaquetteHolonomyZ4; change u (0, 1) * u eA * (u (shiftSiteZ4 0 2, 1))⁻¹ * (u (0, 2))⁻¹ = qi
    rw [hu01, huA, hu21, hu02]; group
  have hp23 : plaquetteHolonomyZ4 u 0 2 3 = qj := by
    unfold plaquetteHolonomyZ4; change u (0, 2) * u eB * (u (shiftSiteZ4 0 3, 2))⁻¹ * (u (0, 3))⁻¹ = qj
    rw [hu02, huB, hu32, hu03]; group
  have hp31 : plaquetteHolonomyZ4 u 0 3 1 = qk := by
    unfold plaquetteHolonomyZ4; change u (0, 3) * u eC * (u (shiftSiteZ4 0 1, 3))⁻¹ * (u (0, 1))⁻¹ = qk
    rw [hu03, huC, hu13, hu01]; group
  simp only [magneticLieCornerObs, ContinuousMap.coe_mk, lieCornerRaw, hp12, hp23, hp31]
  simp [CompactGraph.sunUnitaryInclusion, qi, qj, qk, qToSU2', qToMat2, Matrix.trace,
    Fin.sum_univ_two]
  norm_num

/-- Non-vanishing witness on centerless real-orthogonal `SO(3)` (where every imaginary trace
vanishes identically): 90-degree rotations `R_x(π/2), R_y(π/2), R_z(π/2)` give
`magneticLieCornerObs = -2 ≠ 0`. -/
theorem exists_magneticLieCornerObs_so3_eq_neg_two :
    ∃ u : LinkField SO3,
      magneticLieCornerObs so3UnitaryInclusion continuous_so3UnitaryInclusion u = -2 := by
  classical
  let s2 : ℝ := Real.sqrt (1 / 2)
  have hs2 : s2 ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let rx90 : SO3 := su2ToSO3 (qToSU2' (mk4 s2 s2 0 0) (norm_mk4_one' (by linarith)))
  let ry90 : SO3 := su2ToSO3 (qToSU2' (mk4 s2 0 s2 0) (norm_mk4_one' (by linarith)))
  let rz90 : SO3 := su2ToSO3 (qToSU2' (mk4 s2 0 0 s2) (norm_mk4_one' (by linarith)))
  let eA : LinkZ4 := (shiftSiteZ4 0 1, 2)
  let eB : LinkZ4 := (shiftSiteZ4 0 2, 3)
  let eC : LinkZ4 := (shiftSiteZ4 0 3, 1)
  let u : LinkField SO3 := fun e =>
    if e = eA then rx90 else if e = eB then ry90 else if e = eC then rz90 else 1
  refine ⟨u, ?_⟩
  have hne_dir {x y : SiteZ4} {μ ν : Fin 4} (h : μ ≠ ν) : ((x, μ) : LinkZ4) ≠ (y, ν) :=
    fun heq => h (congrArg Prod.snd heq)
  have h0_ne_s (μ : Fin 4) : (0 : SiteZ4) ≠ shiftSiteZ4 0 μ := fun heq => by
    have h1 := congrArg (fun x : SiteZ4 => x μ) heq
    simp [shiftSiteZ4] at h1
  have hs_ne_s {μ ν : Fin 4} (h : μ ≠ ν) : shiftSiteZ4 0 μ ≠ shiftSiteZ4 0 ν := fun heq => by
    have h1 := congrArg (fun x : SiteZ4 => x μ) heq
    simp [shiftSiteZ4, Function.update_of_ne h] at h1
  have hu01 : u (0, 1) = 1 := by
    simp [u, eA, eB, eC, hne_dir (by decide : (1 : Fin 4) ≠ 2),
      hne_dir (by decide : (1 : Fin 4) ≠ 3), h0_ne_s 3]
  have hu02 : u (0, 2) = 1 := by
    simp [u, eA, eB, eC, h0_ne_s 1,
      hne_dir (by decide : (2 : Fin 4) ≠ 3), hne_dir (by decide : (2 : Fin 4) ≠ 1)]
  have hu03 : u (0, 3) = 1 := by
    simp [u, eA, eB, eC, hne_dir (by decide : (3 : Fin 4) ≠ 2),
      h0_ne_s 2, hne_dir (by decide : (3 : Fin 4) ≠ 1)]
  have huA : u eA = rx90 := by simp [u]
  have huB : u eB = ry90 := by
    simp [u, eA, eB, hne_dir (by decide : (3 : Fin 4) ≠ 2)]
  have huC : u eC = rz90 := by
    simp [u, eA, eB, eC, hne_dir (by decide : (1 : Fin 4) ≠ 2), hne_dir (by decide : (1 : Fin 4) ≠ 3)]
  have hu21 : u (shiftSiteZ4 0 2, 1) = 1 := by
    simp [u, eA, eB, eC, hne_dir (by decide : (1 : Fin 4) ≠ 2),
      hne_dir (by decide : (1 : Fin 4) ≠ 3), hs_ne_s (by decide : (2 : Fin 4) ≠ 3)]
  have hu32 : u (shiftSiteZ4 0 3, 2) = 1 := by
    simp [u, eA, eB, eC, hs_ne_s (by decide : (3 : Fin 4) ≠ 1),
      hne_dir (by decide : (2 : Fin 4) ≠ 3), hne_dir (by decide : (2 : Fin 4) ≠ 1)]
  have hu13 : u (shiftSiteZ4 0 1, 3) = 1 := by
    simp [u, eA, eB, eC, hne_dir (by decide : (3 : Fin 4) ≠ 2),
      hs_ne_s (by decide : (1 : Fin 4) ≠ 2), hne_dir (by decide : (3 : Fin 4) ≠ 1)]
  have hp12 : plaquetteHolonomyZ4 u 0 1 2 = rx90 := by
    unfold plaquetteHolonomyZ4; change u (0, 1) * u eA * (u (shiftSiteZ4 0 2, 1))⁻¹ * (u (0, 2))⁻¹ = rx90
    rw [hu01, huA, hu21, hu02]; group
  have hp23 : plaquetteHolonomyZ4 u 0 2 3 = ry90 := by
    unfold plaquetteHolonomyZ4; change u (0, 2) * u eB * (u (shiftSiteZ4 0 3, 2))⁻¹ * (u (0, 3))⁻¹ = ry90
    rw [hu02, huB, hu32, hu03]; group
  have hp31 : plaquetteHolonomyZ4 u 0 3 1 = rz90 := by
    unfold plaquetteHolonomyZ4; change u (0, 3) * u eC * (u (shiftSiteZ4 0 1, 3))⁻¹ * (u (0, 1))⁻¹ = rz90
    rw [hu03, huC, hu13, hu01]; group
  have hqx : qOfSU2' (qToSU2' (mk4 s2 s2 0 0) (norm_mk4_one' (by linarith))) = mk4 s2 s2 0 0 :=
    qOfSU2'_qToSU2' _ _
  have hqy : qOfSU2' (qToSU2' (mk4 s2 0 s2 0) (norm_mk4_one' (by linarith))) = mk4 s2 0 s2 0 :=
    qOfSU2'_qToSU2' _ _
  have hqz : qOfSU2' (qToSU2' (mk4 s2 0 0 s2) (norm_mk4_one' (by linarith))) = mk4 s2 0 0 s2 :=
    qOfSU2'_qToSU2' _ _
  have hrx_mat : rx90.1 = !![1, 0, 0; 0, 0, -1; 0, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rx90, su2ToSO3, hqx, rotMatOfQuat] <;> linarith [hs2]
  have hry_mat : ry90.1 = !![0, 0, 1; 0, 1, 0; -1, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ry90, su2ToSO3, hqy, rotMatOfQuat] <;> linarith [hs2]
  have hrz_mat : rz90.1 = !![0, -1, 0; 1, 0, 0; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rz90, su2ToSO3, hqz, rotMatOfQuat] <;> linarith [hs2]
  simp only [magneticLieCornerObs, ContinuousMap.coe_mk, lieCornerRaw, hp12, hp23, hp31]
  change ((so3UnitaryInclusion (rx90 * ry90 * rz90)).1.trace).re -
    ((so3UnitaryInclusion (rz90 * ry90 * rx90)).1.trace).re = -2
  simp only [so3UnitaryInclusion, MonoidHom.coe_mk, OneHom.coe_mk, Submonoid.coe_mul,
    hrx_mat, hry_mat, hrz_mat, Matrix.trace, Matrix.diag, Matrix.map_apply,
    Matrix.mul_apply, Fin.sum_univ_three]
  norm_num

end TruthMines.Results.YangMills4DMassGap
