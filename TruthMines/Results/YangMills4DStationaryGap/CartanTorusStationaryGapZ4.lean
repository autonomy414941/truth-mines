/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TruthMines.Results.YangMills4DStationaryGap.CartanGreenProjectorZ4

/-!
# Cartan Torus Subgroup, Commuting-Holonomy Spanning-Tree Reduction, Stationarity Coclosedness & Monopole Integer Current on `ℤ⁴`

Formalizes the algebraic, topological, and Hodge-theoretic reduction of diagonal Cartan and
commuting-holonomy `SU(2)` Wilson lattice gauge fields on `ℤ⁴`:
- Explicit unit-quaternion `SU(2)` constructor `mkQuatSU2`, adjoint `SO(3)` representation
  `su2Adjoint` (`su2Adjoint_isometry`, `su2Adjoint_conj_im`), and unit-vector alignment
  `alignUnitVecSU2` (`su2Adjoint_alignUnitVecSU2`).
- Diagonal Cartan maximal torus `IsCartanDiagSU2`, linkwise `IsInCartanTorusZ4`, gauge-invariant
  `IsCartanTorusFieldZ4`, gauge invariance of Wilson defect action and stationarity
  (`isStationaryWilsonZ4_gaugeTransformZ4_iff`), and Manhattan spanning-tree reduction
  `isCartanTorusFieldZ4_of_commuting_basedHolonomy`.
- Principal plaquette angles `cartanPlaqAngleZ4`, `ℓ²` summability `summable_sq_cartanPlaqAngleZ4`,
  exact stationarity coclosedness `d1StarZ4_sin_cartanPlaqAngleZ4_of_stationary` and
  `closedProjOperatorPlaqZ4_sin_eq_zero_of_stationary`, and finite-support integer monopole
  3-current `cartanMonopoleCurrentZ4` (`d2Z4_cartanPlaqAngle_div_two_pi`,
  `exists_finset_support_cartanMonopoleCurrentZ4`).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory Set Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: Cartan Torus Subgroup, Spanning-Tree Reduction & Monopole Integer Current -/

/-- Explicit unit-quaternion constructor `a · I₂ + b · X₀ + c · X₁ + d · X₂ ∈ SUN 2`
from `(a, b, c, d) ∈ S³`. -/
noncomputable def mkQuatSU2 (a b c d : ℝ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : SUN 2 :=
  ⟨(a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (b : ℂ) • su2Gen 0 +
      (c : ℂ) • su2Gen 1 + (d : ℂ) • su2Gen 2, by
    rw [SUN, Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        apply Complex.ext <;>
        simp [su2Gen, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
        nlinarith [h]
    · rw [Matrix.det_fin_two]
      apply Complex.ext <;>
        simp [su2Gen] <;>
        nlinarith [h]⟩

theorem mkQuatSU2_coords (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    su2Re (mkQuatSU2 a b c d h) = a ∧
      su2Im 0 (mkQuatSU2 a b c d h) = b ∧
      su2Im 1 (mkQuatSU2 a b c d h) = c ∧
      su2Im 2 (mkQuatSU2 a b c d h) = d := by
  rw [su2Re_eq_entry, su2Im_zero_eq_entry, su2Im_one_eq_entry, su2Im_two_eq_entry]
  simp [mkQuatSU2, su2Gen]

/-- Adjoint `SO(3)` action `Ad(M) : ℝ³ → ℝ³` of `M ∈ SU(2)` on `{su2Gen 0, su2Gen 1, su2Gen 2}`:
`M (∑_c v_c X_c) M⁻¹ = ∑_c (su2Adjoint M v c) X_c`. -/
noncomputable def su2Adjoint (M : SUN 2) (v : Fin 3 → ℝ) (c : Fin 3) : ℝ :=
  -((su2Gen c * (M.1 * (∑ k : Fin 3, (v k : ℂ) • su2Gen k) * (M⁻¹).1)).trace.re) / 2

/-- Explicit quaternion-coordinate formula for `su2Adjoint M v` in terms of
`(q₀, q₁, q₂, q₃) = (su2Re M, su2Im 0 M, su2Im 1 M, su2Im 2 M)`. -/
theorem su2Adjoint_eq_quat (M : SUN 2) (v : Fin 3 → ℝ) :
    su2Adjoint M v 0 =
      (su2Re M ^ 2 + su2Im 0 M ^ 2 - su2Im 1 M ^ 2 - su2Im 2 M ^ 2) * v 0 +
      2 * (su2Im 0 M * su2Im 1 M - su2Re M * su2Im 2 M) * v 1 +
      2 * (su2Im 0 M * su2Im 2 M + su2Re M * su2Im 1 M) * v 2 ∧
    su2Adjoint M v 1 =
      2 * (su2Im 0 M * su2Im 1 M + su2Re M * su2Im 2 M) * v 0 +
      (su2Re M ^ 2 - su2Im 0 M ^ 2 + su2Im 1 M ^ 2 - su2Im 2 M ^ 2) * v 1 +
      2 * (su2Im 1 M * su2Im 2 M - su2Re M * su2Im 0 M) * v 2 ∧
    su2Adjoint M v 2 =
      2 * (su2Im 0 M * su2Im 2 M - su2Re M * su2Im 1 M) * v 0 +
      2 * (su2Im 1 M * su2Im 2 M + su2Re M * su2Im 0 M) * v 1 +
      (su2Re M ^ 2 - su2Im 0 M ^ 2 - su2Im 1 M ^ 2 + su2Im 2 M ^ 2) * v 2 := by
  have hm := su2_mat_eq_re_add_im M
  have hinv : (M.1)ᴴ = (su2Re M : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ∑ c : Fin 3, (su2Im c M : ℂ) • su2Gen c := by
    rw [hm, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.conjTranspose_sum]
    simp [su2Gen_conjTranspose, Complex.conj_ofReal, Finset.sum_neg_distrib, sub_eq_add_neg]
  unfold su2Adjoint
  change (-((su2Gen 0 * (M.1 * (∑ k : Fin 3, (v k : ℂ) • su2Gen k) * (M.1)ᴴ)).trace.re) / 2 = _) ∧
    (-((su2Gen 1 * (M.1 * (∑ k : Fin 3, (v k : ℂ) • su2Gen k) * (M.1)ᴴ)).trace.re) / 2 = _) ∧
    (-((su2Gen 2 * (M.1 * (∑ k : Fin 3, (v k : ℂ) • su2Gen k) * (M.1)ᴴ)).trace.re) / 2 = _)
  rw [hinv, hm]
  simp only [Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [su2Gen, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two] <;>
    ring

theorem su2Adjoint_isometry (M : SUN 2) (v : Fin 3 → ℝ) :
    (∑ c : Fin 3, su2Adjoint M v c ^ 2) = ∑ c : Fin 3, v c ^ 2 := by
  have hq := su2Adjoint_eq_quat M v
  have hnorm := su2Re_sq_add_sum_su2Im_sq M
  simp only [Fin.sum_univ_three] at hnorm ⊢
  rw [hq.1, hq.2.1, hq.2.2]
  calc ((su2Re M ^ 2 + su2Im 0 M ^ 2 - su2Im 1 M ^ 2 - su2Im 2 M ^ 2) * v 0 +
          2 * (su2Im 0 M * su2Im 1 M - su2Re M * su2Im 2 M) * v 1 +
          2 * (su2Im 0 M * su2Im 2 M + su2Re M * su2Im 1 M) * v 2) ^ 2 +
        (2 * (su2Im 0 M * su2Im 1 M + su2Re M * su2Im 2 M) * v 0 +
          (su2Re M ^ 2 - su2Im 0 M ^ 2 + su2Im 1 M ^ 2 - su2Im 2 M ^ 2) * v 1 +
          2 * (su2Im 1 M * su2Im 2 M - su2Re M * su2Im 0 M) * v 2) ^ 2 +
        (2 * (su2Im 0 M * su2Im 2 M - su2Re M * su2Im 1 M) * v 0 +
          2 * (su2Im 1 M * su2Im 2 M + su2Re M * su2Im 0 M) * v 1 +
          (su2Re M ^ 2 - su2Im 0 M ^ 2 - su2Im 1 M ^ 2 + su2Im 2 M ^ 2) * v 2) ^ 2
      = (su2Re M ^ 2 + (su2Im 0 M ^ 2 + su2Im 1 M ^ 2 + su2Im 2 M ^ 2)) ^ 2 *
          (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by ring
    _ = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by rw [hnorm]; ring

theorem su2Adjoint_mat_eq (M : SUN 2) (v : Fin 3 → ℝ) :
    M.1 * (∑ k : Fin 3, (v k : ℂ) • su2Gen k) * (M⁻¹).1 =
      ∑ c : Fin 3, (su2Adjoint M v c : ℂ) • su2Gen c := by
  have hq := su2Adjoint_eq_quat M v
  have hm := su2_mat_eq_re_add_im M
  have hinv : (M.1)ᴴ = (su2Re M : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ∑ c : Fin 3, (su2Im c M : ℂ) • su2Gen c := by
    rw [hm, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.conjTranspose_sum]
    simp [su2Gen_conjTranspose, Complex.conj_ofReal, Finset.sum_neg_distrib, sub_eq_add_neg]
  change M.1 * (∑ k : Fin 3, (v k : ℂ) • su2Gen k) * (M.1)ᴴ = _
  simp only [Fin.sum_univ_three]
  rw [hq.1, hq.2.1, hq.2.2, hinv, hm]
  simp only [Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    (simp [su2Gen, Matrix.mul_apply, Fin.sum_univ_two, pow_two]; try ring)

theorem su2Adjoint_conj_im (h M : SUN 2) (c : Fin 3) :
    su2Im c (h * M * h⁻¹) = su2Adjoint h (fun k => su2Im k M) c := by
  have hconj : (h * M * h⁻¹).1 =
      (su2Re M : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        h.1 * (∑ k : Fin 3, (su2Im k M : ℂ) • su2Gen k) * (h⁻¹).1 := by
    change h.1 * M.1 * (h⁻¹).1 = _
    conv_lhs => rw [su2_mat_eq_re_add_im M]
    have hh : h.1 * (h⁻¹).1 = 1 := by
      change (h * h⁻¹).1 = 1; simp
    simp [Matrix.mul_add, Matrix.add_mul, hh]
  rw [su2Adjoint_mat_eq] at hconj
  have h2 := su2_mat_eq_re_add_im (h * M * h⁻¹)
  rw [su2Re_conj] at h2
  have him_eq : (∑ k : Fin 3, (su2Im k (h * M * h⁻¹) : ℂ) • su2Gen k) =
      ∑ k : Fin 3, (su2Adjoint h (fun m => su2Im m M) k : ℂ) • su2Gen k := by
    have hsub := congrArg (fun A => A - (su2Re M : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (h2.symm.trans hconj)
    simpa using hsub
  simp only [Fin.sum_univ_three] at him_eq
  fin_cases c
  · have e00 := congrArg Complex.im (congrFun (congrFun him_eq 0) 0)
    simpa [su2Gen] using e00
  · have e01 := congrArg Complex.re (congrFun (congrFun him_eq 0) 1)
    simpa [su2Gen] using e01
  · have e01 := congrArg Complex.im (congrFun (congrFun him_eq 0) 1)
    simpa [su2Gen] using e01

theorem su2Adjoint_smul (M : SUN 2) (r : ℝ) (v : Fin 3 → ℝ) (c : Fin 3) :
    su2Adjoint M (fun k => r * v k) c = r * su2Adjoint M v c := by
  have h1 := su2Adjoint_eq_quat M (fun k => r * v k)
  have h2 := su2Adjoint_eq_quat M v
  fin_cases c
  · change su2Adjoint M (fun k => r * v k) 0 = r * su2Adjoint M v 0; rw [h1.1, h2.1]; ring
  · change su2Adjoint M (fun k => r * v k) 1 = r * su2Adjoint M v 1; rw [h1.2.1, h2.2.1]; ring
  · change su2Adjoint M (fun k => r * v k) 2 = r * su2Adjoint M v 2; rw [h1.2.2, h2.2.2]; ring

theorem alignUnitVec_norm {u : Fin 3 → ℝ}
    (hu : ∑ c : Fin 3, u c ^ 2 = 1) (hneg : u 0 ≠ -1) :
    ((1 + u 0) / Real.sqrt (2 * (1 + u 0))) ^ 2 + 0 ^ 2 +
      (u 2 / Real.sqrt (2 * (1 + u 0))) ^ 2 +
      (-u 1 / Real.sqrt (2 * (1 + u 0))) ^ 2 = 1 := by
  have hu3 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hu
  let den := Real.sqrt (2 * (1 + u 0))
  have hgt : -1 < u 0 := lt_of_le_of_ne (by nlinarith) (Ne.symm hneg)
  have hpos : 0 < 2 * (1 + u 0) := by linarith
  have hden_ne : den ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hden_sq : den ^ 2 = 2 * (1 + u 0) := Real.sq_sqrt (le_of_lt hpos)
  change ((1 + u 0) / den) ^ 2 + 0 ^ 2 + (u 2 / den) ^ 2 + (-u 1 / den) ^ 2 = 1
  field_simp [hden_ne]
  rw [hden_sq]
  linear_combination hu3

/-- Explicit `SU(2)` frame rotation sending any unit vector `u ∈ S²` to `(1, 0, 0)` (the Cartan
axis `su2Gen 0`). -/
noncomputable def alignUnitVecSU2 (u : Fin 3 → ℝ)
    (hu : ∑ c : Fin 3, u c ^ 2 = 1) : SUN 2 :=
  if hneg : u 0 = -1 then
    mkQuatSU2 0 0 1 0 (by norm_num)
  else
    let den := Real.sqrt (2 * (1 + u 0))
    mkQuatSU2 ((1 + u 0) / den) 0 (u 2 / den) (-u 1 / den) (alignUnitVec_norm hu hneg)

theorem su2Adjoint_alignUnitVecSU2 (u : Fin 3 → ℝ)
    (hu : ∑ c : Fin 3, u c ^ 2 = 1) :
    su2Adjoint (alignUnitVecSU2 u hu) u = ![1, 0, 0] := by
  have hu3 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hu
  unfold alignUnitVecSU2
  split_ifs with hneg
  · have hu1 : u 1 = 0 := by rw [hneg] at hu3; nlinarith
    have hu2 : u 2 = 0 := by rw [hneg] at hu3; nlinarith
    have hq := su2Adjoint_eq_quat (mkQuatSU2 0 0 1 0 (by norm_num)) u
    have hc := mkQuatSU2_coords 0 0 1 0 (by norm_num)
    ext c
    fin_cases c
    · change su2Adjoint _ u 0 = 1; rw [hq.1, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hneg, hu1, hu2]; ring
    · change su2Adjoint _ u 1 = 0; rw [hq.2.1, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hneg, hu1, hu2]; ring
    · change su2Adjoint _ u 2 = 0; rw [hq.2.2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hneg, hu1, hu2]; ring
  · let den := Real.sqrt (2 * (1 + u 0))
    have hgt : -1 < u 0 := lt_of_le_of_ne (by nlinarith) (Ne.symm hneg)
    have hpos : 0 < 2 * (1 + u 0) := by linarith
    have hden_ne : den ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hden_sq : den ^ 2 = 2 * (1 + u 0) := Real.sq_sqrt (le_of_lt hpos)
    let M := mkQuatSU2 ((1 + u 0) / den) 0 (u 2 / den) (-u 1 / den) (alignUnitVec_norm hu hneg)
    have hq := su2Adjoint_eq_quat M u
    have hc := mkQuatSU2_coords ((1 + u 0) / den) 0 (u 2 / den) (-u 1 / den) (alignUnitVec_norm hu hneg)
    change su2Adjoint M u = ![1, 0, 0]
    ext c
    fin_cases c
    · change su2Adjoint M u 0 = 1
      rw [hq.1, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
      field_simp [hden_ne]; rw [hden_sq]
      linear_combination (u 0 + 2) * hu3
    · change su2Adjoint M u 1 = 0
      rw [hq.2.1, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
      field_simp [hden_ne]; rw [hden_sq]
      linear_combination -u 1 * hu3
    · change su2Adjoint M u 2 = 0
      rw [hq.2.2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
      field_simp [hden_ne]; rw [hden_sq]
      linear_combination -u 2 * hu3

/-- Membership in the diagonal Cartan maximal torus `T = {diag(e^{iα}, e^{-iα})} ⊂ SU(2)`,
characterized by vanishing transverse quaternion components `su2Im 1 M = 0 ∧ su2Im 2 M = 0`. -/
def IsCartanDiagSU2 (M : SUN 2) : Prop :=
  su2Im 1 M = 0 ∧ su2Im 2 M = 0

theorem isCartanDiagSU2_iff_offDiag_zero (M : SUN 2) :
    IsCartanDiagSU2 M ↔ M.1 0 1 = 0 ∧ M.1 1 0 = 0 := by
  unfold IsCartanDiagSU2
  rw [su2Im_one_eq_entry, su2Im_two_eq_entry]
  constructor
  · rintro ⟨hr, hi⟩
    have h01 : M.1 0 1 = 0 := Complex.ext (by simpa using hr) (by simpa using hi)
    exact ⟨h01, by rw [su2_entry_one_zero M, h01]; simp⟩
  · rintro ⟨h01, _⟩
    rw [h01]; simp

theorem isCartanDiagSU2_one : IsCartanDiagSU2 1 := by
  rw [isCartanDiagSU2_iff_offDiag_zero]; simp

theorem IsCartanDiagSU2.inv {M : SUN 2} (hM : IsCartanDiagSU2 M) :
    IsCartanDiagSU2 M⁻¹ := by
  unfold IsCartanDiagSU2 at hM ⊢
  simp [hM.1, hM.2]

theorem IsCartanDiagSU2.mul {A B : SUN 2}
    (hA : IsCartanDiagSU2 A) (hB : IsCartanDiagSU2 B) :
    IsCartanDiagSU2 (A * B) ∧
      ((A * B).1 0 0 = A.1 0 0 * B.1 0 0) ∧
      A * B = B * A := by
  rcases (isCartanDiagSU2_iff_offDiag_zero A).mp hA with ⟨a01, a10⟩
  rcases (isCartanDiagSU2_iff_offDiag_zero B).mp hB with ⟨b01, b10⟩
  have hab01 : (A * B).1 0 1 = 0 := by
    change (A.1 * B.1) 0 1 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, a01, b01]
  have hab10 : (A * B).1 1 0 = 0 := by
    change (A.1 * B.1) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, a10, b10]
  have hab00 : (A * B).1 0 0 = A.1 0 0 * B.1 0 0 := by
    change (A.1 * B.1) 0 0 = A.1 0 0 * B.1 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, a01, b10]
  have hcomm : A * B = B * A := by
    apply Subtype.ext
    change A.1 * B.1 = B.1 * A.1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, a01, a10, b01, b10, mul_comm]
  exact ⟨(isCartanDiagSU2_iff_offDiag_zero _).mpr ⟨hab01, hab10⟩, hab00, hcomm⟩

/-- Any `SU(2)` matrix commuting with a non-central diagonal Cartan matrix `A` (`su2Im 0 A ≠ 0`)
also lies in `IsCartanDiagSU2`. -/
theorem isCartanDiagSU2_of_comm_of_su2Im0_ne_zero {A B : SUN 2}
    (hA : IsCartanDiagSU2 A) (hA_im : su2Im 0 A ≠ 0) (hcomm : A * B = B * A) :
    IsCartanDiagSU2 B := by
  rcases (isCartanDiagSU2_iff_offDiag_zero A).mp hA with ⟨a01, a10⟩
  have he01 : (A.1 * B.1) 0 1 = (B.1 * A.1) 0 1 :=
    congrFun (congrFun (congrArg Subtype.val hcomm) 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, a01, zero_mul, mul_zero,
    add_zero, zero_add] at he01
  have hsub : (A.1 0 0 - A.1 1 1) * B.1 0 1 = 0 := by linear_combination he01
  have hdiff_ne : A.1 0 0 - A.1 1 1 ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    rw [su2_entry_one_one A] at him
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add,
      Complex.zero_im] at him
    rw [su2Im_zero_eq_entry] at hA_im
    exact hA_im (by linarith)
  have hb01 : B.1 0 1 = 0 := (mul_eq_zero.mp hsub).resolve_left hdiff_ne
  exact (isCartanDiagSU2_iff_offDiag_zero B).mpr
    ⟨hb01, by rw [su2_entry_one_zero B, hb01]; simp⟩

theorem isCartanDiagSU2_su2RotSUN_zero (t : ℝ) :
    IsCartanDiagSU2 (su2RotSUN 0 t) := by
  rw [isCartanDiagSU2_iff_offDiag_zero]
  change su2RotMat 0 t 0 1 = 0 ∧ su2RotMat 0 t 1 0 = 0
  simp [su2RotMat, su2Gen]

theorem su2RotSUN_zero_entry00 (t : ℝ) :
    (su2RotSUN 0 t).1 0 0 = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  change su2RotMat 0 t 0 0 = _
  simp [su2RotMat, su2Gen, mul_comm]

theorem su2Re_su2RotSUN_zero (t : ℝ) :
    su2Re (su2RotSUN 0 t) = Real.cos t := by
  rw [su2Re_eq_entry, su2RotSUN_zero_entry00]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]

theorem su2Im_zero_su2RotSUN_zero (t : ℝ) :
    su2Im 0 (su2RotSUN 0 t) = Real.sin t := by
  rw [su2Im_zero_eq_entry, su2RotSUN_zero_entry00]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

theorem su2RotSUN_zero_add (s t : ℝ) :
    su2RotSUN 0 (s + t) = su2RotSUN 0 s * su2RotSUN 0 t := by
  apply Subtype.ext
  change su2RotMat 0 (s + t) = su2RotMat 0 s * su2RotMat 0 t
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    (simp [su2RotMat, su2Gen, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_add, Real.sin_add]; try ring)

theorem su2RotSUN_zero_neg (t : ℝ) :
    su2RotSUN 0 (-t) = (su2RotSUN 0 t)⁻¹ := by
  apply mul_left_cancel (a := su2RotSUN 0 t)
  rw [← su2RotSUN_zero_add, add_neg_cancel, su2RotSUN_zero, mul_inv_cancel]

/-- Principal angle `Complex.arg (M.1 0 0) ∈ (-π, π]` of `M ∈ SU(2)`. -/
noncomputable def cartanAngleSU2 (M : SUN 2) : ℝ :=
  Complex.arg (M.1 0 0)

theorem cartanAngleSU2_bounds (M : SUN 2) :
    -Real.pi < cartanAngleSU2 M ∧ cartanAngleSU2 M ≤ Real.pi ∧ |cartanAngleSU2 M| ≤ Real.pi := by
  unfold cartanAngleSU2
  have h1 := Complex.neg_pi_lt_arg (M.1 0 0)
  have h2 := Complex.arg_le_pi (M.1 0 0)
  exact ⟨h1, h2, abs_le.mpr ⟨le_of_lt h1, h2⟩⟩

theorem eq_su2RotSUN_zero_cartanAngleSU2 {M : SUN 2} (hM : IsCartanDiagSU2 M) :
    M = su2RotSUN 0 (cartanAngleSU2 M) ∧
      su2Re M = Real.cos (cartanAngleSU2 M) ∧
      su2Im 0 M = Real.sin (cartanAngleSU2 M) := by
  rcases (isCartanDiagSU2_iff_offDiag_zero M).mp hM with ⟨h01, _⟩
  have hnsq : (M.1 0 0).re ^ 2 + (M.1 0 0).im ^ 2 = 1 := by
    have h := su2_normSq_entries M
    rw [h01] at h; simpa using h
  have hnorm : ‖M.1 0 0‖ = 1 := by
    have hcsq : Complex.normSq (M.1 0 0) = 1 := by
      rw [Complex.normSq_apply]; linear_combination hnsq
    rw [Complex.norm_def, hcsq, Real.sqrt_one]
  have hne : M.1 0 0 ≠ 0 := fun h0 => by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hcos : Real.cos (cartanAngleSU2 M) = su2Re M := by
    unfold cartanAngleSU2
    rw [Complex.cos_arg hne, hnorm, div_one, su2Re_eq_entry]
  have hsin : Real.sin (cartanAngleSU2 M) = su2Im 0 M := by
    unfold cartanAngleSU2
    rw [Complex.sin_arg, hnorm, div_one, su2Im_zero_eq_entry]
  have heq : M = su2RotSUN 0 (cartanAngleSU2 M) := by
    apply Subtype.ext
    rw [su2_mat_eq_re_add_im M, Fin.sum_univ_three, hM.1, hM.2, ← hcos, ← hsin]
    simp [su2RotSUN, su2RotMat]
  exact ⟨heq, hcos.symm, hsin.symm⟩

theorem exists_int_of_su2RotSUN_zero_eq {t₁ t₂ : ℝ}
    (heq : su2RotSUN 0 t₁ = su2RotSUN 0 t₂) :
    ∃ k : ℤ, t₁ = t₂ + 2 * Real.pi * (k : ℝ) := by
  have hdiff : su2RotSUN 0 (t₁ - t₂) = 1 := by
    rw [sub_eq_add_neg, su2RotSUN_zero_add, su2RotSUN_zero_neg, heq, mul_inv_cancel]
  have hcos : Real.cos (t₁ - t₂) = 1 := by
    have h := congrArg su2Re hdiff
    rw [su2Re_su2RotSUN_zero] at h
    simpa [su2Re, Matrix.trace_fin_two] using h
  have hsin_half : Real.sin ((t₁ - t₂) / 2) = 0 := by
    have h2 : t₁ - t₂ = 2 * ((t₁ - t₂) / 2) := by ring
    rw [h2, Real.cos_two_mul] at hcos
    have hsc := Real.sin_sq_add_cos_sq ((t₁ - t₂) / 2)
    have hsq0 : Real.sin ((t₁ - t₂) / 2) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq0
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_half
  exact ⟨k, by linarith⟩

/-- A link configuration `U` lies directly in the diagonal Cartan torus `T ⊂ SU(2)` on every link. -/
def IsInCartanTorusZ4 (U : LinkField (SUN 2)) : Prop :=
  ∀ e : LinkZ4, IsCartanDiagSU2 (U e)

/-- Gauge-invariant Cartan torus field predicate: `U` can be conjugated into the diagonal
maximal torus `T ⊂ SU(2)` by a lattice gauge transformation `g : SiteZ4 → SUN 2`. -/
def IsCartanTorusFieldZ4 (U : LinkField (SUN 2)) : Prop :=
  ∃ g : SiteZ4 → SUN 2, IsInCartanTorusZ4 (gaugeTransformZ4 g U)

theorem plaquetteDefectZ4_gaugeTransformZ4 {N : ℕ}
    (g : SiteZ4 → SUN N) (U : LinkField (SUN N)) (p : PlaquetteZ4) :
    plaquetteDefectZ4 (gaugeTransformZ4 g U) p = plaquetteDefectZ4 U p := by
  unfold plaquetteDefectZ4
  rw [plaquetteHolonomyZ4_gaugeTransformZ4]
  change 1 - ((g p.1.1).1 * (plaquetteHolonomyZ4 U p).1 * ((g p.1.1)⁻¹).1).trace.re / (N : ℝ) = _
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hinv : ((g p.1.1)⁻¹).1 * (g p.1.1).1 = 1 := by
    change ((g p.1.1)⁻¹ * g p.1.1).1 = 1; simp
  rw [hinv, Matrix.one_mul]

theorem wilsonDefectActionZ4_gaugeTransformZ4 {N : ℕ}
    (g : SiteZ4 → SUN N) (U : LinkField (SUN N)) :
    (HasFiniteWilsonActionZ4 (gaugeTransformZ4 g U) ↔ HasFiniteWilsonActionZ4 U) ∧
      wilsonDefectActionZ4 (gaugeTransformZ4 g U) = wilsonDefectActionZ4 U := by
  have hpt : plaquetteDefectZ4 (gaugeTransformZ4 g U) = plaquetteDefectZ4 U :=
    funext (plaquetteDefectZ4_gaugeTransformZ4 g U)
  exact ⟨by unfold HasFiniteWilsonActionZ4; rw [hpt],
    by unfold wilsonDefectActionZ4; rw [hpt]⟩

theorem gaugeTransformZ4_comp {G : Type*} [Group G]
    (h g : SiteZ4 → G) (U : LinkField G) :
    gaugeTransformZ4 h (gaugeTransformZ4 g U) =
      gaugeTransformZ4 (fun x => h x * g x) U := by
  funext ⟨x, μ⟩
  unfold gaugeTransformZ4; dsimp only; group

theorem gaugeTransformZ4_inv_cancel {G : Type*} [Group G]
    (g : SiteZ4 → G) (U : LinkField G) :
    gaugeTransformZ4 (fun x => (g x)⁻¹) (gaugeTransformZ4 g U) = U := by
  rw [gaugeTransformZ4_comp]
  funext ⟨x, μ⟩
  unfold gaugeTransformZ4; dsimp only; group

theorem isPureGaugeZ4_gaugeTransformZ4_iff {G : Type*} [Group G]
    (g : SiteZ4 → G) (U : LinkField G) :
    IsPureGaugeZ4 (gaugeTransformZ4 g U) ↔ IsPureGaugeZ4 U := by
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨fun x => (g x)⁻¹ * h x, ?_⟩
    have h1 := congrArg (gaugeTransformZ4 (fun x => (g x)⁻¹)) hh
    rwa [gaugeTransformZ4_inv_cancel, gaugeTransformZ4_comp] at h1
  · rintro ⟨h, rfl⟩
    exact ⟨fun x => g x * h x, gaugeTransformZ4_comp g h _⟩

theorem isStationaryWilsonZ4_gaugeTransformZ4_iff {N : ℕ}
    (g : SiteZ4 → SUN N) (U : LinkField (SUN N)) :
    IsStationaryWilsonZ4 (gaugeTransformZ4 g U) ↔ IsStationaryWilsonZ4 U := by
  suffices hdir : ∀ (h : SiteZ4 → SUN N) (V : LinkField (SUN N)),
      IsStationaryWilsonZ4 V → IsStationaryWilsonZ4 (gaugeTransformZ4 h V) by
    refine ⟨fun hs => ?_, hdir g U⟩
    have h1 := hdir (fun x => (g x)⁻¹) (gaugeTransformZ4 g U) hs
    rwa [gaugeTransformZ4_inv_cancel] at h1
  intro h V ⟨hfin, hderiv⟩
  refine ⟨(wilsonDefectActionZ4_gaugeTransformZ4 h V).1.mpr hfin, ?_⟩
  intro γ hγ0 ⟨S, hsupp⟩ hdiff
  let γ' (t : ℝ) : LinkField (SUN N) := gaugeTransformZ4 (fun x => (h x)⁻¹) (γ t)
  have hγ'0 : γ' 0 = V := by
    dsimp [γ']; rw [hγ0, gaugeTransformZ4_inv_cancel]
  have hsupp' : ∃ S' : Finset LinkZ4, ∀ t e, e ∉ S' → γ' t e = V e := by
    refine ⟨S, fun t ⟨x, μ⟩ he => ?_⟩
    dsimp [γ']
    rw [show gaugeTransformZ4 (fun x => (h x)⁻¹) (γ t) (x, μ) =
      (h x)⁻¹ * γ t (x, μ) * ((h (shiftSiteZ4 x μ))⁻¹)⁻¹ from rfl,
      hsupp t (x, μ) he]
    unfold gaugeTransformZ4; dsimp only; group
  have hdiff' : ∀ (e : LinkZ4) (i j : Fin N),
      DifferentiableAt ℝ (fun t => (γ' t e).1 i j) 0 := by
    intro ⟨x, μ⟩ i j
    have hentry : (fun t => (γ' t (x, μ)).1 i j) =
        fun t => ∑ k : Fin N, ∑ l : Fin N,
          ((h x)⁻¹).1 i k * (γ t (x, μ)).1 k l * (h (shiftSiteZ4 x μ)).1 l j := by
      funext t
      have hmul : γ' t (x, μ) = (h x)⁻¹ * γ t (x, μ) * h (shiftSiteZ4 x μ) := by
        change (h x)⁻¹ * γ t (x, μ) * ((h (shiftSiteZ4 x μ))⁻¹)⁻¹ = _
        rw [inv_inv]
      rw [hmul]
      change (((h x)⁻¹).1 * (γ t (x, μ)).1 * (h (shiftSiteZ4 x μ)).1) i j = _
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hentry]
    exact DifferentiableAt.fun_sum fun k _ =>
      DifferentiableAt.fun_sum fun l _ =>
        ((differentiableAt_const _).mul (hdiff (x, μ) k l)).mul (differentiableAt_const _)
  have hd := hderiv γ' hγ'0 hsupp' hdiff'
  have hact : (fun t => wilsonDefectActionZ4 (γ' t)) =
      fun t => wilsonDefectActionZ4 (γ t) :=
    funext fun t => (wilsonDefectActionZ4_gaugeTransformZ4 (fun x => (h x)⁻¹) (γ t)).2
  rwa [hact] at hd

def treeStepFwd {G : Type*} [Group G] (f : ℤ → G) : ℕ → G
  | 0 => 1
  | n + 1 => treeStepFwd f n * f (n : ℤ)

def treeStepBwd {G : Type*} [Group G] (f : ℤ → G) : ℕ → G
  | 0 => 1
  | n + 1 => treeStepBwd f n * (f (-(n + 1 : ℤ)))⁻¹

def treeIntTransport {G : Type*} [Group G] (f : ℤ → G) : ℤ → G
  | Int.ofNat n => treeStepFwd f n
  | Int.negSucc n => treeStepBwd f (n + 1)

/-- Explicit Manhattan spanning-tree parallel transport from `originSiteZ4` (`(0,0,0,0)`) to `x`
along axis `0`, then `1`, then `2`, then `3`. -/
def manhattanTreeZ4 {G : Type*} [Group G] (U : LinkField G) (x : SiteZ4) : G :=
  let x1 : SiteZ4 := Function.update originSiteZ4 0 (x 0)
  let x2 : SiteZ4 := Function.update x1 1 (x 1)
  let x3 : SiteZ4 := Function.update x2 2 (x 2)
  treeIntTransport (fun j => U (Function.update originSiteZ4 0 j, 0)) (x 0) *
    treeIntTransport (fun j => U (Function.update x1 1 j, 1)) (x 1) *
    treeIntTransport (fun j => U (Function.update x2 2 j, 2)) (x 2) *
    treeIntTransport (fun j => U (Function.update x3 3 j, 3)) (x 3)

/-- Based loop holonomy at `originSiteZ4` associated with each elementary link `e = (x, μ)` via
the Manhattan spanning tree: `T(0 → x) * U(x, μ) * T(0 → x + e_μ)⁻¹`. -/
def basedLinkHolonomyZ4 {G : Type*} [Group G] (U : LinkField G) (e : LinkZ4) : G :=
  gaugeTransformZ4 (manhattanTreeZ4 U) U e

/-- Spanning-tree reduction: every `SU(2)` link configuration `U` on `ℤ⁴` whose based link
holonomies at `originSiteZ4` commute pairwise is gauge-equivalent to a diagonal Cartan torus
configuration (`IsCartanTorusFieldZ4 U`). -/
theorem isCartanTorusFieldZ4_of_commuting_basedHolonomy
    {U : LinkField (SUN 2)}
    (hcomm : ∀ e₁ e₂ : LinkZ4,
      basedLinkHolonomyZ4 U e₁ * basedLinkHolonomyZ4 U e₂ =
        basedLinkHolonomyZ4 U e₂ * basedLinkHolonomyZ4 U e₁) :
    IsCartanTorusFieldZ4 U := by
  let V : LinkField (SUN 2) := gaugeTransformZ4 (manhattanTreeZ4 U) U
  by_cases hall : ∀ e : LinkZ4, ∑ c : Fin 3, su2Im c (V e) ^ 2 = 0
  · refine ⟨manhattanTreeZ4 U, fun e => ?_⟩
    have h0 := hall e
    rw [Fin.sum_univ_three] at h0
    exact ⟨by nlinarith [sq_nonneg (su2Im 0 (V e)), sq_nonneg (su2Im 2 (V e))],
           by nlinarith [sq_nonneg (su2Im 0 (V e)), sq_nonneg (su2Im 1 (V e))]⟩
  · rw [not_forall] at hall
    obtain ⟨e₀, he₀⟩ := hall
    let S2 : ℝ := ∑ c : Fin 3, su2Im c (V e₀) ^ 2
    have hS2_pos : 0 < S2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm he₀)
    let r : ℝ := Real.sqrt S2
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hS2_pos
    let u : Fin 3 → ℝ := fun c => su2Im c (V e₀) / r
    have hu_unit : ∑ c : Fin 3, u c ^ 2 = 1 := by
      dsimp [u, r]
      simp_rw [div_pow, ← Finset.sum_div, Real.sq_sqrt (le_of_lt hS2_pos)]
      exact div_self (ne_of_gt hS2_pos)
    let h₀ : SUN 2 := alignUnitVecSU2 u hu_unit
    have hV_im : ∀ c : Fin 3, su2Im c (h₀ * V e₀ * h₀⁻¹) = r * (![1, 0, 0] : Fin 3 → ℝ) c := by
      intro c
      rw [su2Adjoint_conj_im]
      have hv : (fun k => su2Im k (V e₀)) = fun k => r * u k := by
        funext k; dsimp [u]; rw [mul_div_cancel₀ _ (ne_of_gt hr_pos)]
      rw [hv, su2Adjoint_smul, su2Adjoint_alignUnitVecSU2 u hu_unit]
    have hA_diag : IsCartanDiagSU2 (h₀ * V e₀ * h₀⁻¹) := by
      refine ⟨?_, ?_⟩
      · rw [hV_im 1]; exact mul_zero r
      · rw [hV_im 2]; exact mul_zero r
    have hA_im0 : su2Im 0 (h₀ * V e₀ * h₀⁻¹) ≠ 0 := by
      rw [hV_im 0]; exact mul_ne_zero (ne_of_gt hr_pos) one_ne_zero
    refine ⟨fun x => h₀ * manhattanTreeZ4 U x, ?_⟩
    rw [← gaugeTransformZ4_comp]
    intro e
    have he_eq : gaugeTransformZ4 (fun _ => h₀) V e = h₀ * V e * h₀⁻¹ := rfl
    rw [he_eq]
    refine isCartanDiagSU2_of_comm_of_su2Im0_ne_zero hA_diag hA_im0 ?_
    have hc := hcomm e₀ e
    change V e₀ * V e = V e * V e₀ at hc
    calc (h₀ * V e₀ * h₀⁻¹) * (h₀ * V e * h₀⁻¹)
        = h₀ * (V e₀ * V e) * h₀⁻¹ := by group
      _ = h₀ * (V e * V e₀) * h₀⁻¹ := by rw [hc]
      _ = (h₀ * V e * h₀⁻¹) * (h₀ * V e₀ * h₀⁻¹) := by group

/-! ### Principal Plaquette Angles, Exact Stationarity `Q(sin θ) = 0`, and Monopole Current `j` -/

/-- Principal plaquette angle `θ_p ∈ (-π, π]` of `U` on `PlaquetteZ4`. -/
noncomputable def cartanPlaqAngleZ4 (U : LinkField (SUN 2)) (p : PlaquetteZ4) : ℝ :=
  cartanAngleSU2 (plaquetteHolonomyZ4 U p)

theorem isCartanDiagSU2_plaquetteHolonomyZ4 {U : LinkField (SUN 2)}
    (hU : IsInCartanTorusZ4 U) (p : PlaquetteZ4) :
    IsCartanDiagSU2 (plaquetteHolonomyZ4 U p) := by
  unfold plaquetteHolonomyZ4
  exact (((hU _).mul (hU _)).1.mul (hU _).inv).1.mul (hU _).inv |>.1

theorem plaquetteHolonomyZ4_eq_su2RotSUN_d1 {U : LinkField (SUN 2)}
    (hU : IsInCartanTorusZ4 U) (p : PlaquetteZ4) :
    plaquetteHolonomyZ4 U p = su2RotSUN 0 (d1Z4 (fun e => cartanAngleSU2 (U e)) p) := by
  rcases p with ⟨⟨x, μ, ν⟩, h⟩
  unfold plaquetteHolonomyZ4 d1Z4
  dsimp only
  conv_lhs =>
    rw [(eq_su2RotSUN_zero_cartanAngleSU2 (hU (x, μ))).1,
        (eq_su2RotSUN_zero_cartanAngleSU2 (hU (shiftSiteZ4 x μ, ν))).1,
        (eq_su2RotSUN_zero_cartanAngleSU2 (hU (shiftSiteZ4 x ν, μ))).1,
        (eq_su2RotSUN_zero_cartanAngleSU2 (hU (x, ν))).1,
        ← su2RotSUN_zero_neg, ← su2RotSUN_zero_neg,
        ← su2RotSUN_zero_add, ← su2RotSUN_zero_add, ← su2RotSUN_zero_add]
  rfl

theorem plaquetteDefectZ4_eq_one_sub_cos {U : LinkField (SUN 2)}
    (hU : IsInCartanTorusZ4 U) (p : PlaquetteZ4) :
    plaquetteDefectZ4 U p = 1 - Real.cos (cartanPlaqAngleZ4 U p) ∧
      su2Im 0 (plaquetteHolonomyZ4 U p) = Real.sin (cartanPlaqAngleZ4 U p) := by
  have hp := eq_su2RotSUN_zero_cartanAngleSU2 (isCartanDiagSU2_plaquetteHolonomyZ4 hU p)
  rw [plaquetteDefectZ4_su2_eq]
  exact ⟨by unfold cartanPlaqAngleZ4; rw [hp.2.1], hp.2.2⟩

/-- Jordan's cosine lower bound `x² ≤ (π² / 2) * (1 - cos x)` for all `|x| ≤ π`. -/
theorem sq_le_pi_sq_div_two_mul_one_sub_cos {x : ℝ} (hx : |x| ≤ Real.pi) :
    x ^ 2 ≤ (Real.pi ^ 2 / 2) * (1 - Real.cos x) := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (|x| / 2) ^ 2 := by
    have hcos : Real.cos x = Real.cos |x| := by
      rcases le_or_gt 0 x with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, Real.cos_neg]
    rw [hcos]
    have h2 : |x| = 2 * (|x| / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (|x| / 2)
    linarith
  have hhalf_nn : 0 ≤ |x| / 2 := by positivity
  have hhalf_le : |x| / 2 ≤ Real.pi / 2 := by linarith
  have hjord := Real.mul_le_sin hhalf_nn hhalf_le
  have hpos_pi : 0 < Real.pi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := ne_of_gt hpos_pi
  have hnn_lhs : 0 ≤ (2 / Real.pi) * (|x| / 2) := by positivity
  have hsq := pow_le_pow_left₀ hnn_lhs hjord 2
  rw [h1]
  have hrew : ((2 / Real.pi) * (|x| / 2)) ^ 2 = (1 / Real.pi ^ 2) * x ^ 2 := by
    field_simp [hpi0]; rw [sq_abs]
  rw [hrew] at hsq
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos hpos_pi
  have hm := mul_le_mul_of_nonneg_left hsq (le_of_lt hpi2_pos)
  have hcancel : Real.pi ^ 2 * ((1 / Real.pi ^ 2) * x ^ 2) = x ^ 2 := by
    field_simp [hpi0]
  rw [hcancel] at hm
  linarith

theorem summable_sq_cartanPlaqAngleZ4 {U : LinkField (SUN 2)}
    (hU : IsInCartanTorusZ4 U) (hfin : HasFiniteWilsonActionZ4 U) :
    Summable (fun p : PlaquetteZ4 => cartanPlaqAngleZ4 U p ^ 2) ∧
      (∑' p : PlaquetteZ4, cartanPlaqAngleZ4 U p ^ 2) ≤
        (Real.pi ^ 2 / 2) * wilsonDefectActionZ4 U ∧
      Summable (fun p : PlaquetteZ4 => Real.sin (cartanPlaqAngleZ4 U p) ^ 2) := by
  have hdom : Summable (fun p : PlaquetteZ4 => (Real.pi ^ 2 / 2) * plaquetteDefectZ4 U p) :=
    hfin.mul_left _
  have hle : ∀ p : PlaquetteZ4,
      cartanPlaqAngleZ4 U p ^ 2 ≤ (Real.pi ^ 2 / 2) * plaquetteDefectZ4 U p := fun p => by
    rw [(plaquetteDefectZ4_eq_one_sub_cos hU p).1]
    exact sq_le_pi_sq_div_two_mul_one_sub_cos (cartanAngleSU2_bounds _).2.2
  have hsum : Summable (fun p : PlaquetteZ4 => cartanPlaqAngleZ4 U p ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle hdom
  have htsum : (∑' p : PlaquetteZ4, cartanPlaqAngleZ4 U p ^ 2) ≤
      (Real.pi ^ 2 / 2) * wilsonDefectActionZ4 U := by
    calc (∑' p : PlaquetteZ4, cartanPlaqAngleZ4 U p ^ 2)
        ≤ ∑' p : PlaquetteZ4, (Real.pi ^ 2 / 2) * plaquetteDefectZ4 U p :=
          Summable.tsum_le_tsum hle hsum hdom
      _ = (Real.pi ^ 2 / 2) * wilsonDefectActionZ4 U := by
          unfold wilsonDefectActionZ4; exact tsum_mul_left
  have hsin : Summable (fun p : PlaquetteZ4 => Real.sin (cartanPlaqAngleZ4 U p) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun p => by
        have habs : |Real.sin (cartanPlaqAngleZ4 U p)| ≤ |cartanPlaqAngleZ4 U p| :=
          Real.abs_sin_le_abs
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rwa [sq_abs, sq_abs] at hsq)
      hsum
  exact ⟨hsum, htsum, hsin⟩

/-- On any exact stationary diagonal Cartan torus configuration `U`, `sin θ` is coclosed
(`d1StarZ4 (sin θ) = 0`) and hence `(I - P)(sin θ) = closedProjOperatorPlaqZ4 (sin θ) = 0`. -/
theorem d1StarZ4_sin_cartanPlaqAngleZ4_of_stationary {U : LinkField (SUN 2)}
    (hU : IsInCartanTorusZ4 U) (hstat : IsStationaryWilsonZ4 U) (e : LinkZ4) :
    d1StarZ4 (fun p => Real.sin (cartanPlaqAngleZ4 U p)) e = 0 := by
  rcases e with ⟨x₀, μ₀⟩
  have hel := sum_star_su2Im_eq_zero hstat x₀ μ₀ 0
  unfold d1StarZ4
  dsimp only
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ₀),
      extPlaqZ4_self, extPlaqZ4_self, sub_self, zero_add]
  have hmatch : ∀ ν ∈ Finset.univ.erase μ₀,
      extPlaqZ4 (fun p => Real.sin (cartanPlaqAngleZ4 U p)) x₀ μ₀ ν -
        extPlaqZ4 (fun p => Real.sin (cartanPlaqAngleZ4 U p)) (unShiftSiteZ4 x₀ ν) μ₀ ν =
      su2Im 0 (orientedPlaquetteZ4 U x₀ μ₀ ν) + su2Im 0 (backwardPlaquetteZ4 U x₀ μ₀ ν) := by
    intro ν hν
    have hne : ν ≠ μ₀ := (Finset.mem_erase.mp hν).1
    let y := unShiftSiteZ4 x₀ ν
    have hy_sh : shiftSiteZ4 y ν = x₀ := shiftSiteZ4_unShiftSiteZ4 x₀ ν
    rcases lt_or_gt_of_ne hne.symm with hlt | hgt
    · rw [extPlaqZ4_of_lt _ _ hlt, extPlaqZ4_of_lt _ _ hlt,
          ← (plaquetteDefectZ4_eq_one_sub_cos hU ⟨(x₀, μ₀, ν), hlt⟩).2,
          ← (plaquetteDefectZ4_eq_one_sub_cos hU ⟨(y, μ₀, ν), hlt⟩).2]
      have hor : orientedPlaquetteZ4 U x₀ μ₀ ν = plaquetteHolonomyZ4 U ⟨(x₀, μ₀, ν), hlt⟩ := rfl
      have hbwd : backwardPlaquetteZ4 U x₀ μ₀ ν = (plaquetteHolonomyZ4 U ⟨(y, μ₀, ν), hlt⟩)⁻¹ := by
        unfold backwardPlaquetteZ4 plaquetteHolonomyZ4
        dsimp only
        change U (x₀, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹ * U (y, ν) =
          (U (y, μ₀) * U (shiftSiteZ4 y μ₀, ν) * (U (shiftSiteZ4 y ν, μ₀))⁻¹ * (U (y, ν))⁻¹)⁻¹
        rw [hy_sh]
        have c1 := hU (x₀, μ₀)
        have c2 := (hU (shiftSiteZ4 y μ₀, ν)).inv
        have c3 := (hU (y, μ₀)).inv
        have c4 := hU (y, ν)
        have hrw_rhs : (U (y, μ₀) * U (shiftSiteZ4 y μ₀, ν) * (U (x₀, μ₀))⁻¹ * (U (y, ν))⁻¹)⁻¹ =
            U (y, ν) * U (x₀, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹ := by group
        rw [hrw_rhs, (c4.mul c1).2.2]
        have hcomm23 : ((U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹) * U (y, ν) =
            U (y, ν) * ((U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹) :=
          ((c2.mul c3).1.mul c4).2.2
        calc U (x₀, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹ * U (y, ν)
            = U (x₀, μ₀) * (((U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹) * U (y, ν)) := by group
          _ = U (x₀, μ₀) * (U (y, ν) * ((U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹)) := by rw [hcomm23]
          _ = U (x₀, μ₀) * U (y, ν) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹ := by group
      rw [hor, hbwd, su2Im_inv]; ring
    · rw [extPlaqZ4_swap _ _ ν μ₀, extPlaqZ4_swap _ _ ν μ₀,
          extPlaqZ4_of_lt _ _ hgt, extPlaqZ4_of_lt _ _ hgt,
          ← (plaquetteDefectZ4_eq_one_sub_cos hU ⟨(x₀, ν, μ₀), hgt⟩).2,
          ← (plaquetteDefectZ4_eq_one_sub_cos hU ⟨(y, ν, μ₀), hgt⟩).2]
      have hor : orientedPlaquetteZ4 U x₀ μ₀ ν = (plaquetteHolonomyZ4 U ⟨(x₀, ν, μ₀), hgt⟩)⁻¹ := by
        unfold orientedPlaquetteZ4 plaquetteHolonomyZ4
        dsimp only; group
      have hbwd : backwardPlaquetteZ4 U x₀ μ₀ ν = plaquetteHolonomyZ4 U ⟨(y, ν, μ₀), hgt⟩ := by
        unfold backwardPlaquetteZ4 plaquetteHolonomyZ4
        dsimp only
        change U (x₀, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹ * U (y, ν) =
          U (y, ν) * U (shiftSiteZ4 y ν, μ₀) * (U (shiftSiteZ4 y μ₀, ν))⁻¹ * (U (y, μ₀))⁻¹
        rw [hy_sh]
        have c1 := (hU (x₀, μ₀)).mul ((hU (shiftSiteZ4 y μ₀, ν)).inv) |>.1
        have c2 := c1.mul (hU (y, μ₀)).inv |>.1
        rw [(c2.mul (hU (y, ν))).2.2]; group
      rw [hor, hbwd, su2Im_inv]; ring
  rw [Finset.sum_congr rfl hmatch, hel]

theorem closedProjOperatorPlaqZ4_sin_eq_zero_of_stationary {U : LinkField (SUN 2)}
    (hU : IsInCartanTorusZ4 U) (hstat : IsStationaryWilsonZ4 U) (q : PlaquetteZ4) :
    closedProjOperatorPlaqZ4 (fun p => Real.sin (cartanPlaqAngleZ4 U p)) q = 0 := by
  unfold closedProjOperatorPlaqZ4
  rw [projOperatorPlaqZ4_eq_self_of_d1StarZ4_eq_zero
      (summable_sq_cartanPlaqAngleZ4 hU hstat.1).2.2
      (d1StarZ4_sin_cartanPlaqAngleZ4_of_stationary hU hstat),
      sub_self]

/-- Integer plaquette winding cochain `k_p ∈ ℤ` satisfying `θ_p = (d₁ α)_p + 2π k_p`. -/
noncomputable def cartanPlaqWindingZ4 (U : LinkField (SUN 2))
    (hU : IsInCartanTorusZ4 U) (p : PlaquetteZ4) : ℤ :=
  Classical.choose (exists_int_of_su2RotSUN_zero_eq
    ((eq_su2RotSUN_zero_cartanAngleSU2 (isCartanDiagSU2_plaquetteHolonomyZ4 hU p)).1.symm.trans
      (plaquetteHolonomyZ4_eq_su2RotSUN_d1 hU p)))

theorem cartanPlaqAngleZ4_eq_d1_add_two_pi_winding {U : LinkField (SUN 2)}
    (hU : IsInCartanTorusZ4 U) (p : PlaquetteZ4) :
    cartanPlaqAngleZ4 U p =
      d1Z4 (fun e => cartanAngleSU2 (U e)) p +
        2 * Real.pi * (cartanPlaqWindingZ4 U hU p : ℝ) :=
  Classical.choose_spec (exists_int_of_su2RotSUN_zero_eq
    ((eq_su2RotSUN_zero_cartanAngleSU2 (isCartanDiagSU2_plaquetteHolonomyZ4 hU p)).1.symm.trans
      (plaquetteHolonomyZ4_eq_su2RotSUN_d1 hU p)))

/-- Integer monopole 3-current `j = d₂ k : Cube3Z4 → ℤ` of a diagonal Cartan link configuration. -/
noncomputable def cartanMonopoleCurrentZ4 (U : LinkField (SUN 2))
    (hU : IsInCartanTorusZ4 U) : Cube3Z4 → ℤ :=
  d2Z4 (cartanPlaqWindingZ4 U hU)

/-- Exact identity `d₂(θ / (2π))(c) = j(c)` on every 3-cube `c ∈ Cube3Z4`. -/
theorem d2Z4_cartanPlaqAngle_div_two_pi {U : LinkField (SUN 2)}
    (hU : IsInCartanTorusZ4 U) (c : Cube3Z4) :
    d2Z4 (fun p => cartanPlaqAngleZ4 U p / (2 * Real.pi)) c =
      (cartanMonopoleCurrentZ4 U hU c : ℝ) := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hpt : (fun p => cartanPlaqAngleZ4 U p / (2 * Real.pi)) =
      fun p => d1Z4 (fun e => cartanAngleSU2 (U e) / (2 * Real.pi)) p +
        (cartanPlaqWindingZ4 U hU p : ℝ) := by
    funext p
    rw [cartanPlaqAngleZ4_eq_d1_add_two_pi_winding hU p]
    rcases p with ⟨⟨x, μ, ν⟩, h⟩
    unfold d1Z4; dsimp only
    field_simp [hpi]
  rw [hpt]
  have hd1 := d2Z4_d1Z4 (fun e => cartanAngleSU2 (U e) / (2 * Real.pi)) c
  unfold cartanMonopoleCurrentZ4
  rw [d2Z4_eq_faces] at hd1 ⊢
  rw [d2Z4_eq_faces (cartanPlaqWindingZ4 U hU)]
  push_cast
  linarith

/-- Finite support of the integer monopole current `cartanMonopoleCurrentZ4 U hU` whenever
`HasFiniteWilsonActionZ4 U`. -/
theorem exists_finset_support_cartanMonopoleCurrentZ4 {U : LinkField (SUN 2)}
    (hU : IsInCartanTorusZ4 U) (hfin : HasFiniteWilsonActionZ4 U) :
    ∃ C : Finset Cube3Z4, ∀ c ∉ C, cartanMonopoleCurrentZ4 U hU c = 0 := by
  have hθ2 := (summable_sq_cartanPlaqAngleZ4 hU hfin).1
  let BigP : Set PlaquetteZ4 := {p : PlaquetteZ4 | Real.pi / 4 ≤ |cartanPlaqAngleZ4 U p|}
  have hBigP_fin : BigP.Finite := by
    by_contra hinf
    change BigP.Infinite at hinf
    obtain ⟨M, hM⟩ : ∃ M : ℕ, (∑' p : PlaquetteZ4, cartanPlaqAngleZ4 U p ^ 2) <
        (M : ℝ) * (Real.pi / 4) ^ 2 := by
      have hpos : 0 < (Real.pi / 4) ^ 2 := by positivity
      obtain ⟨M, hM⟩ := exists_nat_gt ((∑' p : PlaquetteZ4, cartanPlaqAngleZ4 U p ^ 2) / (Real.pi / 4) ^ 2)
      exact ⟨M, (div_lt_iff₀ hpos).mp hM⟩
    obtain ⟨F, hFB, hcard⟩ := hinf.exists_subset_card_eq M
    have hsum_le : (∑ p ∈ F, cartanPlaqAngleZ4 U p ^ 2) ≤
        ∑' p : PlaquetteZ4, cartanPlaqAngleZ4 U p ^ 2 :=
      hθ2.sum_le_tsum F fun _ _ => sq_nonneg _
    have hsum_ge : (M : ℝ) * (Real.pi / 4) ^ 2 ≤ ∑ p ∈ F, cartanPlaqAngleZ4 U p ^ 2 := by
      have h1 := Finset.sum_le_sum fun p hp => by
        have hge : Real.pi / 4 ≤ |cartanPlaqAngleZ4 U p| := hFB hp
        have hsq := pow_le_pow_left₀ (by positivity) hge 2
        rwa [sq_abs] at hsq
      simp only [Finset.sum_const, hcard, nsmul_eq_mul] at h1
      exact h1
    linarith
  let cubesNearSite (x : SiteZ4) : Finset Cube3Z4 :=
    Finset.univ.biUnion fun t : Cube3Idx =>
      ({(x, t)} : Finset Cube3Z4) ∪
        (Finset.univ.image fun α : Fin 4 => ((unShiftSiteZ4 x α, t) : Cube3Z4))
  let C : Finset Cube3Z4 := hBigP_fin.toFinset.biUnion fun p => cubesNearSite p.1.1
  refine ⟨C, fun c hc => ?_⟩
  have hface_in : ∀ f ∈ ({cubeFace_bc_hi c, cubeFace_bc_lo c, cubeFace_ac_hi c,
      cubeFace_ac_lo c, cubeFace_ab_hi c, cubeFace_ab_lo c} : Finset PlaquetteZ4),
      |cartanPlaqAngleZ4 U f| < Real.pi / 4 := by
    intro f hf
    by_contra hge
    rw [not_lt] at hge
    have hf_big : f ∈ hBigP_fin.toFinset := hBigP_fin.mem_toFinset.mpr hge
    apply hc
    refine Finset.mem_biUnion.mpr ⟨f, hf_big, ?_⟩
    dsimp only [cubesNearSite]
    refine Finset.mem_biUnion.mpr ⟨c.2, Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases c with ⟨x, ⟨⟨a, b, d⟩, hab, hbd⟩⟩
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩)
      dsimp [cubeFace_bc_hi, mkPlaq]; rw [unShiftSiteZ4_shiftSiteZ4]
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, ?_⟩)
      dsimp [cubeFace_ac_hi, mkPlaq]; rw [unShiftSiteZ4_shiftSiteZ4]
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, ?_⟩)
      dsimp [cubeFace_ab_hi, mkPlaq]; rw [unShiftSiteZ4_shiftSiteZ4]
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl)
  have hd2 := d2Z4_cartanPlaqAngle_div_two_pi hU c
  rw [d2Z4_eq_faces] at hd2
  have h1 := abs_lt.mp (hface_in (cubeFace_bc_hi c) (by simp))
  have h2 := abs_lt.mp (hface_in (cubeFace_bc_lo c) (by simp))
  have h3 := abs_lt.mp (hface_in (cubeFace_ac_hi c) (by simp))
  have h4 := abs_lt.mp (hface_in (cubeFace_ac_lo c) (by simp))
  have h5 := abs_lt.mp (hface_in (cubeFace_ab_hi c) (by simp))
  have h6 := abs_lt.mp (hface_in (cubeFace_ab_lo c) (by simp))
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hlt1 : |(cartanMonopoleCurrentZ4 U hU c : ℝ)| < 1 := by
    rw [← hd2, abs_lt]
    have hdiv_sum :
        ((cartanPlaqAngleZ4 U (cubeFace_bc_hi c) / (2 * Real.pi) -
          cartanPlaqAngleZ4 U (cubeFace_bc_lo c) / (2 * Real.pi)) -
         (cartanPlaqAngleZ4 U (cubeFace_ac_hi c) / (2 * Real.pi) -
          cartanPlaqAngleZ4 U (cubeFace_ac_lo c) / (2 * Real.pi))) +
        (cartanPlaqAngleZ4 U (cubeFace_ab_hi c) / (2 * Real.pi) -
          cartanPlaqAngleZ4 U (cubeFace_ab_lo c) / (2 * Real.pi)) =
        (((cartanPlaqAngleZ4 U (cubeFace_bc_hi c) - cartanPlaqAngleZ4 U (cubeFace_bc_lo c)) -
          (cartanPlaqAngleZ4 U (cubeFace_ac_hi c) - cartanPlaqAngleZ4 U (cubeFace_ac_lo c))) +
         (cartanPlaqAngleZ4 U (cubeFace_ab_hi c) - cartanPlaqAngleZ4 U (cubeFace_ab_lo c))) /
          (2 * Real.pi) := by ring
    rw [hdiv_sum]
    exact ⟨by rw [lt_div_iff₀ hpi_pos]; linarith,
           by rw [div_lt_iff₀ hpi_pos]; linarith⟩
  have hj_lt : -1 < cartanMonopoleCurrentZ4 U hU c ∧ cartanMonopoleCurrentZ4 U hU c < 1 := by
    rcases abs_lt.mp hlt1 with ⟨hl, hr⟩
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  omega

end TruthMines.Results.YangMills4DStationaryGap
