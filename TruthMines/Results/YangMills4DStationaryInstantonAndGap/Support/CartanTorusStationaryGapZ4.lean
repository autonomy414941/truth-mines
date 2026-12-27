/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.CartanGreenProjectorZ4
public import TruthMines.Results.YangMills4DStationaryGap.StationaryMinimum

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

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support

open TruthMines.Results.YangMills4DStationaryGap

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

/-! ## Section 2: Cycle-Free Integer Monopole 3-Current Hodge–Coulomb Gap on `ℤ⁴` -/

/-- The 4 elementary 3-cube orientations indexed by their missing axis `α : Fin 4`:
`0 ↦ (1, 2, 3)`, `1 ↦ (0, 2, 3)`, `2 ↦ (0, 1, 3)`, `3 ↦ (0, 1, 2)`. -/
def cube3IdxOfMissing : Fin 4 → Cube3Idx
  | 0 => ⟨(1, 2, 3), by decide⟩
  | 1 => ⟨(0, 2, 3), by decide⟩
  | 2 => ⟨(0, 1, 3), by decide⟩
  | 3 => ⟨(0, 1, 2), by decide⟩

def missingOfCube3Idx (t : Cube3Idx) : Fin 4 :=
  if t.1.1 ≠ 0 then 0 else if t.1.2.1 ≠ 1 then 1 else if t.1.2.2 ≠ 2 then 2 else 3

theorem missingOfCube3Idx_cube3IdxOfMissing (α : Fin 4) :
    missingOfCube3Idx (cube3IdxOfMissing α) = α := by
  fin_cases α <;> decide

theorem cube3IdxOfMissing_missingOfCube3Idx (t : Cube3Idx) :
    cube3IdxOfMissing (missingOfCube3Idx t) = t := by
  rcases t with ⟨⟨a, b, c⟩, h1, h2⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> revert h1 h2 <;> decide

def cube3IdxEquivFin4 : Cube3Idx ≃ Fin 4 where
  toFun := missingOfCube3Idx
  invFun := cube3IdxOfMissing
  left_inv := cube3IdxOfMissing_missingOfCube3Idx
  right_inv := missingOfCube3Idx_cube3IdxOfMissing

def dualSignFin4 (α : Fin 4) : ℤ :=
  if α.val % 2 = 0 then 1 else -1

theorem dualSignFin4_sq (α : Fin 4) : dualSignFin4 α * dualSignFin4 α = 1 := by
  fin_cases α <;> decide

/-- Dual integer vector flux `J(x, α) = (-1)^α j(x, cube3IdxOfMissing α)` on `ℤ⁴`. -/
def dualFluxZ4 (j : Cube3Z4 → ℤ) (x : SiteZ4) (α : Fin 4) : ℤ :=
  dualSignFin4 α * j (x, cube3IdxOfMissing α)

theorem dualFluxZ4_inv (j : Cube3Z4 → ℤ) (c : Cube3Z4) :
    j c = dualSignFin4 (missingOfCube3Idx c.2) * dualFluxZ4 j c.1 (missingOfCube3Idx c.2) := by
  unfold dualFluxZ4
  rw [cube3IdxOfMissing_missingOfCube3Idx, ← mul_assoc, dualSignFin4_sq, one_mul]

theorem shiftSiteZ4_comm_all (x : SiteZ4) (μ ν : Fin 4) :
    shiftSiteZ4 (shiftSiteZ4 x μ) ν = shiftSiteZ4 (shiftSiteZ4 x ν) μ := by
  ext κ
  by_cases hμν : μ = ν
  · subst hμν; rfl
  · by_cases hκν : κ = ν
    · subst hκν; simp [shiftSiteZ4, hμν, Ne.symm hμν]
    · by_cases hκμ : κ = μ
      · subst hκμ; simp [shiftSiteZ4, hκν, Ne.symm hμν]
      · simp [shiftSiteZ4, hκν, hκμ]

/-- Kirchhoff current conservation `∑_α (J(x + e_α, α) - J(x, α)) = 0` for any integer 3-current
`j` satisfying `(j c : ℝ) = d2Z4 w c` (`d₃ ∘ d₂ = 0`). -/
theorem kirchhoff_dualFluxZ4_of_eq_d2Z4 {w : PlaquetteZ4 → ℝ} {j : Cube3Z4 → ℤ}
    (hd2 : ∀ c : Cube3Z4, d2Z4 w c = (j c : ℝ)) (x : SiteZ4) :
    (∑ α : Fin 4, (dualFluxZ4 j (shiftSiteZ4 x α) α - dualFluxZ4 j x α)) = 0 := by
  suffices hreal : ((∑ α : Fin 4, (dualFluxZ4 j (shiftSiteZ4 x α) α - dualFluxZ4 j x α) : ℤ) : ℝ) = 0 by
    exact_mod_cast hreal
  push_cast
  rw [Fin.sum_univ_four]
  unfold dualFluxZ4
  push_cast
  simp only [← hd2, dualSignFin4, cube3IdxOfMissing, d2Z4_eq_faces]
  dsimp only [cubeFace_bc_hi, cubeFace_bc_lo, cubeFace_ac_hi, cubeFace_ac_lo,
    cubeFace_ab_hi, cubeFace_ab_lo, mkPlaq]
  have c01 := shiftSiteZ4_comm_all x 0 1
  have c02 := shiftSiteZ4_comm_all x 0 2
  have c03 := shiftSiteZ4_comm_all x 0 3
  have c12 := shiftSiteZ4_comm_all x 1 2
  have c13 := shiftSiteZ4_comm_all x 1 3
  have c23 := shiftSiteZ4_comm_all x 2 3
  rw [← c01, ← c02, ← c03, ← c12, ← c13, ← c23]
  norm_num
  ring

/-- Zero net flux along each coordinate axis `α : Fin 4` for any finitely supported Kirchhoff-conserved
dual vector field `J : SiteZ4 → Fin 4 → ℤ`. -/
theorem sum_dualFlux_eq_zero_of_kirchhoff {J : SiteZ4 → Fin 4 → ℤ} {S₀ : Finset SiteZ4}
    (hsupp : ∀ x ∉ S₀, ∀ κ : Fin 4, J x κ = 0)
    (hkirch : ∀ x : SiteZ4, (∑ κ : Fin 4, (J (shiftSiteZ4 x κ) κ - J x κ)) = 0)
    (α : Fin 4) :
    (∑ x ∈ S₀, J x α) = 0 := by
  let S₁ : Finset SiteZ4 :=
    S₀ ∪ Finset.univ.biUnion fun κ : Fin 4 =>
      (S₀.image fun x => shiftSiteZ4 x κ) ∪ (S₀.image fun x => unShiftSiteZ4 x κ)
  have hS01 : S₀ ⊆ S₁ := Finset.subset_union_left
  have hunShift_mem : ∀ y ∈ S₀, ∀ β : Fin 4, unShiftSiteZ4 y β ∈ S₁ := fun y hy β =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨β, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)⟩)
  have hterm_β : ∀ β : Fin 4,
      (∑ x ∈ S₁, (x α) * (J (shiftSiteZ4 x β) β - J x β)) =
        if β = α then -(∑ x ∈ S₀, J x α) else 0 := by
    intro β
    have hsplit : (∑ x ∈ S₁, (x α) * (J (shiftSiteZ4 x β) β - J x β)) =
        (∑ x ∈ S₁, (x α) * J (shiftSiteZ4 x β) β) - (∑ x ∈ S₁, (x α) * J x β) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit]
    have hr2 : (∑ x ∈ S₁, (x α) * J x β) = ∑ x ∈ S₀, (x α) * J x β :=
      (Finset.sum_subset hS01 fun x _ hx0 => by rw [hsupp x hx0 β, mul_zero]).symm
    have hr1 : (∑ x ∈ S₁, (x α) * J (shiftSiteZ4 x β) β) =
        ∑ y ∈ S₀, ((unShiftSiteZ4 y β) α) * J y β := by
      let S_im : Finset SiteZ4 := S₀.image fun y => unShiftSiteZ4 y β
      have him_sub : S_im ⊆ S₁ := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact hunShift_mem y hy β
      rw [← Finset.sum_subset him_sub fun x _ hnot => by
        have hsh_not : shiftSiteZ4 x β ∉ S₀ := fun hmem =>
          hnot (Finset.mem_image.mpr ⟨shiftSiteZ4 x β, hmem, unShiftSiteZ4_shiftSiteZ4 x β⟩)
        rw [hsupp (shiftSiteZ4 x β) hsh_not β, mul_zero]]
      have hinj : ∀ y₁ ∈ S₀, ∀ y₂ ∈ S₀, unShiftSiteZ4 y₁ β = unShiftSiteZ4 y₂ β → y₁ = y₂ := by
        intro y₁ _ y₂ _ h
        have h1 := congrArg (fun z => shiftSiteZ4 z β) h
        simpa [shiftSiteZ4_unShiftSiteZ4] using h1
      dsimp [S_im]
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun y _ => by rw [shiftSiteZ4_unShiftSiteZ4]
    rw [hr1, hr2, ← Finset.sum_sub_distrib]
    by_cases hβα : β = α
    · subst hβα
      simp only [↓reduceIte]
      have hcoord : ∀ y ∈ S₀, ((unShiftSiteZ4 y β) β) * J y β - (y β) * J y β = -J y β := by
        intro y _
        have hc : (unShiftSiteZ4 y β) β = y β - 1 := by simp [unShiftSiteZ4]
        rw [hc]; ring
      rw [Finset.sum_congr rfl hcoord, Finset.sum_neg_distrib]
    · simp only [hβα, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hc : (unShiftSiteZ4 y β) α = y α := by
        simp [unShiftSiteZ4, Function.update_of_ne (Ne.symm hβα)]
      rw [hc, sub_self]
  have hzero : (∑ x ∈ S₁, (x α) * ∑ β : Fin 4, (J (shiftSiteZ4 x β) β - J x β)) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [hkirch x, mul_zero]
  have hswap : (∑ x ∈ S₁, (x α) * ∑ β : Fin 4, (J (shiftSiteZ4 x β) β - J x β)) =
      ∑ β : Fin 4, ∑ x ∈ S₁, (x α) * (J (shiftSiteZ4 x β) β - J x β) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap] at hzero
  simp_rw [hterm_β] at hzero
  simp at hzero
  omega

/-- Massless Coulomb self-energy `∑_{c₁, c₂ ∈ C, c₁.2 = c₂.2} j(c₁) j(c₂) G(c₁.1 - c₂.1)` of an
integer 3-current `j` supported in `C : Finset Cube3Z4`. -/
noncomputable def coulombEnergyZ4 (C : Finset Cube3Z4) (j : Cube3Z4 → ℤ) : ℝ :=
  ∑ c₁ ∈ C, ∑ c₂ ∈ C,
    if c₁.2 = c₂.2 then (j c₁ : ℝ) * (j c₂ : ℝ) * greenZ4 (subSiteZ4 c₁.1 c₂.1) else 0

noncomputable def coulombEnergyEpsZ4 (ε : ℝ) (C : Finset Cube3Z4) (j : Cube3Z4 → ℤ) : ℝ :=
  ∑ c₁ ∈ C, ∑ c₂ ∈ C,
    if c₁.2 = c₂.2 then (j c₁ : ℝ) * (j c₂ : ℝ) * greenEpsZ4 ε (subSiteZ4 c₁.1 c₂.1) else 0

/-- Single-orientation `ℓ²` adjoint pairing `⟨σ, d₂* (g · e_{t₀})⟩ = ⟨(d₂ σ)_{·, t₀}, g⟩`. -/
theorem tsum_mul_d2StarZ4_singleIdx_l2
    {σ : PlaquetteZ4 → ℝ} (hσ : Summable (fun p => σ p ^ 2))
    (t₀ : Cube3Idx) {g : SiteZ4 → ℝ} (hg : Summable (fun x => g x ^ 2)) :
    let Φ : Cube3Z4 → ℝ := fun c => if c.2 = t₀ then g c.1 else 0
    Summable (fun p : PlaquetteZ4 => d2StarZ4 Φ p ^ 2) ∧
      Summable (fun x : SiteZ4 => d2Z4 σ (x, t₀) * g x) ∧
      (∑' p : PlaquetteZ4, σ p * d2StarZ4 Φ p) = ∑' x : SiteZ4, d2Z4 σ (x, t₀) * g x := by
  intro Φ
  rcases t₀ with ⟨⟨a, b, d⟩, h1, h2⟩
  dsimp only at h1 h2
  have h13 : a < d := lt_trans h1 h2
  have hσ_pl (μ ν : Fin 4) (hμν : μ < ν) :
      Summable (fun x : SiteZ4 => σ ⟨(x, μ, ν), hμν⟩ ^ 2) :=
    ((summable_plaq_iff_planes (fun _ => sq_nonneg _)).mp hσ) ⟨(μ, ν), hμν⟩
  have hg_sh (κ : Fin 4) : Summable (fun x : SiteZ4 => g (unShiftSiteZ4 x κ) ^ 2) :=
    hg.comp_injective (shiftEquivZ4 κ).symm.injective
  have hg_diff (κ : Fin 4) : Summable (fun x : SiteZ4 => (g (unShiftSiteZ4 x κ) - g x) ^ 2) :=
    summable_sq_sub (hg_sh κ) hg
  -- Explicit formula for `d2StarZ4 Φ` on each plane `(x, μ < ν)`:
  have hd2s_eval : ∀ (x : SiteZ4) (μ ν : Fin 4) (hμν : μ < ν),
      d2StarZ4 Φ ⟨(x, μ, ν), hμν⟩ =
        if (μ, ν) = (b, d) then g (unShiftSiteZ4 x a) - g x
        else if (μ, ν) = (a, d) then -(g (unShiftSiteZ4 x b) - g x)
        else if (μ, ν) = (a, b) then g (unShiftSiteZ4 x d) - g x
        else 0 := by
    intro x μ ν hμν
    unfold d2StarZ4
    rw [Fin.sum_univ_four]
    dsimp only [Φ]
    fin_cases a <;> fin_cases b <;> fin_cases d <;>
      (try exact absurd h1 (by decide)) <;>
      (try exact absurd h2 (by decide)) <;>
      fin_cases μ <;> fin_cases ν <;>
      (try exact absurd hμν (by decide)) <;>
      simp [extCube3Z4, mkCube3] <;> ring
  have hd2s_l2 : Summable (fun p : PlaquetteZ4 => d2StarZ4 Φ p ^ 2) := by
    rw [summable_plaq_iff_planes (fun _ => sq_nonneg _)]
    rintro ⟨⟨μ, ν⟩, hμν⟩
    unfold plaqEquivSitePairZ4; dsimp only [Equiv.coe_fn_symm_mk]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => ?_)
      (((hg_diff a).add (hg_diff b)).add (hg_diff d))
    rw [hd2s_eval x μ ν hμν]
    split_ifs <;> nlinarith [sq_nonneg (g (unShiftSiteZ4 x a) - g x),
      sq_nonneg (g (unShiftSiteZ4 x b) - g x), sq_nonneg (g (unShiftSiteZ4 x d) - g x)]
  have hd2σ_l2 : Summable (fun x : SiteZ4 => d2Z4 σ (x, ⟨(a, b, d), h1, h2⟩) ^ 2) := by
    have hpt : (fun x : SiteZ4 => d2Z4 σ (x, ⟨(a, b, d), h1, h2⟩) ^ 2) =
        fun x => (((σ ⟨(shiftSiteZ4 x a, b, d), h2⟩ - σ ⟨(x, b, d), h2⟩) -
          (σ ⟨(shiftSiteZ4 x b, a, d), h13⟩ - σ ⟨(x, a, d), h13⟩)) +
          (σ ⟨(shiftSiteZ4 x d, a, b), h1⟩ - σ ⟨(x, a, b), h1⟩)) ^ 2 := by
      funext x; rw [d2Z4_eq_faces]; rfl
    rw [hpt]
    exact summable_sq_add
      (summable_sq_sub
        (summable_sq_sub ((hσ_pl b d h2).comp_injective (shiftEquivZ4 a).injective) (hσ_pl b d h2))
        (summable_sq_sub ((hσ_pl a d h13).comp_injective (shiftEquivZ4 b).injective) (hσ_pl a d h13)))
      (summable_sq_sub ((hσ_pl a b h1).comp_injective (shiftEquivZ4 d).injective) (hσ_pl a b h1))
  have hrhs_sum := (tsum_mul_abs_le_sqrt_tsum_sq hd2σ_l2 hg).2.1
  refine ⟨hd2s_l2, hrhs_sum, ?_⟩
  have hlhs_sum := (tsum_mul_abs_le_sqrt_tsum_sq hσ hd2s_l2).2.1
  rw [tsum_plaq_eq_sum_planes hlhs_sum]
  have hshift_adj : ∀ (μ ν κ : Fin 4) (hμν : μ < ν),
      Summable (fun x : SiteZ4 => (σ ⟨(shiftSiteZ4 x κ, μ, ν), hμν⟩ - σ ⟨(x, μ, ν), hμν⟩) * g x) ∧
      (∑' x : SiteZ4, σ ⟨(x, μ, ν), hμν⟩ * (g (unShiftSiteZ4 x κ) - g x)) =
        ∑' x : SiteZ4, (σ ⟨(shiftSiteZ4 x κ, μ, ν), hμν⟩ - σ ⟨(x, μ, ν), hμν⟩) * g x := by
    intro μ ν κ hμν
    have s_sh := (tsum_mul_abs_le_sqrt_tsum_sq (hσ_pl μ ν hμν) (hg_sh κ)).2.1
    have s_0 := (tsum_mul_abs_le_sqrt_tsum_sq (hσ_pl μ ν hμν) hg).2.1
    have s_f : Summable (fun x : SiteZ4 => σ ⟨(shiftSiteZ4 x κ, μ, ν), hμν⟩ * g x) :=
      (tsum_mul_abs_le_sqrt_tsum_sq
        ((hσ_pl μ ν hμν).comp_injective (shiftEquivZ4 κ).injective) hg).2.1
    refine ⟨(s_f.sub s_0).congr (fun x => by ring), ?_⟩
    have h1_eq : (fun x : SiteZ4 => σ ⟨(x, μ, ν), hμν⟩ * (g (unShiftSiteZ4 x κ) - g x)) =
        fun x => σ ⟨(x, μ, ν), hμν⟩ * g (unShiftSiteZ4 x κ) - σ ⟨(x, μ, ν), hμν⟩ * g x := by
      funext x; ring
    have h2_eq : (fun x : SiteZ4 => (σ ⟨(shiftSiteZ4 x κ, μ, ν), hμν⟩ - σ ⟨(x, μ, ν), hμν⟩) * g x) =
        fun x => σ ⟨(shiftSiteZ4 x κ, μ, ν), hμν⟩ * g x - σ ⟨(x, μ, ν), hμν⟩ * g x := by
      funext x; ring
    rw [h1_eq, h2_eq, Summable.tsum_sub s_sh s_0, Summable.tsum_sub s_f s_0]
    congr 1
    rw [← (shiftEquivZ4 κ).tsum_eq]
    congr 1; funext x; dsimp [shiftEquivZ4]; rw [unShiftSiteZ4_shiftSiteZ4]
  let u_bd : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } := ⟨(b, d), h2⟩
  let u_ad : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } := ⟨(a, d), h13⟩
  let u_ab : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } := ⟨(a, b), h1⟩
  have hdisj_bd_ad : u_bd ≠ u_ad := fun h => ne_of_gt h1 (Prod.mk.inj (Subtype.mk.inj h)).1
  have hdisj_bd_ab : u_bd ≠ u_ab := fun h => ne_of_gt h2 (Prod.mk.inj (Subtype.mk.inj h)).2
  have hdisj_ad_ab : u_ad ≠ u_ab := fun h => ne_of_gt h2 (Prod.mk.inj (Subtype.mk.inj h)).2
  let S3 : Finset { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } := {u_bd, u_ad, u_ab}
  rw [← Finset.sum_subset (Finset.subset_univ S3) fun u _ hu => by
    rcases u with ⟨⟨μ, ν⟩, hμν⟩
    simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    have n1 : (μ, ν) ≠ (b, d) := fun h => hu.1 (Subtype.ext h)
    have n2 : (μ, ν) ≠ (a, d) := fun h => hu.2.1 (Subtype.ext h)
    have n3 : (μ, ν) ≠ (a, b) := fun h => hu.2.2 (Subtype.ext h)
    unfold plaqEquivSitePairZ4; dsimp only [Equiv.coe_fn_symm_mk]
    have h0 : ∀ x : SiteZ4, σ ⟨(x, μ, ν), hμν⟩ * d2StarZ4 Φ ⟨(x, μ, ν), hμν⟩ = 0 := fun x => by
      rw [hd2s_eval x μ ν hμν]; simp [n1, n2, n3]
    simp_rw [h0, tsum_zero]]
  have hm1 : u_bd ∉ ({u_ad, u_ab} : Finset _) := by simp [hdisj_bd_ad, hdisj_bd_ab]
  have hm2 : u_ad ∉ ({u_ab} : Finset _) := by simp [hdisj_ad_ab]
  dsimp only [S3]
  rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton]
  unfold plaqEquivSitePairZ4; dsimp only [Equiv.coe_fn_symm_mk, u_bd, u_ad, u_ab]
  have p_ad_ne : ¬((a, d) = (b, d)) := fun h => ne_of_lt h1 (Prod.mk.inj h).1
  have p_ab_1 : ¬((a, b) = (b, d)) := fun h => ne_of_lt h1 (Prod.mk.inj h).1
  have p_ab_2 : ¬((a, b) = (a, d)) := fun h => ne_of_lt h2 (Prod.mk.inj h).2
  have e_bd : ∀ x : SiteZ4, d2StarZ4 Φ ⟨(x, b, d), h2⟩ = g (unShiftSiteZ4 x a) - g x := fun x => by
    rw [hd2s_eval x b d h2]; simp
  have e_ad : ∀ x : SiteZ4, d2StarZ4 Φ ⟨(x, a, d), h13⟩ = -(g (unShiftSiteZ4 x b) - g x) := fun x => by
    rw [hd2s_eval x a d h13]; simp [p_ad_ne]
  have e_ab : ∀ x : SiteZ4, d2StarZ4 Φ ⟨(x, a, b), h1⟩ = g (unShiftSiteZ4 x d) - g x := fun x => by
    rw [hd2s_eval x a b h1]; simp [p_ab_1, p_ab_2]
  simp_rw [e_bd, e_ad, e_ab, mul_neg, tsum_neg,
    (hshift_adj b d a h2).2, (hshift_adj a d b h13).2, (hshift_adj a b d h1).2]
  have sA := (hshift_adj b d a h2).1
  have sB := (hshift_adj a d b h13).1
  have sC := (hshift_adj a b d h1).1
  rw [add_comm (- _) _, ← sub_eq_add_neg,
      ← Summable.tsum_sub sC sB, ← Summable.tsum_add sA (sC.sub sB)]
  congr 1; funext x
  rw [d2Z4_eq_faces]; dsimp [cubeFace_bc_hi, cubeFace_bc_lo, cubeFace_ac_hi,
    cubeFace_ac_lo, cubeFace_ab_hi, cubeFace_ab_lo, mkPlaq]
  ring

/-- Exact Coulomb energy representation `‖P w‖₂² = coulombEnergyZ4 C j` for any `w ∈ ℓ²(P(ℤ⁴))`
whose exterior derivative `d2Z4 w` equals an integer 3-current `j` supported in `C : Finset Cube3Z4`. -/
theorem tsum_sq_projOperatorPlaqZ4_eq_coulomb
    {w : PlaquetteZ4 → ℝ} (hw : Summable (fun p => w p ^ 2))
    {j : Cube3Z4 → ℤ} {C : Finset Cube3Z4}
    (hj : ∀ c ∉ C, j c = 0)
    (hd2 : ∀ c : Cube3Z4, d2Z4 w c = (j c : ℝ)) :
    (∑' q : PlaquetteZ4, projOperatorPlaqZ4 w q ^ 2) = coulombEnergyZ4 C j := by
  let σ := projOperatorPlaqZ4 w
  have hσ : Summable (fun p => σ p ^ 2) := (summable_sq_projOperatorPlaqZ4 hw).1
  have hd1s : ∀ e : LinkZ4, d1StarZ4 σ e = 0 := d1StarZ4_projOperatorPlaqZ4 hw
  have hd2_σ : ∀ c : Cube3Z4, d2Z4 σ c = (j c : ℝ) := by
    intro c
    have hcl := d2Z4_closedProjOperatorPlaqZ4 hw c
    unfold closedProjOperatorPlaqZ4 at hcl
    have hsub : d2Z4 (fun q => w q - σ q) c = d2Z4 w c - d2Z4 σ c := by
      rw [d2Z4_eq_faces, d2Z4_eq_faces, d2Z4_eq_faces]; ring
    dsimp only [σ] at hsub ⊢
    rw [hsub, hd2 c] at hcl; linarith
  have heps_id : ∀ ε : ℝ, 0 < ε →
      |(∑' p : PlaquetteZ4, σ p ^ 2) - coulombEnergyEpsZ4 ε C j| ≤
        Real.sqrt (∑' p : PlaquetteZ4, (ε * convGreenEpsPlaqZ4 ε σ p) ^ 2) *
          Real.sqrt (∑' p : PlaquetteZ4, σ p ^ 2) := by
    intro ε hε
    let u := convGreenEpsPlaqZ4 ε σ
    have hu_l2 : Summable (fun p => u p ^ 2) := summable_sq_convGreenEpsPlaqZ4 hε hσ
    have ha_l2 : Summable (fun e => d1StarZ4 u e ^ 2) := summable_sq_d1StarZ4_of_l2 hu_l2
    have hd2u_eq : ∀ c : Cube3Z4,
        d2Z4 u c = ∑ c₂ ∈ C,
          if c.2 = c₂.2 then (j c₂ : ℝ) * greenEpsZ4 ε (subSiteZ4 c.1 c₂.1) else 0 := by
      intro c
      rcases c with ⟨x, ⟨⟨α, β, γ⟩, h1, h2⟩⟩
      dsimp only at h1 h2
      have h13 : α < γ := lt_trans h1 h2
      rw [d2Z4_eq_faces]
      dsimp only [u, cubeFace_bc_hi, cubeFace_bc_lo, cubeFace_ac_hi, cubeFace_ac_lo,
        cubeFace_ab_hi, cubeFace_ab_lo, mkPlaq, convGreenEpsPlaqZ4, convGreenEpsSiteZ4]
      have hu_pl (a b : Fin 4) (hab : a < b) (y : SiteZ4) :
          Summable (fun z : SiteZ4 => greenEpsZ4 ε z * σ ⟨(subSiteZ4 y z, a, b), hab⟩) :=
        summable_convGreenEpsSiteZ4_term hε
          (((summable_plaq_iff_planes (fun _ => sq_nonneg _)).mp hσ) ⟨(a, b), hab⟩) y
      have s1 := hu_pl β γ h2 (shiftSiteZ4 x α)
      have s2 := hu_pl β γ h2 x
      have s3 := hu_pl α γ h13 (shiftSiteZ4 x β)
      have s4 := hu_pl α γ h13 x
      have s5 := hu_pl α β h1 (shiftSiteZ4 x γ)
      have s6 := hu_pl α β h1 x
      rw [← Summable.tsum_sub s1 s2, ← Summable.tsum_sub s3 s4, ← Summable.tsum_sub s5 s6,
          ← Summable.tsum_sub (s1.sub s2) (s3.sub s4),
          ← Summable.tsum_add ((s1.sub s2).sub (s3.sub s4)) (s5.sub s6)]
      have hpt_z : (fun z : SiteZ4 =>
          ((greenEpsZ4 ε z * σ ⟨(subSiteZ4 (shiftSiteZ4 x α) z, β, γ), h2⟩ -
            greenEpsZ4 ε z * σ ⟨(subSiteZ4 x z, β, γ), h2⟩) -
           (greenEpsZ4 ε z * σ ⟨(subSiteZ4 (shiftSiteZ4 x β) z, α, γ), h13⟩ -
            greenEpsZ4 ε z * σ ⟨(subSiteZ4 x z, α, γ), h13⟩)) +
          (greenEpsZ4 ε z * σ ⟨(subSiteZ4 (shiftSiteZ4 x γ) z, α, β), h1⟩ -
            greenEpsZ4 ε z * σ ⟨(subSiteZ4 x z, α, β), h1⟩)) =
          fun z => greenEpsZ4 ε z * (j (subSiteZ4 x z, ⟨(α, β, γ), h1, h2⟩) : ℝ) := by
        funext z
        simp only [subSiteZ4_shift_left]
        have hc_z := hd2_σ (subSiteZ4 x z, ⟨(α, β, γ), h1, h2⟩)
        rw [d2Z4_eq_faces] at hc_z
        dsimp only [cubeFace_bc_hi, cubeFace_bc_lo, cubeFace_ac_hi, cubeFace_ac_lo,
          cubeFace_ab_hi, cubeFace_ab_lo, mkPlaq] at hc_z
        linear_combination greenEpsZ4 ε z * hc_z
      rw [hpt_z]
      -- Reindex `z = subSiteZ4 x y` via `y ↦ subSiteZ4 x y`:
      let e_sub : SiteZ4 ≃ SiteZ4 :=
        { toFun := fun y => subSiteZ4 x y
          invFun := fun z => subSiteZ4 x z
          left_inv := fun y => by ext κ; dsimp [subSiteZ4]; omega
          right_inv := fun z => by ext κ; dsimp [subSiteZ4]; omega }
      rw [← e_sub.tsum_eq]
      have hsub_sub : ∀ y : SiteZ4, subSiteZ4 x (e_sub y) = y := e_sub.left_inv
      simp_rw [hsub_sub]
      let t₀ : Cube3Idx := ⟨(α, β, γ), h1, h2⟩
      let S_y : Finset SiteZ4 := (C.filter fun c₂ => c₂.2 = t₀).image Prod.fst
      rw [tsum_eq_sum (s := S_y) fun y hy => by
        have hnotC : (y, t₀) ∉ C := fun hmem =>
          hy (Finset.mem_image.mpr ⟨(y, t₀), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
        rw [hj (y, t₀) hnotC]; simp]
      dsimp only [e_sub, S_y]
      have hinj_y : ∀ a₁ ∈ C.filter (fun c₂ => c₂.2 = t₀),
          ∀ a₂ ∈ C.filter (fun c₂ => c₂.2 = t₀), a₁.1 = a₂.1 → a₁ = a₂ := by
        intro a₁ ha₁ a₂ ha₂ h1_eq
        exact Prod.ext h1_eq ((Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm)
      rw [Finset.sum_image hinj_y, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      dsimp only [t₀]
      by_cases ht : c₂.2 = (⟨(α, β, γ), h1, h2⟩ : Cube3Idx)
      · have hpair : (c₂.1, (⟨(α, β, γ), h1, h2⟩ : Cube3Idx)) = c₂ := Prod.ext rfl ht.symm
        rw [hpair]; simp only [ht, ↓reduceIte]; dsimp [e_sub]; ring
      · have hne : (⟨(α, β, γ), h1, h2⟩ : Cube3Idx) ≠ c₂.2 := Ne.symm ht
        simp only [ht, hne, ↓reduceIte]
    -- Decompose `d2Z4 u` into the finite sum over `c₂ ∈ C`:
    let Φ_one (c₂ : Cube3Z4) (c : Cube3Z4) : ℝ :=
      if c.2 = c₂.2 then (j c₂ : ℝ) * greenEpsZ4 ε (subSiteZ4 c.1 c₂.1) else 0
    have hΦ_one_adj : ∀ c₂ : Cube3Z4,
        Summable (fun p : PlaquetteZ4 => d2StarZ4 (Φ_one c₂) p ^ 2) ∧
        Summable (fun p : PlaquetteZ4 => σ p * d2StarZ4 (Φ_one c₂) p) ∧
        (∑' p : PlaquetteZ4, σ p * d2StarZ4 (Φ_one c₂) p) =
          ∑ c₁ ∈ C, if c₁.2 = c₂.2 then (j c₁ : ℝ) * (j c₂ : ℝ) * greenEpsZ4 ε (subSiteZ4 c₁.1 c₂.1) else 0 := by
      intro c₂
      have hg_c₂ : Summable (fun x : SiteZ4 => ((j c₂ : ℝ) * greenEpsZ4 ε (subSiteZ4 x c₂.1)) ^ 2) := by
        simp_rw [mul_pow]
        exact ((summable_sq_greenEpsZ4 hε).comp_injective (subRightEquivZ4 c₂.1).injective).mul_left _
      have hadj := tsum_mul_d2StarZ4_singleIdx_l2 hσ c₂.2 hg_c₂
      refine ⟨hadj.1, (tsum_mul_abs_le_sqrt_tsum_sq hσ hadj.1).2.1, ?_⟩
      rw [hadj.2.2]
      simp_rw [hd2_σ]
      let S₁ : Finset SiteZ4 := (C.filter fun c₁ => c₁.2 = c₂.2).image Prod.fst
      rw [tsum_eq_sum (s := S₁) fun x hx => by
        have hnotC : (x, c₂.2) ∉ C := fun hmem =>
          hx (Finset.mem_image.mpr ⟨(x, c₂.2), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
        rw [hj (x, c₂.2) hnotC]; simp]
      have hinj₁ : ∀ a₁ ∈ C.filter (fun c₁ => c₁.2 = c₂.2),
          ∀ a₂ ∈ C.filter (fun c₁ => c₁.2 = c₂.2), a₁.1 = a₂.1 → a₁ = a₂ := by
        intro a₁ ha₁ a₂ ha₂ h1_eq
        exact Prod.ext h1_eq ((Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm)
      dsimp only [S₁]
      rw [Finset.sum_image hinj₁, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      by_cases ht : c₁.2 = c₂.2
      · have hpair : (c₁.1, c₂.2) = c₁ := Prod.ext rfl ht.symm
        rw [hpair]; simp [ht, mul_assoc]
      · simp [ht]
    have hd2s_u_eq : ∀ p : PlaquetteZ4,
        d2StarZ4 (d2Z4 u) p = ∑ c₂ ∈ C, d2StarZ4 (Φ_one c₂) p := by
      intro p
      have hext_sum : ∀ (z : SiteZ4) (a b d : Fin 4),
          extCube3Z4 (d2Z4 u) z a b d = ∑ c₂ ∈ C, extCube3Z4 (Φ_one c₂) z a b d := by
        intro z a b d
        rcases lt_trichotomy a b with h1 | rfl | h1
        · rcases lt_trichotomy b d with h2 | rfl | h2
          · simp_rw [extCube3Z4_of_lt _ z h1 h2]; exact hd2u_eq _
          · simp [extCube3Z4_self23]
          · rcases lt_trichotomy a d with h3 | rfl | h3
            · simp_rw [extCube3Z4_swap23 _ z a d b, extCube3Z4_of_lt _ z h3 h2]; rw [hd2u_eq _, ← Finset.sum_neg_distrib]
            · simp [extCube3Z4_self13]
            · simp_rw [extCube3Z4_swap23 _ z a d b, extCube3Z4_swap12 _ z d a b, neg_neg,
                extCube3Z4_of_lt _ z h3 h1]; exact hd2u_eq _
        · simp [extCube3Z4_self12]
        · rcases lt_trichotomy a d with h3 | rfl | h3
          · simp_rw [extCube3Z4_swap12 _ z b a d, extCube3Z4_of_lt _ z h1 h3]; rw [hd2u_eq _, ← Finset.sum_neg_distrib]
          · simp [extCube3Z4_self13]
          · rcases lt_trichotomy b d with h2 | rfl | h2
            · simp_rw [extCube3Z4_swap12 _ z b a d, extCube3Z4_swap23 _ z b d a, neg_neg,
                extCube3Z4_of_lt _ z h2 h3]; exact hd2u_eq _
            · simp [extCube3Z4_self23]
            · simp_rw [extCube3Z4_swap13 _ z d b a, extCube3Z4_of_lt _ z h2 h1]; rw [hd2u_eq _, ← Finset.sum_neg_distrib]
      unfold d2StarZ4
      simp_rw [hext_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_comm
    have hd2s_pair_sum : Summable (fun p : PlaquetteZ4 => σ p * d2StarZ4 (d2Z4 u) p) ∧
        (∑' p : PlaquetteZ4, σ p * d2StarZ4 (d2Z4 u) p) = coulombEnergyEpsZ4 ε C j := by
      have hpt : (fun p : PlaquetteZ4 => σ p * d2StarZ4 (d2Z4 u) p) =
          fun p => ∑ c₂ ∈ C, σ p * d2StarZ4 (Φ_one c₂) p := by
        funext p; rw [hd2s_u_eq p, Finset.mul_sum]
      rw [hpt]
      refine ⟨summable_sum fun c₂ _ => (hΦ_one_adj c₂).2.1, ?_⟩
      rw [Summable.tsum_finsetSum fun c₂ _ => (hΦ_one_adj c₂).2.1]
      simp_rw [(hΦ_one_adj _).2.2]
      unfold coulombEnergyEpsZ4
      exact Finset.sum_comm
    have hpt_σ : ∀ p : PlaquetteZ4,
        σ p ^ 2 = (ε * u p) * σ p + d1Z4 (d1StarZ4 u) p * σ p + σ p * d2StarZ4 (d2Z4 u) p := by
      intro p
      have hpde : ε * u p + laplacianPlaqZ4 u p = σ p := convGreenEpsPlaqZ4_pde hε hσ p
      have hhw := hodge_weitzenbock_plaqZ4 u p
      have hsum_eq : σ p = ε * u p + d1Z4 (d1StarZ4 u) p + d2StarZ4 (d2Z4 u) p := by
        linarith [hpde, hhw]
      calc σ p ^ 2 = (ε * u p + d1Z4 (d1StarZ4 u) p + d2StarZ4 (d2Z4 u) p) * σ p := by
            rw [sq, ← hsum_eq]
        _ = (ε * u p) * σ p + d1Z4 (d1StarZ4 u) p * σ p + σ p * d2StarZ4 (d2Z4 u) p := by ring
    have heu_l2 : Summable (fun p : PlaquetteZ4 => (ε * u p) ^ 2) := by
      simp_rw [mul_pow]; exact hu_l2.mul_left (ε ^ 2)
    have hd1_adj := tsum_d1Z4_mul_eq_l2 ha_l2 hσ
    have hs1 := (tsum_mul_abs_le_sqrt_tsum_sq heu_l2 hσ).2
    have hs2 := (tsum_mul_abs_le_sqrt_tsum_sq hd1_adj.1 hσ).2
    have hsum_σ2 : (∑' p : PlaquetteZ4, σ p ^ 2) =
        (∑' p : PlaquetteZ4, (ε * u p) * σ p) +
        (∑' p : PlaquetteZ4, d1Z4 (d1StarZ4 u) p * σ p) +
        (∑' p : PlaquetteZ4, σ p * d2StarZ4 (d2Z4 u) p) := by
      rw [← Summable.tsum_add hs1.1 hs2.1,
          ← Summable.tsum_add (hs1.1.add hs2.1) hd2s_pair_sum.1]
      congr 1; funext p; exact hpt_σ p
    have hd10 : (∑' e : LinkZ4, d1StarZ4 u e * d1StarZ4 σ e) = 0 := by
      simp_rw [hd1s, mul_zero, tsum_zero]
    have hlhs_eq : (∑' p : PlaquetteZ4, σ p ^ 2) - coulombEnergyEpsZ4 ε C j =
        ∑' p : PlaquetteZ4, (ε * u p) * σ p := by
      rw [hsum_σ2, hd1_adj.2, hd2s_pair_sum.2, hd10]; ring
    rw [hlhs_eq]
    exact hs1.2
  -- Send `ε → 0⁺`:
  have hlim_rhs : Tendsto (fun ε : ℝ =>
      Real.sqrt (∑' p : PlaquetteZ4, (ε * convGreenEpsPlaqZ4 ε σ p) ^ 2) *
        Real.sqrt (∑' p : PlaquetteZ4, σ p ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hs0 : Tendsto (fun ε : ℝ =>
        Real.sqrt (∑' p : PlaquetteZ4, (ε * convGreenEpsPlaqZ4 ε σ p) ^ 2))
        (𝓝[>] 0) (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_tsum_sq_eps_convGreenEpsPlaqZ4_zero hσ)
    rw [Real.sqrt_zero] at hs0
    simpa using hs0.mul_const (Real.sqrt (∑' p : PlaquetteZ4, σ p ^ 2))
  have hlim_coul : Tendsto (fun ε : ℝ => coulombEnergyEpsZ4 ε C j)
      (𝓝[>] 0) (𝓝 (coulombEnergyZ4 C j)) := by
    unfold coulombEnergyEpsZ4 coulombEnergyZ4
    refine tendsto_finsetSum C fun c₁ _ => tendsto_finsetSum C fun c₂ _ => ?_
    by_cases h12 : c₁.2 = c₂.2
    · simp only [h12, ↓reduceIte]
      exact (tendsto_greenEpsZ4_nhdsWithin_zero (subSiteZ4 c₁.1 c₂.1)).const_mul _
    · simp only [h12, ↓reduceIte]; exact tendsto_const_nhds
  have hlim_diff : Tendsto (fun ε : ℝ => |(∑' p : PlaquetteZ4, σ p ^ 2) - coulombEnergyEpsZ4 ε C j|)
      (𝓝[>] 0) (𝓝 (|(∑' p : PlaquetteZ4, σ p ^ 2) - coulombEnergyZ4 C j|)) :=
    (tendsto_const_nhds.sub hlim_coul).abs
  have hle0 : |(∑' p : PlaquetteZ4, σ p ^ 2) - coulombEnergyZ4 C j| ≤ 0 :=
    le_of_tendsto_of_tendsto hlim_diff hlim_rhs
      (eventually_nhdsWithin_of_forall fun ε hε => heps_id ε hε)
  linarith [abs_nonpos_iff.mp hle0]

/-- Scalar site Coulomb energy `∑_{x, y ∈ S₀} f(x) f(y) G(x - y)`. -/
noncomputable def siteCoulombZ4 (S₀ : Finset SiteZ4) (f : SiteZ4 → ℤ) : ℝ :=
  ∑ x ∈ S₀, ∑ y ∈ S₀, (f x : ℝ) * (f y : ℝ) * greenZ4 (subSiteZ4 x y)

noncomputable def siteCoulombEpsZ4 (ε : ℝ) (S₀ : Finset SiteZ4) (f : SiteZ4 → ℤ) : ℝ :=
  ∑ x ∈ S₀, ∑ y ∈ S₀, (f x : ℝ) * (f y : ℝ) * greenEpsZ4 ε (subSiteZ4 x y)

/-- Splitting `coulombEnergyZ4 C j` into the 4 independent dual-flux scalar Coulomb energies. -/
theorem coulombEnergyZ4_eq_sum_dualFlux {C : Finset Cube3Z4} {j : Cube3Z4 → ℤ}
    (hj : ∀ c ∉ C, j c = 0) {S₀ : Finset SiteZ4}
    (hS₀ : ∀ c ∈ C, c.1 ∈ S₀) :
    coulombEnergyZ4 C j = ∑ α : Fin 4, siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α) := by
  have hj_out : ∀ (x : SiteZ4) (α : Fin 4), x ∉ S₀ → j (x, cube3IdxOfMissing α) = 0 :=
    fun x α hx => hj _ fun hc => hx (hS₀ _ hc)
  unfold coulombEnergyZ4 siteCoulombZ4
  -- Rewrite `∑_{c₁ ∈ C} ∑_{c₂ ∈ C} if c₁.2 = c₂.2 ...` by grouping over `α = missingOfCube3Idx c.2`:
  let embed (α : Fin 4) (x : SiteZ4) : Cube3Z4 := (x, cube3IdxOfMissing α)
  let C_full : Finset Cube3Z4 := Finset.univ.biUnion fun α : Fin 4 => S₀.image (embed α)
  have hC_sub : C ⊆ C_full := by
    intro c hc
    refine Finset.mem_biUnion.mpr ⟨missingOfCube3Idx c.2, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨c.1, hS₀ c hc, ?_⟩
    dsimp [embed]; rw [cube3IdxOfMissing_missingOfCube3Idx]
  have hexp1 : (∑ c₁ ∈ C, ∑ c₂ ∈ C,
      if c₁.2 = c₂.2 then (j c₁ : ℝ) * (j c₂ : ℝ) * greenZ4 (subSiteZ4 c₁.1 c₂.1) else 0) =
      ∑ c₁ ∈ C_full, ∑ c₂ ∈ C_full,
        if c₁.2 = c₂.2 then (j c₁ : ℝ) * (j c₂ : ℝ) * greenZ4 (subSiteZ4 c₁.1 c₂.1) else 0 := by
    rw [Finset.sum_subset hC_sub fun c₁ _ hc₁ => by
      rw [hj c₁ hc₁]; simp]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    exact Finset.sum_subset hC_sub fun c₂ _ hc₂ => by rw [hj c₂ hc₂]; simp
  rw [hexp1]
  have hdisj_α : ∀ α ∈ (Finset.univ : Finset (Fin 4)), ∀ β ∈ (Finset.univ : Finset (Fin 4)),
      α ≠ β → Disjoint (S₀.image (embed α)) (S₀.image (embed β)) := by
    intro α _ β _ hne
    rw [Finset.disjoint_left]
    intro c ha hb
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, heq⟩ := Finset.mem_image.mp hb
    have ht := congrArg missingOfCube3Idx (Prod.mk.inj heq).2
    rw [missingOfCube3Idx_cube3IdxOfMissing, missingOfCube3Idx_cube3IdxOfMissing] at ht
    exact hne ht.symm
  have hinj_emb : ∀ α : Fin 4, Function.Injective (embed α) :=
    fun α x y h => (Prod.mk.inj h).1
  dsimp only [C_full]
  rw [Finset.sum_biUnion hdisj_α]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_image fun x _ y _ h => hinj_emb α h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_biUnion hdisj_α]
  rw [Finset.sum_eq_single α
    (fun β _ hβα => by
      rw [Finset.sum_image fun u _ v _ h => hinj_emb β h]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne_idx : (embed α x).2 ≠ (embed β y).2 := fun h => by
        have ht := congrArg missingOfCube3Idx h
        dsimp [embed] at ht
        rw [missingOfCube3Idx_cube3IdxOfMissing, missingOfCube3Idx_cube3IdxOfMissing] at ht
        exact hβα ht.symm
      simp [hne_idx])
    (fun h => absurd (Finset.mem_univ α) h)]
  rw [Finset.sum_image fun u _ v _ h => hinj_emb α h]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp [embed, dualFluxZ4]
  simp only [↓reduceIte]
  push_cast
  have hsq : ((dualSignFin4 α : ℝ) * (dualSignFin4 α : ℝ)) = 1 := by
    exact_mod_cast dualSignFin4_sq α
  calc (j (x, cube3IdxOfMissing α) : ℝ) * (j (y, cube3IdxOfMissing α) : ℝ) * greenZ4 (subSiteZ4 x y)
      = ((dualSignFin4 α : ℝ) * (dualSignFin4 α : ℝ)) *
          (j (x, cube3IdxOfMissing α) : ℝ) * (j (y, cube3IdxOfMissing α) : ℝ) *
          greenZ4 (subSiteZ4 x y) := by rw [hsq]; ring
    _ = ((dualSignFin4 α : ℝ) * (j (x, cube3IdxOfMissing α) : ℝ)) *
          ((dualSignFin4 α : ℝ) * (j (y, cube3IdxOfMissing α) : ℝ)) *
          greenZ4 (subSiteZ4 x y) := by ring

/-- Fourier AM-GM lower bound `0 ≤ siteCoulombZ4 S₀ f` and
`2 * (∑ x ∈ S₀, f(x)²) ≤ λ * siteCoulombZ4 S₀ f + (1 / λ) * ∑ x ∈ S₀, f(x) (Δ f)(x)` for all `λ > 0`. -/
theorem siteCoulombZ4_nonneg_and_amgm (S₀ : Finset SiteZ4) {f : SiteZ4 → ℤ}
    (hf : ∀ x ∉ S₀, f x = 0) :
    0 ≤ siteCoulombZ4 S₀ f ∧
      ∀ lam : ℝ, 0 < lam →
        2 * (∑ x ∈ S₀, (f x : ℝ) ^ 2) ≤
          lam * siteCoulombZ4 S₀ f +
            (1 / lam) * (∑ x ∈ S₀, (f x : ℝ) * laplacianSiteZ4 (fun z => (f z : ℝ)) x) := by
  let hatSq (k : Pt4) : ℝ :=
    (∑ x ∈ S₀, (f x : ℝ) * Real.cos (dotZ4 x k)) ^ 2 +
      (∑ x ∈ S₀, (f x : ℝ) * Real.sin (dotZ4 x k)) ^ 2
  have hhat_nn : ∀ k : Pt4, 0 ≤ hatSq k := fun k => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hhat_cont : Continuous hatSq := by
    refine Continuous.add (Continuous.pow ?_ 2) (Continuous.pow ?_ 2)
    · exact continuous_finsetSum S₀ fun x _ =>
        continuous_const.mul (Real.continuous_cos.comp (continuous_dotZ4 x))
    · exact continuous_finsetSum S₀ fun x _ =>
        continuous_const.mul (Real.continuous_sin.comp (continuous_dotZ4 x))
  have hdot_sub : ∀ (x y : SiteZ4) (k : Pt4),
      dotZ4 (subSiteZ4 x y) k = dotZ4 x k - dotZ4 y k := by
    intro x y k
    unfold dotZ4
    simp only [Fin.sum_univ_four]
    dsimp [subSiteZ4]
    push_cast; ring
  have hhat_expand : ∀ k : Pt4,
      hatSq k = ∑ x ∈ S₀, ∑ y ∈ S₀, ((f x : ℝ) * (f y : ℝ)) * Real.cos (dotZ4 (subSiteZ4 x y) k) := by
    intro k
    dsimp [hatSq]
    have h1 : (∑ x ∈ S₀, (f x : ℝ) * Real.cos (dotZ4 x k)) ^ 2 =
        ∑ x ∈ S₀, ∑ y ∈ S₀, ((f x : ℝ) * Real.cos (dotZ4 x k)) * ((f y : ℝ) * Real.cos (dotZ4 y k)) := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    have h2 : (∑ x ∈ S₀, (f x : ℝ) * Real.sin (dotZ4 x k)) ^ 2 =
        ∑ x ∈ S₀, ∑ y ∈ S₀, ((f x : ℝ) * Real.sin (dotZ4 x k)) * ((f y : ℝ) * Real.sin (dotZ4 y k)) := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hdot_sub, Real.cos_sub]; ring
  have havg_R : avg4 hatSq = ∑ x ∈ S₀, (f x : ℝ) ^ 2 := by
    have hpt : hatSq = fun k =>
        ∑ x ∈ S₀, ∑ y ∈ S₀, ((f x : ℝ) * (f y : ℝ)) * Real.cos (dotZ4 (subSiteZ4 x y) k) :=
      funext hhat_expand
    rw [hpt, avg4_finset_sum S₀ (F := fun x k =>
        ∑ y ∈ S₀, ((f x : ℝ) * (f y : ℝ)) * Real.cos (dotZ4 (subSiteZ4 x y) k))
      (fun x _ => continuous_finsetSum S₀ fun y _ =>
        continuous_const.mul (Real.continuous_cos.comp (continuous_dotZ4 _)))]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [avg4_finset_sum S₀ (F := fun y k =>
        ((f x : ℝ) * (f y : ℝ)) * Real.cos (dotZ4 (subSiteZ4 x y) k))
      (fun y _ => continuous_const.mul (Real.continuous_cos.comp (continuous_dotZ4 _)))]
    simp_rw [avg4_const_mul, avg4_cos_dotZ4]
    rw [Finset.sum_eq_single x
      (fun y _ hyx => by
        have hne : subSiteZ4 x y ≠ originSiteZ4 := fun h0 => hyx (by
          ext κ; have hc := congrFun h0 κ; dsimp [subSiteZ4, originSiteZ4] at hc; omega)
        simp [hne])
      (fun h => absurd hx h)]
    have h0 : subSiteZ4 x x = originSiteZ4 := by ext κ; change _ - _ = 0; omega
    simp [h0, sq]
  have havg_eps : ∀ ε : ℝ, 0 < ε →
      avg4 (fun k => hatSq k / (ε + lapSymbolZ4 k)) = siteCoulombEpsZ4 ε S₀ f := by
    intro ε hε
    have hden_pos : ∀ k : Pt4, 0 < ε + lapSymbolZ4 k :=
      fun k => add_pos_of_pos_of_nonneg hε (lapSymbolZ4_bounds k).1
    have hden_ne : ∀ k : Pt4, ε + lapSymbolZ4 k ≠ 0 := fun k => ne_of_gt (hden_pos k)
    have hpt : (fun k : Pt4 => hatSq k / (ε + lapSymbolZ4 k)) = fun k =>
        ∑ x ∈ S₀, ∑ y ∈ S₀, ((f x : ℝ) * (f y : ℝ)) *
          (Real.cos (dotZ4 (subSiteZ4 x y) k) / (ε + lapSymbolZ4 k)) := by
      funext k; rw [hhat_expand k, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => mul_div_assoc _ _ _
    have hcont_term : ∀ z : SiteZ4,
        Continuous (fun k : Pt4 => Real.cos (dotZ4 z k) / (ε + lapSymbolZ4 k)) :=
      fun z => (Real.continuous_cos.comp (continuous_dotZ4 z)).div
        (continuous_const.add continuous_lapSymbolZ4) hden_ne
    rw [hpt, avg4_finset_sum S₀ (F := fun x k =>
        ∑ y ∈ S₀, ((f x : ℝ) * (f y : ℝ)) *
          (Real.cos (dotZ4 (subSiteZ4 x y) k) / (ε + lapSymbolZ4 k)))
      (fun x _ => continuous_finsetSum S₀ fun y _ => continuous_const.mul (hcont_term _))]
    unfold siteCoulombEpsZ4
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [avg4_finset_sum S₀ (F := fun y k =>
        ((f x : ℝ) * (f y : ℝ)) * (Real.cos (dotZ4 (subSiteZ4 x y) k) / (ε + lapSymbolZ4 k)))
      (fun y _ => continuous_const.mul (hcont_term _))]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [avg4_const_mul, ← greenEpsZ4_eq_avg4 hε]
  have havg_lap : avg4 (fun k => hatSq k * lapSymbolZ4 k) =
      ∑ x ∈ S₀, (f x : ℝ) * laplacianSiteZ4 (fun z => (f z : ℝ)) x := by
    have hcos_lap : ∀ (z : SiteZ4) (k : Pt4),
        Real.cos (dotZ4 z k) * lapSymbolZ4 k =
          ∑ μ : Fin 4, (2 * Real.cos (dotZ4 z k) -
            Real.cos (dotZ4 (shiftSiteZ4 z μ) k) -
            Real.cos (dotZ4 (unShiftSiteZ4 z μ) k)) := by
      intro z k
      rw [lapSymbolZ4_eq_eight_sub]
      unfold rwSymbolZ4
      have hdot_sh : ∀ μ : Fin 4,
          dotZ4 (shiftSiteZ4 z μ) k = dotZ4 z k + k μ ∧
          dotZ4 (unShiftSiteZ4 z μ) k = dotZ4 z k - k μ := by
        intro μ
        refine ⟨?_, ?_⟩
        · unfold dotZ4; simp only [Fin.sum_univ_four]
          fin_cases μ <;> (dsimp [shiftSiteZ4, Function.update]; push_cast; ring)
        · unfold dotZ4; simp only [Fin.sum_univ_four]
          fin_cases μ <;> (dsimp [unShiftSiteZ4, Function.update]; push_cast; ring)
      simp only [Fin.sum_univ_four, (hdot_sh 0).1, (hdot_sh 0).2, (hdot_sh 1).1, (hdot_sh 1).2,
        (hdot_sh 2).1, (hdot_sh 2).2, (hdot_sh 3).1, (hdot_sh 3).2,
        Real.cos_add, Real.cos_sub]
      ring
    have havg_cos_lap : ∀ x y : SiteZ4,
        avg4 (fun k => Real.cos (dotZ4 (subSiteZ4 x y) k) * lapSymbolZ4 k) =
          ∑ μ : Fin 4,
            (2 * (if y = x then (1 : ℝ) else 0) -
              (if y = shiftSiteZ4 x μ then 1 else 0) -
              (if y = unShiftSiteZ4 x μ then 1 else 0)) := by
      intro x y
      have hpt : (fun k => Real.cos (dotZ4 (subSiteZ4 x y) k) * lapSymbolZ4 k) =
          fun k => ∑ μ : Fin 4,
            (2 * Real.cos (dotZ4 (subSiteZ4 x y) k) -
              Real.cos (dotZ4 (shiftSiteZ4 (subSiteZ4 x y) μ) k) -
              Real.cos (dotZ4 (unShiftSiteZ4 (subSiteZ4 x y) μ) k)) :=
        funext (hcos_lap (subSiteZ4 x y))
      rw [hpt, avg4_finset_sum Finset.univ (F := fun μ k =>
          2 * Real.cos (dotZ4 (subSiteZ4 x y) k) -
            Real.cos (dotZ4 (shiftSiteZ4 (subSiteZ4 x y) μ) k) -
            Real.cos (dotZ4 (unShiftSiteZ4 (subSiteZ4 x y) μ) k))
        (fun μ _ =>
          ((continuous_const.mul (Real.continuous_cos.comp (continuous_dotZ4 _))).sub
            (Real.continuous_cos.comp (continuous_dotZ4 _))).sub
            (Real.continuous_cos.comp (continuous_dotZ4 _)))]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [avg4_sub (F := fun k => 2 * Real.cos (dotZ4 (subSiteZ4 x y) k) -
              Real.cos (dotZ4 (shiftSiteZ4 (subSiteZ4 x y) μ) k))
            (G := fun k => Real.cos (dotZ4 (unShiftSiteZ4 (subSiteZ4 x y) μ) k))
            ((continuous_const.mul (Real.continuous_cos.comp (continuous_dotZ4 _))).sub
              (Real.continuous_cos.comp (continuous_dotZ4 _)))
            (Real.continuous_cos.comp (continuous_dotZ4 _)),
          avg4_sub (F := fun k => 2 * Real.cos (dotZ4 (subSiteZ4 x y) k))
            (G := fun k => Real.cos (dotZ4 (shiftSiteZ4 (subSiteZ4 x y) μ) k))
            (continuous_const.mul (Real.continuous_cos.comp (continuous_dotZ4 _)))
            (Real.continuous_cos.comp (continuous_dotZ4 _)),
          avg4_const_mul, avg4_cos_dotZ4, avg4_cos_dotZ4, avg4_cos_dotZ4]
      have e0 : (subSiteZ4 x y = originSiteZ4) ↔ (y = x) := by
        constructor
        · intro h; ext κ; have hc := congrFun h κ; dsimp [subSiteZ4, originSiteZ4] at hc; omega
        · rintro rfl; ext κ; change _ - _ = 0; omega
      have e1 : (shiftSiteZ4 (subSiteZ4 x y) μ = originSiteZ4) ↔ (y = shiftSiteZ4 x μ) := by
        constructor
        · intro h; ext κ; have hc := congrFun h κ
          by_cases hκ : κ = μ
          · subst hκ; simp [shiftSiteZ4, subSiteZ4, originSiteZ4] at hc ⊢; omega
          · simp [shiftSiteZ4, subSiteZ4, originSiteZ4, hκ] at hc ⊢; omega
        · rintro rfl; ext κ
          by_cases hκ : κ = μ <;> simp [shiftSiteZ4, subSiteZ4, originSiteZ4, hκ]
      have e2 : (unShiftSiteZ4 (subSiteZ4 x y) μ = originSiteZ4) ↔ (y = unShiftSiteZ4 x μ) := by
        constructor
        · intro h; ext κ; have hc := congrFun h κ
          by_cases hκ : κ = μ
          · subst hκ; simp [unShiftSiteZ4, subSiteZ4, originSiteZ4] at hc ⊢; omega
          · simp [unShiftSiteZ4, subSiteZ4, originSiteZ4, hκ] at hc ⊢; omega
        · rintro rfl; ext κ
          by_cases hκ : κ = μ <;> simp [unShiftSiteZ4, subSiteZ4, originSiteZ4, hκ]
      simp [e0, e1, e2]
    have hpt : (fun k : Pt4 => hatSq k * lapSymbolZ4 k) = fun k =>
        ∑ x ∈ S₀, ∑ y ∈ S₀, ((f x : ℝ) * (f y : ℝ)) *
          (Real.cos (dotZ4 (subSiteZ4 x y) k) * lapSymbolZ4 k) := by
      funext k; rw [hhat_expand k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
    rw [hpt, avg4_finset_sum S₀ (F := fun x k =>
        ∑ y ∈ S₀, ((f x : ℝ) * (f y : ℝ)) *
          (Real.cos (dotZ4 (subSiteZ4 x y) k) * lapSymbolZ4 k))
      (fun x _ => continuous_finsetSum S₀ fun y _ =>
        continuous_const.mul ((Real.continuous_cos.comp (continuous_dotZ4 _)).mul continuous_lapSymbolZ4))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [avg4_finset_sum S₀ (F := fun y k =>
        ((f x : ℝ) * (f y : ℝ)) * (Real.cos (dotZ4 (subSiteZ4 x y) k) * lapSymbolZ4 k))
      (fun y _ =>
        continuous_const.mul ((Real.continuous_cos.comp (continuous_dotZ4 _)).mul continuous_lapSymbolZ4))]
    simp_rw [avg4_const_mul, havg_cos_lap, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold laplacianSiteZ4
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hind_val : ∀ z : SiteZ4,
        (∑ y ∈ S₀, (f x : ℝ) * (f y : ℝ) * (if y = z then (1 : ℝ) else 0)) =
          (f x : ℝ) * (f z : ℝ) := by
      intro z
      by_cases hz : z ∈ S₀
      · rw [Finset.sum_eq_single z
          (fun y _ hyz => by simp [hyz])
          (fun h => absurd hz h)]
        simp
      · rw [Finset.sum_eq_zero fun y hy => by
          have hne : y ≠ z := fun h => hz (h ▸ hy); simp [hne]]
        rw [hf z hz]; simp
    have hlin : (∑ y ∈ S₀, (f x : ℝ) * (f y : ℝ) *
        (2 * (if y = x then (1 : ℝ) else 0) -
          (if y = shiftSiteZ4 x μ then 1 else 0) -
          (if y = unShiftSiteZ4 x μ then 1 else 0))) =
        2 * (∑ y ∈ S₀, (f x : ℝ) * (f y : ℝ) * (if y = x then (1 : ℝ) else 0)) -
        (∑ y ∈ S₀, (f x : ℝ) * (f y : ℝ) * (if y = shiftSiteZ4 x μ then 1 else 0)) -
        (∑ y ∈ S₀, (f x : ℝ) * (f y : ℝ) * (if y = unShiftSiteZ4 x μ then 1 else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hlin, hind_val x, hind_val (shiftSiteZ4 x μ), hind_val (unShiftSiteZ4 x μ)]
    ring
  have hlim_eps : Tendsto (fun ε : ℝ => siteCoulombEpsZ4 ε S₀ f)
      (𝓝[>] 0) (𝓝 (siteCoulombZ4 S₀ f)) := by
    unfold siteCoulombEpsZ4 siteCoulombZ4
    exact tendsto_finsetSum S₀ fun x _ => tendsto_finsetSum S₀ fun y _ =>
      (tendsto_greenEpsZ4_nhdsWithin_zero (subSiteZ4 x y)).const_mul _
  refine ⟨?_, ?_⟩
  · refine ge_of_tendsto hlim_eps (eventually_nhdsWithin_of_forall fun ε hε => ?_)
    rw [← havg_eps ε hε]
    exact avg4_nonneg fun k =>
      div_nonneg (hhat_nn k) (le_of_lt (add_pos_of_pos_of_nonneg hε (lapSymbolZ4_bounds k).1))
  · intro lam hlam
    have heps_amgm : ∀ ε : ℝ, 0 < ε →
        2 * (∑ x ∈ S₀, (f x : ℝ) ^ 2) ≤
          lam * siteCoulombEpsZ4 ε S₀ f +
            (1 / lam) * (ε * (∑ x ∈ S₀, (f x : ℝ) ^ 2) +
              (∑ x ∈ S₀, (f x : ℝ) * laplacianSiteZ4 (fun z => (f z : ℝ)) x)) := by
      intro ε hε
      have hden_pos : ∀ k : Pt4, 0 < ε + lapSymbolZ4 k :=
        fun k => add_pos_of_pos_of_nonneg hε (lapSymbolZ4_bounds k).1
      have hden_ne : ∀ k : Pt4, ε + lapSymbolZ4 k ≠ 0 := fun k => ne_of_gt (hden_pos k)
      have hpt_le : ∀ k : Pt4,
          2 * hatSq k ≤
            lam * (hatSq k / (ε + lapSymbolZ4 k)) +
              (1 / lam) * (hatSq k * (ε + lapSymbolZ4 k)) := by
        intro k
        have hA := hhat_nn k
        have hL := hden_pos k
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam
        have hdiff : lam * (hatSq k / (ε + lapSymbolZ4 k)) +
            (1 / lam) * (hatSq k * (ε + lapSymbolZ4 k)) - 2 * hatSq k =
            hatSq k * (lam - (ε + lapSymbolZ4 k)) ^ 2 / (lam * (ε + lapSymbolZ4 k)) := by
          field_simp [hlam_ne, hden_ne k]; ring
        have hnn : 0 ≤ hatSq k * (lam - (ε + lapSymbolZ4 k)) ^ 2 / (lam * (ε + lapSymbolZ4 k)) :=
          div_nonneg (mul_nonneg hA (sq_nonneg _)) (mul_nonneg (le_of_lt hlam) (le_of_lt hL))
        linarith
      have hmono := avg4_mono (F := fun k => 2 * hatSq k)
        (G := fun k => lam * (hatSq k / (ε + lapSymbolZ4 k)) +
          (1 / lam) * (hatSq k * (ε + lapSymbolZ4 k)))
        (continuous_const.mul hhat_cont)
        ((continuous_const.mul (hhat_cont.div (continuous_const.add continuous_lapSymbolZ4) hden_ne)).add
          (continuous_const.mul (hhat_cont.mul (continuous_const.add continuous_lapSymbolZ4))))
        hpt_le
      rw [avg4_const_mul, havg_R,
          avg4_add (F := fun k => lam * (hatSq k / (ε + lapSymbolZ4 k)))
            (G := fun k => (1 / lam) * (hatSq k * (ε + lapSymbolZ4 k)))
            (continuous_const.mul (hhat_cont.div (continuous_const.add continuous_lapSymbolZ4) hden_ne))
            (continuous_const.mul (hhat_cont.mul (continuous_const.add continuous_lapSymbolZ4))),
          avg4_const_mul, havg_eps ε hε, avg4_const_mul] at hmono
      have hsplit_L : (fun k : Pt4 => hatSq k * (ε + lapSymbolZ4 k)) =
          fun k => ε * hatSq k + hatSq k * lapSymbolZ4 k := by funext k; ring
      rw [hsplit_L,
          avg4_add (F := fun k => ε * hatSq k) (G := fun k => hatSq k * lapSymbolZ4 k)
            (continuous_const.mul hhat_cont) (hhat_cont.mul continuous_lapSymbolZ4),
          avg4_const_mul, havg_R, havg_lap] at hmono
      exact hmono
    have hlim_rhs : Tendsto (fun ε : ℝ =>
        lam * siteCoulombEpsZ4 ε S₀ f +
          (1 / lam) * (ε * (∑ x ∈ S₀, (f x : ℝ) ^ 2) +
            (∑ x ∈ S₀, (f x : ℝ) * laplacianSiteZ4 (fun z => (f z : ℝ)) x)))
        (𝓝[>] 0)
        (𝓝 (lam * siteCoulombZ4 S₀ f +
          (1 / lam) * (∑ x ∈ S₀, (f x : ℝ) * laplacianSiteZ4 (fun z => (f z : ℝ)) x))) := by
      have h0 : Tendsto (fun ε : ℝ => ε * (∑ x ∈ S₀, (f x : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
        have hc0 : Continuous (fun ε : ℝ => ε * (∑ x ∈ S₀, (f x : ℝ) ^ 2)) :=
          continuous_id.mul continuous_const
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc0.tendsto 0)
      have h1 := h0.add (tendsto_const_nhds (x := ∑ x ∈ S₀, (f x : ℝ) * laplacianSiteZ4 (fun z => (f z : ℝ)) x))
      rw [zero_add] at h1
      exact (hlim_eps.const_mul lam).add (h1.const_mul (1 / lam))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
      (eventually_nhdsWithin_of_forall fun ε hε => heps_amgm ε hε)

/-- Positive-vs-negative part Laplacian upper bounds on `ℤ⁴`:
for any `f : SiteZ4 → ℤ` vanishing outside `S₀ : Finset SiteZ4` with `∑ x ∈ S₀, f x = 0` and
`R := ∑ x ∈ S₀, f(x)²`, we have `2 ∣ R`, `(∑ x ∈ S₀, f(x) (Δ f)(x)) ≤ 16 * R`, and
`2 * (∑ x ∈ S₀, f(x) (Δ f)(x)) ≤ 16 * R + R ^ 2`. -/
theorem site_laplacian_zero_mean_bounds (S₀ : Finset SiteZ4) {f : SiteZ4 → ℤ}
    (hf : ∀ x ∉ S₀, f x = 0) (hmean : (∑ x ∈ S₀, f x) = 0) :
    let R : ℤ := ∑ x ∈ S₀, f x ^ 2
    2 ∣ R ∧
      (∑ x ∈ S₀, (f x : ℝ) * laplacianSiteZ4 (fun z => (f z : ℝ)) x) ≤ 16 * (R : ℝ) ∧
      2 * (∑ x ∈ S₀, (f x : ℝ) * laplacianSiteZ4 (fun z => (f z : ℝ)) x) ≤
        16 * (R : ℝ) + (R : ℝ) ^ 2 := by
  intro R
  have heven : 2 ∣ R := by
    have hmod : ∀ z : ℤ, 2 ∣ (z ^ 2 - z) := fun z => by
      rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨2 * k ^ 2 - k, by ring⟩
      · exact ⟨2 * k ^ 2 + k, by ring⟩
    have hdiff : R - (∑ x ∈ S₀, f x) = ∑ x ∈ S₀, (f x ^ 2 - f x) := by
      dsimp [R]; rw [Finset.sum_sub_distrib]
    rw [hmean, sub_zero] at hdiff
    rw [hdiff]
    exact Finset.dvd_sum fun x _ => hmod (f x)
  let posF (x : SiteZ4) : ℤ := max (f x) 0
  let negF (x : SiteZ4) : ℤ := max (-f x) 0
  have hpos_nn : ∀ x, 0 ≤ posF x := fun x => le_max_right _ _
  have hneg_nn : ∀ x, 0 ≤ negF x := fun x => le_max_right _ _
  have hsplit_f : ∀ x, f x = posF x - negF x := fun x => by
    dsimp [posF, negF]; omega
  have hprod_0 : ∀ x, posF x * negF x = 0 := fun x => by
    dsimp [posF, negF]
    rcases le_or_gt 0 (f x) with h | h
    · rw [max_eq_right (by omega : -f x ≤ 0), mul_zero]
    · rw [max_eq_right (le_of_lt h), zero_mul]
  have hsq_split : ∀ x, f x ^ 2 = posF x ^ 2 + negF x ^ 2 := fun x => by
    have h0 := hprod_0 x
    rw [hsplit_f x]; nlinarith
  have hle_sq : ∀ z : ℤ, 0 ≤ z → z ≤ z ^ 2 := fun z hz => by
    by_cases h0 : z = 0
    · subst h0; norm_num
    · have h1 : 1 ≤ z := by omega
      nlinarith
  let M : ℤ := ∑ x ∈ S₀, posF x
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun x _ => hpos_nn x
  have hM_neg : (∑ x ∈ S₀, negF x) = M := by
    have h1 : (∑ x ∈ S₀, (posF x - negF x)) = 0 := by
      simp_rw [← hsplit_f]; exact hmean
    rw [Finset.sum_sub_distrib] at h1
    dsimp [M]; omega
  have h2M_le_R : 2 * M ≤ R := by
    calc 2 * M = (∑ x ∈ S₀, posF x) + (∑ x ∈ S₀, negF x) := by rw [hM_neg]; dsimp [M]; ring
      _ = ∑ x ∈ S₀, (posF x + negF x) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ x ∈ S₀, (posF x ^ 2 + negF x ^ 2) := Finset.sum_le_sum fun x _ =>
            add_le_add (hle_sq _ (hpos_nn x)) (hle_sq _ (hneg_nn x))
      _ = R := Finset.sum_congr rfl fun x _ => (hsq_split x).symm
  -- Bound `- ∑_{x ∈ S₀} ∑_{μ} f x * (f(x + e_μ) + f(x - e_μ))`:
  have hnbr_sum_le : ∀ x : SiteZ4,
      (∑ μ : Fin 4, (- (f x : ℝ) * (f (shiftSiteZ4 x μ) : ℝ) -
        (f x : ℝ) * (f (unShiftSiteZ4 x μ) : ℝ))) ≤
        ((posF x : ℝ) + (negF x : ℝ)) * (M : ℝ) := by
    intro x
    have hpt : ∀ y : SiteZ4,
        -(f x : ℝ) * (f y : ℝ) ≤
          (posF x : ℝ) * (negF y : ℝ) + (negF x : ℝ) * (posF y : ℝ) := by
      intro y
      have hx_s : (f x : ℝ) = (posF x : ℝ) - (negF x : ℝ) := by exact_mod_cast hsplit_f x
      have hy_s : (f y : ℝ) = (posF y : ℝ) - (negF y : ℝ) := by exact_mod_cast hsplit_f y
      have hpp : 0 ≤ (posF x : ℝ) * (posF y : ℝ) :=
        mul_nonneg (by exact_mod_cast hpos_nn x) (by exact_mod_cast hpos_nn y)
      have hnn : 0 ≤ (negF x : ℝ) * (negF y : ℝ) :=
        mul_nonneg (by exact_mod_cast hneg_nn x) (by exact_mod_cast hneg_nn y)
      rw [hx_s, hy_s]; linarith
    -- The 8 unit neighbors of `x` are pairwise distinct:
    let nbr (s : Bool × Fin 4) : SiteZ4 :=
      if s.1 then shiftSiteZ4 x s.2 else unShiftSiteZ4 x s.2
    have hnbr_inj : Function.Injective nbr := by
      intro ⟨b1, α1⟩ ⟨b2, α2⟩ h
      rcases b1 <;> rcases b2 <;> dsimp [nbr] at h
      · by_cases hα : α1 = α2
        · subst hα; rfl
        · exfalso; have hc := congrFun h α1; simp [unShiftSiteZ4, hα] at hc
      · exfalso; have hc := congrFun h α1
        by_cases hα : α1 = α2
        · subst hα; simp [unShiftSiteZ4, shiftSiteZ4] at hc; omega
        · simp [unShiftSiteZ4, shiftSiteZ4, hα] at hc
      · exfalso; have hc := congrFun h α1
        by_cases hα : α1 = α2
        · subst hα; simp [unShiftSiteZ4, shiftSiteZ4] at hc; omega
        · simp [unShiftSiteZ4, shiftSiteZ4, hα] at hc
      · by_cases hα : α1 = α2
        · subst hα; rfl
        · exfalso; have hc := congrFun h α1; simp [shiftSiteZ4, hα] at hc
    let N8 : Finset SiteZ4 := Finset.univ.image nbr
    have hsum_g : ∀ g : SiteZ4 → ℤ, (∀ z, 0 ≤ g z) → (∀ z ∉ S₀, g z = 0) →
        (∑ μ : Fin 4, ((g (shiftSiteZ4 x μ) : ℝ) + (g (unShiftSiteZ4 x μ) : ℝ))) ≤
          ∑ z ∈ S₀, (g z : ℝ) := by
      intro g hg_nn hg_out
      have h8 : (∑ μ : Fin 4, ((g (shiftSiteZ4 x μ) : ℝ) + (g (unShiftSiteZ4 x μ) : ℝ))) =
          ∑ z ∈ N8, (g z : ℝ) := by
        dsimp [N8]
        rw [Finset.sum_image fun a _ b _ h => hnbr_inj h, Fintype.sum_prod_type]
        simp [nbr, Finset.sum_add_distrib, add_comm]
      rw [h8]
      calc (∑ z ∈ N8, (g z : ℝ))
          = ∑ z ∈ N8.filter (· ∈ S₀), (g z : ℝ) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases hz : z ∈ S₀
              · simp [hz]
              · simp [hz, hg_out z hz]
        _ ≤ ∑ z ∈ S₀, (g z : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_filter.mp hz).2)
                (fun z _ _ => by exact_mod_cast hg_nn z)
    have hneg_le_M : (∑ μ : Fin 4, ((negF (shiftSiteZ4 x μ) : ℝ) + (negF (unShiftSiteZ4 x μ) : ℝ))) ≤ (M : ℝ) := by
      have h1 := hsum_g negF hneg_nn fun z hz => by dsimp [negF]; rw [hf z hz]; simp
      have h2 : (∑ z ∈ S₀, (negF z : ℝ)) = (M : ℝ) := by exact_mod_cast hM_neg
      linarith
    have hpos_le_M : (∑ μ : Fin 4, ((posF (shiftSiteZ4 x μ) : ℝ) + (posF (unShiftSiteZ4 x μ) : ℝ))) ≤ (M : ℝ) := by
      have h1 := hsum_g posF hpos_nn fun z hz => by dsimp [posF]; rw [hf z hz]; simp
      have h2 : (∑ z ∈ S₀, (posF z : ℝ)) = (M : ℝ) := by dsimp [M]; push_cast; rfl
      linarith
    calc (∑ μ : Fin 4, (-(f x : ℝ) * (f (shiftSiteZ4 x μ) : ℝ) -
            (f x : ℝ) * (f (unShiftSiteZ4 x μ) : ℝ)))
        ≤ ∑ μ : Fin 4, (((posF x : ℝ) * (negF (shiftSiteZ4 x μ) : ℝ) +
              (negF x : ℝ) * (posF (shiftSiteZ4 x μ) : ℝ)) +
            ((posF x : ℝ) * (negF (unShiftSiteZ4 x μ) : ℝ) +
              (negF x : ℝ) * (posF (unShiftSiteZ4 x μ) : ℝ))) :=
          Finset.sum_le_sum fun μ _ => by
            have a1 := hpt (shiftSiteZ4 x μ)
            have a2 := hpt (unShiftSiteZ4 x μ)
            linarith
      _ = (posF x : ℝ) * (∑ μ : Fin 4, ((negF (shiftSiteZ4 x μ) : ℝ) + (negF (unShiftSiteZ4 x μ) : ℝ))) +
          (negF x : ℝ) * (∑ μ : Fin 4, ((posF (shiftSiteZ4 x μ) : ℝ) + (posF (unShiftSiteZ4 x μ) : ℝ))) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun μ _ => by ring
      _ ≤ (posF x : ℝ) * (M : ℝ) + (negF x : ℝ) * (M : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hneg_le_M (by exact_mod_cast hpos_nn x))
            (mul_le_mul_of_nonneg_left hpos_le_M (by exact_mod_cast hneg_nn x))
      _ = ((posF x : ℝ) + (negF x : ℝ)) * (M : ℝ) := by ring
  have hlap_le_8R_2M2 :
      (∑ x ∈ S₀, (f x : ℝ) * laplacianSiteZ4 (fun z => (f z : ℝ)) x) ≤
        8 * (R : ℝ) + 2 * (M : ℝ) ^ 2 := by
    have hpt_x : ∀ x ∈ S₀,
        (f x : ℝ) * laplacianSiteZ4 (fun z => (f z : ℝ)) x ≤
          8 * (f x : ℝ) ^ 2 + ((posF x : ℝ) + (negF x : ℝ)) * (M : ℝ) := by
      intro x _
      unfold laplacianSiteZ4
      have hexp : (f x : ℝ) * (∑ α : Fin 4, ((f x : ℝ) + (f x : ℝ) -
          (f (shiftSiteZ4 x α) : ℝ) - (f (unShiftSiteZ4 x α) : ℝ))) =
          8 * (f x : ℝ) ^ 2 + ∑ α : Fin 4, (-(f x : ℝ) * (f (shiftSiteZ4 x α) : ℝ) -
            (f x : ℝ) * (f (unShiftSiteZ4 x α) : ℝ)) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hexp]
      linarith [hnbr_sum_le x]
    calc (∑ x ∈ S₀, (f x : ℝ) * laplacianSiteZ4 (fun z => (f z : ℝ)) x)
        ≤ ∑ x ∈ S₀, (8 * (f x : ℝ) ^ 2 + ((posF x : ℝ) + (negF x : ℝ)) * (M : ℝ)) :=
          Finset.sum_le_sum hpt_x
      _ = 8 * (∑ x ∈ S₀, (f x : ℝ) ^ 2) +
          ((∑ x ∈ S₀, (posF x : ℝ)) + (∑ x ∈ S₀, (negF x : ℝ))) * (M : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib]
      _ = 8 * (R : ℝ) + 2 * (M : ℝ) ^ 2 := by
          have hpM : (∑ x ∈ S₀, (posF x : ℝ)) = (M : ℝ) := by dsimp [M]; push_cast; rfl
          have hnM : (∑ x ∈ S₀, (negF x : ℝ)) = (M : ℝ) := by exact_mod_cast hM_neg
          have hR_eq : (∑ x ∈ S₀, (f x : ℝ) ^ 2) = (R : ℝ) := by dsimp [R]; push_cast; rfl
          rw [hpM, hnM, hR_eq]; ring
  have h2M_real : 2 * (M : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2M_le_R
  have hM_real_nn : 0 ≤ (M : ℝ) := by exact_mod_cast hM_nn
  -- Also prove coarse bound `≤ 16 R` directly:
  have hcoarse : (∑ x ∈ S₀, (f x : ℝ) * laplacianSiteZ4 (fun z => (f z : ℝ)) x) ≤ 16 * (R : ℝ) := by
    let S₁ : Finset SiteZ4 :=
      S₀ ∪ Finset.univ.biUnion fun κ : Fin 4 =>
        (S₀.image fun x => shiftSiteZ4 x κ) ∪ (S₀.image fun x => unShiftSiteZ4 x κ)
    have hS01 : S₀ ⊆ S₁ := Finset.subset_union_left
    have hsum_sq_S1 : ∀ κ : Fin 4,
        (∑ x ∈ S₁, (f (shiftSiteZ4 x κ) : ℝ) ^ 2) = (R : ℝ) ∧
        (∑ x ∈ S₁, (f (unShiftSiteZ4 x κ) : ℝ) ^ 2) = (R : ℝ) := by
      intro κ
      constructor
      · let S_im := S₀.image fun y => unShiftSiteZ4 y κ
        have hsub : S_im ⊆ S₁ := fun x hx => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨κ, Finset.mem_univ _,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)⟩)
        rw [← Finset.sum_subset hsub fun x _ hx => by
          have hnot : shiftSiteZ4 x κ ∉ S₀ := fun hm =>
            hx (Finset.mem_image.mpr ⟨_, hm, unShiftSiteZ4_shiftSiteZ4 x κ⟩)
          rw [hf _ hnot]; simp]
        rw [Finset.sum_image fun y₁ _ y₂ _ h => by
          have h1 := congrArg (fun z => shiftSiteZ4 z κ) h
          simpa [shiftSiteZ4_unShiftSiteZ4] using h1]
        simp_rw [shiftSiteZ4_unShiftSiteZ4]
        dsimp [R]; push_cast; rfl
      · let S_im := S₀.image fun y => shiftSiteZ4 y κ
        have hsub : S_im ⊆ S₁ := fun x hx => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨κ, Finset.mem_univ _,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)⟩)
        rw [← Finset.sum_subset hsub fun x _ hx => by
          have hnot : unShiftSiteZ4 x κ ∉ S₀ := fun hm =>
            hx (Finset.mem_image.mpr ⟨_, hm, shiftSiteZ4_unShiftSiteZ4 x κ⟩)
          rw [hf _ hnot]; simp]
        rw [Finset.sum_image fun y₁ _ y₂ _ h => by
          have h1 := congrArg (fun z => unShiftSiteZ4 z κ) h
          simpa [unShiftSiteZ4_shiftSiteZ4] using h1]
        simp_rw [unShiftSiteZ4_shiftSiteZ4]
        dsimp [R]; push_cast; rfl
    have hRS1 : (∑ x ∈ S₁, (f x : ℝ) ^ 2) = (R : ℝ) := by
      rw [← Finset.sum_subset hS01 fun x _ hx => by rw [hf x hx]; simp]
      dsimp [R]; push_cast; rfl
    rw [Finset.sum_subset hS01 fun x _ hx => by rw [hf x hx]; simp]
    calc (∑ x ∈ S₁, (f x : ℝ) * laplacianSiteZ4 (fun z => (f z : ℝ)) x)
        ≤ ∑ x ∈ S₁, ∑ α : Fin 4,
            (2 * (f x : ℝ) ^ 2 + ((f x : ℝ) ^ 2 + (f (shiftSiteZ4 x α) : ℝ) ^ 2) / 2 +
              ((f x : ℝ) ^ 2 + (f (unShiftSiteZ4 x α) : ℝ) ^ 2) / 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          unfold laplacianSiteZ4
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun α _ => ?_
          nlinarith [sq_nonneg ((f x : ℝ) + (f (shiftSiteZ4 x α) : ℝ)),
                     sq_nonneg ((f x : ℝ) + (f (unShiftSiteZ4 x α) : ℝ))]
      _ = ∑ α : Fin 4, (3 * (∑ x ∈ S₁, (f x : ℝ) ^ 2) +
            (∑ x ∈ S₁, (f (shiftSiteZ4 x α) : ℝ) ^ 2) / 2 +
            (∑ x ∈ S₁, (f (unShiftSiteZ4 x α) : ℝ) ^ 2) / 2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ = 16 * (R : ℝ) := by
          have hterm : ∀ α : Fin 4,
              3 * (∑ x ∈ S₁, (f x : ℝ) ^ 2) +
                (∑ x ∈ S₁, (f (shiftSiteZ4 x α) : ℝ) ^ 2) / 2 +
                (∑ x ∈ S₁, (f (unShiftSiteZ4 x α) : ℝ) ^ 2) / 2 = 4 * (R : ℝ) := fun α => by
            rw [hRS1, (hsum_sq_S1 α).1, (hsum_sq_S1 α).2]; ring
          simp_rw [hterm]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  exact ⟨heven, hcoarse, by nlinarith⟩

/-- Single-component `R = 2` zero-mean integer Coulomb bound: `1 / 4 ≤ siteCoulombZ4 S₀ f`,
and `f` takes `+1` at a unique `yPos ∈ S₀`, `-1` at a unique `yNeg ∈ S₀` (`yPos ≠ yNeg`), and `0` elsewhere. -/
theorem siteCoulombZ4_ge_quarter_of_sq_sum_eq_two (S₀ : Finset SiteZ4) {f : SiteZ4 → ℤ}
    (hf : ∀ x ∉ S₀, f x = 0) (hmean : (∑ x ∈ S₀, f x) = 0)
    (hR : (∑ x ∈ S₀, f x ^ 2) = 2) :
    (1 / 4 : ℝ) ≤ siteCoulombZ4 S₀ f ∧
      ∃ yPos ∈ S₀, ∃ yNeg ∈ S₀, yPos ≠ yNeg ∧
        ∀ x : SiteZ4, f x = (if x = yPos then 1 else 0) - (if x = yNeg then 1 else 0) := by
  have hle1 : ∀ x : SiteZ4, f x ^ 2 ≤ 1 := by
    intro x
    by_cases hx : x ∈ S₀
    · have hle2 : f x ^ 2 ≤ 2 := by
        have h := Finset.single_le_sum (f := fun z => f z ^ 2) (fun _ _ => sq_nonneg _) hx
        omega
      by_contra hgt
      have hge2 : 2 ≤ (f x).natAbs := by
        by_contra hlt2
        have h01 : f x = 0 ∨ f x = 1 ∨ f x = -1 := by omega
        rcases h01 with h0 | h1 | hm1
        · rw [h0] at hgt; norm_num at hgt
        · rw [h1] at hgt; norm_num at hgt
        · rw [hm1] at hgt; norm_num at hgt
      have hsq4 : 4 ≤ f x ^ 2 := by
        rcases le_or_gt 0 (f x) with hnn | hneg
        · have h2 : 2 ≤ f x := by omega
          nlinarith
        · have h2 : f x ≤ -2 := by omega
          nlinarith
      omega
    · rw [hf x hx]; omega
  have hval3 : ∀ x : SiteZ4, f x = 0 ∨ f x = 1 ∨ f x = -1 := by
    intro x
    have h1 := hle1 x
    by_cases h0 : f x = 0
    · exact Or.inl h0
    · by_cases hpos : 0 < f x
      · have hge1 : 1 ≤ f x := by omega
        exact Or.inr (Or.inl (by nlinarith))
      · have hle_m1 : f x ≤ -1 := by omega
        exact Or.inr (Or.inr (by nlinarith))
  have hex_pos : ∃ yPos ∈ S₀, f yPos = 1 := by
    by_contra hno_pos
    rw [not_exists] at hno_pos
    have hnonpos : ∀ x ∈ S₀, f x ≤ 0 := fun x hx => by
      rcases hval3 x with h0 | h1 | hm1
      · omega
      · exact absurd h1 (not_and.mp (hno_pos x) hx)
      · omega
    have hall0 : ∀ x ∈ S₀, f x = 0 := fun x hx => by
      by_contra hne0
      have hneg : f x < 0 := lt_of_le_of_ne (hnonpos x hx) hne0
      have hsum_neg : (∑ z ∈ S₀, f z) < 0 := by
        simpa using Finset.sum_lt_sum (fun z hz => hnonpos z hz) ⟨x, hx, hneg⟩
      omega
    have hR0 : (∑ x ∈ S₀, f x ^ 2) = 0 := Finset.sum_eq_zero fun x hx => by rw [hall0 x hx]; ring
    omega
  obtain ⟨yPos, hyPos_mem, hyPos_eq⟩ := hex_pos
  have hex_neg : ∃ yNeg ∈ S₀, f yNeg = -1 := by
    by_contra hno_neg
    rw [not_exists] at hno_neg
    have hnonneg : ∀ x ∈ S₀, 0 ≤ f x := fun x hx => by
      rcases hval3 x with h0 | h1 | hm1
      · omega
      · omega
      · exact absurd hm1 (not_and.mp (hno_neg x) hx)
    have hsum_pos : 0 < ∑ z ∈ S₀, f z :=
      Finset.sum_pos' (fun z hz => hnonneg z hz) ⟨yPos, hyPos_mem, by omega⟩
    omega
  obtain ⟨yNeg, hyNeg_mem, hyNeg_eq⟩ := hex_neg
  have hy_ne : yPos ≠ yNeg := fun h => by subst h; omega
  have hzero_rest : ∀ x : SiteZ4, x ≠ yPos → x ≠ yNeg → f x = 0 := by
    intro x hxp hxm
    by_cases hx : x ∈ S₀
    · have hpair_sub : ({yPos, yNeg} : Finset SiteZ4) ⊆ S₀.erase x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hxp.symm, hyPos_mem⟩
        · exact Finset.mem_erase.mpr ⟨hxm.symm, hyNeg_mem⟩
      have h2_le : 2 ≤ ∑ z ∈ S₀.erase x, f z ^ 2 := by
        calc (2 : ℤ) = ∑ z ∈ ({yPos, yNeg} : Finset SiteZ4), f z ^ 2 := by
                rw [Finset.sum_pair hy_ne, hyPos_eq, hyNeg_eq]; norm_num
          _ ≤ ∑ z ∈ S₀.erase x, f z ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun _ _ _ => sq_nonneg _
      have hsplit := Finset.add_sum_erase S₀ (fun z => f z ^ 2) hx
      have hsq0 : f x ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsq0
    · exact hf x hx
  have hf_form : ∀ x : SiteZ4,
      f x = (if x = yPos then 1 else 0) - (if x = yNeg then 1 else 0) := by
    intro x
    by_cases h1 : x = yPos
    · subst h1; simp [hyPos_eq, hy_ne]
    · by_cases h2 : x = yNeg
      · subst h2; simp [hyNeg_eq, hy_ne.symm]
      · simp [h1, h2, hzero_rest x h1 h2]
  refine ⟨?_, yPos, hyPos_mem, yNeg, hyNeg_mem, hy_ne, hf_form⟩
  -- Evaluate `siteCoulombZ4 S₀ f`:
  unfold siteCoulombZ4
  have hpair_sub : ({yPos, yNeg} : Finset SiteZ4) ⊆ S₀ := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  rw [← Finset.sum_subset hpair_sub fun x _ hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [hzero_rest x hx.1 hx.2]; simp]
  have hinner : ∀ x ∈ ({yPos, yNeg} : Finset SiteZ4),
      (∑ y ∈ S₀, (f x : ℝ) * (f y : ℝ) * greenZ4 (subSiteZ4 x y)) =
        ∑ y ∈ ({yPos, yNeg} : Finset SiteZ4), (f x : ℝ) * (f y : ℝ) * greenZ4 (subSiteZ4 x y) :=
    fun x _ => (Finset.sum_subset hpair_sub fun y _ hy => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      rw [hzero_rest y hy.1 hy.2]; simp).symm
  rw [Finset.sum_congr rfl hinner, Finset.sum_pair hy_ne, Finset.sum_pair hy_ne, Finset.sum_pair hy_ne]
  rw [hyPos_eq, hyNeg_eq]; push_cast
  have h0_p : subSiteZ4 yPos yPos = originSiteZ4 := by ext κ; change _ - _ = 0; omega
  have h0_m : subSiteZ4 yNeg yNeg = originSiteZ4 := by ext κ; change _ - _ = 0; omega
  have hne_pm : subSiteZ4 yPos yNeg ≠ originSiteZ4 := fun h => hy_ne (by
    ext κ; have hc := congrFun h κ; dsimp [subSiteZ4, originSiteZ4] at hc; omega)
  have hne_mp : subSiteZ4 yNeg yPos ≠ originSiteZ4 := fun h => hy_ne.symm (by
    ext κ; have hc := congrFun h κ; dsimp [subSiteZ4, originSiteZ4] at hc; omega)
  rw [h0_p, h0_m]
  have ub1 := greenZ4_le_unit_of_ne_origin hne_pm
  have ub2 := greenZ4_le_unit_of_ne_origin hne_mp
  have h01 := greenZ4_origin_sub_unit 0
  linarith

/-- Explicit formula for `d2Z4 (singlePlaq2 (mkPlaq x₀ γ₁ γ₂ hγ))` on `(x, cube3IdxOfMissing κ)`. -/
theorem d2Z4_singlePlaq2_missing_eq (x₀ x : SiteZ4) {α β γ₁ γ₂ : Fin 4}
    (hαβ : α ≠ β) (hγ : γ₁ < γ₂)
    (hγ1α : γ₁ ≠ α) (hγ1β : γ₁ ≠ β) (hγ2α : γ₂ ≠ α) (hγ2β : γ₂ ≠ β) (κ : Fin 4) :
    let lcSign : ℝ :=
      (if (γ₁.val + γ₂.val) % 2 = 0 then (1 : ℝ) else -1) * (if α < β then 1 else -1)
    (dualSignFin4 κ : ℝ) * d2Z4 (singlePlaq2 (mkPlaq x₀ γ₁ γ₂ hγ)) (x, cube3IdxOfMissing κ) =
      if κ = α then
        lcSign * ((if x = x₀ then 1 else 0) - (if x = unShiftSiteZ4 x₀ β then 1 else 0))
      else if κ = β then
        -lcSign * ((if x = x₀ then 1 else 0) - (if x = unShiftSiteZ4 x₀ α then 1 else 0))
      else 0 := by
  intro lcSign
  have hsh_iff : ∀ μ : Fin 4, (shiftSiteZ4 x μ = x₀) ↔ (x = unShiftSiteZ4 x₀ μ) := by
    intro μ; constructor
    · intro h; rw [← h, unShiftSiteZ4_shiftSiteZ4]
    · rintro rfl; exact shiftSiteZ4_unShiftSiteZ4 x₀ μ
  dsimp only [lcSign]
  fin_cases γ₁ <;> fin_cases γ₂ <;> (try exact absurd hγ (by decide)) <;>
    fin_cases α <;> (try exact absurd rfl hγ1α) <;> (try exact absurd rfl hγ2α) <;>
    fin_cases β <;> (try exact absurd rfl hαβ) <;>
    (try exact absurd rfl hγ1β) <;> (try exact absurd rfl hγ2β) <;>
    fin_cases κ <;>
    (rw [d2Z4_eq_faces];
     dsimp only [dualSignFin4, cube3IdxOfMissing, cubeFace_bc_hi, cubeFace_bc_lo,
       cubeFace_ac_hi, cubeFace_ac_lo, cubeFace_ab_hi, cubeFace_ab_lo, singlePlaq2, mkPlaq];
     simp only [Subtype.mk.injEq, Prod.mk.injEq, hsh_iff, ↓reduceIte];
     norm_num)

/-- Two-direction Kirchhoff line solver: if `J` vanishes outside directions `{α, β}` (`α ≠ β`) and
`J(·, β) = δ_{yPos} - δ_{yNeg}` (`yPos ≠ yNeg`), then `yNeg` lies on the `e_α`-line through `yPos`
(`∀ κ ≠ α, yNeg κ = yPos κ`), `(∑_{x ∈ S₀} J(x, α)²) = 2 * (yNeg α - yPos α).natAbs`,
if `|yNeg α - yPos α| = 1` then `j = ± d2Z4 (singlePlaq2 p₀)` for a single plaquette `p₀`,
and if `|yNeg α - yPos α| = 2` then `1 / 2 ≤ siteCoulombZ4 S₀ (J · α)`. -/
theorem two_direction_kirchhoff_classification
    {C : Finset Cube3Z4} {j : Cube3Z4 → ℤ} (hj : ∀ c ∉ C, j c = 0)
    {S₀ : Finset SiteZ4} (hS₀ : ∀ c ∈ C, c.1 ∈ S₀)
    (hkirch : ∀ x : SiteZ4,
      (∑ κ : Fin 4, (dualFluxZ4 j (shiftSiteZ4 x κ) κ - dualFluxZ4 j x κ)) = 0)
    {α β : Fin 4} (hαβ : α ≠ β)
    (hother : ∀ γ : Fin 4, γ ≠ α → γ ≠ β → ∀ x : SiteZ4, dualFluxZ4 j x γ = 0)
    {yPos yNeg : SiteZ4} (hyPos : yPos ∈ S₀) (hyNeg : yNeg ∈ S₀) (hy_ne : yPos ≠ yNeg)
    (hJβ : ∀ x : SiteZ4,
      dualFluxZ4 j x β = (if x = yPos then 1 else 0) - (if x = yNeg then 1 else 0)) :
    let d : ℤ := yNeg α - yPos α
    d ≠ 0 ∧
      (∀ κ : Fin 4, κ ≠ α → yNeg κ = yPos κ) ∧
      (∑ x ∈ S₀, dualFluxZ4 j x α ^ 2) = 2 * (d.natAbs : ℤ) ∧
      ((d.natAbs = 1 →
        ∃ (p₀ : PlaquetteZ4) (sgn : ℤ), (sgn = 1 ∨ sgn = -1) ∧
          ∀ c : Cube3Z4, (j c : ℝ) = (sgn : ℝ) * d2Z4 (singlePlaq2 p₀) c) ∧
       (d.natAbs = 2 → (1 / 2 : ℝ) ≤ siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α))) := by
  intro d
  have hJ_supp : ∀ x ∉ S₀, ∀ κ : Fin 4, dualFluxZ4 j x κ = 0 := fun x hx κ => by
    unfold dualFluxZ4
    rw [hj (x, cube3IdxOfMissing κ) (fun hc => hx (hS₀ _ hc)), mul_zero]
  have h2d_kirch : ∀ x : SiteZ4,
      dualFluxZ4 j (shiftSiteZ4 x α) α - dualFluxZ4 j x α =
        -(dualFluxZ4 j (shiftSiteZ4 x β) β - dualFluxZ4 j x β) := by
    intro x
    have hk := hkirch x
    have hsum2 : (∑ κ : Fin 4, (dualFluxZ4 j (shiftSiteZ4 x κ) κ - dualFluxZ4 j x κ)) =
        (dualFluxZ4 j (shiftSiteZ4 x α) α - dualFluxZ4 j x α) +
        (dualFluxZ4 j (shiftSiteZ4 x β) β - dualFluxZ4 j x β) := by
      rw [← Finset.sum_subset (s₁ := ({α, β} : Finset (Fin 4))) (Finset.subset_univ _)
        (fun γ _ hγ => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hγ
          rw [hother γ hγ.1 hγ.2, hother γ hγ.1 hγ.2, sub_self])]
      exact Finset.sum_pair hαβ
    omega
  -- Line parameterization along `e_α`:
  let linePt (x : SiteZ4) (t : ℤ) : SiteZ4 := Function.update x α t
  let M : ℕ := S₀.sup (fun z => (z α).natAbs) + 1
  have hM_bound : ∀ z ∈ S₀, -(M : ℤ) ≤ z α ∧ z α < (M : ℤ) := by
    intro z hz
    have hle : (z α).natAbs ≤ S₀.sup (fun w => (w α).natAbs) :=
      Finset.le_sup (f := fun w => (w α).natAbs) hz
    dsimp [M]; omega
  have hline_out_lo : ∀ x : SiteZ4, linePt x (-(M : ℤ)) ∉ S₀ := fun x hm => by
    have hb := (hM_bound _ hm).1
    have hc : (linePt x (-(M : ℤ))) α = -(M : ℤ) := by simp [linePt]
    have hlt : -(M : ℤ) < -(M : ℤ) := by
      have hle : (-(M : ℤ)).natAbs ≤ S₀.sup (fun w => (w α).natAbs) := by
        rw [← hc]; exact Finset.le_sup (f := fun w => (w α).natAbs) hm
      dsimp [M]; omega
    omega
  have hline_out_hi : ∀ x : SiteZ4, linePt x (M : ℤ) ∉ S₀ := fun x hm => by
    have hb := (hM_bound _ hm).2
    have hc : (linePt x (M : ℤ)) α = (M : ℤ) := by simp [linePt]
    omega
  have hline_shift : ∀ (x : SiteZ4) (t : ℤ), shiftSiteZ4 (linePt x t) α = linePt x (t + 1) := by
    intro x t; ext κ
    by_cases hκ : κ = α <;> simp [linePt, shiftSiteZ4, hκ]
  -- Telescope `dualFluxZ4 j (linePt yPos t) α` from `t = -M` to `t = M`:
  have htele_zero :
      (∑ k ∈ Finset.range (2 * M),
        (dualFluxZ4 j (shiftSiteZ4 (linePt yPos (-(M : ℤ) + (k : ℤ))) β) β -
          dualFluxZ4 j (linePt yPos (-(M : ℤ) + (k : ℤ))) β)) = 0 := by
    have hstep : ∀ k : ℕ,
        dualFluxZ4 j (shiftSiteZ4 (linePt yPos (-(M : ℤ) + (k : ℤ))) β) β -
          dualFluxZ4 j (linePt yPos (-(M : ℤ) + (k : ℤ))) β =
        dualFluxZ4 j (linePt yPos (-(M : ℤ) + (k : ℤ))) α -
          dualFluxZ4 j (linePt yPos (-(M : ℤ) + ((k + 1 : ℕ) : ℤ))) α := by
      intro k
      have hk := h2d_kirch (linePt yPos (-(M : ℤ) + (k : ℤ)))
      rw [hline_shift] at hk
      have hadd : -(M : ℤ) + (k : ℤ) + 1 = -(M : ℤ) + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hadd] at hk; omega
    simp_rw [hstep]
    have htel := Finset.sum_range_sub' (fun k : ℕ => dualFluxZ4 j (linePt yPos (-(M : ℤ) + (k : ℤ))) α) (2 * M)
    rw [htel]
    have h0 : -(M : ℤ) + ((0 : ℕ) : ℤ) = -(M : ℤ) := by simp
    have h2M : -(M : ℤ) + ((2 * M : ℕ) : ℤ) = (M : ℤ) := by push_cast; omega
    rw [h0, h2M, hJ_supp _ (hline_out_lo yPos) α, hJ_supp _ (hline_out_hi yPos) α, sub_self]
  -- Deduce `∀ κ ≠ α, yNeg κ = yPos κ`:
  have hy_same_line : ∀ κ : Fin 4, κ ≠ α → yNeg κ = yPos κ := by
    by_contra hnot_line
    rw [not_forall] at hnot_line
    obtain ⟨κ₀, hκ₀⟩ := hnot_line
    rw [not_imp] at hκ₀
    rcases hκ₀ with ⟨hκ₀_ne, hκ₀_diff⟩
    -- On `z_k = linePt yPos (-M + k)`:
    -- `shiftSiteZ4 z_k β ≠ yPos` (β-coord `yPos β + 1`), `z_k ≠ yNeg` (`κ₀`-coord `yPos κ₀ ≠ yNeg κ₀`),
    -- `z_k = yPos` at unique `k₀ = (yPos α + M).toNat ∈ range (2 * M)`,
    -- and `-(if shiftSiteZ4 z_k β = yNeg then 1 else 0) ≤ 0`.
    have hterm_le : ∀ k ∈ Finset.range (2 * M),
        dualFluxZ4 j (shiftSiteZ4 (linePt yPos (-(M : ℤ) + (k : ℤ))) β) β -
          dualFluxZ4 j (linePt yPos (-(M : ℤ) + (k : ℤ))) β ≤
        -(if (-(M : ℤ) + (k : ℤ)) = yPos α then (1 : ℤ) else 0) := by
      intro k _
      let zk := linePt yPos (-(M : ℤ) + (k : ℤ))
      change dualFluxZ4 j (shiftSiteZ4 zk β) β - dualFluxZ4 j zk β ≤ _
      rw [hJβ (shiftSiteZ4 zk β), hJβ zk]
      have h1 : shiftSiteZ4 zk β ≠ yPos := fun h => by
        have hc := congrFun h β
        simp [zk, linePt, shiftSiteZ4, Function.update_of_ne hαβ.symm] at hc
      have h2 : zk ≠ yNeg := fun h => by
        have hc := congrFun h κ₀
        simp [zk, linePt, Function.update_of_ne hκ₀_ne] at hc
        exact hκ₀_diff hc.symm
      have h3 : (zk = yPos) ↔ (-(M : ℤ) + (k : ℤ) = yPos α) := by
        constructor
        · intro h; have hc := congrFun h α; simpa [zk, linePt] using hc
        · intro h; ext κ
          by_cases hκ : κ = α
          · subst hκ; simpa [zk, linePt] using h
          · simp [zk, linePt, hκ]
      simp only [h1, h2, h3, ↓reduceIte]
      split_ifs <;> omega
    let k₀ : ℕ := (yPos α + (M : ℤ)).toNat
    have hyp_bd := hM_bound yPos hyPos
    have hk₀_mem : k₀ ∈ Finset.range (2 * M) := by
      rw [Finset.mem_range]; dsimp [k₀]; omega
    have hk₀_val : -(M : ℤ) + (k₀ : ℤ) = yPos α := by dsimp [k₀]; omega
    have hsum_neg : (∑ k ∈ Finset.range (2 * M),
        -(if (-(M : ℤ) + (k : ℤ)) = yPos α then (1 : ℤ) else 0)) ≤ -1 := by
      rw [Finset.sum_eq_single k₀
        (fun k _ hne => by
          have hne_z : -(M : ℤ) + (k : ℤ) ≠ yPos α := by rw [← hk₀_val]; omega
          simp [hne_z])
        (fun h => absurd hk₀_mem h)]
      simp [hk₀_val]
    have hle := Finset.sum_le_sum hterm_le
    omega
  have hd_ne : d ≠ 0 := fun h0 => hy_ne (by
    ext κ
    by_cases hκ : κ = α
    · subst hκ; dsimp [d] at h0; omega
    · exact (hy_same_line κ hκ).symm)
  -- Closed-form solution for `dualFluxZ4 j · α`:
  let inRange (t : ℤ) : Prop :=
    if 0 < d then yPos α < t ∧ t ≤ yNeg α else yNeg α < t ∧ t ≤ yPos α
  let sgn_d : ℤ := if 0 < d then 1 else -1
  let onLineP (x : SiteZ4) : Prop := ∀ κ : Fin 4, κ ≠ α → x κ = yPos κ
  let onLineB (x : SiteZ4) : Prop := ∀ κ : Fin 4, κ ≠ α → x κ = (unShiftSiteZ4 yPos β) κ
  let J_cand (x : SiteZ4) : ℤ :=
    (if onLineP x ∧ inRange (x α) then sgn_d else 0) -
      (if onLineB x ∧ inRange (x α) then sgn_d else 0)
  have hI_diff : ∀ t : ℤ,
      (if inRange (t + 1) then sgn_d else 0) - (if inRange t then sgn_d else 0) =
        (if t = yPos α then 1 else 0) - (if t = yNeg α then 1 else 0) := by
    intro t
    dsimp only [inRange, sgn_d]
    by_cases hd_pos : 0 < d
    · have hlt : yPos α < yNeg α := by dsimp [d] at hd_pos; omega
      simp only [hd_pos, ↓reduceIte]
      split_ifs <;> omega
    · have hgt : yNeg α < yPos α := by dsimp [d] at hd_pos hd_ne; omega
      simp only [hd_pos, ↓reduceIte]
      split_ifs <;> omega
  have hcand_step : ∀ x : SiteZ4,
      J_cand (shiftSiteZ4 x α) - J_cand x =
        -(dualFluxZ4 j (shiftSiteZ4 x β) β - dualFluxZ4 j x β) := by
    intro x
    have hP_inv : onLineP (shiftSiteZ4 x α) ↔ onLineP x := by
      dsimp [onLineP]; refine ⟨fun h κ hκ => ?_, fun h κ hκ => ?_⟩
      · simpa [shiftSiteZ4, Function.update_of_ne hκ] using h κ hκ
      · simp [shiftSiteZ4, Function.update_of_ne hκ, h κ hκ]
    have hB_inv : onLineB (shiftSiteZ4 x α) ↔ onLineB x := by
      dsimp [onLineB]; refine ⟨fun h κ hκ => ?_, fun h κ hκ => ?_⟩
      · simpa [shiftSiteZ4, Function.update_of_ne hκ] using h κ hκ
      · simp [shiftSiteZ4, Function.update_of_ne hκ, h κ hκ]
    have hxα : (shiftSiteZ4 x α) α = x α + 1 := by simp [shiftSiteZ4]
    dsimp only [J_cand]
    simp only [hP_inv, hB_inv, hxα]
    rw [hJβ (shiftSiteZ4 x β), hJβ x]
    have e_xp : (x = yPos) ↔ (onLineP x ∧ x α = yPos α) := by
      constructor
      · rintro rfl; exact ⟨fun _ _ => rfl, rfl⟩
      · rintro ⟨hL, hA⟩; ext κ; by_cases hκ : κ = α; exact hκ ▸ hA; exact hL κ hκ
    have e_xm : (x = yNeg) ↔ (onLineP x ∧ x α = yNeg α) := by
      constructor
      · rintro rfl; exact ⟨fun κ hκ => hy_same_line κ hκ, rfl⟩
      · rintro ⟨hL, hA⟩; ext κ; by_cases hκ : κ = α; exact hκ ▸ hA; exact (hL κ hκ).trans (hy_same_line κ hκ).symm
    have e_sxp : (shiftSiteZ4 x β = yPos) ↔ (onLineB x ∧ x α = yPos α) := by
      constructor
      · intro h
        have h1 := congrArg (fun z => unShiftSiteZ4 z β) h
        rw [unShiftSiteZ4_shiftSiteZ4] at h1
        rw [h1]
        exact ⟨fun _ _ => rfl, by simp [unShiftSiteZ4, Function.update_of_ne hαβ]⟩
      · rintro ⟨hL, hA⟩
        have hx_eq : x = Function.update (unShiftSiteZ4 yPos β) α (yPos α) := by
          ext κ; by_cases hκ : κ = α
          · subst hκ; simp [hA]
          · simp [Function.update_of_ne hκ, hL κ hκ]
        have hun : Function.update (unShiftSiteZ4 yPos β) α (yPos α) = unShiftSiteZ4 yPos β := by
          ext κ; by_cases hκ : κ = α
          · subst hκ; simp [unShiftSiteZ4, Function.update_of_ne hαβ]
          · simp [Function.update_of_ne hκ]
        rw [hx_eq, hun, shiftSiteZ4_unShiftSiteZ4]
    have e_sxm : (shiftSiteZ4 x β = yNeg) ↔ (onLineB x ∧ x α = yNeg α) := by
      have hun_eq : ∀ ω ≠ α, (unShiftSiteZ4 yNeg β) ω = (unShiftSiteZ4 yPos β) ω := by
        intro ω hω
        by_cases hωβ : ω = β
        · rw [hωβ]; simp [unShiftSiteZ4, hy_same_line β hαβ.symm]
        · simp [unShiftSiteZ4, hωβ, hy_same_line ω hω]
      constructor
      · intro h
        have h1 := congrArg (fun z => unShiftSiteZ4 z β) h
        rw [unShiftSiteZ4_shiftSiteZ4] at h1
        rw [h1]
        exact ⟨fun ω hω => hun_eq ω hω, by simp [unShiftSiteZ4, Function.update_of_ne hαβ]⟩
      · rintro ⟨hL, hA⟩
        ext ω
        by_cases hω : ω = α
        · rw [hω]; simp [shiftSiteZ4, Function.update_of_ne hαβ, hA]
        · by_cases hωβ : ω = β
          · rw [hωβ]
            have hb := hL β hαβ.symm
            simp [unShiftSiteZ4] at hb
            simp [shiftSiteZ4, hy_same_line β hαβ.symm]; omega
          · simp [shiftSiteZ4, hωβ]
            have hk := hL ω hω
            simp [unShiftSiteZ4, hωβ] at hk
            rw [hk, hy_same_line ω hω]
    simp only [e_xp, e_xm, e_sxp, e_sxm]
    have hId := hI_diff (x α)
    by_cases hLP : onLineP x <;> by_cases hLB : onLineB x <;>
      simp only [hLP, hLB, true_and, false_and, ↓reduceIte] <;> omega
  -- Uniqueness of `dualFluxZ4 j · α = J_cand`:
  have hJα_eq : ∀ x : SiteZ4, dualFluxZ4 j x α = J_cand x := by
    intro x
    let diffF (z : SiteZ4) : ℤ := dualFluxZ4 j z α - J_cand z
    have hconst_step : ∀ z : SiteZ4, diffF (shiftSiteZ4 z α) = diffF z := fun z => by
      dsimp [diffF]; linarith [h2d_kirch z, hcand_step z]
    have hconst_nat : ∀ (n : ℕ) (t₀ : ℤ),
        diffF (linePt x (t₀ + (n : ℤ))) = diffF (linePt x t₀) := by
      intro n t₀
      induction n with
      | zero => simp
      | succ m ih =>
        have h1 : t₀ + ((m + 1 : ℕ) : ℤ) = (t₀ + (m : ℤ)) + 1 := by push_cast; ring
        rw [h1, ← hline_shift, hconst_step, ih]
    let t₀ : ℤ := min (-(M : ℤ) - 1) (x α)
    have ht₀_le_x : t₀ ≤ x α := min_le_right _ _
    have ht₀_lt_M : t₀ < -(M : ℤ) := by dsimp [t₀]; omega
    let n : ℕ := (x α - t₀).toNat
    have hn_eq : t₀ + (n : ℤ) = x α := by dsimp [n]; omega
    have hstep_n := hconst_nat n t₀
    rw [hn_eq] at hstep_n
    have hline_x : linePt x (x α) = x := by ext κ; by_cases h : κ = α <;> simp [linePt, h]
    rw [hline_x] at hstep_n
    have ht₀_notS : linePt x t₀ ∉ S₀ := fun hm => by
      have hb := (hM_bound _ hm).1
      have hc : (linePt x t₀) α = t₀ := by simp [linePt]
      rw [hc] at hb; omega
    have ht₀_notRange : ¬ inRange ((linePt x t₀) α) := by
      have hc : (linePt x t₀) α = t₀ := by simp [linePt]
      rw [hc]; dsimp [inRange]
      have hyp := hM_bound yPos hyPos
      have hym := hM_bound yNeg hyNeg
      split_ifs <;> omega
    have hdiff0 : diffF (linePt x t₀) = 0 := by
      dsimp [diffF, J_cand]
      rw [hJ_supp _ ht₀_notS α]
      simp [ht₀_notRange]
    rw [hdiff0] at hstep_n
    dsimp [diffF] at hstep_n; omega
  -- Disjointness of `onLineP` and `onLineB` (`β`-coordinates differ by 1):
  have hdisj_PB : ∀ x : SiteZ4, ¬(onLineP x ∧ onLineB x) := by
    rintro x ⟨hP, hB⟩
    have h1 := hP β hαβ.symm
    have h2 := hB β hαβ.symm
    simp [unShiftSiteZ4] at h2
    omega
  -- Explicit finite set of `2 * d.natAbs` active sites of `J_cand`, all lying inside `S₀`:
  let lo : ℤ := min (yPos α) (yNeg α)
  let ptsP : Finset SiteZ4 := (Finset.range d.natAbs).image fun k : ℕ => linePt yPos (lo + 1 + (k : ℤ))
  let ptsB : Finset SiteZ4 := (Finset.range d.natAbs).image fun k : ℕ =>
    linePt (unShiftSiteZ4 yPos β) (lo + 1 + (k : ℤ))
  have hmem_pts_iff : ∀ x : SiteZ4,
      (x ∈ ptsP ↔ onLineP x ∧ inRange (x α)) ∧
      (x ∈ ptsB ↔ onLineB x ∧ inRange (x α)) := by
    intro x
    have hrange_iff : ∀ t : ℤ, inRange t ↔ ∃ k ∈ Finset.range d.natAbs, lo + 1 + (k : ℤ) = t := by
      intro t
      dsimp [inRange, lo]
      constructor
      · intro h
        refine ⟨(t - (min (yPos α) (yNeg α) + 1)).toNat, ?_, ?_⟩
        · rw [Finset.mem_range]; dsimp [d] at h ⊢; split_ifs at h <;> omega
        · split_ifs at h <;> omega
      · rintro ⟨k, hk, rfl⟩
        rw [Finset.mem_range] at hk
        dsimp [d] at hk ⊢; split_ifs <;> omega
    refine ⟨?_, ?_⟩
    · dsimp [ptsP]
      constructor
      · intro hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨fun κ hκ => by simp [linePt, Function.update_of_ne hκ], ?_⟩
        have hc : (linePt yPos (lo + 1 + (k : ℤ))) α = lo + 1 + (k : ℤ) := by simp [linePt]
        rw [hc, hrange_iff]; exact ⟨k, hk, rfl⟩
      · rintro ⟨hL, hR⟩
        obtain ⟨k, hk, hkt⟩ := (hrange_iff (x α)).mp hR
        refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
        ext κ; by_cases hκ : κ = α
        · subst hκ; simpa [linePt] using hkt
        · simp [linePt, Function.update_of_ne hκ, hL κ hκ]
    · dsimp [ptsB]
      constructor
      · intro hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨fun κ hκ => by simp [linePt, Function.update_of_ne hκ], ?_⟩
        have hc : (linePt (unShiftSiteZ4 yPos β) (lo + 1 + (k : ℤ))) α = lo + 1 + (k : ℤ) := by simp [linePt]
        rw [hc, hrange_iff]; exact ⟨k, hk, rfl⟩
      · rintro ⟨hL, hR⟩
        obtain ⟨k, hk, hkt⟩ := (hrange_iff (x α)).mp hR
        refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
        ext κ; by_cases hκ : κ = α
        · subst hκ; simpa [linePt] using hkt
        · simp [linePt, Function.update_of_ne hκ, hL κ hκ]
  have hcand_nz_in_S0 : ptsP ∪ ptsB ⊆ S₀ := by
    intro x hx
    by_contra hnotS
    have h0 := hJ_supp x hnotS α
    rw [hJα_eq x] at h0
    dsimp [J_cand] at h0
    rcases Finset.mem_union.mp hx with hp | hb
    · obtain ⟨hLP, hIR⟩ := (hmem_pts_iff x).1.mp hp
      have hnLB : ¬ onLineB x := fun hLB => hdisj_PB x ⟨hLP, hLB⟩
      simp only [hLP, hIR, hnLB, and_self, false_and, ↓reduceIte, sub_zero] at h0
      dsimp [sgn_d] at h0; by_cases hd0 : 0 < d <;> simp [hd0] at h0
    · obtain ⟨hLB, hIR⟩ := (hmem_pts_iff x).2.mp hb
      have hnLP : ¬ onLineP x := fun hLP => hdisj_PB x ⟨hLP, hLB⟩
      simp only [hLB, hIR, hnLP, and_self, false_and, ↓reduceIte, zero_sub] at h0
      dsimp [sgn_d] at h0; by_cases hd0 : 0 < d <;> simp [hd0] at h0
  have hpts_disj : Disjoint ptsP ptsB := by
    rw [Finset.disjoint_left]
    intro x hp hb
    exact hdisj_PB x ⟨((hmem_pts_iff x).1.mp hp).1, ((hmem_pts_iff x).2.mp hb).1⟩
  have hptsP_card : ptsP.card = d.natAbs := by
    dsimp [ptsP]
    rw [Finset.card_image_of_injective _ fun k₁ k₂ h => by
      have hc := congrFun h α; simp [linePt] at hc; omega]
    exact Finset.card_range _
  have hptsB_card : ptsB.card = d.natAbs := by
    dsimp [ptsB]
    rw [Finset.card_image_of_injective _ fun k₁ k₂ h => by
      have hc := congrFun h α; simp [linePt] at hc; omega]
    exact Finset.card_range _
  have hrα_eq : (∑ x ∈ S₀, dualFluxZ4 j x α ^ 2) = 2 * (d.natAbs : ℤ) := by
    rw [← Finset.sum_subset hcand_nz_in_S0 fun x _ hx => by
      rw [Finset.mem_union, not_or] at hx
      have np := mt (hmem_pts_iff x).1.mpr hx.1
      have nb := mt (hmem_pts_iff x).2.mpr hx.2
      rw [hJα_eq x]; dsimp [J_cand]; simp [np, nb]]
    have hval1 : ∀ x ∈ ptsP ∪ ptsB, dualFluxZ4 j x α ^ 2 = 1 := by
      intro x hx
      rw [hJα_eq x]; dsimp [J_cand]
      have hsgn2 : sgn_d ^ 2 = 1 := by dsimp [sgn_d]; split_ifs <;> norm_num
      rcases Finset.mem_union.mp hx with hp | hb
      · obtain ⟨hLP, hIR⟩ := (hmem_pts_iff x).1.mp hp
        have hnLB : ¬ onLineB x := fun hLB => hdisj_PB x ⟨hLP, hLB⟩
        simp only [hLP, hIR, hnLB, and_self, false_and, ↓reduceIte, sub_zero, hsgn2]
      · obtain ⟨hLB, hIR⟩ := (hmem_pts_iff x).2.mp hb
        have hnLP : ¬ onLineP x := fun hLP => hdisj_PB x ⟨hLP, hLB⟩
        simp only [hLB, hIR, hnLP, and_self, false_and, ↓reduceIte, zero_sub, neg_sq, hsgn2]
    rw [Finset.sum_congr rfl hval1, Finset.sum_const, Finset.card_union_of_disjoint hpts_disj,
        hptsP_card, hptsB_card]
    simp; omega
  refine ⟨hd_ne, hy_same_line, hrα_eq, ?_, ?_⟩
  · -- Case `d.natAbs = 1`: single plaquette `j = ± d2Z4 (singlePlaq2 p₀)`!
    intro hd1
    -- Base site `x₀ := if 0 < d then yNeg else yPos`:
    let x₀ : SiteZ4 := if 0 < d then yNeg else yPos
    -- Complementary ordered axes `γ₁ < γ₂` outside `{α, β}`:
    have hex_comp : ∃ (γ₁ γ₂ : Fin 4) (hγ : γ₁ < γ₂),
        γ₁ ≠ α ∧ γ₁ ≠ β ∧ γ₂ ≠ α ∧ γ₂ ≠ β := by
      fin_cases α <;> fin_cases β <;> (try exact absurd rfl hαβ)
      · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
    obtain ⟨γ₁, γ₂, hγ, hγ1α, hγ1β, hγ2α, hγ2β⟩ := hex_comp
    let p₀ : PlaquetteZ4 := mkPlaq x₀ γ₁ γ₂ hγ
    -- Determine the exact Levi-Civita sign matching `d2Z4 (singlePlaq2 p₀)`:
    let lcSign : ℤ :=
      (if (γ₁.val + γ₂.val) % 2 = 0 then (1 : ℤ) else -1) * (if α < β then 1 else -1)
    let sgn : ℤ := sgn_d * lcSign
    have hsgn_pm : sgn = 1 ∨ sgn = -1 := by
      dsimp [sgn, sgn_d, lcSign]
      by_cases h1 : 0 < d <;> by_cases h2 : (γ₁.val + γ₂.val) % 2 = 0 <;> by_cases h3 : α < β <;>
        simp [h1, h2, h3]
    refine ⟨p₀, sgn, hsgn_pm, ?_⟩
    have hd_cases : d = 1 ∨ d = -1 := by omega
    have hx₀_props :
        (∀ x : SiteZ4, dualFluxZ4 j x α =
          sgn_d * ((if x = x₀ then 1 else 0) - (if x = unShiftSiteZ4 x₀ β then 1 else 0))) ∧
        (∀ x : SiteZ4, dualFluxZ4 j x β =
          -sgn_d * ((if x = x₀ then 1 else 0) - (if x = unShiftSiteZ4 x₀ α then 1 else 0))) := by
      rcases hd_cases with hd_pos1 | hd_neg1
      · have hd_gt0 : 0 < d := by omega
        have hx₀_eq : x₀ = yNeg := by dsimp [x₀]; simp [hd_gt0]
        have hyp_un : yPos = unShiftSiteZ4 yNeg α := by
          ext κ; by_cases hκ : κ = α
          · subst hκ; dsimp [d] at hd_pos1; simp [unShiftSiteZ4]; omega
          · simp [unShiftSiteZ4, Function.update_of_ne hκ, (hy_same_line κ hκ).symm]
        have hsgn_eq : sgn_d = 1 := by dsimp [sgn_d]; simp [hd_gt0]
        have hinR_eq : ∀ t : ℤ, inRange t ↔ t = yNeg α := fun t => by
          dsimp [inRange]; simp only [hd_gt0, ↓reduceIte]; dsimp [d] at hd_pos1; omega
        constructor
        · intro x
          rw [hJα_eq x, hx₀_eq, hsgn_eq]
          dsimp only [J_cand]
          simp only [hinR_eq, hsgn_eq]
          have e1 : (onLineP x ∧ x α = yNeg α) ↔ x = yNeg := by
            constructor
            · rintro ⟨hL, hA⟩; ext κ; by_cases hκ : κ = α; exact hκ ▸ hA
              exact (hL κ hκ).trans (hy_same_line κ hκ).symm
            · rintro rfl; exact ⟨fun κ hκ => hy_same_line κ hκ, rfl⟩
          have e2 : (onLineB x ∧ x α = yNeg α) ↔ x = unShiftSiteZ4 yNeg β := by
            constructor
            · rintro ⟨hL, hA⟩; ext ω; by_cases hω : ω = α
              · rw [hω]; simp [unShiftSiteZ4, Function.update_of_ne hαβ, hA]
              · have hk := hL ω hω
                by_cases hωβ : ω = β
                · rw [hωβ] at hk ⊢; simp [unShiftSiteZ4] at hk ⊢; linarith [hy_same_line β hαβ.symm]
                · simp [unShiftSiteZ4, hωβ] at hk ⊢; exact hk.trans (hy_same_line ω hω).symm
            · rintro rfl; refine ⟨fun ω hω => ?_, by simp [unShiftSiteZ4, Function.update_of_ne hαβ]⟩
              by_cases hωβ : ω = β
              · rw [hωβ]; simp [unShiftSiteZ4, hy_same_line β hαβ.symm]
              · simp [unShiftSiteZ4, hωβ, hy_same_line ω hω]
          simp only [e1, e2]; split_ifs <;> omega
        · intro x; rw [hJβ x, hx₀_eq, hsgn_eq, hyp_un]; split_ifs <;> omega
      · have hd_ng0 : ¬(0 < d) := by omega
        have hx₀_eq : x₀ = yPos := by dsimp [x₀]; simp [hd_ng0]
        have hym_un : yNeg = unShiftSiteZ4 yPos α := by
          ext ω; by_cases hω : ω = α
          · rw [hω]; dsimp [d] at hd_neg1; simp [unShiftSiteZ4]; omega
          · simp [unShiftSiteZ4, Function.update_of_ne hω, hy_same_line ω hω]
        have hsgn_eq : sgn_d = -1 := by dsimp [sgn_d]; simp [hd_ng0]
        have hinR_eq : ∀ t : ℤ, inRange t ↔ t = yPos α := fun t => by
          dsimp [inRange]; simp only [hd_ng0, ↓reduceIte]; dsimp [d] at hd_neg1; omega
        constructor
        · intro x
          rw [hJα_eq x, hx₀_eq, hsgn_eq]
          dsimp only [J_cand]
          simp only [hinR_eq, hsgn_eq]
          have e1 : (onLineP x ∧ x α = yPos α) ↔ x = yPos := by
            constructor
            · rintro ⟨hL, hA⟩; ext ω; by_cases hω : ω = α; exact hω ▸ hA; exact hL ω hω
            · rintro rfl; exact ⟨fun _ _ => rfl, rfl⟩
          have e2 : (onLineB x ∧ x α = yPos α) ↔ x = unShiftSiteZ4 yPos β := by
            constructor
            · rintro ⟨hL, hA⟩; ext ω; by_cases hω : ω = α
              · rw [hω]; simp [unShiftSiteZ4, Function.update_of_ne hαβ, hA]
              · exact hL ω hω
            · rintro rfl; exact ⟨fun _ _ => rfl, by simp [unShiftSiteZ4, Function.update_of_ne hαβ]⟩
          simp only [e1, e2]; split_ifs <;> omega
        · intro x; rw [hJβ x, hx₀_eq, hsgn_eq, hym_un]; split_ifs <;> omega
    intro ⟨x, t⟩
    rw [dualFluxZ4_inv j (x, t)]
    have ht_eq : t = cube3IdxOfMissing (missingOfCube3Idx t) :=
      (cube3IdxOfMissing_missingOfCube3Idx t).symm
    conv_rhs => rw [ht_eq]
    generalize missingOfCube3Idx t = κ
    dsimp only
    have hlc_sq : (lcSign : ℝ) * (lcSign : ℝ) = 1 := by
      dsimp [lcSign]
      by_cases h1 : (γ₁.val + γ₂.val) % 2 = 0 <;> by_cases h2 : α < β <;> simp [h1, h2]
    have hds_sq : (dualSignFin4 κ : ℝ) * (dualSignFin4 κ : ℝ) = 1 := by
      exact_mod_cast dualSignFin4_sq κ
    have hmiss := d2Z4_singlePlaq2_missing_eq x₀ x hαβ hγ hγ1α hγ1β hγ2α hγ2β κ
    have hmul : (dualSignFin4 κ : ℝ) * ((j (x, cube3IdxOfMissing κ) : ℝ)) =
        (dualFluxZ4 j x κ : ℝ) := by unfold dualFluxZ4; push_cast; rfl
    suffices hdual_eq : (dualFluxZ4 j x κ : ℝ) =
        (sgn : ℝ) * ((dualSignFin4 κ : ℝ) * d2Z4 (singlePlaq2 p₀) (x, cube3IdxOfMissing κ)) by
      push_cast
      calc (dualSignFin4 κ : ℝ) * (dualFluxZ4 j x κ : ℝ)
          = (dualSignFin4 κ : ℝ) * ((sgn : ℝ) *
              ((dualSignFin4 κ : ℝ) * d2Z4 (singlePlaq2 p₀) (x, cube3IdxOfMissing κ))) := by
              rw [hdual_eq]
        _ = ((dualSignFin4 κ : ℝ) * (dualSignFin4 κ : ℝ)) *
              ((sgn : ℝ) * d2Z4 (singlePlaq2 p₀) (x, cube3IdxOfMissing κ)) := by ring
        _ = (sgn : ℝ) * d2Z4 (singlePlaq2 p₀) (x, cube3IdxOfMissing κ) := by rw [hds_sq, one_mul]
    dsimp only [p₀]
    rw [hmiss]
    have hlc_cast : (lcSign : ℝ) =
        (if (γ₁.val + γ₂.val) % 2 = 0 then (1 : ℝ) else -1) * (if α < β then 1 else -1) := by
      dsimp [lcSign]; push_cast; split_ifs <;> ring
    dsimp [sgn]
    push_cast
    rw [← hlc_cast]
    by_cases hκα : κ = α
    · subst hκα; simp only [↓reduceIte]; rw [hx₀_props.1 x]; push_cast
      calc (sgn_d : ℝ) * ((if x = x₀ then 1 else 0) - (if x = unShiftSiteZ4 x₀ β then 1 else 0))
          = (sgn_d : ℝ) * ((lcSign : ℝ) * (lcSign : ℝ)) *
              ((if x = x₀ then 1 else 0) - (if x = unShiftSiteZ4 x₀ β then 1 else 0)) := by
              rw [hlc_sq, mul_one]
        _ = (sgn_d : ℝ) * (lcSign : ℝ) *
              ((lcSign : ℝ) * ((if x = x₀ then 1 else 0) - (if x = unShiftSiteZ4 x₀ β then 1 else 0))) := by
              ring
    · by_cases hκβ : κ = β
      · subst hκβ; simp only [hκα, ↓reduceIte]; rw [hx₀_props.2 x]; push_cast
        calc -(sgn_d : ℝ) * ((if x = x₀ then 1 else 0) - (if x = unShiftSiteZ4 x₀ α then 1 else 0))
            = -(sgn_d : ℝ) * ((lcSign : ℝ) * (lcSign : ℝ)) *
                ((if x = x₀ then 1 else 0) - (if x = unShiftSiteZ4 x₀ α then 1 else 0)) := by
                rw [hlc_sq, mul_one]
          _ = (sgn_d : ℝ) * (lcSign : ℝ) *
                (-(lcSign : ℝ) * ((if x = x₀ then 1 else 0) - (if x = unShiftSiteZ4 x₀ α then 1 else 0))) := by
                ring
      · simp only [hκα, hκβ, ↓reduceIte, mul_zero]; rw [hother κ hκα hκβ x]; simp
  · -- Case `d.natAbs = 2`: 4-point rectangle `1 / 2 ≤ siteCoulombZ4 S₀ (J · α)`!
    intro hd2_abs
    let z₀ : SiteZ4 := linePt yPos (lo + 1)
    let u₀ : SiteZ4 := z₀
    let u₁ : SiteZ4 := shiftSiteZ4 z₀ α
    let u₂ : SiteZ4 := unShiftSiteZ4 z₀ β
    let u₃ : SiteZ4 := shiftSiteZ4 (unShiftSiteZ4 z₀ β) α
    have hu₁_eq : u₁ = linePt yPos (lo + 1 + 1) := by
      dsimp [u₁, z₀]; rw [hline_shift]
    have hu₂_eq : u₂ = linePt (unShiftSiteZ4 yPos β) (lo + 1) := by
      dsimp [u₂, z₀, linePt]
      ext ω; by_cases hω : ω = α
      · rw [hω]; simp [unShiftSiteZ4, Function.update_of_ne hαβ]
      · by_cases hωβ : ω = β
        · rw [hωβ]; simp [unShiftSiteZ4, hαβ.symm]
        · simp [unShiftSiteZ4, hω, hωβ]
    have hu₃_eq : u₃ = linePt (unShiftSiteZ4 yPos β) (lo + 1 + 1) := by
      change shiftSiteZ4 u₂ α = _; rw [hu₂_eq, hline_shift]
    have hptsP_eq : ptsP = {u₀, u₁} := by
      dsimp [ptsP]; rw [hd2_abs]
      ext w; simp [Finset.range_add_one, u₀, z₀, hu₁_eq, add_assoc, or_comm]
    have hptsB_eq : ptsB = {u₂, u₃} := by
      dsimp [ptsB]; rw [hd2_abs]
      ext w; simp [Finset.range_add_one, hu₂_eq, hu₃_eq, add_assoc, or_comm]
    have hu01 : u₀ ≠ u₁ := fun h => by
      have hc := congrFun h α; dsimp [u₀, u₁, shiftSiteZ4] at hc; simp at hc
    have hu23 : u₂ ≠ u₃ := fun h => by
      have hc := congrFun h α; dsimp [u₂, u₃, shiftSiteZ4] at hc; simp at hc
    let F4 : Finset SiteZ4 := ptsP ∪ ptsB
    have hF4_sub : F4 ⊆ S₀ := hcand_nz_in_S0
    have hJα_out : ∀ w ∉ F4, dualFluxZ4 j w α = 0 := fun w hw => by
      dsimp [F4] at hw; rw [Finset.mem_union, not_or] at hw
      have np := mt (hmem_pts_iff w).1.mpr hw.1
      have nb := mt (hmem_pts_iff w).2.mpr hw.2
      rw [hJα_eq w]; dsimp [J_cand]; simp only [np, nb, ↓reduceIte, sub_self]
    unfold siteCoulombZ4
    dsimp only
    rw [← Finset.sum_subset hF4_sub fun x _ hx => by rw [hJα_out x hx]; simp]
    have hinner4 : ∀ x ∈ F4,
        (∑ y ∈ S₀, (dualFluxZ4 j x α : ℝ) * (dualFluxZ4 j y α : ℝ) * greenZ4 (subSiteZ4 x y)) =
          ∑ y ∈ F4, (dualFluxZ4 j x α : ℝ) * (dualFluxZ4 j y α : ℝ) * greenZ4 (subSiteZ4 x y) :=
      fun x _ => (Finset.sum_subset hF4_sub fun y _ hy => by rw [hJα_out y hy]; simp).symm
    rw [Finset.sum_congr rfl hinner4]
    have hval_P : ∀ x ∈ ptsP, (dualFluxZ4 j x α : ℝ) = (sgn_d : ℝ) := fun x hx => by
      obtain ⟨hLP, hIR⟩ := (hmem_pts_iff x).1.mp hx
      have hnLB : ¬ onLineB x := fun hLB => hdisj_PB x ⟨hLP, hLB⟩
      rw [hJα_eq x]; dsimp [J_cand]; simp only [hLP, hIR, hnLB, and_self, false_and, ↓reduceIte, sub_zero]
    have hval_B : ∀ x ∈ ptsB, (dualFluxZ4 j x α : ℝ) = -(sgn_d : ℝ) := fun x hx => by
      obtain ⟨hLB, hIR⟩ := (hmem_pts_iff x).2.mp hx
      have hnLP : ¬ onLineP x := fun hLP => hdisj_PB x ⟨hLP, hLB⟩
      rw [hJα_eq x]; dsimp [J_cand]; simp only [hLB, hIR, hnLP, and_self, false_and, ↓reduceIte, zero_sub, Int.cast_neg]
    have hu0_val : (dualFluxZ4 j u₀ α : ℝ) = (sgn_d : ℝ) := hval_P u₀ (by rw [hptsP_eq]; simp)
    have hu1_val : (dualFluxZ4 j u₁ α : ℝ) = (sgn_d : ℝ) := hval_P u₁ (by rw [hptsP_eq]; simp)
    have hu2_val : (dualFluxZ4 j u₂ α : ℝ) = -(sgn_d : ℝ) := hval_B u₂ (by rw [hptsB_eq]; simp)
    have hu3_val : (dualFluxZ4 j u₃ α : ℝ) = -(sgn_d : ℝ) := hval_B u₃ (by rw [hptsB_eq]; simp)
    have hexpand4 : ∀ g : SiteZ4 → ℝ,
        (∑ w ∈ F4, g w) = g u₀ + g u₁ + g u₂ + g u₃ := by
      intro g
      dsimp [F4]
      rw [Finset.sum_union hpts_disj, hptsP_eq, hptsB_eq,
          Finset.sum_pair hu01, Finset.sum_pair hu23]
      ring
    rw [hexpand4]
    simp only [hexpand4, hu0_val, hu1_val, hu2_val, hu3_val]
    have hsgn_sq : (sgn_d : ℝ) * (sgn_d : ℝ) = 1 := by
      dsimp [sgn_d]; split_ifs <;> norm_num
    -- Evaluate the 16 relative displacements `subSiteZ4 u_i u_j`:
    have s_ii : ∀ z : SiteZ4, subSiteZ4 z z = originSiteZ4 := fun z => by
      ext κ; change _ - _ = 0; omega
    have g_01 : greenZ4 (subSiteZ4 u₀ u₁) = greenZ4 (unitSiteZ4 0) := by
      have h : subSiteZ4 u₀ u₁ = unShiftSiteZ4 originSiteZ4 α := by
        ext ω; by_cases hω : ω = α
        · rw [hω]; change u₀ α - (shiftSiteZ4 u₀ α) α = (unShiftSiteZ4 originSiteZ4 α) α
          have h0 : originSiteZ4 α = 0 := rfl
          simp [shiftSiteZ4, unShiftSiteZ4, h0]
        · change u₀ ω - (shiftSiteZ4 u₀ α) ω = (unShiftSiteZ4 originSiteZ4 α) ω
          have h0 : originSiteZ4 ω = 0 := rfl
          simp [shiftSiteZ4, unShiftSiteZ4, hω, h0]
      rw [h, (greenZ4_unit_eq α).2]
    have g_10 : greenZ4 (subSiteZ4 u₁ u₀) = greenZ4 (unitSiteZ4 0) := by
      have h : subSiteZ4 u₁ u₀ = unitSiteZ4 α := by
        ext ω; by_cases hω : ω = α
        · rw [hω]; change (shiftSiteZ4 u₀ α) α - u₀ α = (shiftSiteZ4 originSiteZ4 α) α
          have h0 : originSiteZ4 α = 0 := rfl
          simp [shiftSiteZ4, h0]
        · change (shiftSiteZ4 u₀ α) ω - u₀ ω = (shiftSiteZ4 originSiteZ4 α) ω
          have h0 : originSiteZ4 ω = 0 := rfl
          simp [shiftSiteZ4, hω, h0]
      rw [h, (greenZ4_unit_eq α).1]
    have g_23 : greenZ4 (subSiteZ4 u₂ u₃) = greenZ4 (unitSiteZ4 0) := by
      have h : subSiteZ4 u₂ u₃ = unShiftSiteZ4 originSiteZ4 α := by
        ext ω; by_cases hω : ω = α
        · rw [hω]; change u₂ α - (shiftSiteZ4 u₂ α) α = (unShiftSiteZ4 originSiteZ4 α) α
          have h0 : originSiteZ4 α = 0 := rfl
          simp [shiftSiteZ4, unShiftSiteZ4, h0]
        · change u₂ ω - (shiftSiteZ4 u₂ α) ω = (unShiftSiteZ4 originSiteZ4 α) ω
          have h0 : originSiteZ4 ω = 0 := rfl
          simp [shiftSiteZ4, unShiftSiteZ4, hω, h0]
      rw [h, (greenZ4_unit_eq α).2]
    have g_32 : greenZ4 (subSiteZ4 u₃ u₂) = greenZ4 (unitSiteZ4 0) := by
      have h : subSiteZ4 u₃ u₂ = unitSiteZ4 α := by
        ext ω; by_cases hω : ω = α
        · rw [hω]; change (shiftSiteZ4 u₂ α) α - u₂ α = (shiftSiteZ4 originSiteZ4 α) α
          have h0 : originSiteZ4 α = 0 := rfl
          simp [shiftSiteZ4, h0]
        · change (shiftSiteZ4 u₂ α) ω - u₂ ω = (shiftSiteZ4 originSiteZ4 α) ω
          have h0 : originSiteZ4 ω = 0 := rfl
          simp [shiftSiteZ4, hω, h0]
      rw [h, (greenZ4_unit_eq α).1]
    have g_02 : greenZ4 (subSiteZ4 u₀ u₂) = greenZ4 (unitSiteZ4 0) := by
      have h : subSiteZ4 u₀ u₂ = unitSiteZ4 β := by
        ext ω; by_cases hω : ω = β
        · rw [hω]; change u₀ β - (unShiftSiteZ4 u₀ β) β = (shiftSiteZ4 originSiteZ4 β) β
          have h0 : originSiteZ4 β = 0 := rfl
          simp [shiftSiteZ4, unShiftSiteZ4, h0]
        · change u₀ ω - (unShiftSiteZ4 u₀ β) ω = (shiftSiteZ4 originSiteZ4 β) ω
          have h0 : originSiteZ4 ω = 0 := rfl
          simp [shiftSiteZ4, unShiftSiteZ4, hω, h0]
      rw [h, (greenZ4_unit_eq β).1]
    have g_20 : greenZ4 (subSiteZ4 u₂ u₀) = greenZ4 (unitSiteZ4 0) := by
      have h : subSiteZ4 u₂ u₀ = unShiftSiteZ4 originSiteZ4 β := by
        ext ω; by_cases hω : ω = β
        · rw [hω]; change (unShiftSiteZ4 u₀ β) β - u₀ β = (unShiftSiteZ4 originSiteZ4 β) β
          have h0 : originSiteZ4 β = 0 := rfl
          simp [unShiftSiteZ4, h0]
        · change (unShiftSiteZ4 u₀ β) ω - u₀ ω = (unShiftSiteZ4 originSiteZ4 β) ω
          have h0 : originSiteZ4 ω = 0 := rfl
          simp [unShiftSiteZ4, hω, h0]
      rw [h, (greenZ4_unit_eq β).2]
    have hu₃_comm : u₃ = unShiftSiteZ4 u₁ β := by
      dsimp [u₃, u₁]; exact (shiftSiteZ4_unShiftSiteZ4_comm z₀ hαβ.symm)
    have g_13 : greenZ4 (subSiteZ4 u₁ u₃) = greenZ4 (unitSiteZ4 0) := by
      have h : subSiteZ4 u₁ u₃ = unitSiteZ4 β := by
        rw [hu₃_comm]
        ext ω; by_cases hω : ω = β
        · rw [hω]; change u₁ β - (unShiftSiteZ4 u₁ β) β = (shiftSiteZ4 originSiteZ4 β) β
          have h0 : originSiteZ4 β = 0 := rfl
          simp [shiftSiteZ4, unShiftSiteZ4, h0]
        · change u₁ ω - (unShiftSiteZ4 u₁ β) ω = (shiftSiteZ4 originSiteZ4 β) ω
          have h0 : originSiteZ4 ω = 0 := rfl
          simp [shiftSiteZ4, unShiftSiteZ4, hω, h0]
      rw [h, (greenZ4_unit_eq β).1]
    have g_31 : greenZ4 (subSiteZ4 u₃ u₁) = greenZ4 (unitSiteZ4 0) := by
      have h : subSiteZ4 u₃ u₁ = unShiftSiteZ4 originSiteZ4 β := by
        rw [hu₃_comm]
        ext ω; by_cases hω : ω = β
        · rw [hω]; change (unShiftSiteZ4 u₁ β) β - u₁ β = (unShiftSiteZ4 originSiteZ4 β) β
          have h0 : originSiteZ4 β = 0 := rfl
          simp [unShiftSiteZ4, h0]
        · change (unShiftSiteZ4 u₁ β) ω - u₁ ω = (unShiftSiteZ4 originSiteZ4 β) ω
          have h0 : originSiteZ4 ω = 0 := rfl
          simp [unShiftSiteZ4, hω, h0]
      rw [h, (greenZ4_unit_eq β).2]
    have hne_03 : subSiteZ4 u₀ u₃ ≠ originSiteZ4 := fun h => by
      have hc := congrFun h α
      dsimp [u₀, u₃, subSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4] at hc
      simp [Function.update_of_ne hαβ] at hc
    have hne_30 : subSiteZ4 u₃ u₀ ≠ originSiteZ4 := fun h => by
      have hc := congrFun h α
      dsimp [u₀, u₃, subSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4] at hc
      simp [Function.update_of_ne hαβ] at hc
    have hne_12 : subSiteZ4 u₁ u₂ ≠ originSiteZ4 := fun h => by
      have hc := congrFun h α
      dsimp [u₁, u₂, u₀, subSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4] at hc
      simp [Function.update_of_ne hαβ] at hc
    have hne_21 : subSiteZ4 u₂ u₁ ≠ originSiteZ4 := fun h => by
      have hc := congrFun h α
      dsimp [u₁, u₂, u₀, subSiteZ4, shiftSiteZ4, unShiftSiteZ4, originSiteZ4] at hc
      simp [Function.update_of_ne hαβ] at hc
    rw [s_ii, s_ii, s_ii, s_ii, g_01, g_10, g_23, g_32, g_02, g_20, g_13, g_31]
    have d1 := greenZ4_le_unit_of_ne_origin hne_03
    have d2 := greenZ4_le_unit_of_ne_origin hne_30
    have d3 := greenZ4_le_unit_of_ne_origin hne_12
    have d4 := greenZ4_le_unit_of_ne_origin hne_21
    have h01 := greenZ4_origin_sub_unit 0
    have hsimp :
        (sgn_d : ℝ) * (sgn_d : ℝ) * greenZ4 originSiteZ4 +
          (sgn_d : ℝ) * (sgn_d : ℝ) * greenZ4 (unitSiteZ4 0) +
          (sgn_d : ℝ) * -(sgn_d : ℝ) * greenZ4 (unitSiteZ4 0) +
          (sgn_d : ℝ) * -(sgn_d : ℝ) * greenZ4 (subSiteZ4 u₀ u₃) +
        ((sgn_d : ℝ) * (sgn_d : ℝ) * greenZ4 (unitSiteZ4 0) +
          (sgn_d : ℝ) * (sgn_d : ℝ) * greenZ4 originSiteZ4 +
          (sgn_d : ℝ) * -(sgn_d : ℝ) * greenZ4 (subSiteZ4 u₁ u₂) +
          (sgn_d : ℝ) * -(sgn_d : ℝ) * greenZ4 (unitSiteZ4 0)) +
        (-(sgn_d : ℝ) * (sgn_d : ℝ) * greenZ4 (unitSiteZ4 0) +
          -(sgn_d : ℝ) * (sgn_d : ℝ) * greenZ4 (subSiteZ4 u₂ u₁) +
          -(sgn_d : ℝ) * -(sgn_d : ℝ) * greenZ4 originSiteZ4 +
          -(sgn_d : ℝ) * -(sgn_d : ℝ) * greenZ4 (unitSiteZ4 0)) +
        (-(sgn_d : ℝ) * (sgn_d : ℝ) * greenZ4 (subSiteZ4 u₃ u₀) +
          -(sgn_d : ℝ) * (sgn_d : ℝ) * greenZ4 (unitSiteZ4 0) +
          -(sgn_d : ℝ) * -(sgn_d : ℝ) * greenZ4 (unitSiteZ4 0) +
          -(sgn_d : ℝ) * -(sgn_d : ℝ) * greenZ4 originSiteZ4) =
        ((sgn_d : ℝ) * (sgn_d : ℝ)) *
          (4 * greenZ4 originSiteZ4 - greenZ4 (subSiteZ4 u₀ u₃) - greenZ4 (subSiteZ4 u₃ u₀) -
            greenZ4 (subSiteZ4 u₁ u₂) - greenZ4 (subSiteZ4 u₂ u₁)) := by ring
    rw [hsimp, hsgn_sq, one_mul]
    linarith

/-- **Cycle-Free Integer Monopole 3-Current Hodge–Coulomb Gap on `ℤ⁴`**:
For any `w ∈ ℓ²(P(ℤ⁴))` whose exterior derivative `d2Z4 w` equals an integer 3-current `j`
supported in `C : Finset Cube3Z4`:
1. If `j ≠ 0`, then `1 / 2 ≤ ∑' q, projOperatorPlaqZ4 w q ^ 2`.
2. Either `3 / 4 ≤ ∑' q, projOperatorPlaqZ4 w q ^ 2`, or `j = 0`, or `j = ± d2Z4 (singlePlaq2 p₀)`
   for a single elementary plaquette `p₀ : PlaquetteZ4`. -/
theorem integer_current_projOperator_gap
    {w : PlaquetteZ4 → ℝ} (hw : Summable (fun p => w p ^ 2))
    {j : Cube3Z4 → ℤ} {C : Finset Cube3Z4}
    (hj : ∀ c ∉ C, j c = 0)
    (hd2 : ∀ c : Cube3Z4, d2Z4 w c = (j c : ℝ)) :
    ((∃ c : Cube3Z4, j c ≠ 0) →
      (1 / 2 : ℝ) ≤ ∑' q : PlaquetteZ4, projOperatorPlaqZ4 w q ^ 2) ∧
    ((3 / 4 : ℝ) ≤ (∑' q : PlaquetteZ4, projOperatorPlaqZ4 w q ^ 2) ∨
      (∀ c : Cube3Z4, j c = 0) ∨
      ∃ (p₀ : PlaquetteZ4) (sgn : ℤ), (sgn = 1 ∨ sgn = -1) ∧
        ∀ c : Cube3Z4, (j c : ℝ) = (sgn : ℝ) * d2Z4 (singlePlaq2 p₀) c) := by
  rw [tsum_sq_projOperatorPlaqZ4_eq_coulomb hw hj hd2]
  let S₀ : Finset SiteZ4 := C.image Prod.fst
  have hS₀ : ∀ c ∈ C, c.1 ∈ S₀ := fun c hc => Finset.mem_image.mpr ⟨c, hc, rfl⟩
  rw [coulombEnergyZ4_eq_sum_dualFlux hj hS₀]
  have hJ_supp : ∀ (α : Fin 4) (x : SiteZ4), x ∉ S₀ → dualFluxZ4 j x α = 0 := fun α x hx => by
    unfold dualFluxZ4
    rw [hj (x, cube3IdxOfMissing α) (fun hc => hx (hS₀ _ hc)), mul_zero]
  have hkirch := kirchhoff_dualFluxZ4_of_eq_d2Z4 hd2
  have hmean : ∀ α : Fin 4, (∑ x ∈ S₀, dualFluxZ4 j x α) = 0 :=
    sum_dualFlux_eq_zero_of_kirchhoff (fun x hx α => hJ_supp α x hx) hkirch
  let rDir (α : Fin 4) : ℤ := ∑ x ∈ S₀, dualFluxZ4 j x α ^ 2
  let rTot : ℤ := ∑ α : Fin 4, rDir α
  have hrDir_nn : ∀ α : Fin 4, 0 ≤ rDir α :=
    fun α => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrDir_even : ∀ α : Fin 4, 2 ∣ rDir α :=
    fun α => (site_laplacian_zero_mean_bounds S₀ (hJ_supp α) (hmean α)).1
  have hrTot_even : 2 ∣ rTot := Finset.dvd_sum fun α _ => hrDir_even α
  have hcoul_nn : ∀ α : Fin 4, 0 ≤ siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α) :=
    fun α => (siteCoulombZ4_nonneg_and_amgm S₀ (hJ_supp α)).1
  -- No single direction can carry all non-zero current:
  have hno_single_dir : ∀ α : Fin 4,
      (∀ β : Fin 4, β ≠ α → rDir β = 0) → rDir α = 0 := by
    intro α hrest
    have hrest_zero : ∀ β : Fin 4, β ≠ α → ∀ x : SiteZ4, dualFluxZ4 j x β = 0 := by
      intro β hβα x
      by_cases hx : x ∈ S₀
      · have h0 := hrest β hβα
        have hle := Finset.single_le_sum (f := fun z => dualFluxZ4 j z β ^ 2)
          (fun _ _ => sq_nonneg _) hx
        have hsq0 : dualFluxZ4 j x β ^ 2 = 0 := by have hnn := sq_nonneg (dualFluxZ4 j x β); dsimp [rDir] at h0; omega
        exact sq_eq_zero_iff.mp hsq0
      · exact hJ_supp β x hx
    have hconst : ∀ x : SiteZ4, dualFluxZ4 j (shiftSiteZ4 x α) α = dualFluxZ4 j x α := by
      intro x
      have hk := hkirch x
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)] at hk
      have h0 : (∑ κ ∈ Finset.univ.erase α,
          (dualFluxZ4 j (shiftSiteZ4 x κ) κ - dualFluxZ4 j x κ)) = 0 :=
        Finset.sum_eq_zero fun κ hκ => by
          have hne : κ ≠ α := (Finset.mem_erase.mp hκ).1
          rw [hrest_zero κ hne, hrest_zero κ hne, sub_self]
      omega
    have hall0 : ∀ x ∈ S₀, dualFluxZ4 j x α = 0 := by
      intro x _
      let M : ℕ := S₀.sup (fun z => (z α).natAbs) + (x α).natAbs + 1
      have hiter : ∀ n : ℕ,
          dualFluxZ4 j (Function.update x α (x α + (n : ℤ))) α = dualFluxZ4 j x α := by
        intro n
        induction n with
        | zero =>
          have h0 : Function.update x α (x α + ((0 : ℕ) : ℤ)) = x := by
            ext κ; by_cases h : κ = α <;> simp [h]
          rw [h0]
        | succ m ih =>
          have hsh : Function.update x α (x α + ((m + 1 : ℕ) : ℤ)) =
              shiftSiteZ4 (Function.update x α (x α + (m : ℤ))) α := by
            ext κ; by_cases h : κ = α
            · subst h; simp [shiftSiteZ4]; ring
            · simp [shiftSiteZ4, h]
          rw [hsh, hconst, ih]
      have hout : Function.update x α (x α + (M : ℤ)) ∉ S₀ := fun hm => by
        have hle : ((Function.update x α (x α + (M : ℤ))) α).natAbs ≤
            S₀.sup (fun z => (z α).natAbs) := Finset.le_sup (f := fun z => (z α).natAbs) hm
        simp only [Function.update_self] at hle
        dsimp [M] at hle; omega
      rw [← hiter M, hJ_supp α _ hout]
    exact Finset.sum_eq_zero fun x hx => by rw [hall0 x hx]; ring
  -- Global AM-GM bound `rTot ^ 2 ≤ E_0 * D_tot`:
  have hglobal_cs : ∀ D_bound : ℝ,
      0 < D_bound →
      (∑ α : Fin 4, ∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) *
        laplacianSiteZ4 (fun z => (dualFluxZ4 j z α : ℝ)) x) ≤ D_bound →
      ((rTot : ℝ) ^ 2 / D_bound) ≤ ∑ α : Fin 4, siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α) := by
    intro D_bound hD_pos hD_le
    by_cases hr0 : rTot = 0
    · rw [hr0]; simp; exact Finset.sum_nonneg fun α _ => hcoul_nn α
    · have hr_pos : 0 < (rTot : ℝ) := by
        have hnn : 0 ≤ rTot := Finset.sum_nonneg fun α _ => hrDir_nn α
        have hgt : 0 < rTot := lt_of_le_of_ne hnn (Ne.symm hr0)
        exact_mod_cast hgt
      let lam : ℝ := D_bound / (rTot : ℝ)
      have hlam_pos : 0 < lam := div_pos hD_pos hr_pos
      have hsum_amgm : 2 * (rTot : ℝ) ≤
          lam * (∑ α : Fin 4, siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α)) +
            (1 / lam) * D_bound := by
        have h1 : 2 * (rTot : ℝ) = ∑ α : Fin 4, 2 * (∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) ^ 2) := by
          dsimp [rTot, rDir]; push_cast; rw [Finset.mul_sum]
        rw [h1]
        calc (∑ α : Fin 4, 2 * (∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) ^ 2))
            ≤ ∑ α : Fin 4, (lam * siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α) +
                (1 / lam) * (∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) *
                  laplacianSiteZ4 (fun z => (dualFluxZ4 j z α : ℝ)) x)) :=
              Finset.sum_le_sum fun α _ =>
                (siteCoulombZ4_nonneg_and_amgm S₀ (hJ_supp α)).2 lam hlam_pos
          _ = lam * (∑ α : Fin 4, siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α)) +
              (1 / lam) * (∑ α : Fin 4, ∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) *
                laplacianSiteZ4 (fun z => (dualFluxZ4 j z α : ℝ)) x) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ lam * (∑ α : Fin 4, siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α)) +
              (1 / lam) * D_bound :=
              add_le_add_right (mul_le_mul_of_nonneg_left hD_le (by positivity)) _
      have hcancel : (1 / lam) * D_bound = (rTot : ℝ) := by
        dsimp [lam]; field_simp [ne_of_gt hD_pos, ne_of_gt hr_pos]
      rw [hcancel] at hsum_amgm
      have hle_lam : (rTot : ℝ) ≤ lam * (∑ α : Fin 4, siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α)) := by
        linarith
      dsimp [lam] at hle_lam
      rw [div_le_iff₀ hD_pos]
      have h2 := mul_le_mul_of_nonneg_left hle_lam (le_of_lt hr_pos)
      have hrew : (rTot : ℝ) * (D_bound / (rTot : ℝ) *
          ∑ α : Fin 4, siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α)) =
          (∑ α : Fin 4, siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α)) * D_bound := by
        field_simp [ne_of_gt hr_pos]
      rw [← sq] at h2; linarith
  -- Main dichotomy by `rTot ∈ {0, 4, 6, 8, 10, ≥ 12}`:
  suffices hmain :
      (∀ c : Cube3Z4, j c = 0) ∨
      ((1 / 2 : ℝ) ≤ (∑ α : Fin 4, siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α)) ∧
        ∃ (p₀ : PlaquetteZ4) (sgn : ℤ), (sgn = 1 ∨ sgn = -1) ∧
          ∀ c : Cube3Z4, (j c : ℝ) = (sgn : ℝ) * d2Z4 (singlePlaq2 p₀) c) ∨
      ((3 / 4 : ℝ) ≤ ∑ α : Fin 4, siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α)) by
    rcases hmain with h0 | ⟨hge_half, hsingle⟩ | hge_34
    · refine ⟨fun ⟨c, hc⟩ => absurd (h0 c) hc, Or.inr (Or.inl h0)⟩
    · exact ⟨fun _ => hge_half, Or.inr (Or.inr hsingle)⟩
    · exact ⟨fun _ => by linarith, Or.inl hge_34⟩
  by_cases hr0 : rTot = 0
  · refine Or.inl fun c => ?_
    by_cases hc : c ∈ C
    · rw [dualFluxZ4_inv j c]
      let α := missingOfCube3Idx c.2
      have hrα0 : rDir α = 0 := by
        have hle := Finset.single_le_sum (f := rDir) (fun _ _ => hrDir_nn _) (Finset.mem_univ α)
        have hnn := hrDir_nn α; dsimp [rTot] at hr0; omega
      have hsq0 : dualFluxZ4 j c.1 α ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun z => dualFluxZ4 j z α ^ 2)
          (fun _ _ => sq_nonneg _) (hS₀ c hc)
        have hnn := sq_nonneg (dualFluxZ4 j c.1 α); dsimp [rDir] at hrα0; omega
      rw [sq_eq_zero_iff.mp hsq0, mul_zero]
    · exact hj c hc
  -- When `rTot ≠ 0`, every `rDir α ≤ rTot - 2` (since no single direction can carry `rTot`):
  have hrDir_le_sub2 : ∀ α : Fin 4, rDir α ≤ rTot - 2 := by
    intro α
    by_contra hgt
    have hrest_sum : (∑ β ∈ Finset.univ.erase α, rDir β) < 2 := by
      have hsp := Finset.add_sum_erase Finset.univ rDir (Finset.mem_univ α)
      dsimp [rTot] at hgt; omega
    have hrest0 : ∀ β : Fin 4, β ≠ α → rDir β = 0 := by
      intro β hβα
      have hle := Finset.single_le_sum (f := rDir) (fun _ _ => hrDir_nn _)
        (Finset.mem_erase.mpr ⟨hβα, Finset.mem_univ β⟩)
      obtain ⟨k, hk⟩ := hrDir_even β
      have hnn := hrDir_nn β
      omega
    have hα0 := hno_single_dir α hrest0
    have htot0 : rTot = 0 := by
      dsimp [rTot]; rw [← Finset.add_sum_erase Finset.univ rDir (Finset.mem_univ α), hα0, zero_add]
      exact Finset.sum_eq_zero fun β hβ => hrest0 β (Finset.mem_erase.mp hβ).1
    exact hr0 htot0
  have hrTot_ge4 : 4 ≤ rTot := by
    have hnn : 0 ≤ rTot := Finset.sum_nonneg fun α _ => hrDir_nn α
    obtain ⟨k, hk⟩ := hrTot_even
    by_cases hk1 : rTot = 2
    · -- If `rTot = 2`, every `rDir α ≤ 0`, impossible!
      have hall0 : ∀ α : Fin 4, rDir α = 0 := fun α => by
        have h1 := hrDir_nn α; have h2 := hrDir_le_sub2 α; omega
      have h0 : rTot = 0 := Finset.sum_eq_zero fun α _ => hall0 α
      omega
    · omega
  by_cases hr12 : 12 ≤ rTot
  · -- Case `rTot ≥ 12`: `D ≤ 16 rTot`, so `E_0 ≥ rTot / 16 ≥ 12 / 16 = 3 / 4`:
    refine Or.inr (Or.inr ?_)
    have hr_real : (12 : ℝ) ≤ (rTot : ℝ) := by exact_mod_cast hr12
    have hD_le : (∑ α : Fin 4, ∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) *
        laplacianSiteZ4 (fun z => (dualFluxZ4 j z α : ℝ)) x) ≤ 16 * (rTot : ℝ) := by
      calc (∑ α : Fin 4, ∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) *
              laplacianSiteZ4 (fun z => (dualFluxZ4 j z α : ℝ)) x)
          ≤ ∑ α : Fin 4, 16 * (rDir α : ℝ) :=
            Finset.sum_le_sum fun α _ =>
              (site_laplacian_zero_mean_bounds S₀ (hJ_supp α) (hmean α)).2.1
        _ = 16 * (rTot : ℝ) := by dsimp [rTot]; push_cast; rw [Finset.mul_sum]
    have hcs := hglobal_cs (16 * (rTot : ℝ)) (by linarith) hD_le
    have hge : (3 / 4 : ℝ) ≤ (rTot : ℝ) ^ 2 / (16 * (rTot : ℝ)) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    exact le_trans hge hcs
  · -- Now `4 ≤ rTot < 12` and `2 ∣ rTot`, so `rTot ∈ {4, 6, 8, 10}`!
    have hr_cases : rTot = 4 ∨ rTot = 6 ∨ rTot = 8 ∨ rTot = 10 := by
      obtain ⟨k, hk⟩ := hrTot_even; omega
    -- Helper convexity lemma for 4 non-negative even integers `a_α ≤ r - 2` summing to `r`:
    have hsum_sq_even4 :
        (∑ α : Fin 4, (rDir α : ℝ) ^ 2) ≤ ((rTot : ℝ) - 2) ^ 2 + 4 := by
      by_cases hex_max : ∃ α₀ : Fin 4, rDir α₀ = rTot - 2
      · obtain ⟨α₀, hα₀⟩ := hex_max
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α₀), hα₀]
        have hrem_sum : (∑ β ∈ Finset.univ.erase α₀, (rDir β : ℝ)) = 2 := by
          have hsp := Finset.add_sum_erase Finset.univ rDir (Finset.mem_univ α₀)
          have hsp_r : (rDir α₀ : ℝ) + (∑ β ∈ Finset.univ.erase α₀, (rDir β : ℝ)) = (rTot : ℝ) := by
            exact_mod_cast hsp
          rw [hα₀] at hsp_r; push_cast at hsp_r; linarith
        have hrem_sq : (∑ β ∈ Finset.univ.erase α₀, (rDir β : ℝ) ^ 2) ≤
            (∑ β ∈ Finset.univ.erase α₀, (rDir β : ℝ)) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun β _ => by exact_mod_cast hrDir_nn β
        rw [hrem_sum] at hrem_sq
        push_cast; linarith
      · rw [not_exists] at hex_max
        have hall_le4 : ∀ α : Fin 4, rDir α ≤ rTot - 4 := fun α => by
          have h1 := hrDir_le_sub2 α
          have hne := hex_max α
          obtain ⟨k, hk⟩ := hrDir_even α
          obtain ⟨m, hm⟩ := hrTot_even
          omega
        have h1 : (∑ α : Fin 4, (rDir α : ℝ) ^ 2) ≤
            ∑ α : Fin 4, ((rTot : ℝ) - 4) * (rDir α : ℝ) :=
          Finset.sum_le_sum fun α _ => by
            have hle : (rDir α : ℝ) ≤ (rTot : ℝ) - 4 := by exact_mod_cast hall_le4 α
            have hnn : 0 ≤ (rDir α : ℝ) := by exact_mod_cast hrDir_nn α
            nlinarith
        have h2 : (∑ α : Fin 4, ((rTot : ℝ) - 4) * (rDir α : ℝ)) =
            ((rTot : ℝ) - 4) * (rTot : ℝ) := by
          rw [← Finset.mul_sum]; dsimp [rTot]; push_cast; rfl
        have hr_ge4_r : (4 : ℝ) ≤ (rTot : ℝ) := by exact_mod_cast hrTot_ge4
        nlinarith
    rcases hr_cases with hr4 | hr6 | hr8 | hr10
    · -- Case `rTot = 4`: `(2, 2, 0, 0)` -> `E_0 ≥ 1/2` AND `j = ± d2Z4 (singlePlaq2 p₀)`!
      refine Or.inr (Or.inl ?_)
      have hle2 : ∀ α : Fin 4, rDir α ≤ 2 := fun α => by have h := hrDir_le_sub2 α; omega
      have h02 : ∀ α : Fin 4, rDir α = 0 ∨ rDir α = 2 := fun α => by
        have h1 := hrDir_nn α; have h2 := hle2 α; obtain ⟨k, hk⟩ := hrDir_even α; omega
      have hex_α : ∃ α : Fin 4, rDir α = 2 := by
        by_contra hno
        rw [not_exists] at hno
        have hall0 : ∀ α, rDir α = 0 := fun α => (h02 α).resolve_right (hno α)
        have h0 : rTot = 0 := Finset.sum_eq_zero fun α _ => hall0 α
        omega
      obtain ⟨α, hα2⟩ := hex_α
      have hex_β : ∃ β : Fin 4, β ≠ α ∧ rDir β = 2 := by
        by_contra hno
        rw [not_exists] at hno
        have hrest0 : ∀ β : Fin 4, β ≠ α → rDir β = 0 := fun β hne =>
          (h02 β).resolve_right (not_and.mp (hno β) hne)
        have h0 : rTot = 2 := by
          dsimp [rTot]; rw [← Finset.add_sum_erase Finset.univ rDir (Finset.mem_univ α), hα2,
            Finset.sum_eq_zero fun β hβ => hrest0 β (Finset.mem_erase.mp hβ).1, add_zero]
        omega
      obtain ⟨β, hβα, hβ2⟩ := hex_β
      have hother0 : ∀ γ : Fin 4, γ ≠ α → γ ≠ β → ∀ x : SiteZ4, dualFluxZ4 j x γ = 0 := by
        intro γ hγα hγβ x
        have hrγ0 : rDir γ = 0 := by
          have hsub : ({α, β} : Finset (Fin 4)) ⊆ Finset.univ.erase γ := by
            intro κ hκ; simp only [Finset.mem_insert, Finset.mem_singleton] at hκ
            rcases hκ with rfl | rfl
            · exact Finset.mem_erase.mpr ⟨hγα.symm, Finset.mem_univ _⟩
            · exact Finset.mem_erase.mpr ⟨hγβ.symm, Finset.mem_univ _⟩
          have h4_le : 4 ≤ ∑ κ ∈ Finset.univ.erase γ, rDir κ := by
            calc (4 : ℤ) = ∑ κ ∈ ({α, β} : Finset (Fin 4)), rDir κ := by
                    rw [Finset.sum_pair hβα.symm, hα2, hβ2]; norm_num
              _ ≤ ∑ κ ∈ Finset.univ.erase γ, rDir κ :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hrDir_nn _
          have hsp := Finset.add_sum_erase Finset.univ rDir (Finset.mem_univ γ)
          have hnn := hrDir_nn γ
          dsimp [rTot] at hr4; omega
        by_cases hx : x ∈ S₀
        · have hle := Finset.single_le_sum (f := fun z => dualFluxZ4 j z γ ^ 2)
            (fun _ _ => sq_nonneg _) hx
          have hsq0 : dualFluxZ4 j x γ ^ 2 = 0 := by have hnn := sq_nonneg (dualFluxZ4 j x γ); dsimp [rDir] at hrγ0; omega
          exact sq_eq_zero_iff.mp hsq0
        · exact hJ_supp γ x hx
      have hα_q := siteCoulombZ4_ge_quarter_of_sq_sum_eq_two S₀ (hJ_supp α) (hmean α) hα2
      obtain ⟨hβ_ge, yPos, hyPos, yNeg, hyNeg, hy_ne, hJβ⟩ :=
        siteCoulombZ4_ge_quarter_of_sq_sum_eq_two S₀ (hJ_supp β) (hmean β) hβ2
      have hge_half : (1 / 2 : ℝ) ≤ ∑ κ : Fin 4, siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x κ) := by
        calc (1 / 2 : ℝ) = 1 / 4 + 1 / 4 := by norm_num
          _ ≤ siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α) +
                siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x β) := add_le_add hα_q.1 hβ_ge
          _ = ∑ κ ∈ ({α, β} : Finset (Fin 4)), siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x κ) := by
                rw [Finset.sum_pair hβα.symm]
          _ ≤ ∑ κ : Fin 4, siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x κ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun κ _ _ => hcoul_nn κ
      have hclass := two_direction_kirchhoff_classification hj hS₀ hkirch hβα.symm hother0
        hyPos hyNeg hy_ne hJβ
      have hd1 : (yNeg α - yPos α).natAbs = 1 := by
        have h := hclass.2.2.1; dsimp [rDir] at hα2; omega
      exact ⟨hge_half, hclass.2.2.2.1 hd1⟩
    · -- Case `rTot = 6`: either `(2, 2, 2, 0)` or `(4, 2, 0, 0)`, both `≥ 3 / 4`!
      refine Or.inr (Or.inr ?_)
      by_cases hex4 : ∃ α : Fin 4, rDir α = 4
      · -- `(4, 2, 0, 0)` subcase:
        obtain ⟨α, hα4⟩ := hex4
        have hrem2 : (∑ κ ∈ Finset.univ.erase α, rDir κ) = 2 := by
          have hsp := Finset.add_sum_erase Finset.univ rDir (Finset.mem_univ α)
          dsimp [rTot] at hr6; omega
        have h02_rem : ∀ κ ∈ Finset.univ.erase α, rDir κ = 0 ∨ rDir κ = 2 := by
          intro κ hκ
          have hle := Finset.single_le_sum (f := rDir) (fun _ _ => hrDir_nn _) hκ
          have hnn := hrDir_nn κ; obtain ⟨k, hk⟩ := hrDir_even κ; omega
        have hex_β : ∃ β ∈ Finset.univ.erase α, rDir β = 2 := by
          by_contra hno
          rw [not_exists] at hno
          have hall0 : ∀ κ ∈ Finset.univ.erase α, rDir κ = 0 := fun κ hκ =>
            (h02_rem κ hκ).resolve_right (not_and.mp (hno κ) hκ)
          have h0 : (∑ κ ∈ Finset.univ.erase α, rDir κ) = 0 := Finset.sum_eq_zero hall0
          omega
        obtain ⟨β, hβ_er, hβ2⟩ := hex_β
        have hβα : β ≠ α := (Finset.mem_erase.mp hβ_er).1
        have hother0 : ∀ γ : Fin 4, γ ≠ α → γ ≠ β → ∀ x : SiteZ4, dualFluxZ4 j x γ = 0 := by
          intro γ hγα hγβ x
          have hrγ0 : rDir γ = 0 := by
            have hsp := Finset.add_sum_erase (Finset.univ.erase α) rDir hβ_er
            have hγ_mem : γ ∈ (Finset.univ.erase α).erase β :=
              Finset.mem_erase.mpr ⟨hγβ, Finset.mem_erase.mpr ⟨hγα, Finset.mem_univ γ⟩⟩
            have hle := Finset.single_le_sum (f := rDir) (fun _ _ => hrDir_nn _) hγ_mem
            have hnn := hrDir_nn γ; omega
          by_cases hx : x ∈ S₀
          · have hle := Finset.single_le_sum (f := fun z => dualFluxZ4 j z γ ^ 2)
              (fun _ _ => sq_nonneg _) hx
            have hsq0 : dualFluxZ4 j x γ ^ 2 = 0 := by have hnn := sq_nonneg (dualFluxZ4 j x γ); dsimp [rDir] at hrγ0; omega
            exact sq_eq_zero_iff.mp hsq0
          · exact hJ_supp γ x hx
        obtain ⟨hβ_ge, yPos, hyPos, yNeg, hyNeg, hy_ne, hJβ⟩ :=
          siteCoulombZ4_ge_quarter_of_sq_sum_eq_two S₀ (hJ_supp β) (hmean β) hβ2
        have hclass := two_direction_kirchhoff_classification hj hS₀ hkirch hβα.symm hother0
          hyPos hyNeg hy_ne hJβ
        have hd2_abs : (yNeg α - yPos α).natAbs = 2 := by
          have h := hclass.2.2.1; dsimp [rDir] at hα4; omega
        have hα_ge := hclass.2.2.2.2 hd2_abs
        calc (3 / 4 : ℝ) = 1 / 2 + 1 / 4 := by norm_num
          _ ≤ siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α) +
                siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x β) := add_le_add hα_ge hβ_ge
          _ = ∑ κ ∈ ({α, β} : Finset (Fin 4)), siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x κ) := by
                rw [Finset.sum_pair hβα.symm]
          _ ≤ ∑ κ : Fin 4, siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x κ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun κ _ _ => hcoul_nn κ
      · -- `(2, 2, 2, 0)` subcase: all `rDir α ∈ {0, 2}` summing to `6`, so exactly three `= 2`:
        rw [not_exists] at hex4
        have h02 : ∀ α : Fin 4, rDir α = 0 ∨ rDir α = 2 := fun α => by
          have h1 := hrDir_nn α; have h2 := hrDir_le_sub2 α; have hne4 := hex4 α
          obtain ⟨k, hk⟩ := hrDir_even α; omega
        have hterm_ge : ∀ α : Fin 4,
            ((rDir α : ℝ) / 8) ≤ siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α) := by
          intro α
          rcases h02 α with h0 | h2
          · rw [h0]; simp; exact hcoul_nn α
          · rw [h2]; norm_num
            exact (siteCoulombZ4_ge_quarter_of_sq_sum_eq_two S₀ (hJ_supp α) (hmean α) h2).1
        calc (3 / 4 : ℝ) = (rTot : ℝ) / 8 := by rw [hr6]; norm_num
          _ = ∑ α : Fin 4, (rDir α : ℝ) / 8 := by dsimp [rTot]; push_cast; rw [Finset.sum_div]
          _ ≤ ∑ α : Fin 4, siteCoulombZ4 S₀ (fun x => dualFluxZ4 j x α) :=
                Finset.sum_le_sum fun α _ => hterm_ge α
    · -- Case `rTot = 8`: `2 D ≤ 16 * 8 + ((8 - 2)^2 + 4) = 128 + 40 = 168 ⇒ D ≤ 84 ⇒ E_0 ≥ 64 / 84 > 3 / 4`:
      refine Or.inr (Or.inr ?_)
      have hD_le : (∑ α : Fin 4, ∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) *
          laplacianSiteZ4 (fun z => (dualFluxZ4 j z α : ℝ)) x) ≤ 84 := by
        have h2D : 2 * (∑ α : Fin 4, ∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) *
            laplacianSiteZ4 (fun z => (dualFluxZ4 j z α : ℝ)) x) ≤
            16 * (rTot : ℝ) + ∑ α : Fin 4, (rDir α : ℝ) ^ 2 := by
          calc 2 * (∑ α : Fin 4, ∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) *
                  laplacianSiteZ4 (fun z => (dualFluxZ4 j z α : ℝ)) x)
              = ∑ α : Fin 4, 2 * (∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) *
                  laplacianSiteZ4 (fun z => (dualFluxZ4 j z α : ℝ)) x) := Finset.mul_sum _ _ _
            _ ≤ ∑ α : Fin 4, (16 * (rDir α : ℝ) + (rDir α : ℝ) ^ 2) :=
                  Finset.sum_le_sum fun α _ =>
                    (site_laplacian_zero_mean_bounds S₀ (hJ_supp α) (hmean α)).2.2
            _ = 16 * (rTot : ℝ) + ∑ α : Fin 4, (rDir α : ℝ) ^ 2 := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp [rTot]; push_cast; rfl
        have hr8_r : (rTot : ℝ) = 8 := by exact_mod_cast hr8
        rw [hr8_r] at hsum_sq_even4 h2D; linarith
      have hcs := hglobal_cs 84 (by norm_num) hD_le
      have hr8_r : (rTot : ℝ) = 8 := by exact_mod_cast hr8
      rw [hr8_r] at hcs
      linarith
    · -- Case `rTot = 10`: `2 D ≤ 16 * 10 + ((10 - 2)^2 + 4) = 160 + 68 = 228 ⇒ D ≤ 114 ⇒ E_0 ≥ 100 / 114 > 3 / 4`:
      refine Or.inr (Or.inr ?_)
      have hD_le : (∑ α : Fin 4, ∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) *
          laplacianSiteZ4 (fun z => (dualFluxZ4 j z α : ℝ)) x) ≤ 114 := by
        have h2D : 2 * (∑ α : Fin 4, ∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) *
            laplacianSiteZ4 (fun z => (dualFluxZ4 j z α : ℝ)) x) ≤
            16 * (rTot : ℝ) + ∑ α : Fin 4, (rDir α : ℝ) ^ 2 := by
          calc 2 * (∑ α : Fin 4, ∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) *
                  laplacianSiteZ4 (fun z => (dualFluxZ4 j z α : ℝ)) x)
              = ∑ α : Fin 4, 2 * (∑ x ∈ S₀, (dualFluxZ4 j x α : ℝ) *
                  laplacianSiteZ4 (fun z => (dualFluxZ4 j z α : ℝ)) x) := Finset.mul_sum _ _ _
            _ ≤ ∑ α : Fin 4, (16 * (rDir α : ℝ) + (rDir α : ℝ) ^ 2) :=
                  Finset.sum_le_sum fun α _ =>
                    (site_laplacian_zero_mean_bounds S₀ (hJ_supp α) (hmean α)).2.2
            _ = 16 * (rTot : ℝ) + ∑ α : Fin 4, (rDir α : ℝ) ^ 2 := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp [rTot]; push_cast; rfl
        have hr10_r : (rTot : ℝ) = 10 := by exact_mod_cast hr10
        rw [hr10_r] at hsum_sq_even4 h2D; linarith
      have hcs := hglobal_cs 114 (by norm_num) hD_le
      have hr10_r : (rTot : ℝ) = 10 := by exact_mod_cast hr10
      rw [hr10_r] at hcs
      linarith

/-! ## Section 3: Two-Stage Probabilistic Rounding & 4-Face Gram Exclusion (`k ≤ 3`) -/

private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (h0 : f 0 = 0) (hd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ f u := by
  have hdf : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hcont : ContinuousOn f (Ici 0) := hdf.continuous.continuousOn
  have hdiff : DifferentiableOn ℝ f (interior (Ici 0)) :=
    fun x _ => (hd x).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hcont hdiff fun x hx => by
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact hnn x (le_of_lt hx)
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_refl 0
  have hle := hmono h0_mem hu hu
  rwa [h0] at hle

/-- Elementary alternating Taylor bounds for `sin u` and `cos u` on `u ≥ 0`. -/
theorem trig_taylor_bounds_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u ∧
      1 - u ^ 2 / 2 ≤ Real.cos u ∧
      u - u ^ 3 / 6 ≤ Real.sin u ∧
      Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 ∧
      Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 ∧
      1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ Real.cos u := by
  have h1 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x := fun x hx => by
    have h := nonneg_of_hasDerivAt_nonneg (f := fun t => t - Real.sin t)
      (f' := fun t => 1 - Real.cos t) (by simp)
      (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      (fun t _ => by linarith [Real.cos_le_one t]) hx
    linarith
  have h2 : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := fun x hx => by
    have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
      (f' := fun t => t - Real.sin t) (by simp)
      (fun t => ((Real.hasDerivAt_cos t).sub
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
        (by push_cast; ring))
      (fun t ht => by linarith [h1 t ht]) hx
    linarith
  have h3 : ∀ x : ℝ, 0 ≤ x → x - x ^ 3 / 6 ≤ Real.sin x := fun x hx => by
    have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.sin t - (t - t ^ 3 / 6))
      (f' := fun t => Real.cos t - (1 - t ^ 2 / 2)) (by simp)
      (fun t => ((Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv
        (by push_cast; ring))
      (fun t ht => by linarith [h2 t ht]) hx
    linarith
  have h4 : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := fun x hx => by
    have h := nonneg_of_hasDerivAt_nonneg
      (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (f' := fun t => Real.sin t - (t - t ^ 3 / 6)) (by simp)
      (fun t => ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv
        (by push_cast; ring))
      (fun t ht => by linarith [h3 t ht]) hx
    linarith
  have h5 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := fun x hx => by
    have h := nonneg_of_hasDerivAt_nonneg
      (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (by simp)
      (fun t => ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv
        (by push_cast; ring))
      (fun t ht => by linarith [h4 t ht]) hx
    linarith
  have h6 : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := fun x hx => by
    have h := nonneg_of_hasDerivAt_nonneg
      (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) (by simp)
      (fun t => ((Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv
        (by push_cast; ring))
      (fun t ht => by linarith [h5 t ht]) hx
    linarith
  exact ⟨h1 u hu, h2 u hu, h3 u hu, h4 u hu, h5 u hu, h6 u hu⟩

/-- Variance-plus-mean bell profile `B(x) = x²` on `[0, π/2]` and `π²/2 - (π - x)²` on `(π/2, π]`. -/
noncomputable def roundingBell (x : ℝ) : ℝ :=
  if x ≤ Real.pi / 2 then x ^ 2 else Real.pi ^ 2 / 2 - (Real.pi - x) ^ 2

/-- Global upper bound `roundingBell x ≤ (18 / 7) * (1 - Real.cos x)` on `[0, π]`. -/
theorem roundingBell_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi) :
    roundingBell x ≤ (18 / 7) * (1 - Real.cos x) := by
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  unfold roundingBell
  split_ifs with hhalf
  · have hcos := (trig_taylor_bounds_of_nonneg hx0).2.2.2.1
    have hx_ub : x ≤ 1.5708 := by linarith
    have hx2_ub : x ^ 2 ≤ 2.47 := by nlinarith
    have h4 : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    have hdiff : 0 ≤ x ^ 2 * (2 / 7 - (3 / 28) * x ^ 2) :=
      mul_nonneg (sq_nonneg x) (by linarith)
    nlinarith
  · rw [not_le] at hhalf
    let u : ℝ := Real.pi - x
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u < 1.5708 := by dsimp [u]; linarith
    let y : ℝ := u ^ 2
    have hy0 : 0 ≤ y := sq_nonneg u
    have hy_ub : y ≤ 5 / 2 := by dsimp [y]; nlinarith
    have hcos_x : Real.cos x = -Real.cos u := by
      have hx_eq : x = Real.pi - u := by dsimp [u]; ring
      rw [hx_eq, Real.cos_pi_sub]
    have hcos_u := (trig_taylor_bounds_of_nonneg hu0).2.2.2.2.2
    have hy_pows : u ^ 4 = y ^ 2 ∧ u ^ 6 = y ^ 3 := by dsimp [y]; constructor <;> ring
    rw [hy_pows.1, hy_pows.2] at hcos_u
    have htail : y ^ 2 * (11 / 288) ≤ y ^ 2 / 24 - y ^ 3 / 720 := by
      have h1 : 11 / 288 ≤ 1 / 24 - y / 720 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg y)
      linarith
    have hpi2_ub : Real.pi ^ 2 < 9.869651 := by nlinarith
    have hsq_complete : 0 ≤ (11 / 112 : ℝ) * (y - 16 / 11) ^ 2 := by positivity
    rw [hcos_x]
    change Real.pi ^ 2 / 2 - y ≤ (18 / 7) * (1 - -Real.cos u)
    linarith

/-- Jordan-type quadratic lower bound `x ^ 2 ≤ (Real.pi ^ 2 / 2) * (1 - Real.cos x)` for `|x| ≤ π`. -/
theorem sq_le_pi_sq_div_two_mul_one_sub_cos_of_abs_le {x : ℝ} (hx : |x| ≤ Real.pi) :
    x ^ 2 ≤ (Real.pi ^ 2 / 2) * (1 - Real.cos x) := by
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  let u : ℝ := |x|
  have hu0 : 0 ≤ u := abs_nonneg x
  have hu1 : u ≤ Real.pi := hx
  have hsq : x ^ 2 = u ^ 2 := (sq_abs x).symm
  have hcos_eq : Real.cos x = Real.cos u := (Real.cos_abs x).symm
  rw [hsq, hcos_eq]
  by_cases hhalf : u ≤ Real.pi / 2
  · have hbell := roundingBell_le hu0 hu1
    unfold roundingBell at hbell
    simp only [hhalf, ↓reduceIte] at hbell
    have h1c : 0 ≤ 1 - Real.cos u := by linarith [Real.cos_le_one u]
    have hcoeff : (18 / 7 : ℝ) ≤ Real.pi ^ 2 / 2 := by nlinarith
    exact le_trans hbell (mul_le_mul_of_nonneg_right hcoeff h1c)
  · rw [not_le] at hhalf
    let v : ℝ := Real.pi - u
    have hv0 : 0 ≤ v := by dsimp [v]; linarith
    have hv_ub : v ≤ 1.5708 := by dsimp [v]; linarith
    have hcos_u : Real.cos u = -Real.cos v := by
      have hu_eq : u = Real.pi - v := by dsimp [v]; ring
      rw [hu_eq, Real.cos_pi_sub]
    have hcos_v := (trig_taylor_bounds_of_nonneg hv0).2.1
    rw [hcos_u]
    have hpi2 : Real.pi ^ 2 < 9.869651 := by nlinarith
    have hlin_v : 0 ≤ v * (2 * Real.pi - (1 + Real.pi ^ 2 / 4) * v) :=
      mul_nonneg hv0 (by nlinarith)
    have hid : (Real.pi ^ 2 / 2) * (2 - v ^ 2 / 2) - (Real.pi - v) ^ 2 =
        v * (2 * Real.pi - (1 + Real.pi ^ 2 / 4) * v) := by ring
    have hu_eq : u ^ 2 = (Real.pi - v) ^ 2 := by dsimp [v]; ring
    rw [hu_eq]
    nlinarith

/-- If `plaqIncSignZ4 p e ≠ 0`, then `|plaqIncSignZ4 p e| = 1` and `plaqIncSignZ4 p e ^ 2 = 1`. -/
theorem plaqIncSignZ4_abs_and_sq_of_ne_zero {p : PlaquetteZ4} {e : LinkZ4}
    (h : plaqIncSignZ4 p e ≠ 0) :
    (plaqIncSignZ4 p e = 1 ∨ plaqIncSignZ4 p e = -1) ∧
      |plaqIncSignZ4 p e| = 1 ∧ plaqIncSignZ4 p e ^ 2 = 1 := by
  have heq := plaqIncSignZ4_eq p e
  have hpm : plaqIncSignZ4 p e = 1 ∨ plaqIncSignZ4 p e = -1 := by
    split_ifs at heq with c1 c2 c3 c4
    · exact Or.inl heq
    · exact Or.inl heq
    · exact Or.inr heq
    · exact Or.inr heq
    · exact absurd heq h
  rcases hpm with h1 | hm1
  · exact ⟨Or.inl h1, by simp [h1], by simp [h1]⟩
  · exact ⟨Or.inr hm1, by simp [hm1], by simp [hm1]⟩

/-- Global off-diagonal projector entry bound: for every `p ≠ q`, `|projPlaqZ4 p q| ≤ contactTZ4`. -/
theorem abs_projPlaqZ4_offDiag_le_contactTZ4 {p q : PlaquetteZ4} (hne : p ≠ q) :
    |projPlaqZ4 p q| ≤ contactTZ4 := by
  have ht := contactTZ4_bounds.1
  have hs := contactSZ4_bounds.2
  by_cases hpar : p.1.2 = q.1.2
  · exact le_trans (abs_projPlaqZ4_parallel_le hpar hne) (by linarith)
  · by_cases hex : ∃ e : LinkZ4, plaqIncSignZ4 p e ≠ 0 ∧ plaqIncSignZ4 q e ≠ 0
    · obtain ⟨e, hpe, hqe⟩ := hex
      rw [projPlaqZ4_perp_share_edge hpar hpe hqe, abs_mul, abs_neg, abs_mul,
          (plaqIncSignZ4_abs_and_sq_of_ne_zero hpe).2.1,
          (plaqIncSignZ4_abs_and_sq_of_ne_zero hqe).2.1,
          one_mul, one_mul, abs_of_nonneg (by linarith)]
    · have hno : ∀ e : LinkZ4, plaqIncSignZ4 p e = 0 ∨ plaqIncSignZ4 q e = 0 := fun e => by
        by_contra hboth
        rw [not_or] at hboth
        exact hex ⟨e, hboth.1, hboth.2⟩
      exact le_trans (abs_projPlaqZ4_mixed_noncontact_le hpar hno) (by linarith)

/-- Finite Gram-matrix evaluation of `‖P φ‖₂²` for any `φ` vanishing outside `S : Finset PlaquetteZ4`. -/
theorem tsum_sq_projOperatorPlaqZ4_finset_eq {φ : PlaquetteZ4 → ℝ} (S : Finset PlaquetteZ4)
    (hsupp : ∀ p ∉ S, φ p = 0) :
    (∑' q : PlaquetteZ4, projOperatorPlaqZ4 φ q ^ 2) =
      ∑ p₁ ∈ S, ∑ p₂ ∈ S, φ p₁ * φ p₂ * projPlaqZ4 p₁ p₂ := by
  have hpt : (fun q : PlaquetteZ4 => projOperatorPlaqZ4 φ q ^ 2) =
      fun q => ∑ p₁ ∈ S, ∑ p₂ ∈ S, (φ p₁ * φ p₂) * (projPlaqZ4 q p₁ * projPlaqZ4 q p₂) := by
    funext q
    rw [projOperatorPlaqZ4_finset_eq S hsupp q, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p₂ _ => by ring
  rw [hpt]
  have hsum_inner : ∀ p₁ p₂ : PlaquetteZ4,
      Summable (fun q : PlaquetteZ4 => (φ p₁ * φ p₂) * (projPlaqZ4 q p₁ * projPlaqZ4 q p₂)) :=
    fun p₁ p₂ => ((tsum_mul_abs_le_sqrt_tsum_sq
      (summable_sq_projPlaqZ4 p₁) (summable_sq_projPlaqZ4 p₂)).2.1).mul_left _
  rw [Summable.tsum_finsetSum fun p₁ _ => summable_sum fun p₂ _ => hsum_inner p₁ p₂]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Summable.tsum_finsetSum fun p₂ _ => hsum_inner p₁ p₂]
  refine Finset.sum_congr rfl fun p₂ _ => ?_
  rw [tsum_mul_left, tsum_projPlaqZ4_mul_projPlaqZ4]

/-- Finite support of `d2Z4 m` for any `m : PlaquetteZ4 → ℤ` supported in `S : Finset PlaquetteZ4`. -/
theorem exists_finset_support_d2Z4_int {m : PlaquetteZ4 → ℤ} (S : Finset PlaquetteZ4)
    (hsupp : ∀ p ∉ S, m p = 0) :
    ∃ C_m : Finset Cube3Z4, ∀ c ∉ C_m, d2Z4 m c = 0 := by
  let cubesNearSite (x : SiteZ4) : Finset Cube3Z4 :=
    Finset.univ.biUnion fun t : Cube3Idx =>
      ({(x, t)} : Finset Cube3Z4) ∪
        (Finset.univ.image fun α : Fin 4 => ((unShiftSiteZ4 x α, t) : Cube3Z4))
  let C_m : Finset Cube3Z4 := S.biUnion fun p => cubesNearSite p.1.1
  refine ⟨C_m, fun c hc => ?_⟩
  have hface_zero : ∀ f ∈ ({cubeFace_bc_hi c, cubeFace_bc_lo c, cubeFace_ac_hi c,
      cubeFace_ac_lo c, cubeFace_ab_hi c, cubeFace_ab_lo c} : Finset PlaquetteZ4),
      m f = 0 := by
    intro f hf
    by_cases hfS : f ∈ S
    · exfalso; apply hc
      refine Finset.mem_biUnion.mpr ⟨f, hfS, ?_⟩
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
    · exact hsupp f hfS
  rw [d2Z4_eq_faces,
      hface_zero (cubeFace_bc_hi c) (by simp),
      hface_zero (cubeFace_bc_lo c) (by simp),
      hface_zero (cubeFace_ac_hi c) (by simp),
      hface_zero (cubeFace_ac_lo c) (by simp),
      hface_zero (cubeFace_ab_hi c) (by simp),
      hface_zero (cubeFace_ab_lo c) (by simp)]
  ring

/-- Signed restriction cochain `v_A(p) = if p ∈ A then s(p) else 0`. -/
def signedSubCochainZ4 (s : PlaquetteZ4 → ℤ) (A : Finset PlaquetteZ4) (p : PlaquetteZ4) : ℤ :=
  if p ∈ A then s p else 0

/-- Exact fair-coin identity on `V.powerset`:
`∑_{A ∈ V.powerset} ‖P(h - v_A)‖₂² = 2^|V| * (|V| / 8 + (1 / 4) * ‖P(2h - v_V)‖₂²)`. -/
theorem sum_powerset_projOperator_fair_coin
    {h : PlaquetteZ4 → ℝ} (hh : Summable (fun p => h p ^ 2))
    (V : Finset PlaquetteZ4) {s : PlaquetteZ4 → ℤ}
    (hs : ∀ p ∈ V, s p = 1 ∨ s p = -1) :
    (∑ A ∈ V.powerset,
      ∑' q : PlaquetteZ4,
        projOperatorPlaqZ4 (fun p => h p - (signedSubCochainZ4 s A p : ℝ)) q ^ 2) =
      ((2 : ℝ) ^ V.card) *
        ((V.card : ℝ) / 8 +
          (1 / 4) * ∑' q : PlaquetteZ4,
            projOperatorPlaqZ4 (fun p => 2 * h p - (signedSubCochainZ4 s V p : ℝ)) q ^ 2) := by
  let σ (A : Finset PlaquetteZ4) (p : PlaquetteZ4) : ℝ := if p ∈ A then 1 else -1
  have hcoin1 : ∀ p ∈ V, (∑ A ∈ V.powerset, σ A p) = 0 := by
    intro p hp
    let flip (A : Finset PlaquetteZ4) : Finset PlaquetteZ4 :=
      if p ∈ A then A.erase p else insert p A
    have hinv : ∀ B : Finset PlaquetteZ4, flip (flip B) = B := fun B => by
      dsimp [flip]
      by_cases hm : p ∈ B
      · simp [hm, Finset.insert_erase hm]
      · simp [hm, Finset.erase_insert hm]
    have hbij : (∑ A ∈ V.powerset, σ A p) = ∑ A ∈ V.powerset, σ (flip A) p := by
      refine Finset.sum_bij (fun A _ => flip A) ?_ ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_powerset] at hA ⊢
        dsimp [flip]; split_ifs with hm
        · exact Subset.trans (Finset.erase_subset p A) hA
        · exact Finset.insert_subset_iff.mpr ⟨hp, hA⟩
      · intro A₁ _ A₂ _ heq; rw [← hinv A₁, heq, hinv A₂]
      · intro B hB
        refine ⟨flip B, ?_, hinv B⟩
        rw [Finset.mem_powerset] at hB ⊢
        dsimp [flip]; split_ifs with hm
        · exact Subset.trans (Finset.erase_subset p B) hB
        · exact Finset.insert_subset_iff.mpr ⟨hp, hB⟩
      · intro A _; rw [hinv A]
    have hneg : ∀ A : Finset PlaquetteZ4, σ (flip A) p = -σ A p := fun A => by
      dsimp [σ, flip]
      by_cases hm : p ∈ A <;> simp [hm]
    simp_rw [hneg, Finset.sum_neg_distrib] at hbij
    linarith
  have hcoin2 : ∀ p₁ ∈ V, ∀ p₂ ∈ V,
      (∑ A ∈ V.powerset, σ A p₁ * σ A p₂) = if p₁ = p₂ then (2 : ℝ) ^ V.card else 0 := by
    intro p₁ hp₁ p₂ hp₂
    by_cases h12 : p₁ = p₂
    · subst h12
      simp only [↓reduceIte]
      have hsq1 : ∀ A : Finset PlaquetteZ4, σ A p₁ * σ A p₁ = 1 := fun A => by
        dsimp [σ]; split_ifs <;> norm_num
      simp_rw [hsq1, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow,
        Nat.cast_ofNat]
    · simp only [h12, ↓reduceIte]
      let flip (A : Finset PlaquetteZ4) : Finset PlaquetteZ4 :=
        if p₁ ∈ A then A.erase p₁ else insert p₁ A
      have hinv : ∀ B : Finset PlaquetteZ4, flip (flip B) = B := fun B => by
        dsimp [flip]
        by_cases hm : p₁ ∈ B
        · simp [hm, Finset.insert_erase hm]
        · simp [hm, Finset.erase_insert hm]
      have hbij : (∑ A ∈ V.powerset, σ A p₁ * σ A p₂) =
          ∑ A ∈ V.powerset, σ (flip A) p₁ * σ (flip A) p₂ := by
        refine Finset.sum_bij (fun A _ => flip A) ?_ ?_ ?_ ?_
        · intro A hA
          rw [Finset.mem_powerset] at hA ⊢
          dsimp [flip]; split_ifs with hm
          · exact Subset.trans (Finset.erase_subset p₁ A) hA
          · exact Finset.insert_subset_iff.mpr ⟨hp₁, hA⟩
        · intro A₁ _ A₂ _ heq; rw [← hinv A₁, heq, hinv A₂]
        · intro B hB
          refine ⟨flip B, ?_, hinv B⟩
          rw [Finset.mem_powerset] at hB ⊢
          dsimp [flip]; split_ifs with hm
          · exact Subset.trans (Finset.erase_subset p₁ B) hB
          · exact Finset.insert_subset_iff.mpr ⟨hp₁, hB⟩
        · intro A _; rw [hinv A]
      have hneg : ∀ A : Finset PlaquetteZ4,
          σ (flip A) p₁ * σ (flip A) p₂ = -(σ A p₁ * σ A p₂) := fun A => by
        dsimp [σ, flip]
        by_cases hm : p₁ ∈ A <;> by_cases hm2 : p₂ ∈ A <;> simp [hm, hm2, Ne.symm h12]
      simp_rw [hneg, Finset.sum_neg_distrib] at hbij
      linarith
  have hv_l2 : ∀ A : Finset PlaquetteZ4,
      Summable (fun p : PlaquetteZ4 => ((signedSubCochainZ4 s A p : ℝ)) ^ 2) := fun A =>
    summable_of_ne_finset_zero (s := A) fun p hp => by unfold signedSubCochainZ4; simp [hp]
  have hdiff_l2 : ∀ A : Finset PlaquetteZ4,
      Summable (fun p : PlaquetteZ4 => (h p - (signedSubCochainZ4 s A p : ℝ)) ^ 2) :=
    fun A => summable_sq_sub hh (hv_l2 A)
  have h2_l2 : Summable (fun p : PlaquetteZ4 => (2 * h p - (signedSubCochainZ4 s V p : ℝ)) ^ 2) :=
    summable_sq_sub ((hh.mul_left 4).congr fun p => by ring) (hv_l2 V)
  let M_q (q : PlaquetteZ4) : ℝ :=
    projOperatorPlaqZ4 (fun p => 2 * h p - (signedSubCochainZ4 s V p : ℝ)) q
  have hM_l2 : Summable (fun q : PlaquetteZ4 => M_q q ^ 2) :=
    (summable_sq_projOperatorPlaqZ4 h2_l2).1
  have hPA_eq : ∀ A ∈ V.powerset, ∀ q : PlaquetteZ4,
      projOperatorPlaqZ4 (fun p => h p - (signedSubCochainZ4 s A p : ℝ)) q =
        (1 / 2) * M_q q - (1 / 2) * ∑ p ∈ V, σ A p * (s p : ℝ) * projPlaqZ4 q p := by
    intro A hA q
    have hsubV : A ⊆ V := Finset.mem_powerset.mp hA
    let δA (p : PlaquetteZ4) : ℝ :=
      if p ∈ V then σ A p * (s p : ℝ) else 0
    have hδ_supp : ∀ p ∉ V, δA p = 0 := fun p hp => by dsimp [δA]; simp [hp]
    have hδ_l2 : Summable (fun p : PlaquetteZ4 => δA p ^ 2) :=
      summable_of_ne_finset_zero (s := V) fun p hp => by rw [hδ_supp p hp]; simp
    have hlin_pt : ∀ p : PlaquetteZ4,
        h p - (signedSubCochainZ4 s A p : ℝ) =
          (1 / 2) * (2 * h p - (signedSubCochainZ4 s V p : ℝ)) - (1 / 2) * δA p := by
      intro p
      dsimp [signedSubCochainZ4, δA, σ]
      by_cases hpV : p ∈ V
      · by_cases hpA : p ∈ A
        · simp only [hpV, hpA, ↓reduceIte]; ring
        · simp only [hpV, hpA, ↓reduceIte]; ring
      · have hpA : p ∉ A := fun hm => hpV (hsubV hm)
        simp only [hpV, hpA, ↓reduceIte]; ring
    have hs1 := summable_projOperatorPlaqZ4_term h2_l2 q
    have hs2 := summable_projOperatorPlaqZ4_term hδ_l2 q
    unfold projOperatorPlaqZ4
    have hrew : (fun p : PlaquetteZ4 => projPlaqZ4 p q * (h p - (signedSubCochainZ4 s A p : ℝ))) =
        fun p => (1 / 2) * (projPlaqZ4 p q * (2 * h p - (signedSubCochainZ4 s V p : ℝ))) -
          (1 / 2) * (projPlaqZ4 p q * δA p) := by
      funext p; rw [hlin_pt p]; ring
    rw [hrew, Summable.tsum_sub (hs1.mul_left _) (hs2.mul_left _),
        tsum_mul_left, tsum_mul_left]
    congr 1
    have hfin := projOperatorPlaqZ4_finset_eq V hδ_supp q
    unfold projOperatorPlaqZ4 at hfin
    rw [hfin]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    dsimp [δA]; simp [hp]
  rw [← Summable.tsum_finsetSum fun A _ => (summable_sq_projOperatorPlaqZ4 (hdiff_l2 A)).1]
  have hpointwise_q : ∀ q : PlaquetteZ4,
      (∑ A ∈ V.powerset,
        projOperatorPlaqZ4 (fun p => h p - (signedSubCochainZ4 s A p : ℝ)) q ^ 2) =
      ((2 : ℝ) ^ V.card) *
        ((1 / 4) * M_q q ^ 2 + (1 / 4) * ∑ p ∈ V, projPlaqZ4 q p ^ 2) := by
    intro q
    have hcongr : (∑ A ∈ V.powerset,
        projOperatorPlaqZ4 (fun p => h p - (signedSubCochainZ4 s A p : ℝ)) q ^ 2) =
        ∑ A ∈ V.powerset,
          ((1 / 4) * M_q q ^ 2 -
            (1 / 2) * M_q q * (∑ p ∈ V, σ A p * (s p : ℝ) * projPlaqZ4 q p) +
            (1 / 4) * (∑ p₁ ∈ V, ∑ p₂ ∈ V,
              (σ A p₁ * σ A p₂) * ((s p₁ : ℝ) * (s p₂ : ℝ) * projPlaqZ4 q p₁ * projPlaqZ4 q p₂))) := by
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [hPA_eq A hA q]
      have hsq_sum : (∑ p ∈ V, σ A p * (s p : ℝ) * projPlaqZ4 q p) ^ 2 =
          ∑ p₁ ∈ V, ∑ p₂ ∈ V,
            (σ A p₁ * σ A p₂) * ((s p₁ : ℝ) * (s p₂ : ℝ) * projPlaqZ4 q p₁ * projPlaqZ4 q p₂) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p₂ _ => by ring
      linarith
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hterm1 : (∑ _A ∈ V.powerset, (1 / 4 : ℝ) * M_q q ^ 2) =
        ((2 : ℝ) ^ V.card) * ((1 / 4) * M_q q ^ 2) := by
      rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hterm2 : (∑ A ∈ V.powerset,
        (1 / 2) * M_q q * (∑ p ∈ V, σ A p * (s p : ℝ) * projPlaqZ4 q p)) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpull : (∑ A ∈ V.powerset, (1 / 2) * M_q q * (σ A p * (s p : ℝ) * projPlaqZ4 q p)) =
          ((1 / 2) * M_q q * (s p : ℝ) * projPlaqZ4 q p) * ∑ A ∈ V.powerset, σ A p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ => by ring
      rw [hpull, hcoin1 p hp, mul_zero]
    have hterm3 : (∑ A ∈ V.powerset,
        (1 / 4 : ℝ) * (∑ p₁ ∈ V, ∑ p₂ ∈ V,
          (σ A p₁ * σ A p₂) * ((s p₁ : ℝ) * (s p₂ : ℝ) * projPlaqZ4 q p₁ * projPlaqZ4 q p₂))) =
        ((2 : ℝ) ^ V.card) * ((1 / 4) * ∑ p ∈ V, projPlaqZ4 q p ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hswap2 : (∑ p₁ ∈ V, ∑ A ∈ V.powerset, ∑ p₂ ∈ V,
          (σ A p₁ * σ A p₂) * ((s p₁ : ℝ) * (s p₂ : ℝ) * projPlaqZ4 q p₁ * projPlaqZ4 q p₂)) =
          ((2 : ℝ) ^ V.card) * ∑ p ∈ V, projPlaqZ4 q p ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single p₁
          (fun p₂ hp₂ h21 => by
            have hp_pull : (∑ A ∈ V.powerset,
                (σ A p₁ * σ A p₂) * ((s p₁ : ℝ) * (s p₂ : ℝ) * projPlaqZ4 q p₁ * projPlaqZ4 q p₂)) =
                ((s p₁ : ℝ) * (s p₂ : ℝ) * projPlaqZ4 q p₁ * projPlaqZ4 q p₂) *
                  ∑ A ∈ V.powerset, σ A p₁ * σ A p₂ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hp_pull, hcoin2 p₁ hp₁ p₂ hp₂]
            simp [Ne.symm h21])
          (fun h => absurd hp₁ h)]
        have hp_pull : (∑ A ∈ V.powerset,
            (σ A p₁ * σ A p₁) * ((s p₁ : ℝ) * (s p₁ : ℝ) * projPlaqZ4 q p₁ * projPlaqZ4 q p₁)) =
            ((s p₁ : ℝ) * (s p₁ : ℝ) * projPlaqZ4 q p₁ ^ 2) *
              ∑ A ∈ V.powerset, σ A p₁ * σ A p₁ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hs2_one : (s p₁ : ℝ) * (s p₁ : ℝ) = 1 := by
          rcases hs p₁ hp₁ with h1 | hm1
          · simp [h1]
          · simp [hm1]
        rw [hp_pull, hcoin2 p₁ hp₁ p₁ hp₁, hs2_one]
        simp; ring
      rw [hswap2]; ring
    rw [hterm1, hterm2, hterm3]; ring
  simp_rw [hpointwise_q]
  rw [tsum_mul_left]
  congr 1
  have hP_sum : Summable (fun q : PlaquetteZ4 => ∑ p ∈ V, projPlaqZ4 q p ^ 2) :=
    summable_sum fun p _ => summable_sq_projPlaqZ4 p
  rw [Summable.tsum_add (hM_l2.mul_left _) (hP_sum.mul_left _),
      tsum_mul_left, tsum_mul_left,
      Summable.tsum_finsetSum fun p _ => summable_sq_projPlaqZ4 p]
  simp_rw [tsum_sq_projPlaqZ4_eq_half, Finset.sum_const, nsmul_eq_mul]
  dsimp [M_q]
  ring

private theorem sum_powerset_split_mem {G : Finset PlaquetteZ4} {a : PlaquetteZ4} (ha : a ∈ G)
    (f : Finset PlaquetteZ4 → ℝ) :
    (∑ V ∈ G.powerset, f V) =
      ∑ U ∈ (G.erase a).powerset, (f U + f (insert a U)) := by
  have hG : insert a (G.erase a) = G := Finset.insert_erase ha
  have hna : a ∉ G.erase a := Finset.notMem_erase a G
  conv_lhs => rw [← hG, Finset.powerset_insert]
  rw [Finset.sum_union (Finset.disjoint_left.mpr fun V h1 h2 => by
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp h2
        exact hna (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a U))),
      Finset.sum_image fun U₁ hU₁ U₂ hU₂ h => by
        have n1 : a ∉ U₁ := fun m => hna (Finset.mem_powerset.mp hU₁ m)
        have n2 : a ∉ U₂ := fun m => hna (Finset.mem_powerset.mp hU₂ m)
        simpa [Finset.erase_insert n1, Finset.erase_insert n2] using congrArg (·.erase a) h,
      ← Finset.sum_add_distrib]

private theorem finset_bernoulli_moments (F : Finset PlaquetteZ4) (q : PlaquetteZ4 → ℝ) :
    let W (G : Finset PlaquetteZ4) (V : Finset PlaquetteZ4) : ℝ :=
      (∏ p ∈ V, q p) * (∏ p ∈ G \ V, (1 - q p))
    let ξ (V : Finset PlaquetteZ4) (p : PlaquetteZ4) : ℝ :=
      (if p ∈ V then (1 : ℝ) else 0) - q p
    (∑ V ∈ F.powerset, W F V) = 1 ∧
      (∀ p ∈ F, (∑ V ∈ F.powerset, W F V * (if p ∈ V then (1 : ℝ) else 0)) = q p) ∧
      (∀ p ∈ F, (∑ V ∈ F.powerset, W F V * ξ V p) = 0) ∧
      (∀ p₁ ∈ F, ∀ p₂ ∈ F,
        (∑ V ∈ F.powerset, W F V * (ξ V p₁ * ξ V p₂)) =
          if p₁ = p₂ then q p₁ * (1 - q p₁) else 0) := by
  intro W ξ
  have hW_split : ∀ (G : Finset PlaquetteZ4) (a : PlaquetteZ4), a ∈ G →
      ∀ U ∈ (G.erase a).powerset,
        W G U = (1 - q a) * W (G.erase a) U ∧
        W G (insert a U) = q a * W (G.erase a) U := by
    intro G a ha U hU
    have hsub : U ⊆ G.erase a := Finset.mem_powerset.mp hU
    have haU : a ∉ U := fun hm => Finset.notMem_erase a G (hsub hm)
    have hsdiff1 : G \ U = insert a ((G.erase a) \ U) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hxG, hxU⟩
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨⟨hxa, hxG⟩, hxU⟩
      · rintro (rfl | ⟨⟨_, hxG⟩, hxU⟩)
        · exact ⟨ha, haU⟩
        · exact ⟨hxG, hxU⟩
    have hna_sdiff : a ∉ (G.erase a) \ U := fun hm =>
      Finset.notMem_erase a G (Finset.mem_sdiff.mp hm).1
    have hsdiff2 : G \ insert a U = (G.erase a) \ U := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    refine ⟨?_, ?_⟩
    · dsimp [W]; rw [hsdiff1, Finset.prod_insert hna_sdiff]; ring
    · dsimp [W]; rw [Finset.prod_insert haU, hsdiff2]; ring
  have hsum1 : ∀ G : Finset PlaquetteZ4, (∑ V ∈ G.powerset, W G V) = 1 := by
    intro G
    induction G using Finset.induction_on with
    | empty => simp [W]
    | @insert a G' ha ih =>
      rw [sum_powerset_split_mem (Finset.mem_insert_self a G')]
      have her : (insert a G').erase a = G' := Finset.erase_insert ha
      have hcongr : (∑ U ∈ ((insert a G').erase a).powerset,
          (W (insert a G') U + W (insert a G') (insert a U))) =
          ∑ U ∈ G'.powerset, W G' U := by
        rw [her]
        refine Finset.sum_congr rfl fun U hU => ?_
        have hU' : U ∈ ((insert a G').erase a).powerset := by rwa [her]
        obtain ⟨w1, w2⟩ := hW_split (insert a G') a (Finset.mem_insert_self a G') U hU'
        rw [w1, w2, her]; ring
      rw [hcongr, ih]
  refine ⟨hsum1 F, ?_, ?_, ?_⟩
  · intro p hp
    rw [sum_powerset_split_mem hp]
    have hcongr : (∑ U ∈ (F.erase p).powerset,
        (W F U * (if p ∈ U then (1 : ℝ) else 0) +
          W F (insert p U) * (if p ∈ insert p U then (1 : ℝ) else 0))) =
        q p * ∑ U ∈ (F.erase p).powerset, W (F.erase p) U := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hpU : p ∉ U := fun hm => Finset.notMem_erase p F (Finset.mem_powerset.mp hU hm)
      obtain ⟨w1, w2⟩ := hW_split F p hp U hU
      simp [hpU, w1, w2]
    rw [hcongr, hsum1 (F.erase p), mul_one]
  · intro p hp
    rw [sum_powerset_split_mem hp]
    refine Finset.sum_eq_zero fun U hU => ?_
    have hpU : p ∉ U := fun hm => Finset.notMem_erase p F (Finset.mem_powerset.mp hU hm)
    obtain ⟨w1, w2⟩ := hW_split F p hp U hU
    dsimp [ξ]
    simp only [hpU, Finset.mem_insert_self, ↓reduceIte, w1, w2]
    ring
  · intro p₁ hp₁ p₂ hp₂
    by_cases h12 : p₁ = p₂
    · subst h12
      simp only [↓reduceIte]
      rw [sum_powerset_split_mem hp₁]
      have hcongr : (∑ U ∈ (F.erase p₁).powerset,
          (W F U * (ξ U p₁ * ξ U p₁) + W F (insert p₁ U) * (ξ (insert p₁ U) p₁ * ξ (insert p₁ U) p₁))) =
          (q p₁ * (1 - q p₁)) * ∑ U ∈ (F.erase p₁).powerset, W (F.erase p₁) U := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        have hpU : p₁ ∉ U := fun hm => Finset.notMem_erase p₁ F (Finset.mem_powerset.mp hU hm)
        obtain ⟨w1, w2⟩ := hW_split F p₁ hp₁ U hU
        dsimp [ξ]
        simp only [hpU, Finset.mem_insert_self, ↓reduceIte, w1, w2]
        ring
      rw [hcongr, hsum1 (F.erase p₁), mul_one]
    · simp only [h12, ↓reduceIte]
      rw [sum_powerset_split_mem hp₁]
      refine Finset.sum_eq_zero fun U hU => ?_
      have hpU : p₁ ∉ U := fun hm => Finset.notMem_erase p₁ F (Finset.mem_powerset.mp hU hm)
      obtain ⟨w1, w2⟩ := hW_split F p₁ hp₁ U hU
      have hξ2 : ξ (insert p₁ U) p₂ = ξ U p₂ := by
        dsimp [ξ]; simp [Ne.symm h12]
      rw [hξ2]
      dsimp [ξ]
      simp only [hpU, Finset.mem_insert_self, ↓reduceIte, w1, w2]
      ring

/-- First-stage probabilistic rounding theorem: when `∑' p, (1 - cos(θ_p)) ≤ 54 / 5` (`|θ_p| ≤ π`),
there exists a finite active set `V : Finset PlaquetteZ4` whose fair-coin average over `V.powerset`
is strictly below `141 / 200`. -/
theorem exists_active_finset_fair_coin_lt_141_div_200
    {θ : PlaquetteZ4 → ℝ} (hθ_bd : ∀ p : PlaquetteZ4, |θ p| ≤ Real.pi)
    (hS_sum : Summable (fun p : PlaquetteZ4 => 1 - Real.cos (θ p)))
    (hS_le : (∑' p : PlaquetteZ4, (1 - Real.cos (θ p))) ≤ 54 / 5) :
    let h : PlaquetteZ4 → ℝ := fun p => θ p / (2 * Real.pi)
    let s : PlaquetteZ4 → ℤ := fun p => if 0 ≤ θ p then 1 else -1
    Summable (fun p : PlaquetteZ4 => h p ^ 2) ∧
      (∑' p : PlaquetteZ4, h p ^ 2) ≤ 27 / 20 ∧
      ∃ V : Finset PlaquetteZ4,
        (V.card : ℝ) / 8 +
          (1 / 4) * (∑' q : PlaquetteZ4,
            projOperatorPlaqZ4 (fun p => 2 * h p - (signedSubCochainZ4 s V p : ℝ)) q ^ 2) <
          141 / 200 := by
  intro h s
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  have h1c_nn : ∀ p : PlaquetteZ4, 0 ≤ 1 - Real.cos (θ p) :=
    fun p => by linarith [Real.cos_le_one (θ p)]
  have hθ2_le : ∀ p : PlaquetteZ4, θ p ^ 2 ≤ (Real.pi ^ 2 / 2) * (1 - Real.cos (θ p)) :=
    fun p => sq_le_pi_sq_div_two_mul_one_sub_cos_of_abs_le (hθ_bd p)
  have hθ2_sum : Summable (fun p : PlaquetteZ4 => θ p ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hθ2_le (hS_sum.mul_left _)
  have hh_pt : ∀ p : PlaquetteZ4, h p ^ 2 ≤ (1 / 8) * (1 - Real.cos (θ p)) := by
    intro p
    dsimp [h]
    have h1 := hθ2_le p
    have hpi2_ne : Real.pi ^ 2 ≠ 0 := by positivity
    calc (θ p / (2 * Real.pi)) ^ 2 = θ p ^ 2 / (4 * Real.pi ^ 2) := by ring
      _ ≤ ((Real.pi ^ 2 / 2) * (1 - Real.cos (θ p))) / (4 * Real.pi ^ 2) :=
            div_le_div_of_nonneg_right h1 (by positivity)
      _ = (1 / 8) * (1 - Real.cos (θ p)) := by field_simp [hpi2_ne]; ring
  have hh_sum : Summable (fun p : PlaquetteZ4 => h p ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hh_pt (hS_sum.mul_left _)
  have hh_le : (∑' p : PlaquetteZ4, h p ^ 2) ≤ 27 / 20 := by
    have h1 := Summable.tsum_le_tsum hh_pt hh_sum (hS_sum.mul_left _)
    rw [tsum_mul_left] at h1
    linarith
  -- Finite active set `F_set := {p | Real.pi / 2 < |θ p|}`:
  let F_set : Set PlaquetteZ4 := {p : PlaquetteZ4 | Real.pi / 2 < |θ p|}
  have hF_fin : F_set.Finite := by
    by_contra hinf
    change F_set.Infinite at hinf
    have hpos : 0 < (Real.pi / 2) ^ 2 := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt ((∑' p : PlaquetteZ4, θ p ^ 2) / (Real.pi / 2) ^ 2)
    have hM_lt : (∑' p : PlaquetteZ4, θ p ^ 2) < (M : ℝ) * (Real.pi / 2) ^ 2 :=
      (div_lt_iff₀ hpos).mp hM
    obtain ⟨G, hGF, hcard⟩ := hinf.exists_subset_card_eq M
    have hsum_le : (∑ p ∈ G, θ p ^ 2) ≤ ∑' p : PlaquetteZ4, θ p ^ 2 :=
      hθ2_sum.sum_le_tsum G fun _ _ => sq_nonneg _
    have hsum_ge : (M : ℝ) * (Real.pi / 2) ^ 2 ≤ ∑ p ∈ G, θ p ^ 2 := by
      have h1 := Finset.sum_le_sum (s := G) fun p hp => by
        have hgt : Real.pi / 2 ≤ |θ p| := le_of_lt (hGF hp)
        have hsq := pow_le_pow_left₀ (by positivity) hgt 2
        rwa [sq_abs] at hsq
      simp only [Finset.sum_const, hcard, nsmul_eq_mul] at h1
      exact h1
    linarith
  let F : Finset PlaquetteZ4 := hF_fin.toFinset
  let qProb (p : PlaquetteZ4) : ℝ := 2 * |θ p| / Real.pi - 1
  have hq_bounds : ∀ p ∈ F, 0 ≤ qProb p ∧ qProb p ≤ 1 := by
    intro p hp
    have hgt : Real.pi / 2 < |θ p| := hF_fin.mem_toFinset.mp hp
    have hle : |θ p| ≤ Real.pi := hθ_bd p
    dsimp [qProb]
    constructor
    · rw [sub_nonneg, le_div_iff₀ hpi_pos]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hpi_pos]; linarith
  let W (V : Finset PlaquetteZ4) : ℝ :=
    (∏ p ∈ V, qProb p) * (∏ p ∈ F \ V, (1 - qProb p))
  let ξ (V : Finset PlaquetteZ4) (p : PlaquetteZ4) : ℝ :=
    (if p ∈ V then (1 : ℝ) else 0) - qProb p
  have hmom := finset_bernoulli_moments F qProb
  have hW_nn : ∀ V ∈ F.powerset, 0 ≤ W V := by
    intro V hV
    have hsub : V ⊆ F := Finset.mem_powerset.mp hV
    exact mul_nonneg
      (Finset.prod_nonneg fun p hp => (hq_bounds p (hsub hp)).1)
      (Finset.prod_nonneg fun p hp => by
        have hpF := (Finset.mem_sdiff.mp hp).1
        linarith [(hq_bounds p hpF).2])
  let E_coin (V : Finset PlaquetteZ4) : ℝ :=
    (V.card : ℝ) / 8 +
      (1 / 4) * (∑' q : PlaquetteZ4,
        projOperatorPlaqZ4 (fun p => 2 * h p - (signedSubCochainZ4 s V p : ℝ)) q ^ 2)
  -- Compute `∑_{V ∈ F.powerset} W V * E_coin V`:
  let μ (p : PlaquetteZ4) : ℝ := if p ∈ F then qProb p * (s p : ℝ) else 0
  have hμ_l2 : Summable (fun p : PlaquetteZ4 => μ p ^ 2) :=
    summable_of_ne_finset_zero (s := F) fun p hp => by dsimp [μ]; simp [hp]
  have h2h_μ_l2 : Summable (fun p : PlaquetteZ4 => (2 * h p - μ p) ^ 2) :=
    summable_sq_sub ((hh_sum.mul_left 4).congr fun p => by ring) hμ_l2
  have hv_l2 : ∀ V : Finset PlaquetteZ4,
      Summable (fun p : PlaquetteZ4 => ((signedSubCochainZ4 s V p : ℝ)) ^ 2) := fun V =>
    summable_of_ne_finset_zero (s := V) fun p hp => by unfold signedSubCochainZ4; simp [hp]
  have h2h_v_l2 : ∀ V : Finset PlaquetteZ4,
      Summable (fun p : PlaquetteZ4 => (2 * h p - (signedSubCochainZ4 s V p : ℝ)) ^ 2) :=
    fun V => summable_sq_sub ((hh_sum.mul_left 4).congr fun p => by ring) (hv_l2 V)
  have hcard_exp : (∑ V ∈ F.powerset, W V * ((V.card : ℝ) / 8)) = (1 / 8) * ∑ p ∈ F, qProb p := by
    have hcard_eq : ∀ V ∈ F.powerset,
        (V.card : ℝ) = ∑ p ∈ F, (if p ∈ V then (1 : ℝ) else 0) := fun V hV => by
      have hsub : V ⊆ F := Finset.mem_powerset.mp hV
      rw [← Finset.sum_subset hsub fun p _ hpV => by simp [hpV]]
      simp [Finset.sum_const, nsmul_eq_mul]
    have h1 : (∑ V ∈ F.powerset, W V * ((V.card : ℝ) / 8)) =
        (1 / 8) * ∑ V ∈ F.powerset, ∑ p ∈ F, W V * (if p ∈ V then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V hV => ?_
      rw [hcard_eq V hV]
      have hr : W V * ((∑ p ∈ F, if p ∈ V then (1 : ℝ) else 0) / 8) =
          (1 / 8) * (W V * ∑ p ∈ F, if p ∈ V then (1 : ℝ) else 0) := by ring
      rw [hr, Finset.mul_sum]
    rw [h1, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun p hp => hmom.2.1 p hp
  have hPV_eq : ∀ V ∈ F.powerset, ∀ q : PlaquetteZ4,
      projOperatorPlaqZ4 (fun p => 2 * h p - (signedSubCochainZ4 s V p : ℝ)) q =
        projOperatorPlaqZ4 (fun p => 2 * h p - μ p) q -
          ∑ p ∈ F, ξ V p * (s p : ℝ) * projPlaqZ4 q p := by
    intro V hV q
    have hsub : V ⊆ F := Finset.mem_powerset.mp hV
    let δV (p : PlaquetteZ4) : ℝ := if p ∈ F then ξ V p * (s p : ℝ) else 0
    have hδ_supp : ∀ p ∉ F, δV p = 0 := fun p hp => by dsimp [δV]; simp [hp]
    have hδ_l2 : Summable (fun p : PlaquetteZ4 => δV p ^ 2) :=
      summable_of_ne_finset_zero (s := F) fun p hp => by rw [hδ_supp p hp]; simp
    have hpt : ∀ p : PlaquetteZ4,
        2 * h p - (signedSubCochainZ4 s V p : ℝ) = (2 * h p - μ p) - δV p := by
      intro p
      dsimp [signedSubCochainZ4, μ, δV, ξ]
      by_cases hpF : p ∈ F
      · by_cases hpV : p ∈ V
        · simp only [hpF, hpV, ↓reduceIte]; ring
        · simp only [hpF, hpV, ↓reduceIte]; ring
      · have hpV : p ∉ V := fun hm => hpF (hsub hm)
        simp only [hpF, hpV, ↓reduceIte]; ring
    have hs1 := summable_projOperatorPlaqZ4_term h2h_μ_l2 q
    have hs2 := summable_projOperatorPlaqZ4_term hδ_l2 q
    unfold projOperatorPlaqZ4
    have hrew : (fun p : PlaquetteZ4 => projPlaqZ4 p q * (2 * h p - (signedSubCochainZ4 s V p : ℝ))) =
        fun p => projPlaqZ4 p q * (2 * h p - μ p) - projPlaqZ4 p q * δV p := by
      funext p; rw [hpt p]; ring
    rw [hrew, Summable.tsum_sub hs1 hs2]
    congr 1
    have hfin := projOperatorPlaqZ4_finset_eq F hδ_supp q
    unfold projOperatorPlaqZ4 at hfin
    rw [hfin]
    exact Finset.sum_congr rfl fun p hp => by dsimp [δV]; simp [hp]
  have hquad_exp :
      (∑ V ∈ F.powerset,
        W V * ((1 / 4) * ∑' q : PlaquetteZ4,
          projOperatorPlaqZ4 (fun p => 2 * h p - (signedSubCochainZ4 s V p : ℝ)) q ^ 2)) =
      (1 / 4) * (∑' q : PlaquetteZ4, projOperatorPlaqZ4 (fun p => 2 * h p - μ p) q ^ 2) +
        (1 / 8) * ∑ p ∈ F, qProb p * (1 - qProb p) := by
    have hpull_V : ∀ V : Finset PlaquetteZ4,
        W V * ((1 / 4) * ∑' q : PlaquetteZ4,
          projOperatorPlaqZ4 (fun p => 2 * h p - (signedSubCochainZ4 s V p : ℝ)) q ^ 2) =
        ∑' q : PlaquetteZ4,
          W V * ((1 / 4) * projOperatorPlaqZ4 (fun p => 2 * h p - (signedSubCochainZ4 s V p : ℝ)) q ^ 2) :=
      fun V => by rw [← tsum_mul_left, ← tsum_mul_left]
    simp_rw [hpull_V]
    rw [← Summable.tsum_finsetSum fun V _ =>
      (((summable_sq_projOperatorPlaqZ4 (h2h_v_l2 V)).1).mul_left (1 / 4)).mul_left (W V)]
    let M0 (q : PlaquetteZ4) : ℝ := projOperatorPlaqZ4 (fun p => 2 * h p - μ p) q
    have hM0_l2 : Summable (fun q : PlaquetteZ4 => M0 q ^ 2) :=
      (summable_sq_projOperatorPlaqZ4 h2h_μ_l2).1
    have hpt_q : ∀ q : PlaquetteZ4,
        (∑ V ∈ F.powerset,
          W V * ((1 / 4) * projOperatorPlaqZ4 (fun p => 2 * h p - (signedSubCochainZ4 s V p : ℝ)) q ^ 2)) =
        (1 / 4) * M0 q ^ 2 +
          (1 / 4) * ∑ p ∈ F, (qProb p * (1 - qProb p)) * projPlaqZ4 q p ^ 2 := by
      intro q
      have hcongr : (∑ V ∈ F.powerset,
          W V * ((1 / 4) * projOperatorPlaqZ4 (fun p => 2 * h p - (signedSubCochainZ4 s V p : ℝ)) q ^ 2)) =
          ∑ V ∈ F.powerset,
            ((1 / 4) * M0 q ^ 2 * W V -
              (1 / 2) * M0 q * (∑ p ∈ F, (W V * ξ V p) * ((s p : ℝ) * projPlaqZ4 q p)) +
              (1 / 4) * (∑ p₁ ∈ F, ∑ p₂ ∈ F,
                (W V * (ξ V p₁ * ξ V p₂)) *
                  ((s p₁ : ℝ) * (s p₂ : ℝ) * projPlaqZ4 q p₁ * projPlaqZ4 q p₂))) := by
        refine Finset.sum_congr rfl fun V hV => ?_
        rw [hPV_eq V hV q]
        have hsq_sum : (∑ p ∈ F, ξ V p * (s p : ℝ) * projPlaqZ4 q p) ^ 2 =
            ∑ p₁ ∈ F, ∑ p₂ ∈ F,
              (ξ V p₁ * ξ V p₂) * ((s p₁ : ℝ) * (s p₂ : ℝ) * projPlaqZ4 q p₁ * projPlaqZ4 q p₂) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p₂ _ => by ring
        dsimp [M0]
        have hmul1 : W V * ∑ p ∈ F, ξ V p * (s p : ℝ) * projPlaqZ4 q p =
            ∑ p ∈ F, (W V * ξ V p) * ((s p : ℝ) * projPlaqZ4 q p) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
        have hmul2 : W V * (∑ p₁ ∈ F, ∑ p₂ ∈ F,
            (ξ V p₁ * ξ V p₂) * ((s p₁ : ℝ) * (s p₂ : ℝ) * projPlaqZ4 q p₁ * projPlaqZ4 q p₂)) =
            ∑ p₁ ∈ F, ∑ p₂ ∈ F,
              (W V * (ξ V p₁ * ξ V p₂)) * ((s p₁ : ℝ) * (s p₂ : ℝ) * projPlaqZ4 q p₁ * projPlaqZ4 q p₂) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p₂ _ => by ring
        change W V * ((1 / 4) * (M0 q - ∑ p ∈ F, ξ V p * (s p : ℝ) * projPlaqZ4 q p) ^ 2) = _
        have hexp_sq : W V * ((1 / 4) * (M0 q - ∑ p ∈ F, ξ V p * (s p : ℝ) * projPlaqZ4 q p) ^ 2) =
            (1 / 4) * M0 q ^ 2 * W V -
              (1 / 2) * M0 q * (W V * ∑ p ∈ F, ξ V p * (s p : ℝ) * projPlaqZ4 q p) +
              (1 / 4) * (W V * (∑ p ∈ F, ξ V p * (s p : ℝ) * projPlaqZ4 q p) ^ 2) := by ring
        rw [hexp_sq, hsq_sum, hmul1, hmul2]
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have t1 : (∑ V ∈ F.powerset, (1 / 4) * M0 q ^ 2 * W V) = (1 / 4) * M0 q ^ 2 := by
        rw [← Finset.mul_sum, hmom.1, mul_one]
      have t2 : (∑ V ∈ F.powerset,
          (1 / 2) * M0 q * (∑ p ∈ F, (W V * ξ V p) * ((s p : ℝ) * projPlaqZ4 q p))) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hz : (∑ p ∈ F, ∑ V ∈ F.powerset, (W V * ξ V p) * ((s p : ℝ) * projPlaqZ4 q p)) = 0 :=
          Finset.sum_eq_zero fun p hp => by
            rw [← Finset.sum_mul, hmom.2.2.1 p hp, zero_mul]
        rw [hz, mul_zero]
      have t3 : (∑ V ∈ F.powerset,
          (1 / 4 : ℝ) * (∑ p₁ ∈ F, ∑ p₂ ∈ F,
            (W V * (ξ V p₁ * ξ V p₂)) *
              ((s p₁ : ℝ) * (s p₂ : ℝ) * projPlaqZ4 q p₁ * projPlaqZ4 q p₂))) =
          (1 / 4) * ∑ p ∈ F, (qProb p * (1 - qProb p)) * projPlaqZ4 q p ^ 2 := by
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single p₁
          (fun p₂ hp₂ h21 => by
            rw [← Finset.sum_mul, hmom.2.2.2 p₁ hp₁ p₂ hp₂]
            simp [Ne.symm h21])
          (fun h => absurd hp₁ h)]
        rw [← Finset.sum_mul, hmom.2.2.2 p₁ hp₁ p₁ hp₁]
        have hs2 : (s p₁ : ℝ) * (s p₁ : ℝ) = 1 := by dsimp [s]; split_ifs <;> norm_num
        simp only [↓reduceIte]; rw [hs2]; ring
      rw [t1, t2, t3]; ring
    simp_rw [hpt_q]
    have hvar_sum : Summable (fun q : PlaquetteZ4 =>
        ∑ p ∈ F, (qProb p * (1 - qProb p)) * projPlaqZ4 q p ^ 2) :=
      summable_sum fun p _ => (summable_sq_projPlaqZ4 p).mul_left _
    rw [Summable.tsum_add (hM0_l2.mul_left _) (hvar_sum.mul_left _),
        tsum_mul_left, tsum_mul_left,
        Summable.tsum_finsetSum fun p _ => (summable_sq_projPlaqZ4 p).mul_left _]
    simp_rw [tsum_mul_left, tsum_sq_projPlaqZ4_eq_half]
    dsimp [M0]
    rw [← Finset.sum_mul]; ring
  -- Bound the weighted expectation by `(1 / (4 * π²)) * ∑' p, roundingBell |θ p|`:
  have hexp_le : (∑ V ∈ F.powerset, W V * E_coin V) ≤
      (1 / (4 * Real.pi ^ 2)) * ((18 / 7) * (54 / 5)) := by
    have hsplit_E : (∑ V ∈ F.powerset, W V * E_coin V) =
        (1 / 8) * (∑ p ∈ F, qProb p * (2 - qProb p)) +
          (1 / 4) * (∑' q : PlaquetteZ4, projOperatorPlaqZ4 (fun p => 2 * h p - μ p) q ^ 2) := by
      dsimp [E_coin]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, hcard_exp, hquad_exp]
      have hq_alg : (1 / 8 : ℝ) * (∑ p ∈ F, qProb p) + (1 / 8) * (∑ p ∈ F, qProb p * (1 - qProb p)) =
          (1 / 8) * ∑ p ∈ F, qProb p * (2 - qProb p) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun p _ => by ring
      linarith
    rw [hsplit_E]
    have hP_le : (∑' q : PlaquetteZ4, projOperatorPlaqZ4 (fun p => 2 * h p - μ p) q ^ 2) ≤
        ∑' p : PlaquetteZ4, (2 * h p - μ p) ^ 2 :=
      (summable_sq_projOperatorPlaqZ4 h2h_μ_l2).2
    -- Pointwise identity `(1/8) * 1_{p ∈ F} q_p (2 - q_p) + (1/4) (2 h_p - μ_p)² = B(|θ_p|) / (4 π²)`:
    let varInd (p : PlaquetteZ4) : ℝ := if p ∈ F then (1 / 8) * (qProb p * (2 - qProb p)) else 0
    have hvar_tsum : (∑' p : PlaquetteZ4, varInd p) =
        (1 / 8) * ∑ p ∈ F, qProb p * (2 - qProb p) := by
      rw [tsum_eq_sum (s := F) fun p hp => by dsimp [varInd]; simp [hp], Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp => by dsimp [varInd]; simp [hp]
    have hvar_sum : Summable varInd :=
      summable_of_ne_finset_zero (s := F) fun p hp => by dsimp [varInd]; simp [hp]
    have hpt_bell : ∀ p : PlaquetteZ4,
        varInd p + (1 / 4) * (2 * h p - μ p) ^ 2 =
          (1 / (4 * Real.pi ^ 2)) * roundingBell |θ p| := by
      intro p
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
      have hs_abs : (s p : ℝ) * |θ p| = θ p ∧ (s p : ℝ) ^ 2 = 1 := by
        dsimp [s]
        by_cases h0 : 0 ≤ θ p
        · simp [h0, abs_of_nonneg h0]
        · rw [not_le] at h0; simp [not_le.mpr h0, abs_of_neg h0]
      dsimp [varInd, μ, h, qProb, roundingBell]
      by_cases hpF : p ∈ F
      · have hgt : Real.pi / 2 < |θ p| := hF_fin.mem_toFinset.mp hpF
        have hnle : ¬(|θ p| ≤ Real.pi / 2) := not_le.mpr hgt
        simp only [hpF, hnle, ↓reduceIte]
        have hrew_2h : 2 * (θ p / (2 * Real.pi)) - (2 * |θ p| / Real.pi - 1) * (s p : ℝ) =
            (s p : ℝ) * ((Real.pi - |θ p|) / Real.pi) := by
          let a : ℝ := |θ p|
          have ha_eq : θ p = (s p : ℝ) * a := hs_abs.1.symm
          change 2 * (θ p / (2 * Real.pi)) - (2 * a / Real.pi - 1) * (s p : ℝ) =
            (s p : ℝ) * ((Real.pi - a) / Real.pi)
          rw [ha_eq]; field_simp [hpi_ne]; ring
        rw [hrew_2h, mul_pow, hs_abs.2, one_mul]
        field_simp [hpi_ne]; ring
      · have hle : |θ p| ≤ Real.pi / 2 := not_lt.mp fun hgt => hpF (hF_fin.mem_toFinset.mpr hgt)
        simp only [hpF, hle, ↓reduceIte]
        rw [sq_abs]; field_simp [hpi_ne]; ring
    have hbell_le_pt : ∀ p : PlaquetteZ4,
        (1 / (4 * Real.pi ^ 2)) * roundingBell |θ p| ≤
          (1 / (4 * Real.pi ^ 2)) * ((18 / 7) * (1 - Real.cos (θ p))) := by
      intro p
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hb := roundingBell_le (abs_nonneg (θ p)) (hθ_bd p)
      rwa [Real.cos_abs] at hb
    have hsum_lhs := hvar_sum.add (h2h_μ_l2.mul_left (1 / 4))
    have htsum_eq : (1 / 8) * (∑ p ∈ F, qProb p * (2 - qProb p)) +
        (1 / 4) * (∑' p : PlaquetteZ4, (2 * h p - μ p) ^ 2) =
        ∑' p : PlaquetteZ4, (varInd p + (1 / 4) * (2 * h p - μ p) ^ 2) := by
      rw [Summable.tsum_add hvar_sum (h2h_μ_l2.mul_left (1 / 4)), hvar_tsum, tsum_mul_left]
    calc (1 / 8) * (∑ p ∈ F, qProb p * (2 - qProb p)) +
            (1 / 4) * (∑' q : PlaquetteZ4, projOperatorPlaqZ4 (fun p => 2 * h p - μ p) q ^ 2)
        ≤ (1 / 8) * (∑ p ∈ F, qProb p * (2 - qProb p)) +
            (1 / 4) * (∑' p : PlaquetteZ4, (2 * h p - μ p) ^ 2) := by linarith
      _ = ∑' p : PlaquetteZ4, ((1 / (4 * Real.pi ^ 2)) * roundingBell |θ p|) := by
            rw [htsum_eq]; exact tsum_congr hpt_bell
      _ ≤ ∑' p : PlaquetteZ4, ((1 / (4 * Real.pi ^ 2)) * ((18 / 7) * (1 - Real.cos (θ p)))) :=
            Summable.tsum_le_tsum hbell_le_pt
              (hsum_lhs.congr hpt_bell) ((hS_sum.mul_left _).mul_left _)
      _ = (1 / (4 * Real.pi ^ 2)) * ((18 / 7) * ∑' p : PlaquetteZ4, (1 - Real.cos (θ p))) := by
            rw [tsum_mul_left, tsum_mul_left]
      _ ≤ (1 / (4 * Real.pi ^ 2)) * ((18 / 7) * (54 / 5)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS_le (by norm_num)) (by positivity)
  have hlt_num : (1 / (4 * Real.pi ^ 2)) * ((18 / 7) * (54 / 5)) < 141 / 200 := by
    have hpi2_gt : 3.14 ^ 2 < Real.pi ^ 2 := by nlinarith
    rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hexp_lt : (∑ V ∈ F.powerset, W V * E_coin V) < 141 / 200 := lt_of_le_of_lt hexp_le hlt_num
  refine ⟨hh_sum, hh_le, ?_⟩
  by_contra hnone
  rw [not_exists] at hnone
  have hall_ge : ∀ V ∈ F.powerset, (141 / 200 : ℝ) * W V ≤ W V * E_coin V := fun V hV => by
    have hge : (141 / 200 : ℝ) ≤ E_coin V := not_lt.mp (hnone V)
    have h1 := mul_le_mul_of_nonneg_left hge (hW_nn V hV)
    linarith
  have hsum_ge : (141 / 200 : ℝ) ≤ ∑ V ∈ F.powerset, W V * E_coin V := by
    calc (141 / 200 : ℝ) = (141 / 200) * ∑ V ∈ F.powerset, W V := by rw [hmom.1, mul_one]
      _ = ∑ V ∈ F.powerset, (141 / 200) * W V := Finset.mul_sum _ _ _
      _ ≤ ∑ V ∈ F.powerset, W V * E_coin V := Finset.sum_le_sum hall_ge
  linarith

/-- Coordinate and unified orientation-sign characterization of `plaqIncSignZ4 p e ≠ 0`. -/
theorem plaqIncSignZ4_ne_zero_characterization {p : PlaquetteZ4} {e : LinkZ4}
    (hne : plaqIncSignZ4 p e ≠ 0) :
    (e.2 = p.1.2.1 ∨ e.2 = p.1.2.2) ∧
      e.1 e.2 = p.1.1 e.2 ∧
      (∀ δ : Fin 4, δ ≠ p.1.2.1 → δ ≠ p.1.2.2 → e.1 δ = p.1.1 δ) ∧
      let β : Fin 4 := if p.1.2.1 = e.2 then p.1.2.2 else p.1.2.1
      (p.1.2.1 = e.2 ∧ p.1.2.2 = β ∨ p.1.2.1 = β ∧ p.1.2.2 = e.2) ∧
      e.2 ≠ β ∧
      plaqIncSignZ4 p e =
        (if p.1.2.1 = e.2 then (1 : ℝ) else -1) * (if e.1 β = p.1.1 β then 1 else -1) := by
  have heq := plaqIncSignZ4_eq p e
  have hμν : p.1.2.1 ≠ p.1.2.2 := ne_of_lt p.2
  split_ifs at heq with c1 c2 c3 c4
  · rcases Prod.mk.inj c1 with ⟨he1, he2⟩
    refine ⟨Or.inl he2, by rw [he1], fun δ _ _ => by rw [he1], ?_⟩
    intro β
    have hβ : β = p.1.2.2 := by dsimp [β]; simp [he2]
    refine ⟨Or.inl ⟨he2.symm, hβ.symm⟩, ?_, ?_⟩
    · rw [he2, hβ]; exact hμν
    · rw [heq, he1]; simp [he2.symm]
  · rcases Prod.mk.inj c2 with ⟨he1, he2⟩
    refine ⟨Or.inr he2, ?_, fun δ h1 _ => by rw [he1]; simp [shiftSiteZ4, h1], ?_⟩
    · rw [he1, he2]; simp [shiftSiteZ4, hμν.symm]
    · intro β
      have hne1 : p.1.2.1 ≠ e.2 := by rw [he2]; exact hμν
      have hβ : β = p.1.2.1 := by dsimp [β]; simp [hne1]
      refine ⟨Or.inr ⟨hβ.symm, he2.symm⟩, ?_, ?_⟩
      · rw [he2, hβ]; exact hμν.symm
      · rw [heq, he1, hβ]; simp [hne1, shiftSiteZ4]
  · rcases Prod.mk.inj c3 with ⟨he1, he2⟩
    refine ⟨Or.inl he2, ?_, fun δ _ h2 => by rw [he1]; simp [shiftSiteZ4, h2], ?_⟩
    · rw [he1, he2]; simp [shiftSiteZ4, hμν]
    · intro β
      have hβ : β = p.1.2.2 := by dsimp [β]; simp [he2]
      refine ⟨Or.inl ⟨he2.symm, hβ.symm⟩, ?_, ?_⟩
      · rw [he2, hβ]; exact hμν
      · rw [heq, he1, hβ]; simp [he2.symm, shiftSiteZ4]
  · rcases Prod.mk.inj c4 with ⟨he1, he2⟩
    refine ⟨Or.inr he2, by rw [he1], fun δ _ _ => by rw [he1], ?_⟩
    intro β
    have hne1 : p.1.2.1 ≠ e.2 := by rw [he2]; exact hμν
    have hβ : β = p.1.2.1 := by dsimp [β]; simp [hne1]
    refine ⟨Or.inr ⟨hβ.symm, he2.symm⟩, ?_, ?_⟩
    · rw [he2, hβ]; exact hμν.symm
    · rw [heq, he1]; simp [hne1]
  · exact absurd heq hne

/-- Two perpendicular plaquettes (`p.1.2 ≠ q.1.2`) share at most one boundary link. -/
theorem perp_plaq_unique_shared_edge {p q : PlaquetteZ4} (hperp : p.1.2 ≠ q.1.2)
    {e₁ e₂ : LinkZ4}
    (hp1 : plaqIncSignZ4 p e₁ ≠ 0) (hq1 : plaqIncSignZ4 q e₁ ≠ 0)
    (hp2 : plaqIncSignZ4 p e₂ ≠ 0) (hq2 : plaqIncSignZ4 q e₂ ≠ 0) :
    e₁ = e₂ := by
  have cp1 := plaqIncSignZ4_ne_zero_characterization hp1
  have cq1 := plaqIncSignZ4_ne_zero_characterization hq1
  have cp2 := plaqIncSignZ4_ne_zero_characterization hp2
  have cq2 := plaqIncSignZ4_ne_zero_characterization hq2
  have hdir : e₁.2 = e₂.2 := by
    by_contra hne_d
    apply hperp
    have hp_lt := p.2; have hq_lt := q.2
    rcases cp1.1 with a1 | a1 <;> rcases cp2.1 with a2 | a2 <;>
      rcases cq1.1 with b1 | b1 <;> rcases cq2.1 with b2 | b2
    all_goals
      try exact absurd (a1.trans a2.symm) hne_d
      try exact absurd (b1.trans b2.symm) hne_d
    · exact Prod.ext (a1.symm.trans b1) (a2.symm.trans b2)
    · rw [← a1, ← a2] at hp_lt; rw [← b2, ← b1] at hq_lt; exact absurd hp_lt (lt_asymm hq_lt)
    · rw [← a2, ← a1] at hp_lt; rw [← b1, ← b2] at hq_lt; exact absurd hp_lt (lt_asymm hq_lt)
    · exact Prod.ext (a2.symm.trans b2) (a1.symm.trans b1)
  refine Prod.ext ?_ hdir
  let α := e₁.2
  let β₁ : Fin 4 := if p.1.2.1 = α then p.1.2.2 else p.1.2.1
  let β₂ : Fin 4 := if q.1.2.1 = α then q.1.2.2 else q.1.2.1
  have hβ12 : β₁ ≠ β₂ := by
    intro h12; apply hperp
    have hp_ax := cp1.2.2.2.1
    have hq_ax := cq1.2.2.2.1
    have hp2_lt : p.1.2.1 < p.1.2.2 := p.2
    have hq2_lt : q.1.2.1 < q.1.2.2 := q.2
    change (p.1.2.1 = α ∧ p.1.2.2 = β₁) ∨ (p.1.2.1 = β₁ ∧ p.1.2.2 = α) at hp_ax
    change (q.1.2.1 = α ∧ q.1.2.2 = β₂) ∨ (q.1.2.1 = β₂ ∧ q.1.2.2 = α) at hq_ax
    rcases hp_ax with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> rcases hq_ax with ⟨v1, v2⟩ | ⟨v1, v2⟩
    · exact Prod.ext (u1.trans v1.symm) (u2.trans (h12.trans v2.symm))
    · rw [u1, u2, h12] at hp2_lt; rw [v1, v2] at hq2_lt; exact absurd hp2_lt (lt_asymm hq2_lt)
    · rw [u1, u2, h12] at hp2_lt; rw [v1, v2] at hq2_lt; exact absurd hp2_lt (lt_asymm hq2_lt)
    · exact Prod.ext (u1.trans (h12.trans v1.symm)) (u2.trans v2.symm)
  ext κ
  by_cases hκα : κ = α
  · rw [hκα]; dsimp [α]; rw [cp1.2.1, hdir, cp2.2.1, ← hdir]
  · by_cases hκ1 : κ = β₁
    · have hnq1 : κ ≠ q.1.2.1 ∧ κ ≠ q.1.2.2 := by
        subst hκ1
        rcases cq1.2.2.2.1 with ⟨v1, v2⟩ | ⟨v1, v2⟩
        · exact ⟨fun h => hκα (h.trans v1), fun h => hβ12 (h.trans v2)⟩
        · exact ⟨fun h => hβ12 (h.trans v1), fun h => hκα (h.trans v2)⟩
      rw [cq1.2.2.1 κ hnq1.1 hnq1.2, cq2.2.2.1 κ hnq1.1 hnq1.2]
    · have hnp : κ ≠ p.1.2.1 ∧ κ ≠ p.1.2.2 := by
        rcases cp1.2.2.2.1 with ⟨u1, u2⟩ | ⟨u1, u2⟩
        · exact ⟨fun h => hκα (h.trans u1), fun h => hκ1 (h.trans u2)⟩
        · exact ⟨fun h => hκ1 (h.trans u1), fun h => hκα (h.trans u2)⟩
      rw [cp1.2.2.1 κ hnp.1 hnp.2, cp2.2.2.1 κ hnp.1 hnp.2]

/-- **3-Face Star Theorem**: Three pairwise-perpendicular plaquettes `p₁, p₂, p₃` (`p_i.1.2 ≠ p_j.1.2`)
with signs `s₁, s₂, s₃ ∈ {1, -1}` that pairwise share boundary links `e₁₂, e₁₃, e₂₃` with matching
oriented incidence `(s_i : ℝ) * plaqIncSignZ4 p_i e_{ij} = (s_j : ℝ) * plaqIncSignZ4 p_j e_{ij}`
cannot form a 3-axis plane triangle `{α, β}, {β, γ}, {α, γ}`; they must form a 3-plane star
sharing the **exact same common boundary link** `e₁₂ = e₁₃ = e₂₃`. -/
theorem three_perp_faces_share_common_edge
    {p₁ p₂ p₃ : PlaquetteZ4}
    (h12 : p₁.1.2 ≠ p₂.1.2) (h13 : p₁.1.2 ≠ p₃.1.2) (h23 : p₂.1.2 ≠ p₃.1.2)
    {s₁ s₂ s₃ : ℤ}
    (hs1 : s₁ = 1 ∨ s₁ = -1) (hs2 : s₂ = 1 ∨ s₂ = -1) (hs3 : s₃ = 1 ∨ s₃ = -1)
    {e₁₂ e₁₃ e₂₃ : LinkZ4}
    (hp1_12 : plaqIncSignZ4 p₁ e₁₂ ≠ 0) (hp2_12 : plaqIncSignZ4 p₂ e₁₂ ≠ 0)
    (heq12 : (s₁ : ℝ) * plaqIncSignZ4 p₁ e₁₂ = (s₂ : ℝ) * plaqIncSignZ4 p₂ e₁₂)
    (hp1_13 : plaqIncSignZ4 p₁ e₁₃ ≠ 0) (hp3_13 : plaqIncSignZ4 p₃ e₁₃ ≠ 0)
    (heq13 : (s₁ : ℝ) * plaqIncSignZ4 p₁ e₁₃ = (s₃ : ℝ) * plaqIncSignZ4 p₃ e₁₃)
    (hp2_23 : plaqIncSignZ4 p₂ e₂₃ ≠ 0) (hp3_23 : plaqIncSignZ4 p₃ e₂₃ ≠ 0)
    (heq23 : (s₂ : ℝ) * plaqIncSignZ4 p₂ e₂₃ = (s₃ : ℝ) * plaqIncSignZ4 p₃ e₂₃) :
    e₁₂ = e₁₃ ∧ e₁₃ = e₂₃ := by
  have c1_12 := plaqIncSignZ4_ne_zero_characterization hp1_12
  have c2_12 := plaqIncSignZ4_ne_zero_characterization hp2_12
  have c1_13 := plaqIncSignZ4_ne_zero_characterization hp1_13
  have c3_13 := plaqIncSignZ4_ne_zero_characterization hp3_13
  have c2_23 := plaqIncSignZ4_ne_zero_characterization hp2_23
  have c3_23 := plaqIncSignZ4_ne_zero_characterization hp3_23
  -- Helper: two distinct planes sharing an axis `α` cannot share any axis `γ ≠ α`:
  have hunique_shared_axis : ∀ {q₁ q₂ : PlaquetteZ4} {α γ : Fin 4},
      q₁.1.2 ≠ q₂.1.2 →
      (α = q₁.1.2.1 ∨ α = q₁.1.2.2) → (α = q₂.1.2.1 ∨ α = q₂.1.2.2) →
      (γ = q₁.1.2.1 ∨ γ = q₁.1.2.2) → (γ = q₂.1.2.1 ∨ γ = q₂.1.2.2) →
      γ = α := by
    intro q₁ q₂ α γ hne ha1 ha2 hg1 hg2
    by_contra hne_ga
    apply hne
    have l1 := q₁.2; have l2 := q₂.2
    rcases ha1 with a1 | a1 <;> rcases hg1 with g1 | g1 <;>
      rcases ha2 with a2 | a2 <;> rcases hg2 with g2 | g2
    all_goals
      try exact absurd (g1.trans a1.symm) hne_ga
      try exact absurd (g2.trans a2.symm) hne_ga
    · exact Prod.ext (a1.symm.trans a2) (g1.symm.trans g2)
    · rw [← a1, ← g1] at l1; rw [← g2, ← a2] at l2; exact absurd l1 (lt_asymm l2)
    · rw [← g1, ← a1] at l1; rw [← a2, ← g2] at l2; exact absurd l1 (lt_asymm l2)
    · exact Prod.ext (g1.symm.trans g2) (a1.symm.trans a2)
  by_cases hdir1 : e₁₂.2 = e₁₃.2
  · -- Star case: `e₁₂.2 = e₁₃.2 = e₂₃.2 = α`:
    let α := e₁₂.2
    have hc3_α : α = p₃.1.2.1 ∨ α = p₃.1.2.2 := by dsimp [α]; rw [hdir1]; exact c3_13.1
    have hdir2 : e₂₃.2 = α :=
      hunique_shared_axis h23 c2_12.1 hc3_α c2_23.1 c3_23.1
    let β₁ : Fin 4 := if p₁.1.2.1 = α then p₁.1.2.2 else p₁.1.2.1
    let β₂ : Fin 4 := if p₂.1.2.1 = α then p₂.1.2.2 else p₂.1.2.1
    let β₃ : Fin 4 := if p₃.1.2.1 = α then p₃.1.2.2 else p₃.1.2.1
    have hp1_ax : p₁.1.2.1 = α ∧ p₁.1.2.2 = β₁ ∨ p₁.1.2.1 = β₁ ∧ p₁.1.2.2 = α := c1_12.2.2.2.1
    have hp2_ax : p₂.1.2.1 = α ∧ p₂.1.2.2 = β₂ ∨ p₂.1.2.1 = β₂ ∧ p₂.1.2.2 = α := c2_12.2.2.2.1
    have hp3_ax : p₃.1.2.1 = α ∧ p₃.1.2.2 = β₃ ∨ p₃.1.2.1 = β₃ ∧ p₃.1.2.2 = α := by
      have h : (p₃.1.2.1 = e₁₃.2 ∧ p₃.1.2.2 = if p₃.1.2.1 = e₁₃.2 then p₃.1.2.2 else p₃.1.2.1) ∨
          (p₃.1.2.1 = (if p₃.1.2.1 = e₁₃.2 then p₃.1.2.2 else p₃.1.2.1) ∧ p₃.1.2.2 = e₁₃.2) :=
        c3_13.2.2.2.1
      rw [← hdir1] at h
      exact h
    have hβ12 : β₁ ≠ β₂ := fun h =>
      absurd (hunique_shared_axis h12 c1_12.1 c2_12.1
        (hp1_ax.elim (fun u => Or.inr u.2.symm) (fun u => Or.inl u.1.symm))
        (hp2_ax.elim (fun u => Or.inr (h.trans u.2.symm)) (fun u => Or.inl (h.trans u.1.symm))))
        c1_12.2.2.2.2.1.symm
    have hβ13 : β₁ ≠ β₃ := fun h =>
      absurd (hunique_shared_axis h13 c1_12.1 hc3_α
        (hp1_ax.elim (fun u => Or.inr u.2.symm) (fun u => Or.inl u.1.symm))
        (hp3_ax.elim (fun u => Or.inr (h.trans u.2.symm)) (fun u => Or.inl (h.trans u.1.symm))))
        c1_12.2.2.2.2.1.symm
    have hnp1 : ∀ κ : Fin 4, κ ≠ α → κ ≠ β₁ → κ ≠ p₁.1.2.1 ∧ κ ≠ p₁.1.2.2 := fun κ h1 h2 => by
      rcases hp1_ax with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · exact ⟨u1 ▸ h1, u2 ▸ h2⟩
      · exact ⟨u1 ▸ h2, u2 ▸ h1⟩
    have hnp2 : ∀ κ : Fin 4, κ ≠ α → κ ≠ β₂ → κ ≠ p₂.1.2.1 ∧ κ ≠ p₂.1.2.2 := fun κ h1 h2 => by
      rcases hp2_ax with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · exact ⟨u1 ▸ h1, u2 ▸ h2⟩
      · exact ⟨u1 ▸ h2, u2 ▸ h1⟩
    have hnp3 : ∀ κ : Fin 4, κ ≠ α → κ ≠ β₃ → κ ≠ p₃.1.2.1 ∧ κ ≠ p₃.1.2.2 := fun κ h1 h2 => by
      rcases hp3_ax with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · exact ⟨u1 ▸ h1, u2 ▸ h2⟩
      · exact ⟨u1 ▸ h2, u2 ▸ h1⟩
    have he12_13 : e₁₂ = e₁₃ := by
      refine Prod.ext ?_ hdir1
      ext κ
      by_cases hκα : κ = α
      · rw [hκα]; dsimp [α]; rw [c1_12.2.1, hdir1, c1_13.2.1, ← hdir1]
      · by_cases hκ1 : κ = β₁
        · rw [hκ1]
          have hα1 : β₁ ≠ α := c1_12.2.2.2.2.1.symm
          have e1 : e₁₂.1 β₁ = p₂.1.1 β₁ :=
            c2_12.2.2.1 β₁ (hnp2 β₁ hα1 hβ12).1 (hnp2 β₁ hα1 hβ12).2
          have e2 : e₂₃.1 β₁ = p₂.1.1 β₁ :=
            c2_23.2.2.1 β₁ (hnp2 β₁ hα1 hβ12).1 (hnp2 β₁ hα1 hβ12).2
          have e3 : e₂₃.1 β₁ = p₃.1.1 β₁ :=
            c3_23.2.2.1 β₁ (hnp3 β₁ hα1 hβ13).1 (hnp3 β₁ hα1 hβ13).2
          have e4 : e₁₃.1 β₁ = p₃.1.1 β₁ :=
            c3_13.2.2.1 β₁ (hnp3 β₁ hα1 hβ13).1 (hnp3 β₁ hα1 hβ13).2
          linarith
        · rw [c1_12.2.2.1 κ (hnp1 κ hκα hκ1).1 (hnp1 κ hκα hκ1).2,
              c1_13.2.2.1 κ (hnp1 κ hκα hκ1).1 (hnp1 κ hκα hκ1).2]
    have hp3_e12 : plaqIncSignZ4 p₃ e₁₂ ≠ 0 := by rwa [he12_13]
    have he12_23 : e₁₂ = e₂₃ :=
      perp_plaq_unique_shared_edge h23 hp2_12 hp3_e12 hp2_23 hp3_23
    exact ⟨he12_13, he12_13.symm.trans he12_23⟩
  · -- Triangle case (`e₁₂.2 ≠ e₁₃.2`) leads to `-1 = +1`:
    exfalso
    let α := e₁₃.2
    let β := e₁₂.2
    let γ := e₂₃.2
    have hαβ : α ≠ β := Ne.symm hdir1
    have hγβ : γ ≠ β := fun h =>
      hαβ (hunique_shared_axis h13 c1_12.1 (h ▸ c3_23.1) c1_13.1 c3_13.1)
    have hγα : γ ≠ α := fun h =>
      hαβ.symm (hunique_shared_axis h12 c1_13.1 (h ▸ c2_23.1) c1_12.1 c2_12.1)
    have hp1_axes : (p₁.1.2.1 = α ∧ p₁.1.2.2 = β) ∨ (p₁.1.2.1 = β ∧ p₁.1.2.2 = α) := by
      rcases c1_13.1 with u1 | u1 <;> rcases c1_12.1 with u2 | u2
      · exact absurd (u1.trans u2.symm) hαβ
      · exact Or.inl ⟨u1.symm, u2.symm⟩
      · exact Or.inr ⟨u2.symm, u1.symm⟩
      · exact absurd (u1.trans u2.symm) hαβ
    have hp2_axes : (p₂.1.2.1 = β ∧ p₂.1.2.2 = γ) ∨ (p₂.1.2.1 = γ ∧ p₂.1.2.2 = β) := by
      rcases c2_12.1 with u1 | u1 <;> rcases c2_23.1 with u2 | u2
      · exact absurd (u1.trans u2.symm) hγβ.symm
      · exact Or.inl ⟨u1.symm, u2.symm⟩
      · exact Or.inr ⟨u2.symm, u1.symm⟩
      · exact absurd (u1.trans u2.symm) hγβ.symm
    have hp3_axes : (p₃.1.2.1 = γ ∧ p₃.1.2.2 = α) ∨ (p₃.1.2.1 = α ∧ p₃.1.2.2 = γ) := by
      rcases c3_23.1 with u1 | u1 <;> rcases c3_13.1 with u2 | u2
      · exact absurd (u1.trans u2.symm) hγα
      · exact Or.inl ⟨u1.symm, u2.symm⟩
      · exact Or.inr ⟨u2.symm, u1.symm⟩
      · exact absurd (u1.trans u2.symm) hγα
    have hγ_out1 : γ ≠ p₁.1.2.1 ∧ γ ≠ p₁.1.2.2 := by
      rcases hp1_axes with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · exact ⟨u1 ▸ hγα, u2 ▸ hγβ⟩
      · exact ⟨u1 ▸ hγβ, u2 ▸ hγα⟩
    have hα_out2 : α ≠ p₂.1.2.1 ∧ α ≠ p₂.1.2.2 := by
      rcases hp2_axes with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · exact ⟨u1 ▸ hαβ, u2 ▸ hγα.symm⟩
      · exact ⟨u1 ▸ hγα.symm, u2 ▸ hαβ⟩
    have hβ_out3 : β ≠ p₃.1.2.1 ∧ β ≠ p₃.1.2.2 := by
      rcases hp3_axes with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · exact ⟨u1 ▸ hγβ.symm, u2 ▸ hαβ.symm⟩
      · exact ⟨u1 ▸ hαβ.symm, u2 ▸ hγβ.symm⟩
    -- Vertex and edge coordinate equalities around the 3-axis triangle:
    have hx13_α : p₁.1.1 α = p₃.1.1 α := c1_13.2.1.symm.trans c3_13.2.1
    have hx12_β : p₁.1.1 β = p₂.1.1 β := c1_12.2.1.symm.trans c2_12.2.1
    have hx23_γ : p₂.1.1 γ = p₃.1.1 γ := c2_23.2.1.symm.trans c3_23.2.1
    have he13_β : e₁₃.1 β = p₃.1.1 β := c3_13.2.2.1 β hβ_out3.1 hβ_out3.2
    have he13_γ : e₁₃.1 γ = p₁.1.1 γ := c1_13.2.2.1 γ hγ_out1.1 hγ_out1.2
    have he12_α : e₁₂.1 α = p₂.1.1 α := c2_12.2.2.1 α hα_out2.1 hα_out2.2
    have he12_γ : e₁₂.1 γ = p₁.1.1 γ := c1_12.2.2.1 γ hγ_out1.1 hγ_out1.2
    have he23_α : e₂₃.1 α = p₂.1.1 α := c2_23.2.2.1 α hα_out2.1 hα_out2.2
    have he23_β : e₂₃.1 β = p₃.1.1 β := c3_23.2.2.1 β hβ_out3.1 hβ_out3.2
    -- Evaluate all 6 incidence signs via `plaqIncSignZ4_ne_zero_characterization`:
    let σ1 : ℝ := if p₁.1.2.1 = α then 1 else -1
    let σ2 : ℝ := if p₂.1.2.1 = β then 1 else -1
    let σ3 : ℝ := if p₃.1.2.1 = γ then 1 else -1
    let A : ℝ := if p₂.1.1 α = p₁.1.1 α then 1 else -1
    let B : ℝ := if p₃.1.1 β = p₁.1.1 β then 1 else -1
    let C : ℝ := if p₁.1.1 γ = p₂.1.1 γ then 1 else -1
    have hσ1_sq : σ1 ^ 2 = 1 := by dsimp [σ1]; split_ifs <;> norm_num
    have hσ2_sq : σ2 ^ 2 = 1 := by dsimp [σ2]; split_ifs <;> norm_num
    have hσ3_sq : σ3 ^ 2 = 1 := by dsimp [σ3]; split_ifs <;> norm_num
    have hA_sq : A ^ 2 = 1 := by dsimp [A]; split_ifs <;> norm_num
    have hB_sq : B ^ 2 = 1 := by dsimp [B]; split_ifs <;> norm_num
    have hC_sq : C ^ 2 = 1 := by dsimp [C]; split_ifs <;> norm_num
    have h1_e13 : plaqIncSignZ4 p₁ e₁₃ = σ1 * B := by
      have h := c1_13.2.2.2.2.2
      have hoth : (if p₁.1.2.1 = α then p₁.1.2.2 else p₁.1.2.1) = β := by
        rcases hp1_axes with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> simp [u1, u2, hαβ.symm]
      dsimp only [α] at hoth
      rw [h, hoth, he13_β]
    have h1_e12 : plaqIncSignZ4 p₁ e₁₂ = -σ1 * A := by
      have h := c1_12.2.2.2.2.2
      have hoth : (if p₁.1.2.1 = β then p₁.1.2.2 else p₁.1.2.1) = α := by
        rcases hp1_axes with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> simp [u1, u2, hαβ]
      have hs_flip : (if p₁.1.2.1 = β then (1 : ℝ) else -1) = -σ1 := by
        dsimp [σ1]; rcases hp1_axes with ⟨u1, _⟩ | ⟨u1, _⟩ <;> simp [u1, hαβ, hαβ.symm]
      dsimp only [β] at hoth hs_flip
      rw [h, hoth, hs_flip, he12_α]
    have h2_e12 : plaqIncSignZ4 p₂ e₁₂ = σ2 * C := by
      have h := c2_12.2.2.2.2.2
      have hoth : (if p₂.1.2.1 = β then p₂.1.2.2 else p₂.1.2.1) = γ := by
        rcases hp2_axes with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> simp [u1, u2, hγβ]
      dsimp only [β] at hoth
      rw [h, hoth, he12_γ]
    have h2_e23 : plaqIncSignZ4 p₂ e₂₃ = -σ2 * B := by
      have h := c2_23.2.2.2.2.2
      have hoth : (if p₂.1.2.1 = γ then p₂.1.2.2 else p₂.1.2.1) = β := by
        rcases hp2_axes with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> simp [u1, u2, hγβ.symm]
      have hs_flip : (if p₂.1.2.1 = γ then (1 : ℝ) else -1) = -σ2 := by
        dsimp [σ2]; rcases hp2_axes with ⟨u1, _⟩ | ⟨u1, _⟩ <;> simp [u1, hγβ, hγβ.symm]
      dsimp only [γ] at hoth hs_flip
      rw [h, hoth, hs_flip, he23_β, ← hx12_β]
    have h3_e23 : plaqIncSignZ4 p₃ e₂₃ = σ3 * A := by
      have h := c3_23.2.2.2.2.2
      have hoth : (if p₃.1.2.1 = γ then p₃.1.2.2 else p₃.1.2.1) = α := by
        rcases hp3_axes with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> simp [u1, u2, hγα.symm]
      dsimp only [γ] at hoth
      rw [h, hoth, he23_α, ← hx13_α]
    have h3_e13 : plaqIncSignZ4 p₃ e₁₃ = -σ3 * C := by
      have h := c3_13.2.2.2.2.2
      have hoth : (if p₃.1.2.1 = α then p₃.1.2.2 else p₃.1.2.1) = γ := by
        rcases hp3_axes with ⟨u1, u2⟩ | ⟨u1, u2⟩ <;> simp [u1, u2, hγα]
      have hs_flip : (if p₃.1.2.1 = α then (1 : ℝ) else -1) = -σ3 := by
        dsimp [σ3]; rcases hp3_axes with ⟨u1, _⟩ | ⟨u1, _⟩ <;> simp [u1, hγα, hγα.symm]
      dsimp only [α] at hoth hs_flip
      rw [h, hoth, hs_flip, he13_γ, ← hx23_γ]
    -- Multiply the 3 matching equations vs the 6 incidence signs:
    have hs1_sq : (s₁ : ℝ) ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    have hs2_sq : (s₂ : ℝ) ^ 2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
    have hs3_sq : (s₃ : ℝ) ^ 2 = 1 := by rcases hs3 with rfl | rfl <;> norm_num
    have hpos1 :
        ((s₁ : ℝ) * plaqIncSignZ4 p₁ e₁₂) * ((s₂ : ℝ) * plaqIncSignZ4 p₂ e₁₂) *
        (((s₂ : ℝ) * plaqIncSignZ4 p₂ e₂₃) * ((s₃ : ℝ) * plaqIncSignZ4 p₃ e₂₃)) *
        (((s₃ : ℝ) * plaqIncSignZ4 p₃ e₁₃) * ((s₁ : ℝ) * plaqIncSignZ4 p₁ e₁₃)) = 1 := by
      rw [← heq12, ← heq23, ← heq13]
      have e1 := (plaqIncSignZ4_abs_and_sq_of_ne_zero hp1_12).2.2
      have e2 := (plaqIncSignZ4_abs_and_sq_of_ne_zero hp2_23).2.2
      have e3 := (plaqIncSignZ4_abs_and_sq_of_ne_zero hp1_13).2.2
      calc ((s₁ : ℝ) * plaqIncSignZ4 p₁ e₁₂) * ((s₁ : ℝ) * plaqIncSignZ4 p₁ e₁₂) *
              (((s₂ : ℝ) * plaqIncSignZ4 p₂ e₂₃) * ((s₂ : ℝ) * plaqIncSignZ4 p₂ e₂₃)) *
              (((s₁ : ℝ) * plaqIncSignZ4 p₁ e₁₃) * ((s₁ : ℝ) * plaqIncSignZ4 p₁ e₁₃))
          = ((s₁ : ℝ) ^ 2) ^ 2 * (s₂ : ℝ) ^ 2 *
              plaqIncSignZ4 p₁ e₁₂ ^ 2 * plaqIncSignZ4 p₂ e₂₃ ^ 2 * plaqIncSignZ4 p₁ e₁₃ ^ 2 := by ring
        _ = 1 := by rw [hs1_sq, hs2_sq, e1, e2, e3]; norm_num
    have hneg1 :
        ((s₁ : ℝ) * plaqIncSignZ4 p₁ e₁₂) * ((s₂ : ℝ) * plaqIncSignZ4 p₂ e₁₂) *
        (((s₂ : ℝ) * plaqIncSignZ4 p₂ e₂₃) * ((s₃ : ℝ) * plaqIncSignZ4 p₃ e₂₃)) *
        (((s₃ : ℝ) * plaqIncSignZ4 p₃ e₁₃) * ((s₁ : ℝ) * plaqIncSignZ4 p₁ e₁₃)) = -1 := by
      rw [h1_e13, h1_e12, h2_e12, h2_e23, h3_e23, h3_e13]
      calc ((s₁ : ℝ) * (-σ1 * A)) * ((s₂ : ℝ) * (σ2 * C)) *
              (((s₂ : ℝ) * (-σ2 * B)) * ((s₃ : ℝ) * (σ3 * A))) *
              (((s₃ : ℝ) * (-σ3 * C)) * ((s₁ : ℝ) * (σ1 * B)))
          = -(s₁ : ℝ) ^ 2 * (s₂ : ℝ) ^ 2 * (s₃ : ℝ) ^ 2 *
              σ1 ^ 2 * σ2 ^ 2 * σ3 ^ 2 * A ^ 2 * B ^ 2 * C ^ 2 := by ring
        _ = -1 := by rw [hs1_sq, hs2_sq, hs3_sq, hσ1_sq, hσ2_sq, hσ3_sq, hA_sq, hB_sq, hC_sq]; norm_num
    linarith

/-- Any 4 distinct coordinate planes in `Fin 4` contain two complementary disjoint planes. -/
private def planePairClassZ4 (a b : Fin 4) : Fin 3 :=
  if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) then 1
  else 2

private theorem planePairClassZ4_disjoint :
    ∀ (a1 b1 a2 b2 : Fin 4),
      a1 < b1 → a2 < b2 → (a1, b1) ≠ (a2, b2) →
      planePairClassZ4 a1 b1 = planePairClassZ4 a2 b2 →
      a1 ≠ a2 ∧ a1 ≠ b2 ∧ b1 ≠ a2 ∧ b1 ≠ b2 := by
  decide

private theorem four_planes_contain_disjoint_pair
    (S : Finset { pair : Fin 4 × Fin 4 // pair.1 < pair.2 }) (hcard : 4 ≤ S.card) :
    ∃ π₁ ∈ S, ∃ π₂ ∈ S, π₁ ≠ π₂ ∧
      π₁.1.1 ≠ π₂.1.1 ∧ π₁.1.1 ≠ π₂.1.2 ∧ π₁.1.2 ≠ π₂.1.1 ∧ π₁.1.2 ≠ π₂.1.2 := by
  have hlt : Fintype.card (Fin 3) < S.card := by
    have hc3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    omega
  obtain ⟨⟨π₁, h₁⟩, ⟨π₂, h₂⟩, hne_sub, hcls⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun x : S => planePairClassZ4 x.1.1.1 x.1.1.2)
      (by simpa using hlt)
  have hne : π₁ ≠ π₂ := fun h => hne_sub (Subtype.ext h)
  have hne_pair : π₁.1 ≠ π₂.1 := fun h => hne (Subtype.ext h)
  exact ⟨π₁, h₁, π₂, h₂, hne, planePairClassZ4_disjoint _ _ _ _ π₁.2 π₂.2 hne_pair hcls⟩

/-- Integer elementary link 1-cochain `δ_{e₀} : LinkZ4 → ℤ` and its `≤ 6`-plaquette coboundary support. -/
def singleLink1Int (e₀ : LinkZ4) (e : LinkZ4) : ℤ :=
  if e = e₀ then 1 else 0

def linkCoboundaryPlaqs (e₀ : LinkZ4) : Finset PlaquetteZ4 :=
  (Finset.univ.filter fun pair : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } =>
    pair.1.1 = e₀.2 ∨ pair.1.2 = e₀.2).biUnion fun pair =>
    if pair.1.1 = e₀.2 then
      {⟨(e₀.1, pair.1.1, pair.1.2), pair.2⟩,
       ⟨(unShiftSiteZ4 e₀.1 pair.1.2, pair.1.1, pair.1.2), pair.2⟩}
    else
      {⟨(e₀.1, pair.1.1, pair.1.2), pair.2⟩,
       ⟨(unShiftSiteZ4 e₀.1 pair.1.1, pair.1.1, pair.1.2), pair.2⟩}

private theorem card_planes_containing_axisZ4 :
    ∀ α : Fin 4,
      ((Finset.univ.filter fun pair : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } =>
        pair.1.1 = α ∨ pair.1.2 = α)).card = 3 := by
  decide

theorem linkCoboundaryPlaqs_spec (e₀ : LinkZ4) :
    (linkCoboundaryPlaqs e₀).card ≤ 6 ∧
      (∀ p : PlaquetteZ4, ((d1Z4 (singleLink1Int e₀) p : ℤ) : ℝ) = plaqIncSignZ4 p e₀) ∧
      (∀ p : PlaquetteZ4, plaqIncSignZ4 p e₀ ≠ 0 → p ∈ linkCoboundaryPlaqs e₀) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold linkCoboundaryPlaqs
    have hfilt_card := card_planes_containing_axisZ4 e₀.2
    calc ((Finset.univ.filter fun pair : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } =>
            pair.1.1 = e₀.2 ∨ pair.1.2 = e₀.2).biUnion _).card
        ≤ ∑ pair ∈ (Finset.univ.filter fun pair : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } =>
            pair.1.1 = e₀.2 ∨ pair.1.2 = e₀.2),
            (if pair.1.1 = e₀.2 then
              ({⟨(e₀.1, pair.1.1, pair.1.2), pair.2⟩,
                ⟨(unShiftSiteZ4 e₀.1 pair.1.2, pair.1.1, pair.1.2), pair.2⟩} : Finset PlaquetteZ4)
             else
              {⟨(e₀.1, pair.1.1, pair.1.2), pair.2⟩,
               ⟨(unShiftSiteZ4 e₀.1 pair.1.1, pair.1.1, pair.1.2), pair.2⟩}).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _pair ∈ (Finset.univ.filter fun pair : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } =>
            pair.1.1 = e₀.2 ∨ pair.1.2 = e₀.2), 2 :=
          Finset.sum_le_sum fun pair _ => by split_ifs <;> exact Finset.card_le_two
      _ = 6 := by rw [Finset.sum_const, hfilt_card]; rfl
  · intro p
    have hpt : ∀ e : LinkZ4, ((singleLink1Int e₀ e : ℤ) : ℝ) = singleLink1 e₀ e := fun e => by
      dsimp [singleLink1Int, singleLink1]; split_ifs <;> norm_num
    rcases p with ⟨⟨x, μ, ν⟩, h⟩
    unfold plaqIncSignZ4
    change (((singleLink1Int e₀ (x, μ) + singleLink1Int e₀ (shiftSiteZ4 x μ, ν) -
      singleLink1Int e₀ (shiftSiteZ4 x ν, μ) - singleLink1Int e₀ (x, ν) : ℤ) : ℝ)) =
      (singleLink1 e₀ (x, μ) + singleLink1 e₀ (shiftSiteZ4 x μ, ν) -
        singleLink1 e₀ (shiftSiteZ4 x ν, μ) - singleLink1 e₀ (x, ν))
    push_cast
    simp_rw [hpt]
  · intro p hnz
    rcases p with ⟨⟨x, μ, ν⟩, h⟩
    have hne_μν : μ ≠ ν := ne_of_lt h
    have heq := plaqIncSignZ4_eq ⟨(x, μ, ν), h⟩ e₀
    dsimp only at heq
    unfold linkCoboundaryPlaqs
    refine Finset.mem_biUnion.mpr ⟨⟨(μ, ν), h⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs at heq with c1 c2 c3 c4
      · exact Or.inl (Prod.mk.inj c1).2.symm
      · exact Or.inr (Prod.mk.inj c2).2.symm
      · exact Or.inl (Prod.mk.inj c3).2.symm
      · exact Or.inr (Prod.mk.inj c4).2.symm
      · exact absurd heq hnz
    · dsimp only
      split_ifs at heq with c1 c2 c3 c4
      · rcases Prod.mk.inj c1 with ⟨rfl, rfl⟩; simp
      · rcases Prod.mk.inj c2 with ⟨hx, rfl⟩
        simp only [hne_μν, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        right; rw [hx, unShiftSiteZ4_shiftSiteZ4]
      · rcases Prod.mk.inj c3 with ⟨hx, rfl⟩
        simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        right; rw [hx, unShiftSiteZ4_shiftSiteZ4]
      · rcases Prod.mk.inj c4 with ⟨rfl, rfl⟩
        simp [hne_μν]
      · exact absurd heq hnz

/-- **4-Face Gram & Link-Coboundary Exclusion Lemma**:
No integer 3-current `j` with `‖P v‖₂² < 41 / 50` on a 4-element signed cochain `v` (`V.card = 4`,
`∀ p ∈ V, v p = 1 ∨ v p = -1`, `∀ p ∉ V, v p = 0`, `∀ c, j c = d2Z4 v c`) can fail to admit a
`≤ 3`-face signed filling `j = d2Z4 n'`. -/
private theorem exists_le_three_faces_of_four_faces_gram_lt
    {V : Finset PlaquetteZ4} (hk4 : V.card = 4)
    {v : PlaquetteZ4 → ℤ}
    (hv_supp_int : ∀ p ∉ V, v p = 0)
    (hv_pm : ∀ p ∈ V, v p = 1 ∨ v p = -1)
    {j : Cube3Z4 → ℤ} (hj_eq : ∀ c : Cube3Z4, j c = d2Z4 v c)
    (hPv_lt : (∑' q : PlaquetteZ4, projOperatorPlaqZ4 (fun p => (v p : ℝ)) q ^ 2) < 41 / 50) :
    ∃ (W : Finset PlaquetteZ4) (n : PlaquetteZ4 → ℤ),
      W.card ≤ 3 ∧
      (∀ p ∉ W, n p = 0) ∧
      (∀ p ∈ W, n p = 1 ∨ n p = -1) ∧
      (∀ c : Cube3Z4, j c = d2Z4 n c) := by
  have hv_supp : ∀ p ∉ V, (v p : ℝ) = 0 := fun p hp => by simp [hv_supp_int p hp]
  rw [tsum_sq_projOperatorPlaqZ4_finset_eq V hv_supp] at hPv_lt
  have hex4 : ∃ p₁ p₂ p₃ p₄ : PlaquetteZ4,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₁ ≠ p₄ ∧ p₂ ≠ p₃ ∧ p₂ ≠ p₄ ∧ p₃ ≠ p₄ ∧
      V = {p₁, p₂, p₃, p₄} := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < V.card)
    have hc3 : (V.erase p₁).card = 3 := by rw [Finset.card_erase_of_mem hp₁, hk4]
    obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by omega : 0 < (V.erase p₁).card)
    have hc2 : ((V.erase p₁).erase p₂).card = 2 := by rw [Finset.card_erase_of_mem hp₂, hc3]
    obtain ⟨p₃, p₄, h34, hpair⟩ := Finset.card_eq_two.mp hc2
    have hp₃_mem : p₃ ∈ (V.erase p₁).erase p₂ := by rw [hpair]; simp
    have hp₄_mem : p₄ ∈ (V.erase p₁).erase p₂ := by rw [hpair]; simp
    have n21 : p₂ ≠ p₁ := (Finset.mem_erase.mp hp₂).1
    have n32 : p₃ ≠ p₂ := (Finset.mem_erase.mp hp₃_mem).1
    have n31 : p₃ ≠ p₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₃_mem).2).1
    have n42 : p₄ ≠ p₂ := (Finset.mem_erase.mp hp₄_mem).1
    have n41 : p₄ ≠ p₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hp₄_mem).2).1
    have hV_eq : V = {p₁, p₂, p₃, p₄} := by
      rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, hpair]
    exact ⟨p₁, p₂, p₃, p₄, n21.symm, n31.symm, n41.symm, n32.symm, n42.symm, h34, hV_eq⟩
  obtain ⟨p₁, p₂, p₃, p₄, h12, h13, h14, h23, h24, h34, hV_eq⟩ := hex4
  let uPair (a b : PlaquetteZ4) : ℝ := -(v a : ℝ) * (v b : ℝ) * projPlaqZ4 a b
  have hu_symm : ∀ a b : PlaquetteZ4, uPair a b = uPair b a := fun a b => by
    dsimp [uPair]; rw [projPlaqZ4_symm a b]; ring
  have hv_sq_mem : ∀ a ∈ V, (v a : ℝ) * (v a : ℝ) = 1 ∧ |(v a : ℝ)| = 1 ∧ (v a = 1 ∨ v a = -1) := by
    intro a ha
    rcases hv_pm a ha with h1 | hm1
    · exact ⟨by simp [h1], by simp [h1], Or.inl h1⟩
    · exact ⟨by simp [hm1], by simp [hm1], Or.inr hm1⟩
  have hu_le_T : ∀ {a b : PlaquetteZ4}, a ∈ V → b ∈ V → a ≠ b → uPair a b ≤ contactTZ4 := by
    intro a b ha hb hne
    have habs : |uPair a b| ≤ contactTZ4 := by
      dsimp [uPair]
      rw [abs_mul, abs_mul, abs_neg, (hv_sq_mem a ha).2.1, (hv_sq_mem b hb).2.1, one_mul, one_mul]
      exact abs_projPlaqZ4_offDiag_le_contactTZ4 hne
    exact (abs_le.mp habs).2
  have hu_le_S : ∀ {a b : PlaquetteZ4}, a ∈ V → b ∈ V → a ≠ b → a.1.2 = b.1.2 →
      uPair a b ≤ contactSZ4 := by
    intro a b ha hb hne hpar
    have habs : |uPair a b| ≤ contactSZ4 := by
      dsimp [uPair]
      rw [abs_mul, abs_mul, abs_neg, (hv_sq_mem a ha).2.1, (hv_sq_mem b hb).2.1, one_mul, one_mul]
      exact abs_projPlaqZ4_parallel_le hpar hne
    exact (abs_le.mp habs).2
  have hsum6_gt :
      ∀ {q₁ q₂ q₃ q₄ : PlaquetteZ4},
        q₁ ≠ q₂ → q₁ ≠ q₃ → q₁ ≠ q₄ → q₂ ≠ q₃ → q₂ ≠ q₄ → q₃ ≠ q₄ →
        V = {q₁, q₂, q₃, q₄} →
        (59 / 100 : ℝ) <
          uPair q₁ q₂ + uPair q₁ q₃ + uPair q₁ q₄ +
            uPair q₂ q₃ + uPair q₂ q₄ + uPair q₃ q₄ := by
    intro q₁ q₂ q₃ q₄ n12 n13 n14 n23 n24 n34 hVq
    have m1 : q₁ ∉ ({q₂, q₃, q₄} : Finset PlaquetteZ4) := by simp [n12, n13, n14]
    have m2 : q₂ ∉ ({q₃, q₄} : Finset PlaquetteZ4) := by simp [n23, n24]
    have m3 : q₃ ∉ ({q₄} : Finset PlaquetteZ4) := by simp [n34]
    have hexp : ∀ f : PlaquetteZ4 → ℝ, (∑ a ∈ V, f a) = f q₁ + f q₂ + f q₃ + f q₄ := fun f => by
      rw [hVq, Finset.sum_insert m1, Finset.sum_insert m2, Finset.sum_insert m3, Finset.sum_singleton]
      ring
    have hG := hPv_lt
    rw [hexp] at hG
    simp only [hexp] at hG
    have q1V : q₁ ∈ V := by rw [hVq]; simp
    have q2V : q₂ ∈ V := by rw [hVq]; simp
    have q3V : q₃ ∈ V := by rw [hVq]; simp
    have q4V : q₄ ∈ V := by rw [hVq]; simp
    rw [projPlaqZ4_self, projPlaqZ4_self, projPlaqZ4_self, projPlaqZ4_self,
        (hv_sq_mem q₁ q1V).1, (hv_sq_mem q₂ q2V).1, (hv_sq_mem q₃ q3V).1, (hv_sq_mem q₄ q4V).1,
        projPlaqZ4_symm q₂ q₁, projPlaqZ4_symm q₃ q₁, projPlaqZ4_symm q₄ q₁,
        projPlaqZ4_symm q₃ q₂, projPlaqZ4_symm q₄ q₂, projPlaqZ4_symm q₄ q₃] at hG
    dsimp [uPair]
    linarith
  have h6_orig := hsum6_gt h12 h13 h14 h23 h24 h34 hV_eq
  have hperp_contact_of_gt : ∀ {a b : PlaquetteZ4}, a ∈ V → b ∈ V → a.1.2 ≠ b.1.2 →
      (1 / 24 : ℝ) < uPair a b →
      ∃ e : LinkZ4, plaqIncSignZ4 a e ≠ 0 ∧ plaqIncSignZ4 b e ≠ 0 ∧
        (v a : ℝ) * plaqIncSignZ4 a e = (v b : ℝ) * plaqIncSignZ4 b e := by
    intro a b ha hb hperp hgt
    have hex_e : ∃ e : LinkZ4, plaqIncSignZ4 a e ≠ 0 ∧ plaqIncSignZ4 b e ≠ 0 := by
      by_contra hno
      have hno' : ∀ e : LinkZ4, plaqIncSignZ4 a e = 0 ∨ plaqIncSignZ4 b e = 0 := fun e => by
        by_contra hb2; rw [not_or] at hb2; exact hno ⟨e, hb2.1, hb2.2⟩
      have habs : |uPair a b| ≤ 1 / 24 := by
        dsimp [uPair]
        rw [abs_mul, abs_mul, abs_neg, (hv_sq_mem a ha).2.1, (hv_sq_mem b hb).2.1, one_mul, one_mul]
        exact abs_projPlaqZ4_mixed_noncontact_le hperp hno'
      linarith [(abs_le.mp habs).2]
    obtain ⟨e, hae, hbe⟩ := hex_e
    refine ⟨e, hae, hbe, ?_⟩
    have hval : uPair a b =
        ((v a : ℝ) * plaqIncSignZ4 a e) * ((v b : ℝ) * plaqIncSignZ4 b e) * contactTZ4 := by
      dsimp [uPair]; rw [projPlaqZ4_perp_share_edge hperp hae hbe]; ring
    have hsa : (v a : ℝ) * plaqIncSignZ4 a e = 1 ∨ (v a : ℝ) * plaqIncSignZ4 a e = -1 := by
      rcases (hv_sq_mem a ha).2.2 with h1 | h1
      · rcases (plaqIncSignZ4_abs_and_sq_of_ne_zero hae).1 with g1 | g1
        · simp [h1, g1]
        · simp [h1, g1]
      · rcases (plaqIncSignZ4_abs_and_sq_of_ne_zero hae).1 with g1 | g1
        · simp [h1, g1]
        · simp [h1, g1]
    have hsb : (v b : ℝ) * plaqIncSignZ4 b e = 1 ∨ (v b : ℝ) * plaqIncSignZ4 b e = -1 := by
      rcases (hv_sq_mem b hb).2.2 with h1 | h1
      · rcases (plaqIncSignZ4_abs_and_sq_of_ne_zero hbe).1 with g1 | g1
        · simp [h1, g1]
        · simp [h1, g1]
      · rcases (plaqIncSignZ4_abs_and_sq_of_ne_zero hbe).1 with g1 | g1
        · simp [h1, g1]
        · simp [h1, g1]
    have ht_pos : 0 < contactTZ4 := by linarith [contactTZ4_bounds.1]
    rcases hsa with sa1 | sam1 <;> rcases hsb with sb1 | sbm1
    · rw [sa1, sb1]
    · rw [hval, sa1, sbm1] at hgt; nlinarith
    · rw [hval, sam1, sb1] at hgt; nlinarith
    · rw [sam1, sbm1]
  have hex_par :
      p₁.1.2 = p₂.1.2 ∨ p₁.1.2 = p₃.1.2 ∨ p₁.1.2 = p₄.1.2 ∨
      p₂.1.2 = p₃.1.2 ∨ p₂.1.2 = p₄.1.2 ∨ p₃.1.2 = p₄.1.2 := by
    by_contra hall_perp
    rw [not_or, not_or, not_or, not_or, not_or] at hall_perp
    rcases hall_perp with ⟨np12, np13, np14, np23, np24, np34⟩
    let S_pl : Finset { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } :=
      {⟨p₁.1.2, p₁.2⟩, ⟨p₂.1.2, p₂.2⟩, ⟨p₃.1.2, p₃.2⟩, ⟨p₄.1.2, p₄.2⟩}
    have hScard : S_pl.card = 4 := by
      dsimp [S_pl]
      have m1 : (⟨p₁.1.2, p₁.2⟩ : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 }) ∉
          ({⟨p₂.1.2, p₂.2⟩, ⟨p₃.1.2, p₃.2⟩, ⟨p₄.1.2, p₄.2⟩} : Finset _) := by
        simp [Subtype.ext_iff, np12, np13, np14]
      have m2 : (⟨p₂.1.2, p₂.2⟩ : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 }) ∉
          ({⟨p₃.1.2, p₃.2⟩, ⟨p₄.1.2, p₄.2⟩} : Finset _) := by
        simp [Subtype.ext_iff, np23, np24]
      have m3 : (⟨p₃.1.2, p₃.2⟩ : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 }) ∉
          ({⟨p₄.1.2, p₄.2⟩} : Finset _) := by
        simp [Subtype.ext_iff, np34]
      rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2,
          Finset.card_insert_of_notMem m3, Finset.card_singleton]
    obtain ⟨π₁, hπ₁, π₂, hπ₂, hπ_ne, hd11, hd12, hd21, hd22⟩ :=
      four_planes_contain_disjoint_pair S_pl (by omega)
    have p1V : p₁ ∈ V := by rw [hV_eq]; simp
    have p2V : p₂ ∈ V := by rw [hV_eq]; simp
    have p3V : p₃ ∈ V := by rw [hV_eq]; simp
    have p4V : p₄ ∈ V := by rw [hV_eq]; simp
    have u12_le : uPair p₁ p₂ ≤ 7 / 64 := le_trans (hu_le_T p1V p2V h12) contactTZ4_bounds.2
    have u13_le : uPair p₁ p₃ ≤ 7 / 64 := le_trans (hu_le_T p1V p3V h13) contactTZ4_bounds.2
    have u14_le : uPair p₁ p₄ ≤ 7 / 64 := le_trans (hu_le_T p1V p4V h14) contactTZ4_bounds.2
    have u23_le : uPair p₂ p₃ ≤ 7 / 64 := le_trans (hu_le_T p2V p3V h23) contactTZ4_bounds.2
    have u24_le : uPair p₂ p₄ ≤ 7 / 64 := le_trans (hu_le_T p2V p4V h24) contactTZ4_bounds.2
    have u34_le : uPair p₃ p₄ ≤ 7 / 64 := le_trans (hu_le_T p3V p4V h34) contactTZ4_bounds.2
    have hu_zero : ∀ {a b : PlaquetteZ4},
        a.1.2.1 ≠ b.1.2.1 → a.1.2.1 ≠ b.1.2.2 → a.1.2.2 ≠ b.1.2.1 → a.1.2.2 ≠ b.1.2.2 →
        uPair a b = 0 ∧ uPair b a = 0 := by
      intro a b d1 d2 d3 d4
      have h0 : projPlaqZ4 a b = 0 := projPlaqZ4_complementary_eq_zero d1 d2 d3 d4
      have hz : uPair a b = 0 := by dsimp [uPair]; rw [h0]; ring
      exact ⟨hz, (hu_symm b a).trans hz⟩
    dsimp [S_pl] at hπ₁ hπ₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hπ₁ hπ₂
    rcases hπ₁ with rfl | rfl | rfl | rfl <;> rcases hπ₂ with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hπ_ne
    · have hz := (hu_zero hd11 hd12 hd21 hd22).1; linarith
    · have hz := (hu_zero hd11 hd12 hd21 hd22).1; linarith
    · have hz := (hu_zero hd11 hd12 hd21 hd22).1; linarith
    · have hz := (hu_zero hd11 hd12 hd21 hd22).2; linarith
    · have hz := (hu_zero hd11 hd12 hd21 hd22).1; linarith
    · have hz := (hu_zero hd11 hd12 hd21 hd22).1; linarith
    · have hz := (hu_zero hd11 hd12 hd21 hd22).2; linarith
    · have hz := (hu_zero hd11 hd12 hd21 hd22).2; linarith
    · have hz := (hu_zero hd11 hd12 hd21 hd22).1; linarith
    · have hz := (hu_zero hd11 hd12 hd21 hd22).2; linarith
    · have hz := (hu_zero hd11 hd12 hd21 hd22).2; linarith
    · have hz := (hu_zero hd11 hd12 hd21 hd22).2; linarith
  have hex_perm : ∃ q₁ q₂ q₃ q₄ : PlaquetteZ4,
      q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₁ ≠ q₄ ∧ q₂ ≠ q₃ ∧ q₂ ≠ q₄ ∧ q₃ ≠ q₄ ∧
      V = {q₁, q₂, q₃, q₄} ∧ q₃.1.2 = q₄.1.2 := by
    rcases hex_par with hp | hp | hp | hp | hp | hp
    · refine ⟨p₃, p₄, p₁, p₂, h34, h13.symm, h23.symm, h14.symm, h24.symm, h12, ?_, hp⟩
      rw [hV_eq]; ext x; simp; tauto
    · refine ⟨p₂, p₄, p₁, p₃, h24, h12.symm, h23, h14.symm, h34.symm, h13, ?_, hp⟩
      rw [hV_eq]; ext x; simp; tauto
    · refine ⟨p₂, p₃, p₁, p₄, h23, h12.symm, h24, h13.symm, h34, h14, ?_, hp⟩
      rw [hV_eq]; ext x; simp; tauto
    · refine ⟨p₁, p₄, p₂, p₃, h14, h12, h13, h24.symm, h34.symm, h23, ?_, hp⟩
      rw [hV_eq]; ext x; simp; tauto
    · refine ⟨p₁, p₃, p₂, p₄, h13, h12, h14, h23.symm, h34, h24, ?_, hp⟩
      rw [hV_eq]; ext x; simp; tauto
    · exact ⟨p₁, p₂, p₃, p₄, h12, h13, h14, h23, h24, h34, hV_eq, hp⟩
  obtain ⟨q₁, q₂, q₃, q₄, n12, n13, n14, n23, n24, n34, hVq, hpar34⟩ := hex_perm
  have h6 := hsum6_gt n12 n13 n14 n23 n24 n34 hVq
  have q1V : q₁ ∈ V := by rw [hVq]; simp
  have q2V : q₂ ∈ V := by rw [hVq]; simp
  have q3V : q₃ ∈ V := by rw [hVq]; simp
  have q4V : q₄ ∈ V := by rw [hVq]; simp
  have u12_T := hu_le_T q1V q2V n12
  have u13_T := hu_le_T q1V q3V n13
  have u14_T := hu_le_T q1V q4V n14
  have u23_T := hu_le_T q2V q3V n23
  have u24_T := hu_le_T q2V q4V n24
  have u34_T := hu_le_T q3V q4V n34
  have u34_S := hu_le_S q3V q4V n34 hpar34
  have ht_lb := contactTZ4_bounds.1
  have ht_ub := contactTZ4_bounds.2
  have hs_def : contactSZ4 = 1 / 2 - 4 * contactTZ4 := rfl
  have hperp12 : q₁.1.2 ≠ q₂.1.2 := fun hp => by
    have uS := hu_le_S q1V q2V n12 hp; linarith
  have hperp13 : q₁.1.2 ≠ q₃.1.2 := fun hp => by
    have uS := hu_le_S q1V q3V n13 hp; linarith
  have hperp14 : q₁.1.2 ≠ q₄.1.2 := fun hp => by
    have uS := hu_le_S q1V q4V n14 hp; linarith
  have hperp23 : q₂.1.2 ≠ q₃.1.2 := fun hp => by
    have uS := hu_le_S q2V q3V n23 hp; linarith
  have hperp24 : q₂.1.2 ≠ q₄.1.2 := fun hp => by
    have uS := hu_le_S q2V q4V n24 hp; linarith
  obtain ⟨e₁₂, hq1_12, hq2_12, heq12⟩ := hperp_contact_of_gt q1V q2V hperp12 (by linarith)
  obtain ⟨e₁₃, hq1_13, hq3_13, heq13⟩ := hperp_contact_of_gt q1V q3V hperp13 (by linarith)
  obtain ⟨e₂₃, hq2_23, hq3_23, heq23⟩ := hperp_contact_of_gt q2V q3V hperp23 (by linarith)
  obtain ⟨e₁₄, hq1_14, hq4_14, heq14⟩ := hperp_contact_of_gt q1V q4V hperp14 (by linarith)
  obtain ⟨e₂₄, hq2_24, hq4_24, heq24⟩ := hperp_contact_of_gt q2V q4V hperp24 (by linarith)
  have hstar123 := three_perp_faces_share_common_edge hperp12 hperp13 hperp23
    (hv_sq_mem q₁ q1V).2.2 (hv_sq_mem q₂ q2V).2.2 (hv_sq_mem q₃ q3V).2.2
    hq1_12 hq2_12 heq12 hq1_13 hq3_13 heq13 hq2_23 hq3_23 heq23
  have hstar124 := three_perp_faces_share_common_edge hperp12 hperp14 hperp24
    (hv_sq_mem q₁ q1V).2.2 (hv_sq_mem q₂ q2V).2.2 (hv_sq_mem q₄ q4V).2.2
    hq1_12 hq2_12 heq12 hq1_14 hq4_14 heq14 hq2_24 hq4_24 heq24
  let e₀ := e₁₂
  have hq3_e0 : plaqIncSignZ4 q₃ e₀ ≠ 0 := by dsimp [e₀]; rwa [hstar123.1]
  have hq4_e0 : plaqIncSignZ4 q₄ e₀ ≠ 0 := by dsimp [e₀]; rwa [hstar124.1]
  have heq13_0 : (v q₁ : ℝ) * plaqIncSignZ4 q₁ e₀ = (v q₃ : ℝ) * plaqIncSignZ4 q₃ e₀ := by
    dsimp [e₀]; rwa [hstar123.1]
  have heq14_0 : (v q₁ : ℝ) * plaqIncSignZ4 q₁ e₀ = (v q₄ : ℝ) * plaqIncSignZ4 q₄ e₀ := by
    dsimp [e₀]; rwa [hstar124.1]
  have hcobo := linkCoboundaryPlaqs_spec e₀
  let σ₀ : ℤ := v q₁ * d1Z4 (singleLink1Int e₀) q₁
  have hσ₀_cast : (σ₀ : ℝ) = (v q₁ : ℝ) * plaqIncSignZ4 q₁ e₀ := by
    dsimp [σ₀]; push_cast; rw [hcobo.2.1 q₁]
  have hσ₀_pm : σ₀ = 1 ∨ σ₀ = -1 := by
    have h1 : (σ₀ : ℝ) = 1 ∨ (σ₀ : ℝ) = -1 := by
      rw [hσ₀_cast]; dsimp [e₀]
      rcases (hv_sq_mem q₁ q1V).2.2 with a | a
      · rcases (plaqIncSignZ4_abs_and_sq_of_ne_zero hq1_12).1 with b | b
        · simp [a, b]
        · simp [a, b]
      · rcases (plaqIncSignZ4_abs_and_sq_of_ne_zero hq1_12).1 with b | b
        · simp [a, b]
        · simp [a, b]
    rcases h1 with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  let n' (p : PlaquetteZ4) : ℤ := v p - σ₀ * d1Z4 (singleLink1Int e₀) p
  have hn'_zero_on_V : ∀ p ∈ V, n' p = 0 := by
    intro p hp
    have hmatch : (v p : ℝ) * plaqIncSignZ4 p e₀ = (σ₀ : ℝ) ∧ plaqIncSignZ4 p e₀ ≠ 0 := by
      rw [hVq] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨hσ₀_cast.symm, hq1_12⟩
      · exact ⟨heq12.symm.trans hσ₀_cast.symm, hq2_12⟩
      · exact ⟨heq13_0.symm.trans hσ₀_cast.symm, hq3_e0⟩
      · exact ⟨heq14_0.symm.trans hσ₀_cast.symm, hq4_e0⟩
    have hreal : (n' p : ℝ) = 0 := by
      dsimp [n']; push_cast; rw [hcobo.2.1 p]
      have hsq := (plaqIncSignZ4_abs_and_sq_of_ne_zero hmatch.2).2.2
      calc (v p : ℝ) - (σ₀ : ℝ) * plaqIncSignZ4 p e₀
          = (v p : ℝ) * 1 - ((v p : ℝ) * plaqIncSignZ4 p e₀) * plaqIncSignZ4 p e₀ := by
              rw [hmatch.1]; ring
        _ = (v p : ℝ) * (1 - plaqIncSignZ4 p e₀ ^ 2) := by ring
        _ = 0 := by rw [hsq]; ring
    exact_mod_cast hreal
  have hV_sub_cobo : V ⊆ linkCoboundaryPlaqs e₀ := by
    intro p hp
    rw [hVq] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hcobo.2.2 p hq1_12
    · exact hcobo.2.2 p hq2_12
    · exact hcobo.2.2 p hq3_e0
    · exact hcobo.2.2 p hq4_e0
  let W : Finset PlaquetteZ4 := (linkCoboundaryPlaqs e₀ \ V).filter fun p => n' p ≠ 0
  have hW_card : W.card ≤ 3 := by
    have hsdiff_card : (linkCoboundaryPlaqs e₀ \ V).card ≤ 2 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hV_sub_cobo
      have hle6 := hcobo.1
      omega
    exact le_trans (le_trans (Finset.card_filter_le _ _) hsdiff_card) (by omega)
  have hn'_supp : ∀ p ∉ W, n' p = 0 := by
    intro p hp
    by_cases hpV : p ∈ V
    · exact hn'_zero_on_V p hpV
    · by_cases hpc : p ∈ linkCoboundaryPlaqs e₀
      · by_contra hnz
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hpc, hpV⟩, hnz⟩)
      · have hinc0 : plaqIncSignZ4 p e₀ = 0 := by
          by_contra hnz; exact hpc (hcobo.2.2 p hnz)
        have hd1_0 : d1Z4 (singleLink1Int e₀) p = 0 := by
          have hr : ((d1Z4 (singleLink1Int e₀) p : ℤ) : ℝ) = 0 := (hcobo.2.1 p).trans hinc0
          exact_mod_cast hr
        dsimp [n']; rw [hv_supp_int p hpV, hd1_0]; ring
  have hn'_pm : ∀ p ∈ W, n' p = 1 ∨ n' p = -1 := by
    intro p hp
    obtain ⟨hsdiff, hnz⟩ := Finset.mem_filter.mp hp
    have hpV : p ∉ V := (Finset.mem_sdiff.mp hsdiff).2
    have hv0 : v p = 0 := hv_supp_int p hpV
    have hinc_nz : plaqIncSignZ4 p e₀ ≠ 0 := fun h0 => by
      have hr : ((d1Z4 (singleLink1Int e₀) p : ℤ) : ℝ) = 0 := (hcobo.2.1 p).trans h0
      have hd0 : d1Z4 (singleLink1Int e₀) p = 0 := by exact_mod_cast hr
      apply hnz; dsimp [n']; rw [hv0, hd0]; ring
    have hd1_pm : d1Z4 (singleLink1Int e₀) p = 1 ∨ d1Z4 (singleLink1Int e₀) p = -1 := by
      rcases (plaqIncSignZ4_abs_and_sq_of_ne_zero hinc_nz).1 with h1 | hm1
      · exact Or.inl (by exact_mod_cast (hcobo.2.1 p).trans h1)
      · exact Or.inr (by exact_mod_cast (hcobo.2.1 p).trans hm1)
    dsimp [n']; rw [hv0]
    rcases hσ₀_pm with s1 | s1
    · rcases hd1_pm with d1 | d1
      · simp [s1, d1]
      · simp [s1, d1]
    · rcases hd1_pm with d1 | d1
      · simp [s1, d1]
      · simp [s1, d1]
  have hd2_n' : ∀ c : Cube3Z4, j c = d2Z4 n' c := fun c => by
    rw [hj_eq c]
    have hd2_d1 := d2Z4_d1Z4 (singleLink1Int e₀) c
    dsimp [n']
    rw [d2Z4_eq_faces, d2Z4_eq_faces]
    rw [d2Z4_eq_faces] at hd2_d1
    linear_combination σ₀ * hd2_d1
  exact ⟨W, n', hW_card, hn'_supp, hn'_pm, hd2_n'⟩

/-- **Two-Stage Probabilistic Rounding & 4-Face Gram Exclusion Theorem**:
Whenever `∀ p, |θ p| ≤ π`, `∑' p, (1 - cos(θ p)) ≤ 54 / 5`, and `d₂(θ / 2π) = j` (finitely supported
integer 3-current), `j = d2Z4 n` for a signed integer cochain `n` supported on at most `3` distinct
plaquettes (`W.card ≤ 3`, `∀ p ∈ W, n p = 1 ∨ n p = -1`, `∀ p ∉ W, n p = 0`). -/
theorem exists_le_three_faces_filling_of_action_le
    {θ : PlaquetteZ4 → ℝ} (hθ_bd : ∀ p : PlaquetteZ4, |θ p| ≤ Real.pi)
    (hS_sum : Summable (fun p : PlaquetteZ4 => 1 - Real.cos (θ p)))
    (hS_le : (∑' p : PlaquetteZ4, (1 - Real.cos (θ p))) ≤ 54 / 5)
    {j : Cube3Z4 → ℤ} {C : Finset Cube3Z4}
    (hj : ∀ c ∉ C, j c = 0)
    (hd2 : ∀ c : Cube3Z4, d2Z4 (fun p => θ p / (2 * Real.pi)) c = (j c : ℝ)) :
    ∃ (W : Finset PlaquetteZ4) (n : PlaquetteZ4 → ℤ),
      W.card ≤ 3 ∧
      (∀ p ∉ W, n p = 0) ∧
      (∀ p ∈ W, n p = 1 ∨ n p = -1) ∧
      (∀ c : Cube3Z4, j c = d2Z4 n c) := by
  let h : PlaquetteZ4 → ℝ := fun p => θ p / (2 * Real.pi)
  let s : PlaquetteZ4 → ℤ := fun p => if 0 ≤ θ p then 1 else -1
  have hs_pm : ∀ p : PlaquetteZ4, s p = 1 ∨ s p = -1 := fun p => by
    dsimp [s]; split_ifs <;> simp
  obtain ⟨hh_sum, hh_le, V, hV_lt⟩ :=
    exists_active_finset_fair_coin_lt_141_div_200 hθ_bd hS_sum hS_le
  change Summable (fun p => h p ^ 2) at hh_sum
  change (∑' p, h p ^ 2) ≤ 27 / 20 at hh_le
  change (V.card : ℝ) / 8 +
    (1 / 4) * (∑' q : PlaquetteZ4,
      projOperatorPlaqZ4 (fun p => 2 * h p - (signedSubCochainZ4 s V p : ℝ)) q ^ 2) <
    141 / 200 at hV_lt
  by_contra hno3
  have hPh_le : (∑' q : PlaquetteZ4, projOperatorPlaqZ4 h q ^ 2) ≤ 27 / 20 :=
    le_trans (summable_sq_projOperatorPlaqZ4 hh_sum).2 hh_le
  -- Step 3A: `V.card ≤ 4`:
  have hk_le5 : V.card ≤ 5 := by
    have hnn : 0 ≤ ∑' q : PlaquetteZ4,
        projOperatorPlaqZ4 (fun p => 2 * h p - (signedSubCochainZ4 s V p : ℝ)) q ^ 2 :=
      tsum_nonneg fun _ => sq_nonneg _
    have hlt : (V.card : ℝ) < 5.64 := by linarith
    have hlt6 : (V.card : ℝ) < (6 : ℕ) := by push_cast; linarith
    have hnat : V.card < 6 := Nat.cast_lt.mp hlt6
    omega
  have hk_ne5 : V.card ≠ 5 := by
    intro hk5
    rw [hk5] at hV_lt
    push_cast at hV_lt
    have hP2_lt : (∑' q : PlaquetteZ4,
        projOperatorPlaqZ4 (fun p => 2 * h p - (signedSubCochainZ4 s V p : ℝ)) q ^ 2) < 1 / 2 := by
      linarith
    have hv_l2 : Summable (fun p : PlaquetteZ4 => ((signedSubCochainZ4 s V p : ℝ)) ^ 2) :=
      summable_of_ne_finset_zero (s := V) fun p hp => by unfold signedSubCochainZ4; simp [hp]
    have hw_l2 : Summable (fun p : PlaquetteZ4 => (2 * h p - (signedSubCochainZ4 s V p : ℝ)) ^ 2) :=
      summable_sq_sub ((hh_sum.mul_left 4).congr fun p => by ring) hv_l2
    obtain ⟨C_v, hC_v⟩ := exists_finset_support_d2Z4_int (m := signedSubCochainZ4 s V) V fun p hp => by unfold signedSubCochainZ4; simp [hp]
    let j2 (c : Cube3Z4) : ℤ := 2 * j c - d2Z4 (signedSubCochainZ4 s V) c
    have hj2_supp : ∀ c ∉ C ∪ C_v, j2 c = 0 := fun c hc => by
      rw [Finset.mem_union, not_or] at hc
      dsimp [j2]; rw [hj c hc.1, hC_v c hc.2]; omega
    have hd2_2 : ∀ c : Cube3Z4,
        d2Z4 (fun p => 2 * h p - (signedSubCochainZ4 s V p : ℝ)) c = (j2 c : ℝ) := fun c => by
      have h1 := hd2 c
      dsimp [j2]; rw [d2Z4_eq_faces] at h1 ⊢
      rw [d2Z4_eq_faces (signedSubCochainZ4 s V)]
      dsimp [h] at h1 ⊢; push_cast; linarith
    have hgap := (integer_current_projOperator_gap hw_l2 hj2_supp hd2_2).1
    have hj2_zero : ∀ c : Cube3Z4, j2 c = 0 := by
      by_contra hnz
      rw [not_forall] at hnz
      linarith [hgap hnz]
    let vMod2 (p : PlaquetteZ4) : ZMod 2 := (signedSubCochainZ4 s V p : ZMod 2)
    have hv_supp2 : ∀ p ∉ V, vMod2 p = 0 := fun p hp => by dsimp [vMod2, signedSubCochainZ4]; simp [hp]
    have hd2_mod2 : ∀ c : Cube3Z4, d2Z4 vMod2 c = 0 := fun c => by
      have h0 : d2Z4 (signedSubCochainZ4 s V) c = 2 * j c := by
        have h := hj2_zero c; dsimp [j2] at h; omega
      have hcast : ((d2Z4 (signedSubCochainZ4 s V) c : ℤ) : ZMod 2) = ((2 * j c : ℤ) : ZMod 2) :=
        congrArg Int.cast h0
      have h2_zero : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [Int.cast_mul, h2_zero, zero_mul] at hcast
      rw [d2Z4_eq_faces] at hcast ⊢
      dsimp [vMod2]
      simpa using hcast
    have hV_nonempty : V.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p₀, hp₀V⟩ := hV_nonempty
    have hp₀_nz : vMod2 p₀ ≠ 0 := by
      dsimp [vMod2, signedSubCochainZ4]
      simp only [hp₀V, ↓reduceIte]
      rcases hs_pm p₀ with h1 | hm1
      · rw [h1]; decide
      · rw [hm1]; decide
    have h6 := six_le_card_support_of_d2Z4_eq_zero hv_supp2 hd2_mod2 ⟨p₀, hp₀_nz⟩
    have hle5 : (V.filter (fun p => vMod2 p ≠ 0)).card ≤ V.card := Finset.card_filter_le _ _
    omega
  have hk_le4 : V.card ≤ 4 := by omega
  let singlePlaq2Int (p₀ p : PlaquetteZ4) : ℤ := if p = p₀ then 1 else 0
  have hd2_single_cast : ∀ (p₀ : PlaquetteZ4) (c : Cube3Z4),
      ((d2Z4 (singlePlaq2Int p₀) c : ℤ) : ℝ) = d2Z4 (singlePlaq2 p₀) c := fun p₀ c => by
    have hpt : ∀ p : PlaquetteZ4, ((singlePlaq2Int p₀ p : ℤ) : ℝ) = singlePlaq2 p₀ p := fun p => by
      dsimp [singlePlaq2Int, singlePlaq2]; split_ifs <;> norm_num
    rw [d2Z4_eq_faces (R := ℤ), d2Z4_eq_faces (R := ℝ)]
    push_cast; simp_rw [hpt]
  -- Step 3B: No `|A| ≤ 3` has 0-face residual, and no `|A| ≤ 2` has 1-face residual:
  have hno_zero_res_le3 : ∀ A ∈ V.powerset, A.card ≤ 3 →
      ¬(∀ c : Cube3Z4, j c - d2Z4 (signedSubCochainZ4 s A) c = 0) := by
    intro A _ hAc hzero
    apply hno3
    refine ⟨A, signedSubCochainZ4 s A, hAc,
      fun p hp => by unfold signedSubCochainZ4; simp [hp],
      fun p hp => by dsimp [signedSubCochainZ4]; simp [hp, hs_pm p],
      fun c => by have h0 := hzero c; omega⟩
  have hno_one_res_le2 : ∀ A ∈ V.powerset, A.card ≤ 2 →
      ¬(∃ (p₀ : PlaquetteZ4) (sgn : ℤ), (sgn = 1 ∨ sgn = -1) ∧
        ∀ c : Cube3Z4,
          ((j c - d2Z4 (signedSubCochainZ4 s A) c : ℤ) : ℝ) =
            (sgn : ℝ) * d2Z4 (singlePlaq2 p₀) c) := by
    rintro A _ hAc ⟨p₀, sgn, hsgn, h1res⟩
    let n' (p : PlaquetteZ4) : ℤ := signedSubCochainZ4 s A p + sgn * singlePlaq2Int p₀ p
    have hd2_n' : ∀ c : Cube3Z4, j c = d2Z4 n' c := by
      intro c
      have hr := h1res c; rw [← hd2_single_cast p₀ c] at hr
      have hint : j c - d2Z4 (signedSubCochainZ4 s A) c = sgn * d2Z4 (singlePlaq2Int p₀) c := by
        exact_mod_cast hr
      have hadd : d2Z4 n' c = d2Z4 (signedSubCochainZ4 s A) c + sgn * d2Z4 (singlePlaq2Int p₀) c := by
        rw [d2Z4_eq_faces, d2Z4_eq_faces, d2Z4_eq_faces]; dsimp [n']; ring
      omega
    by_cases hp₀A : p₀ ∈ A
    · by_cases hcancel : s p₀ + sgn = 0
      · apply hno3
        refine ⟨A.erase p₀, n', le_trans Finset.card_erase_le (by omega), ?_, ?_, hd2_n'⟩
        · intro p hp
          rw [Finset.mem_erase, not_and_or, not_ne_iff] at hp
          dsimp [n', signedSubCochainZ4, singlePlaq2Int]
          rcases hp with rfl | hnA
          · simp [hp₀A]; omega
          · have hne : p ≠ p₀ := fun h => hnA (h ▸ hp₀A)
            simp [hnA, hne]
        · intro p hp
          obtain ⟨hne, hmA⟩ := Finset.mem_erase.mp hp
          dsimp [n', signedSubCochainZ4, singlePlaq2Int]
          simp [hmA, hne, hs_pm p]
      · have hs_eq_sgn : s p₀ = sgn := by
          rcases hs_pm p₀ with h1 | hm1 <;> rcases hsgn with g1 | gm1 <;> omega
        have hPh_eq_Pn : ∀ q : PlaquetteZ4,
            projOperatorPlaqZ4 h q = projOperatorPlaqZ4 (fun p => (n' p : ℝ)) q := by
          intro q
          have hn'_l2 : Summable (fun p : PlaquetteZ4 => ((n' p : ℝ)) ^ 2) :=
            summable_of_ne_finset_zero (s := insert p₀ A) fun p hp => by
              rw [Finset.mem_insert, not_or] at hp
              dsimp [n', signedSubCochainZ4, singlePlaq2Int]; simp [hp.1, hp.2]
          have hsub_0 := projOperatorPlaqZ4_eq_zero_of_d2Z4_eq_zero
            (summable_sq_sub hh_sum hn'_l2)
            (fun c => by
              have hc1 := hd2 c
              have hc2 : (j c : ℝ) = d2Z4 (fun p => (n' p : ℝ)) c := by
                rw [hd2_n' c, d2Z4_eq_faces, d2Z4_eq_faces]; push_cast; rfl
              dsimp [h]; rw [d2Z4_eq_faces] at hc1 hc2 ⊢; linarith) q
          unfold projOperatorPlaqZ4 at hsub_0 ⊢
          have hs1 := summable_projOperatorPlaqZ4_term hh_sum q
          have hs2 := summable_projOperatorPlaqZ4_term hn'_l2 q
          have hrew : (fun p : PlaquetteZ4 => projPlaqZ4 p q * (h p - (n' p : ℝ))) =
              fun p => projPlaqZ4 p q * h p - projPlaqZ4 p q * (n' p : ℝ) := funext fun _ => by ring
          rw [hrew, Summable.tsum_sub hs1 hs2] at hsub_0
          linarith
        have hPn_norm : (∑' q : PlaquetteZ4, projOperatorPlaqZ4 h q ^ 2) =
            ∑ p₁ ∈ A, ∑ p₂ ∈ A, (n' p₁ : ℝ) * (n' p₂ : ℝ) * projPlaqZ4 p₁ p₂ := by
          simp_rw [hPh_eq_Pn]
          exact tsum_sq_projOperatorPlaqZ4_finset_eq A fun p hp => by
            have hne : p ≠ p₀ := fun h => hp (h ▸ hp₀A)
            dsimp [n', signedSubCochainZ4, singlePlaq2Int]; simp [hp, hne]
        have hAc_cases : A.card = 1 ∨ A.card = 2 := by
          have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨p₀, hp₀A⟩
          omega
        rcases hAc_cases with hc1 | hc2
        · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
          have hpz : p₀ = z := Finset.mem_singleton.mp (hz ▸ hp₀A)
          subst hpz
          rw [hz] at hPn_norm
          simp only [Finset.sum_singleton, projPlaqZ4_self] at hPn_norm
          have hn'0 : (n' p₀ : ℝ) ^ 2 = 4 := by
            dsimp [n', signedSubCochainZ4, singlePlaq2Int]
            simp only [hp₀A, ↓reduceIte, hs_eq_sgn]
            rcases hsgn with rfl | rfl <;> norm_num
          linarith
        · have her_card : (A.erase p₀).card = 1 := by
            rw [Finset.card_erase_of_mem hp₀A, hc2]
          obtain ⟨p₁, hp₁_eq⟩ := Finset.card_eq_one.mp her_card
          have hp₁_er : p₁ ∈ A.erase p₀ := by rw [hp₁_eq]; simp
          have hp₁_ne : p₁ ≠ p₀ := (Finset.mem_erase.mp hp₁_er).1
          have hA_pair : A = {p₀, p₁} := by
            rw [← Finset.insert_erase hp₀A, hp₁_eq]
          rw [hA_pair] at hPn_norm
          simp only [Finset.sum_pair hp₁_ne.symm, projPlaqZ4_self] at hPn_norm
          rw [projPlaqZ4_symm p₁ p₀] at hPn_norm
          have hn'0 : (n' p₀ : ℝ) = 2 * (sgn : ℝ) := by
            dsimp [n', signedSubCochainZ4, singlePlaq2Int]
            simp only [hp₀A, ↓reduceIte, hs_eq_sgn]; push_cast; ring
          have hn'1 : (n' p₁ : ℝ) = (s p₁ : ℝ) := by
            have hp₁A : p₁ ∈ A := (Finset.mem_erase.mp hp₁_er).2
            dsimp [n', signedSubCochainZ4, singlePlaq2Int]
            simp [hp₁A, hp₁_ne]
          have hsgn_sq : (sgn : ℝ) ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          have hs1_sq : (s p₁ : ℝ) ^ 2 = 1 := by
            rcases hs_pm p₁ with h1 | hm1
            · simp [h1]
            · simp [hm1]
          have habs_p : |projPlaqZ4 p₀ p₁| ≤ 7 / 64 :=
            le_trans (abs_projPlaqZ4_offDiag_le_contactTZ4 hp₁_ne.symm) contactTZ4_bounds.2
          have hprod_abs : |(sgn : ℝ) * (s p₁ : ℝ) * projPlaqZ4 p₀ p₁| ≤ 7 / 64 := by
            rw [abs_mul, abs_mul]
            have a1 : |(sgn : ℝ)| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
            have a2 : |(s p₁ : ℝ)| = 1 := by
              rcases hs_pm p₁ with h1 | hm1
              · simp [h1]
              · simp [hm1]
            rw [a1, a2, one_mul, one_mul]; exact habs_p
          have hlow := (abs_le.mp hprod_abs).1
          rw [hn'0, hn'1] at hPn_norm
          have hge2 : (2 : ℝ) ≤ ∑' q : PlaquetteZ4, projOperatorPlaqZ4 h q ^ 2 := by
            rw [hPn_norm]; nlinarith
          linarith
    · apply hno3
      refine ⟨insert p₀ A, n', ?_, ?_, ?_, hd2_n'⟩
      · rw [Finset.card_insert_of_notMem hp₀A]; omega
      · intro p hp
        rw [Finset.mem_insert, not_or] at hp
        dsimp [n', signedSubCochainZ4, singlePlaq2Int]; simp [hp.1, hp.2]
      · intro p hp
        dsimp [n', signedSubCochainZ4, singlePlaq2Int]
        rcases Finset.mem_insert.mp hp with rfl | hmA
        · simp [hp₀A, hsgn]
        · have hne : p ≠ p₀ := fun h => hp₀A (h ▸ hmA)
          simp [hmA, hne, hs_pm p]
  -- Step 3C: Deduce `V.card = 4` and `∀ c, j c = d2Z4 (signedSubCochainZ4 s V) c`:
  have hA_gap : ∀ A ∈ V.powerset,
      let jA (c : Cube3Z4) : ℤ := j c - d2Z4 (signedSubCochainZ4 s A) c
      ((3 / 4 : ℝ) ≤ ∑' q : PlaquetteZ4,
          projOperatorPlaqZ4 (fun p => h p - (signedSubCochainZ4 s A p : ℝ)) q ^ 2) ∨
      (A.card = 4 ∧ A = V ∧ ∀ c : Cube3Z4, jA c = 0) ∨
      (3 ≤ A.card ∧ (1 / 2 : ℝ) ≤ (∑' q : PlaquetteZ4,
          projOperatorPlaqZ4 (fun p => h p - (signedSubCochainZ4 s A p : ℝ)) q ^ 2) ∧
        ∃ (p₀ : PlaquetteZ4) (sgn : ℤ), (sgn = 1 ∨ sgn = -1) ∧
          ∀ c : Cube3Z4, (jA c : ℝ) = (sgn : ℝ) * d2Z4 (singlePlaq2 p₀) c) := by
    intro A hA jA
    have hvA_l2 : Summable (fun p : PlaquetteZ4 => ((signedSubCochainZ4 s A p : ℝ)) ^ 2) :=
      summable_of_ne_finset_zero (s := A) fun p hp => by unfold signedSubCochainZ4; simp [hp]
    have hwA_l2 : Summable (fun p : PlaquetteZ4 => (h p - (signedSubCochainZ4 s A p : ℝ)) ^ 2) :=
      summable_sq_sub hh_sum hvA_l2
    obtain ⟨C_A, hC_A⟩ := exists_finset_support_d2Z4_int (m := signedSubCochainZ4 s A) A fun p hp => by unfold signedSubCochainZ4; simp [hp]
    have hjA_supp : ∀ c ∉ C ∪ C_A, jA c = 0 := fun c hc => by
      rw [Finset.mem_union, not_or] at hc
      dsimp [jA]; rw [hj c hc.1, hC_A c hc.2]; omega
    have hd2_A : ∀ c : Cube3Z4,
        d2Z4 (fun p => h p - (signedSubCochainZ4 s A p : ℝ)) c = (jA c : ℝ) := fun c => by
      have h1 := hd2 c
      dsimp [jA]; rw [d2Z4_eq_faces] at h1 ⊢
      rw [d2Z4_eq_faces (signedSubCochainZ4 s A)]
      dsimp [h] at h1 ⊢; push_cast; linarith
    have hg := integer_current_projOperator_gap hwA_l2 hjA_supp hd2_A
    rcases hg.2 with h34 | h0 | h1
    · exact Or.inl h34
    · have hAc_le : A.card ≤ V.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
      have hAc4 : A.card = 4 := by
        by_contra hne4; exact hno_zero_res_le3 A hA (by omega) h0
      have hAV : A = V := Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp hA) (by omega)
      exact Or.inr (Or.inl ⟨hAc4, hAV, h0⟩)
    · have hAc3 : 3 ≤ A.card := by
        by_contra hlt3; exact hno_one_res_le2 A hA (by omega) h1
      have hnz : ∃ c : Cube3Z4, jA c ≠ 0 := by
        by_contra hall0
        rw [not_exists] at hall0
        have hall0' : ∀ c, jA c = 0 := fun c => not_not.mp (hall0 c)
        obtain ⟨p₀, sgn, hsgn, h1_eq⟩ := h1
        have hd2_0 : ∀ c : Cube3Z4, d2Z4 (singlePlaq2 p₀) c = 0 := fun c => by
          have hc := h1_eq c; rw [hall0' c] at hc
          rcases hsgn with rfl | rfl <;> simp at hc <;> linarith
        have hP0 : ∀ q, projOperatorPlaqZ4 (singlePlaq2 p₀) q = 0 :=
          projOperatorPlaqZ4_eq_zero_of_d2Z4_eq_zero (summable_sq_singlePlaq2 p₀) hd2_0
        have hhalf := tsum_sq_projPlaqZ4_eq_half p₀
        have hP_col : ∀ q, projOperatorPlaqZ4 (singlePlaq2 p₀) q = projPlaqZ4 q p₀ := fun q => by
          rw [projOperatorPlaqZ4_finset_eq {p₀} (fun p hp => by
            rw [Finset.mem_singleton] at hp; dsimp [singlePlaq2]; simp [hp])]
          rw [Finset.sum_singleton]; dsimp [singlePlaq2]; simp
        simp_rw [← hP_col, hP0] at hhalf
        norm_num at hhalf
      exact Or.inr (Or.inr ⟨hAc3, hg.1 hnz, h1⟩)
  have hfair_eq := sum_powerset_projOperator_fair_coin hh_sum V (fun p _ => hs_pm p)
  have hsum_pow_lt :
      (∑ A ∈ V.powerset,
        ∑' q : PlaquetteZ4,
          projOperatorPlaqZ4 (fun p => h p - (signedSubCochainZ4 s A p : ℝ)) q ^ 2) <
      ((2 : ℝ) ^ V.card) * (141 / 200) := by
    rw [hfair_eq]; exact mul_lt_mul_of_pos_left hV_lt (by positivity)
  have hk4_and_j_eq : V.card = 4 ∧ ∀ c : Cube3Z4, j c = d2Z4 (signedSubCochainZ4 s V) c := by
    classical
    by_contra hnot_both
    have hnot_zero : ∀ A ∈ V.powerset,
        ¬(A.card = 4 ∧ A = V ∧ ∀ c : Cube3Z4, j c - d2Z4 (signedSubCochainZ4 s A) c = 0) := by
      rintro A _ ⟨hc4, rfl, h0⟩
      exact hnot_both ⟨hc4, fun c => by have := h0 c; omega⟩
    let E_A (A : Finset PlaquetteZ4) : ℝ :=
      ∑' q : PlaquetteZ4,
        projOperatorPlaqZ4 (fun p => h p - (signedSubCochainZ4 s A p : ℝ)) q ^ 2
    let Bad : Finset (Finset PlaquetteZ4) :=
      V.powerset.filter fun A =>
        ∃ (p₀ : PlaquetteZ4) (sgn : ℤ), (sgn = 1 ∨ sgn = -1) ∧
          ∀ c : Cube3Z4,
            ((j c - d2Z4 (signedSubCochainZ4 s A) c : ℤ) : ℝ) =
              (sgn : ℝ) * d2Z4 (singlePlaq2 p₀) c
    have hBad_props : ∀ A ∈ V.powerset,
        (A ∈ Bad → 3 ≤ A.card ∧ (1 / 2 : ℝ) ≤ E_A A) ∧
        (A ∉ Bad → (3 / 4 : ℝ) ≤ E_A A) := by
      intro A hA
      rcases hA_gap A hA with h34 | h0 | ⟨hc3, h12, h1⟩
      · refine ⟨fun hB => ?_, fun _ => h34⟩
        have h1' := (Finset.mem_filter.mp hB).2
        have hc3' : 3 ≤ A.card := by
          by_contra hlt3; exact hno_one_res_le2 A hA (by omega) h1'
        exact ⟨hc3', by linarith⟩
      · exact absurd h0 (hnot_zero A hA)
      · exact ⟨fun _ => ⟨hc3, h12⟩, fun hnotB => absurd (Finset.mem_filter.mpr ⟨hA, h1⟩) hnotB⟩
    have hBad_card_bound : 8 * Bad.card ≤ 2 ^ V.card := by
      have hk_cases : V.card ≤ 2 ∨ V.card = 3 ∨ V.card = 4 := by omega
      rcases hk_cases with hle2 | hk3 | hk4
      · have hBad_empty : Bad = ∅ := by
          ext A; simp only [Finset.notMem_empty, iff_false]
          intro hB
          have hA : A ∈ V.powerset := (Finset.mem_filter.mp hB).1
          have hc3 := ((hBad_props A hA).1 hB).1
          have hle := Finset.card_le_card (Finset.mem_powerset.mp hA)
          omega
        rw [hBad_empty, Finset.card_empty, Nat.mul_zero]; exact Nat.zero_le _
      · have hBad_sub : Bad ⊆ {V} := by
          intro A hB
          have hA : A ∈ V.powerset := (Finset.mem_filter.mp hB).1
          have hc3 := ((hBad_props A hA).1 hB).1
          have hAV := Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp hA) (by omega)
          exact Finset.mem_singleton.mpr hAV
        have hle1 : Bad.card ≤ 1 := le_trans (Finset.card_le_card hBad_sub) (by simp)
        rw [hk3]; omega
      · let Bad3 := Bad.filter fun A => A.card = 3
        have hBad3_le1 : Bad3.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro A₁ hB1 A₂ hB2
          by_contra hne12
          have hm1 := Finset.mem_filter.mp hB1
          have hm2 := Finset.mem_filter.mp hB2
          have hA1_sub : A₁ ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hm1.1).1
          have hA2_sub : A₂ ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hm2.1).1
          obtain ⟨p₁, sgn₁, hsgn₁, hr1⟩ := (Finset.mem_filter.mp hm1.1).2
          obtain ⟨p₂, sgn₂, hsgn₂, hr2⟩ := (Finset.mem_filter.mp hm2.1).2
          have hex_q1 : ∃ q₁ ∈ A₁, q₁ ∉ A₂ := by
            by_contra hall; rw [not_exists] at hall
            have hsub : A₁ ⊆ A₂ := fun x hx => not_not.mp (not_and.mp (hall x) hx)
            exact hne12 (Finset.eq_of_subset_of_card_le hsub (by omega))
          have hex_q2 : ∃ q₂ ∈ A₂, q₂ ∉ A₁ := by
            by_contra hall; rw [not_exists] at hall
            have hsub : A₂ ⊆ A₁ := fun x hx => not_not.mp (not_and.mp (hall x) hx)
            exact hne12 (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          obtain ⟨q₁, hq₁A1, hq₁_notA2⟩ := hex_q1
          obtain ⟨q₂, hq₂A2, hq₂_notA1⟩ := hex_q2
          have hq12_ne : q₁ ≠ q₂ := fun h => hq₁_notA2 (h ▸ hq₂A2)
          have hA1_union : insert q₂ A₁ = V := by
            refine Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hA2_sub hq₂A2, hA1_sub⟩) ?_
            rw [Finset.card_insert_of_notMem hq₂_notA1, hm1.2, hk4]
          have hA2_union : insert q₁ A₂ = V := by
            refine Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hA1_sub hq₁A1, hA2_sub⟩) ?_
            rw [Finset.card_insert_of_notMem hq₁_notA2, hm2.2, hk4]
          have hdiff_supp : ∀ p : PlaquetteZ4, p ≠ q₁ → p ≠ q₂ →
              signedSubCochainZ4 s A₁ p = signedSubCochainZ4 s A₂ p := by
            intro p hp1 hp2
            by_cases hpV : p ∈ V
            · have hpA1 : p ∈ A₁ :=
                (Finset.mem_insert.mp (hA1_union.symm ▸ hpV)).resolve_left hp2
              have hpA2 : p ∈ A₂ :=
                (Finset.mem_insert.mp (hA2_union.symm ▸ hpV)).resolve_left hp1
              simp [signedSubCochainZ4, hpA1, hpA2]
            · have hn1 : p ∉ A₁ := fun m => hpV (hA1_sub m)
              have hn2 : p ∉ A₂ := fun m => hpV (hA2_sub m)
              simp [signedSubCochainZ4, hn1, hn2]
          let n₁ (p : PlaquetteZ4) : ℤ := signedSubCochainZ4 s A₁ p + sgn₁ * singlePlaq2Int p₁ p
          let n₂ (p : PlaquetteZ4) : ℤ := signedSubCochainZ4 s A₂ p + sgn₂ * singlePlaq2Int p₂ p
          let m (p : PlaquetteZ4) : ℤ := n₁ p - n₂ p
          have hd2_n1 : ∀ c : Cube3Z4, j c = d2Z4 n₁ c := fun c => by
            have hr := hr1 c; rw [← hd2_single_cast p₁ c] at hr
            have hint : j c - d2Z4 (signedSubCochainZ4 s A₁) c = sgn₁ * d2Z4 (singlePlaq2Int p₁) c := by
              exact_mod_cast hr
            have hadd : d2Z4 n₁ c = d2Z4 (signedSubCochainZ4 s A₁) c + sgn₁ * d2Z4 (singlePlaq2Int p₁) c := by
              rw [d2Z4_eq_faces, d2Z4_eq_faces, d2Z4_eq_faces]; dsimp [n₁]; ring
            omega
          have hd2_n2 : ∀ c : Cube3Z4, j c = d2Z4 n₂ c := fun c => by
            have hr := hr2 c; rw [← hd2_single_cast p₂ c] at hr
            have hint : j c - d2Z4 (signedSubCochainZ4 s A₂) c = sgn₂ * d2Z4 (singlePlaq2Int p₂) c := by
              exact_mod_cast hr
            have hadd : d2Z4 n₂ c = d2Z4 (signedSubCochainZ4 s A₂) c + sgn₂ * d2Z4 (singlePlaq2Int p₂) c := by
              rw [d2Z4_eq_faces, d2Z4_eq_faces, d2Z4_eq_faces]; dsimp [n₂]; ring
            omega
          have hd2_m : ∀ c : Cube3Z4, d2Z4 m c = 0 := fun c => by
            have h1 := hd2_n1 c; have h2 := hd2_n2 c
            have hsub : d2Z4 m c = d2Z4 n₁ c - d2Z4 n₂ c := by
              rw [d2Z4_eq_faces, d2Z4_eq_faces, d2Z4_eq_faces]; dsimp [m]; ring
            omega
          let S4 : Finset PlaquetteZ4 := {q₁, q₂, p₁, p₂}
          have hS4_card : S4.card ≤ 4 := by
            dsimp [S4]
            exact le_trans (Finset.card_insert_le _ _)
              (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
                (Nat.succ_le_succ Finset.card_le_two)))
          have hm_supp : ∀ p ∉ S4, m p = 0 := fun p hp => by
            dsimp [S4] at hp
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
            dsimp [m, n₁, n₂, singlePlaq2Int]
            rw [hdiff_supp p hp.1 hp.2.1]; simp [hp.2.2.1, hp.2.2.2]
          have hm_zero : ∀ p : PlaquetteZ4, m p = 0 := by
            by_contra hnz; rw [not_forall] at hnz
            have h6 := six_le_card_support_of_d2Z4_eq_zero hm_supp hd2_m hnz
            have h6_S4 : 6 ≤ S4.card := le_trans h6 (Finset.card_filter_le _ _)
            omega
          have hmq1 := hm_zero q₁
          have hmq2 := hm_zero q₂
          dsimp [m, n₁, n₂, signedSubCochainZ4, singlePlaq2Int] at hmq1 hmq2
          simp only [hq₁A1, hq₁_notA2, hq₂A2, hq₂_notA1, ↓reduceIte] at hmq1 hmq2
          have hq1_in : q₁ = p₁ ∨ q₁ = p₂ := by
            by_contra hnot; rw [not_or] at hnot
            simp only [hnot.1, hnot.2, ↓reduceIte] at hmq1
            rcases hs_pm q₁ with h1 | hm1 <;> omega
          have hq2_in : q₂ = p₁ ∨ q₂ = p₂ := by
            by_contra hnot; rw [not_or] at hnot
            simp only [hnot.1, hnot.2, ↓reduceIte] at hmq2
            rcases hs_pm q₂ with h1 | hm1 <;> omega
          rcases hq1_in with rfl | hq1_p2
          · have hp2_eq : q₂ = p₂ := hq2_in.resolve_left hq12_ne.symm
            subst hp2_eq
            simp only [↓reduceIte, hq12_ne] at hmq1
            apply hno3
            refine ⟨A₁.erase q₁, n₁, ?_, ?_, ?_, hd2_n1⟩
            · rw [Finset.card_erase_of_mem hq₁A1, hm1.2]; omega
            · intro p hp
              rw [Finset.mem_erase, not_and_or, not_ne_iff] at hp
              dsimp [n₁, signedSubCochainZ4, singlePlaq2Int]
              rcases hp with rfl | hnA1
              · simp [hq₁A1]; omega
              · have hne : p ≠ q₁ := fun h => hnA1 (h ▸ hq₁A1)
                simp [hnA1, hne]
            · intro p hp
              obtain ⟨hne, hmA1⟩ := Finset.mem_erase.mp hp
              dsimp [n₁, signedSubCochainZ4, singlePlaq2Int]
              simp [hmA1, hne, hs_pm p]
          · have hp1_eq : q₂ = p₁ := hq2_in.resolve_right (fun h => hq12_ne (hq1_p2.trans h.symm))
            subst hq1_p2 hp1_eq
            simp only [↓reduceIte, hq12_ne.symm] at hmq2
            have hsgn1_eq : sgn₁ = s q₂ := by omega
            have hn1_eq_vV : n₁ = signedSubCochainZ4 s V := by
              funext p; rw [← hA1_union]
              dsimp [n₁, signedSubCochainZ4, singlePlaq2Int]
              by_cases hpq2 : p = q₂
              · subst hpq2; simp [hq₂_notA1, hsgn1_eq]
              · simp [hpq2]
            exact hnot_both ⟨hk4, fun c => by rw [hd2_n1 c, hn1_eq_vV]⟩
        have hBad_sub : Bad ⊆ Bad3 ∪ {V} := by
          intro A hB
          have hA : A ∈ V.powerset := (Finset.mem_filter.mp hB).1
          have hc3 := ((hBad_props A hA).1 hB).1
          have hle4 := Finset.card_le_card (Finset.mem_powerset.mp hA)
          by_cases hc_eq3 : A.card = 3
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB, hc_eq3⟩)
          · have hAV := Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp hA) (by omega)
            exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hAV)
        have hBad_le2 : Bad.card ≤ 2 := by
          calc Bad.card ≤ (Bad3 ∪ {V}).card := Finset.card_le_card hBad_sub
            _ ≤ Bad3.card + ({V} : Finset _).card := Finset.card_union_le _ _
            _ ≤ 1 + 1 := add_le_add hBad3_le1 (by simp)
        rw [hk4]; omega
    have hsum_ge : ((2 : ℝ) ^ V.card) * (23 / 32) ≤ ∑ A ∈ V.powerset, E_A A := by
      have hBad_sub : Bad ⊆ V.powerset := Finset.filter_subset _ _
      rw [← Finset.sum_sdiff hBad_sub]
      have h1 : ((V.powerset \ Bad).card : ℝ) * (3 / 4) ≤ ∑ A ∈ V.powerset \ Bad, E_A A := by
        have h := Finset.sum_le_sum fun A hA =>
          (hBad_props A (Finset.mem_sdiff.mp hA).1).2 (Finset.mem_sdiff.mp hA).2
        simpa [Finset.sum_const, nsmul_eq_mul] using h
      have h2 : (Bad.card : ℝ) * (1 / 2) ≤ ∑ A ∈ Bad, E_A A := by
        have h := Finset.sum_le_sum fun A hB =>
          ((hBad_props A (hBad_sub hB)).1 hB).2
        simpa [Finset.sum_const, nsmul_eq_mul] using h
      have hcards : (V.powerset \ Bad).card + Bad.card = 2 ^ V.card := by
        rw [Finset.card_sdiff_add_card_eq_card hBad_sub, Finset.card_powerset]
      have hc_real : ((V.powerset \ Bad).card : ℝ) + (Bad.card : ℝ) = (2 : ℝ) ^ V.card := by
        exact_mod_cast hcards
      have hbad_real : 8 * (Bad.card : ℝ) ≤ (2 : ℝ) ^ V.card := by
        exact_mod_cast hBad_card_bound
      nlinarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ V.card := by positivity
    dsimp [E_A] at hsum_ge
    nlinarith
  -- Step 3D: Apply `exists_le_three_faces_of_four_faces_gram_lt`:
  rcases hk4_and_j_eq with ⟨hk4, hj_eq_vV⟩
  let v := signedSubCochainZ4 s V
  have hv_l2 : Summable (fun p : PlaquetteZ4 => (v p : ℝ) ^ 2) :=
    summable_of_ne_finset_zero (s := V) fun p hp => by dsimp [v, signedSubCochainZ4]; simp [hp]
  have h2h_v_l2 : Summable (fun p : PlaquetteZ4 => (2 * h p - (v p : ℝ)) ^ 2) :=
    summable_sq_sub ((hh_sum.mul_left 4).congr fun p => by ring) hv_l2
  have hP2h_eq_Pv : ∀ q : PlaquetteZ4,
      projOperatorPlaqZ4 (fun p => 2 * h p - (v p : ℝ)) q =
        projOperatorPlaqZ4 (fun p => (v p : ℝ)) q := by
    intro q
    have hsub0 := projOperatorPlaqZ4_eq_zero_of_d2Z4_eq_zero
      (summable_sq_sub h2h_v_l2 hv_l2)
      (fun c => by
        have hc1 := hd2 c
        have hc2 : (j c : ℝ) = d2Z4 (fun p => (v p : ℝ)) c := by
          rw [hj_eq_vV c, d2Z4_eq_faces, d2Z4_eq_faces]; push_cast; rfl
        dsimp [h] at hc1 ⊢
        rw [d2Z4_eq_faces] at hc1 hc2 ⊢; linarith) q
    unfold projOperatorPlaqZ4 at hsub0 ⊢
    have hs1 := summable_projOperatorPlaqZ4_term h2h_v_l2 q
    have hs2 := summable_projOperatorPlaqZ4_term hv_l2 q
    have hrew : (fun p : PlaquetteZ4 => projPlaqZ4 p q * ((2 * h p - (v p : ℝ)) - (v p : ℝ))) =
        fun p => projPlaqZ4 p q * (2 * h p - (v p : ℝ)) - projPlaqZ4 p q * (v p : ℝ) :=
      funext fun _ => by ring
    rw [hrew, Summable.tsum_sub hs1 hs2] at hsub0
    linarith
  have hPv_lt : (∑' q : PlaquetteZ4, projOperatorPlaqZ4 (fun p => (v p : ℝ)) q ^ 2) < 41 / 50 := by
    simp_rw [← hP2h_eq_Pv]
    dsimp [v] at *
    rw [hk4] at hV_lt; push_cast at hV_lt
    linarith
  exact hno3 (exists_le_three_faces_of_four_faces_gram_lt hk4
    (fun p hp => by dsimp [v, signedSubCochainZ4]; simp [hp])
    (fun p hp => by dsimp [v, signedSubCochainZ4]; simp [hp, hs_pm p])
    hj_eq_vV hPv_lt)



/-! ## Section 4: Unified Virial Estimate, Zero-Current Bootstrap & All-Amplitude Cartan Stationary Gap -/

/-- For every `x ∈ [-π, π]`, `|x| + sin |x| ≤ π`. -/
theorem abs_add_sin_le_pi_of_abs_le {x : ℝ} (hx : |x| ≤ Real.pi) :
    |x| + Real.sin |x| ≤ Real.pi := by
  let u : ℝ := Real.pi - |x|
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hsin : Real.sin |x| = Real.sin u := by
    have heq : |x| = Real.pi - u := by dsimp [u]; ring
    rw [heq, Real.sin_pi_sub]
  linarith [(trig_taylor_bounds_of_nonneg hu).1]

/-- **Sharp Pointwise Trigonometric Virial Lower Bound**:
For every `x ∈ [-π, π]` and every `0 ≤ c ≤ 1 / 3`,
`(2 / π) |x - sin x| + c x sin x ≤ 1 - cos x`. -/
theorem one_sub_cos_ge_virial {x c : ℝ} (hx : |x| ≤ Real.pi) (_hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 3) :
    (2 / Real.pi) * |x - Real.sin x| + c * x * Real.sin x ≤ 1 - Real.cos x := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  let y : ℝ := |x|
  have hy0 : 0 ≤ y := abs_nonneg x
  have hy1 : y ≤ Real.pi := hx
  have hcos_eq : Real.cos x = Real.cos y := (Real.cos_abs x).symm
  have hxsin_eq : x * Real.sin x = y * Real.sin y := by
    dsimp [y]
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.sin_neg]; ring
  have habs_sub : |x - Real.sin x| = y - Real.sin y := by
    have h1 : |x - Real.sin x| = |y - Real.sin y| := by
      dsimp [y]
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, ← abs_neg]
        congr 1; ring
    rw [h1, abs_of_nonneg (by linarith [(trig_taylor_bounds_of_nonneg hy0).1])]
  rw [habs_sub, show c * x * Real.sin x = c * (x * Real.sin x) by ring, hxsin_eq, hcos_eq]
  have hsin_nn : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0 hy1
  have hys_nn : 0 ≤ y * Real.sin y := mul_nonneg hy0 hsin_nn
  have hc_le : c * (y * Real.sin y) ≤ (1 / 3) * (y * Real.sin y) :=
    mul_le_mul_of_nonneg_right hc1 hys_nn
  suffices hmain : (6 / Real.pi) * (y - Real.sin y) + y * Real.sin y ≤ 3 * (1 - Real.cos y) by
    have h26 : (2 / Real.pi) * (y - Real.sin y) = (1 / 3 : ℝ) * ((6 / Real.pi) * (y - Real.sin y)) := by
      ring
    rw [h26]
    linarith
  by_cases hhalf : y ≤ Real.pi / 2
  · have h6pi_ge : 0 ≤ 6 / Real.pi - y := by
      rw [sub_nonneg, le_div_iff₀ hpi_pos]; nlinarith
    have ht := trig_taylor_bounds_of_nonneg hy0
    have hsin_lb := ht.2.2.1
    have hcos_ub := ht.2.2.2.1
    have hmul_sin : (6 / Real.pi - y) * (y - y ^ 3 / 6) ≤ (6 / Real.pi - y) * Real.sin y :=
      mul_le_mul_of_nonneg_left hsin_lb h6pi_ge
    have hrew1 : (6 / Real.pi) * (y - Real.sin y) + y * Real.sin y =
        (6 / Real.pi) * y - (6 / Real.pi - y) * Real.sin y := by ring
    have hrew2 : (6 / Real.pi) * y - (6 / Real.pi - y) * (y - y ^ 3 / 6) =
        y ^ 2 + (y / Real.pi) * y ^ 2 - y ^ 4 / 6 := by
      field_simp [hpi_ne]; ring
    have hy_div : y / Real.pi ≤ 1 / 2 := (div_le_iff₀ hpi_pos).mpr (by linarith)
    have hy3_le : (y / Real.pi) * y ^ 2 ≤ (1 / 2) * y ^ 2 :=
      mul_le_mul_of_nonneg_right hy_div (sq_nonneg y)
    have hy4_nn : 0 ≤ y ^ 4 := by positivity
    linarith
  · rw [not_le] at hhalf
    let u : ℝ := Real.pi - y
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu_half : u < Real.pi / 2 := by dsimp [u]; linarith
    have hy_eq : y = Real.pi - u := by dsimp [u]; ring
    have hcos_y : Real.cos y = -Real.cos u := by rw [hy_eq, Real.cos_pi_sub]
    have hsin_y : Real.sin y = Real.sin u := by rw [hy_eq, Real.sin_pi_sub]
    let a : ℝ := Real.pi - 6 / Real.pi
    have hdiff_eq :
        3 * (1 - Real.cos y) - ((6 / Real.pi) * (y - Real.sin y) + y * Real.sin y) =
        3 * (Real.cos u - 1) + (6 / Real.pi) * u + (u - a) * Real.sin u := by
      rw [hcos_y, hsin_y, hy_eq]
      dsimp [a]; field_simp [hpi_ne]; ring
    suffices hnn : 0 ≤ 3 * (Real.cos u - 1) + (6 / Real.pi) * u + (u - a) * Real.sin u by
      linarith
    have ht := trig_taylor_bounds_of_nonneg hu0
    by_cases hua : u ≤ a
    · have hsin_ub : (a - u) * Real.sin u ≤ (a - u) * u :=
        mul_le_mul_of_nonneg_left ht.1 (by linarith)
      have hcos_lb := ht.2.1
      have hpoly : -(3 / 2 : ℝ) * u ^ 2 + (6 / Real.pi) * u - (a - u) * u =
          u * ((6 / Real.pi - a) - u / 2) := by ring
      have hcoef_ge : 15 / Real.pi - (3 / 2) * Real.pi ≤ (6 / Real.pi - a) - u / 2 := by
        have h1 : (6 / Real.pi - a) - a / 2 = 15 / Real.pi - (3 / 2) * Real.pi := by
          dsimp [a]; ring
        linarith
      have h15_pos : 0 ≤ 15 / Real.pi - (3 / 2) * Real.pi := by
        rw [sub_nonneg, le_div_iff₀ hpi_pos]; nlinarith
      have hprod_nn : 0 ≤ u * ((6 / Real.pi - a) - u / 2) :=
        mul_nonneg hu0 (le_trans h15_pos hcoef_ge)
      linarith
    · rw [not_le] at hua
      have ha_lb : (1229 / 1000 : ℝ) < a := by
        dsimp [a]
        have hd : 6 / Real.pi < 6 / 3.14 :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
        linarith
      have h6a_lb : (6781 / 10000 : ℝ) < 6 / Real.pi - a := by
        have hrew : 6 / Real.pi - a = 12 / Real.pi - Real.pi := by dsimp [a]; ring
        rw [hrew]
        have hd : 12 / 3.1416 < 12 / Real.pi :=
          div_lt_div_of_pos_left (by norm_num) hpi_pos hpi_lt
        linarith
      have hu_lb : (1229 / 1000 : ℝ) ≤ u := le_of_lt (lt_trans ha_lb hua)
      have hu_ub : u ≤ 15708 / 10000 := by linarith
      have hsin_lb : (u - a) * (u - u ^ 3 / 6) ≤ (u - a) * Real.sin u :=
        mul_le_mul_of_nonneg_left ht.2.2.1 (by linarith)
      have hcos_lb := ht.2.2.2.2.2
      have hpoly :
          3 * (-u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) + (6 / Real.pi) * u +
            (u - a) * (u - u ^ 3 / 6) =
          u * ((6 / Real.pi - a) + ((a / 6) * u ^ 2 - u / 2) - u ^ 3 / 24 - u ^ 5 / 240) := by
        ring
      have ha_u2 : (1229 / 6000 : ℝ) * u ^ 2 ≤ (a / 6) * u ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
      have hquad :
          (1229 / 6000 : ℝ) * (1229 / 1000) ^ 2 - (1229 / 1000) / 2 ≤
            (1229 / 6000 : ℝ) * u ^ 2 - u / 2 := by
        have hfac : ((1229 / 6000 : ℝ) * u ^ 2 - u / 2) -
            ((1229 / 6000 : ℝ) * (1229 / 1000) ^ 2 - (1229 / 1000) / 2) =
            (u - 1229 / 1000) * ((1229 / 6000) * (u + 1229 / 1000) - 1 / 2) := by ring
        have hnn_fac : 0 ≤ (u - 1229 / 1000) * ((1229 / 6000) * (u + 1229 / 1000) - 1 / 2) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hu3 : u ^ 3 ≤ (15708 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ hu0 hu_ub 3
      have hu5 : u ^ 5 ≤ (15708 / 10000 : ℝ) ^ 5 := pow_le_pow_left₀ hu0 hu_ub 5
      have hbrack : 0 ≤ (6 / Real.pi - a) + ((a / 6) * u ^ 2 - u / 2) - u ^ 3 / 24 - u ^ 5 / 240 := by
        linarith
      have hprod_nn : 0 ≤ u * ((6 / Real.pi - a) + ((a / 6) * u ^ 2 - u / 2) - u ^ 3 / 24 - u ^ 5 / 240) :=
        mul_nonneg hu0 hbrack
      linarith

/-- Pointwise virial bound on a selected plaquette `p ∈ W` with signed angle `x = n_p θ_p`. -/
private theorem virial_selected_pointwise_le
    {x ζ c z_sel B : ℝ}
    (hx : |x| ≤ Real.pi) (hζ : 0 < ζ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 3)
    (hz_nn : 0 ≤ z_sel) (hB0 : 0 ≤ B)
    (hB1 : B ≤ (4 / Real.pi) * max (z_sel / ζ - 1) 0) :
    (2 / (Real.pi * ζ)) * z_sel * (x - Real.sin x) + B * Real.sin x + c * x * Real.sin x ≤
      (1 - Real.cos x) + 2 * max (z_sel / ζ - 1) 0 ∧
    4 * (z_sel / ζ) - 2 * max (z_sel / ζ - 1) 0 =
      min (4 * (z_sel / ζ)) (2 + 2 * (z_sel / ζ)) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hζ_ne : ζ ≠ 0 := ne_of_gt hζ
  have hu_nn : 0 ≤ z_sel / ζ := div_nonneg hz_nn (le_of_lt hζ)
  have hv := one_sub_cos_ge_virial hx hc0 hc1
  by_cases hu1 : z_sel / ζ ≤ 1
  · have hmax : max (z_sel / ζ - 1) 0 = 0 := max_eq_right (by linarith)
    rw [hmax] at hB1 ⊢
    have hB_eq : B = 0 := le_antisymm (by linarith) hB0
    refine ⟨?_, ?_⟩
    · rw [hB_eq, zero_mul, add_zero, mul_zero, add_zero]
      have hrew : (2 / (Real.pi * ζ)) * z_sel * (x - Real.sin x) =
          (z_sel / ζ) * ((2 / Real.pi) * (x - Real.sin x)) := by
        field_simp [hpi_ne, hζ_ne]
      rw [hrew]
      have hle_abs : (z_sel / ζ) * ((2 / Real.pi) * (x - Real.sin x)) ≤
          (2 / Real.pi) * |x - Real.sin x| := by
        calc (z_sel / ζ) * ((2 / Real.pi) * (x - Real.sin x))
            ≤ (z_sel / ζ) * ((2 / Real.pi) * |x - Real.sin x|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) hu_nn
          _ ≤ 1 * ((2 / Real.pi) * |x - Real.sin x|) :=
              mul_le_mul_of_nonneg_right hu1 (by positivity)
          _ = (2 / Real.pi) * |x - Real.sin x| := one_mul _
      linarith
    · rw [mul_zero, sub_zero, min_eq_left (by linarith)]
  · rw [not_le] at hu1
    let δ : ℝ := z_sel / ζ - 1
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hmax : max (z_sel / ζ - 1) 0 = δ := max_eq_left (le_of_lt hδ_pos)
    rw [hmax] at hB1 ⊢
    refine ⟨?_, ?_⟩
    · have hsplit : (2 / (Real.pi * ζ)) * z_sel * (x - Real.sin x) =
          (2 / Real.pi) * (x - Real.sin x) + (2 / Real.pi) * δ * (x - Real.sin x) := by
        dsimp [δ]; field_simp [hpi_ne, hζ_ne]; ring
      rw [hsplit]
      have h1 : (2 / Real.pi) * (x - Real.sin x) + c * x * Real.sin x ≤ 1 - Real.cos x := by
        have habs : (2 / Real.pi) * (x - Real.sin x) ≤ (2 / Real.pi) * |x - Real.sin x| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        linarith
      have h2 : (2 / Real.pi) * δ * (x - Real.sin x) + B * Real.sin x ≤ 2 * δ := by
        rcases lt_or_ge x 0 with hx_neg | hx_nn
        · let y : ℝ := -x
          have hy0 : 0 ≤ y := by dsimp [y]; linarith
          have hy1 : y ≤ Real.pi := by
            have h := hx; rw [abs_of_neg hx_neg] at h; dsimp [y]; exact h
          have hsub_np : x - Real.sin x ≤ 0 := by
            have heq : x - Real.sin x = -(y - Real.sin y) := by
              have hxy : x = -y := by dsimp [y]; ring
              rw [hxy, Real.sin_neg]; ring
            rw [heq]; linarith [(trig_taylor_bounds_of_nonneg hy0).1]
          have hsin_np : Real.sin x ≤ 0 := by
            have hxy : x = -y := by dsimp [y]; ring
            rw [hxy, Real.sin_neg]
            linarith [Real.sin_nonneg_of_nonneg_of_le_pi hy0 hy1]
          have ht1 : (2 / Real.pi) * δ * (x - Real.sin x) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub_np
          have ht2 : B * Real.sin x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB0 hsin_np
          linarith
        · have hx_le_pi : x ≤ Real.pi := by
            have h := hx; rwa [abs_of_nonneg hx_nn] at h
          have hsin_nn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx_nn hx_le_pi
          have hB_sin : B * Real.sin x ≤ ((4 / Real.pi) * δ) * Real.sin x :=
            mul_le_mul_of_nonneg_right hB1 hsin_nn
          have hcomb : (2 / Real.pi) * δ * (x - Real.sin x) + ((4 / Real.pi) * δ) * Real.sin x =
              ((2 / Real.pi) * δ) * (x + Real.sin x) := by ring
          have hsum_pi : x + Real.sin x ≤ Real.pi := by
            have h := abs_add_sin_le_pi_of_abs_le hx
            rwa [abs_of_nonneg hx_nn] at h
          have hprod : ((2 / Real.pi) * δ) * (x + Real.sin x) ≤ ((2 / Real.pi) * δ) * Real.pi :=
            mul_le_mul_of_nonneg_left hsum_pi (by positivity)
          have hcancel : ((2 / Real.pi) * δ) * Real.pi = 2 * δ := by field_simp [hpi_ne]
          linarith
      linarith
    · rw [min_eq_right (by linarith)]
      dsimp [δ]; ring

/-- Orthogonal contraction `∑' p, ((I - P) ω)_p² ≤ ∑' p, ω_p²` on `ℓ²(P(ℤ⁴))`. -/
theorem tsum_sq_closedProjOperatorPlaqZ4_le {ω : PlaquetteZ4 → ℝ}
    (hω : Summable (fun p => ω p ^ 2)) :
    (∑' p : PlaquetteZ4, closedProjOperatorPlaqZ4 ω p ^ 2) ≤ ∑' p : PlaquetteZ4, ω p ^ 2 := by
  have he_l2 := summable_sq_closedProjOperatorPlaqZ4 hω
  have hc_l2 := (summable_sq_projOperatorPlaqZ4 hω).1
  have horth := tsum_mul_eq_zero_of_d2Z4_eq_zero_of_d1StarZ4_eq_zero
    he_l2 hc_l2 (d2Z4_closedProjOperatorPlaqZ4 hω) (d1StarZ4_projOperatorPlaqZ4 hω)
  have hcs := (tsum_mul_abs_le_sqrt_tsum_sq he_l2 hc_l2).2.1
  have hpt : (fun p : PlaquetteZ4 => ω p ^ 2) =
      fun p => (closedProjOperatorPlaqZ4 ω p ^ 2 + projOperatorPlaqZ4 ω p ^ 2) +
        2 * (closedProjOperatorPlaqZ4 ω p * projOperatorPlaqZ4 ω p) := by
    funext p; unfold closedProjOperatorPlaqZ4; ring
  have hpyth : (∑' p : PlaquetteZ4, ω p ^ 2) =
      (∑' p : PlaquetteZ4, closedProjOperatorPlaqZ4 ω p ^ 2) +
        ∑' p : PlaquetteZ4, projOperatorPlaqZ4 ω p ^ 2 := by
    rw [hpt, Summable.tsum_add (he_l2.add hc_l2) (hcs.mul_left 2),
        Summable.tsum_add he_l2 hc_l2, tsum_mul_left, horth, mul_zero, add_zero]
  have hc_nn : 0 ≤ ∑' p : PlaquetteZ4, projOperatorPlaqZ4 ω p ^ 2 :=
    tsum_nonneg fun _ => sq_nonneg _
  linarith

/-- Symmetry of `projOperatorPlaqZ4` against any finitely supported cochain `v`. -/
theorem tsum_finset_projOperatorPlaqZ4_mul
    {v ω : PlaquetteZ4 → ℝ} (W : Finset PlaquetteZ4)
    (hv : ∀ p ∉ W, v p = 0) (hω : Summable (fun p => ω p ^ 2)) :
    (∑' q : PlaquetteZ4, projOperatorPlaqZ4 v q * ω q) =
      ∑ p ∈ W, v p * projOperatorPlaqZ4 ω p := by
  have hpt : (fun q : PlaquetteZ4 => projOperatorPlaqZ4 v q * ω q) =
      fun q => ∑ p ∈ W, v p * (projPlaqZ4 q p * ω q) := by
    funext q
    rw [projOperatorPlaqZ4_finset_eq W hv q, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hpt, Summable.tsum_finsetSum fun p _ => (summable_projOperatorPlaqZ4_term hω p).mul_left (v p)]
  exact Finset.sum_congr rfl fun p _ => tsum_mul_left

/-- **Master Signed-Support Virial Action Lower Bound on `ℤ⁴`**:
For any principal plaquette cochain `θ` (`|θ_p| ≤ π`) with integer current `d₂(θ / 2π) = j = d₂ n`
realized by a `±1` cochain `n` on `W : Finset PlaquetteZ4`, and any `ζ > 0`, `0 ≤ c ≤ 1 / 3`
satisfying the off-support projector cap `∀ q ∉ W, |(P n)_q| ≤ ζ` and on-support conditions
`0 ≤ z_sel p` and `0 ≤ B ≤ (4 / π) max(z_sel p / ζ - 1, 0)` (`B = 2 / (π ζ) - 2 π c`),
the defect action `∑'_p (1 - cos θ_p)` satisfies the lower bound below. -/
theorem virial_lower_bound_of_positive_support
    {θ : PlaquetteZ4 → ℝ} (hθ_bd : ∀ p : PlaquetteZ4, |θ p| ≤ Real.pi)
    (hS_sum : Summable (fun p : PlaquetteZ4 => 1 - Real.cos (θ p)))
    {j : Cube3Z4 → ℤ}
    (hd2 : ∀ c : Cube3Z4, d2Z4 (fun p => θ p / (2 * Real.pi)) c = (j c : ℝ))
    {W : Finset PlaquetteZ4} {n : PlaquetteZ4 → ℤ}
    (hn_supp : ∀ p ∉ W, n p = 0)
    (hn_pm : ∀ p ∈ W, n p = 1 ∨ n p = -1)
    (hj_eq : ∀ c : Cube3Z4, j c = d2Z4 n c)
    {ζ c : ℝ} (hζ : 0 < ζ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 3)
    (hz_off : ∀ q ∉ W, |projOperatorPlaqZ4 (fun p => (n p : ℝ)) q| ≤ ζ)
    (hz_on : ∀ p ∈ W, 0 ≤ (n p : ℝ) * projOperatorPlaqZ4 (fun q => (n q : ℝ)) p)
    (hB0 : 0 ≤ 2 / (Real.pi * ζ) - 2 * Real.pi * c)
    (hB1 : ∀ p ∈ W,
      2 / (Real.pi * ζ) - 2 * Real.pi * c ≤
        (4 / Real.pi) *
          max (((n p : ℝ) * projOperatorPlaqZ4 (fun q => (n q : ℝ)) p) / ζ - 1) 0) :
    let z : PlaquetteZ4 → ℝ := projOperatorPlaqZ4 (fun p => (n p : ℝ))
    let z_sel (p : PlaquetteZ4) : ℝ := (n p : ℝ) * z p
    let B : ℝ := 2 / (Real.pi * ζ) - 2 * Real.pi * c
    let ρ : ℝ := Real.sqrt (∑' p : PlaquetteZ4,
      closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2)
    (∑ p ∈ W, min (4 * (z_sel p / ζ)) (2 + 2 * (z_sel p / ζ))) -
      ρ * (B * Real.sqrt (W.card : ℝ) + c * Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2)) ≤
      ∑' p : PlaquetteZ4, (1 - Real.cos (θ p)) := by
  intro z z_sel B ρ
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hζ_ne : ζ ≠ 0 := ne_of_gt hζ
  let v : PlaquetteZ4 → ℝ := fun p => (n p : ℝ)
  have hv_supp : ∀ p ∉ W, v p = 0 := fun p hp => by dsimp [v]; simp [hn_supp p hp]
  have hv2 : Summable (fun p : PlaquetteZ4 => v p ^ 2) :=
    summable_of_ne_finset_zero (s := W) fun p hp => by simp [hv_supp p hp]
  have hθ2 : Summable (fun p : PlaquetteZ4 => θ p ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun p => sq_le_pi_sq_div_two_mul_one_sub_cos_of_abs_le (hθ_bd p))
      (hS_sum.mul_left _)
  have hsin2 : Summable (fun p : PlaquetteZ4 => Real.sin (θ p) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun p => by
        have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ p)) 2
        rwa [sq_abs, sq_abs] at h)
      hθ2
  have hθmsin2 : Summable (fun p : PlaquetteZ4 => (θ p - Real.sin (θ p)) ^ 2) :=
    summable_sq_sub hθ2 hsin2
  have hz2 : Summable (fun p : PlaquetteZ4 => z p ^ 2) :=
    (summable_sq_projOperatorPlaqZ4 hv2).1
  let r : PlaquetteZ4 → ℝ := closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q))
  have hr2 : Summable (fun p : PlaquetteZ4 => r p ^ 2) :=
    summable_sq_closedProjOperatorPlaqZ4 hsin2
  have hQθ2 : Summable (fun p : PlaquetteZ4 => closedProjOperatorPlaqZ4 θ p ^ 2) :=
    summable_sq_closedProjOperatorPlaqZ4 hθ2
  -- `P θ = 2π z` since `d₂(θ - 2π v) = 0`:
  have h2piv2 : Summable (fun p : PlaquetteZ4 => (2 * Real.pi * v p) ^ 2) := by
    simp_rw [mul_pow]; exact hv2.mul_left _
  have hPθ_eq : ∀ q : PlaquetteZ4, projOperatorPlaqZ4 θ q = 2 * Real.pi * z q := by
    intro q
    have hd2_diff : ∀ c₀ : Cube3Z4, d2Z4 (fun p => θ p - 2 * Real.pi * v p) c₀ = 0 := fun c₀ => by
      have h1 := hd2 c₀
      have h2 : (j c₀ : ℝ) = d2Z4 v c₀ := by
        rw [hj_eq c₀, d2Z4_eq_faces, d2Z4_eq_faces]; dsimp [v]; push_cast; rfl
      rw [h2] at h1
      rw [d2Z4_eq_faces] at h1 ⊢
      rw [d2Z4_eq_faces v] at h1
      have h1' : ((θ (cubeFace_bc_hi c₀) - θ (cubeFace_bc_lo c₀)) -
          (θ (cubeFace_ac_hi c₀) - θ (cubeFace_ac_lo c₀)) +
          (θ (cubeFace_ab_hi c₀) - θ (cubeFace_ab_lo c₀))) / (2 * Real.pi) =
          (v (cubeFace_bc_hi c₀) - v (cubeFace_bc_lo c₀)) -
          (v (cubeFace_ac_hi c₀) - v (cubeFace_ac_lo c₀)) +
          (v (cubeFace_ab_hi c₀) - v (cubeFace_ab_lo c₀)) := by
        linear_combination h1
      have hmul := congrArg (fun t => (2 * Real.pi) * t) h1'
      have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
      rw [mul_div_cancel₀ _ h2pi_ne] at hmul
      linarith
    have h0 := projOperatorPlaqZ4_eq_zero_of_d2Z4_eq_zero (summable_sq_sub hθ2 h2piv2) hd2_diff q
    unfold projOperatorPlaqZ4 at h0 ⊢
    have hs1 := summable_projOperatorPlaqZ4_term hθ2 q
    have hs2 : Summable (fun p : PlaquetteZ4 => projPlaqZ4 p q * (2 * Real.pi * v p)) := by
      have h := (summable_projOperatorPlaqZ4_term hv2 q).mul_left (2 * Real.pi)
      exact h.congr fun p => by ring
    have hrew : (fun p : PlaquetteZ4 => projPlaqZ4 p q * (θ p - 2 * Real.pi * v p)) =
        fun p => projPlaqZ4 p q * θ p - projPlaqZ4 p q * (2 * Real.pi * v p) :=
      funext fun _ => by ring
    rw [hrew, Summable.tsum_sub hs1 hs2] at h0
    have hmul_out : (∑' p : PlaquetteZ4, projPlaqZ4 p q * (2 * Real.pi * v p)) =
        2 * Real.pi * z q := by
      dsimp [z, projOperatorPlaqZ4]
      rw [← tsum_mul_left]
      exact tsum_congr fun p => by ring
    linarith
  -- Pairing 1: `∑' q, z q * θ q = 2π ∑ p ∈ W, z_sel p`
  have hpair_zθ : (∑' q : PlaquetteZ4, z q * θ q) = 2 * Real.pi * ∑ p ∈ W, z_sel p := by
    rw [tsum_finset_projOperatorPlaqZ4_mul W hv_supp hθ2]
    simp_rw [hPθ_eq]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by dsimp [z_sel, v]; ring
  -- Pairing 1b: `∑' q, z q * sin(θ q) = ∑ p ∈ W, v p * (sin(θ p) - r p)`
  have hpair_zsin : (∑' q : PlaquetteZ4, z q * Real.sin (θ q)) =
      (∑ p ∈ W, v p * Real.sin (θ p)) - ∑ p ∈ W, v p * r p := by
    rw [tsum_finset_projOperatorPlaqZ4_mul W hv_supp hsin2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [r, closedProjOperatorPlaqZ4]; ring
  -- Pairing 2: `∑' q, θ q * sin(θ q) = ∑' q, closedProjOperatorPlaqZ4 θ q * r q + 2π ∑' q, z q * sin(θ q)`
  have hpair_θsin : (∑' q : PlaquetteZ4, θ q * Real.sin (θ q)) =
      (∑' q : PlaquetteZ4, closedProjOperatorPlaqZ4 θ q * r q) +
        2 * Real.pi * (∑' q : PlaquetteZ4, z q * Real.sin (θ q)) := by
    have horth1 := tsum_mul_eq_zero_of_d2Z4_eq_zero_of_d1StarZ4_eq_zero
      hQθ2 (summable_sq_projOperatorPlaqZ4 hsin2).1
      (d2Z4_closedProjOperatorPlaqZ4 hθ2) (d1StarZ4_projOperatorPlaqZ4 hsin2)
    have horth2 := tsum_mul_eq_zero_of_d2Z4_eq_zero_of_d1StarZ4_eq_zero
      hr2 hz2 (d2Z4_closedProjOperatorPlaqZ4 hsin2) (d1StarZ4_projOperatorPlaqZ4 hv2)
    have s_qr := (tsum_mul_abs_le_sqrt_tsum_sq hQθ2 hr2).2.1
    have s_qp := (tsum_mul_abs_le_sqrt_tsum_sq hQθ2 (summable_sq_projOperatorPlaqZ4 hsin2).1).2.1
    have s_zr : Summable (fun q : PlaquetteZ4 => (2 * Real.pi) * (r q * z q)) :=
      ((tsum_mul_abs_le_sqrt_tsum_sq hr2 hz2).2.1).mul_left (2 * Real.pi)
    have s_zp : Summable (fun q : PlaquetteZ4 =>
        (2 * Real.pi) * (z q * projOperatorPlaqZ4 (fun p => Real.sin (θ p)) q)) :=
      ((tsum_mul_abs_le_sqrt_tsum_sq hz2 (summable_sq_projOperatorPlaqZ4 hsin2).1).2.1).mul_left (2 * Real.pi)
    have hpt : (fun q : PlaquetteZ4 => θ q * Real.sin (θ q)) =
        fun q => ((closedProjOperatorPlaqZ4 θ q * r q +
            closedProjOperatorPlaqZ4 θ q * projOperatorPlaqZ4 (fun p => Real.sin (θ p)) q) +
          (2 * Real.pi) * (r q * z q)) +
          (2 * Real.pi) * (z q * projOperatorPlaqZ4 (fun p => Real.sin (θ p)) q) := by
      funext q
      have h1 : θ q = closedProjOperatorPlaqZ4 θ q + 2 * Real.pi * z q := by
        unfold closedProjOperatorPlaqZ4; rw [hPθ_eq q]; ring
      have h2 : Real.sin (θ q) = r q + projOperatorPlaqZ4 (fun p => Real.sin (θ p)) q := by
        dsimp [r]; unfold closedProjOperatorPlaqZ4; ring
      calc θ q * Real.sin (θ q)
          = (closedProjOperatorPlaqZ4 θ q + 2 * Real.pi * z q) *
              (r q + projOperatorPlaqZ4 (fun p => Real.sin (θ p)) q) := by rw [← h1, ← h2]
        _ = ((closedProjOperatorPlaqZ4 θ q * r q +
              closedProjOperatorPlaqZ4 θ q * projOperatorPlaqZ4 (fun p => Real.sin (θ p)) q) +
            (2 * Real.pi) * (r q * z q)) +
            (2 * Real.pi) * (z q * projOperatorPlaqZ4 (fun p => Real.sin (θ p)) q) := by ring
    rw [hpt, Summable.tsum_add ((s_qr.add s_qp).add s_zr) s_zp,
        Summable.tsum_add (s_qr.add s_qp) s_zr,
        Summable.tsum_add s_qr s_qp,
        tsum_mul_left, tsum_mul_left, horth1, horth2, mul_zero, add_zero, add_zero]
    congr 2
    have s_zsin := (tsum_mul_abs_le_sqrt_tsum_sq hz2 hsin2).2.1
    have hpt2 : (fun q : PlaquetteZ4 => z q * projOperatorPlaqZ4 (fun p => Real.sin (θ p)) q) =
        fun q => z q * Real.sin (θ q) - r q * z q := by
      funext q; dsimp [r]; unfold closedProjOperatorPlaqZ4; ring
    rw [hpt2, Summable.tsum_sub s_zsin ((tsum_mul_abs_le_sqrt_tsum_sq hr2 hz2).2.1), horth2, sub_zero]
  -- Pointwise test function `g q ≤ 1 - cos(θ q)`:
  let g (q : PlaquetteZ4) : ℝ :=
    (2 / (Real.pi * ζ)) * (z q * (θ q - Real.sin (θ q))) +
      c * (θ q * Real.sin (θ q)) +
      (if q ∈ W then B * v q * Real.sin (θ q) - 2 * max (z_sel q / ζ - 1) 0 else 0)
  have s1 := ((tsum_mul_abs_le_sqrt_tsum_sq hz2 hθmsin2).2.1).mul_left (2 / (Real.pi * ζ))
  have s2 := ((tsum_mul_abs_le_sqrt_tsum_sq hθ2 hsin2).2.1).mul_left c
  have s3 : Summable (fun q : PlaquetteZ4 =>
      if q ∈ W then B * v q * Real.sin (θ q) - 2 * max (z_sel q / ζ - 1) 0 else 0) :=
    summable_of_ne_finset_zero (s := W) fun q hq => by simp only [hq, ↓reduceIte]
  have hg_sum : Summable g := (s1.add s2).add s3
  have hg_le : ∀ q : PlaquetteZ4, g q ≤ 1 - Real.cos (θ q) := by
    intro q
    by_cases hqW : q ∈ W
    · dsimp only [g]
      simp only [hqW, ↓reduceIte]
      let x : ℝ := v q * θ q
      have hv_pm : v q = 1 ∨ v q = -1 := by
        dsimp [v]
        rcases hn_pm q hqW with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
      have hv_abs : |v q| = 1 := by rcases hv_pm with h | h <;> simp [h]
      have hx_bd : |x| ≤ Real.pi := by
        dsimp [x]; rw [abs_mul, hv_abs, one_mul]; exact hθ_bd q
      have hsin_x : Real.sin x = v q * Real.sin (θ q) := by
        dsimp [x]; rcases hv_pm with h | h <;> simp [h]
      have hcos_x : Real.cos x = Real.cos (θ q) := by
        dsimp [x]; rcases hv_pm with h | h <;> simp [h]
      have hz_x : z q * (θ q - Real.sin (θ q)) = z_sel q * (x - Real.sin x) := by
        rw [hsin_x]; dsimp [z_sel, x, v]
        rcases hn_pm q hqW with h | h <;> (rw [h]; push_cast; ring)
      have hxsin : θ q * Real.sin (θ q) = x * Real.sin x := by
        rw [hsin_x]; dsimp [x]
        rcases hv_pm with h | h <;> (rw [h]; ring)
      have hBsin : B * v q * Real.sin (θ q) = B * Real.sin x := by
        rw [hsin_x]; ring
      have hsel := (virial_selected_pointwise_le hx_bd hζ hc0 hc1 (hz_on q hqW) hB0 (hB1 q hqW)).1
      rw [hz_x, hxsin, hBsin, ← hcos_x]
      dsimp [z_sel, z, B] at hsel ⊢
      linarith
    · dsimp only [g]
      simp only [hqW, ↓reduceIte, add_zero]
      have hz_abs : |z q| ≤ ζ := hz_off q hqW
      have h1 : (2 / (Real.pi * ζ)) * (z q * (θ q - Real.sin (θ q))) ≤
          (2 / Real.pi) * |θ q - Real.sin (θ q)| := by
        calc (2 / (Real.pi * ζ)) * (z q * (θ q - Real.sin (θ q)))
            ≤ |(2 / (Real.pi * ζ)) * (z q * (θ q - Real.sin (θ q)))| := le_abs_self _
          _ = (2 / (Real.pi * ζ)) * (|z q| * |θ q - Real.sin (θ q)|) := by
              rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
          _ ≤ (2 / (Real.pi * ζ)) * (ζ * |θ q - Real.sin (θ q)|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hz_abs (abs_nonneg _)) (by positivity)
          _ = (2 / Real.pi) * |θ q - Real.sin (θ q)| := by field_simp [hpi_ne, hζ_ne]
      linarith [one_sub_cos_ge_virial (hθ_bd q) hc0 hc1]
  have htsum_g_le : (∑' q : PlaquetteZ4, g q) ≤ ∑' q : PlaquetteZ4, (1 - Real.cos (θ q)) :=
    Summable.tsum_le_tsum hg_le hg_sum hS_sum
  have hs3_eval : (∑' q : PlaquetteZ4,
      if q ∈ W then B * v q * Real.sin (θ q) - 2 * max (z_sel q / ζ - 1) 0 else 0) =
      ∑ p ∈ W, (B * v p * Real.sin (θ p) - 2 * max (z_sel p / ζ - 1) 0) := by
    rw [tsum_eq_sum (s := W) fun q hq => by simp only [hq, ↓reduceIte]]
    exact Finset.sum_congr rfl fun p hp => by simp only [hp, ↓reduceIte]
  have htsum_g_eq : (∑' q : PlaquetteZ4, g q) =
      (2 / (Real.pi * ζ)) * (∑' q : PlaquetteZ4, z q * (θ q - Real.sin (θ q))) +
        c * (∑' q : PlaquetteZ4, θ q * Real.sin (θ q)) +
        ∑ p ∈ W, (B * v p * Real.sin (θ p) - 2 * max (z_sel p / ζ - 1) 0) := by
    dsimp only [g]
    rw [Summable.tsum_add (s1.add s2) s3, Summable.tsum_add s1 s2,
        tsum_mul_left, tsum_mul_left, hs3_eval]
  have hsub_z : (∑' q : PlaquetteZ4, z q * (θ q - Real.sin (θ q))) =
      (∑' q : PlaquetteZ4, z q * θ q) - ∑' q : PlaquetteZ4, z q * Real.sin (θ q) := by
    have hpt : (fun q : PlaquetteZ4 => z q * (θ q - Real.sin (θ q))) =
        fun q => z q * θ q - z q * Real.sin (θ q) := funext fun _ => by ring
    rw [hpt, Summable.tsum_sub
      (tsum_mul_abs_le_sqrt_tsum_sq hz2 hθ2).2.1
      (tsum_mul_abs_le_sqrt_tsum_sq hz2 hsin2).2.1]
  have halg_g : (∑' q : PlaquetteZ4, g q) =
      (∑ p ∈ W, min (4 * (z_sel p / ζ)) (2 + 2 * (z_sel p / ζ))) +
        c * (∑' q : PlaquetteZ4, closedProjOperatorPlaqZ4 θ q * r q) +
        B * (∑ p ∈ W, v p * r p) := by
    rw [htsum_g_eq, hsub_z, hpair_zθ, hpair_θsin, hpair_zsin]
    have hmin_sum : (∑ p ∈ W, min (4 * (z_sel p / ζ)) (2 + 2 * (z_sel p / ζ))) =
        (4 / ζ) * (∑ p ∈ W, z_sel p) - 2 * ∑ p ∈ W, max (z_sel p / ζ - 1) 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hv_pm : v p = 1 ∨ v p = -1 := by
        dsimp [v]
        rcases hn_pm p hp with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
      have hx_bd : |v p * θ p| ≤ Real.pi := by
        rw [abs_mul]; rcases hv_pm with h | h <;> simp [h, hθ_bd p]
      have h2 := (virial_selected_pointwise_le hx_bd hζ hc0 hc1 (hz_on p hp) hB0 (hB1 p hp)).2
      rw [← h2]; ring
    rw [hmin_sum]
    have hsum_w : (∑ p ∈ W, (B * v p * Real.sin (θ p) - 2 * max (z_sel p / ζ - 1) 0)) =
        B * (∑ p ∈ W, v p * Real.sin (θ p)) - 2 * ∑ p ∈ W, max (z_sel p / ζ - 1) 0 := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hsum_w]
    dsimp [B]
    field_simp [hpi_ne, hζ_ne]
    ring
  -- Cauchy–Schwarz bounds on the two residual inner products:
  have hcs_qr : |∑' q : PlaquetteZ4, closedProjOperatorPlaqZ4 θ q * r q| ≤
      Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2) * ρ := by
    have h1 := (tsum_mul_abs_le_sqrt_tsum_sq hQθ2 hr2).2.2
    have h2 : Real.sqrt (∑' p : PlaquetteZ4, closedProjOperatorPlaqZ4 θ p ^ 2) ≤
        Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2) :=
      Real.sqrt_le_sqrt (tsum_sq_closedProjOperatorPlaqZ4_le hθ2)
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  have hcs_vr : |∑ p ∈ W, v p * r p| ≤ Real.sqrt (W.card : ℝ) * ρ := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq W v r
    have hv_sum : (∑ p ∈ W, v p ^ 2) = (W.card : ℝ) := by
      have h1 : ∀ p ∈ W, v p ^ 2 = 1 := fun p hp => by
        dsimp [v]; rcases hn_pm p hp with h | h <;> simp [h]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hv_sum] at hsq
    have hr_sub : (∑ p ∈ W, r p ^ 2) ≤ ∑' p : PlaquetteZ4, r p ^ 2 :=
      hr2.sum_le_tsum W fun _ _ => sq_nonneg _
    have hprod_le : (∑ p ∈ W, v p * r p) ^ 2 ≤ (Real.sqrt (W.card : ℝ) * ρ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
      exact le_trans hsq (mul_le_mul_of_nonneg_left hr_sub (Nat.cast_nonneg _))
    exact abs_le.mpr (abs_le_of_sq_le_sq' hprod_le (by positivity))
  have herr1 : -(c * (Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2) * ρ)) ≤
      c * (∑' q : PlaquetteZ4, closedProjOperatorPlaqZ4 θ q * r q) := by
    have h := (abs_le.mp hcs_qr).1
    have hm := mul_le_mul_of_nonneg_left h hc0
    linarith
  have herr2 : -(B * (Real.sqrt (W.card : ℝ) * ρ)) ≤ B * (∑ p ∈ W, v p * r p) := by
    have h := (abs_le.mp hcs_vr).1
    have hm := mul_le_mul_of_nonneg_left h hB0
    linarith
  linarith

/-- Exclusion of `k = 1` and `k = 2` signed monopole fillings under `S ≤ 54 / 5` and `ρ ≤ 1 / 20`. -/
theorem no_one_or_two_faces_of_small_residual
    {θ : PlaquetteZ4 → ℝ} (hθ_bd : ∀ p : PlaquetteZ4, |θ p| ≤ Real.pi)
    (hS_sum : Summable (fun p : PlaquetteZ4 => 1 - Real.cos (θ p)))
    (hS_le : (∑' p : PlaquetteZ4, (1 - Real.cos (θ p))) ≤ 54 / 5)
    {j : Cube3Z4 → ℤ}
    (hd2 : ∀ c : Cube3Z4, d2Z4 (fun p => θ p / (2 * Real.pi)) c = (j c : ℝ))
    {W : Finset PlaquetteZ4} {n : PlaquetteZ4 → ℤ}
    (hk : W.card = 1 ∨ W.card = 2)
    (hn_supp : ∀ p ∉ W, n p = 0)
    (hn_pm : ∀ p ∈ W, n p = 1 ∨ n p = -1)
    (hj_eq : ∀ c : Cube3Z4, j c = d2Z4 n c)
    (hres : Real.sqrt (∑' p : PlaquetteZ4,
      closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2) ≤ 1 / 20) :
    False := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi2_lt10 : Real.pi ^ 2 < 10 := by nlinarith
  have ht_lb : 83 / 800 ≤ contactTZ4 := contactTZ4_bounds.1
  have ht_ub : contactTZ4 ≤ 7 / 64 := contactTZ4_bounds.2
  have ht_pos : 0 < contactTZ4 := by linarith
  have hθ2 : Summable (fun p : PlaquetteZ4 => θ p ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun p => sq_le_pi_sq_div_two_mul_one_sub_cos_of_abs_le (hθ_bd p))
      (hS_sum.mul_left _)
  have hθ_norm : Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2) ≤ 15 / 2 := by
    have h1 : (∑' p : PlaquetteZ4, θ p ^ 2) ≤ (Real.pi ^ 2 / 2) * (54 / 5) := by
      calc (∑' p : PlaquetteZ4, θ p ^ 2)
          ≤ ∑' p : PlaquetteZ4, (Real.pi ^ 2 / 2) * (1 - Real.cos (θ p)) :=
            Summable.tsum_le_tsum
              (fun p => sq_le_pi_sq_div_two_mul_one_sub_cos_of_abs_le (hθ_bd p))
              hθ2 (hS_sum.mul_left _)
        _ = (Real.pi ^ 2 / 2) * ∑' p : PlaquetteZ4, (1 - Real.cos (θ p)) := tsum_mul_left
        _ ≤ (Real.pi ^ 2 / 2) * (54 / 5) := mul_le_mul_of_nonneg_left hS_le (by positivity)
    have h2 : (Real.pi ^ 2 / 2) * (54 / 5) ≤ (15 / 2 : ℝ) ^ 2 := by nlinarith
    have h3 := Real.sqrt_le_sqrt (le_trans h1 h2)
    rwa [Real.sqrt_sq (by norm_num)] at h3
  have hv_supp : ∀ p ∉ W, (n p : ℝ) = 0 := fun p hp => by simp [hn_supp p hp]
  rcases hk with hk1 | hk2
  · obtain ⟨p₁, rfl⟩ := Finset.card_eq_one.mp hk1
    have hp₁W : p₁ ∈ ({p₁} : Finset PlaquetteZ4) := Finset.mem_singleton_self p₁
    have hn1_sq : (n p₁ : ℝ) ^ 2 = 1 ∧ |(n p₁ : ℝ)| = 1 := by
      rcases hn_pm p₁ hp₁W with h | h <;> simp [h]
    have hz_eval : ∀ q : PlaquetteZ4,
        projOperatorPlaqZ4 (fun p => (n p : ℝ)) q = (n p₁ : ℝ) * projPlaqZ4 q p₁ := fun q => by
      rw [projOperatorPlaqZ4_finset_eq {p₁} hv_supp q, Finset.sum_singleton]
    have hz_off : ∀ q ∉ ({p₁} : Finset PlaquetteZ4),
        |projOperatorPlaqZ4 (fun p => (n p : ℝ)) q| ≤ contactTZ4 := fun q hq => by
      rw [Finset.mem_singleton] at hq
      rw [hz_eval q, abs_mul, hn1_sq.2, one_mul]
      exact abs_projPlaqZ4_offDiag_le_contactTZ4 hq
    have hz_p1 : (n p₁ : ℝ) * projOperatorPlaqZ4 (fun p => (n p : ℝ)) p₁ = 1 / 2 := by
      rw [hz_eval p₁, projPlaqZ4_self]
      calc (n p₁ : ℝ) * ((n p₁ : ℝ) * (1 / 2)) = (n p₁ : ℝ) ^ 2 * (1 / 2) := by ring
        _ = 1 / 2 := by rw [hn1_sq.1]; ring
    have hB0 : 0 ≤ 2 / (Real.pi * contactTZ4) - 2 * Real.pi * (1 / 3 : ℝ) := by
      rw [sub_nonneg, le_div_iff₀ (mul_pos hpi_pos ht_pos)]
      have hprod : Real.pi ^ 2 * contactTZ4 ≤ 10 * (7 / 64) :=
        mul_le_mul (le_of_lt hpi2_lt10) ht_ub (le_of_lt ht_pos) (by norm_num)
      linarith
    have hB1 : ∀ p ∈ ({p₁} : Finset PlaquetteZ4),
        2 / (Real.pi * contactTZ4) - 2 * Real.pi * (1 / 3 : ℝ) ≤
          (4 / Real.pi) *
            max (((n p : ℝ) * projOperatorPlaqZ4 (fun q => (n q : ℝ)) p) / contactTZ4 - 1) 0 := by
      intro p hp; rw [Finset.mem_singleton.mp hp, hz_p1]
      have hge1 : 1 ≤ (1 / 2 : ℝ) / contactTZ4 := (le_div_iff₀ ht_pos).mpr (by linarith)
      rw [max_eq_left (by linarith)]
      have hrhs : (4 / Real.pi) * ((1 / 2 : ℝ) / contactTZ4 - 1) =
          2 / (Real.pi * contactTZ4) - 4 / Real.pi := by
        field_simp [hpi_ne, ne_of_gt ht_pos]; ring
      rw [hrhs]
      have h6 : 4 / Real.pi ≤ 2 * Real.pi * (1 / 3 : ℝ) := by
        rw [div_le_iff₀ hpi_pos]; nlinarith
      linarith
    have hvir := virial_lower_bound_of_positive_support hθ_bd hS_sum hd2 hn_supp hn_pm hj_eq
      ht_pos (c := 1 / 3) (by norm_num) (by norm_num) hz_off
      (fun p hp => by rw [Finset.mem_singleton.mp hp, hz_p1]; norm_num) hB0 hB1
    dsimp only at hvir
    rw [Finset.sum_singleton, hz_p1, Finset.card_singleton, Nat.cast_one, Real.sqrt_one] at hvir
    have hmain : 78 / 7 ≤ min (4 * ((1 / 2 : ℝ) / contactTZ4)) (2 + 2 * ((1 / 2 : ℝ) / contactTZ4)) := by
      have hdiv : 64 / 14 ≤ (1 / 2 : ℝ) / contactTZ4 := by
        rw [le_div_iff₀ ht_pos]; linarith
      rw [min_eq_right (by linarith)]
      linarith
    have hB_ub : 2 / (Real.pi * contactTZ4) - 2 * Real.pi * (1 / 3 : ℝ) < 25 / 6 := by
      have hd : 2 / (Real.pi * contactTZ4) < 2 / (3.14 * (83 / 800)) :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
      linarith
    have herr_ub : Real.sqrt (∑' p : PlaquetteZ4,
        closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2) *
        ((2 / (Real.pi * contactTZ4) - 2 * Real.pi * (1 / 3 : ℝ)) * 1 +
          (1 / 3 : ℝ) * Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2)) ≤
        (1 / 20 : ℝ) * (20 / 3) :=
      mul_le_mul hres (by linarith) (by positivity) (by norm_num)
    linarith
  · obtain ⟨p₁, p₂, h12, rfl⟩ := Finset.card_eq_two.mp hk2
    have hp₁W : p₁ ∈ ({p₁, p₂} : Finset PlaquetteZ4) := by simp
    have hp₂W : p₂ ∈ ({p₁, p₂} : Finset PlaquetteZ4) := by simp
    have hn1_sq : (n p₁ : ℝ) ^ 2 = 1 ∧ |(n p₁ : ℝ)| = 1 := by
      rcases hn_pm p₁ hp₁W with h | h <;> simp [h]
    have hn2_sq : (n p₂ : ℝ) ^ 2 = 1 ∧ |(n p₂ : ℝ)| = 1 := by
      rcases hn_pm p₂ hp₂W with h | h <;> simp [h]
    have hz_eval : ∀ q : PlaquetteZ4,
        projOperatorPlaqZ4 (fun p => (n p : ℝ)) q =
          (n p₁ : ℝ) * projPlaqZ4 q p₁ + (n p₂ : ℝ) * projPlaqZ4 q p₂ := fun q => by
      rw [projOperatorPlaqZ4_finset_eq {p₁, p₂} hv_supp q, Finset.sum_pair h12]
    let m12 : ℝ := (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂
    have hm12_abs : |m12| ≤ contactTZ4 := by
      dsimp [m12]
      rw [abs_mul, abs_mul, hn1_sq.2, hn2_sq.2, one_mul, one_mul]
      exact abs_projPlaqZ4_offDiag_le_contactTZ4 h12
    have hz_off : ∀ q ∉ ({p₁, p₂} : Finset PlaquetteZ4),
        |projOperatorPlaqZ4 (fun p => (n p : ℝ)) q| ≤ 2 * contactTZ4 := fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      rw [hz_eval q]
      calc |(n p₁ : ℝ) * projPlaqZ4 q p₁ + (n p₂ : ℝ) * projPlaqZ4 q p₂|
          ≤ |(n p₁ : ℝ) * projPlaqZ4 q p₁| + |(n p₂ : ℝ) * projPlaqZ4 q p₂| := abs_add_le _ _
        _ = |projPlaqZ4 q p₁| + |projPlaqZ4 q p₂| := by
            rw [abs_mul, abs_mul, hn1_sq.2, hn2_sq.2, one_mul, one_mul]
        _ ≤ contactTZ4 + contactTZ4 := add_le_add
            (abs_projPlaqZ4_offDiag_le_contactTZ4 hq.1)
            (abs_projPlaqZ4_offDiag_le_contactTZ4 hq.2)
        _ = 2 * contactTZ4 := by ring
    have hz_p1 : (n p₁ : ℝ) * projOperatorPlaqZ4 (fun p => (n p : ℝ)) p₁ = 1 / 2 + m12 := by
      rw [hz_eval p₁, projPlaqZ4_self]; dsimp [m12]
      calc (n p₁ : ℝ) * ((n p₁ : ℝ) * (1 / 2) + (n p₂ : ℝ) * projPlaqZ4 p₁ p₂)
          = (n p₁ : ℝ) ^ 2 * (1 / 2) + (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ := by ring
        _ = 1 / 2 + (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ := by rw [hn1_sq.1]; ring
    have hz_p2 : (n p₂ : ℝ) * projOperatorPlaqZ4 (fun p => (n p : ℝ)) p₂ = 1 / 2 + m12 := by
      rw [hz_eval p₂, projPlaqZ4_self, projPlaqZ4_symm p₂ p₁]; dsimp [m12]
      calc (n p₂ : ℝ) * ((n p₁ : ℝ) * projPlaqZ4 p₁ p₂ + (n p₂ : ℝ) * (1 / 2))
          = (n p₂ : ℝ) ^ 2 * (1 / 2) + (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ := by ring
        _ = 1 / 2 + (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ := by rw [hn2_sq.1]; ring
    have hz_common_lb : 1 / 2 - contactTZ4 ≤ 1 / 2 + m12 := by linarith [(abs_le.mp hm12_abs).1]
    have h2t_pos : 0 < 2 * contactTZ4 := by positivity
    have hB0 : 0 ≤ 2 / (Real.pi * (2 * contactTZ4)) - 2 * Real.pi * (1 / 3 : ℝ) := by
      rw [sub_nonneg, le_div_iff₀ (mul_pos hpi_pos h2t_pos)]
      have hprod : Real.pi ^ 2 * contactTZ4 ≤ 10 * (7 / 64) :=
        mul_le_mul (le_of_lt hpi2_lt10) ht_ub (le_of_lt ht_pos) (by norm_num)
      linarith
    have hB1 : ∀ p ∈ ({p₁, p₂} : Finset PlaquetteZ4),
        2 / (Real.pi * (2 * contactTZ4)) - 2 * Real.pi * (1 / 3 : ℝ) ≤
          (4 / Real.pi) *
            max (((n p : ℝ) * projOperatorPlaqZ4 (fun q => (n q : ℝ)) p) / (2 * contactTZ4) - 1) 0 := by
      intro p hp
      have hp_val : (n p : ℝ) * projOperatorPlaqZ4 (fun q => (n q : ℝ)) p = 1 / 2 + m12 := by
        rcases Finset.mem_insert.mp hp with rfl | hp2
        · exact hz_p1
        · rw [Finset.mem_singleton.mp hp2]; exact hz_p2
      rw [hp_val]
      have hge : (1 / 2 - contactTZ4) / (2 * contactTZ4) ≤ (1 / 2 + m12) / (2 * contactTZ4) :=
        div_le_div_of_nonneg_right hz_common_lb (le_of_lt h2t_pos)
      have hge1 : 1 ≤ (1 / 2 - contactTZ4) / (2 * contactTZ4) :=
        (le_div_iff₀ h2t_pos).mpr (by linarith)
      rw [max_eq_left (by linarith)]
      have hstep : (4 / Real.pi) * ((1 / 2 - contactTZ4) / (2 * contactTZ4) - 1) ≤
          (4 / Real.pi) * ((1 / 2 + m12) / (2 * contactTZ4) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hrhs : (4 / Real.pi) * ((1 / 2 - contactTZ4) / (2 * contactTZ4) - 1) =
          2 / (Real.pi * (2 * contactTZ4)) - 6 / Real.pi := by
        field_simp [hpi_ne, ne_of_gt ht_pos]; ring
      have h9 : 6 / Real.pi ≤ 2 * Real.pi * (1 / 3 : ℝ) := by
        rw [div_le_iff₀ hpi_pos]; nlinarith
      linarith
    have hvir := virial_lower_bound_of_positive_support hθ_bd hS_sum hd2 hn_supp hn_pm hj_eq
      h2t_pos (c := 1 / 3) (by norm_num) (by norm_num) hz_off
      (fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp2
        · rw [hz_p1]; linarith
        · rw [Finset.mem_singleton.mp hp2, hz_p2]; linarith) hB0 hB1
    dsimp only at hvir
    rw [Finset.sum_pair h12, hz_p1, hz_p2, Finset.card_pair h12, Nat.cast_two] at hvir
    have hge1 : 1 ≤ (1 / 2 + m12) / (2 * contactTZ4) :=
      (le_div_iff₀ h2t_pos).mpr (by linarith)
    rw [min_eq_right (by linarith)] at hvir
    have hmain : 78 / 7 ≤ (2 + 2 * ((1 / 2 + m12) / (2 * contactTZ4))) +
        (2 + 2 * ((1 / 2 + m12) / (2 * contactTZ4))) := by
      have h1 : (2 + 2 * ((1 / 2 - contactTZ4) / (2 * contactTZ4))) * 2 ≤
          (2 + 2 * ((1 / 2 + m12) / (2 * contactTZ4))) +
          (2 + 2 * ((1 / 2 + m12) / (2 * contactTZ4))) := by
        have hd := div_le_div_of_nonneg_right hz_common_lb (le_of_lt h2t_pos)
        linarith
      have h2 : (2 + 2 * ((1 / 2 - contactTZ4) / (2 * contactTZ4))) * 2 = 2 + 1 / contactTZ4 := by
        field_simp [ne_of_gt ht_pos]; ring
      have h3 : 64 / 7 ≤ 1 / contactTZ4 := (le_div_iff₀ ht_pos).mpr (by linarith)
      linarith
    have hB_ub : 2 / (Real.pi * (2 * contactTZ4)) - 2 * Real.pi * (1 / 3 : ℝ) ≤ 1 := by
      have hd : 2 / (Real.pi * (2 * contactTZ4)) < 2 / (3.14 * (2 * (83 / 800))) :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
      linarith
    have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have herr_ub : Real.sqrt (∑' p : PlaquetteZ4,
        closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2) *
        ((2 / (Real.pi * (2 * contactTZ4)) - 2 * Real.pi * (1 / 3 : ℝ)) * Real.sqrt 2 +
          (1 / 3 : ℝ) * Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2)) ≤
        (1 / 20 : ℝ) * 4 := by
      refine mul_le_mul hres ?_ (by positivity) (by norm_num)
      have hm : (2 / (Real.pi * (2 * contactTZ4)) - 2 * Real.pi * (1 / 3 : ℝ)) * Real.sqrt 2 ≤
          1 * (3 / 2 : ℝ) :=
        mul_le_mul hB_ub hrt2 (Real.sqrt_nonneg _) (by norm_num)
      linarith
    linarith

/-- Plane dichotomy for a 3-plane star around an axis `α`:
given 3 pairwise distinct planes `π₁, π₂, π₃` containing `α`, every plane `π_q` either coincides
with one of `{π₁, π₂, π₃}` or is complementary-disjoint from one of `{π₁, π₂, π₃}`. -/
private theorem star_three_planes_dichotomy
    (α : Fin 4) (π₁ π₂ π₃ π_q : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 })
    (h12 : π₁ ≠ π₂) (h13 : π₁ ≠ π₃) (h23 : π₂ ≠ π₃)
    (hα1 : α = π₁.1.1 ∨ α = π₁.1.2)
    (hα2 : α = π₂.1.1 ∨ α = π₂.1.2)
    (hα3 : α = π₃.1.1 ∨ α = π₃.1.2) :
    (π_q = π₁ ∨ π_q = π₂ ∨ π_q = π₃) ∨
    ((π_q.1.1 ≠ π₁.1.1 ∧ π_q.1.1 ≠ π₁.1.2 ∧ π_q.1.2 ≠ π₁.1.1 ∧ π_q.1.2 ≠ π₁.1.2) ∨
     (π_q.1.1 ≠ π₂.1.1 ∧ π_q.1.1 ≠ π₂.1.2 ∧ π_q.1.2 ≠ π₂.1.1 ∧ π_q.1.2 ≠ π₂.1.2) ∨
     (π_q.1.1 ≠ π₃.1.1 ∧ π_q.1.1 ≠ π₃.1.2 ∧ π_q.1.2 ≠ π₃.1.1 ∧ π_q.1.2 ≠ π₃.1.2)) := by
  by_cases hmem : π_q = π₁ ∨ π_q = π₂ ∨ π_q = π₃
  · exact Or.inl hmem
  · refine Or.inr ?_
    rw [not_or, not_or] at hmem
    let S4 : Finset { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } := {π_q, π₁, π₂, π₃}
    have m0 : π_q ∉ ({π₁, π₂, π₃} : Finset _) := by simp [hmem.1, hmem.2.1, hmem.2.2]
    have m1 : π₁ ∉ ({π₂, π₃} : Finset _) := by simp [h12, h13]
    have hcard4 : S4.card = 4 := by
      dsimp [S4]
      rw [Finset.card_insert_of_notMem m0, Finset.card_insert_of_notMem m1,
          Finset.card_pair h23]
    obtain ⟨ρ₁, hρ₁, ρ₂, hρ₂, _, hd11, hd12, hd21, hd22⟩ :=
      four_planes_contain_disjoint_pair S4 (by omega)
    have hnot_both_star : ∀ {u v : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 }},
        (α = u.1.1 ∨ α = u.1.2) → (α = v.1.1 ∨ α = v.1.2) →
        ¬ (u.1.1 ≠ v.1.1 ∧ u.1.1 ≠ v.1.2 ∧ u.1.2 ≠ v.1.1 ∧ u.1.2 ≠ v.1.2) := by
      intro u v hu hv hd
      rcases hu with u1 | u2 <;> rcases hv with v1 | v2
      · exact hd.1 (u1.symm.trans v1)
      · exact hd.2.1 (u1.symm.trans v2)
      · exact hd.2.2.1 (u2.symm.trans v1)
      · exact hd.2.2.2 (u2.symm.trans v2)
    dsimp [S4] at hρ₁ hρ₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hρ₁ hρ₂
    rcases hρ₁ with rfl | rfl | rfl | rfl <;> rcases hρ₂ with rfl | rfl | rfl | rfl
    · exact absurd rfl hd11
    · exact Or.inl ⟨hd11, hd12, hd21, hd22⟩
    · exact Or.inr (Or.inl ⟨hd11, hd12, hd21, hd22⟩)
    · exact Or.inr (Or.inr ⟨hd11, hd12, hd21, hd22⟩)
    · exact Or.inl ⟨hd11.symm, hd21.symm, hd12.symm, hd22.symm⟩
    · exact False.elim (hnot_both_star hα1 hα1 ⟨hd11, hd12, hd21, hd22⟩)
    · exact False.elim (hnot_both_star hα1 hα2 ⟨hd11, hd12, hd21, hd22⟩)
    · exact False.elim (hnot_both_star hα1 hα3 ⟨hd11, hd12, hd21, hd22⟩)
    · exact Or.inr (Or.inl ⟨hd11.symm, hd21.symm, hd12.symm, hd22.symm⟩)
    · exact False.elim (hnot_both_star hα2 hα1 ⟨hd11, hd12, hd21, hd22⟩)
    · exact False.elim (hnot_both_star hα2 hα2 ⟨hd11, hd12, hd21, hd22⟩)
    · exact False.elim (hnot_both_star hα2 hα3 ⟨hd11, hd12, hd21, hd22⟩)
    · exact Or.inr (Or.inr ⟨hd11.symm, hd21.symm, hd12.symm, hd22.symm⟩)
    · exact False.elim (hnot_both_star hα3 hα1 ⟨hd11, hd12, hd21, hd22⟩)
    · exact False.elim (hnot_both_star hα3 hα2 ⟨hd11, hd12, hd21, hd22⟩)
    · exact False.elim (hnot_both_star hα3 hα3 ⟨hd11, hd12, hd21, hd22⟩)

/-- Exclusion of the `k = 3` 3-plane star case (`m₁₂, m₁₃, m₂₃ < -contactSZ4`) via `ζ = 4 / 13`. -/
private theorem no_three_faces_star_of_small_residual
    {θ : PlaquetteZ4 → ℝ} (hθ_bd : ∀ p : PlaquetteZ4, |θ p| ≤ Real.pi)
    (hS_sum : Summable (fun p : PlaquetteZ4 => 1 - Real.cos (θ p)))
    (hS_le : (∑' p : PlaquetteZ4, (1 - Real.cos (θ p))) ≤ 54 / 5)
    {j : Cube3Z4 → ℤ}
    (hd2 : ∀ c : Cube3Z4, d2Z4 (fun p => θ p / (2 * Real.pi)) c = (j c : ℝ))
    {p₁ p₂ p₃ : PlaquetteZ4} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    {n : PlaquetteZ4 → ℤ}
    (hn_supp : ∀ p ∉ ({p₁, p₂, p₃} : Finset PlaquetteZ4), n p = 0)
    (hn_pm : ∀ p ∈ ({p₁, p₂, p₃} : Finset PlaquetteZ4), n p = 1 ∨ n p = -1)
    (hj_eq : ∀ c : Cube3Z4, j c = d2Z4 n c)
    (hs12 : (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ < -contactSZ4)
    (hs13 : (n p₁ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₁ p₃ < -contactSZ4)
    (hs23 : (n p₂ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₂ p₃ < -contactSZ4)
    (hres : Real.sqrt (∑' p : PlaquetteZ4,
      closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2) ≤ 1 / 20) :
    False := by
  let W : Finset PlaquetteZ4 := {p₁, p₂, p₃}
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  have ht_lb : 83 / 800 ≤ contactTZ4 := contactTZ4_bounds.1
  have ht_ub : contactTZ4 ≤ 7 / 64 := contactTZ4_bounds.2
  have hs_lb : 1 / 16 ≤ contactSZ4 := contactSZ4_bounds.1
  have hθ2 : Summable (fun p : PlaquetteZ4 => θ p ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun p => sq_le_pi_sq_div_two_mul_one_sub_cos_of_abs_le (hθ_bd p))
      (hS_sum.mul_left _)
  have hθ_norm : Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2) ≤ 15 / 2 := by
    have h1 : (∑' p : PlaquetteZ4, θ p ^ 2) ≤ (Real.pi ^ 2 / 2) * (54 / 5) := by
      calc (∑' p : PlaquetteZ4, θ p ^ 2)
          ≤ ∑' p : PlaquetteZ4, (Real.pi ^ 2 / 2) * (1 - Real.cos (θ p)) :=
            Summable.tsum_le_tsum
              (fun p => sq_le_pi_sq_div_two_mul_one_sub_cos_of_abs_le (hθ_bd p))
              hθ2 (hS_sum.mul_left _)
        _ = (Real.pi ^ 2 / 2) * ∑' p : PlaquetteZ4, (1 - Real.cos (θ p)) := tsum_mul_left
        _ ≤ (Real.pi ^ 2 / 2) * (54 / 5) := mul_le_mul_of_nonneg_left hS_le (by positivity)
    have h2 : (Real.pi ^ 2 / 2) * (54 / 5) ≤ (15 / 2 : ℝ) ^ 2 := by nlinarith
    have h3 := Real.sqrt_le_sqrt (le_trans h1 h2)
    rwa [Real.sqrt_sq (by norm_num)] at h3
  have hp₁W : p₁ ∈ W := by simp [W]
  have hp₂W : p₂ ∈ W := by simp [W]
  have hp₃W : p₃ ∈ W := by simp [W]
  have hv_supp : ∀ p ∉ W, (n p : ℝ) = 0 := fun p hp => by simp [hn_supp p hp]
  have hn_sq : ∀ p ∈ W, (n p : ℝ) ^ 2 = 1 ∧ |(n p : ℝ)| = 1 := fun p hp => by
    rcases hn_pm p hp with h | h <;> simp [h]
  have hm1_not : p₁ ∉ ({p₂, p₃} : Finset PlaquetteZ4) := by simp [h12, h13]
  have hz_eval : ∀ q : PlaquetteZ4,
      projOperatorPlaqZ4 (fun p => (n p : ℝ)) q =
        (n p₁ : ℝ) * projPlaqZ4 q p₁ + (n p₂ : ℝ) * projPlaqZ4 q p₂ +
          (n p₃ : ℝ) * projPlaqZ4 q p₃ := fun q => by
    rw [projOperatorPlaqZ4_finset_eq W hv_supp q,
        Finset.sum_insert hm1_not, Finset.sum_pair h23, add_assoc]
  let m12 : ℝ := (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂
  let m13 : ℝ := (n p₁ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₁ p₃
  let m23 : ℝ := (n p₂ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₂ p₃
  have hm12_lb : -contactTZ4 ≤ m12 := by
    have h : |m12| ≤ contactTZ4 := by
      dsimp [m12]; rw [abs_mul, abs_mul, (hn_sq p₁ hp₁W).2, (hn_sq p₂ hp₂W).2, one_mul, one_mul]
      exact abs_projPlaqZ4_offDiag_le_contactTZ4 h12
    exact (abs_le.mp h).1
  have hm13_lb : -contactTZ4 ≤ m13 := by
    have h : |m13| ≤ contactTZ4 := by
      dsimp [m13]; rw [abs_mul, abs_mul, (hn_sq p₁ hp₁W).2, (hn_sq p₃ hp₃W).2, one_mul, one_mul]
      exact abs_projPlaqZ4_offDiag_le_contactTZ4 h13
    exact (abs_le.mp h).1
  have hm23_lb : -contactTZ4 ≤ m23 := by
    have h : |m23| ≤ contactTZ4 := by
      dsimp [m23]; rw [abs_mul, abs_mul, (hn_sq p₂ hp₂W).2, (hn_sq p₃ hp₃W).2, one_mul, one_mul]
      exact abs_projPlaqZ4_offDiag_le_contactTZ4 h23
    exact (abs_le.mp h).1
  have hz_p1 : (n p₁ : ℝ) * projOperatorPlaqZ4 (fun p => (n p : ℝ)) p₁ = 1 / 2 + m12 + m13 := by
    rw [hz_eval p₁, projPlaqZ4_self]; dsimp [m12, m13]
    calc (n p₁ : ℝ) * ((n p₁ : ℝ) * (1 / 2) + (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ + (n p₃ : ℝ) * projPlaqZ4 p₁ p₃)
        = (n p₁ : ℝ) ^ 2 * (1 / 2) + (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ +
            (n p₁ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₁ p₃ := by ring
      _ = 1 / 2 + (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ +
            (n p₁ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₁ p₃ := by rw [(hn_sq p₁ hp₁W).1]; ring
  have hz_p2 : (n p₂ : ℝ) * projOperatorPlaqZ4 (fun p => (n p : ℝ)) p₂ = 1 / 2 + m12 + m23 := by
    rw [hz_eval p₂, projPlaqZ4_self, projPlaqZ4_symm p₂ p₁]; dsimp [m12, m23]
    calc (n p₂ : ℝ) * ((n p₁ : ℝ) * projPlaqZ4 p₁ p₂ + (n p₂ : ℝ) * (1 / 2) + (n p₃ : ℝ) * projPlaqZ4 p₂ p₃)
        = (n p₂ : ℝ) ^ 2 * (1 / 2) + (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ +
            (n p₂ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₂ p₃ := by ring
      _ = 1 / 2 + (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ +
            (n p₂ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₂ p₃ := by rw [(hn_sq p₂ hp₂W).1]; ring
  have hz_p3 : (n p₃ : ℝ) * projOperatorPlaqZ4 (fun p => (n p : ℝ)) p₃ = 1 / 2 + m13 + m23 := by
    rw [hz_eval p₃, projPlaqZ4_self, projPlaqZ4_symm p₃ p₁, projPlaqZ4_symm p₃ p₂]; dsimp [m13, m23]
    calc (n p₃ : ℝ) * ((n p₁ : ℝ) * projPlaqZ4 p₁ p₃ + (n p₂ : ℝ) * projPlaqZ4 p₂ p₃ + (n p₃ : ℝ) * (1 / 2))
        = (n p₃ : ℝ) ^ 2 * (1 / 2) + (n p₁ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₁ p₃ +
            (n p₂ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₂ p₃ := by ring
      _ = 1 / 2 + (n p₁ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₁ p₃ +
            (n p₂ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₂ p₃ := by rw [(hn_sq p₃ hp₃W).1]; ring
  have hperp_edge : ∀ {a b : PlaquetteZ4}, a ∈ W → b ∈ W → a ≠ b →
      (n a : ℝ) * (n b : ℝ) * projPlaqZ4 a b < -contactSZ4 →
      a.1.2 ≠ b.1.2 ∧
        ∃ e : LinkZ4, plaqIncSignZ4 a e ≠ 0 ∧ plaqIncSignZ4 b e ≠ 0 ∧
          (n a : ℝ) * plaqIncSignZ4 a e = (n b : ℝ) * plaqIncSignZ4 b e := by
    intro a b ha hb hne hlt
    have hperp : a.1.2 ≠ b.1.2 := by
      intro hpar
      have habs : |(n a : ℝ) * (n b : ℝ) * projPlaqZ4 a b| ≤ contactSZ4 := by
        rw [abs_mul, abs_mul, (hn_sq a ha).2, (hn_sq b hb).2, one_mul, one_mul]
        exact abs_projPlaqZ4_parallel_le hpar hne
      linarith [(abs_le.mp habs).1]
    have hex_e : ∃ e : LinkZ4, plaqIncSignZ4 a e ≠ 0 ∧ plaqIncSignZ4 b e ≠ 0 := by
      by_contra hno
      have hno' : ∀ e : LinkZ4, plaqIncSignZ4 a e = 0 ∨ plaqIncSignZ4 b e = 0 := fun e => by
        by_contra hb2; rw [not_or] at hb2; exact hno ⟨e, hb2.1, hb2.2⟩
      have habs : |(n a : ℝ) * (n b : ℝ) * projPlaqZ4 a b| ≤ 1 / 24 := by
        rw [abs_mul, abs_mul, (hn_sq a ha).2, (hn_sq b hb).2, one_mul, one_mul]
        exact abs_projPlaqZ4_mixed_noncontact_le hperp hno'
      linarith [(abs_le.mp habs).1]
    obtain ⟨e, hae, hbe⟩ := hex_e
    refine ⟨hperp, e, hae, hbe, ?_⟩
    rw [projPlaqZ4_perp_share_edge hperp hae hbe] at hlt
    have hsa : (n a : ℝ) * plaqIncSignZ4 a e = 1 ∨ (n a : ℝ) * plaqIncSignZ4 a e = -1 := by
      rcases hn_pm a ha with h1 | h1 <;>
        rcases (plaqIncSignZ4_abs_and_sq_of_ne_zero hae).1 with g1 | g1 <;> simp [h1, g1]
    have hsb : (n b : ℝ) * plaqIncSignZ4 b e = 1 ∨ (n b : ℝ) * plaqIncSignZ4 b e = -1 := by
      rcases hn_pm b hb with h1 | h1 <;>
        rcases (plaqIncSignZ4_abs_and_sq_of_ne_zero hbe).1 with g1 | g1 <;> simp [h1, g1]
    have hprod : (n a : ℝ) * (n b : ℝ) * (-(plaqIncSignZ4 a e * plaqIncSignZ4 b e) * contactTZ4) =
        -(((n a : ℝ) * plaqIncSignZ4 a e) * ((n b : ℝ) * plaqIncSignZ4 b e)) * contactTZ4 := by ring
    rw [hprod] at hlt
    rcases hsa with sa1 | sam1 <;> rcases hsb with sb1 | sbm1
    · rw [sa1, sb1]
    · rw [sa1, sbm1] at hlt; linarith
    · rw [sam1, sb1] at hlt; linarith
    · rw [sam1, sbm1]
  obtain ⟨hp12, e12, hp1_12, hp2_12, heq12⟩ := hperp_edge hp₁W hp₂W h12 hs12
  obtain ⟨hp13, e13, hp1_13, hp3_13, heq13⟩ := hperp_edge hp₁W hp₃W h13 hs13
  obtain ⟨hp23, e23, hp2_23, hp3_23, heq23⟩ := hperp_edge hp₂W hp₃W h23 hs23
  obtain ⟨he12_13, _⟩ := three_perp_faces_share_common_edge
    hp12 hp13 hp23 (hn_pm p₁ hp₁W) (hn_pm p₂ hp₂W) (hn_pm p₃ hp₃W)
    hp1_12 hp2_12 heq12 hp1_13 hp3_13 heq13 hp2_23 hp3_23 heq23
  let α : Fin 4 := e12.2
  have hα1 : α = p₁.1.2.1 ∨ α = p₁.1.2.2 := (plaqIncSignZ4_ne_zero_characterization hp1_12).1
  have hα2 : α = p₂.1.2.1 ∨ α = p₂.1.2.2 := (plaqIncSignZ4_ne_zero_characterization hp2_12).1
  have hα3 : α = p₃.1.2.1 ∨ α = p₃.1.2.2 := by
    have h := (plaqIncSignZ4_ne_zero_characterization hp3_13).1
    rwa [← he12_13] at h
  have hz_off_star : ∀ q ∉ W, |projOperatorPlaqZ4 (fun p => (n p : ℝ)) q| ≤ 4 / 13 := by
    intro q hq
    have hnq : q ≠ p₁ ∧ q ≠ p₂ ∧ q ≠ p₃ := by simpa [W, not_or] using hq
    rw [hz_eval q]
    have htri : |(n p₁ : ℝ) * projPlaqZ4 q p₁ + (n p₂ : ℝ) * projPlaqZ4 q p₂ +
        (n p₃ : ℝ) * projPlaqZ4 q p₃| ≤
        |projPlaqZ4 q p₁| + |projPlaqZ4 q p₂| + |projPlaqZ4 q p₃| := by
      calc |(n p₁ : ℝ) * projPlaqZ4 q p₁ + (n p₂ : ℝ) * projPlaqZ4 q p₂ +
            (n p₃ : ℝ) * projPlaqZ4 q p₃|
          ≤ |(n p₁ : ℝ) * projPlaqZ4 q p₁ + (n p₂ : ℝ) * projPlaqZ4 q p₂| +
              |(n p₃ : ℝ) * projPlaqZ4 q p₃| := abs_add_le _ _
        _ ≤ (|(n p₁ : ℝ) * projPlaqZ4 q p₁| + |(n p₂ : ℝ) * projPlaqZ4 q p₂|) +
              |(n p₃ : ℝ) * projPlaqZ4 q p₃| := add_le_add (abs_add_le _ _) le_rfl
        _ = |projPlaqZ4 q p₁| + |projPlaqZ4 q p₂| + |projPlaqZ4 q p₃| := by
            rw [abs_mul, abs_mul, abs_mul, (hn_sq p₁ hp₁W).2, (hn_sq p₂ hp₂W).2,
                (hn_sq p₃ hp₃W).2, one_mul, one_mul, one_mul]
    have hdich := star_three_planes_dichotomy α ⟨p₁.1.2, p₁.2⟩ ⟨p₂.1.2, p₂.2⟩ ⟨p₃.1.2, p₃.2⟩
      ⟨q.1.2, q.2⟩
      (fun h => hp12 (congrArg Subtype.val h))
      (fun h => hp13 (congrArg Subtype.val h))
      (fun h => hp23 (congrArg Subtype.val h))
      hα1 hα2 hα3
    have h1 : |projPlaqZ4 q p₁| ≤ contactTZ4 := abs_projPlaqZ4_offDiag_le_contactTZ4 hnq.1
    have h2 : |projPlaqZ4 q p₂| ≤ contactTZ4 := abs_projPlaqZ4_offDiag_le_contactTZ4 hnq.2.1
    have h3 : |projPlaqZ4 q p₃| ≤ contactTZ4 := abs_projPlaqZ4_offDiag_le_contactTZ4 hnq.2.2
    have hsum3 : |projPlaqZ4 q p₁| + |projPlaqZ4 q p₂| + |projPlaqZ4 q p₃| ≤
        contactSZ4 + 2 * contactTZ4 := by
      rcases hdich with (hpar1 | hpar2 | hpar3) | (hd1 | hd2 | hd3)
      · have hs := abs_projPlaqZ4_parallel_le (congrArg Subtype.val hpar1) hnq.1; linarith
      · have hs := abs_projPlaqZ4_parallel_le (congrArg Subtype.val hpar2) hnq.2.1; linarith
      · have hs := abs_projPlaqZ4_parallel_le (congrArg Subtype.val hpar3) hnq.2.2; linarith
      · rw [projPlaqZ4_complementary_eq_zero hd1.1 hd1.2.1 hd1.2.2.1 hd1.2.2.2, abs_zero]; linarith
      · rw [projPlaqZ4_complementary_eq_zero hd2.1 hd2.2.1 hd2.2.2.1 hd2.2.2.2, abs_zero]; linarith
      · rw [projPlaqZ4_complementary_eq_zero hd3.1 hd3.2.1 hd3.2.2.1 hd3.2.2.2, abs_zero]; linarith
    have hcap : contactSZ4 + 2 * contactTZ4 ≤ 4 / 13 := by unfold contactSZ4; linarith
    exact le_trans htri (le_trans hsum3 hcap)
  let ζ : ℝ := 4 / 13
  let c : ℝ := 1 / (Real.pi ^ 2 * ζ)
  have hc0 : 0 ≤ c := by dsimp [c, ζ]; positivity
  have hc1 : c ≤ 1 / 3 := by dsimp [c, ζ]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hB_eq0 : 2 / (Real.pi * ζ) - 2 * Real.pi * c = 0 := by
    dsimp [c]; field_simp [hpi_ne, show ζ ≠ 0 by dsimp [ζ]; norm_num]; ring
  have hz_all_pos : ∀ p ∈ W, 0 ≤ (n p : ℝ) * projOperatorPlaqZ4 (fun q => (n q : ℝ)) p := by
    intro p hp
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hz_p1]; linarith
    · rw [hz_p2]; linarith
    · rw [hz_p3]; linarith
  have hvir := virial_lower_bound_of_positive_support hθ_bd hS_sum hd2 hn_supp hn_pm hj_eq
    (show (0 : ℝ) < ζ by dsimp [ζ]; norm_num) hc0 hc1 hz_off_star hz_all_pos
    (by rw [hB_eq0]) (fun p _ => by rw [hB_eq0]; positivity)
  dsimp only at hvir
  rw [hB_eq0, zero_mul, zero_add, Finset.sum_insert hm1_not, Finset.sum_pair h23,
      hz_p1, hz_p2, hz_p3] at hvir
  have hmin_lb : ∀ u : ℝ, 9 / 32 ≤ u → 117 / 32 ≤ min (4 * (u / ζ)) (2 + 2 * (u / ζ)) := by
    intro u hu; dsimp [ζ]; rw [le_min_iff]; constructor <;> linarith
  have a1 := hmin_lb (1 / 2 + m12 + m13) (by linarith)
  have a2 := hmin_lb (1 / 2 + m12 + m23) (by linarith)
  have a3 := hmin_lb (1 / 2 + m13 + m23) (by linarith)
  have herr_ub : Real.sqrt (∑' p : PlaquetteZ4,
      closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2) *
      (c * Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2)) ≤ 1 / 8 := by
    have hc_θ : c * Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2) ≤ (1 / 3) * (15 / 2) :=
      mul_le_mul hc1 hθ_norm (Real.sqrt_nonneg _) (by norm_num)
    have hm := mul_le_mul hres hc_θ (by positivity) (by norm_num)
    linarith
  linarith

/-- Exclusion of the `k = 3` non-star case (`∃ i < j, -contactSZ4 ≤ m_{ij}`) via `ζ = 1 / 3`. -/
private theorem no_three_faces_nonstar_of_small_residual
    {θ : PlaquetteZ4 → ℝ} (hθ_bd : ∀ p : PlaquetteZ4, |θ p| ≤ Real.pi)
    (hS_sum : Summable (fun p : PlaquetteZ4 => 1 - Real.cos (θ p)))
    (hS_le : (∑' p : PlaquetteZ4, (1 - Real.cos (θ p))) ≤ 54 / 5)
    {j : Cube3Z4 → ℤ}
    (hd2 : ∀ c : Cube3Z4, d2Z4 (fun p => θ p / (2 * Real.pi)) c = (j c : ℝ))
    {p₁ p₂ p₃ : PlaquetteZ4} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    {n : PlaquetteZ4 → ℤ}
    (hn_supp : ∀ p ∉ ({p₁, p₂, p₃} : Finset PlaquetteZ4), n p = 0)
    (hn_pm : ∀ p ∈ ({p₁, p₂, p₃} : Finset PlaquetteZ4), n p = 1 ∨ n p = -1)
    (hj_eq : ∀ c : Cube3Z4, j c = d2Z4 n c)
    (hnonstar : -contactSZ4 ≤ (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ ∨
      -contactSZ4 ≤ (n p₁ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₁ p₃ ∨
      -contactSZ4 ≤ (n p₂ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₂ p₃)
    (hres : Real.sqrt (∑' p : PlaquetteZ4,
      closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2) ≤ 1 / 20) :
    False := by
  let W : Finset PlaquetteZ4 := {p₁, p₂, p₃}
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  have ht_lb : 83 / 800 ≤ contactTZ4 := contactTZ4_bounds.1
  have ht_ub : contactTZ4 ≤ 7 / 64 := contactTZ4_bounds.2
  have hθ2 : Summable (fun p : PlaquetteZ4 => θ p ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun p => sq_le_pi_sq_div_two_mul_one_sub_cos_of_abs_le (hθ_bd p))
      (hS_sum.mul_left _)
  have hθ_norm : Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2) ≤ 15 / 2 := by
    have h1 : (∑' p : PlaquetteZ4, θ p ^ 2) ≤ (Real.pi ^ 2 / 2) * (54 / 5) := by
      calc (∑' p : PlaquetteZ4, θ p ^ 2)
          ≤ ∑' p : PlaquetteZ4, (Real.pi ^ 2 / 2) * (1 - Real.cos (θ p)) :=
            Summable.tsum_le_tsum
              (fun p => sq_le_pi_sq_div_two_mul_one_sub_cos_of_abs_le (hθ_bd p))
              hθ2 (hS_sum.mul_left _)
        _ = (Real.pi ^ 2 / 2) * ∑' p : PlaquetteZ4, (1 - Real.cos (θ p)) := tsum_mul_left
        _ ≤ (Real.pi ^ 2 / 2) * (54 / 5) := mul_le_mul_of_nonneg_left hS_le (by positivity)
    have h2 : (Real.pi ^ 2 / 2) * (54 / 5) ≤ (15 / 2 : ℝ) ^ 2 := by nlinarith
    have h3 := Real.sqrt_le_sqrt (le_trans h1 h2)
    rwa [Real.sqrt_sq (by norm_num)] at h3
  have hp₁W : p₁ ∈ W := by simp [W]
  have hp₂W : p₂ ∈ W := by simp [W]
  have hp₃W : p₃ ∈ W := by simp [W]
  have hv_supp : ∀ p ∉ W, (n p : ℝ) = 0 := fun p hp => by simp [hn_supp p hp]
  have hn_sq : ∀ p ∈ W, (n p : ℝ) ^ 2 = 1 ∧ |(n p : ℝ)| = 1 := fun p hp => by
    rcases hn_pm p hp with h | h <;> simp [h]
  have hm1_not : p₁ ∉ ({p₂, p₃} : Finset PlaquetteZ4) := by simp [h12, h13]
  have hz_eval : ∀ q : PlaquetteZ4,
      projOperatorPlaqZ4 (fun p => (n p : ℝ)) q =
        (n p₁ : ℝ) * projPlaqZ4 q p₁ + (n p₂ : ℝ) * projPlaqZ4 q p₂ +
          (n p₃ : ℝ) * projPlaqZ4 q p₃ := fun q => by
    rw [projOperatorPlaqZ4_finset_eq W hv_supp q,
        Finset.sum_insert hm1_not, Finset.sum_pair h23, add_assoc]
  let m12 : ℝ := (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂
  let m13 : ℝ := (n p₁ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₁ p₃
  let m23 : ℝ := (n p₂ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₂ p₃
  have hm12_lb : -contactTZ4 ≤ m12 := by
    have h : |m12| ≤ contactTZ4 := by
      dsimp [m12]; rw [abs_mul, abs_mul, (hn_sq p₁ hp₁W).2, (hn_sq p₂ hp₂W).2, one_mul, one_mul]
      exact abs_projPlaqZ4_offDiag_le_contactTZ4 h12
    exact (abs_le.mp h).1
  have hm13_lb : -contactTZ4 ≤ m13 := by
    have h : |m13| ≤ contactTZ4 := by
      dsimp [m13]; rw [abs_mul, abs_mul, (hn_sq p₁ hp₁W).2, (hn_sq p₃ hp₃W).2, one_mul, one_mul]
      exact abs_projPlaqZ4_offDiag_le_contactTZ4 h13
    exact (abs_le.mp h).1
  have hm23_lb : -contactTZ4 ≤ m23 := by
    have h : |m23| ≤ contactTZ4 := by
      dsimp [m23]; rw [abs_mul, abs_mul, (hn_sq p₂ hp₂W).2, (hn_sq p₃ hp₃W).2, one_mul, one_mul]
      exact abs_projPlaqZ4_offDiag_le_contactTZ4 h23
    exact (abs_le.mp h).1
  have hz_p1 : (n p₁ : ℝ) * projOperatorPlaqZ4 (fun p => (n p : ℝ)) p₁ = 1 / 2 + m12 + m13 := by
    rw [hz_eval p₁, projPlaqZ4_self]; dsimp [m12, m13]
    calc (n p₁ : ℝ) * ((n p₁ : ℝ) * (1 / 2) + (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ + (n p₃ : ℝ) * projPlaqZ4 p₁ p₃)
        = (n p₁ : ℝ) ^ 2 * (1 / 2) + (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ +
            (n p₁ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₁ p₃ := by ring
      _ = 1 / 2 + (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ +
            (n p₁ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₁ p₃ := by rw [(hn_sq p₁ hp₁W).1]; ring
  have hz_p2 : (n p₂ : ℝ) * projOperatorPlaqZ4 (fun p => (n p : ℝ)) p₂ = 1 / 2 + m12 + m23 := by
    rw [hz_eval p₂, projPlaqZ4_self, projPlaqZ4_symm p₂ p₁]; dsimp [m12, m23]
    calc (n p₂ : ℝ) * ((n p₁ : ℝ) * projPlaqZ4 p₁ p₂ + (n p₂ : ℝ) * (1 / 2) + (n p₃ : ℝ) * projPlaqZ4 p₂ p₃)
        = (n p₂ : ℝ) ^ 2 * (1 / 2) + (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ +
            (n p₂ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₂ p₃ := by ring
      _ = 1 / 2 + (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ +
            (n p₂ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₂ p₃ := by rw [(hn_sq p₂ hp₂W).1]; ring
  have hz_p3 : (n p₃ : ℝ) * projOperatorPlaqZ4 (fun p => (n p : ℝ)) p₃ = 1 / 2 + m13 + m23 := by
    rw [hz_eval p₃, projPlaqZ4_self, projPlaqZ4_symm p₃ p₁, projPlaqZ4_symm p₃ p₂]; dsimp [m13, m23]
    calc (n p₃ : ℝ) * ((n p₁ : ℝ) * projPlaqZ4 p₁ p₃ + (n p₂ : ℝ) * projPlaqZ4 p₂ p₃ + (n p₃ : ℝ) * (1 / 2))
        = (n p₃ : ℝ) ^ 2 * (1 / 2) + (n p₁ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₁ p₃ +
            (n p₂ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₂ p₃ := by ring
      _ = 1 / 2 + (n p₁ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₁ p₃ +
            (n p₂ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₂ p₃ := by rw [(hn_sq p₃ hp₃W).1]; ring
  let ζ : ℝ := 1 / 3
  let c : ℝ := 1 / (Real.pi ^ 2 * ζ)
  have hc0 : 0 ≤ c := by dsimp [c, ζ]; positivity
  have hc1 : c ≤ 1 / 3 := by dsimp [c, ζ]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hB_eq0 : 2 / (Real.pi * ζ) - 2 * Real.pi * c = 0 := by
    dsimp [c]; field_simp [hpi_ne, show ζ ≠ 0 by dsimp [ζ]; norm_num]; ring
  have hz_off_nonstar : ∀ q ∉ W, |projOperatorPlaqZ4 (fun p => (n p : ℝ)) q| ≤ ζ := by
    intro q hq
    have hnq : q ≠ p₁ ∧ q ≠ p₂ ∧ q ≠ p₃ := by simpa [W, not_or] using hq
    rw [hz_eval q]
    calc |(n p₁ : ℝ) * projPlaqZ4 q p₁ + (n p₂ : ℝ) * projPlaqZ4 q p₂ +
          (n p₃ : ℝ) * projPlaqZ4 q p₃|
        ≤ |(n p₁ : ℝ) * projPlaqZ4 q p₁ + (n p₂ : ℝ) * projPlaqZ4 q p₂| +
            |(n p₃ : ℝ) * projPlaqZ4 q p₃| := abs_add_le _ _
      _ ≤ (|(n p₁ : ℝ) * projPlaqZ4 q p₁| + |(n p₂ : ℝ) * projPlaqZ4 q p₂|) +
            |(n p₃ : ℝ) * projPlaqZ4 q p₃| := add_le_add (abs_add_le _ _) le_rfl
      _ = |projPlaqZ4 q p₁| + |projPlaqZ4 q p₂| + |projPlaqZ4 q p₃| := by
          rw [abs_mul, abs_mul, abs_mul, (hn_sq p₁ hp₁W).2, (hn_sq p₂ hp₂W).2,
              (hn_sq p₃ hp₃W).2, one_mul, one_mul, one_mul]
      _ ≤ contactTZ4 + contactTZ4 + contactTZ4 := add_le_add
          (add_le_add (abs_projPlaqZ4_offDiag_le_contactTZ4 hnq.1)
            (abs_projPlaqZ4_offDiag_le_contactTZ4 hnq.2.1))
          (abs_projPlaqZ4_offDiag_le_contactTZ4 hnq.2.2)
      _ ≤ 1 / 3 := by linarith
  have hz_all_pos : ∀ p ∈ W, 0 ≤ (n p : ℝ) * projOperatorPlaqZ4 (fun q => (n q : ℝ)) p := by
    intro p hp
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hz_p1]; linarith
    · rw [hz_p2]; linarith
    · rw [hz_p3]; linarith
  have hvir := virial_lower_bound_of_positive_support hθ_bd hS_sum hd2 hn_supp hn_pm hj_eq
    (show (0 : ℝ) < ζ by dsimp [ζ]; norm_num) hc0 hc1 hz_off_nonstar hz_all_pos
    (by rw [hB_eq0]) (fun p _ => by rw [hB_eq0]; positivity)
  dsimp only at hvir
  rw [hB_eq0, zero_mul, zero_add, Finset.sum_insert hm1_not, Finset.sum_pair h23,
      hz_p1, hz_p2, hz_p3] at hvir
  have hmin_3t : ∀ u : ℝ, 3 * contactTZ4 ≤ u →
      36 * contactTZ4 ≤ min (4 * (u / ζ)) (2 + 2 * (u / ζ)) := by
    intro u hu; dsimp [ζ]; rw [le_min_iff]; constructor <;> linarith
  have hmin_base : ∀ u : ℝ, 1 / 2 - 2 * contactTZ4 ≤ u →
      6 - 24 * contactTZ4 ≤ min (4 * (u / ζ)) (2 + 2 * (u / ζ)) := by
    intro u hu; dsimp [ζ]; rw [le_min_iff]; constructor <;> linarith
  change -contactSZ4 ≤ m12 ∨ -contactSZ4 ≤ m13 ∨ -contactSZ4 ≤ m23 at hnonstar
  unfold contactSZ4 at hnonstar
  have hmain : 549 / 50 ≤
      min (4 * ((1 / 2 + m12 + m13) / ζ)) (2 + 2 * ((1 / 2 + m12 + m13) / ζ)) +
      (min (4 * ((1 / 2 + m12 + m23) / ζ)) (2 + 2 * ((1 / 2 + m12 + m23) / ζ)) +
       min (4 * ((1 / 2 + m13 + m23) / ζ)) (2 + 2 * ((1 / 2 + m13 + m23) / ζ))) := by
    rcases hnonstar with h12_ge | h13_ge | h23_ge
    · have a1 := hmin_3t (1 / 2 + m12 + m13) (by linarith)
      have a2 := hmin_3t (1 / 2 + m12 + m23) (by linarith)
      have a3 := hmin_base (1 / 2 + m13 + m23) (by linarith)
      linarith
    · have a1 := hmin_3t (1 / 2 + m12 + m13) (by linarith)
      have a2 := hmin_base (1 / 2 + m12 + m23) (by linarith)
      have a3 := hmin_3t (1 / 2 + m13 + m23) (by linarith)
      linarith
    · have a1 := hmin_base (1 / 2 + m12 + m13) (by linarith)
      have a2 := hmin_3t (1 / 2 + m12 + m23) (by linarith)
      have a3 := hmin_3t (1 / 2 + m13 + m23) (by linarith)
      linarith
  have herr_ub : Real.sqrt (∑' p : PlaquetteZ4,
      closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2) *
      (c * Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2)) ≤ 1 / 8 := by
    have hc_θ : c * Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2) ≤ (1 / 3) * (15 / 2) :=
      mul_le_mul hc1 hθ_norm (Real.sqrt_nonneg _) (by norm_num)
    have hm := mul_le_mul hres hc_θ (by positivity) (by norm_num)
    linarith
  linarith

/-- Exclusion of `k = 3` signed monopole fillings (both non-star and 3-plane star) under
`S ≤ 54 / 5` and `ρ ≤ 1 / 20`. -/
theorem no_three_faces_of_small_residual
    {θ : PlaquetteZ4 → ℝ} (hθ_bd : ∀ p : PlaquetteZ4, |θ p| ≤ Real.pi)
    (hS_sum : Summable (fun p : PlaquetteZ4 => 1 - Real.cos (θ p)))
    (hS_le : (∑' p : PlaquetteZ4, (1 - Real.cos (θ p))) ≤ 54 / 5)
    {j : Cube3Z4 → ℤ}
    (hd2 : ∀ c : Cube3Z4, d2Z4 (fun p => θ p / (2 * Real.pi)) c = (j c : ℝ))
    {W : Finset PlaquetteZ4} {n : PlaquetteZ4 → ℤ}
    (hk3 : W.card = 3)
    (hn_supp : ∀ p ∉ W, n p = 0)
    (hn_pm : ∀ p ∈ W, n p = 1 ∨ n p = -1)
    (hj_eq : ∀ c : Cube3Z4, j c = d2Z4 n c)
    (hres : Real.sqrt (∑' p : PlaquetteZ4,
      closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2) ≤ 1 / 20) :
    False := by
  obtain ⟨p₁, hp₁W⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  have hc2 : (W.erase p₁).card = 2 := by rw [Finset.card_erase_of_mem hp₁W, hk3]
  obtain ⟨p₂, p₃, h23, hpair⟩ := Finset.card_eq_two.mp hc2
  have hp₂_er : p₂ ∈ W.erase p₁ := by rw [hpair]; simp
  have hp₃_er : p₃ ∈ W.erase p₁ := by rw [hpair]; simp
  have h12 : p₁ ≠ p₂ := (Finset.mem_erase.mp hp₂_er).1.symm
  have h13 : p₁ ≠ p₃ := (Finset.mem_erase.mp hp₃_er).1.symm
  have hW_eq : W = {p₁, p₂, p₃} := by rw [← Finset.insert_erase hp₁W, hpair]
  subst hW_eq
  by_cases hstar :
      (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ < -contactSZ4 ∧
      (n p₁ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₁ p₃ < -contactSZ4 ∧
      (n p₂ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₂ p₃ < -contactSZ4
  · exact no_three_faces_star_of_small_residual hθ_bd hS_sum hS_le hd2 h12 h13 h23
      hn_supp hn_pm hj_eq hstar.1 hstar.2.1 hstar.2.2 hres
  · have hnonstar :
        -contactSZ4 ≤ (n p₁ : ℝ) * (n p₂ : ℝ) * projPlaqZ4 p₁ p₂ ∨
        -contactSZ4 ≤ (n p₁ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₁ p₃ ∨
        -contactSZ4 ≤ (n p₂ : ℝ) * (n p₃ : ℝ) * projPlaqZ4 p₂ p₃ := by
      by_contra hnot
      rw [not_or, not_or, not_le, not_le, not_le] at hnot
      exact hstar hnot
    exact no_three_faces_nonstar_of_small_residual hθ_bd hS_sum hS_le hd2 h12 h13 h23
      hn_supp hn_pm hj_eq hnonstar hres

/-- Cauchy–Schwarz bound `(d2Z4 e c)² ≤ 6 * ∑' p, e p ^ 2` for any square-summable 2-cochain `e`. -/
private theorem sq_d2Z4_le_six_tsum_sq {e : PlaquetteZ4 → ℝ}
    (he : Summable (fun p : PlaquetteZ4 => e p ^ 2)) (c₀ : Cube3Z4) :
    d2Z4 e c₀ ^ 2 ≤ 6 * ∑' p : PlaquetteZ4, e p ^ 2 := by
  rcases c₀ with ⟨x₀, ⟨⟨α, β, γ⟩, h1, h2⟩⟩
  let c : Cube3Z4 := mkCube3 x₀ α β γ h1 h2
  change d2Z4 e c ^ 2 ≤ 6 * ∑' p : PlaquetteZ4, e p ^ 2
  have hne_bc : cubeFace_bc_hi c ≠ cubeFace_bc_lo c := fun h => by
    have hc := congrArg (fun p => p.1.1 α) h
    simp [c, cubeFace_bc_hi, cubeFace_bc_lo, mkCube3, mkPlaq, shiftSiteZ4] at hc
  have hne_ac : cubeFace_ac_hi c ≠ cubeFace_ac_lo c := fun h => by
    have hc := congrArg (fun p => p.1.1 β) h
    simp [c, cubeFace_ac_hi, cubeFace_ac_lo, mkCube3, mkPlaq, shiftSiteZ4] at hc
  have hne_ab : cubeFace_ab_hi c ≠ cubeFace_ab_lo c := fun h => by
    have hc := congrArg (fun p => p.1.1 γ) h
    simp [c, cubeFace_ab_hi, cubeFace_ab_lo, mkCube3, mkPlaq, shiftSiteZ4] at hc
  have hdir12 : ∀ p₁ ∈ ({cubeFace_bc_hi c, cubeFace_bc_lo c} : Finset PlaquetteZ4),
      ∀ p₂ ∈ ({cubeFace_ac_hi c, cubeFace_ac_lo c} : Finset PlaquetteZ4), p₁ ≠ p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have d1 : p₁.1.2.1 = β := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁; rcases hp₁ with rfl | rfl <;> rfl
    have d2 : p₂.1.2.1 = α := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp₂; rcases hp₂ with rfl | rfl <;> rfl
    exact ne_of_lt h1 (d2.symm.trans ((congrArg (fun p => p.1.2.1) heq).symm.trans d1))
  have hdir3 : ∀ p₁ ∈ ({cubeFace_bc_hi c, cubeFace_bc_lo c, cubeFace_ac_hi c, cubeFace_ac_lo c} :
      Finset PlaquetteZ4),
      ∀ p₂ ∈ ({cubeFace_ab_hi c, cubeFace_ab_lo c} : Finset PlaquetteZ4), p₁ ≠ p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have d1 : p₁.1.2.2 = γ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁
      rcases hp₁ with rfl | rfl | rfl | rfl <;> rfl
    have d2 : p₂.1.2.2 = β := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp₂; rcases hp₂ with rfl | rfl <;> rfl
    exact ne_of_lt h2 (d2.symm.trans ((congrArg (fun p => p.1.2.2) heq).symm.trans d1))
  have n1 : cubeFace_bc_hi c ∉ ({cubeFace_bc_lo c, cubeFace_ac_hi c, cubeFace_ac_lo c,
      cubeFace_ab_hi c, cubeFace_ab_lo c} : Finset PlaquetteZ4) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_bc, hdir12 _ (by simp) _ (by simp), hdir12 _ (by simp) _ (by simp),
      hdir3 _ (by simp) _ (by simp), hdir3 _ (by simp) _ (by simp)⟩
  have n2 : cubeFace_bc_lo c ∉ ({cubeFace_ac_hi c, cubeFace_ac_lo c,
      cubeFace_ab_hi c, cubeFace_ab_lo c} : Finset PlaquetteZ4) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hdir12 _ (by simp) _ (by simp), hdir12 _ (by simp) _ (by simp),
      hdir3 _ (by simp) _ (by simp), hdir3 _ (by simp) _ (by simp)⟩
  have n3 : cubeFace_ac_hi c ∉ ({cubeFace_ac_lo c,
      cubeFace_ab_hi c, cubeFace_ab_lo c} : Finset PlaquetteZ4) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne_ac, hdir3 _ (by simp) _ (by simp), hdir3 _ (by simp) _ (by simp)⟩
  have n4 : cubeFace_ac_lo c ∉ ({cubeFace_ab_hi c, cubeFace_ab_lo c} : Finset PlaquetteZ4) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hdir3 _ (by simp) _ (by simp), hdir3 _ (by simp) _ (by simp)⟩
  have n5 : cubeFace_ab_hi c ∉ ({cubeFace_ab_lo c} : Finset PlaquetteZ4) := by
    simp [hne_ab]
  have hsum6 : (∑ p ∈ cubeFaces6 c, e p ^ 2) =
      e (cubeFace_bc_hi c) ^ 2 + e (cubeFace_bc_lo c) ^ 2 +
      e (cubeFace_ac_hi c) ^ 2 + e (cubeFace_ac_lo c) ^ 2 +
      e (cubeFace_ab_hi c) ^ 2 + e (cubeFace_ab_lo c) ^ 2 := by
    unfold cubeFaces6
    rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_insert n3,
        Finset.sum_insert n4, Finset.sum_insert n5, Finset.sum_singleton]
    ring
  have hcs6 : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      ((a1 - a2) - (a3 - a4) + (a5 - a6)) ^ 2 ≤
        6 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2) := by
    intro a1 a2 a3 a4 a5 a6
    have hid : 6 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2) -
        ((a1 - a2) - (a3 - a4) + (a5 - a6)) ^ 2 =
        (a1 + a2) ^ 2 + (a1 + a3) ^ 2 + (a1 - a4) ^ 2 + (a1 - a5) ^ 2 + (a1 + a6) ^ 2 +
        (a2 - a3) ^ 2 + (a2 + a4) ^ 2 + (a2 + a5) ^ 2 + (a2 - a6) ^ 2 +
        (a3 + a4) ^ 2 + (a3 + a5) ^ 2 + (a3 - a6) ^ 2 +
        (a4 - a5) ^ 2 + (a4 + a6) ^ 2 + (a5 + a6) ^ 2 := by ring
    have hnn : 0 ≤ (a1 + a2) ^ 2 + (a1 + a3) ^ 2 + (a1 - a4) ^ 2 + (a1 - a5) ^ 2 + (a1 + a6) ^ 2 +
        (a2 - a3) ^ 2 + (a2 + a4) ^ 2 + (a2 + a5) ^ 2 + (a2 - a6) ^ 2 +
        (a3 + a4) ^ 2 + (a3 + a5) ^ 2 + (a3 - a6) ^ 2 +
        (a4 - a5) ^ 2 + (a4 + a6) ^ 2 + (a5 + a6) ^ 2 := by positivity
    linarith
  rw [d2Z4_eq_faces]
  calc ((e (cubeFace_bc_hi c) - e (cubeFace_bc_lo c)) -
        (e (cubeFace_ac_hi c) - e (cubeFace_ac_lo c)) +
        (e (cubeFace_ab_hi c) - e (cubeFace_ab_lo c))) ^ 2
      ≤ 6 * (e (cubeFace_bc_hi c) ^ 2 + e (cubeFace_bc_lo c) ^ 2 +
          e (cubeFace_ac_hi c) ^ 2 + e (cubeFace_ac_lo c) ^ 2 +
          e (cubeFace_ab_hi c) ^ 2 + e (cubeFace_ab_lo c) ^ 2) :=
        hcs6 _ _ _ _ _ _
    _ = 6 * ∑ p ∈ cubeFaces6 c, e p ^ 2 := by rw [hsum6]
    _ ≤ 6 * ∑' p : PlaquetteZ4, e p ^ 2 :=
        mul_le_mul_of_nonneg_left (he.sum_le_tsum _ fun _ _ => sq_nonneg _) (by norm_num)

/-- **Zero-Current (`k = 0`) `π`-Sheet Exclusion & Two-Step Quantitative Bootstrap**:
If `∀ p, |θ p| ≤ π`, `∑'_p (1 - cos θ_p) ≤ 54 / 5`, `∀ c, d2Z4 θ c = 0`, and
`‖(I - P)(sin θ)‖₂ ≤ 1 / 20`, then `‖θ‖₂ ≤ (π / 3) ‖(I - P)(sin θ)‖₂`. -/
theorem zero_current_quantitative_bootstrap
    {θ : PlaquetteZ4 → ℝ} (hθ_bd : ∀ p : PlaquetteZ4, |θ p| ≤ Real.pi)
    (hS_sum : Summable (fun p : PlaquetteZ4 => 1 - Real.cos (θ p)))
    (hS_le : (∑' p : PlaquetteZ4, (1 - Real.cos (θ p))) ≤ 54 / 5)
    (hd2_θ : ∀ c : Cube3Z4, d2Z4 θ c = 0)
    (hres : Real.sqrt (∑' p : PlaquetteZ4,
      closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2) ≤ 1 / 20) :
    Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2) ≤
      (Real.pi / 3) *
        Real.sqrt (∑' p : PlaquetteZ4,
          closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
  have hθ2 : Summable (fun p : PlaquetteZ4 => θ p ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun p => sq_le_pi_sq_div_two_mul_one_sub_cos_of_abs_le (hθ_bd p))
      (hS_sum.mul_left _)
  have hsin2 : Summable (fun p : PlaquetteZ4 => Real.sin (θ p) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun p => by
        have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ p)) 2
        rwa [sq_abs, sq_abs] at h)
      hθ2
  let r : PlaquetteZ4 → ℝ := closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q))
  have hr2 : Summable (fun p : PlaquetteZ4 => r p ^ 2) :=
    summable_sq_closedProjOperatorPlaqZ4 hsin2
  let normθ : ℝ := Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2)
  let ρ : ℝ := Real.sqrt (∑' p : PlaquetteZ4, r p ^ 2)
  have hθ_norm : normθ ≤ 15 / 2 := by
    have h1 : (∑' p : PlaquetteZ4, θ p ^ 2) ≤ (Real.pi ^ 2 / 2) * (54 / 5) := by
      calc (∑' p : PlaquetteZ4, θ p ^ 2)
          ≤ ∑' p : PlaquetteZ4, (Real.pi ^ 2 / 2) * (1 - Real.cos (θ p)) :=
            Summable.tsum_le_tsum
              (fun p => sq_le_pi_sq_div_two_mul_one_sub_cos_of_abs_le (hθ_bd p))
              hθ2 (hS_sum.mul_left _)
        _ = (Real.pi ^ 2 / 2) * ∑' p : PlaquetteZ4, (1 - Real.cos (θ p)) := tsum_mul_left
        _ ≤ (Real.pi ^ 2 / 2) * (54 / 5) := mul_le_mul_of_nonneg_left hS_le (by positivity)
    have h2 : (Real.pi ^ 2 / 2) * (54 / 5) ≤ (15 / 2 : ℝ) ^ 2 := by nlinarith
    have h3 := Real.sqrt_le_sqrt (le_trans h1 h2)
    rwa [Real.sqrt_sq (by norm_num)] at h3
  -- Orthogonality `⟨θ, sin θ⟩ = ⟨θ, r⟩ ≤ ‖θ‖₂ ρ`:
  have hθsin_sum : Summable (fun p : PlaquetteZ4 => θ p * Real.sin (θ p)) :=
    (tsum_mul_abs_le_sqrt_tsum_sq hθ2 hsin2).2.1
  have hθsin_le : (∑' p : PlaquetteZ4, θ p * Real.sin (θ p)) ≤ normθ * ρ := by
    have horth := tsum_mul_eq_zero_of_d2Z4_eq_zero_of_d1StarZ4_eq_zero
      hθ2 (summable_sq_projOperatorPlaqZ4 hsin2).1 hd2_θ (d1StarZ4_projOperatorPlaqZ4 hsin2)
    have s_θr := (tsum_mul_abs_le_sqrt_tsum_sq hθ2 hr2).2.1
    have s_θp := (tsum_mul_abs_le_sqrt_tsum_sq hθ2 (summable_sq_projOperatorPlaqZ4 hsin2).1).2.1
    have hpt : (fun p : PlaquetteZ4 => θ p * Real.sin (θ p)) =
        fun p => θ p * r p + θ p * projOperatorPlaqZ4 (fun q => Real.sin (θ q)) p := by
      funext p; dsimp [r]; unfold closedProjOperatorPlaqZ4; ring
    rw [hpt, Summable.tsum_add s_θr s_θp, horth, add_zero]
    exact le_trans (le_abs_self _) (tsum_mul_abs_le_sqrt_tsum_sq hθ2 hr2).2.2
  have hθsin_38 : (∑' p : PlaquetteZ4, θ p * Real.sin (θ p)) ≤ 3 / 8 := by
    have hm : normθ * ρ ≤ (15 / 2 : ℝ) * (1 / 20) :=
      mul_le_mul hθ_norm hres (Real.sqrt_nonneg _) (by norm_num)
    linarith
  -- Integer `π`-sheet cochain `m` and remainder `e`:
  let m (p : PlaquetteZ4) : ℤ :=
    if Real.pi / 2 < θ p then 1 else if θ p < -(Real.pi / 2) then -1 else 0
  let e (p : PlaquetteZ4) : ℝ := θ p - Real.pi * (m p : ℝ)
  have he_bounds : ∀ p : PlaquetteZ4,
      |e p| ≤ Real.pi / 2 ∧ e p ^ 2 ≤ (Real.pi / 2) * (θ p * Real.sin (θ p)) := by
    intro p
    have hbd := abs_le.mp (hθ_bd p)
    dsimp [e, m]
    split_ifs with hhi hlo
    · push_cast
      let u : ℝ := Real.pi - θ p
      have hu0 : 0 ≤ u := by dsimp [u]; linarith
      have hu1 : u ≤ Real.pi / 2 := by dsimp [u]; linarith
      have he_eq : θ p - Real.pi * 1 = -u := by dsimp [u]; ring
      rw [he_eq, abs_neg, abs_of_nonneg hu0]
      refine ⟨hu1, ?_⟩
      have hsin_eq : Real.sin (θ p) = Real.sin u := by
        have h1 : θ p = Real.pi - u := by dsimp [u]; ring
        rw [h1, Real.sin_pi_sub]
      have hjord := Real.mul_le_sin hu0 hu1
      have hsin_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith)
      have hu_le_θ : u ≤ θ p := by dsimp [u]; linarith
      rw [hsin_eq]
      calc (-u) ^ 2 = (Real.pi / 2) * (u * ((2 / Real.pi) * u)) := by field_simp [hpi_ne]
        _ ≤ (Real.pi / 2) * (u * Real.sin u) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjord hu0) (by positivity)
        _ ≤ (Real.pi / 2) * (θ p * Real.sin u) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu_le_θ hsin_nn) (by positivity)
    · push_cast
      let u : ℝ := Real.pi + θ p
      have hu0 : 0 ≤ u := by dsimp [u]; linarith
      have hu1 : u ≤ Real.pi / 2 := by dsimp [u]; linarith
      have he_eq : θ p - Real.pi * (-1) = u := by dsimp [u]; ring
      rw [he_eq, abs_of_nonneg hu0]
      refine ⟨hu1, ?_⟩
      have hsin_eq : Real.sin (-θ p) = Real.sin u := by
        have h1 : -θ p = Real.pi - u := by dsimp [u]; ring
        rw [h1, Real.sin_pi_sub]
      have hjord := Real.mul_le_sin hu0 hu1
      have hsin_nn : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith)
      have hu_le_negθ : u ≤ -θ p := by dsimp [u]; linarith
      have hθsin : θ p * Real.sin (θ p) = (-θ p) * Real.sin u := by
        rw [← hsin_eq, Real.sin_neg]; ring
      rw [hθsin]
      calc u ^ 2 = (Real.pi / 2) * (u * ((2 / Real.pi) * u)) := by field_simp [hpi_ne]
        _ ≤ (Real.pi / 2) * (u * Real.sin u) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjord hu0) (by positivity)
        _ ≤ (Real.pi / 2) * ((-θ p) * Real.sin u) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu_le_negθ hsin_nn) (by positivity)
    · push_cast
      simp only [mul_zero, sub_zero]
      have habs : |θ p| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨habs, ?_⟩
      let u : ℝ := |θ p|
      have hu0 : 0 ≤ u := abs_nonneg _
      have hjord := Real.mul_le_sin hu0 habs
      have hθsin : θ p * Real.sin (θ p) = u * Real.sin u := by
        dsimp [u]
        rcases le_or_gt 0 (θ p) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Real.sin_neg]; ring
      rw [hθsin, ← sq_abs]
      calc u ^ 2 = (Real.pi / 2) * (u * ((2 / Real.pi) * u)) := by field_simp [hpi_ne]
        _ ≤ (Real.pi / 2) * (u * Real.sin u) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjord hu0) (by positivity)
  have he2_sum : Summable (fun p : PlaquetteZ4 => e p ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun p => (he_bounds p).2) (hθsin_sum.mul_left _)
  have he2_le : (∑' p : PlaquetteZ4, e p ^ 2) ≤ 3 * Real.pi / 16 := by
    calc (∑' p : PlaquetteZ4, e p ^ 2)
        ≤ ∑' p : PlaquetteZ4, (Real.pi / 2) * (θ p * Real.sin (θ p)) :=
          Summable.tsum_le_tsum (fun p => (he_bounds p).2) he2_sum (hθsin_sum.mul_left _)
      _ = (Real.pi / 2) * ∑' p : PlaquetteZ4, θ p * Real.sin (θ p) := tsum_mul_left
      _ ≤ (Real.pi / 2) * (3 / 8) := mul_le_mul_of_nonneg_left hθsin_38 (by positivity)
      _ = 3 * Real.pi / 16 := by ring
  -- Finite support of `m`:
  have hm_fin : {p : PlaquetteZ4 | m p ≠ 0}.Finite := by
    by_contra hinf
    change {p : PlaquetteZ4 | m p ≠ 0}.Infinite at hinf
    have hpos : 0 < (Real.pi / 2) ^ 2 := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt ((∑' p : PlaquetteZ4, θ p ^ 2) / (Real.pi / 2) ^ 2)
    have hM' : (∑' p : PlaquetteZ4, θ p ^ 2) < (M : ℝ) * (Real.pi / 2) ^ 2 :=
      (div_lt_iff₀ hpos).mp hM
    obtain ⟨F, hF, hcard⟩ := hinf.exists_subset_card_eq M
    have hle : (∑ p ∈ F, θ p ^ 2) ≤ ∑' p : PlaquetteZ4, θ p ^ 2 :=
      hθ2.sum_le_tsum F fun _ _ => sq_nonneg _
    have hge : (M : ℝ) * (Real.pi / 2) ^ 2 ≤ ∑ p ∈ F, θ p ^ 2 := by
      have h1 := Finset.sum_le_sum fun p hp => by
        have hnz : m p ≠ 0 := hF hp
        have habs_gt : Real.pi / 2 ≤ |θ p| := by
          dsimp [m] at hnz
          split_ifs at hnz with h1 h2
          · exact le_trans (by linarith) (le_abs_self _)
          · exact le_trans (by linarith) (neg_le_abs _)
          · exact absurd rfl hnz
        have hsq := pow_le_pow_left₀ (by positivity) habs_gt 2
        rwa [sq_abs] at hsq
      simp only [Finset.sum_const, hcard, nsmul_eq_mul] at h1
      exact h1
    linarith
  let S_m : Finset PlaquetteZ4 := hm_fin.toFinset
  have hm_supp : ∀ p ∉ S_m, m p = 0 := fun p hp => by
    by_contra hnz; exact hp (hm_fin.mem_toFinset.mpr hnz)
  -- `d2Z4 m = 0`:
  have hd2_m : ∀ c : Cube3Z4, d2Z4 m c = 0 := by
    intro c
    have hrel : Real.pi * ((d2Z4 m c : ℤ) : ℝ) = -d2Z4 e c := by
      have h0 := hd2_θ c
      rw [d2Z4_eq_faces] at h0
      rw [d2Z4_eq_faces m, d2Z4_eq_faces e]
      dsimp [e]; push_cast; linarith
    have hsq : (Real.pi * ((d2Z4 m c : ℤ) : ℝ)) ^ 2 < Real.pi ^ 2 := by
      rw [hrel, neg_sq]
      calc d2Z4 e c ^ 2 ≤ 6 * ∑' p : PlaquetteZ4, e p ^ 2 := sq_d2Z4_le_six_tsum_sq he2_sum c
        _ ≤ 6 * (3 * Real.pi / 16) := mul_le_mul_of_nonneg_left he2_le (by norm_num)
        _ < Real.pi ^ 2 := by nlinarith
    have hdm_sq : ((d2Z4 m c : ℤ) : ℝ) ^ 2 < 1 := by
      rw [mul_pow] at hsq
      nlinarith [sq_pos_of_pos hpi_pos]
    have habs_lt : |((d2Z4 m c : ℤ) : ℝ)| < 1 := by
      rw [← sq_lt_one_iff_abs_lt_one]; exact hdm_sq
    rcases abs_lt.mp habs_lt with ⟨hl, hr⟩
    have hl' : -1 < d2Z4 m c := by exact_mod_cast hl
    have hr' : d2Z4 m c < 1 := by exact_mod_cast hr
    omega
  -- `m = 0` everywhere (otherwise `≥ 6` faces give `S ≥ 12 - 3π/32 > 54/5`):
  have hm_zero : ∀ p : PlaquetteZ4, m p = 0 := by
    by_contra hnz
    rw [not_forall] at hnz
    have h6 := six_le_card_support_of_d2Z4_eq_zero hm_supp hd2_m hnz
    let F_nz := S_m.filter (fun p => m p ≠ 0)
    have hF_card : (6 : ℝ) ≤ (F_nz.card : ℝ) := by exact_mod_cast h6
    have hpt_def : ∀ p ∈ F_nz, 2 - e p ^ 2 / 2 ≤ 1 - Real.cos (θ p) := by
      intro p hp
      have hmp_nz : m p ≠ 0 := (Finset.mem_filter.mp hp).2
      have hcos_neg : Real.cos (θ p) = -Real.cos (e p) := by
        have hθ_eq : θ p = e p + Real.pi * (m p : ℝ) := by dsimp [e]; ring
        have hm_cases : m p = 1 ∨ m p = -1 := by
          dsimp [m] at hmp_nz ⊢
          split_ifs at hmp_nz ⊢ with h1 h2
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hmp_nz
        rcases hm_cases with hm1 | hmm1
        · rw [hθ_eq, hm1]; push_cast; rw [mul_one, Real.cos_add_pi]
        · rw [hθ_eq, hmm1]; push_cast
          have hsub : e p + Real.pi * (-1) = e p - Real.pi := by ring
          rw [hsub, Real.cos_sub_pi]
      have hcos_e : 1 - e p ^ 2 / 2 ≤ Real.cos (e p) := by
        rw [← Real.cos_abs, ← sq_abs]
        exact (trig_taylor_bounds_of_nonneg (abs_nonneg _)).2.1
      linarith
    have hS_ge_F : (∑ p ∈ F_nz, (1 - Real.cos (θ p))) ≤
        ∑' p : PlaquetteZ4, (1 - Real.cos (θ p)) :=
      hS_sum.sum_le_tsum F_nz fun p _ => by linarith [Real.cos_le_one (θ p)]
    have hF_lb : 2 * (F_nz.card : ℝ) - (1 / 2) * (∑ p ∈ F_nz, e p ^ 2) ≤
        ∑ p ∈ F_nz, (1 - Real.cos (θ p)) := by
      have h1 := Finset.sum_le_sum hpt_def
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (∑ x ∈ F_nz, e x ^ 2 / 2) = (1 / 2) * ∑ x ∈ F_nz, e x ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have he_F_le : (∑ p ∈ F_nz, e p ^ 2) ≤ 3 * Real.pi / 16 :=
      le_trans (he2_sum.sum_le_tsum F_nz fun _ _ => sq_nonneg _) he2_le
    linarith
  -- Now `∀ p, m p = 0`, so `e p = θ p` and `|θ p| ≤ π / 2`:
  have he_eq_θ : ∀ p : PlaquetteZ4, e p = θ p := fun p => by
    dsimp [e]; rw [hm_zero p]; simp
  -- Step 1: `‖θ‖₂ ≤ (π / 2) ρ ≤ 1 / 10`:
  have hstep1 : normθ ≤ (Real.pi / 2) * ρ := by
    have hsq : normθ ^ 2 ≤ ((Real.pi / 2) * ρ) * normθ := by
      dsimp [normθ]
      rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
      calc (∑' p : PlaquetteZ4, θ p ^ 2)
          ≤ ∑' p : PlaquetteZ4, (Real.pi / 2) * (θ p * Real.sin (θ p)) :=
            Summable.tsum_le_tsum
              (fun p => by have h := (he_bounds p).2; rwa [he_eq_θ p] at h)
              hθ2 (hθsin_sum.mul_left _)
        _ = (Real.pi / 2) * ∑' p : PlaquetteZ4, θ p * Real.sin (θ p) := tsum_mul_left
        _ ≤ (Real.pi / 2) * (normθ * ρ) := mul_le_mul_of_nonneg_left hθsin_le (by positivity)
        _ = ((Real.pi / 2) * ρ) * normθ := by ring
    by_cases h0 : normθ = 0
    · rw [h0]; positivity
    · have hpos : 0 < normθ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      nlinarith
  have hnorm_le_tenth : normθ ≤ 1 / 10 := by
    have h1 : (Real.pi / 2) * ρ ≤ (3.1416 / 2) * (1 / 20) :=
      mul_le_mul (by linarith) hres (Real.sqrt_nonneg _) (by norm_num)
    linarith
  -- Step 2: `∀ p, |θ p| ≤ 1 / 10` gives `θ p ^ 2 ≤ (π / 3) θ p sin(θ p)` and `‖θ‖₂ ≤ (π / 3) ρ`:
  have hpt_pi3 : ∀ p : PlaquetteZ4, θ p ^ 2 ≤ (Real.pi / 3) * (θ p * Real.sin (θ p)) := by
    intro p
    have hp_sq : θ p ^ 2 ≤ normθ ^ 2 := by
      dsimp [normθ]
      rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
      have h := hθ2.sum_le_tsum ({p} : Finset PlaquetteZ4) fun _ _ => sq_nonneg _
      simpa using h
    have habs_le : |θ p| ≤ 1 / 10 := by
      have h1 : |θ p| ≤ normθ := abs_le.mpr (abs_le_of_sq_le_sq' hp_sq (Real.sqrt_nonneg _))
      exact le_trans h1 hnorm_le_tenth
    let u : ℝ := |θ p|
    have hu0 : 0 ≤ u := abs_nonneg _
    have hu_sin : u * (599 / 600) ≤ Real.sin u := by
      have h3 := (trig_taylor_bounds_of_nonneg hu0).2.2.1
      have hu2 : u ^ 2 ≤ 1 / 100 := by
        have h := pow_le_pow_left₀ hu0 habs_le 2; norm_num at h; exact h
      have hcub : u ^ 3 / 6 ≤ u * (1 / 600) := by
        calc u ^ 3 / 6 = u * (u ^ 2 / 6) := by ring
          _ ≤ u * ((1 / 100) / 6) := mul_le_mul_of_nonneg_left (by linarith) hu0
          _ = u * (1 / 600) := by ring
      linarith
    have hcoeff : 3 / Real.pi ≤ 599 / 600 := by
      rw [div_le_iff₀ hpi_pos]; linarith
    have h3pi_sin : (3 / Real.pi) * u ≤ Real.sin u :=
      le_trans (by have h := mul_le_mul_of_nonneg_left hcoeff hu0; linarith) hu_sin
    have hθsin_eq : θ p * Real.sin (θ p) = u * Real.sin u := by
      dsimp [u]
      rcases le_or_gt 0 (θ p) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg]; ring
    rw [hθsin_eq, ← sq_abs]
    calc u ^ 2 = (Real.pi / 3) * (u * ((3 / Real.pi) * u)) := by field_simp [hpi_ne]
      _ ≤ (Real.pi / 3) * (u * Real.sin u) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3pi_sin hu0) (by positivity)
  have hsq2 : normθ ^ 2 ≤ ((Real.pi / 3) * ρ) * normθ := by
    dsimp [normθ]
    rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
    calc (∑' p : PlaquetteZ4, θ p ^ 2)
        ≤ ∑' p : PlaquetteZ4, (Real.pi / 3) * (θ p * Real.sin (θ p)) :=
          Summable.tsum_le_tsum hpt_pi3 hθ2 (hθsin_sum.mul_left _)
      _ = (Real.pi / 3) * ∑' p : PlaquetteZ4, θ p * Real.sin (θ p) := tsum_mul_left
      _ ≤ (Real.pi / 3) * (normθ * ρ) := mul_le_mul_of_nonneg_left hθsin_le (by positivity)
      _ = ((Real.pi / 3) * ρ) * normθ := by ring
  by_cases h0 : normθ = 0
  · dsimp [normθ, ρ] at h0 ⊢; rw [h0]; positivity
  · have hpos : 0 < normθ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    nlinarith

/-- **Quantitative Torus Cochain Stability Theorem on `ℤ⁴`**:
Whenever a principal plaquette angle cochain `θ : PlaquetteZ4 → (-π, π]` (`∀ p, |θ p| ≤ π`) has
defect action `∑'_p (1 - cos θ_p) ≤ 54 / 5`, finitely supported integer monopole current
`d₂(θ / 2π) = j`, and approximate stationarity residual `‖(I - P)(sin θ)‖₂ ≤ 1 / 20`,
the monopole current vanishes identically (`∀ c, j c = 0`) and
`‖θ‖₂ ≤ (π / 3) ‖(I - P)(sin θ)‖₂`. -/
theorem torus_cochain_quantitative_stability
    {θ : PlaquetteZ4 → ℝ} (hθ_bd : ∀ p : PlaquetteZ4, |θ p| ≤ Real.pi)
    (hS_sum : Summable (fun p : PlaquetteZ4 => 1 - Real.cos (θ p)))
    (hS_le : (∑' p : PlaquetteZ4, (1 - Real.cos (θ p))) ≤ 54 / 5)
    {j : Cube3Z4 → ℤ} {C : Finset Cube3Z4}
    (hj : ∀ c ∉ C, j c = 0)
    (hd2 : ∀ c : Cube3Z4, d2Z4 (fun p => θ p / (2 * Real.pi)) c = (j c : ℝ))
    (hres : Real.sqrt (∑' p : PlaquetteZ4,
      closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2) ≤ 1 / 20) :
    (∀ c : Cube3Z4, j c = 0) ∧
      Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2) ≤
        (Real.pi / 3) *
          Real.sqrt (∑' p : PlaquetteZ4,
            closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2) := by
  obtain ⟨W, n, hW_le3, hn_supp, hn_pm, hj_eq⟩ :=
    exists_le_three_faces_filling_of_action_le hθ_bd hS_sum hS_le hj hd2
  have hW_cases : W.card = 0 ∨ (W.card = 1 ∨ W.card = 2) ∨ W.card = 3 := by omega
  rcases hW_cases with hk0 | hk12 | hk3
  · have hW_empty : W = ∅ := Finset.card_eq_zero.mp hk0
    have hn_zero : ∀ p : PlaquetteZ4, n p = 0 := fun p => hn_supp p (by simp [hW_empty])
    have hj_zero : ∀ c : Cube3Z4, j c = 0 := fun c => by
      rw [hj_eq c, d2Z4_eq_faces]; simp [hn_zero]
    have hd2_θ : ∀ c : Cube3Z4, d2Z4 θ c = 0 := fun c => by
      have h1 := hd2 c
      rw [hj_zero c, Int.cast_zero, d2Z4_eq_faces] at h1
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      have h1' : ((θ (cubeFace_bc_hi c) - θ (cubeFace_bc_lo c)) -
          (θ (cubeFace_ac_hi c) - θ (cubeFace_ac_lo c)) +
          (θ (cubeFace_ab_hi c) - θ (cubeFace_ab_lo c))) / (2 * Real.pi) = 0 := by
        linear_combination h1
      have hm := congrArg (fun t => (2 * Real.pi) * t) h1'
      rw [mul_div_cancel₀ _ h2pi, mul_zero] at hm
      rw [d2Z4_eq_faces]; exact hm
    exact ⟨hj_zero, zero_current_quantitative_bootstrap hθ_bd hS_sum hS_le hd2_θ hres⟩
  · exact False.elim
      (no_one_or_two_faces_of_small_residual hθ_bd hS_sum hS_le hd2 hk12 hn_supp hn_pm hj_eq hres)
  · exact False.elim
      (no_three_faces_of_small_residual hθ_bd hS_sum hS_le hd2 hk3 hn_supp hn_pm hj_eq hres)

/-- **Unconditional All-Amplitude Diagonal Cartan Stationary Action Gap on `ℤ⁴`**:
Every non-pure-gauge exact stationary `SU(2)` link configuration `U` lying in the diagonal Cartan
torus (`IsInCartanTorusZ4 U`) satisfies `54 / 5 < wilsonDefectActionZ4 U` and
`12 * Real.pi ^ 2 / 11 < wilsonDefectActionZ4 U` (with zero peak-defect cap). -/
theorem inCartanTorus_stationary_action_gap {U : LinkField (SUN 2)}
    (hU : IsInCartanTorusZ4 U) (hstat : IsStationaryWilsonZ4 U) (hnp : ¬ IsPureGaugeZ4 U) :
    (54 / 5 : ℝ) < wilsonDefectActionZ4 U ∧
      12 * Real.pi ^ 2 / 11 < wilsonDefectActionZ4 U := by
  have h54 : (54 / 5 : ℝ) < wilsonDefectActionZ4 U := by
    by_contra hle
    rw [not_lt] at hle
    let θ : PlaquetteZ4 → ℝ := cartanPlaqAngleZ4 U
    have hθ_bd : ∀ p : PlaquetteZ4, |θ p| ≤ Real.pi :=
      fun p => (cartanAngleSU2_bounds _).2.2
    have hdef_eq : (fun p : PlaquetteZ4 => 1 - Real.cos (θ p)) = plaquetteDefectZ4 U :=
      funext fun p => (plaquetteDefectZ4_eq_one_sub_cos hU p).1.symm
    have hS_sum : Summable (fun p : PlaquetteZ4 => 1 - Real.cos (θ p)) := by
      rw [hdef_eq]; exact hstat.1
    have hS_le : (∑' p : PlaquetteZ4, (1 - Real.cos (θ p))) ≤ 54 / 5 := by
      rw [hdef_eq]; exact hle
    obtain ⟨C, hC⟩ := exists_finset_support_cartanMonopoleCurrentZ4 hU hstat.1
    have hQ0 : ∀ p : PlaquetteZ4,
        closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p = 0 :=
      closedProjOperatorPlaqZ4_sin_eq_zero_of_stationary hU hstat
    have hres_eq0 : Real.sqrt (∑' p : PlaquetteZ4,
        closedProjOperatorPlaqZ4 (fun q => Real.sin (θ q)) p ^ 2) = 0 := by
      simp_rw [hQ0, zero_pow two_ne_zero, tsum_zero, Real.sqrt_zero]
    have hstab := (torus_cochain_quantitative_stability hθ_bd hS_sum hS_le hC
      (d2Z4_cartanPlaqAngle_div_two_pi hU) (by rw [hres_eq0]; norm_num)).2
    rw [hres_eq0, mul_zero] at hstab
    have hθ2_sum := (summable_sq_cartanPlaqAngleZ4 hU hstat.1).1
    have htsum_0 : (∑' p : PlaquetteZ4, θ p ^ 2) = 0 := by
      have hnn : 0 ≤ ∑' p : PlaquetteZ4, θ p ^ 2 := tsum_nonneg fun _ => sq_nonneg _
      have hle0 : Real.sqrt (∑' p : PlaquetteZ4, θ p ^ 2) ^ 2 ≤ 0 ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hstab 2
      rw [Real.sq_sqrt hnn] at hle0
      linarith
    have hflat : ∀ p : PlaquetteZ4, plaquetteDefectZ4 U p = 0 := fun p => by
      have hp2_le : θ p ^ 2 ≤ ∑' q : PlaquetteZ4, θ q ^ 2 := by
        have h := hθ2_sum.sum_le_tsum ({p} : Finset PlaquetteZ4) fun _ _ => sq_nonneg _
        simpa using h
      rw [htsum_0] at hp2_le
      have hp0 : θ p = 0 := sq_eq_zero_iff.mp (le_antisymm hp2_le (sq_nonneg _))
      rw [(plaquetteDefectZ4_eq_one_sub_cos hU p).1, show cartanPlaqAngleZ4 U p = θ p from rfl,
          hp0, Real.cos_zero, sub_self]
    exact hnp ((isPureGaugeZ4_iff_plaquetteDefectZ4_eq_zero (by decide) U).mpr hflat)
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have h12 : 12 * Real.pi ^ 2 / 11 < 54 / 5 := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 11)]
    nlinarith [Real.pi_pos]
  exact ⟨h54, lt_trans h12 h54⟩

/-- **Unconditional Gauge-Invariant Cartan Torus Stationary Action Gap on `ℤ⁴`**:
Every non-pure-gauge exact stationary `SU(2)` link configuration `U` that is gauge-equivalent to a
Cartan torus configuration (`IsCartanTorusFieldZ4 U`) satisfies
`54 / 5 < wilsonDefectActionZ4 U` and `12 * Real.pi ^ 2 / 11 < wilsonDefectActionZ4 U`. -/
theorem cartan_torus_stationary_action_gap {U : LinkField (SUN 2)}
    (hCartan : IsCartanTorusFieldZ4 U) (hstat : IsStationaryWilsonZ4 U)
    (hnp : ¬ IsPureGaugeZ4 U) :
    (54 / 5 : ℝ) < wilsonDefectActionZ4 U ∧
      12 * Real.pi ^ 2 / 11 < wilsonDefectActionZ4 U := by
  obtain ⟨g, hg⟩ := hCartan
  have hstat_g : IsStationaryWilsonZ4 (gaugeTransformZ4 g U) :=
    (isStationaryWilsonZ4_gaugeTransformZ4_iff g U).mpr hstat
  have hnp_g : ¬ IsPureGaugeZ4 (gaugeTransformZ4 g U) :=
    fun hp => hnp ((isPureGaugeZ4_gaugeTransformZ4_iff g U).mp hp)
  have hgap := inCartanTorus_stationary_action_gap hg hstat_g hnp_g
  rwa [(wilsonDefectActionZ4_gaugeTransformZ4 g U).2] at hgap

/-- **Unconditional Commuting-Based-Holonomy Stationary Action Gap on `ℤ⁴`**:
Every non-pure-gauge exact stationary `SU(2)` link configuration `U` on `ℤ⁴` whose based link
holonomies at `originSiteZ4` commute pairwise satisfies
`54 / 5 < wilsonDefectActionZ4 U` and `12 * Real.pi ^ 2 / 11 < wilsonDefectActionZ4 U`
(with zero pointwise plaquette-defect cap). -/
theorem commuting_holonomy_stationary_action_gap {U : LinkField (SUN 2)}
    (hcomm : ∀ e₁ e₂ : LinkZ4,
      basedLinkHolonomyZ4 U e₁ * basedLinkHolonomyZ4 U e₂ =
        basedLinkHolonomyZ4 U e₂ * basedLinkHolonomyZ4 U e₁)
    (hstat : IsStationaryWilsonZ4 U) (hnp : ¬ IsPureGaugeZ4 U) :
    (54 / 5 : ℝ) < wilsonDefectActionZ4 U ∧
      12 * Real.pi ^ 2 / 11 < wilsonDefectActionZ4 U :=
  cartan_torus_stationary_action_gap
    (isCartanTorusFieldZ4_of_commuting_basedHolonomy hcomm) hstat hnp


/-! ## Section 5A: 4D Discrete Loomis–Whitney `ℓ² → ℓ⁴` Sobolev Bound (`3 / 4`) & Closed-Cochain Coulomb Primitive -/

private theorem rpow_third_cubed {u : ℝ} (hu : 0 ≤ u) :
    (u ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = u := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
  norm_num

private theorem le_rpow_third_of_cubed_le {u X : ℝ} (hu : 0 ≤ u) (h : u ^ (3 : ℕ) ≤ X) :
    u ≤ X ^ ((1 : ℝ) / 3) := by
  have hu3 : 0 ≤ u ^ (3 : ℕ) := pow_nonneg hu 3
  have h1 : (u ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤ X ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hu3 h (by norm_num)
  have h2 : (u ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
  rwa [h2] at h1

private theorem am_gm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have hid : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
      (1 / 2) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by ring
  have hnn : 0 ≤ (1 / 2) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
    positivity
  linarith

private theorem finset_holder3 {α : Type*} (s : Finset α) (u v w : α → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, u i * v i * w i) ^ 3 ≤
      (∑ i ∈ s, u i ^ 3) * (∑ i ∈ s, v i ^ 3) * (∑ i ∈ s, w i ^ 3) := by
  let SU : ℝ := ∑ i ∈ s, u i ^ 3
  let SV : ℝ := ∑ i ∈ s, v i ^ 3
  let SW : ℝ := ∑ i ∈ s, w i ^ 3
  have hSU_nn : 0 ≤ SU := Finset.sum_nonneg fun i hi => pow_nonneg (hu i hi) 3
  have hSV_nn : 0 ≤ SV := Finset.sum_nonneg fun i hi => pow_nonneg (hv i hi) 3
  have hSW_nn : 0 ≤ SW := Finset.sum_nonneg fun i hi => pow_nonneg (hw i hi) 3
  by_cases h0 : SU = 0 ∨ SV = 0 ∨ SW = 0
  · rcases h0 with hU0 | hV0 | hW0
    · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => pow_nonneg (hu i hi) 3).mp hU0
      have hlhs : (∑ i ∈ s, u i * v i * w i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hui : u i = 0 := eq_zero_of_pow_eq_zero (hall i hi)
          simp [hui]
      dsimp [SU] at hU0; rw [hlhs, hU0]; norm_num
    · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => pow_nonneg (hv i hi) 3).mp hV0
      have hlhs : (∑ i ∈ s, u i * v i * w i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hvi : v i = 0 := eq_zero_of_pow_eq_zero (hall i hi)
          simp [hvi]
      dsimp [SV] at hV0; rw [hlhs, hV0]; norm_num
    · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => pow_nonneg (hw i hi) 3).mp hW0
      have hlhs : (∑ i ∈ s, u i * v i * w i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hwi : w i = 0 := eq_zero_of_pow_eq_zero (hall i hi)
          simp [hwi]
      dsimp [SW] at hW0; rw [hlhs, hW0]; norm_num
  · rw [not_or, not_or] at h0
    have hSU_pos : 0 < SU := lt_of_le_of_ne hSU_nn (Ne.symm h0.1)
    have hSV_pos : 0 < SV := lt_of_le_of_ne hSV_nn (Ne.symm h0.2.1)
    have hSW_pos : 0 < SW := lt_of_le_of_ne hSW_nn (Ne.symm h0.2.2)
    let U : ℝ := SU ^ ((1 : ℝ) / 3)
    let V : ℝ := SV ^ ((1 : ℝ) / 3)
    let W : ℝ := SW ^ ((1 : ℝ) / 3)
    have hU_pos : 0 < U := Real.rpow_pos_of_pos hSU_pos _
    have hV_pos : 0 < V := Real.rpow_pos_of_pos hSV_pos _
    have hW_pos : 0 < W := Real.rpow_pos_of_pos hSW_pos _
    have hU3 : U ^ 3 = SU := rpow_third_cubed hSU_nn
    have hV3 : V ^ 3 = SV := rpow_third_cubed hSV_nn
    have hW3 : W ^ 3 = SW := rpow_third_cubed hSW_nn
    have hsum_le :
        (∑ i ∈ s, 3 * ((u i / U) * (v i / V) * (w i / W))) ≤
          ∑ i ∈ s, ((u i / U) ^ 3 + (v i / V) ^ 3 + (w i / W) ^ 3) :=
      Finset.sum_le_sum fun i hi =>
        am_gm_three (div_nonneg (hu i hi) (le_of_lt hU_pos))
          (div_nonneg (hv i hi) (le_of_lt hV_pos))
          (div_nonneg (hw i hi) (le_of_lt hW_pos))
    have hlhs_eq :
        (∑ i ∈ s, 3 * ((u i / U) * (v i / V) * (w i / W))) =
          3 * ((∑ i ∈ s, u i * v i * w i) / (U * V * W)) := by
      rw [← Finset.mul_sum, Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hrhs_eq :
        (∑ i ∈ s, ((u i / U) ^ 3 + (v i / V) ^ 3 + (w i / W) ^ 3)) = 3 := by
      simp_rw [div_pow, Finset.sum_add_distrib, ← Finset.sum_div]
      change SU / U ^ 3 + SV / V ^ 3 + SW / W ^ 3 = 3
      rw [hU3, hV3, hW3, div_self (ne_of_gt hSU_pos), div_self (ne_of_gt hSV_pos),
          div_self (ne_of_gt hSW_pos)]
      norm_num
    rw [hlhs_eq, hrhs_eq] at hsum_le
    have hdiv_le : (∑ i ∈ s, u i * v i * w i) / (U * V * W) ≤ 1 := by linarith
    have hprod_pos : 0 < U * V * W := mul_pos (mul_pos hU_pos hV_pos) hW_pos
    have hle_uvw : (∑ i ∈ s, u i * v i * w i) ≤ U * V * W :=
      (div_le_one hprod_pos).mp hdiv_le
    have hlhs_nn : 0 ≤ ∑ i ∈ s, u i * v i * w i :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (mul_nonneg (hu i hi) (hv i hi)) (hw i hi)
    calc (∑ i ∈ s, u i * v i * w i) ^ 3
        ≤ (U * V * W) ^ 3 := pow_le_pow_left₀ hlhs_nn hle_uvw 3
      _ = U ^ 3 * V ^ 3 * W ^ 3 := by ring
      _ = SU * SV * SW := by rw [hU3, hV3, hW3]

private theorem finset_holder3_rpow {α : Type*} (s : Finset α) (U V W : α → ℝ)
    (hU : ∀ i ∈ s, 0 ≤ U i) (hV : ∀ i ∈ s, 0 ≤ V i) (hW : ∀ i ∈ s, 0 ≤ W i) :
    (∑ i ∈ s, U i ^ ((1 : ℝ) / 3) * V i ^ ((1 : ℝ) / 3) * W i ^ ((1 : ℝ) / 3)) ≤
      (∑ i ∈ s, U i) ^ ((1 : ℝ) / 3) *
        (∑ i ∈ s, V i) ^ ((1 : ℝ) / 3) *
        (∑ i ∈ s, W i) ^ ((1 : ℝ) / 3) := by
  let u (i : α) := U i ^ ((1 : ℝ) / 3)
  let v (i : α) := V i ^ ((1 : ℝ) / 3)
  let w (i : α) := W i ^ ((1 : ℝ) / 3)
  have hu : ∀ i ∈ s, 0 ≤ u i := fun i hi => Real.rpow_nonneg (hU i hi) _
  have hv : ∀ i ∈ s, 0 ≤ v i := fun i hi => Real.rpow_nonneg (hV i hi) _
  have hw : ∀ i ∈ s, 0 ≤ w i := fun i hi => Real.rpow_nonneg (hW i hi) _
  have hc := finset_holder3 s u v w hu hv hw
  have hsu : (∑ i ∈ s, u i ^ 3) = ∑ i ∈ s, U i :=
    Finset.sum_congr rfl fun i hi => rpow_third_cubed (hU i hi)
  have hsv : (∑ i ∈ s, v i ^ 3) = ∑ i ∈ s, V i :=
    Finset.sum_congr rfl fun i hi => rpow_third_cubed (hV i hi)
  have hsw : (∑ i ∈ s, w i ^ 3) = ∑ i ∈ s, W i :=
    Finset.sum_congr rfl fun i hi => rpow_third_cubed (hW i hi)
  rw [hsu, hsv, hsw] at hc
  have hlhs_nn : 0 ≤ ∑ i ∈ s, u i * v i * w i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hu i hi) (hv i hi)) (hw i hi)
  have h1 := le_rpow_third_of_cubed_le hlhs_nn hc
  have hSU_nn : 0 ≤ ∑ i ∈ s, U i := Finset.sum_nonneg hU
  have hSV_nn : 0 ≤ ∑ i ∈ s, V i := Finset.sum_nonneg hV
  have hSW_nn : 0 ≤ ∑ i ∈ s, W i := Finset.sum_nonneg hW
  rwa [Real.mul_rpow (mul_nonneg hSU_nn hSV_nn) hSW_nn,
       Real.mul_rpow hSU_nn hSV_nn] at h1

/-- **4D Discrete Loomis–Whitney Inequality on a Finite Box `I⁴ ⊂ ℤ⁴`**. -/
theorem loomis_whitney_4d_box (I : Finset ℤ) (B₀ B₁ B₂ B₃ : ℤ → ℤ → ℤ → ℝ)
    (h0 : ∀ a b c, 0 ≤ B₀ a b c) (h1 : ∀ a b c, 0 ≤ B₁ a b c)
    (h2 : ∀ a b c, 0 ≤ B₂ a b c) (h3 : ∀ a b c, 0 ≤ B₃ a b c) :
    (∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I,
      B₀ x1 x2 x3 ^ ((1 : ℝ) / 3) * B₁ x0 x2 x3 ^ ((1 : ℝ) / 3) *
        B₂ x0 x1 x3 ^ ((1 : ℝ) / 3) * B₃ x0 x1 x2 ^ ((1 : ℝ) / 3)) ^ 3 ≤
    (∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x1 ∈ I, B₀ x1 x2 x3) *
      (∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x0 ∈ I, B₁ x0 x2 x3) *
      (∑ x3 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₂ x0 x1 x3) *
      (∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₃ x0 x1 x2) := by
  let e : ℝ := (1 : ℝ) / 3
  have step0 : ∀ x1 x2 x3 : ℤ,
      (∑ x0 ∈ I,
        B₀ x1 x2 x3 ^ e * B₁ x0 x2 x3 ^ e * B₂ x0 x1 x3 ^ e * B₃ x0 x1 x2 ^ e) ≤
      (∑ x0 ∈ I, B₁ x0 x2 x3) ^ e *
        (B₀ x1 x2 x3 ^ e * (∑ x0 ∈ I, B₂ x0 x1 x3) ^ e * (∑ x0 ∈ I, B₃ x0 x1 x2) ^ e) := by
    intro x1 x2 x3
    have hpull : (∑ x0 ∈ I,
        B₀ x1 x2 x3 ^ e * B₁ x0 x2 x3 ^ e * B₂ x0 x1 x3 ^ e * B₃ x0 x1 x2 ^ e) =
        B₀ x1 x2 x3 ^ e *
          ∑ x0 ∈ I, B₁ x0 x2 x3 ^ e * B₂ x0 x1 x3 ^ e * B₃ x0 x1 x2 ^ e := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x0 _ => by ring
    rw [hpull]
    have hh := finset_holder3_rpow I (fun x0 => B₁ x0 x2 x3) (fun x0 => B₂ x0 x1 x3)
      (fun x0 => B₃ x0 x1 x2) (fun x0 _ => h1 x0 x2 x3) (fun x0 _ => h2 x0 x1 x3)
      (fun x0 _ => h3 x0 x1 x2)
    have hm := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (h0 x1 x2 x3) e)
    linarith
  have step1 : ∀ x2 x3 : ℤ,
      (∑ x1 ∈ I, ∑ x0 ∈ I,
        B₀ x1 x2 x3 ^ e * B₁ x0 x2 x3 ^ e * B₂ x0 x1 x3 ^ e * B₃ x0 x1 x2 ^ e) ≤
      (∑ x1 ∈ I, ∑ x0 ∈ I, B₂ x0 x1 x3) ^ e *
        ((∑ x1 ∈ I, B₀ x1 x2 x3) ^ e * (∑ x0 ∈ I, B₁ x0 x2 x3) ^ e *
          (∑ x1 ∈ I, ∑ x0 ∈ I, B₃ x0 x1 x2) ^ e) := by
    intro x2 x3
    have hsum1 := Finset.sum_le_sum fun x1 (_ : x1 ∈ I) => step0 x1 x2 x3
    rw [← Finset.mul_sum] at hsum1
    have hh := finset_holder3_rpow I (fun x1 => B₀ x1 x2 x3)
      (fun x1 => ∑ x0 ∈ I, B₂ x0 x1 x3) (fun x1 => ∑ x0 ∈ I, B₃ x0 x1 x2)
      (fun x1 _ => h0 x1 x2 x3)
      (fun x1 _ => Finset.sum_nonneg fun x0 _ => h2 x0 x1 x3)
      (fun x1 _ => Finset.sum_nonneg fun x0 _ => h3 x0 x1 x2)
    have hm := mul_le_mul_of_nonneg_left hh
      (Real.rpow_nonneg (Finset.sum_nonneg (s := I) fun x0 _ => h1 x0 x2 x3) e)
    linarith
  have step2 : ∀ x3 : ℤ,
      (∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I,
        B₀ x1 x2 x3 ^ e * B₁ x0 x2 x3 ^ e * B₂ x0 x1 x3 ^ e * B₃ x0 x1 x2 ^ e) ≤
      (∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₃ x0 x1 x2) ^ e *
        ((∑ x2 ∈ I, ∑ x1 ∈ I, B₀ x1 x2 x3) ^ e *
          (∑ x2 ∈ I, ∑ x0 ∈ I, B₁ x0 x2 x3) ^ e *
          (∑ x1 ∈ I, ∑ x0 ∈ I, B₂ x0 x1 x3) ^ e) := by
    intro x3
    have hsum2 := Finset.sum_le_sum fun x2 (_ : x2 ∈ I) => step1 x2 x3
    rw [← Finset.mul_sum] at hsum2
    have hh := finset_holder3_rpow I
      (fun x2 => ∑ x1 ∈ I, B₀ x1 x2 x3)
      (fun x2 => ∑ x0 ∈ I, B₁ x0 x2 x3)
      (fun x2 => ∑ x1 ∈ I, ∑ x0 ∈ I, B₃ x0 x1 x2)
      (fun x2 _ => Finset.sum_nonneg fun x1 _ => h0 x1 x2 x3)
      (fun x2 _ => Finset.sum_nonneg fun x0 _ => h1 x0 x2 x3)
      (fun x2 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg (s := I) fun x0 _ => h3 x0 x1 x2)
    have hm := mul_le_mul_of_nonneg_left hh
      (Real.rpow_nonneg (Finset.sum_nonneg (s := I) fun x1 _ => Finset.sum_nonneg (s := I) fun x0 _ => h2 x0 x1 x3) e)
    linarith
  have hsum3 := Finset.sum_le_sum fun x3 (_ : x3 ∈ I) => step2 x3
  rw [← Finset.mul_sum] at hsum3
  have hh := finset_holder3_rpow I
    (fun x3 => ∑ x2 ∈ I, ∑ x1 ∈ I, B₀ x1 x2 x3)
    (fun x3 => ∑ x2 ∈ I, ∑ x0 ∈ I, B₁ x0 x2 x3)
    (fun x3 => ∑ x1 ∈ I, ∑ x0 ∈ I, B₂ x0 x1 x3)
    (fun x3 _ => Finset.sum_nonneg fun x2 _ => Finset.sum_nonneg (s := I) fun x1 _ => h0 x1 x2 x3)
    (fun x3 _ => Finset.sum_nonneg fun x2 _ => Finset.sum_nonneg (s := I) fun x0 _ => h1 x0 x2 x3)
    (fun x3 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg (s := I) fun x0 _ => h2 x0 x1 x3)
  have hT3_nn : 0 ≤ ∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₃ x0 x1 x2 :=
    Finset.sum_nonneg fun x2 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x0 _ => h3 x0 x1 x2
  have hT0_nn : 0 ≤ ∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x1 ∈ I, B₀ x1 x2 x3 :=
    Finset.sum_nonneg fun x3 _ => Finset.sum_nonneg fun x2 _ => Finset.sum_nonneg fun x1 _ => h0 x1 x2 x3
  have hT1_nn : 0 ≤ ∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x0 ∈ I, B₁ x0 x2 x3 :=
    Finset.sum_nonneg fun x3 _ => Finset.sum_nonneg fun x2 _ => Finset.sum_nonneg fun x0 _ => h1 x0 x2 x3
  have hT2_nn : 0 ≤ ∑ x3 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₂ x0 x1 x3 :=
    Finset.sum_nonneg fun x3 _ => Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x0 _ => h2 x0 x1 x3
  have hm := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hT3_nn e)
  have htot := le_trans hsum3 hm
  have hlhs_nn : 0 ≤ ∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I,
      B₀ x1 x2 x3 ^ e * B₁ x0 x2 x3 ^ e * B₂ x0 x1 x3 ^ e * B₃ x0 x1 x2 ^ e :=
    Finset.sum_nonneg fun x3 _ => Finset.sum_nonneg fun x2 _ =>
      Finset.sum_nonneg fun x1 _ => Finset.sum_nonneg fun x0 _ =>
        mul_nonneg (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (h0 x1 x2 x3) e)
          (Real.rpow_nonneg (h1 x0 x2 x3) e))
          (Real.rpow_nonneg (h2 x0 x1 x3) e))
          (Real.rpow_nonneg (h3 x0 x1 x2) e)
  calc (∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I,
        B₀ x1 x2 x3 ^ e * B₁ x0 x2 x3 ^ e * B₂ x0 x1 x3 ^ e * B₃ x0 x1 x2 ^ e) ^ 3
      ≤ ((∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₃ x0 x1 x2) ^ e *
          ((∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x1 ∈ I, B₀ x1 x2 x3) ^ e *
            (∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x0 ∈ I, B₁ x0 x2 x3) ^ e *
            (∑ x3 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₂ x0 x1 x3) ^ e)) ^ 3 :=
        pow_le_pow_left₀ hlhs_nn htot 3
    _ = ((∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x1 ∈ I, B₀ x1 x2 x3) ^ e) ^ 3 *
          ((∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x0 ∈ I, B₁ x0 x2 x3) ^ e) ^ 3 *
          ((∑ x3 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₂ x0 x1 x3) ^ e) ^ 3 *
          ((∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₃ x0 x1 x2) ^ e) ^ 3 := by ring
    _ = (∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x1 ∈ I, B₀ x1 x2 x3) *
          (∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x0 ∈ I, B₁ x0 x2 x3) *
          (∑ x3 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₂ x0 x1 x3) *
          (∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₃ x0 x1 x2) := by
        dsimp [e]
        rw [rpow_third_cubed hT0_nn, rpow_third_cubed hT1_nn,
            rpow_third_cubed hT2_nn, rpow_third_cubed hT3_nn]

private theorem two_mul_val_le_sum_Icc_diff (g : ℤ → ℝ) (N : ℕ)
    (hlo : g (-(N : ℤ)) = 0) (hhi : g (N : ℤ) = 0)
    (_hnn : ∀ t, 0 ≤ g t) {t : ℤ} (ht : t ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    2 * g t ≤ ∑ s ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), |g (s + 1) - g s| := by
  rcases Finset.mem_Icc.mp ht with ⟨ht_lo, ht_hi⟩
  let k1 : ℕ := (t + (N : ℤ)).toNat
  let k2 : ℕ := ((N : ℤ) - t).toNat
  have hk1 : -(N : ℤ) + (k1 : ℤ) = t := by dsimp [k1]; omega
  have hk2 : t + (k2 : ℤ) = (N : ℤ) := by dsimp [k2]; omega
  have htel1 : g t - g (-(N : ℤ)) ≤
      ∑ i ∈ Finset.range k1, |g (-(N : ℤ) + (i : ℤ) + 1) - g (-(N : ℤ) + (i : ℤ))| := by
    have h1 : ∀ n : ℕ, g (-(N : ℤ) + (n : ℤ)) - g (-(N : ℤ)) ≤
        ∑ i ∈ Finset.range n, |g (-(N : ℤ) + (i : ℤ) + 1) - g (-(N : ℤ) + (i : ℤ))| := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ]
          have hstep : -(N : ℤ) + ((m + 1 : ℕ) : ℤ) = -(N : ℤ) + (m : ℤ) + 1 := by push_cast; ring
          rw [hstep]
          linarith [le_abs_self (g (-(N : ℤ) + (m : ℤ) + 1) - g (-(N : ℤ) + (m : ℤ)))]
    have h := h1 k1; rwa [hk1] at h
  have htel2 : g (N : ℤ) - g t ≥
      -(∑ i ∈ Finset.range k2, |g (t + (i : ℤ) + 1) - g (t + (i : ℤ))|) := by
    have h2 : ∀ n : ℕ, -(∑ i ∈ Finset.range n, |g (t + (i : ℤ) + 1) - g (t + (i : ℤ))|) ≤
        g (t + (n : ℤ)) - g t := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ]
          have hstep : t + ((m + 1 : ℕ) : ℤ) = t + (m : ℤ) + 1 := by push_cast; ring
          rw [hstep]
          linarith [neg_le_abs (g (t + (m : ℤ) + 1) - g (t + (m : ℤ)))]
    have h := h2 k2; rwa [hk2] at h
  rw [hlo, sub_zero] at htel1
  rw [hhi, zero_sub] at htel2
  let emb1 : ℕ ↪ ℤ := ⟨fun i => -(N : ℤ) + (i : ℤ), fun a b h => by dsimp at h; omega⟩
  let emb2 : ℕ ↪ ℤ := ⟨fun i => t + (i : ℤ), fun a b h => by dsimp at h; omega⟩
  have hdisj : Disjoint ((Finset.range k1).map emb1) ((Finset.range k2).map emb2) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨i1, hi1, rfl⟩ := Finset.mem_map.mp hs1
    obtain ⟨i2, hi2, heq⟩ := Finset.mem_map.mp hs2
    rw [Finset.mem_range] at hi1 hi2
    change t + (i2 : ℤ) = -(N : ℤ) + (i1 : ℤ) at heq
    omega
  have hsub_J : ((Finset.range k1).map emb1 ∪ (Finset.range k2).map emb2) ⊆
      Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) := by
    intro s hs
    rw [Finset.mem_Icc]
    rcases Finset.mem_union.mp hs with hs1 | hs2
    · obtain ⟨i1, hi1, rfl⟩ := Finset.mem_map.mp hs1
      rw [Finset.mem_range] at hi1; change -(N : ℤ) ≤ -(N : ℤ) + (i1 : ℤ) ∧ -(N : ℤ) + (i1 : ℤ) ≤ (N : ℤ) - 1; omega
    · obtain ⟨i2, hi2, rfl⟩ := Finset.mem_map.mp hs2
      rw [Finset.mem_range] at hi2; change -(N : ℤ) ≤ t + (i2 : ℤ) ∧ t + (i2 : ℤ) ≤ (N : ℤ) - 1; omega
  have hunion_le :
      (∑ s ∈ ((Finset.range k1).map emb1 ∪ (Finset.range k2).map emb2), |g (s + 1) - g s|) ≤
      ∑ s ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), |g (s + 1) - g s| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_J fun _ _ _ => abs_nonneg _
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map] at hunion_le
  change (∑ i ∈ Finset.range k1, |g (-(N : ℤ) + (i : ℤ) + 1) - g (-(N : ℤ) + (i : ℤ))|) +
      (∑ i ∈ Finset.range k2, |g (t + (i : ℤ) + 1) - g (t + (i : ℤ))|) ≤
      ∑ s ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1), |g (s + 1) - g s| at hunion_le
  linarith

/-- Finitely supported 4D discrete `ℓ² → ℓ⁴` Sobolev inequality on `ℤ⁴` with sharp constant `3 / 4`. -/
theorem sobolev_l2_to_l4_siteCube (M : ℕ) {f : SiteZ4 → ℝ}
    (hsupp : ∀ x ∉ siteCube M, f x = 0) :
    (∑ x ∈ siteCube (M + 1), f x ^ 4) ≤
      (3 / 4 : ℝ) ^ 4 *
        (∑ μ : Fin 4, ∑ x ∈ siteCube (M + 1), (f (shiftSiteZ4 x μ) - f x) ^ 2) ^ 2 := by
  let N : ℕ := M + 1
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let J : Finset ℤ := Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)
  have hf_bdy : ∀ (x : SiteZ4) (μ : Fin 4), (x μ = -(N : ℤ) ∨ x μ = (N : ℤ)) → f x = 0 := by
    intro x μ hμ
    refine hsupp x fun hmem => ?_
    rw [mem_siteCube_iff] at hmem
    have hk : (x μ).natAbs ≤ supNormSiteZ4 x :=
      Finset.le_sup (f := fun k : Fin 4 => (x k).natAbs) (Finset.mem_univ μ)
    dsimp [N] at hμ
    rcases hμ with h1 | h2 <;> omega
  let mk4 (x0 x1 x2 x3 : ℤ) : SiteZ4 := ![x0, x1, x2, x3]
  have hsum_cube_eq : ∀ F : SiteZ4 → ℝ,
      (∑ x ∈ siteCube N, F x) = ∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, F (mk4 x0 x1 x2 x3) := by
    intro F
    unfold siteCube
    let e4 : SiteZ4 ≃ ((ℤ × ℤ) × ℤ) × ℤ :=
      { toFun := fun x => (((x 0, x 1), x 2), x 3)
        invFun := fun p => mk4 p.1.1.1 p.1.1.2 p.1.2 p.2
        left_inv := fun x => by ext k; fin_cases k <;> rfl
        right_inv := fun p => rfl }
    have hbij : (∑ x ∈ (Fintype.piFinset fun _ : Fin 4 => I), F x) =
        ∑ p ∈ (((I ×ˢ I) ×ˢ I) ×ˢ I), F (e4.symm p) := by
      refine Finset.sum_bij (fun x _ => e4 x) (fun x hx => ?_) (fun a _ b _ h => e4.injective h)
        (fun p hp => ⟨e4.symm p, ?_, e4.apply_symm_apply p⟩)
        (fun x _ => by rw [e4.symm_apply_apply])
      · rw [Fintype.mem_piFinset] at hx
        simp only [Finset.mem_product]
        exact ⟨⟨⟨hx 0, hx 1⟩, hx 2⟩, hx 3⟩
      · simp only [Finset.mem_product] at hp
        rw [Fintype.mem_piFinset]
        intro k
        fin_cases k
        · exact hp.1.1.1
        · exact hp.1.1.2
        · exact hp.1.2
        · exact hp.2
    change (∑ x ∈ (Fintype.piFinset fun _ : Fin 4 => I), F x) = _
    rw [hbij]
    simp_rw [Finset.sum_product_right]
    rfl
  let B₀ (x1 x2 x3 : ℤ) : ℝ :=
    (1 / 2) * ∑ s ∈ J, |(|f (mk4 (s + 1) x1 x2 x3)| ^ 3 - |f (mk4 s x1 x2 x3)| ^ 3)|
  let B₁ (x0 x2 x3 : ℤ) : ℝ :=
    (1 / 2) * ∑ s ∈ J, |(|f (mk4 x0 (s + 1) x2 x3)| ^ 3 - |f (mk4 x0 s x2 x3)| ^ 3)|
  let B₂ (x0 x1 x3 : ℤ) : ℝ :=
    (1 / 2) * ∑ s ∈ J, |(|f (mk4 x0 x1 (s + 1) x3)| ^ 3 - |f (mk4 x0 x1 s x3)| ^ 3)|
  let B₃ (x0 x1 x2 : ℤ) : ℝ :=
    (1 / 2) * ∑ s ∈ J, |(|f (mk4 x0 x1 x2 (s + 1))| ^ 3 - |f (mk4 x0 x1 x2 s)| ^ 3)|
  have hB0_nn : ∀ a b c, 0 ≤ B₀ a b c := fun _ _ _ =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hB1_nn : ∀ a b c, 0 ≤ B₁ a b c := fun _ _ _ =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hB2_nn : ∀ a b c, 0 ≤ B₂ a b c := fun _ _ _ =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hB3_nn : ∀ a b c, 0 ≤ B₃ a b c := fun _ _ _ =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hpt_f4 : ∀ x0 ∈ I, ∀ x1 ∈ I, ∀ x2 ∈ I, ∀ x3 ∈ I,
      f (mk4 x0 x1 x2 x3) ^ 4 ≤
        B₀ x1 x2 x3 ^ ((1 : ℝ) / 3) * B₁ x0 x2 x3 ^ ((1 : ℝ) / 3) *
          B₂ x0 x1 x3 ^ ((1 : ℝ) / 3) * B₃ x0 x1 x2 ^ ((1 : ℝ) / 3) := by
    intro x0 hx0 x1 hx1 x2 hx2 x3 hx3
    have t0 : |f (mk4 x0 x1 x2 x3)| ^ 3 ≤ B₀ x1 x2 x3 := by
      have h := two_mul_val_le_sum_Icc_diff (fun s => |f (mk4 s x1 x2 x3)| ^ 3) N
        (by rw [hf_bdy _ 0 (Or.inl rfl)]; simp)
        (by rw [hf_bdy _ 0 (Or.inr rfl)]; simp)
        (fun s => pow_nonneg (abs_nonneg _) 3) hx0
      dsimp [B₀, J]; linarith
    have t1 : |f (mk4 x0 x1 x2 x3)| ^ 3 ≤ B₁ x0 x2 x3 := by
      have h := two_mul_val_le_sum_Icc_diff (fun s => |f (mk4 x0 s x2 x3)| ^ 3) N
        (by rw [hf_bdy _ 1 (Or.inl rfl)]; simp)
        (by rw [hf_bdy _ 1 (Or.inr rfl)]; simp)
        (fun s => pow_nonneg (abs_nonneg _) 3) hx1
      dsimp [B₁, J]; linarith
    have t2 : |f (mk4 x0 x1 x2 x3)| ^ 3 ≤ B₂ x0 x1 x3 := by
      have h := two_mul_val_le_sum_Icc_diff (fun s => |f (mk4 x0 x1 s x3)| ^ 3) N
        (by rw [hf_bdy _ 2 (Or.inl rfl)]; simp)
        (by rw [hf_bdy _ 2 (Or.inr rfl)]; simp)
        (fun s => pow_nonneg (abs_nonneg _) 3) hx2
      dsimp [B₂, J]; linarith
    have t3 : |f (mk4 x0 x1 x2 x3)| ^ 3 ≤ B₃ x0 x1 x2 := by
      have h := two_mul_val_le_sum_Icc_diff (fun s => |f (mk4 x0 x1 x2 s)| ^ 3) N
        (by rw [hf_bdy _ 3 (Or.inl rfl)]; simp)
        (by rw [hf_bdy _ 3 (Or.inr rfl)]; simp)
        (fun s => pow_nonneg (abs_nonneg _) 3) hx3
      dsimp [B₃, J]; linarith
    have a3_nn : 0 ≤ |f (mk4 x0 x1 x2 x3)| ^ 3 := pow_nonneg (abs_nonneg _) 3
    have h12 : (f (mk4 x0 x1 x2 x3) ^ 4) ^ (3 : ℕ) ≤
        B₀ x1 x2 x3 * B₁ x0 x2 x3 * B₂ x0 x1 x3 * B₃ x0 x1 x2 := by
      have hpow : (f (mk4 x0 x1 x2 x3) ^ 4) ^ (3 : ℕ) =
          (|f (mk4 x0 x1 x2 x3)| ^ 3) * (|f (mk4 x0 x1 x2 x3)| ^ 3) *
            (|f (mk4 x0 x1 x2 x3)| ^ 3) * (|f (mk4 x0 x1 x2 x3)| ^ 3) := by
        have hsq : f (mk4 x0 x1 x2 x3) ^ 2 = |f (mk4 x0 x1 x2 x3)| ^ 2 := (sq_abs _).symm
        calc (f (mk4 x0 x1 x2 x3) ^ 4) ^ (3 : ℕ) = (f (mk4 x0 x1 x2 x3) ^ 2) ^ 6 := by ring
          _ = (|f (mk4 x0 x1 x2 x3)| ^ 2) ^ 6 := by rw [hsq]
          _ = _ := by ring
      rw [hpow]
      have m01 := mul_le_mul t0 t1 a3_nn (hB0_nn _ _ _)
      have m012 := mul_le_mul m01 t2 a3_nn (mul_nonneg (hB0_nn _ _ _) (hB1_nn _ _ _))
      exact mul_le_mul m012 t3 a3_nn
        (mul_nonneg (mul_nonneg (hB0_nn _ _ _) (hB1_nn _ _ _)) (hB2_nn _ _ _))
    have hr := le_rpow_third_of_cubed_le (by positivity) h12
    rwa [Real.mul_rpow (mul_nonneg (mul_nonneg (hB0_nn _ _ _) (hB1_nn _ _ _)) (hB2_nn _ _ _)) (hB3_nn _ _ _),
         Real.mul_rpow (mul_nonneg (hB0_nn _ _ _) (hB1_nn _ _ _)) (hB2_nn _ _ _),
         Real.mul_rpow (hB0_nn _ _ _) (hB1_nn _ _ _)] at hr
  let S4 : ℝ := ∑ x ∈ siteCube N, f x ^ 4
  have hS4_nn : 0 ≤ S4 := Finset.sum_nonneg fun _ _ => by positivity
  have hS4_le_lw : S4 ^ 3 ≤
      (∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x1 ∈ I, B₀ x1 x2 x3) *
        (∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x0 ∈ I, B₁ x0 x2 x3) *
        (∑ x3 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₂ x0 x1 x3) *
        (∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₃ x0 x1 x2) := by
    have h1 : S4 ≤ ∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I,
        B₀ x1 x2 x3 ^ ((1 : ℝ) / 3) * B₁ x0 x2 x3 ^ ((1 : ℝ) / 3) *
          B₂ x0 x1 x3 ^ ((1 : ℝ) / 3) * B₃ x0 x1 x2 ^ ((1 : ℝ) / 3) := by
      dsimp [S4]; rw [hsum_cube_eq]
      exact Finset.sum_le_sum fun x3 hx3 => Finset.sum_le_sum fun x2 hx2 =>
        Finset.sum_le_sum fun x1 hx1 => Finset.sum_le_sum fun x0 hx0 => hpt_f4 x0 hx0 x1 hx1 x2 hx2 x3 hx3
    exact le_trans (pow_le_pow_left₀ hS4_nn h1 3)
      (loomis_whitney_4d_box I B₀ B₁ B₂ B₃ hB0_nn hB1_nn hB2_nn hB3_nn)
  have hJ_sub_I : J ⊆ I := fun s hs => by
    rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
  have hshift0 : ∀ s x1 x2 x3, mk4 (s + 1) x1 x2 x3 = shiftSiteZ4 (mk4 s x1 x2 x3) 0 := by
    intro s x1 x2 x3; ext k; fin_cases k <;> rfl
  have hshift1 : ∀ x0 s x2 x3, mk4 x0 (s + 1) x2 x3 = shiftSiteZ4 (mk4 x0 s x2 x3) 1 := by
    intro x0 s x2 x3; ext k; fin_cases k <;> rfl
  have hshift2 : ∀ x0 x1 s x3, mk4 x0 x1 (s + 1) x3 = shiftSiteZ4 (mk4 x0 x1 s x3) 2 := by
    intro x0 x1 s x3; ext k; fin_cases k <;> rfl
  have hshift3 : ∀ x0 x1 x2 s, mk4 x0 x1 x2 (s + 1) = shiftSiteZ4 (mk4 x0 x1 x2 s) 3 := by
    intro x0 x1 x2 s; ext k; fin_cases k <;> rfl
  have hT0_le : (∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x1 ∈ I, B₀ x1 x2 x3) ≤
      (1 / 2) * ∑ x ∈ siteCube N, |(|f (shiftSiteZ4 x 0)| ^ 3 - |f x| ^ 3)| := by
    rw [hsum_cube_eq]; dsimp [B₀]
    simp_rw [← Finset.mul_sum, hshift0]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Finset.sum_le_sum fun x3 _ => Finset.sum_le_sum fun x2 _ =>
      Finset.sum_le_sum fun x1 _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hJ_sub_I fun _ _ _ => abs_nonneg _
  have hT1_le : (∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x0 ∈ I, B₁ x0 x2 x3) ≤
      (1 / 2) * ∑ x ∈ siteCube N, |(|f (shiftSiteZ4 x 1)| ^ 3 - |f x| ^ 3)| := by
    rw [hsum_cube_eq]; dsimp [B₁]
    simp_rw [← Finset.mul_sum, hshift1]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hlhs : (∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x0 ∈ I, ∑ s ∈ J,
        |(|f (shiftSiteZ4 (mk4 x0 s x2 x3) 1)| ^ 3 - |f (mk4 x0 s x2 x3)| ^ 3)|) =
      ∑ x3 ∈ I, ∑ x2 ∈ I, ∑ s ∈ J, ∑ x0 ∈ I,
        |(|f (shiftSiteZ4 (mk4 x0 s x2 x3) 1)| ^ 3 - |f (mk4 x0 s x2 x3)| ^ 3)| :=
      Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun x2 _ => Finset.sum_comm
    rw [hlhs]
    exact Finset.sum_le_sum fun x3 _ => Finset.sum_le_sum fun x2 _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hJ_sub_I fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT2_le : (∑ x3 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₂ x0 x1 x3) ≤
      (1 / 2) * ∑ x ∈ siteCube N, |(|f (shiftSiteZ4 x 2)| ^ 3 - |f x| ^ 3)| := by
    rw [hsum_cube_eq]; dsimp [B₂]
    simp_rw [← Finset.mul_sum, hshift2]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hlhs : (∑ x3 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, ∑ s ∈ J,
        |(|f (shiftSiteZ4 (mk4 x0 x1 s x3) 2)| ^ 3 - |f (mk4 x0 x1 s x3)| ^ 3)|) =
      ∑ x3 ∈ I, ∑ s ∈ J, ∑ x1 ∈ I, ∑ x0 ∈ I,
        |(|f (shiftSiteZ4 (mk4 x0 x1 s x3) 2)| ^ 3 - |f (mk4 x0 x1 s x3)| ^ 3)| :=
      Finset.sum_congr rfl fun x3 _ =>
        (Finset.sum_congr rfl fun x1 _ => Finset.sum_comm).trans Finset.sum_comm
    rw [hlhs]
    exact Finset.sum_le_sum fun x3 _ =>
      Finset.sum_le_sum_of_subset_of_nonneg hJ_sub_I fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT3_le : (∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₃ x0 x1 x2) ≤
      (1 / 2) * ∑ x ∈ siteCube N, |(|f (shiftSiteZ4 x 3)| ^ 3 - |f x| ^ 3)| := by
    rw [hsum_cube_eq]; dsimp [B₃]
    simp_rw [← Finset.mul_sum, hshift3]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hlhs : (∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, ∑ s ∈ J,
        |(|f (shiftSiteZ4 (mk4 x0 x1 x2 s) 3)| ^ 3 - |f (mk4 x0 x1 x2 s)| ^ 3)|) =
      ∑ s ∈ J, ∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I,
        |(|f (shiftSiteZ4 (mk4 x0 x1 x2 s) 3)| ^ 3 - |f (mk4 x0 x1 x2 s)| ^ 3)| :=
      ((Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x1 _ => Finset.sum_comm).trans
        (Finset.sum_congr rfl fun x2 _ => Finset.sum_comm)).trans Finset.sum_comm
    rw [hlhs]
    exact Finset.sum_le_sum_of_subset_of_nonneg hJ_sub_I fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hamgm4 : ∀ t0 t1 t2 t3 : ℝ, 0 ≤ t0 → 0 ≤ t1 → 0 ≤ t2 → 0 ≤ t3 →
      t0 * t1 * t2 * t3 ≤ ((t0 + t1 + t2 + t3) / 4) ^ 4 := by
    intro t0 t1 t2 t3 p0 p1 p2 p3
    have h01 : t0 * t1 ≤ ((t0 + t1) / 2) ^ 2 := by nlinarith [sq_nonneg (t0 - t1)]
    have h23 : t2 * t3 ≤ ((t2 + t3) / 2) ^ 2 := by nlinarith [sq_nonneg (t2 - t3)]
    have hm1 := mul_le_mul h01 h23 (mul_nonneg p2 p3) (sq_nonneg _)
    have hm2 : ((t0 + t1) / 2) * ((t2 + t3) / 2) ≤ ((t0 + t1 + t2 + t3) / 4) ^ 2 := by
      nlinarith [sq_nonneg ((t0 + t1) - (t2 + t3))]
    have hm2_sq := pow_le_pow_left₀ (by positivity) hm2 2
    calc t0 * t1 * t2 * t3 = (t0 * t1) * (t2 * t3) := by ring
      _ ≤ ((t0 + t1) / 2) ^ 2 * ((t2 + t3) / 2) ^ 2 := hm1
      _ = (((t0 + t1) / 2) * ((t2 + t3) / 2)) ^ 2 := by ring
      _ ≤ (((t0 + t1 + t2 + t3) / 4) ^ 2) ^ 2 := hm2_sq
      _ = ((t0 + t1 + t2 + t3) / 4) ^ 4 := by ring
  let Tsum : ℝ := (1 / 2) * ∑ μ : Fin 4, ∑ x ∈ siteCube N, |(|f (shiftSiteZ4 x μ)| ^ 3 - |f x| ^ 3)|
  have hS4_3_le : S4 ^ 3 ≤ (Tsum / 4) ^ 4 := by
    have p0 : 0 ≤ ∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x1 ∈ I, B₀ x1 x2 x3 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => hB0_nn _ _ _
    have p1 : 0 ≤ ∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x0 ∈ I, B₁ x0 x2 x3 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => hB1_nn _ _ _
    have p2 : 0 ≤ ∑ x3 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₂ x0 x1 x3 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => hB2_nn _ _ _
    have p3 : 0 ≤ ∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₃ x0 x1 x2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => hB3_nn _ _ _
    have hprod_le := le_trans hS4_le_lw (hamgm4 _ _ _ _ p0 p1 p2 p3)
    have hsum4 :
        (∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x1 ∈ I, B₀ x1 x2 x3) +
        (∑ x3 ∈ I, ∑ x2 ∈ I, ∑ x0 ∈ I, B₁ x0 x2 x3) +
        (∑ x3 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₂ x0 x1 x3) +
        (∑ x2 ∈ I, ∑ x1 ∈ I, ∑ x0 ∈ I, B₃ x0 x1 x2) ≤ Tsum := by
      dsimp [Tsum]; rw [Fin.sum_univ_four]; linarith
    exact le_trans hprod_le (pow_le_pow_left₀ (by positivity) (by linarith) 4)
  have hcube_diff : ∀ u v : ℝ, |(|u| ^ 3 - |v| ^ 3)| ≤ (3 / 2) * (u ^ 2 + v ^ 2) * |u - v| := by
    intro u v
    have hfac : |u| ^ 3 - |v| ^ 3 = (|u| - |v|) * (u ^ 2 + |u| * |v| + v ^ 2) := by
      have u2 : |u| ^ 2 = u ^ 2 := sq_abs u
      have v2 : |v| ^ 2 = v ^ 2 := sq_abs v
      calc |u| ^ 3 - |v| ^ 3 = (|u| - |v|) * (|u| ^ 2 + |u| * |v| + |v| ^ 2) := by ring
        _ = _ := by rw [u2, v2]
    rw [hfac, abs_mul]
    have hquad_nn : 0 ≤ u ^ 2 + |u| * |v| + v ^ 2 := by positivity
    rw [abs_of_nonneg hquad_nn]
    have h1 : |(|u| - |v|)| ≤ |u - v| := abs_abs_sub_abs_le_abs_sub u v
    have h2 : u ^ 2 + |u| * |v| + v ^ 2 ≤ (3 / 2) * (u ^ 2 + v ^ 2) := by
      have hsq := sq_nonneg (|u| - |v|)
      have u2 : |u| ^ 2 = u ^ 2 := sq_abs u
      have v2 : |v| ^ 2 = v ^ 2 := sq_abs v
      nlinarith
    have hm := mul_le_mul h1 h2 hquad_nn (abs_nonneg _)
    linarith
  let D2 : ℝ := ∑ μ : Fin 4, ∑ x ∈ siteCube N, (f (shiftSiteZ4 x μ) - f x) ^ 2
  have hD2_nn : 0 ≤ D2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hTsum_sq : Tsum ^ 2 ≤ (9 / 16) * (16 * S4) * D2 := by
    have hT_le : Tsum ≤ (3 / 4) *
        ∑ p ∈ (Finset.univ ×ˢ siteCube N),
          (f (shiftSiteZ4 p.2 p.1) ^ 2 + f p.2 ^ 2) * |f (shiftSiteZ4 p.2 p.1) - f p.2| := by
      dsimp [Tsum]
      rw [Finset.sum_product]
      have h1 : (∑ μ : Fin 4, ∑ x ∈ siteCube N, |(|f (shiftSiteZ4 x μ)| ^ 3 - |f x| ^ 3)|) ≤
          ∑ μ : Fin 4, ∑ x ∈ siteCube N,
            (3 / 2) * (f (shiftSiteZ4 x μ) ^ 2 + f x ^ 2) * |f (shiftSiteZ4 x μ) - f x| :=
        Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun x _ => hcube_diff _ _
      simp_rw [mul_assoc, ← Finset.mul_sum] at h1
      linarith
    have hT_nn : 0 ≤ Tsum :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ siteCube N)
      (fun p : Fin 4 × SiteZ4 => f (shiftSiteZ4 p.2 p.1) ^ 2 + f p.2 ^ 2)
      (fun p : Fin 4 × SiteZ4 => |f (shiftSiteZ4 p.2 p.1) - f p.2|)
    simp_rw [sq_abs] at hcs
    have hsum_d2 : (∑ p ∈ (Finset.univ ×ˢ siteCube N), (f (shiftSiteZ4 p.2 p.1) - f p.2) ^ 2) = D2 := by
      rw [Finset.sum_product]
    have hsum_s4 : (∑ p ∈ (Finset.univ ×ˢ siteCube N), (f (shiftSiteZ4 p.2 p.1) ^ 2 + f p.2 ^ 2) ^ 2) ≤
        16 * S4 := by
      rw [Finset.sum_product]
      have hdir : ∀ μ : Fin 4,
          (∑ x ∈ siteCube N, (f (shiftSiteZ4 x μ) ^ 2 + f x ^ 2) ^ 2) ≤ 4 * S4 := by
        intro μ
        have hpt2 : ∀ x : SiteZ4, (f (shiftSiteZ4 x μ) ^ 2 + f x ^ 2) ^ 2 ≤
            2 * f (shiftSiteZ4 x μ) ^ 4 + 2 * f x ^ 4 := fun x => by
          nlinarith [sq_nonneg (f (shiftSiteZ4 x μ) ^ 2 - f x ^ 2)]
        have hle1 := Finset.sum_le_sum fun x (_ : x ∈ siteCube N) => hpt2 x
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle1
        have hsh_le : (∑ x ∈ siteCube N, f (shiftSiteZ4 x μ) ^ 4) ≤ S4 := by
          let emb : SiteZ4 ↪ SiteZ4 := ⟨fun x => shiftSiteZ4 x μ, (shiftEquivZ4 μ).injective⟩
          have hsub_M : ((siteCube N).map emb).filter (fun y => y ∈ siteCube M) ⊆ siteCube N :=
            fun y hy => by
              have hM := (Finset.mem_filter.mp hy).2
              rw [mem_siteCube_iff] at hM ⊢; dsimp [N]; omega
          have hmap_eq : (∑ x ∈ siteCube N, f (shiftSiteZ4 x μ) ^ 4) =
              ∑ y ∈ (siteCube N).map emb, f y ^ 4 :=
            (Finset.sum_map (siteCube N) emb (fun y => f y ^ 4)).symm
          rw [hmap_eq]
          have hfilt : (∑ y ∈ (siteCube N).map emb, f y ^ 4) =
              ∑ y ∈ ((siteCube N).map emb).filter (fun y => y ∈ siteCube M), f y ^ 4 := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
            have hnotM : y ∉ siteCube M := fun hm => hnot (Finset.mem_filter.mpr ⟨hy, hm⟩)
            rw [hsupp y hnotM]; norm_num
          rw [hfilt]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_M fun _ _ _ => by positivity
        dsimp [S4] at hle1 ⊢
        linarith
      rw [Fin.sum_univ_four]
      linarith [hdir 0, hdir 1, hdir 2, hdir 3]
    have hsq1 := pow_le_pow_left₀ hT_nn hT_le 2
    rw [mul_pow] at hsq1
    have hmul_cs : (∑ p ∈ (Finset.univ ×ˢ siteCube N), (f (shiftSiteZ4 p.2 p.1) ^ 2 + f p.2 ^ 2) ^ 2) *
        (∑ p ∈ (Finset.univ ×ˢ siteCube N), (f (shiftSiteZ4 p.2 p.1) - f p.2) ^ 2) ≤ (16 * S4) * D2 := by
      rw [hsum_d2]
      exact mul_le_mul_of_nonneg_right hsum_s4 hD2_nn
    nlinarith
  have hS4_3_final : S4 ^ 3 ≤ (3 / 4 : ℝ) ^ 4 * S4 ^ 2 * D2 ^ 2 := by
    have hpow4 : (Tsum / 4) ^ 4 = (Tsum ^ 2 / 16) ^ 2 := by ring
    rw [hpow4] at hS4_3_le
    have hdiv16 : Tsum ^ 2 / 16 ≤ (9 / 16) * S4 * D2 := by linarith
    have hsq16 := pow_le_pow_left₀ (by positivity) hdiv16 2
    calc S4 ^ 3 ≤ (Tsum ^ 2 / 16) ^ 2 := hS4_3_le
      _ ≤ ((9 / 16 : ℝ) * S4 * D2) ^ 2 := hsq16
      _ = (3 / 4 : ℝ) ^ 4 * S4 ^ 2 * D2 ^ 2 := by ring
  by_cases hS0 : S4 = 0
  · dsimp [S4, N] at hS0 ⊢; rw [hS0]; positivity
  · have hS_pos : 0 < S4 := lt_of_le_of_ne hS4_nn (Ne.symm hS0)
    have hS2_pos : 0 < S4 ^ 2 := sq_pos_of_pos hS_pos
    have h3 : S4 * S4 ^ 2 ≤ ((3 / 4 : ℝ) ^ 4 * D2 ^ 2) * S4 ^ 2 := by
      calc S4 * S4 ^ 2 = S4 ^ 3 := by ring
        _ ≤ (3 / 4 : ℝ) ^ 4 * S4 ^ 2 * D2 ^ 2 := hS4_3_final
        _ = ((3 / 4 : ℝ) ^ 4 * D2 ^ 2) * S4 ^ 2 := by ring
    exact le_of_mul_le_mul_right h3 hS2_pos

/-- **Global 4D Discrete `ℓ² → ℓ⁴` Loomis–Whitney Sobolev Inequality on `ℤ⁴`**:
For every square-summable function `f : SiteZ4 → ℝ`, `f` is 4th-power summable and
`∑' x : SiteZ4, f x ^ 4 ≤ (3 / 4) ^ 4 * (∑' x : SiteZ4, ∑ μ : Fin 4, (f (shiftSiteZ4 x μ) - f x) ^ 2) ^ 2`. -/
theorem sobolev_l2_to_l4_Z4 {f : SiteZ4 → ℝ} (hf : Summable (fun x : SiteZ4 => f x ^ 2)) :
    Summable (fun x : SiteZ4 => f x ^ 4) ∧
      (∑' x : SiteZ4, f x ^ 4) ≤
        (3 / 4 : ℝ) ^ 4 *
          (∑' x : SiteZ4, ∑ μ : Fin 4, (f (shiftSiteZ4 x μ) - f x) ^ 2) ^ 2 := by
  have hdf_dir : ∀ μ : Fin 4, Summable (fun x : SiteZ4 => (f (shiftSiteZ4 x μ) - f x) ^ 2) :=
    fun μ => summable_sq_sub (hf.comp_injective (shiftEquivZ4 μ).injective) hf
  have hdf : Summable (fun x : SiteZ4 => ∑ μ : Fin 4, (f (shiftSiteZ4 x μ) - f x) ^ 2) :=
    summable_sum fun μ _ => hdf_dir μ
  let D2 : ℝ := ∑' x : SiteZ4, ∑ μ : Fin 4, (f (shiftSiteZ4 x μ) - f x) ^ 2
  have hD2_nn : 0 ≤ D2 := tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Tail of `f x ^ 2` outside `siteCube K` vanishes as `K` grows:
  have hfin_bound : ∀ F : Finset SiteZ4, (∑ x ∈ F, f x ^ 4) ≤ (3 / 4 : ℝ) ^ 4 * D2 ^ 2 := by
    intro F
    suffices heps : ∀ ε : ℝ, 0 < ε → (∑ x ∈ F, f x ^ 4) ≤ (3 / 4 : ℝ) ^ 4 * (D2 + 16 * ε) ^ 2 by
      have hlim : Tendsto (fun ε : ℝ => (3 / 4 : ℝ) ^ 4 * (D2 + 16 * ε) ^ 2)
          (𝓝[>] 0) (𝓝 ((3 / 4 : ℝ) ^ 4 * D2 ^ 2)) := by
        have h1 : Tendsto (fun ε : ℝ => D2 + 16 * ε) (𝓝[>] 0) (𝓝 (D2 + 16 * 0)) :=
          tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 16)
        simpa using (h1.pow 2).const_mul ((3 / 4 : ℝ) ^ 4)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (eventually_nhdsWithin_of_forall heps)
    intro ε hε
    have hhas : Tendsto (fun s : Finset SiteZ4 => ∑ x ∈ s, f x ^ 2) atTop
        (𝓝 (∑' x : SiteZ4, f x ^ 2)) := hf.hasSum
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨S_ε, hS_ε⟩ := hhas ε hε
    let K₀ : ℕ := (F ∪ S_ε).sup supNormSiteZ4
    let M : ℕ := K₀ + 2
    have hF_sub : F ⊆ siteCube M := fun x hx => by
      rw [mem_siteCube_iff]
      have h1 : supNormSiteZ4 x ≤ K₀ := Finset.le_sup (Finset.mem_union_left S_ε hx)
      dsimp [M]; omega
    have hSε_sub : S_ε ⊆ siteCube K₀ := fun x hx => by
      rw [mem_siteCube_iff]
      exact Finset.le_sup (Finset.mem_union_right F hx)
    have htail_lt : (∑' x : SiteZ4, f x ^ 2) - (∑ x ∈ siteCube K₀, f x ^ 2) < ε := by
      have hd := hS_ε (siteCube K₀) hSε_sub
      rw [Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (hf.sum_le_tsum _ fun _ _ => sq_nonneg _))] at hd
      exact hd
    let fM (x : SiteZ4) : ℝ := if x ∈ siteCube M then f x else 0
    have hfM_supp : ∀ x ∉ siteCube M, fM x = 0 := fun x hx => by simp [fM, hx]
    have hsob := sobolev_l2_to_l4_siteCube M hfM_supp
    have hF_le : (∑ x ∈ F, f x ^ 4) ≤ ∑ x ∈ siteCube (M + 1), fM x ^ 4 := by
      have hsubM1 : F ⊆ siteCube (M + 1) := fun x hx => by
        have h := (mem_siteCube_iff M x).mp (hF_sub hx)
        rw [mem_siteCube_iff]; omega
      calc (∑ x ∈ F, f x ^ 4) = ∑ x ∈ F, fM x ^ 4 :=
            Finset.sum_congr rfl fun x hx => by simp [fM, hF_sub hx]
        _ ≤ ∑ x ∈ siteCube (M + 1), fM x ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubM1 fun _ _ _ => by positivity
    -- Bound gradient energy of `fM` on `siteCube (M + 1)`:
    have hgrad_le : (∑ μ : Fin 4, ∑ x ∈ siteCube (M + 1), (fM (shiftSiteZ4 x μ) - fM x) ^ 2) ≤
        D2 + 16 * ε := by
      rw [Finset.sum_comm]
      let B_in := siteCube (K₀ + 1)
      have hBin_sub : B_in ⊆ siteCube (M + 1) := fun x hx => by
        rw [mem_siteCube_iff] at hx ⊢; dsimp [B_in, M] at *; omega
      rw [← Finset.sum_sdiff hBin_sub]
      have hin : (∑ x ∈ B_in, ∑ μ : Fin 4, (fM (shiftSiteZ4 x μ) - fM x) ^ 2) ≤ D2 := by
        have heq_in : ∀ x ∈ B_in, ∀ μ : Fin 4,
            (fM (shiftSiteZ4 x μ) - fM x) ^ 2 = (f (shiftSiteZ4 x μ) - f x) ^ 2 := by
          intro x hx μ
          have hx_le : supNormSiteZ4 x ≤ K₀ + 1 := (mem_siteCube_iff _ x).mp hx
          have hxM : x ∈ siteCube M := (mem_siteCube_iff M x).mpr (by dsimp [M]; omega)
          have hsh_le : supNormSiteZ4 (shiftSiteZ4 x μ) ≤ M := by
            have h1 := abs_supNormSiteZ4_shift_le x μ
            have h2 := (abs_le.mp h1).2
            have h3 : ((supNormSiteZ4 (shiftSiteZ4 x μ) : ℕ) : ℝ) ≤ (K₀ + 1 : ℝ) + 1 := by
              have hx_r : (supNormSiteZ4 x : ℝ) ≤ (K₀ : ℝ) + 1 := by exact_mod_cast hx_le
              linarith
            have h4 : supNormSiteZ4 (shiftSiteZ4 x μ) ≤ K₀ + 2 := by exact_mod_cast h3
            exact h4
          have hshM : shiftSiteZ4 x μ ∈ siteCube M := (mem_siteCube_iff M _).mpr hsh_le
          simp [fM, hxM, hshM]
        calc (∑ x ∈ B_in, ∑ μ : Fin 4, (fM (shiftSiteZ4 x μ) - fM x) ^ 2)
            = ∑ x ∈ B_in, ∑ μ : Fin 4, (f (shiftSiteZ4 x μ) - f x) ^ 2 :=
              Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun μ _ => heq_in x hx μ
          _ ≤ D2 := hdf.sum_le_tsum B_in fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hout : (∑ x ∈ siteCube (M + 1) \ B_in, ∑ μ : Fin 4, (fM (shiftSiteZ4 x μ) - fM x) ^ 2) ≤
          16 * ε := by
        rw [Finset.sum_comm]
        have hdir_out : ∀ μ : Fin 4,
            (∑ x ∈ siteCube (M + 1) \ B_in, (fM (shiftSiteZ4 x μ) - fM x) ^ 2) ≤ 4 * ε := by
          intro μ
          have hpt : ∀ x : SiteZ4, (fM (shiftSiteZ4 x μ) - fM x) ^ 2 ≤
              2 * f (shiftSiteZ4 x μ) ^ 2 + 2 * f x ^ 2 := fun x => by
            have h1 : (fM (shiftSiteZ4 x μ) - fM x) ^ 2 ≤
                2 * fM (shiftSiteZ4 x μ) ^ 2 + 2 * fM x ^ 2 := by
              nlinarith [sq_nonneg (fM (shiftSiteZ4 x μ) + fM x)]
            have h2 : fM (shiftSiteZ4 x μ) ^ 2 ≤ f (shiftSiteZ4 x μ) ^ 2 := by
              dsimp [fM]; split_ifs
              · exact le_rfl
              · rw [zero_pow two_ne_zero]; exact sq_nonneg _
            have h3 : fM x ^ 2 ≤ f x ^ 2 := by
              dsimp [fM]; split_ifs
              · exact le_rfl
              · rw [zero_pow two_ne_zero]; exact sq_nonneg _
            linarith
          have hle1 := Finset.sum_le_sum fun x (_ : x ∈ siteCube (M + 1) \ B_in) => hpt x
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle1
          have hdisj1 : Disjoint (siteCube (M + 1) \ B_in) (siteCube K₀) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have hnot : x ∉ B_in := (Finset.mem_sdiff.mp hx1).2
            apply hnot
            rw [mem_siteCube_iff] at hx2 ⊢; omega
          have htail1 : (∑ x ∈ siteCube (M + 1) \ B_in, f x ^ 2) ≤ ε := by
            have hu := hf.sum_le_tsum ((siteCube (M + 1) \ B_in) ∪ siteCube K₀)
              fun _ _ => sq_nonneg _
            rw [Finset.sum_union hdisj1] at hu
            linarith
          let emb : SiteZ4 ↪ SiteZ4 := ⟨fun x => shiftSiteZ4 x μ, (shiftEquivZ4 μ).injective⟩
          have hdisj2 : Disjoint ((siteCube (M + 1) \ B_in).map emb) (siteCube K₀) := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy1
            have hnot : x ∉ B_in := (Finset.mem_sdiff.mp hx).2
            apply hnot
            have hy_le : supNormSiteZ4 (shiftSiteZ4 x μ) ≤ K₀ := (mem_siteCube_iff K₀ _).mp hy2
            have h1 := (abs_le.mp (abs_supNormSiteZ4_shift_le x μ)).1
            have hy_r : ((supNormSiteZ4 (shiftSiteZ4 x μ) : ℕ) : ℝ) ≤ (K₀ : ℝ) := by
              exact_mod_cast hy_le
            have hx_r : (supNormSiteZ4 x : ℝ) ≤ (K₀ : ℝ) + 1 := by linarith
            have hx_le : supNormSiteZ4 x ≤ K₀ + 1 := by exact_mod_cast hx_r
            exact (mem_siteCube_iff (K₀ + 1) x).mpr hx_le
          have htail2 : (∑ x ∈ siteCube (M + 1) \ B_in, f (shiftSiteZ4 x μ) ^ 2) ≤ ε := by
            have hm : (∑ x ∈ siteCube (M + 1) \ B_in, f (shiftSiteZ4 x μ) ^ 2) =
                ∑ y ∈ (siteCube (M + 1) \ B_in).map emb, f y ^ 2 :=
              (Finset.sum_map (siteCube (M + 1) \ B_in) emb (fun y => f y ^ 2)).symm
            rw [hm]
            have hu := hf.sum_le_tsum (((siteCube (M + 1) \ B_in).map emb) ∪ siteCube K₀)
              fun _ _ => sq_nonneg _
            rw [Finset.sum_union hdisj2] at hu
            linarith
          linarith
        rw [Fin.sum_univ_four]
        linarith [hdir_out 0, hdir_out 1, hdir_out 2, hdir_out 3]
      linarith
    have hgrad_nn : 0 ≤ ∑ μ : Fin 4, ∑ x ∈ siteCube (M + 1), (fM (shiftSiteZ4 x μ) - fM x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact le_trans hF_le (le_trans hsob
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgrad_nn hgrad_le 2) (by positivity)))
  have hsum4 : Summable (fun x : SiteZ4 => f x ^ 4) :=
    summable_of_sum_le (fun _ => by positivity) hfin_bound
  exact ⟨hsum4, hsum4.tsum_le_of_sum_le hfin_bound⟩


private theorem tsum_link_eq_sum_dirs {F : LinkZ4 → ℝ} (hF : Summable F) :
    (∑' e : LinkZ4, F e) = ∑ μ : Fin 4, ∑' x : SiteZ4, F (x, μ) := by
  have hu_hasSum : ∀ μ : Fin 4,
      HasSum (fun e : LinkZ4 => if e.2 = μ then F e else 0) (∑' x : SiteZ4, F (x, μ)) := by
    intro μ
    have hgμ : Summable (fun x : SiteZ4 => F (x, μ)) :=
      hF.comp_injective fun x y h => (Prod.mk.inj h).1
    change Tendsto (fun T : Finset LinkZ4 => ∑ e ∈ T, if e.2 = μ then F e else 0)
      atTop (𝓝 (∑' x : SiteZ4, F (x, μ)))
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hhs : Tendsto (fun S : Finset SiteZ4 => ∑ x ∈ S, F (x, μ))
        atTop (𝓝 (∑' x : SiteZ4, F (x, μ))) := hgμ.hasSum
    have hmem := hhs.eventually (Metric.ball_mem_nhds _ hδ)
    rw [Filter.eventually_atTop] at hmem
    obtain ⟨S₀, hS₀⟩ := hmem
    rw [Filter.eventually_atTop]
    refine ⟨S₀.image (fun x => (x, μ)), fun T hT => ?_⟩
    let SX : Finset SiteZ4 := (T.filter fun e => e.2 = μ).image Prod.fst
    have hsub : S₀ ⊆ SX := fun x hx =>
      Finset.mem_image.mpr ⟨(x, μ),
        Finset.mem_filter.mpr ⟨hT (Finset.mem_image.mpr ⟨x, hx, rfl⟩), rfl⟩, rfl⟩
    have hsum_eq : (∑ e ∈ T, if e.2 = μ then F e else 0) = ∑ x ∈ SX, F (x, μ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ => e.1)
        (fun e he => Finset.mem_image.mpr ⟨e, he, rfl⟩)
        (fun e₁ he₁ e₂ he₂ h1 => Prod.ext h1
          ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm))
        (fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨e, he, rfl⟩)
        (fun ⟨x, ν⟩ he => by
          have hν : ν = μ := (Finset.mem_filter.mp he).2
          subst hν; rfl)
    rw [hsum_eq]
    exact hS₀ SX hsub
  have hpt : F = fun e : LinkZ4 => ∑ μ : Fin 4, if e.2 = μ then F e else 0 := by
    funext ⟨x, ν⟩
    rw [Finset.sum_eq_single ν (fun μ _ hμν => by simp [Ne.symm hμν])
      (fun h => absurd (Finset.mem_univ ν) h)]
    simp
  conv_lhs => rw [hpt]
  rw [Summable.tsum_finsetSum (fun μ _ => (hu_hasSum μ).summable)]
  exact Finset.sum_congr rfl fun μ _ => (hu_hasSum μ).tsum_eq

private theorem summable_link_iff_dirs {F : LinkZ4 → ℝ} (hnn : ∀ e, 0 ≤ F e) :
    Summable F ↔ ∀ μ : Fin 4, Summable (fun x : SiteZ4 => F (x, μ)) := by
  constructor
  · intro h μ
    exact h.comp_injective fun x y hxy => (Prod.mk.inj hxy).1
  · intro hμ
    have heq : F = fun e : LinkZ4 => ∑ μ : Fin 4, if e.2 = μ then F (e.1, μ) else 0 := by
      funext ⟨x, ν⟩
      rw [Finset.sum_eq_single ν (fun μ _ hμν => by simp [Ne.symm hμν])
        (fun h => absurd (Finset.mem_univ ν) h)]
      simp
    rw [heq]
    refine summable_sum fun μ _ => ?_
    refine summable_of_sum_le
      (fun e => by split_ifs <;> [exact hnn _; exact le_refl 0])
      (c := ∑' x : SiteZ4, F (x, μ)) fun S => ?_
    let SX : Finset SiteZ4 := (S.filter fun e => e.2 = μ).image Prod.fst
    have hle_S : (∑ e ∈ S, if e.2 = μ then F (e.1, μ) else 0) = ∑ x ∈ SX, F (x, μ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ => e.1)
        (fun e he => Finset.mem_image.mpr ⟨e, he, rfl⟩)
        (fun e₁ he₁ e₂ he₂ h1 => Prod.ext h1
          ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm))
        (fun x hx => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨e, he, rfl⟩)
        (fun _ _ => rfl)
    rw [hle_S]
    exact (hμ μ).sum_le_tsum SX fun _ _ => hnn _

/-- Exact Coulomb-gauge divergence-free identity `d₀* (d₁* ω) = 0` on `SiteZ4`. -/
theorem d0Star_d1StarZ4_eq_zero (ω : PlaquetteZ4 → ℝ) (x : SiteZ4) :
    (∑ μ : Fin 4, (d1StarZ4 ω (x, μ) - d1StarZ4 ω (unShiftSiteZ4 x μ, μ))) = 0 := by
  unfold d1StarZ4; dsimp only
  simp_rw [← Finset.sum_sub_distrib]
  let A (μ ν : Fin 4) : ℝ :=
    (extPlaqZ4 ω x μ ν - extPlaqZ4 ω (unShiftSiteZ4 x ν) μ ν) -
      (extPlaqZ4 ω (unShiftSiteZ4 x μ) μ ν - extPlaqZ4 ω (unShiftSiteZ4 (unShiftSiteZ4 x μ) ν) μ ν)
  change (∑ μ : Fin 4, ∑ ν : Fin 4, A μ ν) = 0
  have hswap : ∀ μ ν : Fin 4, A ν μ = -A μ ν := by
    intro μ ν
    dsimp [A]
    rw [extPlaqZ4_swap ω x ν μ, extPlaqZ4_swap ω (unShiftSiteZ4 x μ) ν μ,
        extPlaqZ4_swap ω (unShiftSiteZ4 x ν) ν μ, unShiftSiteZ4_comm x ν μ,
        extPlaqZ4_swap ω (unShiftSiteZ4 (unShiftSiteZ4 x μ) ν) ν μ]
    ring
  have hneg : (∑ μ : Fin 4, ∑ ν : Fin 4, A μ ν) = -(∑ μ : Fin 4, ∑ ν : Fin 4, A μ ν) := by
    calc (∑ μ : Fin 4, ∑ ν : Fin 4, A μ ν)
        = ∑ ν : Fin 4, ∑ μ : Fin 4, A μ ν := Finset.sum_comm
      _ = ∑ μ : Fin 4, ∑ ν : Fin 4, (-A μ ν) :=
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => hswap μ ν
      _ = -(∑ μ : Fin 4, ∑ ν : Fin 4, A μ ν) := by simp_rw [Finset.sum_neg_distrib]
  linarith

private theorem sum_fin4_skew_sq (M : Fin 4 → Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, (M μ ν - M ν μ) ^ 2) =
      2 * (∑ ν : Fin 4, ∑ μ : Fin 4, M ν μ ^ 2) -
      2 * (∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * M ν μ) := by
  simp only [Fin.sum_univ_four]; ring

private theorem sum_fin4_outer_sq (v : Fin 4 → ℝ) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, v μ * v ν) = (∑ μ : Fin 4, v μ) ^ 2 := by
  simp only [Fin.sum_univ_four]; ring

private theorem plaq_sum6_extPlaqZ4_sq (ω : PlaquetteZ4 → ℝ) (x : SiteZ4) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, extPlaqZ4 ω x μ ν ^ 2) =
      2 * ∑ u : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 },
        ω (plaqEquivSitePairZ4.symm (x, u)) ^ 2 := by
  have hlhs : (∑ μ : Fin 4, ∑ ν : Fin 4, extPlaqZ4 ω x μ ν ^ 2) =
      ((extPlaqZ4 ω x 0 0 ^ 2 + extPlaqZ4 ω x 0 1 ^ 2 + extPlaqZ4 ω x 0 2 ^ 2 + extPlaqZ4 ω x 0 3 ^ 2) +
       (extPlaqZ4 ω x 1 0 ^ 2 + extPlaqZ4 ω x 1 1 ^ 2 + extPlaqZ4 ω x 1 2 ^ 2 + extPlaqZ4 ω x 1 3 ^ 2) +
       (extPlaqZ4 ω x 2 0 ^ 2 + extPlaqZ4 ω x 2 1 ^ 2 + extPlaqZ4 ω x 2 2 ^ 2 + extPlaqZ4 ω x 2 3 ^ 2) +
       (extPlaqZ4 ω x 3 0 ^ 2 + extPlaqZ4 ω x 3 1 ^ 2 + extPlaqZ4 ω x 3 2 ^ 2 + extPlaqZ4 ω x 3 3 ^ 2)) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  have hrhs : (∑ u : { pair : Fin 4 × Fin 4 // pair.1 < pair.2 },
        ω (plaqEquivSitePairZ4.symm (x, u)) ^ 2) =
      (ω (mkPlaq x 0 1 (by decide)) ^ 2 + ω (mkPlaq x 0 2 (by decide)) ^ 2 + ω (mkPlaq x 0 3 (by decide)) ^ 2 +
       ω (mkPlaq x 1 2 (by decide)) ^ 2 + ω (mkPlaq x 1 3 (by decide)) ^ 2 + ω (mkPlaq x 2 3 (by decide)) ^ 2) := by
    rw [← fin6EquivAxisPair4.sum_comp, Fin.sum_univ_six]
    rfl
  rw [hlhs, hrhs,
      extPlaqZ4_self, extPlaqZ4_self, extPlaqZ4_self, extPlaqZ4_self,
      extPlaqZ4_swap ω x 0 1, extPlaqZ4_swap ω x 0 2, extPlaqZ4_swap ω x 0 3,
      extPlaqZ4_swap ω x 1 2, extPlaqZ4_swap ω x 1 3, extPlaqZ4_swap ω x 2 3,
      extPlaqZ4_of_lt ω x (by decide : (0 : Fin 4) < 1),
      extPlaqZ4_of_lt ω x (by decide : (0 : Fin 4) < 2),
      extPlaqZ4_of_lt ω x (by decide : (0 : Fin 4) < 3),
      extPlaqZ4_of_lt ω x (by decide : (1 : Fin 4) < 2),
      extPlaqZ4_of_lt ω x (by decide : (1 : Fin 4) < 3),
      extPlaqZ4_of_lt ω x (by decide : (2 : Fin 4) < 3)]
  unfold mkPlaq; ring

private theorem coulomb_cross_term_pair_eq {a : LinkZ4 → ℝ}
    (ha_dir : ∀ μ : Fin 4, Summable (fun x : SiteZ4 => a (x, μ) ^ 2)) (μ ν : Fin 4) :
    Summable (fun x : SiteZ4 =>
      (a (shiftSiteZ4 x μ, ν) - a (x, ν)) * (a (shiftSiteZ4 x ν, μ) - a (x, μ))) ∧
    Summable (fun y : SiteZ4 =>
      (a (y, μ) - a (unShiftSiteZ4 y μ, μ)) * (a (y, ν) - a (unShiftSiteZ4 y ν, ν))) ∧
    (∑' x : SiteZ4,
      (a (shiftSiteZ4 x μ, ν) - a (x, ν)) * (a (shiftSiteZ4 x ν, μ) - a (x, μ))) =
    ∑' y : SiteZ4,
      (a (y, μ) - a (unShiftSiteZ4 y μ, μ)) * (a (y, ν) - a (unShiftSiteZ4 y ν, ν)) := by
  have hdiff_l2 (α β : Fin 4) :
      Summable (fun x : SiteZ4 => (a (shiftSiteZ4 x β, α) - a (x, α)) ^ 2) :=
    summable_sq_sub ((ha_dir α).comp_injective (shiftEquivZ4 β).injective) (ha_dir α)
  have hbwd_l2 (α : Fin 4) :
      Summable (fun x : SiteZ4 => (a (x, α) - a (unShiftSiteZ4 x α, α)) ^ 2) :=
    summable_sq_sub (ha_dir α) ((ha_dir α).comp_injective (shiftEquivZ4 α).symm.injective)
  have s1 := (tsum_mul_abs_le_sqrt_tsum_sq (hdiff_l2 ν μ) (hdiff_l2 μ ν)).2.1
  have s2 := (tsum_mul_abs_le_sqrt_tsum_sq (hbwd_l2 μ) (hbwd_l2 ν)).2.1
  refine ⟨s1, s2, ?_⟩
  have ha_sh (α β : Fin 4) : Summable (fun x : SiteZ4 => a (shiftSiteZ4 x α, β) ^ 2) :=
    (ha_dir β).comp_injective (shiftEquivZ4 α).injective
  have ha_un (α β : Fin 4) : Summable (fun x : SiteZ4 => a (unShiftSiteZ4 x α, β) ^ 2) :=
    (ha_dir β).comp_injective (shiftEquivZ4 α).symm.injective
  have f1 := (tsum_mul_abs_le_sqrt_tsum_sq (ha_sh μ ν) (ha_sh ν μ)).2.1
  have f2 := (tsum_mul_abs_le_sqrt_tsum_sq (ha_sh μ ν) (ha_dir μ)).2.1
  have f3 := (tsum_mul_abs_le_sqrt_tsum_sq (ha_dir ν) (ha_sh ν μ)).2.1
  have f4 := (tsum_mul_abs_le_sqrt_tsum_sq (ha_dir ν) (ha_dir μ)).2.1
  have b1 := (tsum_mul_abs_le_sqrt_tsum_sq (ha_un ν ν) (ha_un μ μ)).2.1
  have b2 := (tsum_mul_abs_le_sqrt_tsum_sq (ha_dir ν) (ha_un μ μ)).2.1
  have b3 := (tsum_mul_abs_le_sqrt_tsum_sq (ha_un ν ν) (ha_dir μ)).2.1
  have hlhs_exp : (fun x : SiteZ4 =>
      (a (shiftSiteZ4 x μ, ν) - a (x, ν)) * (a (shiftSiteZ4 x ν, μ) - a (x, μ))) =
      fun x : SiteZ4 =>
        ((a (shiftSiteZ4 x μ, ν) * a (shiftSiteZ4 x ν, μ) - a (shiftSiteZ4 x μ, ν) * a (x, μ)) -
          a (x, ν) * a (shiftSiteZ4 x ν, μ)) + a (x, ν) * a (x, μ) := by
    funext x; ring
  have hrhs_exp : (fun y : SiteZ4 =>
      (a (y, μ) - a (unShiftSiteZ4 y μ, μ)) * (a (y, ν) - a (unShiftSiteZ4 y ν, ν))) =
      fun y : SiteZ4 =>
        ((a (unShiftSiteZ4 y ν, ν) * a (unShiftSiteZ4 y μ, μ) -
          a (y, ν) * a (unShiftSiteZ4 y μ, μ)) -
          a (unShiftSiteZ4 y ν, ν) * a (y, μ)) + a (y, ν) * a (y, μ) := by
    funext y; ring
  rw [hlhs_exp, hrhs_exp,
      (((f1.sub f2).sub f3).tsum_add f4), ((f1.sub f2).tsum_sub f3), f1.tsum_sub f2,
      (((b1.sub b2).sub b3).tsum_add f4), ((b1.sub b2).tsum_sub b3), b1.tsum_sub b2]
  have eq1 : (∑' x : SiteZ4, a (shiftSiteZ4 x μ, ν) * a (shiftSiteZ4 x ν, μ)) =
      ∑' y : SiteZ4, a (unShiftSiteZ4 y ν, ν) * a (unShiftSiteZ4 y μ, μ) := by
    rw [← ((shiftEquivZ4 ν).symm.trans (shiftEquivZ4 μ).symm).tsum_eq]
    refine tsum_congr fun y => ?_
    change a (shiftSiteZ4 (unShiftSiteZ4 (unShiftSiteZ4 y ν) μ) μ, ν) *
        a (shiftSiteZ4 (unShiftSiteZ4 (unShiftSiteZ4 y ν) μ) ν, μ) = _
    have h_a : shiftSiteZ4 (unShiftSiteZ4 (unShiftSiteZ4 y ν) μ) μ = unShiftSiteZ4 y ν :=
      shiftSiteZ4_unShiftSiteZ4 _ μ
    have h_b : shiftSiteZ4 (unShiftSiteZ4 (unShiftSiteZ4 y ν) μ) ν = unShiftSiteZ4 y μ := by
      rw [unShiftSiteZ4_comm y ν μ, shiftSiteZ4_unShiftSiteZ4 _ ν]
    rw [h_a, h_b]
  have eq2 : (∑' x : SiteZ4, a (shiftSiteZ4 x μ, ν) * a (x, μ)) =
      ∑' y : SiteZ4, a (y, ν) * a (unShiftSiteZ4 y μ, μ) := by
    rw [← (shiftEquivZ4 μ).symm.tsum_eq]
    refine tsum_congr fun y => ?_
    change a (shiftSiteZ4 (unShiftSiteZ4 y μ) μ, ν) * a (unShiftSiteZ4 y μ, μ) = _
    rw [shiftSiteZ4_unShiftSiteZ4 y μ]
  have eq3 : (∑' x : SiteZ4, a (x, ν) * a (shiftSiteZ4 x ν, μ)) =
      ∑' y : SiteZ4, a (unShiftSiteZ4 y ν, ν) * a (y, μ) := by
    rw [← (shiftEquivZ4 ν).symm.tsum_eq]
    refine tsum_congr fun y => ?_
    change a (unShiftSiteZ4 y ν, ν) * a (shiftSiteZ4 (unShiftSiteZ4 y ν) ν, μ) = _
    rw [shiftSiteZ4_unShiftSiteZ4 y ν]
  rw [eq1, eq2, eq3]

/-- For every `a ∈ ℓ²(LinkZ4)` satisfying the discrete Coulomb gauge condition
`∀ x, ∑ μ, (a (x, μ) - a (unShiftSiteZ4 x μ, μ)) = 0`, its full link-gradient `ℓ²` Dirichlet
energy equals `∑' p, d1Z4 a p ^ 2`. -/
theorem coulomb_dirichlet_eq_tsum_d1Z4_sq {a : LinkZ4 → ℝ}
    (ha : Summable (fun e : LinkZ4 => a e ^ 2))
    (hdiv0 : ∀ x : SiteZ4, (∑ μ : Fin 4, (a (x, μ) - a (unShiftSiteZ4 x μ, μ))) = 0) :
    (∑' x : SiteZ4, ∑ ν : Fin 4, ∑ μ : Fin 4, (a (shiftSiteZ4 x ν, μ) - a (x, μ)) ^ 2) =
      ∑' p : PlaquetteZ4, d1Z4 a p ^ 2 := by
  have ha_dir : ∀ μ : Fin 4, Summable (fun x : SiteZ4 => a (x, μ) ^ 2) :=
    (summable_link_iff_dirs (fun _ => sq_nonneg _)).mp ha
  have hd1_l2 : Summable (fun p : PlaquetteZ4 => d1Z4 a p ^ 2) :=
    (tsum_d1Z4_mul_eq_l2 (σ := fun _ => 0) ha (by simp)).1
  have hd1_planes := (summable_plaq_iff_planes (fun _ => sq_nonneg _)).mp hd1_l2
  have htsum_ext_sq :
      (∑' x : SiteZ4, ∑ μ : Fin 4, ∑ ν : Fin 4, extPlaqZ4 (d1Z4 a) x μ ν ^ 2) =
        2 * ∑' p : PlaquetteZ4, d1Z4 a p ^ 2 := by
    rw [tsum_congr (plaq_sum6_extPlaqZ4_sq (d1Z4 a)), tsum_mul_left,
        tsum_plaq_eq_sum_planes hd1_l2, Summable.tsum_finsetSum (fun u _ => hd1_planes u)]
  have hdiff_l2 : ∀ μ ν : Fin 4,
      Summable (fun x : SiteZ4 => (a (shiftSiteZ4 x ν, μ) - a (x, μ)) ^ 2) :=
    fun μ ν => summable_sq_sub ((ha_dir μ).comp_injective (shiftEquivZ4 ν).injective) (ha_dir μ)
  have hcross_pair := coulomb_cross_term_pair_eq ha_dir
  have hpt_div : ∀ y : SiteZ4,
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (a (y, μ) - a (unShiftSiteZ4 y μ, μ)) * (a (y, ν) - a (unShiftSiteZ4 y ν, ν))) = 0 := by
    intro y
    rw [sum_fin4_outer_sq (fun μ => a (y, μ) - a (unShiftSiteZ4 y μ, μ)), hdiv0 y]
    norm_num
  have hcross_zero :
      (∑' x : SiteZ4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (a (shiftSiteZ4 x μ, ν) - a (x, ν)) * (a (shiftSiteZ4 x ν, μ) - a (x, μ))) = 0 := by
    calc (∑' x : SiteZ4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            (a (shiftSiteZ4 x μ, ν) - a (x, ν)) * (a (shiftSiteZ4 x ν, μ) - a (x, μ)))
        = ∑ μ : Fin 4, ∑' x : SiteZ4, ∑ ν : Fin 4,
            (a (shiftSiteZ4 x μ, ν) - a (x, ν)) * (a (shiftSiteZ4 x ν, μ) - a (x, μ)) :=
          Summable.tsum_finsetSum (fun μ _ => summable_sum fun ν _ => (hcross_pair μ ν).1)
      _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑' x : SiteZ4,
            (a (shiftSiteZ4 x μ, ν) - a (x, ν)) * (a (shiftSiteZ4 x ν, μ) - a (x, μ)) :=
          Finset.sum_congr rfl fun μ _ => Summable.tsum_finsetSum (fun ν _ => (hcross_pair μ ν).1)
      _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑' y : SiteZ4,
            (a (y, μ) - a (unShiftSiteZ4 y μ, μ)) * (a (y, ν) - a (unShiftSiteZ4 y ν, ν)) :=
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => (hcross_pair μ ν).2.2
      _ = ∑ μ : Fin 4, ∑' y : SiteZ4, ∑ ν : Fin 4,
            (a (y, μ) - a (unShiftSiteZ4 y μ, μ)) * (a (y, ν) - a (unShiftSiteZ4 y ν, ν)) :=
          Finset.sum_congr rfl fun μ _ =>
            (Summable.tsum_finsetSum (fun ν _ => (hcross_pair μ ν).2.1)).symm
      _ = ∑' y : SiteZ4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            (a (y, μ) - a (unShiftSiteZ4 y μ, μ)) * (a (y, ν) - a (unShiftSiteZ4 y ν, ν)) :=
          (Summable.tsum_finsetSum (fun μ _ => summable_sum fun ν _ => (hcross_pair μ ν).2.1)).symm
      _ = ∑' _ : SiteZ4, (0 : ℝ) := tsum_congr hpt_div
      _ = 0 := tsum_zero
  have hpt_ext : ∀ x : SiteZ4,
      (∑ μ : Fin 4, ∑ ν : Fin 4, extPlaqZ4 (d1Z4 a) x μ ν ^ 2) =
        2 * (∑ ν : Fin 4, ∑ μ : Fin 4, (a (shiftSiteZ4 x ν, μ) - a (x, μ)) ^ 2) -
        2 * (∑ μ : Fin 4, ∑ ν : Fin 4,
          (a (shiftSiteZ4 x μ, ν) - a (x, ν)) * (a (shiftSiteZ4 x ν, μ) - a (x, μ))) := by
    intro x
    have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4, extPlaqZ4 (d1Z4 a) x μ ν ^ 2) =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((a (shiftSiteZ4 x μ, ν) - a (x, ν)) - (a (shiftSiteZ4 x ν, μ) - a (x, μ))) ^ 2 :=
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
        rw [extPlaqZ4_d1Z4]; ring
    rw [h1]
    exact sum_fin4_skew_sq (fun μ ν => a (shiftSiteZ4 x μ, ν) - a (x, ν))
  have hs_dir : Summable (fun x : SiteZ4 =>
      ∑ ν : Fin 4, ∑ μ : Fin 4, (a (shiftSiteZ4 x ν, μ) - a (x, μ)) ^ 2) :=
    summable_sum fun ν _ => summable_sum fun μ _ => hdiff_l2 μ ν
  have hs_cr : Summable (fun x : SiteZ4 =>
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (a (shiftSiteZ4 x μ, ν) - a (x, ν)) * (a (shiftSiteZ4 x ν, μ) - a (x, μ))) :=
    summable_sum fun μ _ => summable_sum fun ν _ => (hcross_pair μ ν).1
  rw [tsum_congr hpt_ext, (hs_dir.mul_left 2).tsum_sub (hs_cr.mul_left 2),
      tsum_mul_left, tsum_mul_left, hcross_zero, mul_zero, sub_zero] at htsum_ext_sq
  linarith

/-- **Mass-Regularized Coulomb-Gauge Primitive for Closed `ℓ²` Plaquette Cochains on `ℤ⁴`**:
For any `g ∈ ℓ²(PlaquetteZ4)` with `d₂ g = 0` and any `ε > 0`, the potential
`a := d1StarZ4 (convGreenEpsPlaqZ4 ε g)` lies in `ℓ²(LinkZ4) ∩ ℓ⁴(LinkZ4)`, satisfies
`g p - d1Z4 a p = ε * convGreenEpsPlaqZ4 ε g p` (whose `ℓ²` norm tends to `0` as `ε → 0⁺`), and
obeys the sharp 4D Loomis–Whitney `ℓ⁴` bound
`∑' e : LinkZ4, a e ^ 4 ≤ (3 / 4) ^ 4 * (∑' p : PlaquetteZ4, g p ^ 2) ^ 2`. -/
theorem coulomb_primitive_closed_plaqZ4 {g : PlaquetteZ4 → ℝ}
    (hg : Summable (fun p : PlaquetteZ4 => g p ^ 2))
    (hd2 : ∀ c : Cube3Z4, d2Z4 g c = 0) {ε : ℝ} (hε : 0 < ε) :
    let u : PlaquetteZ4 → ℝ := convGreenEpsPlaqZ4 ε g
    let a : LinkZ4 → ℝ := d1StarZ4 u
    Summable (fun e : LinkZ4 => a e ^ 2) ∧
      (∀ p : PlaquetteZ4, g p - d1Z4 a p = ε * u p) ∧
      (∑' p : PlaquetteZ4, d1Z4 a p ^ 2) ≤ (∑' p : PlaquetteZ4, g p ^ 2) ∧
      Summable (fun e : LinkZ4 => a e ^ 4) ∧
      (∑' e : LinkZ4, a e ^ 4) ≤ (3 / 4 : ℝ) ^ 4 * (∑' p : PlaquetteZ4, g p ^ 2) ^ 2 := by
  intro u a
  have hu_l2 : Summable (fun p : PlaquetteZ4 => u p ^ 2) := summable_sq_convGreenEpsPlaqZ4 hε hg
  have ha_l2 : Summable (fun e : LinkZ4 => a e ^ 2) := summable_sq_d1StarZ4_of_l2 hu_l2
  have hd2_u : ∀ c : Cube3Z4, d2Z4 u c = 0 := d2Z4_convGreenEpsPlaqZ4_eq_zero hε hg hd2
  have hd2_u_fn : d2Z4 u = fun _ => (0 : ℝ) := funext hd2_u
  have hd1_eq : ∀ p : PlaquetteZ4, g p - d1Z4 a p = ε * u p := by
    intro p
    have hpde := convGreenEpsPlaqZ4_pde hε hg p
    have hhw := hodge_weitzenbock_plaqZ4 u p
    have hd2s : d2StarZ4 (d2Z4 u) p = 0 := by
      rw [hd2_u_fn]
      unfold d2StarZ4 extCube3Z4
      refine Finset.sum_eq_zero fun α _ => ?_
      dsimp only
      split_ifs <;> simp
    change g p - d1Z4 (d1StarZ4 u) p = ε * u p
    linarith
  have hd1_l2_le : (∑' p : PlaquetteZ4, d1Z4 a p ^ 2) ≤ ∑' p : PlaquetteZ4, g p ^ 2 := by
    obtain ⟨hd1_l2, hpair⟩ := tsum_d1Z4_mul_eq_l2 ha_l2 hu_l2
    have hpair_nn : 0 ≤ ∑' p : PlaquetteZ4, d1Z4 a p * u p := by
      rw [hpair]
      exact tsum_nonneg fun e => by change 0 ≤ a e * a e; nlinarith
    have heu_l2 : Summable (fun p : PlaquetteZ4 => (ε * u p) ^ 2) := by
      simp_rw [mul_pow]; exact hu_l2.mul_left (ε ^ 2)
    have hprod_sum : Summable (fun p : PlaquetteZ4 => 2 * ε * (d1Z4 a p * u p)) :=
      ((tsum_mul_abs_le_sqrt_tsum_sq hd1_l2 hu_l2).2.1).mul_left (2 * ε)
    have hg_sq : (fun p : PlaquetteZ4 => g p ^ 2) =
        fun p : PlaquetteZ4 => (d1Z4 a p ^ 2 + 2 * ε * (d1Z4 a p * u p)) + (ε * u p) ^ 2 := by
      funext p
      have hp : g p = d1Z4 a p + ε * u p := by linarith [hd1_eq p]
      rw [hp]; ring
    rw [hg_sq, (hd1_l2.add hprod_sum).tsum_add heu_l2, hd1_l2.tsum_add hprod_sum, tsum_mul_left]
    have heu_nn : 0 ≤ ∑' p : PlaquetteZ4, (ε * u p) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    nlinarith
  -- Apply `sobolev_l2_to_l4_Z4` to `F x := √(∑ μ, a (x, μ) ^ 2)`:
  let F (x : SiteZ4) : ℝ := Real.sqrt (∑ μ : Fin 4, a (x, μ) ^ 2)
  have hF_sq : ∀ x : SiteZ4, F x ^ 2 = ∑ μ : Fin 4, a (x, μ) ^ 2 :=
    fun x => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have ha_dir : ∀ μ : Fin 4, Summable (fun x : SiteZ4 => a (x, μ) ^ 2) :=
    (summable_link_iff_dirs (fun _ => sq_nonneg _)).mp ha_l2
  have hF_l2 : Summable (fun x : SiteZ4 => F x ^ 2) := by
    simp_rw [hF_sq]; exact summable_sum fun μ _ => ha_dir μ
  obtain ⟨hF_l4, hF_sob⟩ := sobolev_l2_to_l4_Z4 hF_l2
  have hgradF_pt : ∀ (x : SiteZ4) (ν : Fin 4),
      (F (shiftSiteZ4 x ν) - F x) ^ 2 ≤ ∑ μ : Fin 4, (a (shiftSiteZ4 x ν, μ) - a (x, μ)) ^ 2 := by
    intro x ν
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
      (fun μ => a (shiftSiteZ4 x ν, μ)) (fun μ => a (x, μ))
    rw [← hF_sq (shiftSiteZ4 x ν), ← hF_sq x] at hcs
    have hprod_le : (∑ μ : Fin 4, a (shiftSiteZ4 x ν, μ) * a (x, μ)) ≤
        F (shiftSiteZ4 x ν) * F x := by
      have hF1 : 0 ≤ F (shiftSiteZ4 x ν) := Real.sqrt_nonneg _
      have hF2 : 0 ≤ F x := Real.sqrt_nonneg _
      by_contra hlt
      rw [not_le] at hlt
      have hnn : 0 ≤ F (shiftSiteZ4 x ν) * F x := mul_nonneg hF1 hF2
      have hsq_lt : (F (shiftSiteZ4 x ν) * F x) ^ 2 <
          (∑ μ : Fin 4, a (shiftSiteZ4 x ν, μ) * a (x, μ)) ^ 2 := by nlinarith
      nlinarith
    have hexp : (∑ μ : Fin 4, (a (shiftSiteZ4 x ν, μ) - a (x, μ)) ^ 2) =
        F (shiftSiteZ4 x ν) ^ 2 + F x ^ 2 -
          2 * ∑ μ : Fin 4, a (shiftSiteZ4 x ν, μ) * a (x, μ) := by
      rw [hF_sq, hF_sq]; simp only [Fin.sum_univ_four]; ring
    nlinarith
  have hdiff_l2 : ∀ μ ν : Fin 4,
      Summable (fun x : SiteZ4 => (a (shiftSiteZ4 x ν, μ) - a (x, μ)) ^ 2) :=
    fun μ ν => summable_sq_sub ((ha_dir μ).comp_injective (shiftEquivZ4 ν).injective) (ha_dir μ)
  have hgradF_sum : Summable (fun x : SiteZ4 => ∑ ν : Fin 4, (F (shiftSiteZ4 x ν) - F x) ^ 2) :=
    summable_sum fun ν _ =>
      summable_sq_sub (hF_l2.comp_injective (shiftEquivZ4 ν).injective) hF_l2
  have hgradA_sum : Summable (fun x : SiteZ4 =>
      ∑ ν : Fin 4, ∑ μ : Fin 4, (a (shiftSiteZ4 x ν, μ) - a (x, μ)) ^ 2) :=
    summable_sum fun ν _ => summable_sum fun μ _ => hdiff_l2 μ ν
  have hgrad_le_g :
      (∑' x : SiteZ4, ∑ ν : Fin 4, (F (shiftSiteZ4 x ν) - F x) ^ 2) ≤
        ∑' p : PlaquetteZ4, g p ^ 2 := by
    have h1 : (∑' x : SiteZ4, ∑ ν : Fin 4, (F (shiftSiteZ4 x ν) - F x) ^ 2) ≤
        ∑' x : SiteZ4, ∑ ν : Fin 4, ∑ μ : Fin 4, (a (shiftSiteZ4 x ν, μ) - a (x, μ)) ^ 2 :=
      hgradF_sum.tsum_le_tsum (fun x => Finset.sum_le_sum fun ν _ => hgradF_pt x ν) hgradA_sum
    rw [coulomb_dirichlet_eq_tsum_d1Z4_sq ha_l2 (d0Star_d1StarZ4_eq_zero u)] at h1
    exact le_trans h1 hd1_l2_le
  have ha4_le_F4 : ∀ x : SiteZ4, (∑ μ : Fin 4, a (x, μ) ^ 4) ≤ F x ^ 4 := by
    intro x
    have h4eq : F x ^ 4 = (F x ^ 2) ^ 2 := by ring
    rw [h4eq, hF_sq x]
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg (a (x, 0) * a (x, 1)), sq_nonneg (a (x, 0) * a (x, 2)),
      sq_nonneg (a (x, 0) * a (x, 3)), sq_nonneg (a (x, 1) * a (x, 2)),
      sq_nonneg (a (x, 1) * a (x, 3)), sq_nonneg (a (x, 2) * a (x, 3))]
  have ha4_dir : ∀ μ : Fin 4, Summable (fun x : SiteZ4 => a (x, μ) ^ 4) := fun μ =>
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun x => le_trans (Finset.single_le_sum (f := fun ν : Fin 4 => a (x, ν) ^ 4)
        (fun _ _ => by positivity) (Finset.mem_univ μ)) (ha4_le_F4 x)) hF_l4
  have ha4_sum : Summable (fun e : LinkZ4 => a e ^ 4) :=
    (summable_link_iff_dirs (fun _ => by positivity)).mpr ha4_dir
  have ha4_le : (∑' e : LinkZ4, a e ^ 4) ≤
      (3 / 4 : ℝ) ^ 4 * (∑' p : PlaquetteZ4, g p ^ 2) ^ 2 := by
    rw [tsum_link_eq_sum_dirs ha4_sum, ← Summable.tsum_finsetSum (fun μ _ => ha4_dir μ)]
    have h1 : (∑' x : SiteZ4, ∑ μ : Fin 4, a (x, μ) ^ 4) ≤ ∑' x : SiteZ4, F x ^ 4 :=
      (summable_sum fun μ _ => ha4_dir μ).tsum_le_tsum ha4_le_F4 hF_l4
    have hgrad_nn : 0 ≤ ∑' x : SiteZ4, ∑ ν : Fin 4, (F (shiftSiteZ4 x ν) - F x) ^ 2 :=
      tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact le_trans h1 (le_trans hF_sob
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgrad_nn hgrad_le_g 2) (by positivity)))
  exact ⟨ha_l2, hd1_eq, hd1_l2_le, ha4_sum, ha4_le⟩

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support
