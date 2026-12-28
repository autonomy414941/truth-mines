-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CartanCoefficientVolumes4

/-! # Exact regular Cartan quotient normalization

Evaluate the real polynomial commutant coefficient shell for each of the
three frozen subgroups. The ordinary coefficient measure yields the
factor equal to the frozen calibration divided by the square root of the
discriminant. This is the genuine Jacobian in the Weyl orbital identity. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ

private theorem conjugatePolynomial4 (d a : V4) (S t : RealGL4)
    (hS : S.val*companionMatrix4 d = t.val*S.val) :
    S.val*companionCentralizerLinear4 d a*S⁻¹.val =
      ∑ j : Fin 4, a j • t.val^j.val := by
  rw [evaluation_mul_centralizer4 d S.val t.val hS a,Matrix.mul_assoc,show S.val*S⁻¹.val = 1 from S.val_inv,Matrix.mul_one]

private theorem cartanCoefficientUnit_matrix4 (H : Subgroup RealGL4) (d : V4) (S : RealGL4)
    (hmem : ∀ u : RealGL4, Commute u.val (companionMatrix4 d) → S*u*S⁻¹ ∈ H) (a : V4)
    (ha : (companionCentralizerLinear4 d a).det ≠ 0) :
    (cartanCoefficientUnit4 H d S hmem a).val.val =
      S.val*companionCentralizerLinear4 d a*S⁻¹.val := by
  unfold cartanCoefficientUnit4
  rw [dite_eq_left ha]
  change S.val*(unitsOfMatrix4 (companionCentralizerLinear4 d a)).val*S⁻¹.val = _
  rw [unitsOfMatrix4_val _ ha]

private theorem coefficientShellWeight_if4 (H : Subgroup RealGL4) (d : V4) (S : RealGL4)
    (hmem : ∀ u : RealGL4, Commute u.val (companionMatrix4 d) → S*u*S⁻¹ ∈ H)
    (B : Set H) (a : V4) (P : Prop) [Decidable P]
    (hP : P → (companionCentralizerLinear4 d a).det ≠ 0)
    (hB : (companionCentralizerLinear4 d a).det ≠ 0 →
      (cartanCoefficientUnit4 H d S hmem a ∈ B ↔ P)) :
    coefficientShellWeight4 H d S hmem B a =
      if P then ENNReal.ofReal |(companionCentralizerLinear4 d a).det|⁻¹ else 0 := by
  have he : ((companionCentralizerLinear4 d a).det ≠ 0 ∧
      cartanCoefficientUnit4 H d S hmem a ∈ B) ↔ P :=
    ⟨fun h => (hB h.1).mp h.2,fun h => ⟨hP h,(hB (hP h)).mpr h⟩⟩
  unfold coefficientShellWeight4
  by_cases hp : P
  · rw [ite_eq_left (he.mpr hp),ite_eq_left hp]
  · rw [ite_eq_right (mt he.mp hp),ite_eq_right hp]

private theorem real_shell_nonzero4 {x : ℝ} (hx : |x| ∈ Icc (1:ℝ) (Real.exp 1)) : x ≠ 0 :=
  abs_ne_zero.mp (ne_of_gt (zero_lt_one.trans_le hx.1))

private theorem complex_shell_nonzero4 {z : ℂ} (hz : ‖z‖^2 ∈ Icc (1:ℝ) (Real.exp 1)) :
    ‖z‖^2 ≠ 0 := ne_of_gt (zero_lt_one.trans_le hz.1)

private theorem splitEntryShell_if4 (y : V4) :
    splitEntryShellWeight4 y = if ∀ i : Fin 4, |y i| ∈ Icc (1:ℝ) (Real.exp 1) then
      ENNReal.ofReal |(Matrix.diagonal y).det|⁻¹ else 0 := by
  have hp : splitEntryShellWeight4 y = ∏ i : Fin 4, realShellDensity4 (y i) := by
    rw [splitEntryShellWeight4,realPairChart4_apply,Fin.prod_univ_four,realPairShellDensity4,realPairShellDensity4]
    change realShellDensity4 (y 0) * realShellDensity4 (y 1) *
      (realShellDensity4 (y 2) * realShellDensity4 (y 3)) =
      realShellDensity4 (y 0) * realShellDensity4 (y 1) * realShellDensity4 (y 2) * realShellDensity4 (y 3)
    ac_rfl
  rw [hp]
  by_cases h : ∀ i : Fin 4, |y i| ∈ Icc (1:ℝ) (Real.exp 1)
  · rw [ite_eq_left h,Matrix.det_diagonal,Finset.abs_prod,← Finset.prod_inv_distrib,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (abs_nonneg (y i)))]
    apply Finset.prod_congr rfl
    intro i _
    rw [realShellDensity4,ite_eq_left (h i)]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [realShellDensity4,ite_eq_right hi]

private theorem mixedEntryShell_if4 (y : V4) :
    mixedEntryShellWeight4 y =
      if |y 0| ∈ Icc (1:ℝ) (Real.exp 1) ∧ |y 1| ∈ Icc 1 (Real.exp 1) ∧
        ‖(⟨y 2,y 3⟩ : ℂ)‖^2 ∈ Icc 1 (Real.exp 1) then
        ENNReal.ofReal |(mixedMat4 (y 0) (y 1) ⟨y 2,y 3⟩).det|⁻¹ else 0 := by
  change realPairShellDensity4 (realPairChart4 y).1 *
    complexPairShellDensity4 (realPairChart4 y).2 = _
  rw [realPairChart4_apply]
  dsimp only [realPairShellDensity4,complexPairShellDensity4,realShellDensity4,complexShellDensity4]
  by_cases h0 : |y 0| ∈ Icc (1:ℝ) (Real.exp 1)
  · by_cases h1 : |y 1| ∈ Icc (1:ℝ) (Real.exp 1)
    · by_cases h2 : ‖(⟨y 2,y 3⟩ : ℂ)‖^2 ∈ Icc (1:ℝ) (Real.exp 1)
      · rw [ite_eq_left h0,ite_eq_left h1,ite_eq_left h2,ite_eq_left ⟨h0,h1,h2⟩,
          det_mixedMat4,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖(⟨y 2,y 3⟩ : ℂ)‖),mul_inv,mul_inv,
          ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
      · rw [ite_eq_right h2,mul_zero,ite_eq_right (fun h => h2 h.2.2)]
    · rw [ite_eq_right h1,mul_zero,zero_mul,ite_eq_right (fun h => h1 h.2.1)]
  · rw [ite_eq_right h0,zero_mul,zero_mul,ite_eq_right (fun h => h0 h.1)]

private theorem ellipticEntryShell_if4 (y : V4) :
    ellipticEntryShellWeight4 y =
      if ‖(⟨y 0,y 1⟩ : ℂ)‖^2 ∈ Icc (1:ℝ) (Real.exp 1) ∧
        ‖(⟨y 2,y 3⟩ : ℂ)‖^2 ∈ Icc 1 (Real.exp 1) then
        ENNReal.ofReal |(ellipticMat4 ⟨y 0,y 1⟩ ⟨y 2,y 3⟩).det|⁻¹ else 0 := by
  change complexPairShellDensity4 (realPairChart4 y).1 *
    complexPairShellDensity4 (realPairChart4 y).2 = _
  rw [realPairChart4_apply]
  dsimp only [complexPairShellDensity4,complexShellDensity4]
  by_cases h0 : ‖(⟨y 0,y 1⟩ : ℂ)‖^2 ∈ Icc (1:ℝ) (Real.exp 1)
  · by_cases h1 : ‖(⟨y 2,y 3⟩ : ℂ)‖^2 ∈ Icc (1:ℝ) (Real.exp 1)
    · rw [ite_eq_left h0,ite_eq_left h1,ite_eq_left ⟨h0,h1⟩,
        det_ellipticMat4,abs_of_nonneg (by positivity),mul_inv,ENNReal.ofReal_mul (by positivity)]
    · rw [ite_eq_right h1,mul_zero,ite_eq_right (fun h => h1 h.2)]
  · rw [ite_eq_right h0,zero_mul,ite_eq_right (fun h => h0 h.1)]

/-- Exact split coefficient shell in the native evaluation coordinates. -/
theorem splitCoefficientWeight_eval4 (u : Fin 4 → ℝˣ) (d : V4) (S : RealGL4)
    (he : S.val = splitEvaluation4 (fun i => (u i:ℝ)))
    (hS : S.val*companionMatrix4 d = (splitTorusHom4 u).val*S.val) (a : V4) :
    coefficientShellWeight4 splitTorus4 d S (splitCartan_contains_conjugated4 u d S hS)
      splitShell4 a = splitEntryShellWeight4 (S.val *ᵥ a) := by
  let y := S.val *ᵥ a
  let hmem := splitCartan_contains_conjugated4 u d S hS
  have hM : S.val*companionCentralizerLinear4 d a*S⁻¹.val = Matrix.diagonal y := by
    rw [conjugatePolynomial4 d a S (splitTorusHom4 u) hS,show y =
      splitEvaluation4 (fun i => (u i:ℝ)) *ᵥ a from congrArg (fun M : M4 => M *ᵥ a) he]
    exact (splitCartan_eval4 (fun i => (u i:ℝ)) a).symm
  have hd : (companionCentralizerLinear4 d a).det = (Matrix.diagonal y).det := by
    rw [← hM,Matrix.det_units_conj]
  rw [show splitEntryShellWeight4 (S.val*ᵥ a) = _ from splitEntryShell_if4 y]
  rw [coefficientShellWeight_if4 splitTorus4 d S hmem splitShell4 a
    (∀ i : Fin 4, |y i| ∈ Icc (1:ℝ) (Real.exp 1))]
  · rw [hd]
  · intro h
    rw [hd,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => real_shell_nonzero4 (h i)
  · intro ha
    have hval : (cartanCoefficientUnit4 splitTorus4 d S hmem a).val.val = Matrix.diagonal y :=
      (cartanCoefficientUnit_matrix4 splitTorus4 d S hmem a ha).trans hM
    change (∀ i : Fin 4, |(cartanCoefficientUnit4 splitTorus4 d S hmem a).val.val i i| ∈
      Icc (1:ℝ) (Real.exp 1)) ↔ _
    simp_rw [hval,Matrix.diagonal_apply_eq]

/-- Exact mixed coefficient shell in the two real and one complex coordinates. -/
theorem mixedCoefficientWeight_eval4 (u v : ℝˣ) (z : ℂˣ) (d : V4) (S : RealGL4)
    (he : S.val = mixedEvaluation4 (u:ℝ) (v:ℝ) (z:ℂ))
    (hS : S.val*companionMatrix4 d = (mixedTorusHom4 (u,v,z)).val*S.val) (a : V4) :
    coefficientShellWeight4 mixedTorus4 d S (mixedCartan_contains_conjugated4 u v z d S hS)
      mixedShell4 a = mixedEntryShellWeight4 (S.val *ᵥ a) := by
  let y := S.val *ᵥ a
  let hmem := mixedCartan_contains_conjugated4 u v z d S hS
  let w : ℂ := ⟨y 2,y 3⟩
  have hM : S.val*companionCentralizerLinear4 d a*S⁻¹.val = mixedMat4 (y 0) (y 1) w := by
    rw [conjugatePolynomial4 d a S (mixedTorusHom4 (u,v,z)) hS]
    have hy : y = mixedEvaluation4 (u:ℝ) (v:ℝ) (z:ℂ) *ᵥ a := congrArg (fun M : M4 => M *ᵥ a) he
    change _ = mixedMat4 (y 0) (y 1) ⟨y 2,y 3⟩
    rw [hy]
    exact (mixedCartan_eval4 (u:ℝ) (v:ℝ) (z:ℂ) a).symm
  have hd : (companionCentralizerLinear4 d a).det = (mixedMat4 (y 0) (y 1) w).det := by
    rw [← hM,Matrix.det_units_conj]
  rw [show mixedEntryShellWeight4 (S.val*ᵥ a) = _ from mixedEntryShell_if4 y]
  rw [coefficientShellWeight_if4 mixedTorus4 d S hmem mixedShell4 a
    (|y 0| ∈ Icc (1:ℝ) (Real.exp 1) ∧ |y 1| ∈ Icc 1 (Real.exp 1) ∧
      ‖w‖^2 ∈ Icc 1 (Real.exp 1))]
  · rw [hd]
  · intro h
    rw [hd,det_mixedMat4]
    exact mul_ne_zero (mul_ne_zero (real_shell_nonzero4 h.1) (real_shell_nonzero4 h.2.1))
      (complex_shell_nonzero4 h.2.2)
  · intro ha
    have hval := (cartanCoefficientUnit_matrix4 mixedTorus4 d S hmem a ha).trans hM
    change (|(cartanCoefficientUnit4 mixedTorus4 d S hmem a).val.val 0 0| ∈ Icc (1:ℝ) (Real.exp 1) ∧
      |(cartanCoefficientUnit4 mixedTorus4 d S hmem a).val.val 1 1| ∈ Icc 1 (Real.exp 1) ∧
      (cartanCoefficientUnit4 mixedTorus4 d S hmem a).val.val 2 2 ^ 2 +
      (cartanCoefficientUnit4 mixedTorus4 d S hmem a).val.val 3 2 ^ 2 ∈ Icc 1 (Real.exp 1)) ↔ _
    rw [hval,Complex.sq_norm,Complex.normSq_apply]
    change (|y 0| ∈ _ ∧ |y 1| ∈ _ ∧ (w.re^2+w.im^2) ∈ _) ↔ _
    simp only [pow_two]

/-- Exact elliptic coefficient shell in two complex coordinates. -/
theorem ellipticCoefficientWeight_eval4 (z w : ℂˣ) (d : V4) (S : RealGL4)
    (he : S.val = ellipticEvaluation4 (z:ℂ) (w:ℂ))
    (hS : S.val*companionMatrix4 d = (ellipticTorusHom4 (z,w)).val*S.val) (a : V4) :
    coefficientShellWeight4 ellipticTorus4 d S (ellipticCartan_contains_conjugated4 z w d S hS)
      ellipticShell4 a = ellipticEntryShellWeight4 (S.val *ᵥ a) := by
  let y := S.val *ᵥ a
  let hmem := ellipticCartan_contains_conjugated4 z w d S hS
  let p : ℂ := ⟨y 0,y 1⟩
  let q : ℂ := ⟨y 2,y 3⟩
  have hM : S.val*companionCentralizerLinear4 d a*S⁻¹.val = ellipticMat4 p q := by
    rw [conjugatePolynomial4 d a S (ellipticTorusHom4 (z,w)) hS]
    have hy : y = ellipticEvaluation4 (z:ℂ) (w:ℂ) *ᵥ a := congrArg (fun M : M4 => M *ᵥ a) he
    change _ = ellipticMat4 ⟨y 0,y 1⟩ ⟨y 2,y 3⟩
    rw [hy]
    exact (ellipticCartan_eval4 (z:ℂ) (w:ℂ) a).symm
  have hd : (companionCentralizerLinear4 d a).det = (ellipticMat4 p q).det := by
    rw [← hM,Matrix.det_units_conj]
  rw [show ellipticEntryShellWeight4 (S.val*ᵥ a) = _ from ellipticEntryShell_if4 y]
  rw [coefficientShellWeight_if4 ellipticTorus4 d S hmem ellipticShell4 a
    (‖p‖^2 ∈ Icc (1:ℝ) (Real.exp 1) ∧ ‖q‖^2 ∈ Icc 1 (Real.exp 1))]
  · rw [hd]
  · intro h
    rw [hd,det_ellipticMat4]
    exact mul_ne_zero (complex_shell_nonzero4 h.1) (complex_shell_nonzero4 h.2)
  · intro ha
    have hval := (cartanCoefficientUnit_matrix4 ellipticTorus4 d S hmem a ha).trans hM
    change ((cartanCoefficientUnit4 ellipticTorus4 d S hmem a).val.val 0 0 ^ 2 +
      (cartanCoefficientUnit4 ellipticTorus4 d S hmem a).val.val 1 0 ^ 2 ∈ Icc (1:ℝ) (Real.exp 1) ∧
      (cartanCoefficientUnit4 ellipticTorus4 d S hmem a).val.val 2 2 ^ 2 +
      (cartanCoefficientUnit4 ellipticTorus4 d S hmem a).val.val 3 2 ^ 2 ∈ Icc 1 (Real.exp 1)) ↔ _
    rw [hval,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    change ((p.re^2+p.im^2) ∈ _ ∧ (q.re^2+q.im^2) ∈ _) ↔ _
    simp only [pow_two]

end TruthMines.Results.GL4BeyondEndoscopy
