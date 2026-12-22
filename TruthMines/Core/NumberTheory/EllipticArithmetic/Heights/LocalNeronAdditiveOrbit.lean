module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeight
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.CenteredAdditiveReduction
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Local Tate correction at a centered cusp

The genuine Kummer quartics at a centered additive reduction give the
two possible Tate corrections. Integral tangent shears handle the
subsequent doubles without a classification of the component group.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve TateKummer IsUltrametricDist
open LocalReduction TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical Matrix
noncomputable section

private theorem cusp_origin_negDouble {K : Type*} [Field K] [DecidableEq K]
    (W : WeierstrassCurve K) {h : W.toAffine.Nonsingular 0 0}
    (h₃ : W.a₃ ≠ 0) (h₄ : W.a₄ = 0) :
    ∃ h' : W.toAffine.Nonsingular (-W.a₂) 0,
      -((2 : ℕ) • Affine.Point.some 0 0 h) = Affine.Point.some (-W.a₂) 0 h' := by
  have hn : (0:K) ≠ W.toAffine.negY 0 0 := by
    simpa [Affine.negY, eq_comm] using (neg_ne_zero.mpr h₃)
  have hSl : W.toAffine.slope 0 0 0 0 = 0 := by
    rw [Affine.slope_of_Y_ne rfl hn]
    simp [h₄]
  have hp : W.toAffine.Nonsingular (-W.a₂) 0 := by
    simpa [hSl, Affine.addX, Affine.negAddY] using
      (Affine.nonsingular_negAdd h h (fun hh ↦ hn hh.2))
  have hD : Affine.Point.some 0 0 h + Affine.Point.some 0 0 h =
      -Affine.Point.some (-W.a₂) 0 hp := by
    simpa only [hSl, Affine.addX, Affine.negAddY, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero] using
      (Affine.Point.add_self_of_Y_ne' (h₁ := h) hn)
  refine ⟨hp, ?_⟩
  rw [two_nsmul,hD,neg_neg]

private theorem double_center_coefficients {K : Type*} [Field K]
    (W : WeierstrassCurve K) (h₄ : W.a₄ = 0) (h₆ : W.a₆ = 0) (s : K) :
    let C : VariableChange K := ⟨1,-W.a₂,s,0⟩
    let V := C • W
    V.a₁ = W.a₁+2*s ∧
    V.a₂ = -(2*W.a₂) - s*W.a₁ - s^2 ∧
    V.a₃ = W.a₃-W.a₁*W.a₂ ∧
    V.a₄ = W.a₂^2 - s*(W.a₃-W.a₁*W.a₂) ∧ V.a₆ = 0 := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
      variableChange_a₆,h₄,h₆] <;> ring

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
private theorem cusp_origin_lift (W : WeierstrassCurve K) (h₆ : W.a₆ = 0)
    (h : W.toAffine.Nonsingular 0 0) :
    duplicationLift W (Affine.Point.some 0 0 h).xRep = ![-W.b₈,W.a₃^2] := by
  change duplicationLift W (![0,1] : Fin 2 → K) = _
  rw [duplicationLift_eq]
  ext i : 1
  fin_cases i <;> simp [WeierstrassCurve.b₆,h₆]

omit [IsUltrametricDist K] in
private theorem cusp_origin_logRatio (W : WeierstrassCurve K) (h₆ : W.a₆ = 0)
    (h : W.toAffine.Nonsingular 0 0) :
    logDuplicationRatio (NormedField.toAbsoluteValue K) W (Affine.Point.some 0 0 h) =
      Real.log (max ‖W.b₈‖ (‖W.a₃‖^2)) := by
  rw [logDuplicationRatio_eq_log_radius_duplicationLift, cusp_origin_lift W h₆ h]
  change Real.log (radius (NormedField.toAbsoluteValue K) (![-W.b₈,W.a₃^2] : Fin 2 → K)) -
    4 * Real.log (radius (NormedField.toAbsoluteValue K) (![0,1] : Fin 2 → K)) = _
  rw [radius_fin_two, radius_fin_two]
  change Real.log (max ‖-W.b₈‖ ‖W.a₃^2‖) - 4 * Real.log (max ‖(0:K)‖ ‖(1:K)‖) = _
  simp [norm_pow]

omit [IsUltrametricDist K] in
private theorem one_le_norm_doubleX_of_first_dominates (W : WeierstrassCurve K)
    (P : W.toAffine.Point)
    (h : ‖duplicationLift W P.xRep 1‖ ≤ ‖duplicationLift W P.xRep 0‖) :
    1 ≤ ‖((2 : ℕ) • P).xRep 0‖ := by
  by_cases hz : (2 : ℕ) • P = 0
  · simp [hz]
  obtain ⟨a,ha,he⟩ := duplicationLift_eq_smul_xRep P
  have h₀ : duplicationLift W P.xRep 0 = a * ((2 : ℕ) • P).xRep 0 := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun he (0 : Fin 2)
  have h₁ : duplicationLift W P.xRep 1 = a := by
    simpa [Pi.smul_apply, smul_eq_mul,xRep_snd_of_ne_zero hz] using congrFun he (1 : Fin 2)
  rw [h₀,h₁,norm_mul] at h
  exact le_of_mul_le_mul_left ((mul_one ‖a‖).le.trans h) (norm_pos_iff.mpr ha)

private theorem cusp_b8_norm_of_a3_le_a4 (W : WeierstrassCurve K)
    (h₁ : ‖W.a₁‖ < 1) (h₂ : ‖W.a₂‖ < 1) (h₆ : W.a₆ = 0)
    (h34 : ‖W.a₃‖ ≤ ‖W.a₄‖) (h₄ : W.a₄ ≠ 0) :
    ‖W.b₈‖ = ‖W.a₄‖ ^ 2 := by
  let A := W.a₂ * W.a₃^2
  let B := W.a₁ * W.a₃ * W.a₄
  have h₄' : 0 < ‖W.a₄‖ := norm_pos_iff.mpr h₄
  have hA : ‖A‖ < ‖W.a₄‖^2 := by
    dsimp only [A]
    rw [norm_mul,norm_pow]
    calc
      _ ≤ ‖W.a₂‖ * ‖W.a₄‖^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) h34 _) (norm_nonneg _)
      _ < _ := mul_lt_of_lt_one_left (pow_pos h₄' _) h₂
  have hB : ‖B‖ < ‖W.a₄‖^2 := by
    dsimp only [B]
    rw [norm_mul,norm_mul]
    calc
      _ ≤ ‖W.a₁‖ * ‖W.a₄‖ * ‖W.a₄‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h34 (norm_nonneg _)) (norm_nonneg _)
      _ < _ := by
        rw [mul_assoc,←pow_two]
        exact mul_lt_of_lt_one_left (pow_pos h₄' _) h₁
  have hAB : ‖A-B‖ < ‖W.a₄‖^2 := by
    rw [sub_eq_add_neg]
    exact (norm_add_le_max A (-B)).trans_lt (by simpa only [norm_neg] using max_lt hA hB)
  have hb : W.b₈ = (A-B)+(-(W.a₄^2)) := by
    dsimp [A,B,WeierstrassCurve.b₈]
    rw [h₆]
    ring
  have hb' : ‖A-B‖ < ‖-(W.a₄^2)‖ := by simpa [norm_pow] using hAB
  rw [hb,norm_add_eq_max_of_norm_ne_norm hb'.ne,max_eq_right hb'.le,norm_neg,norm_pow]

private theorem cusp_unit_x_is_stable (W : WeierstrassCurve K)
    (h₂ : ‖W.b₂‖ < 1) (h₄ : ‖W.b₄‖ < 1) (h₆ : ‖W.b₆‖ < 1) (h₈ : ‖W.b₈‖ < 1)
    (P : W.toAffine.Point) (hX : 1 ≤ ‖P.xRep 0‖) :
    logDuplicationRatio (NormedField.toAbsoluteValue K) W P = 0 ∧
      1 ≤ ‖((2:ℕ) • P).xRep 0‖ := by
  cases P with
  | zero =>
    refine ⟨logDuplicationRatio_zero _ _, ?_⟩
    change 1 ≤ ‖((2 : ℕ) • (0 : W.toAffine.Point)).xRep 0‖
    simp [Affine.Point.xRep_zero]
  | some x y h =>
    let P := Affine.Point.some x y h
    let r := ‖x‖
    change 1 ≤ r at hX
    let U := x^4 - W.b₄*x^2 - 2*W.b₆*x - W.b₈
    let V := 4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆
    have e : duplicationLift W P.xRep = ![U,V] := by
      change duplicationLift W (![x,1] : Fin 2 → K) = _
      rw [duplicationLift_eq]
      ext i : 1
      fin_cases i <;> simp [U,V]
    have ht (a : K) (ha : ‖a‖ < 1) (i : ℕ) (hi : i ≤ 4) : ‖a*x^i‖ < r^4 := by
      rw [norm_mul,norm_pow]
      calc
        _ ≤ ‖a‖*r^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hi) (norm_nonneg _)
        _ < _ := mul_lt_of_lt_one_left (pow_pos (zero_lt_one.trans_le hX) _) ha
    have h₂K : ‖(2:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
    have h₄K : ‖(4:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 4
    have hscale (a : K) (ha : ‖a‖ < 1) : ‖2*a‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h₂K).trans_lt ha
    let E := (-W.b₄)*x^2 + (-(2*W.b₆))*x + (-W.b₈)
    have hE1 : ‖(-W.b₄)*x^2‖ < r^4 := ht _ (by simpa using h₄) 2 (by decide)
    have hE2 : ‖(-(2*W.b₆))*x‖ < r^4 := by
      simpa only [pow_one] using ht _ (by simpa using hscale _ h₆) 1 (by decide)
    have hE3 : ‖-W.b₈‖ < r^4 := by
      simpa only [pow_zero,mul_one,norm_neg] using (ht W.b₈ h₈ 0 (by decide))
    have hE : ‖E‖ < r^4 :=
      (norm_add_le_max _ _).trans_lt
        (max_lt ((norm_add_le_max _ _).trans_lt (max_lt hE1 hE2)) hE3)
    have hUeq : U = x^4 + E := by dsimp [U,E]; ring
    have hUn : ‖U‖ = r^4 := by
      have hd : ‖E‖ < ‖x^4‖ := by rwa [norm_pow]
      rw [hUeq,norm_add_eq_max_of_norm_ne_norm hd.ne.symm,max_eq_left hd.le,norm_pow]
    have hV1 : ‖(4:K)*x^3‖ ≤ r^4 := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) _) h₄K).trans
        (pow_le_pow_right₀ hX (by decide))
    have hV2 := (ht W.b₂ h₂ 2 (by decide)).le
    have hV3 : ‖2*W.b₄*x‖ ≤ r^4 := by
      simpa only [pow_one] using (ht _ (hscale W.b₄ h₄) 1 (by decide)).le
    have hV4 : ‖W.b₆‖ ≤ r^4 := by
      simpa only [pow_zero,mul_one] using (ht W.b₆ h₆ 0 (by decide)).le
    have hVn : ‖V‖ ≤ r^4 :=
      (norm_add_le_max _ _).trans (max_le
        ((norm_add_le_max _ _).trans (max_le
          ((norm_add_le_max _ _).trans (max_le hV1 hV2)) hV3)) hV4)
    refine ⟨?_,one_le_norm_doubleX_of_first_dominates W P ?_⟩
    · rw [logDuplicationRatio_eq_log_radius_duplicationLift,e,show P.xRep = ![x,1] from rfl]
      rw [radius_fin_two,radius_fin_two]
      change Real.log (max ‖U‖ ‖V‖) - 4 * Real.log (max r ‖(1:K)‖) = _
      rw [norm_one,max_eq_left hX,max_eq_left (hVn.trans_eq hUn.symm),hUn,Real.log_pow]
      norm_num
    · rw [e]
      simpa [hUn] using hVn

private theorem cusp_small_invariants (W : WeierstrassCurve K)
    (h₁ : ‖W.a₁‖ < 1) (h₂ : ‖W.a₂‖ < 1) (h₃ : ‖W.a₃‖ < 1) (h₄ : ‖W.a₄‖ < 1)
    (h₆ : W.a₆ = 0) :
    ‖W.b₂‖ < 1 ∧ ‖W.b₄‖ < 1 ∧ ‖W.b₆‖ < 1 ∧ ‖W.b₈‖ < 1 := by
  let I : WeierstrassCurve (integers K) :=
    ⟨⟨W.a₁, mem_integers.mpr h₁.le⟩, ⟨W.a₂, mem_integers.mpr h₂.le⟩,
      ⟨W.a₃, mem_integers.mpr h₃.le⟩, ⟨W.a₄, mem_integers.mpr h₄.le⟩, 0⟩
  let ρ := IsLocalRing.residue (integers K)
  let f := algebraMap (integers K) K
  have hI : I.map f = W := by
    ext
    · rfl
    · rfl
    · rfl
    · rfl
    · simp [I,f,h₆]
  have hI₀ : I.map ρ = (⟨0,0,0,0,0⟩ : WeierstrassCurve (IsLocalRing.ResidueField (integers K))) := by
    ext
    · exact residue_eq_zero_iff_norm.mpr h₁
    · exact residue_eq_zero_iff_norm.mpr h₂
    · exact residue_eq_zero_iff_norm.mpr h₃
    · exact residue_eq_zero_iff_norm.mpr h₄
    · simp [I,ρ]
  have e₂ : ρ I.b₂ = 0 := by
    rw [← map_b₂, hI₀]
    simp [WeierstrassCurve.b₂]
  have e₄ : ρ I.b₄ = 0 := by
    rw [← map_b₄, hI₀]
    simp [WeierstrassCurve.b₄]
  have e₆ : ρ I.b₆ = 0 := by
    rw [← map_b₆, hI₀]
    simp [WeierstrassCurve.b₆]
  have e₈ : ρ I.b₈ = 0 := by
    rw [← map_b₈, hI₀]
    simp [WeierstrassCurve.b₈]
  rw [← hI, map_b₂, map_b₄, map_b₆, map_b₈]
  exact ⟨residue_eq_zero_iff_norm.mp e₂,residue_eq_zero_iff_norm.mp e₄,
    residue_eq_zero_iff_norm.mp e₆,residue_eq_zero_iff_norm.mp e₈⟩

private theorem cusp_wide_correction_eq_zero (W : WeierstrassCurve K)
    (h₂ : ‖W.b₂‖ < 1) (h₄ : ‖W.b₄‖ < 1) (h₆ : ‖W.b₆‖ < 1) (h₈ : ‖W.b₈‖ < 1)
    (P : W.toAffine.Point) (hX : 1 ≤ ‖P.xRep 0‖) :
    (∑' n, localTateSeriesTerm (NormedField.toAbsoluteValue K) W P n) = 0 := by
  have hn (n : ℕ) : 1 ≤ ‖((2^n : ℕ) • P).xRep 0‖ := by
    induction n with
    | zero => simpa only [pow_zero,one_nsmul] using hX
    | succ n ih =>
      rw [pow_succ,mul_nsmul]
      exact (cusp_unit_x_is_stable W h₂ h₄ h₆ h₈ _ ih).2
  have he (n : ℕ) : localTateSeriesTerm (NormedField.toAbsoluteValue K) W P n = 0 := by
    rw [localTateSeriesTerm,(cusp_unit_x_is_stable W h₂ h₄ h₆ h₈ _ (hn n)).1,mul_zero]
  simp [he]

private theorem cusp_tangent_double_closed (W : WeierstrassCurve K)
    (h₁ : ‖W.a₁‖ < 1) (h₂ : ‖W.a₂‖ ≤ ‖W.a₃‖)
    (h₃ : W.a₃ ≠ 0) (h₃u : ‖W.a₃‖ < 1) (h₄ : W.a₄ = 0) (h₆ : W.a₆ = 0) :
    ∃ s : K, let C : VariableChange K := ⟨1,-W.a₂,s,0⟩
      let V := C • W
      ‖V.a₁‖ < 1 ∧ ‖V.a₂‖ ≤ ‖W.a₃‖ ∧ ‖V.a₃‖ = ‖W.a₃‖ ∧
        V.a₄ = 0 ∧ V.a₆ = 0 := by
  let d := W.a₃-W.a₁*W.a₂
  let q := ‖W.a₃‖
  have hq : 0 < q := norm_pos_iff.mpr h₃
  have hprod : ‖W.a₁*W.a₂‖ < q := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hq h₁)
  have hd : ‖d‖ = q := by
    have hh : ‖-(W.a₁*W.a₂)‖ < q := by simpa only [norm_neg] using hprod
    unfold d
    rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm hh.ne.symm, max_eq_left hh.le]
  have hd₀ : d ≠ 0 := norm_ne_zero_iff.mp (hd.trans_ne hq.ne')
  let s := W.a₂^2/d
  have hs : ‖s‖ ≤ q := by
    unfold s
    rw [norm_div,norm_pow,hd,div_le_iff₀ hq,←pow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) h₂ _
  have h2n : ‖(2:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
  obtain ⟨c₁,c₂,c₃,c₄,c₆⟩ := double_center_coefficients W h₄ h₆ s
  refine ⟨s, ?_⟩
  dsimp only at c₁ c₂ c₃ c₄ c₆ ⊢
  rw [c₁,c₂,c₃,c₄,c₆]
  refine ⟨?_,?_,hd,?_,rfl⟩
  · have ht : ‖2*s‖ ≤ q := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h2n).trans hs
    exact (norm_add_le_max _ _).trans_lt (max_lt h₁ (ht.trans_lt h₃u))
  · have ht1 : ‖-(2*W.a₂)‖ ≤ q := by
      rw [norm_neg,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h2n).trans h₂
    have ht2 : ‖-(s*W.a₁)‖ ≤ q := by
      rw [norm_neg,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) h₁.le).trans hs
    have ht3 : ‖-(s^2)‖ ≤ q := by
      rw [norm_neg,norm_pow,pow_two]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hs.trans h₃u.le)).trans hs
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact (norm_add_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le ht1 ht2)) ht3)
  · change W.a₂ ^ 2 - W.a₂ ^ 2 / d * d = 0
    field_simp [hd₀]
    simp

end

end TruthMines.Core.NumberTheory.EllipticArithmetic
