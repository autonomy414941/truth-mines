module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeight
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.CenteredAdditiveReduction
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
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


private abbrev cuspSeries (W : WeierstrassCurve K) (P : W.toAffine.Point) : ℝ :=
  ∑' n, localTateSeriesTerm (NormedField.toAbsoluteValue K) W P n

omit [IsUltrametricDist K] in
private theorem cusp_logRatio_neg (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    logDuplicationRatio (NormedField.toAbsoluteValue K) W (-P) =
      logDuplicationRatio (NormedField.toAbsoluteValue K) W P := by
  rw [logDuplicationRatio_eq_log_radius_duplicationLift,logDuplicationRatio_eq_log_radius_duplicationLift,
    Affine.Point.xRep_neg]

omit [IsUltrametricDist K] in
private theorem cusp_series_neg (W : WeierstrassCurve K) (P : W.toAffine.Point) :
    cuspSeries W (-P) = cuspSeries W P := by
  apply tsum_congr
  intro n
  simp only [localTateSeriesTerm,smul_neg,cusp_logRatio_neg]

private theorem cusp_series_unitScale (W : WeierstrassCurve K)
    (C : VariableChange K) (hU : (C.u : K) = 1) (hr : ‖C.r‖ ≤ 1) (P : (C • W).toAffine.Point) :
    cuspSeries W (variableChangePointEquiv C W P) = cuspSeries (C • W) P := by
  apply tsum_congr
  intro n
  rw [localTateSeriesTerm, localTateSeriesTerm, ← map_nsmul,
    logDuplicationRatio_eq_of_unitScaleTranslation C W hU hr]

omit [IsUltrametricDist K] in
private theorem cusp_series_step (W : WeierstrassCurve K) [W.IsElliptic]
    (P : W.toAffine.Point) :
    cuspSeries W ((2:ℕ) • P) =
      4 * cuspSeries W P - logDuplicationRatio (NormedField.toAbsoluteValue K) W P :=
  localTateSeries_sum_double (NormedField.toAbsoluteValue K) W P

private theorem cusp_series_of_a3_le_a4 (W : WeierstrassCurve K) [W.IsElliptic]
    (ha₁ : ‖W.a₁‖ < 1) (ha₂ : ‖W.a₂‖ < 1) (ha₃ : ‖W.a₃‖ < 1) (ha₄ : ‖W.a₄‖ < 1)
    (ha₆ : W.a₆ = 0) (hle : ‖W.a₃‖ ≤ ‖W.a₄‖) (h : W.toAffine.Nonsingular 0 0) :
    cuspSeries W (Affine.Point.some 0 0 h) = Real.log ‖W.b₈‖ / 4 := by
  let P := Affine.Point.some 0 0 h
  have ha₄' : W.a₄ ≠ 0 := by
    intro hz
    have hz₃ : W.a₃ = 0 := norm_le_zero_iff.mp (by simpa only [hz,norm_zero] using hle)
    simp [Affine.nonsingular_zero,ha₆,hz₃,hz] at h
  have hb := cusp_b8_norm_of_a3_le_a4 W ha₁ ha₂ ha₆ hle ha₄'
  have hdom : ‖W.a₃‖^2 ≤ ‖W.b₈‖ := by
    rw [hb]
    exact pow_le_pow_left₀ (norm_nonneg _) hle _
  have ha := one_le_norm_doubleX_of_first_dominates W P (by
    rw [cusp_origin_lift W ha₆ h]
    change ‖W.a₃^2‖ ≤ ‖-W.b₈‖
    simpa only [norm_pow,norm_neg] using hdom)
  obtain ⟨hb₂,hb₄,hb₆,hb₈⟩ := cusp_small_invariants W ha₁ ha₂ ha₃ ha₄ ha₆
  have htail : cuspSeries W ((2:ℕ) • P) = 0 :=
    cusp_wide_correction_eq_zero W hb₂ hb₄ hb₆ hb₈ _ ha
  have hstep := cusp_series_step W P
  rw [htail,cusp_origin_logRatio W ha₆ h,max_eq_left hdom] at hstep
  linarith only [hstep]

omit [IsUltrametricDist K] in
private theorem cusp_b8_tangent (W : WeierstrassCurve K) (h₄ : W.a₄ = 0) (h₆ : W.a₆ = 0) :
    W.b₈ = W.a₂*W.a₃^2 := by
  simp [WeierstrassCurve.b₈,h₄,h₆]

omit [IsUltrametricDist K] in
private theorem cusp_origin_tangent_logRatio (W : WeierstrassCurve K)
    (ha₂ : ‖W.a₂‖ ≤ 1) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = 0) (h : W.toAffine.Nonsingular 0 0) :
    logDuplicationRatio (NormedField.toAbsoluteValue K) W (Affine.Point.some 0 0 h) =
      2 * Real.log ‖W.a₃‖ := by
  have hb : ‖W.b₈‖ ≤ ‖W.a₃‖^2 := by
    rw [cusp_b8_tangent W ha₄ ha₆,norm_mul,norm_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ha₂
  rw [cusp_origin_logRatio W ha₆ h,max_eq_right hb,Real.log_pow]
  norm_num

omit [IsUltrametricDist K] in
private theorem cusp_origin_in_next_coordinates (W : WeierstrassCurve K)
    (s : K) (h₃ : W.a₃ ≠ 0) (h₄ : W.a₄ = 0) (h : W.toAffine.Nonsingular 0 0) :
    let C : VariableChange K := ⟨1,-W.a₂,s,0⟩
    let V := C • W
    ∃ hV : V.toAffine.Nonsingular 0 0,
      variableChangePointEquiv C W (Affine.Point.some 0 0 hV) =
        -((2:ℕ) • Affine.Point.some 0 0 h) := by
  let C : VariableChange K := ⟨1,-W.a₂,s,0⟩
  let V := C • W
  obtain ⟨h',he⟩ := cusp_origin_negDouble W h₃ h₄ (h:=h)
  have hX : variableChangeX C 0 = -W.a₂ := by simp [C,variableChangeX]
  have hY : variableChangeY C 0 0 = 0 := by simp [C,variableChangeY]
  have hV : V.toAffine.Nonsingular 0 0 := (variableChange_nonsingular_iff C W 0 0).mpr
    (by rwa [hX,hY])
  refine ⟨hV, ?_⟩
  change variableChangePointFun C W (Affine.Point.some 0 0 hV) =
     -((2:ℕ) • Affine.Point.some 0 0 h)
  rw [he]
  simp only [variableChangePointFun,hX,hY]

private theorem cusp_tangent_logRatio_iterate (n : ℕ) (W : WeierstrassCurve K)
    (h₁ : ‖W.a₁‖ < 1) (h₂ : ‖W.a₂‖ ≤ ‖W.a₃‖)
    (h₃ : W.a₃ ≠ 0) (h₃u : ‖W.a₃‖ < 1) (h₄ : W.a₄ = 0) (h₆ : W.a₆ = 0)
    (h : W.toAffine.Nonsingular 0 0) :
    logDuplicationRatio (NormedField.toAbsoluteValue K) W ((2^n:ℕ) • Affine.Point.some 0 0 h) =
      2 * Real.log ‖W.a₃‖ := by
  induction n generalizing W with
  | zero =>
    simpa only [pow_zero,one_nsmul] using
      (cusp_origin_tangent_logRatio W (h₂.trans h₃u.le) h₄ h₆ h)
  | succ n ih =>
    obtain ⟨s,hn⟩ := cusp_tangent_double_closed W h₁ h₂ h₃ h₃u h₄ h₆
    let C : VariableChange K := ⟨1,-W.a₂,s,0⟩
    let V := C • W
    change ‖V.a₁‖ < 1 ∧ ‖V.a₂‖ ≤ ‖W.a₃‖ ∧ ‖V.a₃‖ = ‖W.a₃‖ ∧ V.a₄ = 0 ∧ V.a₆ = 0 at hn
    obtain ⟨ha,hb,hc,hd,he⟩ := hn
    obtain ⟨hV,hMove⟩ := cusp_origin_in_next_coordinates W s h₃ h₄ h
    change variableChangePointEquiv C W (Affine.Point.some 0 0 hV) =
      -((2:ℕ) • Affine.Point.some 0 0 h) at hMove
    have hR : ‖C.r‖ ≤ 1 := by
      change ‖-W.a₂‖ ≤ 1
      simpa only [norm_neg] using h₂.trans h₃u.le
    have hT := logDuplicationRatio_eq_of_unitScaleTranslation C W rfl hR
      ((2^n:ℕ) • Affine.Point.some 0 0 hV)
    rw [map_nsmul,hMove,smul_neg,cusp_logRatio_neg] at hT
    rw [pow_succ',mul_nsmul]
    refine hT.trans ?_
    rw [ih V ha (hb.trans_eq hc.symm) (norm_ne_zero_iff.mp (hc.trans_ne (norm_ne_zero_iff.mpr h₃)))
      (hc.trans_lt h₃u) hd he hV, hc]

private theorem cusp_tangent_series_of_a2_le_a3 (W : WeierstrassCurve K)
    (h₁ : ‖W.a₁‖ < 1) (h₂ : ‖W.a₂‖ ≤ ‖W.a₃‖)
    (h₃ : W.a₃ ≠ 0) (h₃u : ‖W.a₃‖ < 1) (h₄ : W.a₄ = 0) (h₆ : W.a₆ = 0)
    (h : W.toAffine.Nonsingular 0 0) :
    cuspSeries W (Affine.Point.some 0 0 h) = 2 * Real.log ‖W.a₃‖ / 3 := by
  let L := 2 * Real.log ‖W.a₃‖
  have hn (n : ℕ) :
      localTateSeriesTerm (NormedField.toAbsoluteValue K) W (Affine.Point.some 0 0 h) n =
        (1/4 : ℝ)^n * ((1/4) * L) := by
    rw [localTateSeriesTerm,cusp_tangent_logRatio_iterate n W h₁ h₂ h₃ h₃u h₄ h₆ h,pow_succ]
    simp only [L,mul_assoc]
  change (∑' n, localTateSeriesTerm (NormedField.toAbsoluteValue K) W (Affine.Point.some 0 0 h) n) = _
  simp_rw [hn]
  rw [tsum_mul_right, (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1/4:ℝ) < 1)).tsum_eq]
  dsimp only [L]
  ring

private theorem cusp_tangent_series_of_a3_lt_a2 [IsDiscreteValuationRing (integers K)]
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal (integers K)]
    (h₁ : ‖W.a₁‖ < 1) (h₂ : ‖W.a₂‖ < 1)
    (h₃ : W.a₃ ≠ 0) (hlt : ‖W.a₃‖ < ‖W.a₂‖)
    (h₄ : W.a₄ = 0) (h₆ : W.a₆ = 0) (h : W.toAffine.Nonsingular 0 0) :
    cuspSeries W (Affine.Point.some 0 0 h) = Real.log ‖W.b₈‖ / 4 := by
  let P := Affine.Point.some 0 0 h
  let C : VariableChange K := ⟨1,-W.a₂,0,0⟩
  let V := C • W
  obtain ⟨h12,h32⟩ := cusp_smaller_depth_is_uniformizer W h₁ h₂ h₃ hlt h₄ h₆
  have ha₂₀ : 0 < ‖W.a₂‖ := (norm_nonneg _).trans_lt hlt
  have ha₂ne : W.a₂ ≠ 0 := norm_ne_zero_iff.mp ha₂₀.ne'
  obtain ⟨c₁,c₂,c₃,c₄,c₆⟩ := double_center_coefficients W h₄ h₆ 0
  have hv₁ : ‖V.a₁‖ < 1 := by
    change ‖(C • W).a₁‖ < 1
    simpa [C,c₁] using h₁
  have hv₂ : ‖V.a₂‖ < 1 := by
    have htwo : ‖(2:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
    have hnorm : ‖-(2*W.a₂)‖ < 1 := by
      rw [norm_neg,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) htwo).trans_lt h₂
    change ‖(C • W).a₂‖ < 1
    simpa [C,c₂] using hnorm
  have hv₄ : V.a₄ = W.a₂^2 := by
    change (C • W).a₄ = _
    simp [C,c₄]
  have hv₄n : ‖V.a₄‖ = ‖W.a₂‖^2 := by rw [hv₄,norm_pow]
  have hv₄lt : ‖V.a₄‖ < 1 := by
    rw [hv₄n]
    exact pow_lt_one₀ (norm_nonneg _) h₂ (by decide)
  have hv₃₄ : ‖V.a₃‖ ≤ ‖V.a₄‖ := by
    have hc : V.a₃ = W.a₃ - W.a₁*W.a₂ := c₃
    rw [hc,hv₄n,sub_eq_add_neg]
    apply (norm_add_le_max _ _).trans (max_le h32 ?_)
    rw [norm_neg,norm_mul,pow_two]
    exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
  have hv₆ : V.a₆ = 0 := c₆
  obtain ⟨hV,hMove⟩ := cusp_origin_in_next_coordinates W 0 h₃ h₄ h
  let Q := Affine.Point.some 0 0 hV
  have hr : ‖C.r‖ ≤ 1 := by change ‖-W.a₂‖ ≤ 1; simpa only [norm_neg] using h₂.le
  have hvb8 : ‖V.b₈‖ = ‖V.a₄‖^2 :=
    cusp_b8_norm_of_a3_le_a4 V hv₁ hv₂ hv₆ hv₃₄ (by rw [hv₄]; exact pow_ne_zero _ ha₂ne)
  have htail : cuspSeries W ((2:ℕ) • P) = Real.log ‖W.a₂‖ := calc
    _ = cuspSeries W (-((2:ℕ) • P)) := (cusp_series_neg W _).symm
    _ = cuspSeries V Q := by
      rw [← hMove]
      exact cusp_series_unitScale W C rfl hr Q
    _ = Real.log ‖V.b₈‖ / 4 :=
      cusp_series_of_a3_le_a4 V hv₁ hv₂ (hv₃₄.trans_lt hv₄lt) hv₄lt hv₆ hv₃₄ hV
    _ = _ := by rw [hvb8,hv₄n,Real.log_pow,Real.log_pow]; norm_num; ring
  have hs := cusp_series_step W P
  rw [htail, cusp_origin_tangent_logRatio W h₂.le h₄ h₆ h] at hs
  rw [cusp_b8_tangent W h₄ h₆,norm_mul,norm_pow,
    Real.log_mul ha₂₀.ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr h₃)), Real.log_pow]
  norm_num
  linarith only [hs]

private theorem cusp_tangent_series [IsDiscreteValuationRing (integers K)]
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal (integers K)]
    (h₁ : ‖W.a₁‖ < 1) (h₂ : ‖W.a₂‖ < 1)
    (h₃ : W.a₃ ≠ 0) (h₃u : ‖W.a₃‖ < 1) (h₄ : W.a₄ = 0) (h₆ : W.a₆ = 0)
    (h : W.toAffine.Nonsingular 0 0) :
    cuspSeries W (Affine.Point.some 0 0 h) =
      if ‖W.b₈‖ ≤ ‖W.a₃‖^3 then 2 * Real.log ‖W.a₃‖ / 3 else Real.log ‖W.b₈‖ / 4 := by
  have hb8 : ‖W.b₈‖ = ‖W.a₂‖*‖W.a₃‖^2 := by
    rw [cusp_b8_tangent W h₄ h₆,norm_mul,norm_pow]
  have hb : ‖W.b₈‖ ≤ ‖W.a₃‖^3 ↔ ‖W.a₂‖ ≤ ‖W.a₃‖ := by
    rw [hb8,show ‖W.a₃‖^3 = ‖W.a₃‖ * ‖W.a₃‖^2 by ring,
      mul_le_mul_iff_left₀ (pow_pos (norm_pos_iff.mpr h₃) _)]
  by_cases hle : ‖W.a₂‖ ≤ ‖W.a₃‖
  · rw [ite_eq_left (hb.mpr hle)]
    exact cusp_tangent_series_of_a2_le_a3 W h₁ hle h₃ h₃u h₄ h₆ h
  · rw [ite_eq_right (hb.not.mpr hle)]
    exact cusp_tangent_series_of_a3_lt_a2 W h₁ h₂ h₃ (lt_of_not_ge hle) h₄ h₆ h

private theorem cusp_centered_series [IsDiscreteValuationRing (integers K)]
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal (integers K)]
    (ha₁ : ‖W.a₁‖ < 1) (ha₂ : ‖W.a₂‖ < 1) (ha₃ : ‖W.a₃‖ < 1) (ha₄ : ‖W.a₄‖ < 1)
    (ha₆ : W.a₆ = 0) (h : W.toAffine.Nonsingular 0 0) :
    cuspSeries W (Affine.Point.some 0 0 h) =
      if ‖W.b₈‖ ≤ ‖W.a₃‖^3 then 2 * Real.log ‖W.a₃‖ / 3 else Real.log ‖W.b₈‖ / 4 := by
  by_cases hle : ‖W.a₃‖ ≤ ‖W.a₄‖
  · have ha₄' : W.a₄ ≠ 0 := by
      intro hz
      have hz₃ : W.a₃ = 0 := norm_le_zero_iff.mp (by simpa only [hz,norm_zero] using hle)
      simp [Affine.nonsingular_zero,ha₆,hz₃,hz] at h
    have h8 : ‖W.a₃‖^3 < ‖W.b₈‖ := by
      rw [cusp_b8_norm_of_a3_le_a4 W ha₁ ha₂ ha₆ hle ha₄']
      calc
        ‖W.a₃‖^3 = ‖W.a₃‖ * ‖W.a₃‖^2 := by ring
        _ ≤ ‖W.a₃‖ * ‖W.a₄‖^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hle _) (norm_nonneg _)
        _ < _ := mul_lt_of_lt_one_left (pow_pos (norm_pos_iff.mpr ha₄') _) ha₃
    rw [ite_eq_right h8.not_ge]
    exact cusp_series_of_a3_le_a4 W ha₁ ha₂ ha₃ ha₄ ha₆ hle h
  · have hlt : ‖W.a₄‖ < ‖W.a₃‖ := lt_of_not_ge hle
    have hn : 0 < ‖W.a₃‖ := (norm_nonneg _).trans_lt hlt
    have ha₃' : W.a₃ ≠ 0 := norm_ne_zero_iff.mp hn.ne'
    let s := W.a₄/W.a₃
    let C : VariableChange K := ⟨1,0,s,0⟩
    let V := C • W
    have hs : ‖s‖ < 1 := by
      dsimp [s]
      rwa [norm_div,div_lt_one hn]
    have hV₃ : V.a₃ = W.a₃ := by simp [V,C,variableChange_a₃]
    have hV₄ : V.a₄ = 0 := by
      have he : V.a₄ = W.a₄-s*W.a₃ := by simp [V,C,variableChange_a₄]
      rw [he]
      dsimp only [s]
      rw [div_mul_cancel₀ _ ha₃',sub_self]
    have hV₆ : V.a₆ = 0 := by simp [V,C,variableChange_a₆,ha₆]
    have hV₈ : V.b₈ = W.b₈ := by simp [V,C,variableChange_b₈]
    have hV₁ : ‖V.a₁‖ < 1 := by
      have he : V.a₁ = W.a₁+2*s := by simp [V,C,variableChange_a₁]
      have htwo : ‖(2:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 2
      have hsmall : ‖2*s‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) htwo).trans_lt hs
      rw [he]
      exact (norm_add_le_max _ _).trans_lt (max_lt ha₁ hsmall)
    have hV₂ : ‖V.a₂‖ < 1 := by
      have he : V.a₂ = W.a₂-s*W.a₁-s^2 := by simp [V,C,variableChange_a₂]
      have hmul : ‖s*W.a₁‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) ha₁.le).trans_lt hs
      have hp : ‖s^2‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hs (by decide)
      rw [he,sub_eq_add_neg,sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans_lt (max_lt ?_ (by simpa only [norm_neg] using hp))
      exact (norm_add_le_max _ _).trans_lt (max_lt ha₂ (by simpa only [norm_neg] using hmul))
    let O := integers K
    have hlift (a : K) (ha : ‖a‖ ≤ 1) : ∃ u : O, algebraMap O K u = a :=
      ⟨⟨a, mem_integers.mpr ha⟩, rfl⟩
    have hVint : V.IsIntegral O := isIntegral_of_exists_lift O
      (hlift _ hV₁.le) (hlift _ hV₂.le) (hlift _ (hV₃.symm ▸ ha₃.le))
      (by rw [hV₄]; exact ⟨0,map_zero _⟩) (by rw [hV₆]; exact ⟨0,map_zero _⟩)
    have hVmin : V.IsMinimal O := isMinimal_of_unitScale_integralChange W C rfl
    have hX : variableChangeX C 0 = 0 := by simp [C,variableChangeX]
    have hY : variableChangeY C 0 0 = 0 := by simp [C,variableChangeY]
    have hV : V.toAffine.Nonsingular 0 0 := (variableChange_nonsingular_iff C W 0 0).mpr
      (by rwa [hX,hY])
    let Q := Affine.Point.some 0 0 hV
    have hP : variableChangePointEquiv C W Q = Affine.Point.some 0 0 h := by
      change variableChangePointFun C W (Affine.Point.some 0 0 hV) = _
      simp only [variableChangePointFun,hX,hY]
    rw [← hP, cusp_series_unitScale W C rfl (by simp [C]) Q]
    have hS := cusp_tangent_series V hV₁ hV₂ (hV₃.symm ▸ ha₃') (hV₃.symm ▸ ha₃) hV₄ hV₆ hV
    simpa only [hV₃,hV₈] using hS

/-- The normalized local height at the true affine origin of a centered
additive minimal model. The weak norm comparison is Silverman's branch
condition, including the two possible division-polynomial zeros. -/
theorem localNeronHeight_eq_of_centeredAdditive [IsDiscreteValuationRing (integers K)]
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal (integers K)]
    (ha₁ : ‖W.a₁‖ < 1) (ha₂ : ‖W.a₂‖ < 1) (ha₃ : ‖W.a₃‖ < 1) (ha₄ : ‖W.a₄‖ < 1)
    (ha₆ : W.a₆ = 0) (h : W.toAffine.Nonsingular 0 0) :
    localNeronHeight (NormedField.toAbsoluteValue K) W ⟨Affine.Point.some 0 0 h, by simp⟩ =
      -Real.log ‖W.Δ‖ / 12 +
        if ‖W.b₈‖ ≤ ‖W.a₃‖^3 then Real.log ‖W.a₃‖ / 3 else Real.log ‖W.b₈‖ / 8 := by
  let P := Affine.Point.some 0 0 h
  have hx : P.xRep = ![0,1] := rfl
  change (1/2 : ℝ) * (Real.log (radius (NormedField.toAbsoluteValue K) P.xRep) +
    cuspSeries W P) - Real.log ‖W.Δ‖ / 12 = _
  rw [hx,radius_fin_two,cusp_centered_series W ha₁ ha₂ ha₃ ha₄ ha₆ h]
  change (1/2 : ℝ) * (Real.log (max ‖(0:K)‖ ‖(1:K)‖) +
    (if ‖W.b₈‖ ≤ ‖W.a₃‖^3 then 2*Real.log ‖W.a₃‖/3 else Real.log ‖W.b₈‖/4)) -
      Real.log ‖W.Δ‖ / 12 = _
  simp only [norm_zero,norm_one,max_eq_right (by norm_num : (0:ℝ) ≤ 1),Real.log_one,zero_add]
  split_ifs <;> ring

end

end TruthMines.Core.NumberTheory.EllipticArithmetic
