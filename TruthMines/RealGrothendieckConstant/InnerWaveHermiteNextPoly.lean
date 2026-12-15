import TruthMines.RealGrothendieckConstant.InnerWaveHermiteNextMod

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real
open MeasureTheory ProbabilityTheory

namespace TruthMines.RealGrothendieckConstant

noncomputable section

attribute [local irreducible] innerSeedE1Twos321 mkInnerFastStageVal swarSumAbsCPS unbiasTwosInner

private lemma laurent_mul_round_err_le (mBuf uAll uE1 nxtUnbias tailLo tailHi : ℕ)
    (htailLo : tailLo = ∑ k ∈ Finset.range 160, (nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 k).natAbs)
    (htailHi : tailHi = ∑ k ∈ Finset.range 160, (nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 (160 + (2 * mBuf + 1) + k)).natAbs)
    (hQ_round : ∀ i < 2 * mBuf + 1,
      |nextPolyRoundCoeff (2 * mBuf + 1) uAll uE1 i * 2 ^ 64 -
        nextPolyProdCoeff (2 * mBuf + 1) uAll uE1 (160 + i)| ≤ 2 ^ 63 ∧
      |nextPolyRoundCoeff (2 * mBuf + 1) uAll uE1 i| < 2 ^ 80)
    (hnxt : nxtUnbias =
      ∑ i ∈ Finset.range (2 * mBuf + 1),
        (nextPolyRoundCoeff (2 * mBuf + 1) uAll uE1 i + 2 ^ 158).toNat * (2 ^ 160) ^ i)
    (y : ℝ) :
    let eTail := (tailLo + tailHi + (1 <<< 64) - 1) >>> 64
    ‖evalLaurentInnerC mBuf uAll y * evalLaurentInnerC 160 uE1 y -
      evalLaurentInnerC mBuf nxtUnbias y‖ ≤
    ((eTail + (mBuf + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
  intro eTail
  set lBuf := 2 * mBuf + 1
  set lProd := lBuf + 320
  let A : ℕ → ℤ := biasedLimbInner uAll
  let B : ℕ → ℤ := biasedLimbInner uE1
  let P : ℕ → ℤ := nextPolyProdCoeff lBuf uAll uE1
  let Q : ℕ → ℤ := nextPolyRoundCoeff lBuf uAll uE1
  let E_mode : ℕ → ℂ := fun k =>
    Complex.exp ((((((k : ℤ) - ((mBuf + 160 : ℕ) : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I)
  have hE_norm : ∀ k, ‖E_mode k‖ = 1 := fun k => by
    dsimp only [E_mode]; exact Complex.norm_exp_ofReal_mul_I _
  have hprod_laurent :
      evalLaurentInnerC mBuf uAll y * evalLaurentInnerC 160 uE1 y =
        ∑ k ∈ Finset.range lProd, (((P k : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode k := by
    unfold evalLaurentInnerC
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product',
      show Finset.range (2 * mBuf + 1) = Finset.range lBuf from rfl,
      show Finset.range (2 * 160 + 1) = Finset.range 321 from rfl]
    have hterm_prod :
        ∀ ij ∈ Finset.range lBuf ×ˢ Finset.range 321,
          (((biasedLimbInner uAll ij.1 : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
            Complex.exp ((((((ij.1 : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I)) *
          (((biasedLimbInner uE1 ij.2 : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
            Complex.exp ((((((ij.2 : ℤ) - ((160 : ℕ) : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I)) =
          ((((A ij.1 * B ij.2 : ℤ) : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode (ij.1 + ij.2) := by
      intro ij _
      have hexp_mul :
          Complex.exp ((((((ij.1 : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I) *
            Complex.exp ((((((ij.2 : ℤ) - ((160 : ℕ) : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I) =
          E_mode (ij.1 + ij.2) := by
        dsimp only [E_mode]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_mul_mul_comm, hexp_mul]
      congr 1; dsimp only [A, B]; push_cast; ring
    rw [Finset.sum_congr rfl hterm_prod]
    have hmaps : ∀ ij ∈ Finset.range lBuf ×ˢ Finset.range 321, ij.1 + ij.2 ∈ Finset.range lProd := by
      intro ij hij
      have hp := Finset.mem_product.mp hij
      have h1' := Finset.mem_range.mp hp.1; have h2' := Finset.mem_range.mp hp.2
      exact Finset.mem_range.mpr (by dsimp only [lProd]; omega_safe)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [P, nextPolyProdCoeff, A, B]
    push_cast
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [(Finset.mem_filter.mp hij).2]
  have hnxt_laurent :
      evalLaurentInnerC mBuf nxtUnbias y =
        ∑ i ∈ Finset.range lBuf, (((Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * E_mode (160 + i) := by
    unfold evalLaurentInnerC
    have hlimb_q : ∀ i < lBuf, biasedLimbInner nxtUnbias i = Q i := by
      intro i hi
      dsimp only [biasedLimbInner]
      rw [hnxt, natLimb_sum_pow_eq 160 lBuf (by decide) _
        (fun j hj => by
          have hq : |Q j| < 2 ^ 80 := (hQ_round j hj).2
          have h1 : -|Q j| ≤ Q j := neg_abs_le (Q j)
          have h2 : Q j ≤ |Q j| := le_abs_self (Q j)
          have hnn : 0 ≤ Q j + 2 ^ 158 := by linarith only [hq, h1]
          have hlt_z : (((Q j + 2 ^ 158).toNat : ℕ) : ℤ) < (2 ^ 160 : ℤ) := by
            rw [Int.toNat_of_nonneg hnn]; linarith only [hq, h2]
          exact_mod_cast hlt_z) i hi]
      have hq : |Q i| < 2 ^ 80 := (hQ_round i hi).2
      have h1 : -|Q i| ≤ Q i := neg_abs_le (Q i)
      rw [Int.toNat_of_nonneg (by linarith only [hq, h1]), add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hlimb_q i (Finset.mem_range.mp hi)]
    have hcoef : (((Q i : ℝ) / (2 : ℝ) ^ 64 : ℂ)) = (((Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) := by
      push_cast; ring
    have hexp :
        Complex.exp ((((((i : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I) =
          E_mode (160 + i) := by
      dsimp only [E_mode]; congr 1; push_cast; ring
    rw [hcoef, hexp]
  rw [hprod_laurent, hnxt_laurent]
  have hlProd_split : lProd = (160 + lBuf) + 160 := by dsimp only [lProd]; omega_safe
  conv_lhs => rw [hlProd_split, Finset.sum_range_add, Finset.sum_range_add]
  have hdiff_split :
      ((∑ k ∈ Finset.range 160, (((P k : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode k +
        ∑ i ∈ Finset.range lBuf, (((P (160 + i) : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode (160 + i)) +
        ∑ k ∈ Finset.range 160, (((P (160 + lBuf + k) : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode (160 + lBuf + k)) -
        (∑ i ∈ Finset.range lBuf, (((Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * E_mode (160 + i)) =
      (∑ k ∈ Finset.range 160, (((P k : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode k) +
      (∑ k ∈ Finset.range 160, (((P (160 + lBuf + k) : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode (160 + lBuf + k)) +
      (∑ i ∈ Finset.range lBuf,
        (((P (160 + i) : ℝ) / (2 : ℝ) ^ 128 - (Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * E_mode (160 + i)) := by
    have hmid :
        (∑ i ∈ Finset.range lBuf, (((P (160 + i) : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode (160 + i)) -
          (∑ i ∈ Finset.range lBuf, (((Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * E_mode (160 + i)) =
        ∑ i ∈ Finset.range lBuf,
          (((P (160 + i) : ℝ) / (2 : ℝ) ^ 128 - (Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * E_mode (160 + i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [← hmid]; ring
  rw [hdiff_split]
  have hlo_bd :
      ‖∑ k ∈ Finset.range 160, (((P k : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode k‖ ≤
        (tailLo : ℝ) / (2 : ℝ) ^ 128 := by
    refine (norm_sum_le _ _).trans ?_
    rw [htailLo, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, hE_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 128),
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hhi_bd :
      ‖∑ k ∈ Finset.range 160, (((P (160 + lBuf + k) : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) *
          E_mode (160 + lBuf + k)‖ ≤
        (tailHi : ℝ) / (2 : ℝ) ^ 128 := by
    refine (norm_sum_le _ _).trans ?_
    rw [htailHi, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, hE_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 128),
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hmid_bd :
      ‖∑ i ∈ Finset.range lBuf,
          (((P (160 + i) : ℝ) / (2 : ℝ) ^ 128 - (Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * E_mode (160 + i)‖ ≤
        ((mBuf + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range lBuf,
        ‖(((P (160 + i) : ℝ) / (2 : ℝ) ^ 128 - (Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * E_mode (160 + i)‖ ≤
          (1 / 2 : ℝ) / (2 : ℝ) ^ 64 := by
      intro i hi
      rw [norm_mul, hE_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hr := (hQ_round i (Finset.mem_range.mp hi)).1
      have hr_real : |(Q i : ℝ) * (2 : ℝ) ^ 64 - (P (160 + i) : ℝ)| ≤ (2 : ℝ) ^ 63 := by
        have hcast : |((Q i * 2 ^ 64 - P (160 + i) : ℤ) : ℝ)| ≤ ((2 ^ 63 : ℤ) : ℝ) := by
          rw [← Int.cast_abs]; exact_mod_cast hr
        have heq : |(Q i : ℝ) * (2 : ℝ) ^ 64 - (P (160 + i) : ℝ)| =
            |((Q i * 2 ^ 64 - P (160 + i) : ℤ) : ℝ)| := by
          congr 1; push_cast; ring
        have hrhs : ((2 ^ 63 : ℤ) : ℝ) = (2 : ℝ) ^ 63 := by push_cast; ring
        rw [heq, ← hrhs]; exact hcast
      have hid : (P (160 + i) : ℝ) / (2 : ℝ) ^ 128 - (Q i : ℝ) / (2 : ℝ) ^ 64 =
          -((Q i : ℝ) * (2 : ℝ) ^ 64 - (P (160 + i) : ℝ)) / (2 : ℝ) ^ 128 := by ring
      rw [hid, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 128)]
      calc |(Q i : ℝ) * (2 : ℝ) ^ 64 - (P (160 + i) : ℝ)| / (2 : ℝ) ^ 128
          ≤ (2 : ℝ) ^ 63 / (2 : ℝ) ^ 128 := by gcongr
        _ = (1 / 2 : ℝ) / (2 : ℝ) ^ 64 := by norm_num
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [lBuf]; push_cast; linarith [show (0 : ℝ) < (2 : ℝ) ^ 64 by positivity]
  have heTail_ge : (((tailLo : ℝ) + (tailHi : ℝ)) / (2 : ℝ) ^ 128) ≤ (eTail : ℝ) / (2 : ℝ) ^ 64 := by
    dsimp only [eTail]
    rw [nat_shiftRight_eq_div_pow, show (1 <<< 64 : ℕ) = 2 ^ 64 by decide]
    have hceil_nat : tailLo + tailHi ≤ ((tailLo + tailHi + 2 ^ 64 - 1) / 2 ^ 64) * 2 ^ 64 := by
      have hdm := Nat.div_add_mod (tailLo + tailHi + (2 ^ 64 - 1)) (2 ^ 64)
      have hrem := Nat.mod_lt (tailLo + tailHi + (2 ^ 64 - 1)) (by positivity : 0 < 2 ^ 64)
      have heq_add : tailLo + tailHi + 2 ^ 64 - 1 = tailLo + tailHi + (2 ^ 64 - 1) := by omega_safe
      rw [heq_add]; omega_safe
    have hceil_r : (tailLo : ℝ) + (tailHi : ℝ) ≤
        (((tailLo + tailHi + 2 ^ 64 - 1) / 2 ^ 64 : ℕ) : ℝ) * (2 : ℝ) ^ 64 := by
      have hcast := Nat.cast_le (α := ℝ).mpr hceil_nat
      rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℝ) ^ 64 * (2 : ℝ) ^ 64 = (2 : ℝ) ^ 128 := by norm_num
    nlinarith
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _) |>.trans ?_)
  rw [Nat.cast_add, add_div]
  linarith [hlo_bd, hhi_bd, hmid_bd, heTail_ge, add_div (tailLo : ℝ) (tailHi : ℝ) ((2 : ℝ) ^ 128)]

lemma innerFast_next_poly_sound (mBuf depthL : ℕ)
    (hm_lo : 512 ≤ mBuf) (hm_hi : mBuf ≤ 5344)
    (_hpow : 2 * mBuf + 1 ≤ 2 ^ depthL) (_hdepth : depthL ≤ 14)
    (curMod w1N : ℕ)
    (hw1_lt : w1N < 2 ^ 71)
    (huAll_lt : unbiasTwosInner mBuf curMod < 2 ^ ((2 * mBuf + 1) * 160))
    (hw1_eq : w1N = ∑ i ∈ Finset.range (2 * mBuf + 1),
      (biasedLimbInner (unbiasTwosInner mBuf curMod) i).natAbs) :
    let fst := mkInnerFastStageVal mBuf depthL innerSeedE1Twos321
    let st := fst.base
    let uAll := unbiasTwosInner mBuf curMod
    let curNeg := uAll < st.biasL
    let curMag := if curNeg then st.biasL - uAll else uAll - st.biasL
    let magProd := (curMag * fst.e1Mag) &&& st.maskP
    let rawP := if curNeg != fst.e1Neg then (st.modP - magProd) &&& st.maskP else magProd
    let uP := (rawP + st.biasP) &&& st.maskP
    let uTLo := uP &&& st.maskTail
    let uTHi := uP >>> ((160 + st.lBuf) * 160)
    let gTLo := swarSumAbsCPS st.specTail uTLo (fun g _ => g)
    let tailLo := swarSumAbsCPS st.specTail uTLo (fun _ s => s)
    let gTHi := swarSumAbsCPS st.specTail uTHi (fun g _ => g)
    let tailHi := swarSumAbsCPS st.specTail uTHi (fun _ s => s)
    let eTail := (tailLo + tailHi + (1 <<< 64) - 1) >>> 64
    let centralU := (uP >>> (160 * 160)) &&& st.maskL
    let nxtSh := ((centralU + st.rHalfL) >>> 64) &&& st.kShiftL
    let nxtM := (nxtSh + st.modL - st.bAfterL) &&& st.maskL
    (gTLo && gTHi) = true →
      ∀ y : ℝ,
        ‖evalLaurentInnerC mBuf uAll y *
            evalLaurentInnerC 160 (unbiasTwosInner 160 innerSeedE1Twos321) y -
          evalLaurentInnerC mBuf (unbiasTwosInner mBuf nxtM) y‖ ≤
        ((eTail + (mBuf + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
  intro fst st uAll curNeg curMag magProd rawP uP uTLo uTHi gTLo tailLo gTHi tailHi
    eTail centralU nxtSh nxtM hgTail y
  have hmod := innerFast_next_mod_extract mBuf depthL innerSeedE1Twos321 hm_lo hm_hi
    innerSeedBase_swar_bound.1 innerSeedBase_swar_bound.2 curMod w1N hw1_lt huAll_lt hw1_eq hgTail
  exact laurent_mul_round_err_le mBuf uAll (unbiasTwosInner 160 innerSeedE1Twos321)
    (unbiasTwosInner mBuf nxtM) tailLo tailHi hmod.1 hmod.2.1 hmod.2.2.1 hmod.2.2.2 y

end

end TruthMines.RealGrothendieckConstant
