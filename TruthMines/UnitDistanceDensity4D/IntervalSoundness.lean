import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TruthMines.UnitDistanceDensity4D.GlobalCertSoundness

/-!
# Soundness of Fixed-Point Bessel-Hankel Evaluation and Dyadic Interval Chains (4D)

Proves that `checkDyadicChain hdr rads tiers tierIdx startNum startSqrt24 endNum steps = true`
(together with `checkGlobalData4 hdr boolCuts rads tiers = true`) certifies
`0 ≤ dualProfile (hdrB4 hdr) (hdrA4 hdr) (hdrD4 hdr) validCuts t` for every
`t ∈ [startNum / 256, endNum / 256]`:

1. Soundness of the `2^31`-scale range-reduced trigonometric Horner evaluator `evalSinCosNat4`
   (`± 5` units of `2^31`).
2. Soundness of the `2^48`-scale 15-term positive even/odd Horner Bessel evaluators
   `evalOmega4SmallLo`, `evalOmega4SmallHi`, and `evalJ0SmallLo` for `[0, 16)`.
3. Soundness of the `2^31`-scale point-Hankel `M = 3` WKB evaluators for `J₂` (`PAD_H2_BLO = 465`)
   and `Ω₄` (`PAD_H1_BLO = 350`) on `[16, ∞)`.
4. Soundness of `evalEndpointLb`, `evalCurvatureUb`, and `checkDyadicChain` via Rolle's second-
   derivative linear-interpolation lower bound (`le_of_second_deriv_bound`).
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity4D

noncomputable section

/-! ## Section 1: Fixed-Point Trigonometric Horner Soundness (`evalSinCosNat4`) -/

theorem pi_half_hi_bounds4 :
    (PI_HALF_HI : ℝ) < (Real.pi / 2) * (B_HI : ℝ) ∧
    (Real.pi / 2) * (B_HI : ℝ) < (PI_HALF_HI : ℝ) + 1 := by
  have hgt := Real.pi_gt_d20
  have hlt := Real.pi_lt_d20
  unfold PI_HALF_HI B_HI
  constructor <;> linarith only [hgt, hlt]

private theorem horner_step_bound4 {u c next d den : Nat} {U C CNext dR : ℝ}
    (hnext : B_LO - (u * c) / den = next)
    (hCNext : (B_LO : ℝ) - (U * C) / (dR * (B_LO : ℝ)) = CNext)
    (hd : 1 ≤ d) (hdR_eq : dR = (d : ℝ)) (hden : den = d * B_LO)
    (hu_le : u ≤ B_LO) (hc_le : c ≤ B_LO)
    (hUu : |U - (u : ℝ)| ≤ 1)
    (hC_bounds : 0 ≤ C ∧ C ≤ (B_LO : ℝ))
    (hcC : |(c : ℝ) - C| ≤ 2) :
    next ≤ B_LO ∧
    |(next : ℝ) - CNext| ≤ 1 + 3 / dR := by
  subst hnext hCNext hdR_eq hden
  refine ⟨Nat.sub_le _ _, ?_⟩
  have hBpos : 0 < B_LO := by unfold B_LO; norm_num
  have hdB_pos : 0 < d * B_LO := Nat.mul_pos (Nat.pos_of_ne_zero (by omega)) hBpos
  have hno_underflow : (u * c) / (d * B_LO) ≤ B_LO := by
    have h1 : u * c ≤ B_LO * B_LO := Nat.mul_le_mul hu_le hc_le
    have h2 : B_LO * B_LO ≤ B_LO * (d * B_LO) :=
      Nat.mul_le_mul_left B_LO (Nat.le_mul_of_pos_left B_LO (by omega))
    have hdiv := Nat.div_le_div_right (h1.trans h2) (c := d * B_LO)
    rwa [Nat.mul_div_cancel B_LO hdB_pos] at hdiv
  rw [Nat.cast_sub hno_underflow]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hBLO : (0 : ℝ) < (B_LO : ℝ) := by exact_mod_cast hBpos
  have hdBR : (0 : ℝ) < (d : ℝ) * (B_LO : ℝ) := mul_pos hd_pos hBLO
  have ⟨ht0, ht1⟩ := nat_div_sub_le_one (u * c) (d * B_LO) hdB_pos
  rw [Nat.cast_mul u c, Nat.cast_mul d B_LO] at ht0 ht1
  have hdiff_eq :
      ((B_LO : ℝ) - (((u * c) / (d * B_LO) : Nat) : ℝ)) -
        ((B_LO : ℝ) - (U * C) / ((d : ℝ) * (B_LO : ℝ))) =
      ((u : ℝ) * (c : ℝ) / ((d : ℝ) * (B_LO : ℝ)) - (((u * c) / (d * B_LO) : Nat) : ℝ)) +
      (U * C - (u : ℝ) * (c : ℝ)) / ((d : ℝ) * (B_LO : ℝ)) := by ring
  rw [hdiff_eq]
  have huR_le : (u : ℝ) ≤ (B_LO : ℝ) := by exact_mod_cast hu_le
  have hC_abs : |C| = C := abs_of_nonneg hC_bounds.1
  have hu_abs : |(u : ℝ)| = (u : ℝ) := abs_of_nonneg (Nat.cast_nonneg u)
  have hprod_diff : |U * C - (u : ℝ) * (c : ℝ)| ≤ 3 * (B_LO : ℝ) := by
    have hsplit : U * C - (u : ℝ) * (c : ℝ) =
        (U - (u : ℝ)) * C + (u : ℝ) * (C - (c : ℝ)) := by ring
    rw [hsplit]
    calc |(U - (u : ℝ)) * C + (u : ℝ) * (C - (c : ℝ))|
      _ ≤ |(U - (u : ℝ)) * C| + |(u : ℝ) * (C - (c : ℝ))| := abs_add_le _ _
      _ = |U - (u : ℝ)| * |C| + |(u : ℝ)| * |C - (c : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * (B_LO : ℝ) + (B_LO : ℝ) * 2 := by
          rw [hC_abs, hu_abs, abs_sub_comm C (c : ℝ)]
          exact add_le_add (mul_le_mul hUu hC_bounds.2 hC_bounds.1 zero_le_one)
            (mul_le_mul huR_le hcC (abs_nonneg _) hBLO.le)
      _ = 3 * (B_LO : ℝ) := by ring
  have hq : |(U * C - (u : ℝ) * (c : ℝ)) / ((d : ℝ) * (B_LO : ℝ))| ≤ 3 / (d : ℝ) := by
    rw [abs_div, abs_of_pos hdBR]
    have : 3 * (B_LO : ℝ) / ((d : ℝ) * (B_LO : ℝ)) = 3 / (d : ℝ) := by
      field_simp [hd_pos.ne', hBLO.ne']
    rw [← this]
    exact div_le_div_of_nonneg_right hprod_diff hdBR.le
  calc |((u : ℝ) * (c : ℝ) / ((d : ℝ) * (B_LO : ℝ)) - (((u * c) / (d * B_LO) : Nat) : ℝ)) +
          (U * C - (u : ℝ) * (c : ℝ)) / ((d : ℝ) * (B_LO : ℝ))|
    _ ≤ |(u : ℝ) * (c : ℝ) / ((d : ℝ) * (B_LO : ℝ)) - (((u * c) / (d * B_LO) : Nat) : ℝ)| +
          |(U * C - (u : ℝ) * (c : ℝ)) / ((d : ℝ) * (B_LO : ℝ))| := abs_add_le _ _
    _ ≤ 1 + 3 / (d : ℝ) := by
        rw [abs_of_nonneg ht0]; exact add_le_add ht1 hq

private theorem horner_stage_bounds4 {U C CNext d : ℝ}
    (hCNext : (B_LO : ℝ) - (U * C) / (d * (B_LO : ℝ)) = CNext)
    (hd : 1 ≤ d) (hB : 0 < (B_LO : ℝ))
    (hU0 : 0 ≤ U) (hU1 : U ≤ (B_LO : ℝ))
    (hC0 : 0 ≤ C) (hC1 : C ≤ (B_LO : ℝ)) :
    0 ≤ CNext ∧ CNext ≤ (B_LO : ℝ) := by
  subst hCNext
  have hdB : 0 < d * (B_LO : ℝ) := by positivity
  have hnn : 0 ≤ (U * C) / (d * (B_LO : ℝ)) := div_nonneg (mul_nonneg hU0 hC0) hdB.le
  have hub : (U * C) / (d * (B_LO : ℝ)) ≤ (B_LO : ℝ) := by
    rw [div_le_iff₀ hdB]
    have h1 : U * C ≤ (B_LO : ℝ) * (B_LO : ℝ) := mul_le_mul hU1 hC1 hC0 hB.le
    have h2 : 1 * ((B_LO : ℝ) * (B_LO : ℝ)) ≤ d * ((B_LO : ℝ) * (B_LO : ℝ)) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    linarith only [h1, h2]
  exact ⟨by linarith only [hub], by linarith only [hnn]⟩

private theorem real_cos_horner_chain4 (z : ℝ) :
    ∃ (C4 C3 C2 C1 C0 : ℝ),
      (B_LO : ℝ) - ((B_LO : ℝ) * z ^ 2) / 90 = C4 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * C4) / ((56 : ℝ) * (B_LO : ℝ)) = C3 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * C3) / ((30 : ℝ) * (B_LO : ℝ)) = C2 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * C2) / ((12 : ℝ) * (B_LO : ℝ)) = C1 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * C1) / ((2 : ℝ) * (B_LO : ℝ)) = C0 ∧
      C0 = (B_LO : ℝ) * cosPoly10 z := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold B_LO cosPoly10; push_cast; ring

private theorem real_sin_horner_chain4 (yAbs : Nat) :
    let z : ℝ := (yAbs : ℝ) / (B_LO : ℝ)
    ∃ (S4 S3 S2 S1 S0 : ℝ),
      (B_LO : ℝ) - ((B_LO : ℝ) * z ^ 2) / 110 = S4 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * S4) / ((72 : ℝ) * (B_LO : ℝ)) = S3 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * S3) / ((42 : ℝ) * (B_LO : ℝ)) = S2 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * S2) / ((20 : ℝ) * (B_LO : ℝ)) = S1 ∧
      (B_LO : ℝ) - (((B_LO : ℝ) * z ^ 2) * S1) / ((6 : ℝ) * (B_LO : ℝ)) = S0 ∧
      ((yAbs : ℝ) * S0) / (B_LO : ℝ) = (B_LO : ℝ) * sinPoly11 z := by
  dsimp only
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold B_LO sinPoly11; push_cast; ring

private theorem evalFromU4_unpack (quad : Nat) (yNeg : Bool) {yAbs : Nat} (u : Nat)
    (hok : (evalFromU4 quad yNeg yAbs u).ok = true) :
    yAbs ≤ 1687000000 ∧
    ∃ (c4 c3 c2 c1 c0 s4 s3 s2 s1 s0 sMag : Nat),
      B_LO - u / 90 = c4 ∧
      B_LO - (u * c4) / 120259084288 = c3 ∧
      B_LO - (u * c3) / 64424509440 = c2 ∧
      B_LO - (u * c2) / 25769803776 = c1 ∧
      B_LO - (u * c1) / 4294967296 = c0 ∧
      B_LO - u / 110 = s4 ∧
      B_LO - (u * s4) / 154618822656 = s3 ∧
      B_LO - (u * s3) / 90194313216 = s2 ∧
      B_LO - (u * s2) / 42949672960 = s1 ∧
      B_LO - (u * s1) / 12884901888 = s0 ∧
      (yAbs * s0) / B_LO = sMag ∧
      evalFromU4 quad yNeg yAbs u =
        match quad with
        | 0 => ⟨true, ⟨yNeg, sMag⟩, ⟨false, c0⟩⟩
        | 1 => ⟨true, ⟨false, c0⟩, ⟨!yNeg, sMag⟩⟩
        | 2 => ⟨true, ⟨!yNeg, sMag⟩, ⟨true, c0⟩⟩
        | _ => ⟨true, ⟨true, c0⟩, ⟨yNeg, sMag⟩⟩ := by
  by_cases hy : yAbs ≤ 1687000000
  · have hy_ble : Nat.ble yAbs 1687000000 = true := Nat.ble_eq.mpr hy
    refine ⟨hy, _, _, _, _, _, _, _, _, _, _, _,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    unfold evalFromU4
    simp only [hy_ble, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      nat_sub_def, nat_div_def, nat_mul_def]
    rcases quad with _ | _ | _ | _ <;> rfl
  · exfalso
    have hy_ble : Nat.ble yAbs 1687000000 = false :=
      Bool.eq_false_iff.mpr (fun h => hy (Nat.ble_eq.mp h))
    unfold evalFromU4 at hok; simp [hy_ble] at hok

private theorem evalSinCosNat4_unpack (rHi tNum : Nat)
    (hok : (evalSinCosNat4 rHi tNum).ok = true) :
    ∃ (xHi q : Nat) (yNeg : Bool) (diffHi yAbs : Nat),
      (rHi * tNum) / T_GRID = xHi ∧
      (xHi + PI_FOURTH_HI) / PI_HALF_HI = q ∧
      q ≤ 7000 ∧
      (!(Nat.ble (q * PI_HALF_HI) xHi)) = yNeg ∧
      (if yNeg then q * PI_HALF_HI - xHi else xHi - q * PI_HALF_HI) = diffHi ∧
      diffHi / HI_TO_LO = yAbs ∧
      evalSinCosNat4 rHi tNum = evalFromU4 (q % 4) yNeg yAbs ((yAbs * yAbs) / B_LO) := by
  let xHi : Nat := (rHi * tNum) / T_GRID
  let q : Nat := (xHi + PI_FOURTH_HI) / PI_HALF_HI
  have hdef : evalSinCosNat4 rHi tNum = evalFromQ4 xHi q (q * PI_HALF_HI) := rfl
  rw [hdef] at hok ⊢
  by_cases hq : q ≤ 7000
  · clear hok
    have hq_ble : Nat.ble q 7000 = true := Nat.ble_eq.mpr hq
    refine ⟨xHi, q, _, _, _, rfl, rfl, hq, rfl, rfl, rfl, ?_⟩
    unfold evalFromQ4
    simp only [hq_ble, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      nat_mod_def, nat_div_def, nat_mul_def, nat_sub_def]
  · exfalso
    have hq_ble : Nat.ble q 7000 = false :=
      Bool.eq_false_iff.mpr (fun h => hq (Nat.ble_eq.mp h))
    unfold evalFromQ4 at hok; simp [hq_ble] at hok

theorem evalFromU4_quad_sound (quad : Nat) (yNeg : Bool) {yAbs : Nat}
    (hquad : quad < 4)
    (hok : (evalFromU4 quad yNeg yAbs ((yAbs * yAbs) / B_LO)).ok = true) :
    let sc := evalFromU4 quad yNeg yAbs ((yAbs * yAbs) / B_LO)
    let ySigned : ℝ := if yNeg then -((yAbs : ℝ) / (B_LO : ℝ)) else (yAbs : ℝ) / (B_LO : ℝ)
    sc.sinVal.mag ≤ B_LO ∧
    sc.cosVal.mag ≤ B_LO ∧
    |sc.sinVal.toReal - (B_LO : ℝ) * sinSeq quad ySigned| ≤ 3.8 ∧
    |sc.cosVal.toReal - (B_LO : ℝ) * sinSeq (quad + 1) ySigned| ≤ 3.8 := by
  dsimp only
  generalize hu : (yAbs * yAbs) / B_LO = u at hok ⊢
  rcases evalFromU4_unpack quad yNeg u hok with
    ⟨hy, c4, c3, c2, c1, c0, s4, s3, s2, s1, s0, sMag,
     hc4, hc3, hc2, hc1, hc0, hs4, hs3, hs2, hs1, hs0, hsMag, heval⟩
  rw [heval]; clear heval
  have hBLO_val : (B_LO : ℝ) = 2147483648 := by unfold B_LO; norm_num
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by rw [hBLO_val]; norm_num
  generalize hz_def : (yAbs : ℝ) / (B_LO : ℝ) = z
  have hyR : (yAbs : ℝ) ≤ 1687000000 := by exact_mod_cast hy
  have hz0 : 0 ≤ z := by rw [← hz_def]; exact div_nonneg (Nat.cast_nonneg _) hBLO_pos.le
  have hz_ub : z ≤ 4 / 5 := by rw [← hz_def, hBLO_val]; linarith only [hyR]
  have hz2_ub : z ^ 2 ≤ 16 / 25 := by nlinarith only [hz0, hz_ub]
  have hu_le : u ≤ B_LO := by
    rw [← hu]
    exact (Nat.div_le_div_right (Nat.mul_le_mul hy hy)).trans (by unfold B_LO; norm_num)
  generalize hU_def : (B_LO : ℝ) * z ^ 2 = U
  have hU_eq : U = ((yAbs * yAbs : Nat) : ℝ) / (B_LO : ℝ) := by
    rw [← hU_def, ← hz_def]; push_cast; field_simp [hBLO_pos.ne']
  have ⟨hUu0, hUu1⟩ : 0 ≤ U - (u : ℝ) ∧ U - (u : ℝ) ≤ 1 := by
    rw [hU_eq, ← hu]; exact nat_div_sub_le_one (yAbs * yAbs) B_LO (by unfold B_LO; norm_num)
  have hUu_abs : |U - (u : ℝ)| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith only [hUu0, hUu1], by linarith only [hUu0, hUu1]⟩
  have hU0 : 0 ≤ U := by rw [← hU_def]; positivity
  have hU_le : U ≤ (B_LO : ℝ) := by rw [← hU_def]; nlinarith only [hz2_ub, hBLO_pos]
  rcases real_cos_horner_chain4 z with ⟨C4, C3, C2, C1, C0, hC4, hC3, hC2, hC1, hC0, hC0_poly⟩
  rw [hU_def] at hC4 hC3 hC2 hC1 hC0
  have hC4_b : 0 ≤ C4 ∧ C4 ≤ (B_LO : ℝ) := by
    rw [← hC4]; exact ⟨by linarith only [hU0, hU_le], by linarith only [hU0, hU_le]⟩
  have hC3_b := horner_stage_bounds4 hC3 (by norm_num) hBLO_pos hU0 hU_le hC4_b.1 hC4_b.2
  have hC2_b := horner_stage_bounds4 hC2 (by norm_num) hBLO_pos hU0 hU_le hC3_b.1 hC3_b.2
  have hC1_b := horner_stage_bounds4 hC1 (by norm_num) hBLO_pos hU0 hU_le hC2_b.1 hC2_b.2
  have hc4_le : c4 ≤ B_LO := by rw [← hc4]; exact Nat.sub_le _ _
  have hc4_err : |(c4 : ℝ) - C4| ≤ 2 := by
    have hsub : u / 90 ≤ B_LO := (Nat.div_le_self u 90).trans hu_le
    rw [← hc4, ← hC4, Nat.cast_sub hsub]
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one u 90 (by norm_num)
    rw [abs_le]; exact ⟨by linarith only [hUu0, hUu1, hd0, hd1], by linarith only [hUu0, hUu1, hd0, hd1]⟩
  have hc3_step := horner_step_bound4 (d := 56) hc3 hC3 (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hc4_le hUu_abs hC4_b hc4_err
  have hc2_step := horner_step_bound4 (d := 30) hc2 hC2 (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hc3_step.1 hUu_abs hC3_b (hc3_step.2.trans (by norm_num))
  have hc1_step := horner_step_bound4 (d := 12) hc1 hC1 (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hc2_step.1 hUu_abs hC2_b (hc2_step.2.trans (by norm_num))
  have hc0_step := horner_step_bound4 (d := 2) hc0 hC0 (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hc1_step.1 hUu_abs hC1_b (hc1_step.2.trans (by norm_num))
  rcases real_sin_horner_chain4 yAbs with ⟨S4, S3, S2, S1, S0, hS4, hS3, hS2, hS1, hS0, hS0_poly⟩
  rw [hz_def, hU_def] at hS4 hS3 hS2 hS1 hS0
  rw [hz_def] at hS0_poly
  have hS4_b : 0 ≤ S4 ∧ S4 ≤ (B_LO : ℝ) := by
    rw [← hS4]; exact ⟨by linarith only [hU0, hU_le], by linarith only [hU0, hU_le]⟩
  have hS3_b := horner_stage_bounds4 hS3 (by norm_num) hBLO_pos hU0 hU_le hS4_b.1 hS4_b.2
  have hS2_b := horner_stage_bounds4 hS2 (by norm_num) hBLO_pos hU0 hU_le hS3_b.1 hS3_b.2
  have hS1_b := horner_stage_bounds4 hS1 (by norm_num) hBLO_pos hU0 hU_le hS2_b.1 hS2_b.2
  have hs4_le : s4 ≤ B_LO := by rw [← hs4]; exact Nat.sub_le _ _
  have hs4_err : |(s4 : ℝ) - S4| ≤ 2 := by
    have hsub : u / 110 ≤ B_LO := (Nat.div_le_self u 110).trans hu_le
    rw [← hs4, ← hS4, Nat.cast_sub hsub]
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one u 110 (by norm_num)
    rw [abs_le]; exact ⟨by linarith only [hUu0, hUu1, hd0, hd1], by linarith only [hUu0, hUu1, hd0, hd1]⟩
  have hs3_step := horner_step_bound4 (d := 72) hs3 hS3 (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hs4_le hUu_abs hS4_b hs4_err
  have hs2_step := horner_step_bound4 (d := 42) hs2 hS2 (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hs3_step.1 hUu_abs hS3_b (hs3_step.2.trans (by norm_num))
  have hs1_step := horner_step_bound4 (d := 20) hs1 hS1 (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hs2_step.1 hUu_abs hS2_b (hs2_step.2.trans (by norm_num))
  have hs0_step := horner_step_bound4 (d := 6) hs0 hS0 (by norm_num) (by norm_num)
    (by unfold B_LO; norm_num) hu_le hs1_step.1 hUu_abs hS1_b (hs1_step.2.trans (by norm_num))
  have hsMag_le : sMag ≤ B_LO := by
    rw [← hsMag]
    have hyB : yAbs ≤ B_LO := hy.trans (by unfold B_LO; norm_num)
    have hBpos : 0 < B_LO := by unfold B_LO; norm_num
    have hdiv := Nat.div_le_div_right (Nat.mul_le_mul hyB hs0_step.1) (c := B_LO)
    rwa [Nat.mul_div_cancel B_LO hBpos] at hdiv
  have hcos_tay : (B_LO : ℝ) * |Real.cos z - cosPoly10 z| ≤ 1 / 2 := by
    have ht := abs_cos_sub_cosPoly10_le hz0
    have hz12 : z ^ 12 ≤ (4 / 5 : ℝ) ^ 12 := pow_le_pow_left₀ hz0 hz_ub 12
    have hmul : (B_LO : ℝ) * |Real.cos z - cosPoly10 z| ≤
        (B_LO : ℝ) * ((4 / 5 : ℝ) ^ 12 / 479001600) :=
      mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right hz12 (by norm_num))) hBLO_pos.le
    rw [hBLO_val] at hmul ⊢; exact hmul.trans (by norm_num)
  have hsin_tay : (B_LO : ℝ) * |Real.sin z - sinPoly11 z| ≤ 1 / 10 := by
    have ht := abs_sin_sub_sinPoly11_le hz0
    have hz13 : z ^ 13 ≤ (4 / 5 : ℝ) ^ 13 := pow_le_pow_left₀ hz0 hz_ub 13
    have hmul : (B_LO : ℝ) * |Real.sin z - sinPoly11 z| ≤
        (B_LO : ℝ) * ((4 / 5 : ℝ) ^ 13 / 6227020800) :=
      mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right hz13 (by norm_num))) hBLO_pos.le
    rw [hBLO_val] at hmul ⊢; exact hmul.trans (by norm_num)
  have hc0_err : |(c0 : ℝ) - (B_LO : ℝ) * Real.cos z| ≤ 3.8 := by
    have hrewrite : (c0 : ℝ) - (B_LO : ℝ) * Real.cos z =
        ((c0 : ℝ) - C0) - (B_LO : ℝ) * (Real.cos z - cosPoly10 z) := by rw [hC0_poly]; ring
    calc |(c0 : ℝ) - (B_LO : ℝ) * Real.cos z|
      _ = |((c0 : ℝ) - C0) - (B_LO : ℝ) * (Real.cos z - cosPoly10 z)| := by rw [hrewrite]
      _ ≤ |(c0 : ℝ) - C0| + |(B_LO : ℝ) * (Real.cos z - cosPoly10 z)| := abs_sub _ _
      _ = |(c0 : ℝ) - C0| + (B_LO : ℝ) * |Real.cos z - cosPoly10 z| := by
          rw [abs_mul, abs_of_pos hBLO_pos]
      _ ≤ (1 + 3 / 2) + 1 / 2 := add_le_add hc0_step.2 hcos_tay
      _ ≤ 3.8 := by norm_num
  have hsMag_err : |(sMag : ℝ) - (B_LO : ℝ) * Real.sin z| ≤ 3.8 := by
    have ⟨ht0, ht1⟩ := nat_div_sub_le_one (yAbs * s0) B_LO (by unfold B_LO; norm_num)
    rw [Nat.cast_mul, hsMag] at ht0 ht1
    have hs_div : |(sMag : ℝ) - ((yAbs : ℝ) * (s0 : ℝ)) / (B_LO : ℝ)| ≤ 1 := by
      rw [abs_le]; exact ⟨by linarith only [ht0, ht1], by linarith only [ht0, ht1]⟩
    have hs_horner : |(sMag : ℝ) - ((yAbs : ℝ) * S0) / (B_LO : ℝ)| ≤ 2.5 := by
      have hsplit : (sMag : ℝ) - ((yAbs : ℝ) * S0) / (B_LO : ℝ) =
          ((sMag : ℝ) - ((yAbs : ℝ) * (s0 : ℝ)) / (B_LO : ℝ)) + z * ((s0 : ℝ) - S0) := by
        rw [← hz_def, div_mul_eq_mul_div, mul_sub, sub_div]; ring
      rw [hsplit]
      calc |((sMag : ℝ) - ((yAbs : ℝ) * (s0 : ℝ)) / (B_LO : ℝ)) + z * ((s0 : ℝ) - S0)|
        _ ≤ |(sMag : ℝ) - ((yAbs : ℝ) * (s0 : ℝ)) / (B_LO : ℝ)| + |z * ((s0 : ℝ) - S0)| :=
            abs_add_le _ _
        _ ≤ 1 + (4 / 5) * (1 + 3 / 6) := by
            refine add_le_add hs_div ?_
            rw [abs_mul, abs_of_nonneg hz0]
            exact mul_le_mul hz_ub hs0_step.2 (abs_nonneg _) (by norm_num)
        _ ≤ 2.5 := by norm_num
    have hrewrite : (sMag : ℝ) - (B_LO : ℝ) * Real.sin z =
        ((sMag : ℝ) - ((yAbs : ℝ) * S0) / (B_LO : ℝ)) -
        (B_LO : ℝ) * (Real.sin z - sinPoly11 z) := by rw [hS0_poly]; ring
    calc |(sMag : ℝ) - (B_LO : ℝ) * Real.sin z|
      _ = |((sMag : ℝ) - ((yAbs : ℝ) * S0) / (B_LO : ℝ)) -
            (B_LO : ℝ) * (Real.sin z - sinPoly11 z)| := by rw [hrewrite]
      _ ≤ |(sMag : ℝ) - ((yAbs : ℝ) * S0) / (B_LO : ℝ)| +
            |(B_LO : ℝ) * (Real.sin z - sinPoly11 z)| := abs_sub _ _
      _ = |(sMag : ℝ) - ((yAbs : ℝ) * S0) / (B_LO : ℝ)| +
            (B_LO : ℝ) * |Real.sin z - sinPoly11 z| := by rw [abs_mul, abs_of_pos hBLO_pos]
      _ ≤ 2.5 + 1 / 10 := add_le_add hs_horner hsin_tay
      _ ≤ 3.8 := by norm_num
  generalize hyS_def : (if yNeg = true then -z else z) = ySigned
  have hsin_yS : Real.sin ySigned = if yNeg then -Real.sin z else Real.sin z := by
    rw [← hyS_def]; cases yNeg <;> simp [Real.sin_neg]
  have hcos_yS : Real.cos ySigned = Real.cos z := by
    rw [← hyS_def]; cases yNeg <;> simp [Real.cos_neg]
  have hs_pos : |(⟨yNeg, sMag⟩ : SInt).toReal - (B_LO : ℝ) * Real.sin ySigned| ≤ 3.8 := by
    rw [hsin_yS]; unfold SInt.toReal
    cases yNeg <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact hsMag_err
    · have : -(sMag : ℝ) - (B_LO : ℝ) * (-Real.sin z) =
          -((sMag : ℝ) - (B_LO : ℝ) * Real.sin z) := by ring
      rw [this, abs_neg]; exact hsMag_err
  have hs_neg : |(⟨!yNeg, sMag⟩ : SInt).toReal - (B_LO : ℝ) * (-Real.sin ySigned)| ≤ 3.8 := by
    rw [hsin_yS]; unfold SInt.toReal
    cases yNeg <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · have : -(sMag : ℝ) - (B_LO : ℝ) * (-Real.sin z) =
          -((sMag : ℝ) - (B_LO : ℝ) * Real.sin z) := by ring
      rw [this, abs_neg]; exact hsMag_err
    · have : (sMag : ℝ) - (B_LO : ℝ) * (-(-Real.sin z)) =
          (sMag : ℝ) - (B_LO : ℝ) * Real.sin z := by ring
      rw [this]; exact hsMag_err
  have hc_pos : |(⟨false, c0⟩ : SInt).toReal - (B_LO : ℝ) * Real.cos ySigned| ≤ 3.8 := by
    rw [hcos_yS]; simpa [SInt.toReal] using hc0_err
  have hc_neg : |(⟨true, c0⟩ : SInt).toReal - (B_LO : ℝ) * (-Real.cos ySigned)| ≤ 3.8 := by
    rw [hcos_yS]; unfold SInt.toReal; simp only [↓reduceIte]
    have : -(c0 : ℝ) - (B_LO : ℝ) * (-Real.cos z) =
        -((c0 : ℝ) - (B_LO : ℝ) * Real.cos z) := by ring
    rw [this, abs_neg]; exact hc0_err
  rcases quad with _ | _ | _ | _ | q4
  · exact ⟨hsMag_le, hc0_step.1, by simpa [sinSeq] using hs_pos, by simpa [sinSeq] using hc_pos⟩
  · exact ⟨hc0_step.1, hsMag_le, by simpa [sinSeq] using hc_pos, by simpa [sinSeq] using hs_neg⟩
  · exact ⟨hsMag_le, hc0_step.1, by simpa [sinSeq] using hs_neg, by simpa [sinSeq] using hc_neg⟩
  · exact ⟨hc0_step.1, hsMag_le, by simpa [sinSeq] using hc_neg, by simpa [sinSeq] using hs_pos⟩
  · omega

theorem evalSinCosNat4_sound {rHi tNum : Nat} {r : ℝ}
    (ht : tNum ≤ T_TAIL_NUM)
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * r)
    (hr_hi : (B_HI : ℝ) * r ≤ (rHi : ℝ) + 1)
    (hok : (evalSinCosNat4 rHi tNum).ok = true) :
    let sc := evalSinCosNat4 rHi tNum
    sc.sinVal.mag ≤ B_LO ∧
    sc.cosVal.mag ≤ B_LO ∧
    |sc.sinVal.toReal - (B_LO : ℝ) * Real.sin (r * ((tNum : ℝ) / 256))| ≤ 5 ∧
    |sc.cosVal.toReal - (B_LO : ℝ) * Real.cos (r * ((tNum : ℝ) / 256))| ≤ 5 := by
  dsimp only
  rcases evalSinCosNat4_unpack rHi tNum hok with
    ⟨xHi, q, yNeg, diffHi, yAbs, hxHi, hq, hq_ok, hyNeg, hdiff, hyAbs, heval_sc⟩
  rw [heval_sc] at hok ⊢; clear heval_sc
  generalize hsc : evalFromU4 (q % 4) yNeg yAbs ((yAbs * yAbs) / B_LO) = sc at hok ⊢
  have hq4 : q % 4 < 4 := Nat.mod_lt q (by norm_num)
  have hcore := evalFromU4_quad_sound (q % 4) yNeg hq4 (by rwa [hsc])
  dsimp only at hcore
  rw [hsc, sinSeq_mod_four, sinSeq_mod_four_succ] at hcore
  rcases hcore with ⟨hsinMag, hcosMag, hsin_core, hcos_core⟩
  generalize hz_def : (yAbs : ℝ) / (B_LO : ℝ) = z at hsin_core hcos_core
  generalize hyS_def : (if yNeg = true then -z else z) = ySigned at hsin_core hcos_core
  generalize hθ_def : r * ((tNum : ℝ) / 256) = θ
  let θApprox : ℝ := ySigned + (q : ℝ) * (Real.pi / 2)
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hHI_pos : (0 : ℝ) < (HI_TO_LO : ℝ) := by unfold HI_TO_LO; positivity
  have hBHI_split : (B_HI : ℝ) = (HI_TO_LO : ℝ) * (B_LO : ℝ) := by
    unfold B_HI HI_TO_LO B_LO; norm_num
  have hxHi_err : 0 ≤ (B_HI : ℝ) * θ - (xHi : ℝ) ∧ (B_HI : ℝ) * θ - (xHi : ℝ) ≤ 4097 := by
    have hgrid : (T_GRID : ℝ) = 256 := by unfold T_GRID; norm_num
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one (rHi * tNum) T_GRID (by unfold T_GRID; norm_num)
    rw [Nat.cast_mul, hgrid, hxHi] at hd0 hd1
    have htR : (tNum : ℝ) / 256 ≤ 4096 := by
      have htub : (tNum : ℝ) ≤ 1048576 := by unfold T_TAIL_NUM at ht; exact_mod_cast ht
      linarith only [htub]
    have ht_nn : 0 ≤ (tNum : ℝ) / 256 := by positivity
    have hlo_mul := mul_le_mul_of_nonneg_right hr_lo ht_nn
    have hhi_mul := mul_le_mul_of_nonneg_right hr_hi ht_nn
    have hθ_eq : (B_HI : ℝ) * θ = ((B_HI : ℝ) * r) * ((tNum : ℝ) / 256) := by rw [← hθ_def]; ring
    have hdiv_eq : (rHi : ℝ) * (tNum : ℝ) / 256 = (rHi : ℝ) * ((tNum : ℝ) / 256) := by ring
    constructor <;> linarith only [hd0, hd1, htR, hlo_mul, hhi_mul, hθ_eq, hdiv_eq]
  have ⟨hpi_lo, hpi_hi⟩ := pi_half_hi_bounds4
  have hq_pi_err :
      0 ≤ (q : ℝ) * ((Real.pi / 2) * (B_HI : ℝ) - (PI_HALF_HI : ℝ)) ∧
      (q : ℝ) * ((Real.pi / 2) * (B_HI : ℝ) - (PI_HALF_HI : ℝ)) ≤ 7000 := by
    have hqR : (q : ℝ) ≤ 7000 := by exact_mod_cast hq_ok
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    refine ⟨mul_nonneg hq_nn (by linarith only [hpi_lo]), ?_⟩
    calc (q : ℝ) * ((Real.pi / 2) * (B_HI : ℝ) - (PI_HALF_HI : ℝ))
      _ ≤ (q : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith only [hpi_hi]) hq_nn
      _ ≤ 7000 := by linarith only [hqR]
  have hdHi_err :
      |((xHi : ℝ) - (q : ℝ) * (PI_HALF_HI : ℝ)) - (HI_TO_LO : ℝ) * (B_LO : ℝ) * ySigned| ≤
        (HI_TO_LO : ℝ) := by
    have ⟨hy0, hy1⟩ := nat_div_sub_le_one diffHi HI_TO_LO (by unfold HI_TO_LO; norm_num)
    rw [hyAbs] at hy0 hy1
    have hz_mul : (B_LO : ℝ) * z = (yAbs : ℝ) := by
      rw [← hz_def]; exact mul_div_cancel₀ _ hBLO_pos.ne'
    by_cases hle : q * PI_HALF_HI ≤ xHi
    · have hyNeg_f : yNeg = false := by rw [← hyNeg, Nat.ble_eq.mpr hle]; rfl
      have hdiff_eq : (diffHi : ℝ) = (xHi : ℝ) - (q : ℝ) * (PI_HALF_HI : ℝ) := by
        rw [← hdiff, hyNeg_f]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hle, Nat.cast_mul]
      have hyS_eq : (B_LO : ℝ) * ySigned = (yAbs : ℝ) := by
        rw [← hyS_def, hyNeg_f]; simp only [Bool.false_eq_true, ↓reduceIte, hz_mul]
      rw [mul_assoc, hyS_eq]; rw [hdiff_eq] at hy0 hy1
      have hmul0 := mul_le_mul_of_nonneg_left hy0 hHI_pos.le
      have hmul1 := mul_le_mul_of_nonneg_left hy1 hHI_pos.le
      have hident : (HI_TO_LO : ℝ) * (((xHi : ℝ) - (q : ℝ) * (PI_HALF_HI : ℝ)) / (HI_TO_LO : ℝ) -
          (yAbs : ℝ)) =
          ((xHi : ℝ) - (q : ℝ) * (PI_HALF_HI : ℝ)) - (HI_TO_LO : ℝ) * (yAbs : ℝ) := by
        rw [mul_sub, mul_div_cancel₀ _ hHI_pos.ne']
      rw [hident, mul_zero] at hmul0; rw [hident, mul_one] at hmul1
      rw [abs_le]; constructor <;> linarith only [hmul0, hmul1]
    · have hle' : xHi ≤ q * PI_HALF_HI := Nat.le_of_not_le hle
      have hble_f : Nat.ble (q * PI_HALF_HI) xHi = false :=
        Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
      have hyNeg_t : yNeg = true := by rw [← hyNeg, hble_f]; rfl
      have hdiff_eq : (diffHi : ℝ) = (q : ℝ) * (PI_HALF_HI : ℝ) - (xHi : ℝ) := by
        rw [← hdiff, hyNeg_t]; simp only [↓reduceIte, Nat.cast_sub hle', Nat.cast_mul]
      have hyS_eq : (B_LO : ℝ) * ySigned = -(yAbs : ℝ) := by
        rw [← hyS_def, hyNeg_t]; simp only [↓reduceIte, mul_neg, hz_mul]
      rw [mul_assoc, hyS_eq]; rw [hdiff_eq] at hy0 hy1
      have hmul0 := mul_le_mul_of_nonneg_left hy0 hHI_pos.le
      have hmul1 := mul_le_mul_of_nonneg_left hy1 hHI_pos.le
      have hident : (HI_TO_LO : ℝ) * (((q : ℝ) * (PI_HALF_HI : ℝ) - (xHi : ℝ)) / (HI_TO_LO : ℝ) -
          (yAbs : ℝ)) =
          ((q : ℝ) * (PI_HALF_HI : ℝ) - (xHi : ℝ)) - (HI_TO_LO : ℝ) * (yAbs : ℝ) := by
        rw [mul_sub, mul_div_cancel₀ _ hHI_pos.ne']
      rw [hident, mul_zero] at hmul0; rw [hident, mul_one] at hmul1
      rw [mul_neg, abs_le]; constructor <;> linarith only [hmul0, hmul1]
  have hangle_err : (B_LO : ℝ) * |θ - θApprox| ≤ 1.2 := by
    have hident : (B_HI : ℝ) * (θ - θApprox) =
        ((B_HI : ℝ) * θ - (xHi : ℝ)) -
        (q : ℝ) * ((Real.pi / 2) * (B_HI : ℝ) - (PI_HALF_HI : ℝ)) +
        (((xHi : ℝ) - (q : ℝ) * (PI_HALF_HI : ℝ)) - (HI_TO_LO : ℝ) * (B_LO : ℝ) * ySigned) := by
      dsimp only [θApprox]; rw [hBHI_split]; ring
    have hHI_val : (HI_TO_LO : ℝ) = 131072 := by unfold HI_TO_LO; norm_num
    have habs_BHI : |(B_HI : ℝ) * (θ - θApprox)| ≤ 141505 := by
      rw [hident, hHI_val]
      have hd := abs_le.mp hdHi_err
      rw [hHI_val] at hd; rw [abs_le]
      constructor <;>
        linarith only [hxHi_err.1, hxHi_err.2, hq_pi_err.1, hq_pi_err.2, hd.1, hd.2]
    rw [hBHI_split, mul_assoc, abs_mul, abs_of_pos hHI_pos, hHI_val, abs_mul,
      abs_of_pos hBLO_pos] at habs_BHI
    linarith only [habs_BHI]
  rcases sin_add_nat_mul_pi_div_two q ySigned with ⟨hsin_q, hcos_q⟩
  have hsin_lip : |(B_LO : ℝ) * sinSeq q ySigned - (B_LO : ℝ) * Real.sin θ| ≤ 1.2 := by
    rw [← hsin_q, ← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le θ θApprox) hBLO_pos.le).trans
      hangle_err
  have hcos_lip : |(B_LO : ℝ) * sinSeq (q + 1) ySigned - (B_LO : ℝ) * Real.cos θ| ≤ 1.2 := by
    rw [← hcos_q, ← mul_sub, abs_mul, abs_of_pos hBLO_pos, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le θ θApprox) hBLO_pos.le).trans
      hangle_err
  refine ⟨hsinMag, hcosMag, ?_, ?_⟩
  · calc |sc.sinVal.toReal - (B_LO : ℝ) * Real.sin θ|
      _ = |(sc.sinVal.toReal - (B_LO : ℝ) * sinSeq q ySigned) +
            ((B_LO : ℝ) * sinSeq q ySigned - (B_LO : ℝ) * Real.sin θ)| := by ring_nf
      _ ≤ |sc.sinVal.toReal - (B_LO : ℝ) * sinSeq q ySigned| +
            |(B_LO : ℝ) * sinSeq q ySigned - (B_LO : ℝ) * Real.sin θ| := abs_add_le _ _
      _ ≤ 3.8 + 1.2 := add_le_add hsin_core hsin_lip
      _ = 5 := by norm_num
  · calc |sc.cosVal.toReal - (B_LO : ℝ) * Real.cos θ|
      _ = |(sc.cosVal.toReal - (B_LO : ℝ) * sinSeq (q + 1) ySigned) +
            ((B_LO : ℝ) * sinSeq (q + 1) ySigned - (B_LO : ℝ) * Real.cos θ)| := by ring_nf
      _ ≤ |sc.cosVal.toReal - (B_LO : ℝ) * sinSeq (q + 1) ySigned| +
            |(B_LO : ℝ) * sinSeq (q + 1) ySigned - (B_LO : ℝ) * Real.cos θ| := abs_add_le _ _
      _ ≤ 3.8 + 1.2 := add_le_add hcos_core hcos_lip
      _ = 5 := by norm_num

/-! ## Section 2: `checkSqrt24`, `scaleDivLb`, and 15-Term Positive Even/Odd Bessel Horner -/

theorem checkSqrt24_sound {tNum s24 : Nat} (h : checkSqrt24 tNum s24 = true) :
    (s24 : ℝ) ≤ (SHIFT28 : ℝ) * Real.sqrt ((tNum : ℝ) / 256) ∧
    (SHIFT28 : ℝ) * Real.sqrt ((tNum : ℝ) / 256) ≤ (s24 : ℝ) + 1 := by
  unfold checkSqrt24 at h
  simp only [Bool.and_eq_true, Nat.ble_eq, nat_mul_def, nat_add_def] at h
  rcases h with ⟨h1, h2⟩
  have h1R : (s24 : ℝ) ^ 2 ≤ (B_HI : ℝ) * (tNum : ℝ) := by
    have : (s24 : ℝ) * (s24 : ℝ) ≤ (B_HI : ℝ) * (tNum : ℝ) := by exact_mod_cast h1
    linarith
  have h2R : (B_HI : ℝ) * (tNum : ℝ) ≤ ((s24 : ℝ) + 1) ^ 2 := by
    have : (B_HI : ℝ) * (tNum : ℝ) + 1 ≤ ((s24 : ℝ) + 1) * ((s24 : ℝ) + 1) := by exact_mod_cast h2
    linarith
  have hsq_rhs : ((SHIFT28 : ℝ) * Real.sqrt ((tNum : ℝ) / 256)) ^ 2 = (B_HI : ℝ) * (tNum : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    unfold SHIFT28 B_HI; norm_num; ring
  have hrhs_nn : 0 ≤ (SHIFT28 : ℝ) * Real.sqrt ((tNum : ℝ) / 256) := by
    unfold SHIFT28; positivity
  have hs_nn : (0 : ℝ) ≤ (s24 : ℝ) := Nat.cast_nonneg s24
  rw [← hsq_rhs] at h1R h2R
  exact ⟨by nlinarith, by nlinarith⟩

theorem scaleDivLb_sound {wLo wUb shift denLo denHi : Nat} {W D V : ℝ} {val : SInt}
    (hden1 : 1 ≤ denLo)
    (hwLo : (wLo : ℝ) ≤ W) (hwUb : W ≤ (wUb : ℝ))
    (hdenLo : (denLo : ℝ) ≤ D) (hdenHi : D ≤ (denHi : ℝ))
    (hval : val.toReal / (B_LO : ℝ) ≤ V) :
    (scaleDivLb wLo wUb shift denLo denHi val).toReal ≤ (W * (shift : ℝ) / D) * V := by
  have hW_nn : 0 ≤ W := (Nat.cast_nonneg wLo).trans hwLo
  have hdenLo_pos : (0 : ℝ) < (denLo : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hD_pos : 0 < D := hdenLo_pos.trans_le hdenLo
  have hdenHi_pos : (0 : ℝ) < (denHi : ℝ) := hD_pos.trans_le hdenHi
  have hdenHi1 : 1 ≤ denHi := by
    have : 0 < denHi := by exact_mod_cast hdenHi_pos
    omega
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hBpos : 1 ≤ B_LO := by unfold B_LO; norm_num
  have hstep1 : (W * (shift : ℝ) / D) * (val.toReal / (B_LO : ℝ)) ≤ (W * (shift : ℝ) / D) * V :=
    mul_le_mul_of_nonneg_left hval (by positivity)
  refine le_trans ?_ hstep1
  rcases val with ⟨vneg, vmag⟩
  unfold scaleDivLb SInt.toReal
  cases vneg
  · simp only [Bool.false_eq_true, ↓reduceIte, nat_div_def, nat_mul_def]
    have ⟨hd0, _⟩ := nat_div_sub_le_one (wLo * vmag * shift) (B_LO * denHi)
      (Nat.mul_le_mul hBpos hdenHi1)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hd0
    have hnum_le : (wLo : ℝ) * (vmag : ℝ) * (shift : ℝ) ≤ W * (vmag : ℝ) * (shift : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwLo (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    have hden_le : (B_LO : ℝ) * D ≤ (B_LO : ℝ) * (denHi : ℝ) :=
      mul_le_mul_of_nonneg_left hdenHi hBLO_pos.le
    calc (((wLo * vmag * shift) / (B_LO * denHi) : Nat) : ℝ)
      _ ≤ ((wLo : ℝ) * (vmag : ℝ) * (shift : ℝ)) / ((B_LO : ℝ) * (denHi : ℝ)) := by
          linarith only [hd0]
      _ ≤ (W * (vmag : ℝ) * (shift : ℝ)) / ((B_LO : ℝ) * (denHi : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (W * (vmag : ℝ) * (shift : ℝ)) / ((B_LO : ℝ) * D) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      _ = (W * (shift : ℝ) / D) * ((vmag : ℝ) / (B_LO : ℝ)) := by ring
  · simp only [↓reduceIte, nat_mul_def]
    have hc := cdivNat_ge (wUb * vmag * shift) (b := B_LO * denLo) (Nat.mul_le_mul hBpos hden1)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hc
    have hnum_le : W * (vmag : ℝ) * (shift : ℝ) ≤ (wUb : ℝ) * (vmag : ℝ) * (shift : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwUb (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    have hden_le : (B_LO : ℝ) * (denLo : ℝ) ≤ (B_LO : ℝ) * D :=
      mul_le_mul_of_nonneg_left hdenLo hBLO_pos.le
    have hpos_ub :
        (W * (vmag : ℝ) * (shift : ℝ)) / ((B_LO : ℝ) * D) ≤
          (cdivNat (wUb * vmag * shift) (B_LO * denLo) : ℝ) := by
      calc (W * (vmag : ℝ) * (shift : ℝ)) / ((B_LO : ℝ) * D)
        _ ≤ ((wUb : ℝ) * (vmag : ℝ) * (shift : ℝ)) / ((B_LO : ℝ) * D) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ ≤ ((wUb : ℝ) * (vmag : ℝ) * (shift : ℝ)) / ((B_LO : ℝ) * (denLo : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        _ ≤ (cdivNat (wUb * vmag * shift) (B_LO * denLo) : ℝ) := hc
    have heq : (W * (shift : ℝ) / D) * (-(vmag : ℝ) / (B_LO : ℝ)) =
        -((W * (vmag : ℝ) * (shift : ℝ)) / ((B_LO : ℝ) * D)) := by ring
    rw [heq]; linarith only [hpos_ub]

/-- Real positive-coefficient Horner loop corresponding to `evalPosHornerLo` / `evalPosHornerHi`. -/
def posHornerReal (kind : Nat) (W : ℝ) : Nat → ℝ → ℝ
  | 0, acc => acc
  | j + 1, acc => posHornerReal kind W j (1 + (W / (posSeriesStepDen kind j : ℝ)) * acc)

lemma posSeriesStepDen_pos (kind j : Nat) : 1 ≤ posSeriesStepDen kind j := by
  rcases kind with _ | _ | k
  · dsimp only [posSeriesStepDen]; simp only [nat_add_def, nat_mul_def]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  · dsimp only [posSeriesStepDen]; simp only [nat_add_def, nat_mul_def]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  · rcases k with _ | _
    · dsimp only [posSeriesStepDen]; simp only [nat_add_def, nat_mul_def]
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
    · dsimp only [posSeriesStepDen]; simp only [nat_add_def, nat_mul_def]
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))

theorem evalPosHornerLo_le (kind wLo : Nat) {W : ℝ}
    (hw : (wLo : ℝ) ≤ (B_HI : ℝ) * W) :
    ∀ (k accLo : Nat) {accR : ℝ},
      (accLo : ℝ) ≤ (B_HI : ℝ) * accR →
      (evalPosHornerLo kind wLo k accLo : ℝ) ≤ (B_HI : ℝ) * posHornerReal kind W k accR
  | 0, accLo, _, hacc => by simpa [evalPosHornerLo, posHornerReal] using hacc
  | j + 1, accLo, accR, hacc => by
    have hW_nn : 0 ≤ W := by
      have hB : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
      have := (Nat.cast_nonneg wLo).trans hw; nlinarith
    have hacc_nn : 0 ≤ accR := by
      have hB : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
      have := (Nat.cast_nonneg accLo).trans hacc; nlinarith
    have hd1 : 1 ≤ posSeriesStepDen kind j := posSeriesStepDen_pos kind j
    have hB1 : 1 ≤ B_HI := by unfold B_HI; norm_num
    have hB_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
    have hd_pos : (0 : ℝ) < (posSeriesStepDen kind j : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    unfold evalPosHornerLo posHornerReal
    have hble0 : ∀ n : Nat, Nat.ble 0 n = true := fun n => Nat.ble_eq.mpr (Nat.zero_le n)
    simp only [hble0, ↓reduceIte, nat_add_def, nat_div_def, nat_mul_def]
    refine evalPosHornerLo_le kind wLo hw j _ ?_
    rw [Nat.cast_add]
    have ⟨hd0, _⟩ := nat_div_sub_le_one (wLo * accLo) (B_HI * posSeriesStepDen kind j)
      (Nat.mul_le_mul hB1 hd1)
    rw [Nat.cast_mul, Nat.cast_mul] at hd0
    have hmul : (wLo : ℝ) * (accLo : ℝ) ≤ ((B_HI : ℝ) * W) * ((B_HI : ℝ) * accR) :=
      mul_le_mul hw hacc (Nat.cast_nonneg _) (by positivity)
    have hdiv : (((wLo * accLo) / (B_HI * posSeriesStepDen kind j) : Nat) : ℝ) ≤
        (B_HI : ℝ) * ((W / (posSeriesStepDen kind j : ℝ)) * accR) := by
      calc (((wLo * accLo) / (B_HI * posSeriesStepDen kind j) : Nat) : ℝ)
        _ ≤ ((wLo : ℝ) * (accLo : ℝ)) / ((B_HI : ℝ) * (posSeriesStepDen kind j : ℝ)) := by
            linarith only [hd0]
        _ ≤ (((B_HI : ℝ) * W) * ((B_HI : ℝ) * accR)) /
              ((B_HI : ℝ) * (posSeriesStepDen kind j : ℝ)) :=
            div_le_div_of_nonneg_right hmul (by positivity)
        _ = (B_HI : ℝ) * ((W / (posSeriesStepDen kind j : ℝ)) * accR) := by
            field_simp [hB_pos.ne', hd_pos.ne']
    linarith

theorem le_evalPosHornerHi (kind wHi : Nat) {W : ℝ}
    (hW0 : 0 ≤ W) (hw : (B_HI : ℝ) * W ≤ (wHi : ℝ)) :
    ∀ (k accHi : Nat) {accR : ℝ},
      0 ≤ accR → (B_HI : ℝ) * accR ≤ (accHi : ℝ) →
      (B_HI : ℝ) * posHornerReal kind W k accR ≤ (evalPosHornerHi kind wHi k accHi : ℝ)
  | 0, accHi, _, _, hacc => by simpa [evalPosHornerHi, posHornerReal] using hacc
  | j + 1, accHi, accR, hacc0, hacc => by
    have hd1 : 1 ≤ posSeriesStepDen kind j := posSeriesStepDen_pos kind j
    have hB1 : 1 ≤ B_HI := by unfold B_HI; norm_num
    have hB_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
    have hd_pos : (0 : ℝ) < (posSeriesStepDen kind j : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    unfold evalPosHornerHi posHornerReal
    have hble0 : ∀ n : Nat, Nat.ble 0 n = true := fun n => Nat.ble_eq.mpr (Nat.zero_le n)
    simp only [hble0, ↓reduceIte, nat_add_def, nat_mul_def]
    refine le_evalPosHornerHi kind wHi hW0 hw j _ (by positivity) ?_
    rw [Nat.cast_add]
    have hc := cdivNat_ge (wHi * accHi) (b := B_HI * posSeriesStepDen kind j)
      (Nat.mul_le_mul hB1 hd1)
    rw [Nat.cast_mul, Nat.cast_mul] at hc
    have hmul : ((B_HI : ℝ) * W) * ((B_HI : ℝ) * accR) ≤ (wHi : ℝ) * (accHi : ℝ) :=
      mul_le_mul hw hacc (by positivity) (Nat.cast_nonneg _)
    have hdiv : (B_HI : ℝ) * ((W / (posSeriesStepDen kind j : ℝ)) * accR) ≤
        (cdivNat (wHi * accHi) (B_HI * posSeriesStepDen kind j) : ℝ) := by
      calc (B_HI : ℝ) * ((W / (posSeriesStepDen kind j : ℝ)) * accR)
        _ = (((B_HI : ℝ) * W) * ((B_HI : ℝ) * accR)) /
              ((B_HI : ℝ) * (posSeriesStepDen kind j : ℝ)) := by
            field_simp [hB_pos.ne', hd_pos.ne']
        _ ≤ ((wHi : ℝ) * (accHi : ℝ)) / ((B_HI : ℝ) * (posSeriesStepDen kind j : ℝ)) :=
            div_le_div_of_nonneg_right hmul (by positivity)
        _ ≤ (cdivNat (wHi * accHi) (B_HI * posSeriesStepDen kind j) : ℝ) := hc
    linarith

lemma posHornerReal_nonneg (kind : Nat) {W : ℝ} (hW : 0 ≤ W) :
    ∀ (k : Nat) {acc : ℝ}, 0 ≤ acc → 0 ≤ posHornerReal kind W k acc
  | 0, _, hacc => hacc
  | j + 1, _, hacc => by
    have hd1 : 1 ≤ posSeriesStepDen kind j := posSeriesStepDen_pos kind j
    have hd_pos : (0 : ℝ) < (posSeriesStepDen kind j : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    exact posHornerReal_nonneg kind hW j (by positivity)

theorem posHornerReal_omega4_eq (x : ℝ) :
    let z := x ^ 2 / 4
    posHornerReal 0 (z ^ 2) 14 1 - z * posHornerReal 1 (z ^ 2) 14 1 / 2 =
      omega4Series 30 x := by
  intro z
  unfold omega4Series
  change posHornerReal 0 (z ^ 2) 14 1 - z * posHornerReal 1 (z ^ 2) 14 1 / 2 =
    ∑ m ∈ Finset.range 30, (-1 : ℝ) ^ m * z ^ m / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ))
  simp only [posHornerReal, posSeriesStepDen, nat_add_def, nat_mul_def,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num
  ring

theorem posHornerReal_besselJ0_eq (x : ℝ) :
    let z := x ^ 2 / 4
    posHornerReal 2 (z ^ 2) 14 1 - z * posHornerReal 3 (z ^ 2) 14 1 =
      besselJ0Series 30 x := by
  intro z
  unfold besselJ0Series
  change posHornerReal 2 (z ^ 2) 14 1 - z * posHornerReal 3 (z ^ 2) 14 1 =
    ∑ m ∈ Finset.range 30, (-1 : ℝ) ^ m * z ^ m / ((m.factorial : ℝ) ^ 2)
  simp only [posHornerReal, posSeriesStepDen, nat_add_def, nat_mul_def,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num
  ring

private lemma rem30_omega4_bound {x : ℝ} (hx : |x| ≤ 16) :
    (B_HI : ℝ) * |omega4 x - omega4Series 30 x| ≤ (REM30_OM : ℝ) := by
  have hz_le : x ^ 2 / 4 ≤ 64 := by
    have : x ^ 2 ≤ 256 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    linarith
  have hz_nn : 0 ≤ x ^ 2 / 4 := by positivity
  have hrem := abs_omega4_sub_series_le 30 x
  have hpow : (x ^ 2 / 4) ^ 30 ≤ (64 : ℝ) ^ 30 := pow_le_pow_left₀ hz_nn hz_le 30
  have hB : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hf_pos : (0 : ℝ) < ((Nat.factorial 30 : ℝ) * (Nat.factorial 31 : ℝ)) := by positivity
  calc (B_HI : ℝ) * |omega4 x - omega4Series 30 x|
    _ ≤ (B_HI : ℝ) * ((64 : ℝ) ^ 30 / ((Nat.factorial 30 : ℝ) * (Nat.factorial 31 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hrem.trans (div_le_div_of_nonneg_right hpow hf_pos.le)) hB.le
    _ ≤ (REM30_OM : ℝ) := by unfold B_HI REM30_OM; norm_num [Nat.factorial]

private lemma rem30_besselJ0_bound {x : ℝ} (hx : |x| ≤ 16) :
    (B_HI : ℝ) * |besselJ 0 x - besselJ0Series 30 x| ≤ (REM30_J0 : ℝ) := by
  have hz_le : x ^ 2 / 4 ≤ 64 := by
    have : x ^ 2 ≤ 256 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    linarith
  have hz_nn : 0 ≤ x ^ 2 / 4 := by positivity
  have hrem := abs_besselJ_zero_sub_series_le 30 x
  have hpow : (x ^ 2 / 4) ^ 30 ≤ (64 : ℝ) ^ 30 := pow_le_pow_left₀ hz_nn hz_le 30
  have hB : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hf_pos : (0 : ℝ) < ((Nat.factorial 30 : ℝ) ^ 2) := by positivity
  calc (B_HI : ℝ) * |besselJ 0 x - besselJ0Series 30 x|
    _ ≤ (B_HI : ℝ) * ((64 : ℝ) ^ 30 / ((Nat.factorial 30 : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hrem.trans (div_le_div_of_nonneg_right hpow hf_pos.le)) hB.le
    _ ≤ (REM30_J0 : ℝ) := by unfold B_HI REM30_J0; norm_num [Nat.factorial]

private lemma wLo_wHi_bounds {zLo : Nat} {z : ℝ}
    (hz_lo : (zLo : ℝ) ≤ (B_HI : ℝ) * z) (hz_hi : (B_HI : ℝ) * z ≤ (zLo : ℝ) + 1) :
    0 ≤ z ∧ 0 ≤ z ^ 2 ∧
    ((zLo * zLo) / B_HI : Nat) ≤ (B_HI : ℝ) * z ^ 2 ∧
    (B_HI : ℝ) * z ^ 2 ≤ (cdivNat ((zLo + 1) * (zLo + 1)) B_HI : ℝ) := by
  have hB1 : 1 ≤ B_HI := by unfold B_HI; norm_num
  have hB_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hz0 : 0 ≤ z := by have := (Nat.cast_nonneg zLo).trans hz_lo; nlinarith
  refine ⟨hz0, sq_nonneg z, ?_, ?_⟩
  · have ⟨hd0, _⟩ := nat_div_sub_le_one (zLo * zLo) B_HI hB1
    rw [Nat.cast_mul] at hd0
    have hsq : (zLo : ℝ) * (zLo : ℝ) ≤ ((B_HI : ℝ) * z) * ((B_HI : ℝ) * z) :=
      mul_le_mul hz_lo hz_lo (Nat.cast_nonneg _) (by positivity)
    calc (((zLo * zLo) / B_HI : Nat) : ℝ)
      _ ≤ ((zLo : ℝ) * (zLo : ℝ)) / (B_HI : ℝ) := by linarith only [hd0]
      _ ≤ (((B_HI : ℝ) * z) * ((B_HI : ℝ) * z)) / (B_HI : ℝ) :=
          div_le_div_of_nonneg_right hsq hB_pos.le
      _ = (B_HI : ℝ) * z ^ 2 := by field_simp [hB_pos.ne']
  · have hc := cdivNat_ge ((zLo + 1) * (zLo + 1)) (b := B_HI) hB1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc
    have hsq : ((B_HI : ℝ) * z) * ((B_HI : ℝ) * z) ≤ ((zLo : ℝ) + 1) * ((zLo : ℝ) + 1) :=
      mul_le_mul hz_hi hz_hi (by positivity) (by positivity)
    calc (B_HI : ℝ) * z ^ 2
      _ = (((B_HI : ℝ) * z) * ((B_HI : ℝ) * z)) / (B_HI : ℝ) := by field_simp [hB_pos.ne']
      _ ≤ (((zLo : ℝ) + 1) * ((zLo : ℝ) + 1)) / (B_HI : ℝ) :=
          div_le_div_of_nonneg_right hsq hB_pos.le
      _ ≤ (cdivNat ((zLo + 1) * (zLo + 1)) B_HI : ℝ) := hc

theorem evalOmega4SmallLo_sound {zLo : Nat} {x : ℝ} (hx : |x| ≤ 16)
    (hz_lo : (zLo : ℝ) ≤ (B_HI : ℝ) * (x ^ 2 / 4))
    (hz_hi : (B_HI : ℝ) * (x ^ 2 / 4) ≤ (zLo : ℝ) + 1) :
    (evalOmega4SmallLo zLo).toReal ≤ (B_HI : ℝ) * omega4 x := by
  let z := x ^ 2 / 4
  rcases wLo_wHi_bounds (z := z) hz_lo hz_hi with ⟨hz0, hz2_nn, hwLo, hwHi⟩
  unfold evalOmega4SmallLo
  simp only [nat_add_def, nat_div_def, nat_mul_def, sDiffNat_toReal, Nat.cast_add]
  have heLo := evalPosHornerLo_le 0 ((zLo * zLo) / B_HI) hwLo 14 B_HI (accR := 1) (by simp)
  have ho2Hi := le_evalPosHornerHi 1 (cdivNat ((zLo + 1) * (zLo + 1)) B_HI) hz2_nn hwHi
    14 B_HI (accR := 1) zero_le_one (by simp)
  have ho2_nn : 0 ≤ posHornerReal 1 (z ^ 2) 14 1 := posHornerReal_nonneg 1 hz2_nn 14 zero_le_one
  have h2B1 : 1 ≤ TWO_B_HI := by unfold TWO_B_HI; norm_num
  have h2B_eq : (TWO_B_HI : ℝ) = 2 * (B_HI : ℝ) := by unfold TWO_B_HI B_HI; norm_num
  have hB_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hodd : (B_HI : ℝ) * (z * posHornerReal 1 (z ^ 2) 14 1 / 2) ≤
      (cdivNat ((zLo + 1) * evalPosHornerHi 1 (cdivNat ((zLo + 1) * (zLo + 1)) B_HI) 14 B_HI)
        TWO_B_HI : ℝ) := by
    have hc := cdivNat_ge
      ((zLo + 1) * evalPosHornerHi 1 (cdivNat ((zLo + 1) * (zLo + 1)) B_HI) 14 B_HI)
      (b := TWO_B_HI) h2B1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, h2B_eq] at hc
    have hmul : ((B_HI : ℝ) * z) * ((B_HI : ℝ) * posHornerReal 1 (z ^ 2) 14 1) ≤
        ((zLo : ℝ) + 1) *
          (evalPosHornerHi 1 (cdivNat ((zLo + 1) * (zLo + 1)) B_HI) 14 B_HI : ℝ) :=
      mul_le_mul hz_hi ho2Hi (by positivity) (by positivity)
    calc (B_HI : ℝ) * (z * posHornerReal 1 (z ^ 2) 14 1 / 2)
      _ = (((B_HI : ℝ) * z) * ((B_HI : ℝ) * posHornerReal 1 (z ^ 2) 14 1)) / (2 * (B_HI : ℝ)) := by
          field_simp [hB_pos.ne']
      _ ≤ (((zLo : ℝ) + 1) *
            (evalPosHornerHi 1 (cdivNat ((zLo + 1) * (zLo + 1)) B_HI) 14 B_HI : ℝ)) /
            (2 * (B_HI : ℝ)) := div_le_div_of_nonneg_right hmul (by positivity)
      _ ≤ _ := hc
  have hser : posHornerReal 0 (z ^ 2) 14 1 - z * posHornerReal 1 (z ^ 2) 14 1 / 2 =
      omega4Series 30 x := posHornerReal_omega4_eq x
  have hrem : -((REM30_OM : ℝ)) ≤ (B_HI : ℝ) * omega4 x - (B_HI : ℝ) * omega4Series 30 x :=
    (abs_le.mp (by rw [← mul_sub, abs_mul, abs_of_pos hB_pos]; exact rem30_omega4_bound hx)).1
  have hser_mul : (B_HI : ℝ) * omega4Series 30 x =
      (B_HI : ℝ) * posHornerReal 0 (z ^ 2) 14 1 -
        (B_HI : ℝ) * (z * posHornerReal 1 (z ^ 2) 14 1 / 2) := by rw [← hser]; ring
  linarith

theorem evalOmega4SmallHi_sound {zLo : Nat} {x : ℝ} (hx : |x| ≤ 16)
    (hz_lo : (zLo : ℝ) ≤ (B_HI : ℝ) * (x ^ 2 / 4))
    (hz_hi : (B_HI : ℝ) * (x ^ 2 / 4) ≤ (zLo : ℝ) + 1) :
    (B_HI : ℝ) * omega4 x ≤ (evalOmega4SmallHi zLo).toReal := by
  let z := x ^ 2 / 4
  rcases wLo_wHi_bounds (z := z) hz_lo hz_hi with ⟨_, hz2_nn, hwLo, hwHi⟩
  unfold evalOmega4SmallHi
  simp only [nat_add_def, nat_div_def, nat_mul_def, sDiffNat_toReal, Nat.cast_add]
  have heHi := le_evalPosHornerHi 0 (cdivNat ((zLo + 1) * (zLo + 1)) B_HI) hz2_nn hwHi
    14 B_HI (accR := 1) zero_le_one (by simp)
  have ho2Lo := evalPosHornerLo_le 1 ((zLo * zLo) / B_HI) hwLo 14 B_HI (accR := 1) (by simp)
  have h2B1 : 1 ≤ TWO_B_HI := by unfold TWO_B_HI; norm_num
  have h2B_eq : (TWO_B_HI : ℝ) = 2 * (B_HI : ℝ) := by unfold TWO_B_HI B_HI; norm_num
  have hB_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hodd :
      (((zLo * evalPosHornerLo 1 ((zLo * zLo) / B_HI) 14 B_HI) / TWO_B_HI : Nat) : ℝ) ≤
        (B_HI : ℝ) * (z * posHornerReal 1 (z ^ 2) 14 1 / 2) := by
    have ⟨hd0, _⟩ := nat_div_sub_le_one
      (zLo * evalPosHornerLo 1 ((zLo * zLo) / B_HI) 14 B_HI) TWO_B_HI h2B1
    rw [Nat.cast_mul, h2B_eq] at hd0
    have hmul : (zLo : ℝ) * (evalPosHornerLo 1 ((zLo * zLo) / B_HI) 14 B_HI : ℝ) ≤
        ((B_HI : ℝ) * z) * ((B_HI : ℝ) * posHornerReal 1 (z ^ 2) 14 1) :=
      mul_le_mul hz_lo ho2Lo (Nat.cast_nonneg _) (by positivity)
    calc (((zLo * evalPosHornerLo 1 ((zLo * zLo) / B_HI) 14 B_HI) / TWO_B_HI : Nat) : ℝ)
      _ ≤ ((zLo : ℝ) * (evalPosHornerLo 1 ((zLo * zLo) / B_HI) 14 B_HI : ℝ)) /
            (2 * (B_HI : ℝ)) := by linarith only [hd0]
      _ ≤ (((B_HI : ℝ) * z) * ((B_HI : ℝ) * posHornerReal 1 (z ^ 2) 14 1)) /
            (2 * (B_HI : ℝ)) := div_le_div_of_nonneg_right hmul (by positivity)
      _ = (B_HI : ℝ) * (z * posHornerReal 1 (z ^ 2) 14 1 / 2) := by
          field_simp [hB_pos.ne']
  have hser : posHornerReal 0 (z ^ 2) 14 1 - z * posHornerReal 1 (z ^ 2) 14 1 / 2 =
      omega4Series 30 x := posHornerReal_omega4_eq x
  have hrem : (B_HI : ℝ) * omega4 x - (B_HI : ℝ) * omega4Series 30 x ≤ (REM30_OM : ℝ) :=
    (abs_le.mp (by rw [← mul_sub, abs_mul, abs_of_pos hB_pos]; exact rem30_omega4_bound hx)).2
  have hser_mul : (B_HI : ℝ) * omega4Series 30 x =
      (B_HI : ℝ) * posHornerReal 0 (z ^ 2) 14 1 -
        (B_HI : ℝ) * (z * posHornerReal 1 (z ^ 2) 14 1 / 2) := by rw [← hser]; ring
  linarith

theorem evalJ0SmallLo_sound {zLo : Nat} {x : ℝ} (hx : |x| ≤ 16)
    (hz_lo : (zLo : ℝ) ≤ (B_HI : ℝ) * (x ^ 2 / 4))
    (hz_hi : (B_HI : ℝ) * (x ^ 2 / 4) ≤ (zLo : ℝ) + 1) :
    (evalJ0SmallLo zLo).toReal ≤ (B_HI : ℝ) * besselJ 0 x := by
  let z := x ^ 2 / 4
  rcases wLo_wHi_bounds (z := z) hz_lo hz_hi with ⟨_, hz2_nn, hwLo, hwHi⟩
  unfold evalJ0SmallLo
  simp only [nat_add_def, nat_div_def, nat_mul_def, sDiffNat_toReal, Nat.cast_add]
  have heLo := evalPosHornerLo_le 2 ((zLo * zLo) / B_HI) hwLo 14 B_HI (accR := 1) (by simp)
  have hoHi := le_evalPosHornerHi 3 (cdivNat ((zLo + 1) * (zLo + 1)) B_HI) hz2_nn hwHi
    14 B_HI (accR := 1) zero_le_one (by simp)
  have ho_nn : 0 ≤ posHornerReal 3 (z ^ 2) 14 1 := posHornerReal_nonneg 3 hz2_nn 14 zero_le_one
  have hB1 : 1 ≤ B_HI := by unfold B_HI; norm_num
  have hB_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
  have hodd : (B_HI : ℝ) * (z * posHornerReal 3 (z ^ 2) 14 1) ≤
      (cdivNat ((zLo + 1) * evalPosHornerHi 3 (cdivNat ((zLo + 1) * (zLo + 1)) B_HI) 14 B_HI)
        B_HI : ℝ) := by
    have hc := cdivNat_ge
      ((zLo + 1) * evalPosHornerHi 3 (cdivNat ((zLo + 1) * (zLo + 1)) B_HI) 14 B_HI)
      (b := B_HI) hB1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc
    have hmul : ((B_HI : ℝ) * z) * ((B_HI : ℝ) * posHornerReal 3 (z ^ 2) 14 1) ≤
        ((zLo : ℝ) + 1) *
          (evalPosHornerHi 3 (cdivNat ((zLo + 1) * (zLo + 1)) B_HI) 14 B_HI : ℝ) :=
      mul_le_mul hz_hi hoHi (by positivity) (by positivity)
    calc (B_HI : ℝ) * (z * posHornerReal 3 (z ^ 2) 14 1)
      _ = (((B_HI : ℝ) * z) * ((B_HI : ℝ) * posHornerReal 3 (z ^ 2) 14 1)) / (B_HI : ℝ) := by
          field_simp [hB_pos.ne']
      _ ≤ (((zLo : ℝ) + 1) *
            (evalPosHornerHi 3 (cdivNat ((zLo + 1) * (zLo + 1)) B_HI) 14 B_HI : ℝ)) /
            (B_HI : ℝ) := div_le_div_of_nonneg_right hmul hB_pos.le
      _ ≤ _ := hc
  have hser : posHornerReal 2 (z ^ 2) 14 1 - z * posHornerReal 3 (z ^ 2) 14 1 =
      besselJ0Series 30 x := posHornerReal_besselJ0_eq x
  have hrem : -((REM30_J0 : ℝ)) ≤ (B_HI : ℝ) * besselJ 0 x - (B_HI : ℝ) * besselJ0Series 30 x :=
    (abs_le.mp (by rw [← mul_sub, abs_mul, abs_of_pos hB_pos]; exact rem30_besselJ0_bound hx)).1
  have hser_mul : (B_HI : ℝ) * besselJ0Series 30 x =
      (B_HI : ℝ) * posHornerReal 2 (z ^ 2) 14 1 -
        (B_HI : ℝ) * (z * posHornerReal 3 (z ^ 2) 14 1) := by rw [← hser]; ring
  linarith

/-! ## Section 3: Fast Point-Hankel `M = 3` WKB Evaluator Soundness (`x ≥ 16`) -/

private lemma inv_u_err_bound {xLo40 : Nat} {x : ℝ}
    (hx16 : 16 ≤ x) (hxMin : MIN_XLO40 ≤ xLo40)
    (hxLo : (xLo40 : ℝ) ≤ (1099511627776 : ℝ) * x)
    (hxDiff : (1099511627776 : ℝ) * x - (xLo40 : ℝ) ≤ 4097) :
    let u := B_LO_SHIFT40 / xLo40
    u ≤ B_LO ∧ |(u : ℝ) - (B_LO : ℝ) / x| ≤ 1 := by
  intro u
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx16
  have hxLo_pos_nat : 1 ≤ xLo40 := le_trans (by unfold MIN_XLO40; norm_num) hxMin
  have hxLo_pos : (0 : ℝ) < (xLo40 : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hu_le : u ≤ B_LO := by
    dsimp only [u]
    have hmul : B_LO_SHIFT40 ≤ B_LO * xLo40 :=
      le_trans (by unfold B_LO_SHIFT40 B_LO MIN_XLO40; norm_num) (Nat.mul_le_mul_left B_LO hxMin)
    have hdiv := Nat.div_le_div_right hmul (c := xLo40)
    rwa [Nat.mul_div_cancel _ hxLo_pos_nat] at hdiv
  refine ⟨hu_le, ?_⟩
  have ⟨hd0, hd1⟩ := nat_div_sub_le_one B_LO_SHIFT40 xLo40 hxLo_pos_nat
  have hshift_eq : (B_LO_SHIFT40 : ℝ) = (B_LO : ℝ) * 1099511627776 := by
    unfold B_LO_SHIFT40 B_LO; norm_num
  have htrue_le : (B_LO : ℝ) / x ≤ (B_LO_SHIFT40 : ℝ) / (xLo40 : ℝ) := by
    rw [hshift_eq]
    have : (B_LO : ℝ) / x = ((B_LO : ℝ) * 1099511627776) / (1099511627776 * x) := by
      field_simp [hx_pos.ne']
    rw [this]
    exact div_le_div_of_nonneg_left (by unfold B_LO; positivity) hxLo_pos hxLo
  have hgap : (B_LO_SHIFT40 : ℝ) / (xLo40 : ℝ) - (B_LO : ℝ) / x ≤ 1 := by
    have h1 : (B_LO_SHIFT40 : ℝ) / (xLo40 : ℝ) - (B_LO : ℝ) / x =
        (B_LO : ℝ) * (1099511627776 * x - (xLo40 : ℝ)) / ((xLo40 : ℝ) * x) := by
      rw [hshift_eq]; field_simp [hxLo_pos.ne', hx_pos.ne']
    rw [h1, div_le_one (mul_pos hxLo_pos hx_pos)]
    have hxMinR : (16492674416640 : ℝ) ≤ (xLo40 : ℝ) := by
      unfold MIN_XLO40 at hxMin; exact_mod_cast hxMin
    have hBLO_val : (B_LO : ℝ) = 2147483648 := by unfold B_LO; norm_num
    rw [hBLO_val]
    nlinarith
  dsimp only [u]
  rw [abs_le]; constructor <;> linarith only [hd0, hd1, htrue_le, hgap]

private lemma nat_mul_div_blo_err {A B : Nat} {α β eA eB : ℝ}
    (hA : A ≤ B_LO) (hB : B ≤ B_LO) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (heA : |(A : ℝ) - (B_LO : ℝ) * α| ≤ eA)
    (heB : |(B : ℝ) - (B_LO : ℝ) * β| ≤ eB) :
    (A * B) / B_LO ≤ B_LO ∧
    |(((A * B) / B_LO : Nat) : ℝ) - (B_LO : ℝ) * (α * β)| ≤ 1 + eA + eB := by
  have hBpos : 0 < B_LO := by unfold B_LO; norm_num
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by exact_mod_cast hBpos
  have hle : (A * B) / B_LO ≤ B_LO := by
    have hdiv := Nat.div_le_div_right (Nat.mul_le_mul hA hB) (c := B_LO)
    rwa [Nat.mul_div_cancel B_LO hBpos] at hdiv
  refine ⟨hle, ?_⟩
  have ⟨hd0, hd1⟩ := nat_div_sub_le_one (A * B) B_LO hBpos
  rw [Nat.cast_mul] at hd0 hd1
  have hdiv_err : |(((A * B) / B_LO : Nat) : ℝ) - ((A : ℝ) * (B : ℝ)) / (B_LO : ℝ)| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith only [hd0, hd1], by linarith only [hd0, hd1]⟩
  have hA_div : (A : ℝ) / (B_LO : ℝ) ≤ 1 := by
    rw [div_le_one hBLO_pos]; exact_mod_cast hA
  have hA_div_nn : 0 ≤ (A : ℝ) / (B_LO : ℝ) := div_nonneg (Nat.cast_nonneg _) hBLO_pos.le
  have hsplit : (((A * B) / B_LO : Nat) : ℝ) - (B_LO : ℝ) * (α * β) =
      ((((A * B) / B_LO : Nat) : ℝ) - ((A : ℝ) * (B : ℝ)) / (B_LO : ℝ)) +
      (((A : ℝ) / (B_LO : ℝ)) * ((B : ℝ) - (B_LO : ℝ) * β) +
        β * ((A : ℝ) - (B_LO : ℝ) * α)) := by
    field_simp [hBLO_pos.ne']; ring
  rw [hsplit]
  have heA_nn : 0 ≤ eA := (abs_nonneg _).trans heA
  have heB_nn : 0 ≤ eB := (abs_nonneg _).trans heB
  calc |((((A * B) / B_LO : Nat) : ℝ) - ((A : ℝ) * (B : ℝ)) / (B_LO : ℝ)) +
          (((A : ℝ) / (B_LO : ℝ)) * ((B : ℝ) - (B_LO : ℝ) * β) +
            β * ((A : ℝ) - (B_LO : ℝ) * α))|
    _ ≤ |(((A * B) / B_LO : Nat) : ℝ) - ((A : ℝ) * (B : ℝ)) / (B_LO : ℝ)| +
          (|((A : ℝ) / (B_LO : ℝ)) * ((B : ℝ) - (B_LO : ℝ) * β)| +
            |β * ((A : ℝ) - (B_LO : ℝ) * α)|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ = |(((A * B) / B_LO : Nat) : ℝ) - ((A : ℝ) * (B : ℝ)) / (B_LO : ℝ)| +
          (((A : ℝ) / (B_LO : ℝ)) * |(B : ℝ) - (B_LO : ℝ) * β| +
            β * |(A : ℝ) - (B_LO : ℝ) * α|) := by
        rw [abs_mul, abs_of_nonneg hA_div_nn, abs_mul, abs_of_nonneg hβ0]
    _ ≤ 1 + (1 * eB + 1 * eA) :=
        add_le_add hdiv_err
          (add_le_add (mul_le_mul hA_div heB (abs_nonneg _) zero_le_one)
            (mul_le_mul hβ1 heA (abs_nonneg _) zero_le_one))
    _ = 1 + eA + eB := by ring

private lemma nat_scale_div_err {c d u : Nat} {α eu : ℝ} (hd : 1 ≤ d)
    (hu : |(u : ℝ) - (B_LO : ℝ) * α| ≤ eu) :
    |(((c * u) / d : Nat) : ℝ) - (B_LO : ℝ) * ((c : ℝ) / (d : ℝ) * α)| ≤
      1 + (c : ℝ) * eu / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have ⟨h0, h1⟩ := nat_div_sub_le_one (c * u) d hd
  rw [Nat.cast_mul] at h0 h1
  have hdiv : |(((c * u) / d : Nat) : ℝ) - ((c : ℝ) * (u : ℝ)) / (d : ℝ)| ≤ 1 := by
    rw [abs_le]; exact ⟨by linarith only [h0, h1], by linarith only [h0, h1]⟩
  have hsplit : (((c * u) / d : Nat) : ℝ) - (B_LO : ℝ) * ((c : ℝ) / (d : ℝ) * α) =
      ((((c * u) / d : Nat) : ℝ) - ((c : ℝ) * (u : ℝ)) / (d : ℝ)) +
      ((c : ℝ) * ((u : ℝ) - (B_LO : ℝ) * α)) / (d : ℝ) := by
    field_simp [hd_pos.ne']; ring
  rw [hsplit]
  calc |((((c * u) / d : Nat) : ℝ) - ((c : ℝ) * (u : ℝ)) / (d : ℝ)) +
          ((c : ℝ) * ((u : ℝ) - (B_LO : ℝ) * α)) / (d : ℝ)|
    _ ≤ |(((c * u) / d : Nat) : ℝ) - ((c : ℝ) * (u : ℝ)) / (d : ℝ)| +
          |((c : ℝ) * ((u : ℝ) - (B_LO : ℝ) * α)) / (d : ℝ)| := abs_add_le _ _
    _ ≤ 1 + (c : ℝ) * eu / (d : ℝ) := by
        refine add_le_add hdiv ?_
        rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg c), abs_of_pos hd_pos]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg c)) hd_pos.le

private lemma sint_bilinear_blo_err {a scVal : SInt} {coeffVal trigVal eCoeff : ℝ}
    (hscMag : scVal.mag ≤ B_LO)
    (hscErr : |scVal.toReal - (B_LO : ℝ) * trigVal| ≤ 5)
    (haErr : |a.toReal - (B_LO : ℝ) * coeffVal| ≤ eCoeff)
    (hcoeff : |coeffVal| ≤ 2) :
    (B_LO : ℝ) * (coeffVal * trigVal) - (eCoeff + 11) ≤
      (sCeilDiv (sMul a scVal) B_LO).toReal ∧
    (sFloorDiv (sMul a scVal) B_LO).toReal ≤
      (B_LO : ℝ) * (coeffVal * trigVal) + (eCoeff + 11) := by
  have hB1 : 1 ≤ B_LO := by unfold B_LO; norm_num
  have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by unfold B_LO; positivity
  have hsc_div : |scVal.toReal / (B_LO : ℝ)| ≤ 1 := by
    rw [abs_div, abs_sInt_toReal, abs_of_pos hBLO_pos, div_le_one hBLO_pos]
    exact_mod_cast hscMag
  have hcore : |(sMul a scVal).toReal / (B_LO : ℝ) - (B_LO : ℝ) * (coeffVal * trigVal)| ≤
      eCoeff + 10 := by
    rw [sMul_toReal]
    have hsplit : (a.toReal * scVal.toReal) / (B_LO : ℝ) - (B_LO : ℝ) * (coeffVal * trigVal) =
        (a.toReal - (B_LO : ℝ) * coeffVal) * (scVal.toReal / (B_LO : ℝ)) +
        coeffVal * (scVal.toReal - (B_LO : ℝ) * trigVal) := by
      field_simp [hBLO_pos.ne']; ring
    rw [hsplit]
    calc |(a.toReal - (B_LO : ℝ) * coeffVal) * (scVal.toReal / (B_LO : ℝ)) +
            coeffVal * (scVal.toReal - (B_LO : ℝ) * trigVal)|
      _ ≤ |(a.toReal - (B_LO : ℝ) * coeffVal) * (scVal.toReal / (B_LO : ℝ))| +
            |coeffVal * (scVal.toReal - (B_LO : ℝ) * trigVal)| := abs_add_le _ _
      _ = |a.toReal - (B_LO : ℝ) * coeffVal| * |scVal.toReal / (B_LO : ℝ)| +
            |coeffVal| * |scVal.toReal - (B_LO : ℝ) * trigVal| := by rw [abs_mul, abs_mul]
      _ ≤ eCoeff * 1 + 2 * 5 :=
          add_le_add (mul_le_mul haErr hsc_div (abs_nonneg _) ((abs_nonneg _).trans haErr))
            (mul_le_mul hcoeff hscErr (abs_nonneg _) (by norm_num))
      _ = eCoeff + 10 := by ring
  have hcl := (sCeilDiv_bounds (sMul a scVal) hB1).1
  have hfl := (sFloorDiv_bounds (sMul a scVal) hB1).1
  have hc := abs_le.mp hcore
  exact ⟨by linarith, by linarith⟩

private lemma hankelP1_Q1_P2_Q2_coarse_bounds {x : ℝ} (hx : 16 ≤ x) :
    |-hankelP1 x + hankelQ1 x| ≤ 2 ∧ |hankelP1 x + hankelQ1 x| ≤ 2 ∧
    |-hankelP2 x - hankelQ2 x| ≤ 2 ∧ |-hankelP2 x + hankelQ2 x| ≤ 2 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have h1 : 0 ≤ 1 / x ∧ 1 / x ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) hx_pos.le⟩
  have hk_le : ∀ k : Nat, 1 / x ^ k ≤ 1 := fun k => by
    rw [one_div, ← inv_pow]; exact pow_le_one₀ (by positivity) (by simpa using h1.2)
  have hk_nn : ∀ k : Nat, (0 : ℝ) ≤ 1 / x ^ k := fun k => by positivity
  have hp1 : |hankelP1 x| ≤ 5 / 4 := by
    unfold hankelP1
    have e2 : 15 / (128 * x ^ 2) = (15 / 128) * (1 / x ^ 2) := by ring
    have e4 : 4725 / (32768 * x ^ 4) = (4725 / 32768) * (1 / x ^ 4) := by ring
    rw [e2, e4, abs_le]
    have b2 := hk_le 2; have n2 := hk_nn 2
    have b4 := hk_le 4; have n4 := hk_nn 4
    constructor <;> linarith
  have hq1 : |hankelQ1 x| ≤ 3 / 4 := by
    unfold hankelQ1
    have e1 : 3 / (8 * x) = (3 / 8) * (1 / x ^ 1) := by ring
    have e3 : 105 / (1024 * x ^ 3) = (105 / 1024) * (1 / x ^ 3) := by ring
    have e5 : 72765 / (262144 * x ^ 5) = (72765 / 262144) * (1 / x ^ 5) := by ring
    rw [e1, e3, e5, abs_le]
    have b1 := hk_le 1; have n1 := hk_nn 1
    have b3 := hk_le 3; have n3 := hk_nn 3
    have b5 := hk_le 5; have n5 := hk_nn 5
    constructor <;> linarith
  have hp2 : |hankelP2 x| ≤ 11 / 8 := by
    unfold hankelP2
    have e2 : 105 / (128 * x ^ 2) = (105 / 128) * (1 / x ^ 2) := by ring
    have e4 : 10395 / (32768 * x ^ 4) = (10395 / 32768) * (1 / x ^ 4) := by ring
    rw [e2, e4, abs_le]
    have b2 := hk_le 2; have n2 := hk_nn 2
    have b4 := hk_le 4; have n4 := hk_nn 4
    constructor <;> linarith
  have hq2 : |hankelQ2 x| ≤ 5 / 8 := by
    unfold hankelQ2
    have h16 : 1 / x ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hx
    have e1 : 15 / (8 * x) = (15 / 8) * (1 / x) := by ring
    have e3 : 315 / (1024 * x ^ 3) = (315 / 1024) * (1 / x ^ 3) := by ring
    have e5 : 135135 / (262144 * x ^ 5) = (135135 / 262144) * (1 / x ^ 5) := by ring
    rw [e1, e3, e5, abs_le]
    have n1 := h1.1
    have b3 := hk_le 3; have n3 := hk_nn 3
    have b5 := hk_le 5; have n5 := hk_nn 5
    constructor <;> linarith
  have p1a := abs_le.mp hp1; have q1a := abs_le.mp hq1
  have p2a := abs_le.mp hp2; have q2a := abs_le.mp hq2
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma hankel_poly_fixedpoint_err {xLo40 : Nat} {x : ℝ}
    (hx16 : 16 ≤ x) (hxMin : MIN_XLO40 ≤ xLo40)
    (hxLo : (xLo40 : ℝ) ≤ (1099511627776 : ℝ) * x)
    (hxDiff : (1099511627776 : ℝ) * x - (xLo40 : ℝ) ≤ 4097) :
    |(evalHankelP1Q1 xLo40).1.toReal - (B_LO : ℝ) * hankelP1 x| ≤ 4 ∧
    |(evalHankelP1Q1 xLo40).2.toReal - (B_LO : ℝ) * hankelQ1 x| ≤ 7 ∧
    |(evalHankelP2Q2 xLo40).1.toReal - (B_LO : ℝ) * hankelP2 x| ≤ 7 ∧
    |(evalHankelP2Q2 xLo40).2.toReal - (B_LO : ℝ) * hankelQ2 x| ≤ 12 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx16
  have hx1_0 : 0 ≤ 1 / x := by positivity
  have hx1_1 : 1 / x ≤ 1 := div_le_one_of_le₀ (by linarith) hx_pos.le
  have hpow_le : ∀ k : Nat, 1 / x ^ k ≤ 1 := fun k => by
    rw [one_div, ← inv_pow]; exact pow_le_one₀ (by positivity) (by simpa using hx1_1)
  have ⟨hu_le, hu_err⟩ := inv_u_err_bound hx16 hxMin hxLo hxDiff
  have hu_err' : |((B_LO_SHIFT40 / xLo40 : Nat) : ℝ) - (B_LO : ℝ) * (1 / x)| ≤ 1 := by
    rw [mul_one_div]; exact hu_err
  let u := B_LO_SHIFT40 / xLo40
  have ⟨hu2_le, hu2_err⟩ := nat_mul_div_blo_err hu_le hu_le hx1_0 hx1_1 hu_err' hu_err'
  have h2_eq : (1 / x) * (1 / x) = 1 / x ^ 2 := by ring
  rw [h2_eq] at hu2_err
  let u2 := (u * u) / B_LO
  have ⟨_, hu3_err⟩ := nat_mul_div_blo_err hu2_le hu_le hx1_0 hx1_1 hu2_err hu_err'
  have h3_eq : (1 / x ^ 2) * (1 / x) = 1 / x ^ 3 := by ring
  rw [h3_eq] at hu3_err
  let u3 := (u2 * u) / B_LO
  have ⟨hu4_le, hu4_err⟩ := nat_mul_div_blo_err hu2_le hu2_le (by positivity) (hpow_le 2)
    hu2_err hu2_err
  have h4_eq : (1 / x ^ 2) * (1 / x ^ 2) = 1 / x ^ 4 := by ring
  rw [h4_eq] at hu4_err
  let u4 := (u2 * u2) / B_LO
  have ⟨_, hu5_err⟩ := nat_mul_div_blo_err hu4_le hu_le hx1_0 hx1_1 hu4_err hu_err'
  have h5_eq : (1 / x ^ 4) * (1 / x) = 1 / x ^ 5 := by ring
  rw [h5_eq] at hu5_err
  let u5 := (u4 * u) / B_LO
  have t_15_128 := nat_scale_div_err (c := 15) (d := 128) (by norm_num) hu2_err
  have t_4725 := nat_scale_div_err (c := 4725) (d := 32768) (by norm_num) hu4_err
  have t_3_8 := nat_scale_div_err (c := 3) (d := 8) (by norm_num) hu_err'
  have t_105_1024 := nat_scale_div_err (c := 105) (d := 1024) (by norm_num) hu3_err
  have t_72765 := nat_scale_div_err (c := 72765) (d := 262144) (by norm_num) hu5_err
  have t_105_128 := nat_scale_div_err (c := 105) (d := 128) (by norm_num) hu2_err
  have t_10395 := nat_scale_div_err (c := 10395) (d := 32768) (by norm_num) hu4_err
  have t_15_8 := nat_scale_div_err (c := 15) (d := 8) (by norm_num) hu_err'
  have t_315 := nat_scale_div_err (c := 315) (d := 1024) (by norm_num) hu3_err
  have t_135135 := nat_scale_div_err (c := 135135) (d := 262144) (by norm_num) hu5_err
  unfold evalHankelP1Q1 evalHankelP2Q2
  simp only [nat_add_def, nat_div_def, nat_mul_def, sDiffNat_toReal, Nat.cast_add]
  change |((B_LO : ℝ) + (((15 * u2) / 128 : Nat) : ℝ) - (((4725 * u4) / 32768 : Nat) : ℝ)) -
      (B_LO : ℝ) * hankelP1 x| ≤ 4 ∧
    |((((3 * u) / 8 : Nat) : ℝ) + (((72765 * u5) / 262144 : Nat) : ℝ) -
        (((105 * u3) / 1024 : Nat) : ℝ)) - (B_LO : ℝ) * hankelQ1 x| ≤ 7 ∧
    |((B_LO : ℝ) + (((10395 * u4) / 32768 : Nat) : ℝ) - (((105 * u2) / 128 : Nat) : ℝ)) -
      (B_LO : ℝ) * hankelP2 x| ≤ 7 ∧
    |((((15 * u) / 8 : Nat) : ℝ) + (((315 * u3) / 1024 : Nat) : ℝ) -
        (((135135 * u5) / 262144 : Nat) : ℝ)) - (B_LO : ℝ) * hankelQ2 x| ≤ 12
  have hp1_eq : (B_LO : ℝ) * hankelP1 x =
      (B_LO : ℝ) + (B_LO : ℝ) * (((15 : Nat) : ℝ) / ((128 : Nat) : ℝ) * (1 / x ^ 2)) -
        (B_LO : ℝ) * (((4725 : Nat) : ℝ) / ((32768 : Nat) : ℝ) * (1 / x ^ 4)) := by
    unfold hankelP1; push_cast; ring
  have hq1_eq : (B_LO : ℝ) * hankelQ1 x =
      (B_LO : ℝ) * (((3 : Nat) : ℝ) / ((8 : Nat) : ℝ) * (1 / x)) -
        (B_LO : ℝ) * (((105 : Nat) : ℝ) / ((1024 : Nat) : ℝ) * (1 / x ^ 3)) +
        (B_LO : ℝ) * (((72765 : Nat) : ℝ) / ((262144 : Nat) : ℝ) * (1 / x ^ 5)) := by
    unfold hankelQ1; push_cast; ring
  have hp2_eq : (B_LO : ℝ) * hankelP2 x =
      (B_LO : ℝ) - (B_LO : ℝ) * (((105 : Nat) : ℝ) / ((128 : Nat) : ℝ) * (1 / x ^ 2)) +
        (B_LO : ℝ) * (((10395 : Nat) : ℝ) / ((32768 : Nat) : ℝ) * (1 / x ^ 4)) := by
    unfold hankelP2; push_cast; ring
  have hq2_eq : (B_LO : ℝ) * hankelQ2 x =
      (B_LO : ℝ) * (((15 : Nat) : ℝ) / ((8 : Nat) : ℝ) * (1 / x)) +
        (B_LO : ℝ) * (((315 : Nat) : ℝ) / ((1024 : Nat) : ℝ) * (1 / x ^ 3)) -
        (B_LO : ℝ) * (((135135 : Nat) : ℝ) / ((262144 : Nat) : ℝ) * (1 / x ^ 5)) := by
    unfold hankelQ2; push_cast; ring
  rw [hp1_eq, hq1_eq, hp2_eq, hq2_eq]
  have a1 := abs_le.mp t_15_128; have a2 := abs_le.mp t_4725
  have a3 := abs_le.mp t_3_8; have a4 := abs_le.mp t_105_1024; have a5 := abs_le.mp t_72765
  have a6 := abs_le.mp t_105_128; have a7 := abs_le.mp t_10395
  have a8 := abs_le.mp t_15_8; have a9 := abs_le.mp t_315; have a10 := abs_le.mp t_135135
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith

theorem evalJ2TermLb_sound {twoDAbsNum tNum sqrtT24 : Nat}
    (hsq : checkSqrt24 tNum sqrtT24 = true)
    {ok : Bool} {lb : SInt}
    (heval : evalJ2TermLb twoDAbsNum tNum sqrtT24 = (ok, lb)) (hok : ok = true) :
    1 ≤ tNum ∧ tNum ≤ T_TAIL_NUM ∧ 1 ≤ sqrtT24 ∧
    lb.toReal ≤ -((B_SUB : ℝ) * (twoDAbsNum : ℝ)) * besselJ 2 ((tNum : ℝ) / 256) := by
  subst hok
  unfold evalJ2TermLb at heval
  by_cases hguard : (Nat.ble 1 tNum && Nat.ble tNum T_TAIL_NUM && Nat.ble 1 sqrtT24) = true
  · simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    have hg := hguard
    simp only [Bool.and_eq_true, Nat.ble_eq] at hg
    rcases hg with ⟨⟨ht1, htUb⟩, hs1⟩
    refine ⟨ht1, htUb, hs1, ?_⟩
    let t : ℝ := (tNum : ℝ) / 256
    have ht_pos : 0 < t := by dsimp [t]; exact div_pos (by exact_mod_cast (by omega : 0 < tNum)) (by norm_num)
    by_cases ht4096 : Nat.ble 4096 tNum = true
    · -- Hankel H2 branch (t >= 16)
      simp only [ht4096, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
      have ht16 : 16 ≤ t := by
        have : (4096 : ℝ) ≤ (tNum : ℝ) := by exact_mod_cast (Nat.ble_eq.mp ht4096)
        dsimp [t]; linarith
      by_cases hsub : (!(Nat.ble MIN_XLO40 (Nat.mul tNum SHIFT32)) || !(evalSinCosNat4 B_HI tNum).ok) = true
      · simp only [hsub, ↓reduceIte] at heval
        injection heval with hfalse _; exact False.elim (Bool.noConfusion hfalse)
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at heval
        have hsub' : Nat.ble MIN_XLO40 (tNum * SHIFT32) = true ∧ (evalSinCosNat4 B_HI tNum).ok = true := by
          revert hsub; simp only [nat_mul_def]
          cases Nat.ble MIN_XLO40 (tNum * SHIFT32) <;>
            cases (evalSinCosNat4 B_HI tNum).ok <;> simp
        injection heval with _ hlb; subst hlb
        have hxMin : MIN_XLO40 ≤ tNum * SHIFT32 := Nat.ble_eq.mp hsub'.1
        have hxEq : ((tNum * SHIFT32 : Nat) : ℝ) = 1099511627776 * t := by
          dsimp [t]; unfold SHIFT32; push_cast; ring
        have hpoly := hankel_poly_fixedpoint_err ht16 hxMin (by linarith) (by linarith)
        have hsc := evalSinCosNat4_sound (r := 1) htUb (by simp) (by simp) hsub'.2
        dsimp only at hsc
        rw [one_mul] at hsc
        rcases hsc with ⟨hsinM, hcosM, hsinE, hcosE⟩
        change |(evalSinCosNat4 B_HI tNum).sinVal.toReal - (B_LO : ℝ) * Real.sin t| ≤ 5 at hsinE
        change |(evalSinCosNat4 B_HI tNum).cosVal.toReal - (B_LO : ℝ) * Real.cos t| ≤ 5 at hcosE
        rcases hankelP1_Q1_P2_Q2_coarse_bounds ht16 with ⟨_, _, hcoarseA, hcoarseB⟩
        simp only [nat_add_def, nat_mul_def]
        generalize hpq_eq : evalHankelP2Q2 (tNum * SHIFT32) = pq at hpoly ⊢
        generalize hsc_eq : evalSinCosNat4 B_HI tNum = sc at hsinM hcosM hsinE hcosE ⊢
        let a := sNeg (sAdd pq.1 pq.2)
        let b := sSub pq.2 pq.1
        have ha_err : |a.toReal - (B_LO : ℝ) * (-hankelP2 t - hankelQ2 t)| ≤ 19 := by
          dsimp only [a]; rw [sNeg_toReal, sAdd_toReal]
          have p2e := abs_le.mp hpoly.2.2.1; have q2e := abs_le.mp hpoly.2.2.2
          rw [abs_le]; constructor <;> linarith
        have hb_err : |b.toReal - (B_LO : ℝ) * (-hankelP2 t + hankelQ2 t)| ≤ 19 := by
          dsimp only [b]; rw [sSub_toReal]
          have p2e := abs_le.mp hpoly.2.2.1; have q2e := abs_le.mp hpoly.2.2.2
          rw [abs_le]; constructor <;> linarith
        have hbilA := (sint_bilinear_blo_err hcosM hcosE ha_err hcoarseA).1
        have hbilB := (sint_bilinear_blo_err hsinM hsinE hb_err hcoarseB).1
        let comb := sAdd (sCeilDiv (sMul a sc.cosVal) B_LO) (sCeilDiv (sMul b sc.sinVal) B_LO)
        let h2Hi := sAdd (sCeilDiv (sMulNat comb HANKEL_AMP_HI) B_HI) (sOfNat PAD_H2_BLO)
        have hcomb_ge : (B_LO : ℝ) * ((-hankelP2 t - hankelQ2 t) * Real.cos t +
            (-hankelP2 t + hankelQ2 t) * Real.sin t) - 60 ≤ comb.toReal := by
          dsimp only [comb]; rw [sAdd_toReal]; linarith
        have hh2_ub : Real.sqrt t * besselJ 2 t ≤ h2Hi.toReal / (B_LO : ℝ) := by
          have hwkb := (abs_le.mp (abs_sqrt_mul_besselJ_two_sub_hankelH2_le ht16)).2
          have hB1 : 1 ≤ B_HI := by unfold B_HI; norm_num
          have hcl := (sCeilDiv_bounds (sMulNat comb HANKEL_AMP_HI) hB1).1
          rw [sMulNat_toReal] at hcl
          have hamp_eq : hankelAmp = (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) := by
            unfold hankelAmp HANKEL_AMP_HI B_HI; norm_num
          have hBLO_val : (B_LO : ℝ) = 2147483648 := by unfold B_LO; norm_num
          have hPAD_val : (PAD_H2_BLO : ℝ) = 465 := by unfold PAD_H2_BLO; norm_num
          have hamp_val : (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) ≤ 5642 / 10000 := by
            unfold HANKEL_AMP_HI B_HI; norm_num
          have hamp_nn : 0 ≤ (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) := by unfold HANKEL_AMP_HI B_HI; positivity
          have hhank_le : (B_LO : ℝ) * hankelH2 t ≤
              comb.toReal * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) + 60 * (5642 / 10000) := by
            unfold hankelH2; rw [hamp_eq]
            have hm1 := mul_le_mul_of_nonneg_right hcomb_ge hamp_nn
            have hm2 : 60 * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) ≤ 60 * (5642 / 10000) :=
              mul_le_mul_of_nonneg_left hamp_val (by norm_num)
            linarith
          have hh2_toReal : h2Hi.toReal =
              (sCeilDiv (sMulNat comb HANKEL_AMP_HI) B_HI).toReal + 465 := by
            dsimp only [h2Hi]; rw [sAdd_toReal, sOfNat_toReal, hPAD_val]
          have hB_pos : (0 : ℝ) < (B_LO : ℝ) := by rw [hBLO_val]; norm_num
          rw [le_div_iff₀ hB_pos]
          have hmul_div : comb.toReal * (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) =
              comb.toReal * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) := by ring
          rw [hmul_div] at hcl
          rw [hBLO_val] at hhank_le ⊢
          linarith
        rcases checkSqrt24_sound hsq with ⟨hsq_lo, hsq_hi⟩
        have hsq_hi' : (SHIFT28 : ℝ) * Real.sqrt t ≤ ((sqrtT24 + 1 : Nat) : ℝ) := by
          push_cast; exact hsq_hi
        have hV : (sNeg h2Hi).toReal / (B_LO : ℝ) ≤ -(Real.sqrt t * besselJ 2 t) := by
          rw [sNeg_toReal, neg_div]; linarith
        have hsc_div := scaleDivLb_sound (W := (B_SUB * twoDAbsNum : Nat))
          (D := (SHIFT28 : ℝ) * Real.sqrt t) (V := -(Real.sqrt t * besselJ 2 t))
          (val := sNeg h2Hi) (shift := SHIFT28) hs1 le_rfl le_rfl hsq_lo hsq_hi' hV
        have hsqt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        have hsh_ne : (SHIFT28 : ℝ) ≠ 0 := by unfold SHIFT28; norm_num
        have hrhs_eq : (((B_SUB * twoDAbsNum : Nat) : ℝ) * (SHIFT28 : ℝ) /
            ((SHIFT28 : ℝ) * Real.sqrt t)) * -(Real.sqrt t * besselJ 2 t) =
            -((B_SUB : ℝ) * (twoDAbsNum : ℝ)) * besselJ 2 t := by
          push_cast; field_simp [hsqt_ne, hsh_ne]
        rw [hrhs_eq] at hsc_div
        exact hsc_div
    · -- Small-argument series branch (t < 16)
      have hbf : Nat.ble 4096 tNum = false := Bool.eq_false_iff.mpr ht4096
      simp only [hbf, Bool.not_false, ↓reduceIte] at heval
      injection heval with _ hlb; subst hlb
      have ht_lt16 : |t| ≤ 16 := by
        have hlt : tNum < 4096 := Nat.lt_of_not_le (fun h => ht4096 (Nat.ble_eq.mpr h))
        have hltR : (tNum : ℝ) ≤ 4096 := by exact_mod_cast hlt.le
        rw [abs_of_pos ht_pos]; dsimp [t]; linarith
      let zLo := (tNum * tNum) * SHIFT30
      have hz_eq : (zLo : ℝ) = (B_HI : ℝ) * (t ^ 2 / 4) := by
        dsimp [zLo, t]; unfold SHIFT30 B_HI; push_cast; ring
      have homHi := evalOmega4SmallHi_sound ht_lt16 (le_of_eq hz_eq) (by linarith)
      have hj0Lo := evalJ0SmallLo_sound ht_lt16 (le_of_eq hz_eq) (by linarith)
      have hj2_eq : besselJ 2 t = omega4 t - besselJ 0 t := by
        linarith [omega4_eq_besselJ_zero_add_two t]
      have hj2Hi : (B_HI : ℝ) * besselJ 2 t ≤
          (sSub (evalOmega4SmallHi zLo) (evalJ0SmallLo zLo)).toReal := by
        rw [sSub_toReal, hj2_eq]; linarith
      have hB1 : 1 ≤ B_HI := by unfold B_HI; norm_num
      have hB_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
      have hfl := (sFloorDiv_bounds
        (sMulNat (sNeg (sSub (evalOmega4SmallHi zLo) (evalJ0SmallLo zLo)))
          (Nat.mul B_SUB twoDAbsNum)) hB1).1
      rw [sMulNat_toReal, sNeg_toReal] at hfl
      simp only [nat_mul_def] at hfl ⊢
      refine hfl.trans ?_
      rw [div_le_iff₀ hB_pos]
      have hmul := mul_le_mul_of_nonneg_right hj2Hi
        (show (0 : ℝ) ≤ ((B_SUB * twoDAbsNum : Nat) : ℝ) by positivity)
      push_cast at hmul ⊢
      linarith
  · have hgf : (Nat.ble 1 tNum && Nat.ble tNum T_TAIL_NUM && Nat.ble 1 sqrtT24) = false :=
      Bool.eq_false_iff.mpr hguard
    simp only [hgf, Bool.not_false, ↓reduceIte] at heval
    injection heval with hfalse _; exact False.elim (Bool.noConfusion hfalse)

theorem evalSingleRadiusLb_sound {tNum sqrtT24 : Nat} {r : RadiusEntry4}
    (hRS : RadiusSound4 r)
    (ht1 : 1 ≤ tNum) (htUb : tNum ≤ T_TAIL_NUM) (hs1 : 1 ≤ sqrtT24)
    (hsq : checkSqrt24 tNum sqrtT24 = true)
    {ok : Bool} {term : SInt}
    (heval : evalSingleRadiusLb tNum (tNum * tNum) (tNum * sqrtT24)
      (tNum * (sqrtT24 + 1)) r = (ok, term))
    (hok : ok = true) :
    term.toReal ≤ (B_SUB : ℝ) * radCoeffSign4 r * omega4 (radReal4 r * ((tNum : ℝ) / 256)) := by
  subst hok
  let t : ℝ := (tNum : ℝ) / 256
  let x : ℝ := radReal4 r * t
  have ht_pos : 0 < t := by dsimp [t]; exact div_pos (by exact_mod_cast (by omega : 0 < tNum)) (by norm_num)
  have hx_pos : 0 < x := mul_pos hRS.rad_pos ht_pos
  have hdenR : (0 : ℝ) < (r.r2Den : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (by have := hRS.r2Den_pos; omega))
  unfold evalSingleRadiusLb at heval
  by_cases hbig : Nat.ble (Nat.mul 16777216 r.r2Den) (Nat.mul r.r2Num (tNum * tNum)) = true
  · -- Hankel H1 branch (r * t >= 16)
    simp only [hbig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    have hx16 : 16 ≤ x := by
      have hbR : 16777216 * (r.r2Den : ℝ) ≤ (r.r2Num : ℝ) * ((tNum : ℝ) * (tNum : ℝ)) := by
        have := Nat.ble_eq.mp hbig; simp only [nat_mul_def] at this; exact_mod_cast this
      have hsq16 : (16 : ℝ) ^ 2 ≤ x ^ 2 := by
        dsimp [x, t]
        rw [mul_pow, hRS.rad_sq, div_pow, div_mul_div_comm, le_div_iff₀ (by positivity)]
        linarith
      nlinarith [hx_pos]
    let xLo40 := (r.rHi * tNum) / 65536
    by_cases hsub : (!(Nat.ble MIN_XLO40 xLo40) || !(evalSinCosNat4 r.rHi tNum).ok) = true
    · simp only [nat_div_def, nat_mul_def] at heval
      change (if (!(Nat.ble MIN_XLO40 xLo40) || !(evalSinCosNat4 r.rHi tNum).ok) = true then _ else _) = _ at heval
      simp only [hsub, ↓reduceIte] at heval
      injection heval with hfalse _; exact False.elim (Bool.noConfusion hfalse)
    · have hsub' : Nat.ble MIN_XLO40 xLo40 = true ∧ (evalSinCosNat4 r.rHi tNum).ok = true := by
        revert hsub; cases Nat.ble MIN_XLO40 xLo40 <;>
          cases (evalSinCosNat4 r.rHi tNum).ok <;> simp
      simp only [nat_div_def, nat_mul_def] at heval
      change (if (!(Nat.ble MIN_XLO40 xLo40) || !(evalSinCosNat4 r.rHi tNum).ok) = true then _ else _) = _ at heval
      simp only [hsub, Bool.false_eq_true, ↓reduceIte] at heval
      have hxMin : MIN_XLO40 ≤ xLo40 := Nat.ble_eq.mp hsub'.1
      have ⟨hd0, hd1⟩ := nat_div_sub_le_one (r.rHi * tNum) 65536 (by norm_num)
      rw [Nat.cast_mul] at hd0 hd1
      have htR_ub : (tNum : ℝ) ≤ 1048576 := by unfold T_TAIL_NUM at htUb; exact_mod_cast htUb
      have hx_scale : 1099511627776 * x = (((B_HI : ℝ) * radReal4 r) * (tNum : ℝ)) / 65536 := by
        dsimp [x, t]; unfold B_HI; norm_num; ring
      have hxLo_le : (xLo40 : ℝ) ≤ 1099511627776 * x := by
        have hm := mul_le_mul_of_nonneg_right hRS.rHi_le (Nat.cast_nonneg tNum)
        dsimp [xLo40]; rw [hx_scale]; linarith
      have hxLo_diff : 1099511627776 * x - (xLo40 : ℝ) ≤ 4097 := by
        have hm := mul_le_mul_of_nonneg_right hRS.le_rHi1 (Nat.cast_nonneg tNum)
        dsimp [xLo40]; rw [hx_scale]; linarith
      have hpoly := hankel_poly_fixedpoint_err hx16 hxMin hxLo_le hxLo_diff
      have hsc := evalSinCosNat4_sound htUb hRS.rHi_le hRS.le_rHi1 hsub'.2
      dsimp only at hsc
      rcases hsc with ⟨hsinM, hcosM, hsinE, hcosE⟩
      change |(evalSinCosNat4 r.rHi tNum).sinVal.toReal - (B_LO : ℝ) * Real.sin x| ≤ 5 at hsinE
      change |(evalSinCosNat4 r.rHi tNum).cosVal.toReal - (B_LO : ℝ) * Real.cos x| ≤ 5 at hcosE
      rcases hankelP1_Q1_P2_Q2_coarse_bounds hx16 with ⟨hcoarseA, hcoarseB, _, _⟩
      generalize hpq_eq : evalHankelP1Q1 xLo40 = pq at hpoly heval
      generalize hsc_eq : evalSinCosNat4 r.rHi tNum = sc at hsinM hcosM hsinE hcosE heval
      let a := sSub pq.2 pq.1
      let b := sAdd pq.1 pq.2
      have ha_err : |a.toReal - (B_LO : ℝ) * (-hankelP1 x + hankelQ1 x)| ≤ 11 := by
        dsimp only [a]; rw [sSub_toReal]
        have p1e := abs_le.mp hpoly.1; have q1e := abs_le.mp hpoly.2.1
        rw [abs_le]; constructor <;> linarith
      have hb_err : |b.toReal - (B_LO : ℝ) * (hankelP1 x + hankelQ1 x)| ≤ 11 := by
        dsimp only [b]; rw [sAdd_toReal]
        have p1e := abs_le.mp hpoly.1; have q1e := abs_le.mp hpoly.2.1
        rw [abs_le]; constructor <;> linarith
      have ⟨hbilA_lo, hbilA_hi⟩ := sint_bilinear_blo_err hcosM hcosE ha_err hcoarseA
      have ⟨hbilB_lo, hbilB_hi⟩ := sint_bilinear_blo_err hsinM hsinE hb_err hcoarseB
      rcases checkSqrt24_sound hsq with ⟨hsq_lo, hsq_hi⟩
      have hdenLo_le : ((tNum * sqrtT24 : Nat) : ℝ) ≤ (SHIFT36 : ℝ) * (t * Real.sqrt t) := by
        have hm := mul_le_mul_of_nonneg_left hsq_lo (Nat.cast_nonneg tNum)
        have heq : (tNum : ℝ) * ((SHIFT28 : ℝ) * Real.sqrt t) = (SHIFT36 : ℝ) * (t * Real.sqrt t) := by
          dsimp [t]; unfold SHIFT28 SHIFT36; norm_num; ring
        push_cast; linarith
      have hdenHi_ge : (SHIFT36 : ℝ) * (t * Real.sqrt t) ≤ ((tNum * (sqrtT24 + 1) : Nat) : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hsq_hi (Nat.cast_nonneg tNum)
        have heq : (tNum : ℝ) * ((SHIFT28 : ℝ) * Real.sqrt t) = (SHIFT36 : ℝ) * (t * Real.sqrt t) := by
          dsimp [t]; unfold SHIFT28 SHIFT36; norm_num; ring
        push_cast at hm ⊢; linarith
      have hden1 : 1 ≤ tNum * sqrtT24 := Nat.mul_le_mul ht1 hs1
      have hom_eq : omega4 x = 2 * (Real.sqrt x * besselJ 1 x) /
          ((radReal4 r * Real.sqrt (radReal4 r)) * (t * Real.sqrt t)) := by
        have hm1 := mul_omega4_eq_two_besselJ_one x
        have hsqx : Real.sqrt x = Real.sqrt (radReal4 r) * Real.sqrt t :=
          Real.sqrt_mul hRS.rad_pos.le t
        have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
        have h1 : omega4 x = 2 * besselJ 1 x / x := by
          rw [eq_div_iff hx_pos.ne']; linarith
        rw [h1]
        have hx_split : (radReal4 r * Real.sqrt (radReal4 r)) * (t * Real.sqrt t) = x * Real.sqrt x := by
          rw [hsqx]; dsimp [x]; ring
        rw [hx_split]; field_simp [hx_pos.ne', hsqx_pos.ne']
      have hwkb := abs_le.mp (abs_sqrt_mul_besselJ_one_sub_hankelH1_le hx16)
      have hB1 : 1 ≤ B_HI := by unfold B_HI; norm_num
      have hamp_eq : hankelAmp = (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) := by
        unfold hankelAmp HANKEL_AMP_HI B_HI; norm_num
      have hamp_val : (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) ≤ 5642 / 10000 := by
        unfold HANKEL_AMP_HI B_HI; norm_num
      have hamp_nn : 0 ≤ (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) := by unfold HANKEL_AMP_HI B_HI; positivity
      have hBLO_val : (B_LO : ℝ) = 2147483648 := by unfold B_LO; norm_num
      have hBLO_pos : (0 : ℝ) < (B_LO : ℝ) := by rw [hBLO_val]; norm_num
      have hPAD_val : (PAD_H1_BLO : ℝ) = 350 := by unfold PAD_H1_BLO; norm_num
      have hrr_pos : 0 < radReal4 r * Real.sqrt (radReal4 r) :=
        mul_pos hRS.rad_pos (Real.sqrt_pos.mpr hRS.rad_pos)
      have htt_pos : 0 < t * Real.sqrt t := mul_pos ht_pos (Real.sqrt_pos.mpr ht_pos)
      have hsh36_ne : (SHIFT36 : ℝ) ≠ 0 := by unfold SHIFT36; norm_num
      cases hd : r.dPos
      · -- Negative coefficient r.dPos = false
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at heval
        injection heval with _ hterm; subst hterm
        let combHi := sAdd (sCeilDiv (sMul a sc.cosVal) B_LO) (sCeilDiv (sMul b sc.sinVal) B_LO)
        let h1Hi := sAdd (sCeilDiv (sMulNat combHi HANKEL_AMP_HI) B_HI) (sOfNat PAD_H1_BLO)
        have hcomb_ge : (B_LO : ℝ) * ((-hankelP1 x + hankelQ1 x) * Real.cos x +
            (hankelP1 x + hankelQ1 x) * Real.sin x) - 44 ≤ combHi.toReal := by
          dsimp only [combHi]; rw [sAdd_toReal]; linarith
        have hh1_ub : Real.sqrt x * besselJ 1 x ≤ h1Hi.toReal / (B_LO : ℝ) := by
          have hcl := (sCeilDiv_bounds (sMulNat combHi HANKEL_AMP_HI) hB1).1
          rw [sMulNat_toReal] at hcl
          have hmul_div : combHi.toReal * (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) =
              combHi.toReal * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) := by ring
          rw [hmul_div] at hcl
          have hhank_le : (B_LO : ℝ) * hankelH1 x ≤
              combHi.toReal * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) + 44 * (5642 / 10000) := by
            unfold hankelH1; rw [hamp_eq]
            have hm := mul_le_mul_of_nonneg_right hcomb_ge hamp_nn
            have hm2 : 44 * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) ≤ 44 * (5642 / 10000) :=
              mul_le_mul_of_nonneg_left hamp_val (by norm_num)
            linarith
          have hh1_toReal : h1Hi.toReal =
              (sCeilDiv (sMulNat combHi HANKEL_AMP_HI) B_HI).toReal + 350 := by
            dsimp only [h1Hi]; rw [sAdd_toReal, sOfNat_toReal, hPAD_val]
          rw [le_div_iff₀ hBLO_pos]
          rw [hBLO_val] at hhank_le ⊢
          linarith
        have hV : (sNeg h1Hi).toReal / (B_LO : ℝ) ≤ -(Real.sqrt x * besselJ 1 x) := by
          rw [sNeg_toReal, neg_div]; linarith
        have hsc_div := scaleDivLb_sound (shift := SHIFT36) hden1 hRS.w32_lo hRS.w32_ub
          hdenLo_le hdenHi_ge hV
        refine hsc_div.trans_eq ?_
        unfold radCoeffSign4 entrySignReal4; simp only [hd, Bool.false_eq_true, ↓reduceIte]
        change (((B_SUB : ℝ) * 2 * (r.dMag : ℝ) / (radReal4 r * Real.sqrt (radReal4 r))) *
            (SHIFT36 : ℝ) / ((SHIFT36 : ℝ) * (t * Real.sqrt t))) *
            -(Real.sqrt x * besselJ 1 x) =
          (B_SUB : ℝ) * -(r.dMag : ℝ) * omega4 x
        rw [hom_eq]; field_simp [hrr_pos.ne', htt_pos.ne', hsh36_ne]
      · -- Positive coefficient r.dPos = true
        simp only [hd, ↓reduceIte] at heval
        injection heval with _ hterm; subst hterm
        let combLo := sAdd (sFloorDiv (sMul a sc.cosVal) B_LO) (sFloorDiv (sMul b sc.sinVal) B_LO)
        let h1Lo := sSub (sFloorDiv (sMulNat combLo HANKEL_AMP_HI) B_HI) (sOfNat PAD_H1_BLO)
        have hcomb_le : combLo.toReal ≤ (B_LO : ℝ) * ((-hankelP1 x + hankelQ1 x) * Real.cos x +
            (hankelP1 x + hankelQ1 x) * Real.sin x) + 44 := by
          dsimp only [combLo]; rw [sAdd_toReal]; linarith
        have hh1_lb : h1Lo.toReal / (B_LO : ℝ) ≤ Real.sqrt x * besselJ 1 x := by
          have hfl := (sFloorDiv_bounds (sMulNat combLo HANKEL_AMP_HI) hB1).1
          rw [sMulNat_toReal] at hfl
          have hmul_div : combLo.toReal * (HANKEL_AMP_HI : ℝ) / (B_HI : ℝ) =
              combLo.toReal * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) := by ring
          rw [hmul_div] at hfl
          have hhank_ge : combLo.toReal * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) - 44 * (5642 / 10000) ≤
              (B_LO : ℝ) * hankelH1 x := by
            unfold hankelH1; rw [hamp_eq]
            have hm := mul_le_mul_of_nonneg_right hcomb_le hamp_nn
            have hm2 : 44 * ((HANKEL_AMP_HI : ℝ) / (B_HI : ℝ)) ≤ 44 * (5642 / 10000) :=
              mul_le_mul_of_nonneg_left hamp_val (by norm_num)
            linarith
          have hh1_toReal : h1Lo.toReal =
              (sFloorDiv (sMulNat combLo HANKEL_AMP_HI) B_HI).toReal - 350 := by
            dsimp only [h1Lo]; rw [sSub_toReal, sOfNat_toReal, hPAD_val]
          rw [div_le_iff₀ hBLO_pos]
          rw [hBLO_val] at hhank_ge ⊢
          linarith
        have hsc_div := scaleDivLb_sound (shift := SHIFT36) hden1 hRS.w32_lo hRS.w32_ub
          hdenLo_le hdenHi_ge hh1_lb
        refine hsc_div.trans_eq ?_
        unfold radCoeffSign4 entrySignReal4; simp only [hd, ↓reduceIte]
        change (((B_SUB : ℝ) * 2 * (r.dMag : ℝ) / (radReal4 r * Real.sqrt (radReal4 r))) *
            (SHIFT36 : ℝ) / ((SHIFT36 : ℝ) * (t * Real.sqrt t))) *
            (Real.sqrt x * besselJ 1 x) =
          (B_SUB : ℝ) * (r.dMag : ℝ) * omega4 x
        rw [hom_eq]; field_simp [hrr_pos.ne', htt_pos.ne', hsh36_ne]
  · -- Small-argument series branch (r * t < 16)
    have hbf : Nat.ble (Nat.mul 16777216 r.r2Den) (Nat.mul r.r2Num (tNum * tNum)) = false :=
      Bool.eq_false_iff.mpr hbig
    rw [hbf] at heval
    simp only [Bool.not_false, ↓reduceIte, nat_div_def, nat_mul_def] at heval
    have hx_le16 : |x| ≤ 16 := by
      have hlt : r.r2Num * (tNum * tNum) < 16777216 * r.r2Den :=
        Nat.lt_of_not_le (fun h => hbig (by simp only [nat_mul_def]; exact Nat.ble_eq.mpr h))
      have hltR : (r.r2Num : ℝ) * ((tNum : ℝ) * (tNum : ℝ)) ≤ 16777216 * (r.r2Den : ℝ) := by
        exact_mod_cast hlt.le
      have hsq16 : x ^ 2 ≤ (16 : ℝ) ^ 2 := by
        dsimp [x, t]
        rw [mul_pow, hRS.rad_sq, div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
        linarith
      rw [abs_of_pos hx_pos]; nlinarith
    let zLo := ((r.r2Num * (tNum * tNum)) * SHIFT30) / r.r2Den
    have ⟨hd0, hd1⟩ := nat_div_sub_le_one ((r.r2Num * (tNum * tNum)) * SHIFT30) r.r2Den hRS.r2Den_pos
    have hzeq : (((r.r2Num * (tNum * tNum)) * SHIFT30 : Nat) : ℝ) / (r.r2Den : ℝ) =
        (B_HI : ℝ) * (x ^ 2 / 4) := by
      dsimp [x, t]; rw [mul_pow, hRS.rad_sq]
      unfold SHIFT30 B_HI; push_cast; field_simp [hdenR.ne']; ring
    rw [hzeq] at hd0 hd1
    have hz_lo : (zLo : ℝ) ≤ (B_HI : ℝ) * (x ^ 2 / 4) := by dsimp [zLo]; linarith
    have hz_hi : (B_HI : ℝ) * (x ^ 2 / 4) ≤ (zLo : ℝ) + 1 := by dsimp [zLo]; linarith
    have hB1 : 1 ≤ B_HI := by unfold B_HI; norm_num
    have hB_pos : (0 : ℝ) < (B_HI : ℝ) := by unfold B_HI; positivity
    cases hd : r.dPos
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at heval
      injection heval with _ hterm; subst hterm
      have homHi := evalOmega4SmallHi_sound hx_le16 hz_lo hz_hi
      have hfl := (sFloorDiv_bounds (sMulNat (sNeg (evalOmega4SmallHi zLo)) (B_SUB * r.dMag)) hB1).1
      rw [sMulNat_toReal, sNeg_toReal] at hfl
      refine hfl.trans ?_
      rw [div_le_iff₀ hB_pos]
      unfold radCoeffSign4 entrySignReal4; simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have hm := mul_le_mul_of_nonneg_right homHi (show (0 : ℝ) ≤ ((B_SUB * r.dMag : Nat) : ℝ) by positivity)
      push_cast at hm ⊢; dsimp [x] at hm; linarith
    · simp only [hd, ↓reduceIte] at heval
      injection heval with _ hterm; subst hterm
      have homLo := evalOmega4SmallLo_sound hx_le16 hz_lo hz_hi
      have hfl := (sFloorDiv_bounds (sMulNat (evalOmega4SmallLo zLo) (B_SUB * r.dMag)) hB1).1
      rw [sMulNat_toReal] at hfl
      refine hfl.trans ?_
      rw [div_le_iff₀ hB_pos]
      unfold radCoeffSign4 entrySignReal4; simp only [hd, ↓reduceIte]
      have hm := mul_le_mul_of_nonneg_right homLo (show (0 : ℝ) ≤ ((B_SUB * r.dMag : Nat) : ℝ) by positivity)
      push_cast at hm ⊢; dsimp [x] at hm; linarith

/-! ## Section 4: Endpoint Lower Bound, Second-Derivative Curvature Bound, and Dyadic Chains -/

theorem evalRadiiTermsLb_sound {tNum sqrtT24 : Nat}
    (ht1 : 1 ≤ tNum) (htUb : tNum ≤ T_TAIL_NUM) (hs1 : 1 ≤ sqrtT24)
    (hsq : checkSqrt24 tNum sqrtT24 = true) :
    ∀ (rs : List RadiusEntry4) (_hrs : ∀ r ∈ rs, RadiusSound4 r)
      (posAcc negAcc : Nat) {ok : Bool} {res : SInt},
      evalRadiiTermsLb tNum (tNum * tNum) (tNum * sqrtT24) (tNum * (sqrtT24 + 1))
        rs posAcc negAcc = (ok, res) →
      ok = true →
      res.toReal ≤ (posAcc : ℝ) - (negAcc : ℝ) +
        (rs.map fun r => (B_SUB : ℝ) * radCoeffSign4 r *
          omega4 (radReal4 r * ((tNum : ℝ) / 256))).sum
  | [], _, posAcc, negAcc, ok, res, heval, hok => by
    subst hok; simp only [evalRadiiTermsLb] at heval
    injection heval with _ hres; subst hres
    simp [sDiffNat_toReal]
  | r :: rest, hrs, posAcc, negAcc, ok, res, heval, hok => by
    subst hok
    unfold evalRadiiTermsLb at heval
    cases hsingle : evalSingleRadiusLb tNum (tNum * tNum) (tNum * sqrtT24)
      (tNum * (sqrtT24 + 1)) r with
    | mk ok1 term =>
      rw [hsingle] at heval; dsimp only at heval
      cases ok1
      · simp at heval
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
        have hble0 : ∀ n : Nat, Nat.ble 0 n = true := fun n => Nat.ble_eq.mpr (Nat.zero_le n)
        simp only [hble0, Bool.and_self, ↓reduceIte] at heval
        have hterm := evalSingleRadiusLb_sound (hrs r List.mem_cons_self) ht1 htUb hs1 hsq hsingle rfl
        have ih := evalRadiiTermsLb_sound ht1 htUb hs1 hsq rest
          (fun x hx => hrs x (List.mem_cons_of_mem r hx)) _ _ heval rfl
        refine ih.trans ?_
        simp only [List.map_cons, List.sum_cons, nat_add_def]
        rcases term with ⟨tneg, tmag⟩
        unfold SInt.toReal at hterm
        cases tneg <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add] at hterm ⊢ <;> linarith

theorem evalEndpointLb_sound {hdr : GlobalCertHeader4} {rads : List RadiusEntry4} {ts : TierSpec4}
    (hrads : ∀ r ∈ rads, RadiusSound4 r)
    (hts : checkTierSpec4 rads.length rads ts = true)
    {tNum sqrtT24 : Nat}
    (hmin : ts.minLoNum ≤ tNum)
    (hzero_full : ts.keepCount = rads.length ∨ 1 ≤ tNum)
    (hsq : checkSqrt24 tNum sqrtT24 = true)
    {ok : Bool} {lb : SInt}
    (heval : evalEndpointLb hdr.c0Num hdr.twoDAbsNum (rads.take ts.keepCount)
      ts.remW32Ub tNum sqrtT24 = (ok, lb))
    (hok : ok = true) :
    lb.toReal ≤ radialProfileScaled hdr rads ((tNum : ℝ) / 256) := by
  subst hok
  unfold checkTierSpec4 at hts
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, listDropNat_eq, nat_mul_def] at hts
  rcases hts with ⟨⟨⟨⟨⟨hkeep_le, _⟩, hdrop4⟩, hremW⟩, _⟩, _⟩
  unfold evalEndpointLb at heval
  by_cases ht0 : tNum = 0
  · subst ht0
    rcases hzero_full with hfull | h1
    · simp only [Nat.beq_refl, ↓reduceIte] at heval
      by_cases hrw0 : ts.remW32Ub = 0
      · simp only [Nat.beq_eq.mpr hrw0, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          nat_add_def] at heval
        injection heval with _ hlb; subst hlb
        rw [hfull, List.take_length]
        unfold radialProfileScaled
        have hj20 : besselJ 2 0 = 0 := besselJ_succ_at_zero 1
        simp only [Nat.cast_zero, zero_div, hj20, mul_zero, sub_zero, omega4_zero, mul_one,
          sMulNat_toReal, sDiffNat_toReal, Nat.cast_add]
        have hmap : (rads.map fun r => (B_SUB : ℝ) * radCoeffSign4 r) =
            (rads.map radCoeffSign4).map (fun x => (B_SUB : ℝ) * x) := by
          rw [List.map_map]; rfl
        rw [hmap, ← list_mul_sum, sumZeroRadii4_eq]; linarith
      · have hbf : Nat.beq ts.remW32Ub 0 = false :=
          Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using hrw0)
        simp [hbf] at heval
    · omega
  · have hbf0 : Nat.beq tNum 0 = false :=
      Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using ht0)
    simp only [hbf0, Bool.false_eq_true, ↓reduceIte] at heval
    cases hj2 : evalJ2TermLb hdr.twoDAbsNum tNum sqrtT24 with
    | mk okJ2 j2Lb =>
      rw [hj2] at heval; dsimp only at heval
      cases okJ2
      · simp at heval
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, nat_mul_def, nat_add_def] at heval
        rcases evalJ2TermLb_sound hsq hj2 rfl with ⟨ht1, htUb, hs1, hj2_le⟩
        let t : ℝ := (tNum : ℝ) / 256
        have ht_pos : 0 < t := div_pos (by exact_mod_cast (by omega : 0 < tNum)) (by norm_num)
        have hrs_pref : ∀ r ∈ rads.take ts.keepCount, RadiusSound4 r :=
          fun r hr => hrads r (List.mem_of_mem_take hr)
        have hrs_drop : ∀ r ∈ rads.drop ts.keepCount, RadiusSound4 r :=
          fun r hr => hrads r (List.mem_of_mem_drop hr)
        have hrad_loop := evalRadiiTermsLb_sound ht1 htUb hs1 hsq (rads.take ts.keepCount)
          hrs_pref _ _ heval rfl
        have hinit_diff :
            ((B_SUB * hdr.c0Num + if j2Lb.neg = true then 0 else j2Lb.mag : Nat) : ℝ) -
              (((if j2Lb.neg = true then j2Lb.mag else 0) +
                (if Nat.beq ts.remW32Ub 0 = true then 0
                 else cdivNat (ts.remW32Ub * SHIFT36) (tNum * sqrtT24)) : Nat) : ℝ) =
            (B_SUB : ℝ) * (hdr.c0Num : ℝ) + j2Lb.toReal -
              ((if Nat.beq ts.remW32Ub 0 = true then 0
                else cdivNat (ts.remW32Ub * SHIFT36) (tNum * sqrtT24) : Nat) : ℝ) := by
          rcases j2Lb with ⟨jn, jm⟩
          unfold SInt.toReal
          cases jn <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul,
            Nat.cast_zero] <;> ring
        rw [hinit_diff] at hrad_loop
        have hdrop_bound :
            |(rads.drop ts.keepCount |>.map fun r =>
              (B_SUB : ℝ) * radCoeffSign4 r * omega4 (radReal4 r * t)).sum| ≤
            ((if Nat.beq ts.remW32Ub 0 = true then 0
              else cdivNat (ts.remW32Ub * SHIFT36) (tNum * sqrtT24) : Nat) : ℝ) := by
          have hge4 : ∀ r ∈ rads.drop ts.keepCount, 4 ≤ radReal4 r * t :=
            fun r hr => checkAllDroppedGe4_sound hrs_drop hdrop4 r hr t (by
              dsimp [t]; exact div_le_div_of_nonneg_right (by exact_mod_cast hmin) (by norm_num))
          have hw32 := sumW32Ub4_bound hrs_drop ht_pos hge4
          rw [← hremW] at hw32
          by_cases hr0 : ts.remW32Ub = 0
          · rw [hr0, Nat.beq_refl]; simp only [↓reduceIte, Nat.cast_zero]
            rw [hr0, Nat.cast_zero, zero_div] at hw32; exact hw32
          · have hrf : Nat.beq ts.remW32Ub 0 = false :=
              Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using hr0)
            rw [hrf]; simp only [Bool.false_eq_true, ↓reduceIte]
            rcases checkSqrt24_sound hsq with ⟨hsq_lo, _⟩
            have hdenLo_le : ((tNum * sqrtT24 : Nat) : ℝ) ≤ (SHIFT36 : ℝ) * (t * Real.sqrt t) := by
              have hm := mul_le_mul_of_nonneg_left hsq_lo (Nat.cast_nonneg tNum)
              have heq : (tNum : ℝ) * ((SHIFT28 : ℝ) * Real.sqrt t) =
                  (SHIFT36 : ℝ) * (t * Real.sqrt t) := by
                dsimp [t]; unfold SHIFT28 SHIFT36; norm_num; ring
              push_cast; linarith
            have hden_pos : (0 : ℝ) < ((tNum * sqrtT24 : Nat) : ℝ) := by
              exact_mod_cast (Nat.mul_pos (by omega) (by omega))
            have hc := cdivNat_ge (ts.remW32Ub * SHIFT36) (b := tNum * sqrtT24)
              (Nat.mul_le_mul ht1 hs1)
            calc |(rads.drop ts.keepCount |>.map fun r =>
                    (B_SUB : ℝ) * radCoeffSign4 r * omega4 (radReal4 r * t)).sum|
              _ ≤ (ts.remW32Ub : ℝ) / (t * Real.sqrt t) := hw32
              _ = ((ts.remW32Ub : ℝ) * (SHIFT36 : ℝ)) / ((SHIFT36 : ℝ) * (t * Real.sqrt t)) := by
                  have hsh : (SHIFT36 : ℝ) ≠ 0 := by unfold SHIFT36; norm_num
                  field_simp [hsh]
              _ ≤ ((ts.remW32Ub * SHIFT36 : Nat) : ℝ) / ((tNum * sqrtT24 : Nat) : ℝ) := by
                  rw [Nat.cast_mul (ts.remW32Ub) SHIFT36]
                  exact div_le_div_of_nonneg_left (by positivity) hden_pos hdenLo_le
              _ ≤ _ := hc
        have hsplit_rads :
            (rads.map fun r => (B_SUB : ℝ) * radCoeffSign4 r * omega4 (radReal4 r * t)).sum =
            ((rads.take ts.keepCount).map fun r =>
              (B_SUB : ℝ) * radCoeffSign4 r * omega4 (radReal4 r * t)).sum +
            ((rads.drop ts.keepCount).map fun r =>
              (B_SUB : ℝ) * radCoeffSign4 r * omega4 (radReal4 r * t)).sum := by
          conv_lhs => rw [← List.take_append_drop ts.keepCount rads]
          rw [List.map_append, List.sum_append]
        unfold radialProfileScaled
        change lb.toReal ≤ (B_SUB : ℝ) * (hdr.c0Num : ℝ) -
          (B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ) * besselJ 2 t +
          (rads.map fun r => (B_SUB : ℝ) * radCoeffSign4 r * omega4 (radReal4 r * t)).sum
        rw [hsplit_rads]
        have hd_ge := (abs_le.mp hdrop_bound).1
        linarith

/-- First and second derivatives of `radialProfileScaled hdr rads`. -/
def radialProfileDeriv1 (hdr : GlobalCertHeader4) (rads : List RadiusEntry4) (s : ℝ) : ℝ :=
  -((B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ)) * besselJDeriv 2 s +
    (rads.map fun r => (B_SUB : ℝ) * radCoeffSign4 r * radReal4 r *
      omega4Deriv (radReal4 r * s)).sum

def radialProfileDeriv2 (hdr : GlobalCertHeader4) (rads : List RadiusEntry4) (s : ℝ) : ℝ :=
  -((B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ)) * besselJ2Deriv2 s +
    (rads.map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
      omega4Deriv2 (radReal4 r * s)).sum

private lemma hasDerivAt_list_sum {α : Type} (xs : List α) (f f' : α → ℝ → ℝ) (s : ℝ)
    (hf : ∀ x ∈ xs, HasDerivAt (f x) (f' x s) s) :
    HasDerivAt (fun u => (xs.map fun x => f x u).sum) ((xs.map fun x => f' x s).sum) s := by
  induction xs with
  | nil => simpa using hasDerivAt_const s (0 : ℝ)
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hf x List.mem_cons_self).add
      (ih fun y hy => hf y (List.mem_cons_of_mem x hy))

theorem hasDerivAt_radialProfileScaled (hdr : GlobalCertHeader4) (rads : List RadiusEntry4) (s : ℝ) :
    HasDerivAt (radialProfileScaled hdr rads) (radialProfileDeriv1 hdr rads s) s := by
  unfold radialProfileScaled radialProfileDeriv1
  have hj2 : HasDerivAt (fun u => (B_SUB : ℝ) * (hdr.c0Num : ℝ) -
      (B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ) * besselJ 2 u)
      (-((B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ)) * besselJDeriv 2 s) s := by
    have h1 := ((hasDerivAt_besselJ 2 s).const_mul ((B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ)))
    have h2 := (hasDerivAt_const s ((B_SUB : ℝ) * (hdr.c0Num : ℝ))).sub h1
    convert h2 using 1; ring
  have hsum := hasDerivAt_list_sum rads
    (fun r u => (B_SUB : ℝ) * radCoeffSign4 r * omega4 (radReal4 r * u))
    (fun r u => (B_SUB : ℝ) * radCoeffSign4 r * radReal4 r * omega4Deriv (radReal4 r * u)) s
    (fun r _ => by
      have hlin : HasDerivAt (fun u => radReal4 r * u) (radReal4 r) s := by
        simpa using (hasDerivAt_id s).const_mul (radReal4 r)
      have hc := ((hasDerivAt_omega4 (radReal4 r * s)).comp s hlin).const_mul
        ((B_SUB : ℝ) * radCoeffSign4 r)
      simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using hc)
  exact hj2.add hsum

theorem hasDerivAt_radialProfileDeriv1 (hdr : GlobalCertHeader4) (rads : List RadiusEntry4) (s : ℝ) :
    HasDerivAt (radialProfileDeriv1 hdr rads) (radialProfileDeriv2 hdr rads s) s := by
  unfold radialProfileDeriv1 radialProfileDeriv2
  have hj2 : HasDerivAt (fun u => -((B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ)) * besselJDeriv 2 u)
      (-((B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ)) * besselJ2Deriv2 s) s :=
    (hasDerivAt_besselJ2Deriv s).const_mul _
  have hsum := hasDerivAt_list_sum rads
    (fun r u => (B_SUB : ℝ) * radCoeffSign4 r * radReal4 r * omega4Deriv (radReal4 r * u))
    (fun r u => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 * omega4Deriv2 (radReal4 r * u)) s
    (fun r _ => by
      have hlin : HasDerivAt (fun u => radReal4 r * u) (radReal4 r) s := by
        simpa using (hasDerivAt_id s).const_mul (radReal4 r)
      have hc := ((hasDerivAt_omega4Deriv (radReal4 r * s)).comp s hlin).const_mul
        ((B_SUB : ℝ) * radCoeffSign4 r * radReal4 r)
      simpa [Function.comp_def, pow_two, mul_assoc, mul_left_comm, mul_comm] using hc)
  exact hj2.add hsum

private lemma sumCurvMaxUb4_eq (rs : List RadiusEntry4) (acc : Nat) :
    (sumCurvMaxUb4 rs acc : ℝ) = (acc : ℝ) + (rs.map fun r => (r.curvMaxUb : ℝ)).sum := by
  induction rs generalizing acc with
  | nil => simp [sumCurvMaxUb4]
  | cons r rest ih =>
    unfold sumCurvMaxUb4
    have hble0 : ∀ n : Nat, Nat.ble 0 n = true := fun n => Nat.ble_eq.mpr (Nat.zero_le n)
    simp only [hble0, ↓reduceIte, nat_add_def, ih, Nat.cast_add, List.map_cons, List.sum_cons]
    ring

private lemma radii_curvMax_bound {rs : List RadiusEntry4} (hrs : ∀ r ∈ rs, RadiusSound4 r) (s : ℝ) :
    |(rs.map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
      omega4Deriv2 (radReal4 r * s)).sum| ≤
    (rs.map fun r => (r.curvMaxUb : ℝ)).sum := by
  induction rs with
  | nil => simp
  | cons r rest ih =>
    have hRS := hrs r List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    have hterm : |(B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
        omega4Deriv2 (radReal4 r * s)| ≤ (r.curvMaxUb : ℝ) := by
      have hc : |radCoeffSign4 r| = (r.dMag : ℝ) := by
        unfold radCoeffSign4 entrySignReal4; cases r.dPos <;> simp
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by unfold B_SUB; positivity), hc,
        abs_of_nonneg (sq_nonneg _)]
      calc (B_SUB : ℝ) * (r.dMag : ℝ) * (radReal4 r) ^ 2 * |omega4Deriv2 (radReal4 r * s)|
        _ ≤ (B_SUB : ℝ) * (r.dMag : ℝ) * (radReal4 r) ^ 2 * (1 / 4) :=
            mul_le_mul_of_nonneg_left (abs_omega4Deriv2_le_quarter _) (by positivity)
        _ = (B_SUB : ℝ) * (r.dMag : ℝ) * (radReal4 r) ^ 2 / 4 := by ring
        _ ≤ (r.curvMaxUb : ℝ) := hRS.curvMax_ub
    exact (abs_add_le _ _).trans
      (add_le_add hterm (ih fun y hy => hrs y (List.mem_cons_of_mem r hy)))

private lemma single_radius_decay_curv_bound {r : RadiusEntry4} (hRS : RadiusSound4 r)
    {a s : ℝ} (ha_pos : 0 < a) (has : a ≤ s) (hge4 : 4 ≤ radReal4 r * a) :
    |(B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 * omega4Deriv2 (radReal4 r * s)| ≤
      (r.curvC1Ub : ℝ) / (a * Real.sqrt a) + (r.curvC2Ub : ℝ) / (a ^ 2 * Real.sqrt a) := by
  have hs_pos : 0 < s := ha_pos.trans_le has
  have hrs_ge4 : 4 ≤ radReal4 r * s :=
    hge4.trans (mul_le_mul_of_nonneg_left has hRS.rad_pos.le)
  have hdec := abs_omega4Deriv2_le_decay hrs_ge4
  have hc : |radCoeffSign4 r| = (r.dMag : ℝ) := by
    unfold radCoeffSign4 entrySignReal4; cases r.dPos <;> simp
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by unfold B_SUB; positivity), hc,
    abs_of_nonneg (sq_nonneg _)]
  have hsq_a_le : Real.sqrt a ≤ Real.sqrt s := Real.sqrt_le_sqrt has
  have hden1_le : a * Real.sqrt a ≤ s * Real.sqrt s :=
    mul_le_mul has hsq_a_le (Real.sqrt_nonneg a) hs_pos.le
  have hden2_le : a ^ 2 * Real.sqrt a ≤ s ^ 2 * Real.sqrt s :=
    mul_le_mul (pow_le_pow_left₀ ha_pos.le has 2) hsq_a_le (Real.sqrt_nonneg a) (sq_nonneg s)
  have hsplit_s : (radReal4 r * s) * Real.sqrt (radReal4 r * s) =
      (radReal4 r * Real.sqrt (radReal4 r)) * (s * Real.sqrt s) := by
    rw [Real.sqrt_mul hRS.rad_pos.le]; ring
  have hrr_pos : 0 < radReal4 r * Real.sqrt (radReal4 r) :=
    mul_pos hRS.rad_pos (Real.sqrt_pos.mpr hRS.rad_pos)
  have hss_pos : 0 < s * Real.sqrt s := mul_pos hs_pos (Real.sqrt_pos.mpr hs_pos)
  calc (B_SUB : ℝ) * (r.dMag : ℝ) * (radReal4 r) ^ 2 * |omega4Deriv2 (radReal4 r * s)|
    _ ≤ (B_SUB : ℝ) * (r.dMag : ℝ) * (radReal4 r) ^ 2 *
          ((2 + 6 / (radReal4 r * s)) / ((radReal4 r * s) * Real.sqrt (radReal4 r * s))) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = ((B_SUB : ℝ) * 2 * (r.dMag : ℝ) *
          ((radReal4 r) ^ 2 / (radReal4 r * Real.sqrt (radReal4 r)))) / (s * Real.sqrt s) +
        ((B_SUB : ℝ) * 6 * (r.dMag : ℝ) *
          (radReal4 r / (radReal4 r * Real.sqrt (radReal4 r)))) / (s ^ 2 * Real.sqrt s) := by
        rw [hsplit_s]
        field_simp [hRS.rad_pos.ne', hs_pos.ne', hrr_pos.ne', hss_pos.ne']
    _ ≤ (r.curvC1Ub : ℝ) / (s * Real.sqrt s) + (r.curvC2Ub : ℝ) / (s ^ 2 * Real.sqrt s) :=
        add_le_add (div_le_div_of_nonneg_right hRS.curvC1_ub hss_pos.le)
          (div_le_div_of_nonneg_right hRS.curvC2_ub (by positivity))
    _ ≤ (r.curvC1Ub : ℝ) / (a * Real.sqrt a) + (r.curvC2Ub : ℝ) / (a ^ 2 * Real.sqrt a) :=
        add_le_add
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos ha_pos (Real.sqrt_pos.mpr ha_pos))
            hden1_le)
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (mul_pos (pow_pos ha_pos 2) (Real.sqrt_pos.mpr ha_pos)) hden2_le)

private lemma evalRadiiCurvUb_sound {loNum sqrtLo24 : Nat}
    (hlo1 : 1 ≤ loNum) (hs1 : 1 ≤ sqrtLo24)
    (hsq_lo : (sqrtLo24 : ℝ) ≤ (SHIFT28 : ℝ) * Real.sqrt ((loNum : ℝ) / 256))
    {s : ℝ} (has : (loNum : ℝ) / 256 ≤ s) :
    ∀ (rs : List RadiusEntry4) (_hrs : ∀ r ∈ rs, RadiusSound4 r) (acc : Nat),
      (acc : ℝ) + |(rs.map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
        omega4Deriv2 (radReal4 r * s)).sum| ≤
      (evalRadiiCurvUb (loNum * loNum) (loNum * sqrtLo24) ((loNum * loNum) * sqrtLo24) rs acc : ℝ)
  | [], _, acc => by simp [evalRadiiCurvUb]
  | r :: rest, hrs, acc => by
    have hRS := hrs r List.mem_cons_self
    have hrs' : ∀ x ∈ rest, RadiusSound4 x := fun x hx => hrs x (List.mem_cons_of_mem r hx)
    unfold evalRadiiCurvUb
    have hble0 : ∀ n : Nat, Nat.ble 0 n = true := fun n => Nat.ble_eq.mpr (Nat.zero_le n)
    simp only [hble0, ↓reduceIte, nat_add_def]
    have ih := evalRadiiCurvUb_sound hlo1 hs1 hsq_lo has rest hrs'
    let a : ℝ := (loNum : ℝ) / 256
    have ha_pos : 0 < a := div_pos (by exact_mod_cast (by omega : 0 < loNum)) (by norm_num)
    have hmax_term : |(B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
        omega4Deriv2 (radReal4 r * s)| ≤ (r.curvMaxUb : ℝ) := by
      simpa using radii_curvMax_bound (rs := [r]) (by simpa using hRS) s
    let term : Nat :=
      if Nat.ble (Nat.mul 1048576 r.r2Den) (Nat.mul r.r2Num (loNum * loNum)) then
        let dec := (cdivNat (Nat.mul r.curvC1Ub SHIFT36) (loNum * sqrtLo24)) +
                   (cdivNat (Nat.mul r.curvC2Ub SHIFT44) ((loNum * loNum) * sqrtLo24))
        if Nat.ble dec r.curvMaxUb then dec else r.curvMaxUb
      else r.curvMaxUb
    have hterm_le :
        |(B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 * omega4Deriv2 (radReal4 r * s)| ≤
        (term : ℝ) := by
      dsimp only [term]
      by_cases hb : Nat.ble (Nat.mul 1048576 r.r2Den) (Nat.mul r.r2Num (loNum * loNum)) = true
      · simp only [hb, ↓reduceIte]
        have hge4 : 4 ≤ radReal4 r * a := by
          have hbR : 1048576 * (r.r2Den : ℝ) ≤ (r.r2Num : ℝ) * ((loNum : ℝ) * (loNum : ℝ)) := by
            have := Nat.ble_eq.mp hb; simp only [nat_mul_def] at this; exact_mod_cast this
          have hdenR : (0 : ℝ) < (r.r2Den : ℝ) := by
            exact_mod_cast (Nat.pos_of_ne_zero (by have := hRS.r2Den_pos; omega))
          have hsq4 : (4 : ℝ) ^ 2 ≤ (radReal4 r * a) ^ 2 := by
            dsimp [a]; rw [mul_pow, hRS.rad_sq, div_pow, div_mul_div_comm,
              le_div_iff₀ (by positivity)]
            linarith
          nlinarith [mul_pos hRS.rad_pos ha_pos]
        have hdec_real := single_radius_decay_curv_bound hRS ha_pos has hge4
        have hden1_le : ((loNum * sqrtLo24 : Nat) : ℝ) ≤ (SHIFT36 : ℝ) * (a * Real.sqrt a) := by
          have hm := mul_le_mul_of_nonneg_left hsq_lo (Nat.cast_nonneg loNum)
          have heq : (loNum : ℝ) * ((SHIFT28 : ℝ) * Real.sqrt ((loNum : ℝ) / 256)) =
              (SHIFT36 : ℝ) * (a * Real.sqrt a) := by
            dsimp [a]; unfold SHIFT28 SHIFT36; norm_num; ring
          rw [Nat.cast_mul loNum sqrtLo24]; linarith
        have hden2_le : (((loNum * loNum) * sqrtLo24 : Nat) : ℝ) ≤
            (SHIFT44 : ℝ) * (a ^ 2 * Real.sqrt a) := by
          have hm := mul_le_mul_of_nonneg_left hsq_lo (Nat.cast_nonneg (loNum * loNum))
          have heq : ((loNum * loNum : Nat) : ℝ) * ((SHIFT28 : ℝ) * Real.sqrt ((loNum : ℝ) / 256)) =
              (SHIFT44 : ℝ) * (a ^ 2 * Real.sqrt a) := by
            dsimp [a]; unfold SHIFT28 SHIFT44; push_cast; norm_num; ring
          rw [Nat.cast_mul (loNum * loNum) sqrtLo24]; linarith
        have hden1_pos : (0 : ℝ) < ((loNum * sqrtLo24 : Nat) : ℝ) := by
          exact_mod_cast (Nat.mul_pos (by omega) (by omega))
        have hden2_pos : (0 : ℝ) < (((loNum * loNum) * sqrtLo24 : Nat) : ℝ) := by
          exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
        have hc1 : (r.curvC1Ub : ℝ) / (a * Real.sqrt a) ≤
            (cdivNat (Nat.mul r.curvC1Ub SHIFT36) (loNum * sqrtLo24) : ℝ) := by
          have hsh : (SHIFT36 : ℝ) ≠ 0 := by unfold SHIFT36; norm_num
          calc (r.curvC1Ub : ℝ) / (a * Real.sqrt a)
            _ = ((r.curvC1Ub : ℝ) * (SHIFT36 : ℝ)) / ((SHIFT36 : ℝ) * (a * Real.sqrt a)) := by
                field_simp [hsh]
            _ ≤ ((Nat.mul r.curvC1Ub SHIFT36 : Nat) : ℝ) / ((loNum * sqrtLo24 : Nat) : ℝ) := by
                rw [show Nat.mul r.curvC1Ub SHIFT36 = r.curvC1Ub * SHIFT36 from rfl,
                  Nat.cast_mul r.curvC1Ub SHIFT36]
                exact div_le_div_of_nonneg_left (by positivity) hden1_pos hden1_le
            _ ≤ _ := cdivNat_ge _ (Nat.mul_le_mul hlo1 hs1)
        have hc2 : (r.curvC2Ub : ℝ) / (a ^ 2 * Real.sqrt a) ≤
            (cdivNat (Nat.mul r.curvC2Ub SHIFT44) ((loNum * loNum) * sqrtLo24) : ℝ) := by
          have hsh : (SHIFT44 : ℝ) ≠ 0 := by unfold SHIFT44; norm_num
          calc (r.curvC2Ub : ℝ) / (a ^ 2 * Real.sqrt a)
            _ = ((r.curvC2Ub : ℝ) * (SHIFT44 : ℝ)) / ((SHIFT44 : ℝ) * (a ^ 2 * Real.sqrt a)) := by
                field_simp [hsh]
            _ ≤ ((Nat.mul r.curvC2Ub SHIFT44 : Nat) : ℝ) /
                  (((loNum * loNum) * sqrtLo24 : Nat) : ℝ) := by
                rw [show Nat.mul r.curvC2Ub SHIFT44 = r.curvC2Ub * SHIFT44 from rfl,
                  Nat.cast_mul r.curvC2Ub SHIFT44]
                exact div_le_div_of_nonneg_left (by positivity) hden2_pos hden2_le
            _ ≤ _ := cdivNat_ge _ (Nat.mul_le_mul (Nat.mul_le_mul hlo1 hlo1) hs1)
        by_cases hdm :
            Nat.ble (cdivNat (Nat.mul r.curvC1Ub SHIFT36) (loNum * sqrtLo24) +
              cdivNat (Nat.mul r.curvC2Ub SHIFT44) ((loNum * loNum) * sqrtLo24)) r.curvMaxUb = true
        · simp only [hdm, ↓reduceIte, Nat.cast_add]; linarith
        · have hdmf := Bool.eq_false_iff.mpr hdm
          simp only [hdmf, Bool.false_eq_true, ↓reduceIte]; exact hmax_term
      · have hbf := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; exact hmax_term
    simp only [List.map_cons, List.sum_cons]
    calc (acc : ℝ) + |(B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
            omega4Deriv2 (radReal4 r * s) +
          (rest.map fun x => (B_SUB : ℝ) * radCoeffSign4 x * (radReal4 x) ^ 2 *
            omega4Deriv2 (radReal4 x * s)).sum|
      _ ≤ (acc : ℝ) + |(B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
            omega4Deriv2 (radReal4 r * s)| +
          |(rest.map fun x => (B_SUB : ℝ) * radCoeffSign4 x * (radReal4 x) ^ 2 *
            omega4Deriv2 (radReal4 x * s)).sum| := by
          linarith [abs_add_le
            ((B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 * omega4Deriv2 (radReal4 r * s))
            ((rest.map fun x => (B_SUB : ℝ) * radCoeffSign4 x * (radReal4 x) ^ 2 *
              omega4Deriv2 (radReal4 x * s)).sum)]
      _ ≤ ((acc + term : Nat) : ℝ) +
          |(rest.map fun x => (B_SUB : ℝ) * radCoeffSign4 x * (radReal4 x) ^ 2 *
            omega4Deriv2 (radReal4 x * s)).sum| := by
          rw [Nat.cast_add]; linarith [hterm_le]
      _ ≤ _ := ih (acc + term)

private lemma sumCurvC1C2_dropped_bound {rs : List RadiusEntry4} (hrs : ∀ r ∈ rs, RadiusSound4 r)
    {a s : ℝ} (ha_pos : 0 < a) (has : a ≤ s) (hge4 : ∀ r ∈ rs, 4 ≤ radReal4 r * a) :
    |(rs.map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
      omega4Deriv2 (radReal4 r * s)).sum| ≤
    (sumCurvC1Ub4 rs : ℝ) / (a * Real.sqrt a) + (sumCurvC2Ub4 rs : ℝ) / (a ^ 2 * Real.sqrt a) := by
  induction rs with
  | nil => simp [sumCurvC1Ub4, sumCurvC2Ub4]
  | cons r rest ih =>
    simp only [List.map_cons, List.sum_cons, sumCurvC1Ub4, sumCurvC2Ub4, nat_add_def, Nat.cast_add]
    have h1 := single_radius_decay_curv_bound (hrs r List.mem_cons_self) ha_pos has
      (hge4 r List.mem_cons_self)
    have h2 := ih (fun x hx => hrs x (List.mem_cons_of_mem r hx))
      (fun x hx => hge4 x (List.mem_cons_of_mem r hx))
    calc |(B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 * omega4Deriv2 (radReal4 r * s) +
          (rest.map fun x => (B_SUB : ℝ) * radCoeffSign4 x * (radReal4 x) ^ 2 *
            omega4Deriv2 (radReal4 x * s)).sum|
      _ ≤ _ := abs_add_le _ _
      _ ≤ ((r.curvC1Ub : ℝ) / (a * Real.sqrt a) + (r.curvC2Ub : ℝ) / (a ^ 2 * Real.sqrt a)) +
          ((sumCurvC1Ub4 rest : ℝ) / (a * Real.sqrt a) +
            (sumCurvC2Ub4 rest : ℝ) / (a ^ 2 * Real.sqrt a)) := add_le_add h1 h2
      _ = ((r.curvC1Ub : ℝ) + (sumCurvC1Ub4 rest : ℝ)) / (a * Real.sqrt a) +
          ((r.curvC2Ub : ℝ) + (sumCurvC2Ub4 rest : ℝ)) / (a ^ 2 * Real.sqrt a) := by ring

theorem evalCurvatureUb_sound {hdr : GlobalCertHeader4} {rads : List RadiusEntry4} {ts : TierSpec4}
    (hrads : ∀ r ∈ rads, RadiusSound4 r)
    (hts : checkTierSpec4 rads.length rads ts = true)
    {loNum sqrtLo24 : Nat}
    (hmin : ts.minLoNum ≤ loNum)
    (hzero_full : ts.keepCount = rads.length ∨ 1 ≤ loNum)
    (hsq : checkSqrt24 loNum sqrtLo24 = true)
    {s : ℝ} (has : (loNum : ℝ) / 256 ≤ s) :
    |radialProfileDeriv2 hdr rads s| ≤
      (evalCurvatureUb hdr.twoDAbsNum (rads.take ts.keepCount)
        ts.remCurvC1Ub ts.remCurvC2Ub loNum sqrtLo24 : ℝ) := by
  unfold checkTierSpec4 at hts
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, listDropNat_eq, nat_mul_def] at hts
  rcases hts with ⟨⟨⟨⟨⟨_, hkeep_or⟩, hdrop4⟩, _⟩, hremC1⟩, hremC2⟩
  unfold evalCurvatureUb
  by_cases h0 : (Nat.beq loNum 0 || Nat.beq sqrtLo24 0) = true
  · simp only [h0, ↓reduceIte, nat_mul_def]
    have hlo0 : loNum = 0 := by
      rcases Bool.or_eq_true_iff.mp h0 with h1 | h2
      · exact Nat.beq_eq.mp h1
      · have hs0 : sqrtLo24 = 0 := Nat.beq_eq.mp h2
        rcases checkSqrt24_sound hsq with ⟨_, hsq_hi⟩
        rw [hs0, Nat.cast_zero, zero_add] at hsq_hi
        by_contra hne
        have ht1 : (1 : ℝ) ≤ (loNum : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne)
        have hsq_ge : (1 / 16 : ℝ) ≤ Real.sqrt ((loNum : ℝ) / 256) := by
          have : (1 / 16 : ℝ) ^ 2 ≤ (Real.sqrt ((loNum : ℝ) / 256)) ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]; linarith
          nlinarith [Real.sqrt_nonneg ((loNum : ℝ) / 256)]
        unfold SHIFT28 at hsq_hi; linarith
    have hfull : ts.keepCount = rads.length := hzero_full.resolve_right (by omega)
    rw [hfull, List.take_length, sumCurvMaxUb4_eq]
    unfold radialProfileDeriv2
    have hj2 : |-((B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ)) * besselJ2Deriv2 s| ≤
        ((B_SUB * hdr.twoDAbsNum : Nat) : ℝ) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), Nat.cast_mul]
      exact mul_le_of_le_one_right (by positivity) (abs_besselJ2Deriv2_le_one s)
    exact (abs_add_le _ _).trans (add_le_add hj2 (radii_curvMax_bound hrads s))
  · have h0f := Bool.eq_false_iff.mpr h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte, nat_mul_def, nat_add_def]
    have hlo1 : 1 ≤ loNum := by
      by_contra hlt; have : loNum = 0 := by omega
      exact h0 (by simp [this])
    have hs1 : 1 ≤ sqrtLo24 := by
      by_contra hlt; have : sqrtLo24 = 0 := by omega
      exact h0 (by simp [this])
    let a : ℝ := (loNum : ℝ) / 256
    have ha_pos : 0 < a := div_pos (by exact_mod_cast (by omega : 0 < loNum)) (by norm_num)
    have hs_pos : 0 < s := ha_pos.trans_le has
    rcases checkSqrt24_sound hsq with ⟨hsq_lo, _⟩
    -- 1. Bound J2'' term
    have hj2_bnd : |-((B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ)) * besselJ2Deriv2 s| ≤
        ((if Nat.ble 1024 loNum then
            cdivNat (B_SUB * hdr.twoDAbsNum * (loNum + 256) * SHIFT28) (loNum * sqrtLo24)
          else B_SUB * hdr.twoDAbsNum : Nat) : ℝ) := by
      by_cases h1024 : Nat.ble 1024 loNum = true
      · simp only [h1024, ↓reduceIte]
        have ha4 : 4 ≤ a := by
          have : (1024 : ℝ) ≤ (loNum : ℝ) := by exact_mod_cast (Nat.ble_eq.mp h1024)
          dsimp [a]; linarith
        have hs4 : 4 ≤ s := ha4.trans has
        have hdec := abs_besselJ2Deriv2_le_decay hs4
        have hmono : (1 + 1 / s) / Real.sqrt s ≤ (1 + 1 / a) / Real.sqrt a := by
          have h1 : 1 + 1 / s ≤ 1 + 1 / a := add_le_add le_rfl (one_div_le_one_div_of_le ha_pos has)
          exact div_le_div₀ (by positivity) h1 (Real.sqrt_pos.mpr ha_pos) (Real.sqrt_le_sqrt has)
        have hden_le : ((loNum * sqrtLo24 : Nat) : ℝ) ≤ (loNum : ℝ) * ((SHIFT28 : ℝ) * Real.sqrt a) := by
          push_cast; exact mul_le_mul_of_nonneg_left hsq_lo (Nat.cast_nonneg _)
        have hden_pos : (0 : ℝ) < ((loNum * sqrtLo24 : Nat) : ℝ) := by
          exact_mod_cast (Nat.mul_pos (by omega) (by omega))
        have hsh : (SHIFT28 : ℝ) ≠ 0 := by unfold SHIFT28; norm_num
        have hlo_ne : (loNum : ℝ) ≠ 0 := by positivity
        have hsqa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        calc (B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ) * |besselJ2Deriv2 s|
          _ ≤ (B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ) * ((1 + 1 / a) / Real.sqrt a) :=
              mul_le_mul_of_nonneg_left (hdec.trans hmono) (by positivity)
          _ = (((B_SUB * hdr.twoDAbsNum * (loNum + 256) * SHIFT28 : Nat) : ℝ)) /
                ((loNum : ℝ) * ((SHIFT28 : ℝ) * Real.sqrt a)) := by
              dsimp [a]; push_cast; field_simp [hsh, hlo_ne, hsqa_ne]
          _ ≤ (((B_SUB * hdr.twoDAbsNum * (loNum + 256) * SHIFT28 : Nat) : ℝ)) /
                ((loNum * sqrtLo24 : Nat) : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
          _ ≤ _ := cdivNat_ge _ (Nat.mul_le_mul hlo1 hs1)
      · have h1024f := Bool.eq_false_iff.mpr h1024
        simp only [h1024f, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (abs_besselJ2Deriv2_le_one s)
    -- 2. Bound dropped radii curvature
    have hrs_pref : ∀ r ∈ rads.take ts.keepCount, RadiusSound4 r :=
      fun r hr => hrads r (List.mem_of_mem_take hr)
    have hrs_drop : ∀ r ∈ rads.drop ts.keepCount, RadiusSound4 r :=
      fun r hr => hrads r (List.mem_of_mem_drop hr)
    have hge4_drop : ∀ r ∈ rads.drop ts.keepCount, 4 ≤ radReal4 r * a :=
      fun r hr => checkAllDroppedGe4_sound hrs_drop hdrop4 r hr a
        (div_le_div_of_nonneg_right (by exact_mod_cast hmin) (by norm_num))
    have hdrop_curv := sumCurvC1C2_dropped_bound hrs_drop ha_pos has hge4_drop
    rw [← hremC1, ← hremC2] at hdrop_curv
    have hden1_le : ((loNum * sqrtLo24 : Nat) : ℝ) ≤ (SHIFT36 : ℝ) * (a * Real.sqrt a) := by
      have hm := mul_le_mul_of_nonneg_left hsq_lo (Nat.cast_nonneg loNum)
      have heq : (loNum : ℝ) * ((SHIFT28 : ℝ) * Real.sqrt ((loNum : ℝ) / 256)) =
          (SHIFT36 : ℝ) * (a * Real.sqrt a) := by
        dsimp [a]; unfold SHIFT28 SHIFT36; norm_num; ring
      rw [Nat.cast_mul loNum sqrtLo24]; linarith
    have hden2_le : (((loNum * loNum) * sqrtLo24 : Nat) : ℝ) ≤
        (SHIFT44 : ℝ) * (a ^ 2 * Real.sqrt a) := by
      have hm := mul_le_mul_of_nonneg_left hsq_lo (Nat.cast_nonneg (loNum * loNum))
      have heq : ((loNum * loNum : Nat) : ℝ) * ((SHIFT28 : ℝ) * Real.sqrt ((loNum : ℝ) / 256)) =
          (SHIFT44 : ℝ) * (a ^ 2 * Real.sqrt a) := by
        dsimp [a]; unfold SHIFT28 SHIFT44; push_cast; norm_num; ring
      rw [Nat.cast_mul (loNum * loNum) sqrtLo24]; linarith
    have hden1_pos : (0 : ℝ) < ((loNum * sqrtLo24 : Nat) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (by omega) (by omega))
    have hden2_pos : (0 : ℝ) < (((loNum * loNum) * sqrtLo24 : Nat) : ℝ) := by
      exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    have hrem_le :
        (ts.remCurvC1Ub : ℝ) / (a * Real.sqrt a) + (ts.remCurvC2Ub : ℝ) / (a ^ 2 * Real.sqrt a) ≤
        ((cdivNat (ts.remCurvC1Ub * SHIFT36) (loNum * sqrtLo24) +
          cdivNat (ts.remCurvC2Ub * SHIFT44) ((loNum * loNum) * sqrtLo24) : Nat) : ℝ) := by
      rw [Nat.cast_add]
      have hsh1 : (SHIFT36 : ℝ) ≠ 0 := by unfold SHIFT36; norm_num
      have hsh2 : (SHIFT44 : ℝ) ≠ 0 := by unfold SHIFT44; norm_num
      refine add_le_add ?_ ?_
      · calc (ts.remCurvC1Ub : ℝ) / (a * Real.sqrt a)
          _ = ((ts.remCurvC1Ub * SHIFT36 : Nat) : ℝ) / ((SHIFT36 : ℝ) * (a * Real.sqrt a)) := by
              push_cast; field_simp [hsh1]
          _ ≤ ((ts.remCurvC1Ub * SHIFT36 : Nat) : ℝ) / ((loNum * sqrtLo24 : Nat) : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hden1_pos hden1_le
          _ ≤ _ := cdivNat_ge _ (Nat.mul_le_mul hlo1 hs1)
      · calc (ts.remCurvC2Ub : ℝ) / (a ^ 2 * Real.sqrt a)
          _ = ((ts.remCurvC2Ub * SHIFT44 : Nat) : ℝ) /
                ((SHIFT44 : ℝ) * (a ^ 2 * Real.sqrt a)) := by
              push_cast; field_simp [hsh2]
          _ ≤ ((ts.remCurvC2Ub * SHIFT44 : Nat) : ℝ) /
                (((loNum * loNum) * sqrtLo24 : Nat) : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hden2_pos hden2_le
          _ ≤ _ := cdivNat_ge _ (Nat.mul_le_mul (Nat.mul_le_mul hlo1 hlo1) hs1)
    have hpref_loop := evalRadiiCurvUb_sound hlo1 hs1 hsq_lo has (rads.take ts.keepCount) hrs_pref
      ((if Nat.ble 1024 loNum then
          cdivNat (B_SUB * hdr.twoDAbsNum * (loNum + 256) * SHIFT28) (loNum * sqrtLo24)
        else B_SUB * hdr.twoDAbsNum) +
       (cdivNat (ts.remCurvC1Ub * SHIFT36) (loNum * sqrtLo24) +
        cdivNat (ts.remCurvC2Ub * SHIFT44) ((loNum * loNum) * sqrtLo24)))
    have hsplit :
        (rads.map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
          omega4Deriv2 (radReal4 r * s)).sum =
        ((rads.take ts.keepCount).map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
          omega4Deriv2 (radReal4 r * s)).sum +
        ((rads.drop ts.keepCount).map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
          omega4Deriv2 (radReal4 r * s)).sum := by
      conv_lhs => rw [← List.take_append_drop ts.keepCount rads]
      rw [List.map_append, List.sum_append]
    refine le_trans ?_ hpref_loop
    unfold radialProfileDeriv2
    rw [hsplit, Nat.cast_add]
    calc |-((B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ)) * besselJ2Deriv2 s +
          (((rads.take ts.keepCount).map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
              omega4Deriv2 (radReal4 r * s)).sum +
           ((rads.drop ts.keepCount).map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
              omega4Deriv2 (radReal4 r * s)).sum)|
      _ ≤ |-((B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ)) * besselJ2Deriv2 s| +
          (((rads.take ts.keepCount).map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
              omega4Deriv2 (radReal4 r * s)).sum |> abs) +
          (((rads.drop ts.keepCount).map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
              omega4Deriv2 (radReal4 r * s)).sum |> abs) := by
          have h1 := abs_add_le (-((B_SUB : ℝ) * (hdr.twoDAbsNum : ℝ)) * besselJ2Deriv2 s)
            (((rads.take ts.keepCount).map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
              omega4Deriv2 (radReal4 r * s)).sum +
             ((rads.drop ts.keepCount).map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
              omega4Deriv2 (radReal4 r * s)).sum)
          have h2 := abs_add_le
            (((rads.take ts.keepCount).map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
              omega4Deriv2 (radReal4 r * s)).sum)
            (((rads.drop ts.keepCount).map fun r => (B_SUB : ℝ) * radCoeffSign4 r * (radReal4 r) ^ 2 *
              omega4Deriv2 (radReal4 r * s)).sum)
          linarith
      _ ≤ _ := by linarith [hj2_bnd, hdrop_curv, hrem_le]

/-! ## Section 5: `checkChainLoop` and `checkDyadicChain` Master Soundness -/

theorem checkChainLoop_sound {hdr : GlobalCertHeader4} {rads : List RadiusEntry4} {ts : TierSpec4}
    (hrads : ∀ r ∈ rads, RadiusSound4 r)
    (hts : checkTierSpec4 rads.length rads ts = true)
    {endNum : Nat} :
    ∀ (steps : List (Nat × Nat)) {curNum curSqrt24 : Nat} {curLb : SInt},
      ts.minLoNum ≤ curNum →
      (ts.keepCount = rads.length ∨ 1 ≤ curNum) →
      checkSqrt24 curNum curSqrt24 = true →
      curLb.neg = false →
      curLb.toReal ≤ radialProfileScaled hdr rads ((curNum : ℝ) / 256) →
      checkChainLoop hdr.c0Num hdr.twoDAbsNum (rads.take ts.keepCount)
        ts.remW32Ub ts.remCurvC1Ub ts.remCurvC2Ub
        curNum curSqrt24 curLb endNum steps = true →
      (curNum ≤ endNum ∧
       ∀ t ∈ Set.Icc ((curNum : ℝ) / 256) ((endNum : ℝ) / 256),
         0 ≤ radialProfileScaled hdr rads t)
  | [], curNum, _, curLb, _, _, _, hneg0, hcurLb, hloop => by
    simp only [checkChainLoop, Nat.beq_eq] at hloop
    subst hloop
    refine ⟨le_rfl, fun t ht => ?_⟩
    have hteq : t = (curNum : ℝ) / 256 := le_antisymm ht.2 ht.1
    rw [hteq]
    have hlb_nn : 0 ≤ curLb.toReal := by
      unfold SInt.toReal; rw [hneg0]; simp
    exact hlb_nn.trans hcurLb
  | (nextNum, nextSqrt24) :: rest, curNum, curSqrt24, curLb,
      hmin, hzf, hsq_cur, hneg_cur, hcurLb, hloop => by
    unfold checkChainLoop at hloop
    by_cases hg1 : (Nat.ble (Nat.add curNum 1) nextNum && Nat.ble nextNum T_TAIL_NUM &&
        checkSqrt24 nextNum nextSqrt24) = true
    · simp only [hg1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hloop
      have hg1' := hg1
      simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_def] at hg1'
      rcases hg1' with ⟨⟨hcur_lt, hnext_ub⟩, hsq_next⟩
      cases hnext_eval : evalEndpointLb hdr.c0Num hdr.twoDAbsNum (rads.take ts.keepCount)
        ts.remW32Ub nextNum nextSqrt24 with
      | mk okNext nextLb =>
        rw [hnext_eval] at hloop; dsimp only at hloop
        by_cases hg2 : (!okNext || curLb.neg || nextLb.neg) = true
        · simp [hg2] at hloop
        · simp only [hg2, Bool.false_eq_true, ↓reduceIte] at hloop
          have hg2' : okNext = true ∧ nextLb.neg = false := by
            revert hg2; cases okNext <;> cases nextLb.neg <;> simp [hneg_cur]
          let curv := evalCurvatureUb hdr.twoDAbsNum (rads.take ts.keepCount)
            ts.remCurvC1Ub ts.remCurvC2Ub curNum curSqrt24
          let w := nextNum - curNum
          let err := cdivNat (curv * (w * w)) 524288
          by_cases hg3 : (Nat.ble (err + 1) curLb.mag && Nat.ble (err + 1) nextLb.mag) = true
          · simp only [nat_sub_def, nat_mul_def, nat_add_def] at hloop
            change (if !(Nat.ble (err + 1) curLb.mag && Nat.ble (err + 1) nextLb.mag) then false else _) = true at hloop
            simp only [hg3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hloop
            have hnextLb := evalEndpointLb_sound hrads hts (by omega) (Or.inr (by omega))
              hsq_next hnext_eval hg2'.1
            have ⟨hend_le, hrest_pos⟩ := checkChainLoop_sound hrads hts rest
              (by omega) (Or.inr (by omega)) hsq_next hg2'.2 hnextLb hloop
            refine ⟨by omega, fun t ht => ?_⟩
            by_cases hmid : t ≤ (nextNum : ℝ) / 256
            · -- Apply Rolle second-derivative lower bound on [curNum/256, nextNum/256]
              let a : ℝ := (curNum : ℝ) / 256
              let b : ℝ := (nextNum : ℝ) / 256
              have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast (by omega : curNum ≤ nextNum)) (by norm_num)
              have hrolle := le_of_second_deriv_bound (f := radialProfileScaled hdr rads)
                (f' := radialProfileDeriv1 hdr rads) (f'' := radialProfileDeriv2 hdr rads)
                (M := (curv : ℝ)) hab (Nat.cast_nonneg curv)
                (fun s _ => hasDerivAt_radialProfileScaled hdr rads s)
                (fun s _ => hasDerivAt_radialProfileDeriv1 hdr rads s)
                (fun s hs => evalCurvatureUb_sound hrads hts hmin hzf hsq_cur hs.1.le)
                ⟨ht.1, hmid⟩
              have herr_ge : (curv : ℝ) * (b - a) ^ 2 / 8 ≤ (err : ℝ) := by
                have hw_eq : b - a = (w : ℝ) / 256 := by
                  dsimp [a, b, w]; rw [Nat.cast_sub (by omega : curNum ≤ nextNum)]; ring
                rw [hw_eq]
                have hq : (curv : ℝ) * ((w : ℝ) / 256) ^ 2 / 8 =
                    ((curv * (w * w) : Nat) : ℝ) / 524288 := by push_cast; ring
                rw [hq]; exact cdivNat_ge _ (by norm_num)
              have hg3' := hg3
              simp only [Bool.and_eq_true, Nat.ble_eq] at hg3'
              have hcur_ge : (err : ℝ) + 1 ≤ curLb.toReal := by
                unfold SInt.toReal; rw [hneg_cur]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact_mod_cast hg3'.1
              have hnext_ge : (err : ℝ) + 1 ≤ nextLb.toReal := by
                unfold SInt.toReal; rw [hg2'.2]; simp only [Bool.false_eq_true, ↓reduceIte]
                exact_mod_cast hg3'.2
              have hmin_ge : (err : ℝ) + 1 ≤
                  min (radialProfileScaled hdr rads a) (radialProfileScaled hdr rads b) :=
                le_min (hcur_ge.trans hcurLb) (hnext_ge.trans hnextLb)
              linarith
            · exact hrest_pos t ⟨le_of_not_ge hmid, ht.2⟩
          · simp only [nat_sub_def, nat_mul_def, nat_add_def] at hloop
            change (if !(Nat.ble (err + 1) curLb.mag && Nat.ble (err + 1) nextLb.mag) then false else _) = true at hloop
            simp [hg3] at hloop
    · simp [hg1] at hloop

/-- Master soundness theorem for `checkDyadicChain`: any verified dyadic chain over
`[startNum / 256, endNum / 256]` certifies `0 ≤ radialProfileScaled hdr rads t` across that closed
interval. -/
theorem checkDyadicChain_sound {hdr : GlobalCertHeader4} {rads : List RadiusEntry4}
    {tiers : List TierSpec4}
    (hrads : ∀ r ∈ rads, RadiusSound4 r)
    (htiers : ∀ ts ∈ tiers, checkTierSpec4 rads.length rads ts = true)
    {tierIdx startNum startSqrt24 endNum : Nat} {steps : List (Nat × Nat)}
    (hchain : checkDyadicChain hdr rads tiers tierIdx startNum startSqrt24 endNum steps = true) :
    ∀ t ∈ Set.Icc ((startNum : ℝ) / 256) ((endNum : ℝ) / 256),
      0 ≤ radialProfileScaled hdr rads t := by
  unfold checkDyadicChain at hchain
  rw [listNthNat_zero] at hchain
  cases hts_opt : tiers[tierIdx]? with
  | none => rw [hts_opt] at hchain; simp at hchain
  | some ts =>
    rw [hts_opt] at hchain; dsimp only at hchain
    have hts := htiers ts (List.mem_of_getElem? hts_opt)
    by_cases hokS :
        (Nat.ble startNum endNum && Nat.ble endNum T_TAIL_NUM &&
         Nat.ble ts.minLoNum startNum &&
         (Nat.beq ts.keepCount (listLenNat rads 0) || Nat.ble 1 startNum) &&
         checkSqrt24 startNum startSqrt24) = true
    · simp only [hokS, Bool.not_true, Bool.false_eq_true, ↓reduceIte, listTakeNat_eq] at hchain
      have hs' := hokS
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq,
        listLenNat_eq, Nat.add_zero] at hs'
      rcases hs' with ⟨⟨⟨⟨_, _⟩, hmin⟩, hzf⟩, hsq0⟩
      cases hev0 : evalEndpointLb hdr.c0Num hdr.twoDAbsNum (rads.take ts.keepCount)
        ts.remW32Ub startNum startSqrt24 with
      | mk ok0 startLb =>
        rw [hev0] at hchain; dsimp only at hchain
        by_cases hg0 : (!ok0 || startLb.neg) = true
        · simp [hg0] at hchain
        · simp only [hg0, Bool.false_eq_true, ↓reduceIte] at hchain
          have hg0' : ok0 = true ∧ startLb.neg = false := by
            revert hg0; cases ok0 <;> cases startLb.neg <;> simp
          have hlb0 := evalEndpointLb_sound hrads hts hmin hzf hsq0 hev0 hg0'.1
          exact (checkChainLoop_sound hrads hts steps hmin hzf hsq0 hg0'.2 hlb0 hchain).2
    · simp [hokS] at hchain

end

end TruthMines.UnitDistanceDensity4D
