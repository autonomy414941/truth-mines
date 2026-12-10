import TruthMines.RealGrothendieckConstant.PeriodicKernelTailCertificate

/-!
# Soundness of Pure-`Nat` Packed Ball Arithmetic and Certified Inner Wave Moments

This module establishes the real-analytic soundness of the packed 192-bit fixed-point complex ball
evaluator (`packCSR`, `unpackCSR`, `validCSR`, `cMulNat`, `trigNat12`, `accumSineNat`, `evalUbNat`)
from `PeriodicKernelTailCertificate` and connects `checkInner165 = true` to certified `L²(γ)`
bounds `integral_degListProd_sq_le` across all sixteen derivative monomials of `innerPeriodicWave`.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology BigOperators ENNReal NNReal

noncomputable section

private lemma and_mask64_eq_mod (b : ℕ) : b &&& mask64 = b % 18446744073709551616 := by
  have hm : mask64 = 2 ^ 64 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]

private lemma shiftRight_30_eq_div (b : ℕ) : b >>> 30 = b / tailScale := by
  rw [Nat.shiftRight_eq_div_pow]; rfl

private lemma shiftRight_64_eq_div (b : ℕ) : b >>> 64 = b / 18446744073709551616 := by
  rw [Nat.shiftRight_eq_div_pow]

private lemma shiftRight_128_eq_div (b : ℕ) :
    b >>> 128 = b / 340282366920938463463374607431768211456 := by
  rw [Nat.shiftRight_eq_div_pow]

private lemma shiftLeft_64_eq_mul (b : ℕ) : b <<< 64 = b * 18446744073709551616 := by
  rw [Nat.shiftLeft_eq]

private lemma shiftLeft_128_eq_mul (b : ℕ) :
    b <<< 128 = b * 340282366920938463463374607431768211456 := by
  rw [Nat.shiftLeft_eq]

lemma packCSR_components {cOff sOff r : ℕ}
    (hc : cOff < 18446744073709551616) (hs : sOff < 18446744073709551616) :
    (packCSR cOff sOff r) &&& mask64 = cOff ∧
    ((packCSR cOff sOff r) >>> 64) &&& mask64 = sOff ∧
    (packCSR cOff sOff r) >>> 128 = r := by
  unfold packCSR
  rw [and_mask64_eq_mod, shiftRight_64_eq_div, and_mask64_eq_mod, shiftRight_128_eq_div,
    shiftLeft_64_eq_mul, shiftLeft_128_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> omega

lemma unpackCSR_packCSR {cOff sOff r : ℕ}
    (hc : cOff < 18446744073709551616) (hs : sOff < 18446744073709551616) :
    unpackCSR (packCSR cOff sOff r) =
      (((cOff : ℤ) - (csrOff : ℤ)), ((sOff : ℤ) - (csrOff : ℤ)), r) := by
  rcases packCSR_components hc hs with ⟨h1, h2, h3⟩
  unfold unpackCSR
  rw [h1, h2, h3]

lemma validCSR_bounds {b : ℕ} (hv : validCSR b = true) :
    let c := b &&& mask64
    let s := (b >>> 64) &&& mask64
    let r := b >>> 128
    5 * tailScale ≤ c ∧ c ≤ 11 * tailScale ∧
    5 * tailScale ≤ s ∧ s ≤ 11 * tailScale ∧
    r ≤ tailScale := by
  unfold validCSR at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma cMulNatCore_algebra {c1 s1 r1 c2 s2 r2 : ℕ}
    (hc1_lo : 5 * tailScale ≤ c1) (hc1_hi : c1 ≤ 11 * tailScale)
    (hs1_lo : 5 * tailScale ≤ s1) (hs1_hi : s1 ≤ 11 * tailScale)
    (hc2_lo : 5 * tailScale ≤ c2) (hc2_hi : c2 ≤ 11 * tailScale)
    (hs2_lo : 5 * tailScale ≤ s2) (hs2_hi : s2 ≤ 11 * tailScale)
    (hvOut : validCSR (cMulNatCore c1 s1 r1 c2 s2 r2) = true) :
    unpackCSR (cMulNatCore c1 s1 r1 c2 s2 r2) =
      cMulBall (((c1 : ℤ) - (csrOff : ℤ)), ((s1 : ℤ) - (csrOff : ℤ)), r1)
               (((c2 : ℤ) - (csrOff : ℤ)), ((s2 : ℤ) - (csrOff : ℤ)), r2) := by
  unfold cMulNatCore at hvOut ⊢
  simp only [shiftRight_30_eq_div] at hvOut ⊢
  have hS : (tailScale : ℤ) = 1073741824 := rfl
  have hOff : (csrOff : ℤ) = 8589934592 := rfl
  have hOff2 : (csrOff2 : ℤ) = 73786976294838206464 := rfl
  have h4 : (fourOffS : ℤ) = 36893488147419103232 := rfl
  have h3 : (threeOff : ℤ) = 25769803776 := rfl
  have hc1_int : 5368709120 ≤ (c1 : ℤ) ∧ (c1 : ℤ) ≤ 11811160064 := by
    unfold tailScale at hc1_lo hc1_hi; constructor <;> exact_mod_cast (by assumption)
  have hs1_int : 5368709120 ≤ (s1 : ℤ) ∧ (s1 : ℤ) ≤ 11811160064 := by
    unfold tailScale at hs1_lo hs1_hi; constructor <;> exact_mod_cast (by assumption)
  have hc2_int : 5368709120 ≤ (c2 : ℤ) ∧ (c2 : ℤ) ≤ 11811160064 := by
    unfold tailScale at hc2_lo hc2_hi; constructor <;> exact_mod_cast (by assumption)
  have hs2_int : 5368709120 ≤ (s2 : ℤ) ∧ (s2 : ℤ) ≤ 11811160064 := by
    unfold tailScale at hs2_lo hs2_hi; constructor <;> exact_mod_cast (by assumption)
  set pRePos := c1 * c2 + csrOff2 + csrOff * (s1 + s2) + fourOffS
  set pReNeg := csrOff * (c1 + c2) + s1 * s2 + csrOff2
  set cnOff := (pRePos - pReNeg) / tailScale - threeOff
  set pImPos := c1 * s2 + s1 * c2 + 2 * csrOff2 + fourOffS
  set pImNeg := csrOff * (c1 + s2 + s1 + c2)
  set snOff := (pImPos - pImNeg) / tailScale - threeOff
  set ac1 := if c1 ≥ csrOff then c1 - csrOff else csrOff - c1
  set as1 := if s1 ≥ csrOff then s1 - csrOff else csrOff - s1
  set ac2 := if c2 ≥ csrOff then c2 - csrOff else csrOff - c2
  set as2 := if s2 ≥ csrOff then s2 - csrOff else csrOff - s2
  set err := r1 * (ac2 + as2 + 2 * r2) + r2 * (ac1 + as1)
  set rn := (0x3fffffff + err) / tailScale + 1
  have hid_re : (pRePos : ℤ) - (pReNeg : ℤ) =
      ((c1 : ℤ) - (csrOff : ℤ)) * ((c2 : ℤ) - (csrOff : ℤ)) -
      ((s1 : ℤ) - (csrOff : ℤ)) * ((s2 : ℤ) - (csrOff : ℤ)) +
      (4 * (csrOff : ℤ)) * (tailScale : ℤ) := by
    dsimp [pRePos, pReNeg]; rw [hS, hOff, hOff2, h4]; ring
  have hid_im : (pImPos : ℤ) - (pImNeg : ℤ) =
      ((c1 : ℤ) - (csrOff : ℤ)) * ((s2 : ℤ) - (csrOff : ℤ)) +
      ((s1 : ℤ) - (csrOff : ℤ)) * ((c2 : ℤ) - (csrOff : ℤ)) +
      (4 * (csrOff : ℤ)) * (tailScale : ℤ) := by
    dsimp [pImPos, pImNeg]; rw [hS, hOff, hOff2, h4]; ring
  have h_abs_le : ∀ {x : ℤ}, 5368709120 ≤ x ∧ x ≤ 11811160064 → |x - (csrOff : ℤ)| ≤ 3221225472 := by
    intro x ⟨hx1, hx2⟩; rw [hOff, abs_le]; constructor <;> omega
  have hprod_abs : ∀ {u v : ℤ}, |u| ≤ 3221225472 → |v| ≤ 3221225472 → |u * v| ≤ 10376293541461622784 := by
    intro u v hu hv
    rw [abs_mul]
    calc |u| * |v| ≤ 3221225472 * 3221225472 := mul_le_mul hu hv (abs_nonneg _) (by norm_num)
      _ = 10376293541461622784 := by norm_num
  have hmul_pos : ∀ {x y : ℤ}, 5368709120 ≤ x ∧ x ≤ 11811160064 → 5368709120 ≤ y ∧ y ≤ 11811160064 →
      x * y ≤ 139503502057428484096 := by
    intro x y ⟨_, hx2⟩ ⟨hy1, hy2⟩
    calc x * y ≤ 11811160064 * 11811160064 := mul_le_mul hx2 hy2 (by omega) (by norm_num)
      _ = 139503502057428484096 := by norm_num
  have hre_bounds : 0 ≤ (pRePos : ℤ) - (pReNeg : ℤ) ∧
      (pRePos : ℤ) < 18446744073709551616 * (tailScale : ℤ) := by
    constructor
    · have hp1 := abs_le.mp (hprod_abs (h_abs_le hc1_int) (h_abs_le hc2_int))
      have hp2 := abs_le.mp (hprod_abs (h_abs_le hs1_int) (h_abs_le hs2_int))
      have h4off : (4 * (csrOff : ℤ)) * (tailScale : ℤ) = 36893488147419103232 := by
        rw [hOff, hS]; norm_num
      rw [hid_re, h4off]; linarith
    · have hm1 := hmul_pos hc1_int hc2_int
      dsimp [pRePos]; rw [hS, hOff, hOff2, h4]; linarith [hs1_int.2, hs2_int.2]
  have him_bounds : 0 ≤ (pImPos : ℤ) - (pImNeg : ℤ) ∧
      (pImPos : ℤ) < 18446744073709551616 * (tailScale : ℤ) := by
    constructor
    · have hp1 := abs_le.mp (hprod_abs (h_abs_le hc1_int) (h_abs_le hs2_int))
      have hp2 := abs_le.mp (hprod_abs (h_abs_le hs1_int) (h_abs_le hc2_int))
      have h4off : (4 * (csrOff : ℤ)) * (tailScale : ℤ) = 36893488147419103232 := by
        rw [hOff, hS]; norm_num
      rw [hid_im, h4off]; linarith
    · have hm1 := hmul_pos hc1_int hs2_int
      have hm2 := hmul_pos hs1_int hc2_int
      dsimp [pImPos]; rw [hS, hOff2, h4]; linarith
  have hre_ge : pReNeg ≤ pRePos := by
    have : (pReNeg : ℤ) ≤ (pRePos : ℤ) := by linarith [hre_bounds.1]
    exact_mod_cast this
  have him_ge : pImNeg ≤ pImPos := by
    have : (pImNeg : ℤ) ≤ (pImPos : ℤ) := by linarith [him_bounds.1]
    exact_mod_cast this
  have hpRe_lt : pRePos < 18446744073709551616 * tailScale := by exact_mod_cast hre_bounds.2
  have hpIm_lt : pImPos < 18446744073709551616 * tailScale := by exact_mod_cast him_bounds.2
  have hcn_lt : cnOff < 18446744073709551616 :=
    lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.div_le_div_right (Nat.sub_le _ _)))
      ((Nat.div_lt_iff_lt_mul tailScale_pos).mpr hpRe_lt)
  have hsn_lt : snOff < 18446744073709551616 :=
    lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.div_le_div_right (Nat.sub_le _ _)))
      ((Nat.div_lt_iff_lt_mul tailScale_pos).mpr hpIm_lt)
  rcases packCSR_components (r := rn) hcn_lt hsn_lt with ⟨hp1, hp2, _⟩
  rcases validCSR_bounds hvOut with ⟨hcn_lo, _, hsn_lo, _, _⟩
  rw [hp1] at hcn_lo
  rw [hp2] at hsn_lo
  have hcn_pos : 0 < cnOff := lt_of_lt_of_le (by unfold tailScale; decide) hcn_lo
  have hsn_pos : 0 < snOff := lt_of_lt_of_le (by unfold tailScale; decide) hsn_lo
  have hcn_sub : threeOff ≤ (pRePos - pReNeg) / tailScale :=
    le_of_lt (Nat.lt_of_sub_pos hcn_pos)
  have hsn_sub : threeOff ≤ (pImPos - pImNeg) / tailScale :=
    le_of_lt (Nat.lt_of_sub_pos hsn_pos)
  rw [unpackCSR_packCSR hcn_lt hsn_lt]
  unfold cMulBall
  dsimp only
  have hre_div : ((cnOff : ℤ) - (csrOff : ℤ)) =
      (((c1 : ℤ) - (csrOff : ℤ)) * ((c2 : ℤ) - (csrOff : ℤ)) -
        ((s1 : ℤ) - (csrOff : ℤ)) * ((s2 : ℤ) - (csrOff : ℤ))) / (tailScale : ℤ) := by
    dsimp [cnOff]
    rw [Nat.cast_sub hcn_sub, Int.natCast_ediv, Nat.cast_sub hre_ge, hid_re,
      Int.add_mul_ediv_right _ _ (by rw [hS]; norm_num)]
    rw [hOff, h3]; ring
  have him_div : ((snOff : ℤ) - (csrOff : ℤ)) =
      (((c1 : ℤ) - (csrOff : ℤ)) * ((s2 : ℤ) - (csrOff : ℤ)) +
        ((s1 : ℤ) - (csrOff : ℤ)) * ((c2 : ℤ) - (csrOff : ℤ))) / (tailScale : ℤ) := by
    dsimp [snOff]
    rw [Nat.cast_sub hsn_sub, Int.natCast_ediv, Nat.cast_sub him_ge, hid_im,
      Int.add_mul_ediv_right _ _ (by rw [hS]; norm_num)]
    rw [hOff, h3]; ring
  have habs_helper : ∀ x y : ℕ, (if x ≥ y then x - y else y - x) = ((x : ℤ) - (y : ℤ)).natAbs := by
    intro x y; split_ifs <;> omega
  have hrn_eq : rn =
      ((r1 * (((c2 : ℤ) - (csrOff : ℤ)).natAbs + ((s2 : ℤ) - (csrOff : ℤ)).natAbs + 2 * r2) +
        r2 * (((c1 : ℤ) - (csrOff : ℤ)).natAbs + ((s1 : ℤ) - (csrOff : ℤ)).natAbs)) +
        tailScale - 1) / tailScale + 1 := by
    dsimp [rn, err, ac1, as1, ac2, as2]
    have hsub_s : ∀ n : ℕ, 0x3fffffff + n = n + tailScale - 1 := by
      intro n
      have h1 : (0x3fffffff : ℕ) = 1073741823 := rfl
      have h2 : tailScale = 1073741824 := rfl
      rw [h1, h2]; omega
    rw [hsub_s, habs_helper c1 csrOff, habs_helper s1 csrOff, habs_helper c2 csrOff, habs_helper s2 csrOff]
  rw [hre_div, him_div, hrn_eq]

lemma unpackCSR_cMulNat_eq {b1 b2 : ℕ}
    (hv1 : validCSR b1 = true) (hv2 : validCSR b2 = true)
    (hvOut : validCSR (cMulNat b1 b2) = true) :
    unpackCSR (cMulNat b1 b2) = cMulBall (unpackCSR b1) (unpackCSR b2) := by
  rcases validCSR_bounds hv1 with ⟨hc1_lo, hc1_hi, hs1_lo, hs1_hi, _⟩
  rcases validCSR_bounds hv2 with ⟨hc2_lo, hc2_hi, hs2_lo, hs2_hi, _⟩
  have hpos : 0 < (b1 &&& mask64) := lt_of_lt_of_le (by unfold tailScale; decide) hc1_lo
  have hsum_ne : ((b1 &&& mask64) + ((b1 >>> 64) &&& mask64) + (b1 >>> 128) +
      (b2 &&& mask64) + ((b2 >>> 64) &&& mask64) + (b2 >>> 128) == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  have hcmul : cMulNat b1 b2 =
      cMulNatCore (b1 &&& mask64) ((b1 >>> 64) &&& mask64) (b1 >>> 128)
        (b2 &&& mask64) ((b2 >>> 64) &&& mask64) (b2 >>> 128) := by
    unfold cMulNat
    dsimp only
    rw [hsum_ne]; rfl
  rw [hcmul] at hvOut ⊢
  exact cMulNatCore_algebra hc1_lo hc1_hi hs1_lo hs1_hi hc2_lo hc2_hi hs2_lo hs2_hi hvOut

theorem cMulNat_sound {z1 z2 : ℂ} {b1 b2 : ℕ}
    (hv1 : validCSR b1 = true) (hv2 : validCSR b2 = true)
    (hvOut : validCSR (cMulNat b1 b2) = true)
    (hz1 : ComplexBallS z1 (unpackCSR b1)) (hz2 : ComplexBallS z2 (unpackCSR b2)) :
    ComplexBallS (z1 * z2) (unpackCSR (cMulNat b1 b2)) := by
  rw [unpackCSR_cMulNat_eq hv1 hv2 hvOut]
  exact cMulBall_sound hz1 hz2

private lemma sqIterNatValid_step : ∀ (k : ℕ) {z : ℂ} {b : ℕ},
    (sqIterNatValid k b).1 = true →
    ComplexBallS z (unpackCSR b) →
    validCSR b = true ∧
    validCSR (sqIterNatValid k b).2 = true ∧
    ComplexBallS (z ^ (2 ^ k)) (unpackCSR (sqIterNatValid k b).2)
  | 0, z, b, h, hz => by
      simp only [sqIterNatValid, pow_zero, pow_one] at h ⊢
      exact ⟨h, h, hz⟩
  | k + 1, z, b, h, hz => by
      change (if (!validCSR b) = true then (false, 0)
        else let next := cMulNat b b
             if (next == 0) = true then sqIterNatValid k 0 else sqIterNatValid k next).1 = true at h
      change validCSR b = true ∧
        validCSR (if (!validCSR b) = true then (false, 0)
          else let next := cMulNat b b
               if (next == 0) = true then sqIterNatValid k 0 else sqIterNatValid k next).2 = true ∧
        ComplexBallS (z ^ (2 ^ (k + 1)))
          (unpackCSR (if (!validCSR b) = true then (false, 0)
            else let next := cMulNat b b
                 if (next == 0) = true then sqIterNatValid k 0 else sqIterNatValid k next).2)
      have hvb : validCSR b = true := by
        cases h1 : validCSR b
        · rw [h1] at h; simp at h
        · rfl
      have hcond : ((!validCSR b) = true) ↔ False := by rw [hvb]; decide
      simp only [hcond, ↓reduceIte] at h ⊢
      set nxt := cMulNat b b
      have hstep : (if (nxt == 0) = true then sqIterNatValid k 0 else sqIterNatValid k nxt) =
          sqIterNatValid k nxt := by
        by_cases h0 : nxt = 0
        · rw [h0]; simp
        · have hf : (nxt == 0) = false := beq_eq_false_iff_ne.mpr h0
          rw [hf]; simp
      rw [hstep] at h ⊢
      rcases sqIterNatValid_step k h (by
        have hvnxt : validCSR nxt = true := by
          cases k with
          | zero => simpa [sqIterNatValid] using h
          | succ m =>
              unfold sqIterNatValid at h
              cases hv2 : validCSR nxt
              · rw [hv2] at h; simp at h
              · rfl
        exact cMulNat_sound hvb hvb hvnxt hz hz) with ⟨_, hvout, hzout⟩
      have hpow : z ^ (2 ^ (k + 1)) = (z * z) ^ (2 ^ k) := by
        rw [pow_succ', pow_mul, sq]
      rw [hpow]
      exact ⟨hvb, hvout, hzout⟩

private def trigInitCSR (num den : ℕ) : ℕ :=
  let d12 := 4096 * den
  let u2n := num * num
  let u2d := d12 * d12
  let c0Off := csrOff + tailScale - (tailScale * u2n) / (2 * u2d)
  let s0Off := csrOff + (tailScale * num) / d12 - (tailScale * num * u2n) / (6 * d12 * u2d)
  packCSR c0Off s0Off 2

private lemma trigInitCSR_sound {num den : ℕ} (hden : 0 < den) (hbd : num ≤ 4 * den) :
    ComplexBallS (circleExp ((num : ℝ) / ((4096 * den : ℕ) : ℝ)))
      (unpackCSR (trigInitCSR num den)) := by
  unfold trigInitCSR
  let d12 : ℕ := 4096 * den
  let u2n : ℕ := num * num
  let u2d : ℕ := d12 * d12
  set q1 : ℕ := (tailScale * u2n) / (2 * u2d)
  set q2 : ℕ := (tailScale * num) / d12
  set q3 : ℕ := (tailScale * num * u2n) / (6 * d12 * u2d)
  have hd12_pos : 0 < d12 := by dsimp [d12]; omega
  have hnum_le_d12 : num ≤ d12 := by dsimp [d12]; omega
  have hu2_le_u2d : u2n ≤ u2d := Nat.mul_le_mul hnum_le_d12 hnum_le_d12
  have hq1_le : q1 ≤ tailScale := by
    dsimp [q1]
    have hd2 : 0 < 2 * u2d := by dsimp [u2d]; nlinarith
    rw [Nat.div_le_iff_le_mul_add_pred hd2]; nlinarith
  have hq2_le : q2 ≤ tailScale := by
    dsimp [q2]
    rw [Nat.div_le_iff_le_mul_add_pred hd12_pos]; nlinarith
  have hq3_le_q2 : q3 ≤ q2 := by
    dsimp [q3, q2]
    have hrew : 6 * d12 * u2d = (6 * u2d) * d12 := by ring
    rw [hrew, ← Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_right
    have hu6 : 0 < 6 * u2d := by dsimp [u2d]; nlinarith
    rw [Nat.div_le_iff_le_mul_add_pred hu6]
    have hmul1 : (tailScale * num) * u2n ≤ (tailScale * num) * (6 * u2d) :=
      Nat.mul_le_mul_left _ (hu2_le_u2d.trans (by omega))
    linarith
  have hsub_help : ∀ (a b : ℕ), b ≤ 1073741824 → a ≤ 1073741824 →
      8589934592 + a - b < 18446744073709551616 ∧
      ((8589934592 + a - b : ℕ) : ℤ) - (8589934592 : ℤ) = (a : ℤ) - (b : ℤ) := by
    intro a b hb ha; clear * - hb ha; omega
  have hc0_lt : csrOff + tailScale - q1 < 18446744073709551616 :=
    (hsub_help tailScale q1 hq1_le le_rfl).1
  have hs0_lt : csrOff + q2 - q3 < 18446744073709551616 :=
    (hsub_help q2 q3 (hq3_le_q2.trans hq2_le) hq2_le).1
  have hpack_eq : unpackCSR (packCSR (csrOff + tailScale - q1) (csrOff + q2 - q3) 2) =
      ((tailScale : ℤ) - (q1 : ℤ), (q2 : ℤ) - (q3 : ℤ), 2) := by
    rw [unpackCSR_packCSR hc0_lt hs0_lt]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact (hsub_help tailScale q1 hq1_le le_rfl).2
    · exact (hsub_help q2 q3 (hq3_le_q2.trans hq2_le) hq2_le).2
  rw [hpack_eq]
  let u : ℝ := (num : ℝ) / (d12 : ℝ)
  change ComplexBallS (circleExp u) _
  have hd12_real : (0 : ℝ) < (d12 : ℝ) := Nat.cast_pos.mpr hd12_pos
  have hu_nn : 0 ≤ u := by positivity
  have hu_le : u ≤ 1 / 1024 := by
    dsimp [u]
    rw [div_le_div_iff₀ hd12_real (by norm_num)]
    have h1 : 1024 * num ≤ d12 := by dsimp [d12]; omega
    have h2 : (1024 : ℝ) * (num : ℝ) ≤ (d12 : ℝ) := by exact_mod_cast h1
    linarith
  have hu_abs1 : |u| ≤ 1 := by rw [abs_of_nonneg hu_nn]; linarith
  have hre_ce : (circleExp u).re = Real.cos u := Complex.exp_ofReal_mul_I_re u
  have him_ce : (circleExp u).im = Real.sin u := Complex.exp_ofReal_mul_I_im u
  have hfl_le : ∀ a b : ℕ, 0 < b →
      0 ≤ (a : ℝ) / (b : ℝ) - ((a / b : ℕ) : ℝ) ∧
      (a : ℝ) / (b : ℝ) - ((a / b : ℕ) : ℝ) ≤ 1 := by
    intro a b hb
    constructor
    · linarith [nat_div_le_real_div a b]
    · have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
      have hlt : a < (a / b + 1) * b := by
        have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
        have hmod : a % b < b := Nat.mod_lt a hb
        rw [Nat.add_one_mul, Nat.mul_comm]; omega
      have h1 : (a : ℝ) ≤ (((a / b + 1 : ℕ)) : ℝ) * (b : ℝ) := by exact_mod_cast le_of_lt hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hb_r]; push_cast at h1; linarith
  unfold ComplexBallS
  rw [hre_ce, him_ce]; dsimp only
  constructor
  · have hcos := Real.cos_bound hu_abs1
    rw [abs_of_nonneg hu_nn] at hcos
    have hcos_err : (tailScale : ℝ) * |Real.cos u - (1 - u ^ 2 / 2)| ≤ 1 := by
      have hu4 : u ^ 4 ≤ (1 / 1024 : ℝ) ^ 4 := pow_le_pow_left₀ hu_nn hu_le 4
      have hS_val : (tailScale : ℝ) = 1073741824 := by unfold tailScale; norm_num
      calc
        (tailScale : ℝ) * |Real.cos u - (1 - u ^ 2 / 2)|
            ≤ 1073741824 * ((1 / 1024 : ℝ) ^ 4 * (5 / 96)) := by
              rw [hS_val]
              exact mul_le_mul_of_nonneg_left
                (hcos.trans (mul_le_mul_of_nonneg_right hu4 (by norm_num))) (by norm_num)
        _ ≤ 1 := by norm_num
    rcases hfl_le (tailScale * u2n) (2 * u2d) (by dsimp [u2d]; nlinarith) with ⟨hf0, hf1⟩
    have hrew : (tailScale : ℝ) * (1 - u ^ 2 / 2) =
        (tailScale : ℝ) - ((tailScale * u2n : ℕ) : ℝ) / ((2 * u2d : ℕ) : ℝ) := by
      dsimp [u, u2n, u2d]; push_cast; field_simp [ne_of_gt hd12_real]
    have h1 : |(tailScale : ℝ) * Real.cos u - (tailScale : ℝ) * (1 - u ^ 2 / 2)| ≤ 1 := by
      rw [← mul_sub, abs_mul, abs_of_pos tailScale_real_pos]; exact hcos_err
    have h2 : |(tailScale : ℝ) * (1 - u ^ 2 / 2) - (((tailScale : ℤ) - (q1 : ℤ) : ℤ) : ℝ)| ≤ 1 := by
      rw [hrew, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
      dsimp [q1] at *; constructor <;> linarith
    exact (abs_sub_le _ ((tailScale : ℝ) * (1 - u ^ 2 / 2)) _).trans
      ((add_le_add h1 h2).trans_eq (by norm_num))
  · have hsin := Real.sin_bound hu_abs1
    rw [abs_of_nonneg hu_nn] at hsin
    have hsin_err : (tailScale : ℝ) * |Real.sin u - (u - u ^ 3 / 6)| ≤ 1 := by
      have hu5 : u ^ 5 ≤ (1 / 1024 : ℝ) ^ 5 := pow_le_pow_left₀ hu_nn hu_le 5
      have hS_val : (tailScale : ℝ) = 1073741824 := by unfold tailScale; norm_num
      calc
        (tailScale : ℝ) * |Real.sin u - (u - u ^ 3 / 6)|
            ≤ 1073741824 * ((1 / 1024 : ℝ) ^ 5 / 100) := by
              rw [hS_val]
              exact mul_le_mul_of_nonneg_left
                (hsin.trans (div_le_div_of_nonneg_right hu5 (by norm_num))) (by norm_num)
        _ ≤ 1 := by norm_num
    rcases hfl_le (tailScale * num) d12 hd12_pos with ⟨ha0, ha1⟩
    rcases hfl_le (tailScale * num * u2n) (6 * d12 * u2d) (by dsimp [u2d]; nlinarith) with ⟨hb0, hb1⟩
    have hrew : (tailScale : ℝ) * (u - u ^ 3 / 6) =
        ((tailScale * num : ℕ) : ℝ) / (d12 : ℝ) -
          ((tailScale * num * u2n : ℕ) : ℝ) / ((6 * d12 * u2d : ℕ) : ℝ) := by
      dsimp [u, u2n, u2d]; push_cast; field_simp [ne_of_gt hd12_real]
    have h1 : |(tailScale : ℝ) * Real.sin u - (tailScale : ℝ) * (u - u ^ 3 / 6)| ≤ 1 := by
      rw [← mul_sub, abs_mul, abs_of_pos tailScale_real_pos]; exact hsin_err
    have h2 : |(tailScale : ℝ) * (u - u ^ 3 / 6) - (((q2 : ℤ) - (q3 : ℤ) : ℤ) : ℝ)| ≤ 1 := by
      rw [hrew, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
      dsimp [q2, q3] at *; constructor <;> linarith
    exact (abs_sub_le _ ((tailScale : ℝ) * (u - u ^ 3 / 6)) _).trans
      ((add_le_add h1 h2).trans_eq (by norm_num))

lemma trigNat12K_sound (k : ℕ) {num den : ℕ}
    (hden : 0 < den) (hbd : num ≤ 4 * den)
    (hval : trigNat12ValidK k num den = true) :
    validCSR (trigNat12K k num den) = true ∧
    ComplexBallS ((circleExp ((num : ℝ) / ((4096 * den : ℕ) : ℝ))) ^ (2 ^ k))
      (unpackCSR (trigNat12K k num den)) := by
  have hval' : (sqIterNatValid k (trigInitCSR num den)).1 = true := hval
  rcases sqIterNatValid_step k hval' (trigInitCSR_sound hden hbd) with ⟨_, hvOut, hzOut⟩
  exact ⟨hvOut, hzOut⟩

theorem trigNat12_sound {num den : ℕ}
    (hden : 0 < den) (hbd : num ≤ 4 * den)
    (hval : trigNat12Valid num den = true) :
    validCSR (trigNat12 num den) = true ∧
    ComplexBallS (circleExp ((num : ℝ) / (den : ℝ))) (unpackCSR (trigNat12 num den)) := by
  rcases trigNat12K_sound 12 hden hbd hval with ⟨hvOut, hzOut⟩
  have hpow : circleExp ((num : ℝ) / (den : ℝ)) =
      (circleExp ((num : ℝ) / ((4096 * den : ℕ) : ℝ))) ^ (2 ^ 12) := by
    rw [circleExp_pow]; unfold circleExp; congr 2
    have hden_ne : (den : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hden)
    push_cast; field_simp [hden_ne]
  rw [hpow]
  exact ⟨hvOut, hzOut⟩

def signedFromSignMag (sgn mag : ℕ) : ℤ :=
  if sgn == 1 then (mag : ℤ) else -(mag : ℤ)

lemma signedFromSignMag_natAbs (sgn mag : ℕ) :
    (signedFromSignMag sgn mag).natAbs = mag := by
  unfold signedFromSignMag
  by_cases h : (sgn == 1) = true <;> simp [h]

lemma signedFromSignMag_mul {s1 s2 m1 m2 : ℕ} (hs1 : s1 ≤ 1) (hs2 : s2 ≤ 1) :
    (if s1 == s2 then ((m1 * m2 : ℕ) : ℤ) else -((m1 * m2 : ℕ) : ℤ)) =
      signedFromSignMag s1 m1 * signedFromSignMag s2 m2 := by
  interval_cases s1 <;> interval_cases s2 <;> simp [signedFromSignMag]

lemma withPhaseNat_spec (m b : ℕ) {α : Type} (f : ℕ → ℕ → ℕ → α) :
    ∃ pSign : ℕ, pSign ≤ 1 ∧
      signedFromSignMag pSign (phaseBallVal m (unpackCSR b)).natAbs =
        phaseBallVal m (unpackCSR b) ∧
      withPhaseNat m b f =
        f pSign (phaseBallVal m (unpackCSR b)).natAbs (unpackCSR b).2.2 := by
  unfold withPhaseNat unpackCSR phaseBallVal
  set cOff := b &&& mask64
  set sOff := (b >>> 64) &&& mask64
  set r := b >>> 128
  have hsm_helper : ∀ (x y : ℕ),
      let sg := if x ≥ y then 1 else 0
      let mg := if x ≥ y then x - y else y - x
      sg ≤ 1 ∧ mg = ((x : ℤ) - (y : ℤ)).natAbs ∧
      mg = (-((x : ℤ) - (y : ℤ))).natAbs ∧
      signedFromSignMag sg mg = (x : ℤ) - (y : ℤ) ∧
      1 - sg ≤ 1 ∧ signedFromSignMag (1 - sg) mg = -((x : ℤ) - (y : ℤ)) := by
    intro x y; clear * -
    by_cases h : x ≥ y
    · dsimp only; rw [ite_eq_left h, ite_eq_left h]
      unfold signedFromSignMag; simp; omega
    · dsimp only; rw [ite_eq_right h, ite_eq_right h]
      unfold signedFromSignMag; simp; omega
  rcases hsm_helper cOff csrOff with ⟨hc1, hcM, hcMn, hcS, hcn1, hcnS⟩
  rcases hsm_helper sOff csrOff with ⟨hs1, hsM, hsMn, hsS, hsn1, hsnS⟩
  rcases Nat.mod_lt m (by decide : 0 < 4) with hlt
  interval_cases hm : m % 4
  · change ∃ pSign, pSign ≤ 1 ∧ signedFromSignMag pSign ((sOff : ℤ) - (csrOff : ℤ)).natAbs =
        (sOff : ℤ) - (csrOff : ℤ) ∧
      (if (0 == 0) = true then _ else _) = f pSign ((sOff : ℤ) - (csrOff : ℤ)).natAbs r
    exact ⟨_, hs1, by rwa [← hsM], by rw [← hsM]; rfl⟩
  · change ∃ pSign, pSign ≤ 1 ∧ signedFromSignMag pSign ((cOff : ℤ) - (csrOff : ℤ)).natAbs =
        (cOff : ℤ) - (csrOff : ℤ) ∧
      (if (1 == 0) = true then _ else if (1 == 1) = true then _ else _) =
        f pSign ((cOff : ℤ) - (csrOff : ℤ)).natAbs r
    exact ⟨_, hc1, by rwa [← hcM], by rw [← hcM]; rfl⟩
  · change ∃ pSign, pSign ≤ 1 ∧ signedFromSignMag pSign (-((sOff : ℤ) - (csrOff : ℤ))).natAbs =
        -((sOff : ℤ) - (csrOff : ℤ)) ∧
      (if (2 == 0) = true then _ else if (2 == 1) = true then _ else if (2 == 2) = true then _ else _) =
        f pSign (-((sOff : ℤ) - (csrOff : ℤ))).natAbs r
    exact ⟨_, hsn1, by rwa [← hsMn], by rw [← hsMn]; rfl⟩
  · change ∃ pSign, pSign ≤ 1 ∧ signedFromSignMag pSign (-((cOff : ℤ) - (csrOff : ℤ))).natAbs =
        -((cOff : ℤ) - (csrOff : ℤ)) ∧
      (if (3 == 0) = true then _ else if (3 == 1) = true then _ else if (3 == 2) = true then _ else _) =
        f pSign (-((cOff : ℤ) - (csrOff : ℤ))).natAbs r
    exact ⟨_, hcn1, by rwa [← hcMn], by rw [← hcMn]; rfl⟩

lemma accumSineNat_eq_aux (m : ℕ) (aSignFn aMagFn : ℕ → ℕ)
    (haSign : ∀ i, aSignFn i ≤ 1) :
    ∀ (zbs : List ℕ) (idx posS negS errS : ℕ),
      let sub := evalSinePolyBallAux m
        ((List.range zbs.length).map fun k =>
          (signedFromSignMag (aSignFn (idx + k)) (aMagFn (idx + k)),
           unpackCSR (zbs.getD k 0)))
      accumSineNat m aSignFn aMagFn zbs idx posS negS errS =
        (((posS : ℤ) - (negS : ℤ) + sub.1).natAbs, errS + sub.2)
  | [], idx, posS, negS, errS => by
      simp only [List.length_nil, List.range_zero, List.map_nil, evalSinePolyBallAux,
        add_zero, accumSineNat]
      ext
      · dsimp; split_ifs <;> omega
      · rfl
  | b :: bs, idx, posS, negS, errS => by
      unfold accumSineNat
      rcases withPhaseNat_spec m b (fun pSign pMag r =>
        let aSign := aSignFn idx
        let aMag := aMagFn idx
        let prod := aMag * pMag
        let nPos := if aSign == pSign then posS + prod else posS
        let nNeg := if aSign == pSign then negS else negS + prod
        let nErr := errS + aMag * r + pMag + r
        if nPos + nNeg + nErr == 0 then accumSineNat m aSignFn aMagFn bs (idx + 1) 0 0 0
        else accumSineNat m aSignFn aMagFn bs (idx + 1) nPos nNeg nErr)
        with ⟨pSign, hp1, hpS, hwith⟩
      rw [hwith]
      dsimp only
      set pMag := (phaseBallVal m (unpackCSR b)).natAbs
      set r := (unpackCSR b).2.2
      set aSign := aSignFn idx
      set aMag := aMagFn idx
      set prod := aMag * pMag
      set nPos := if aSign == pSign then posS + prod else posS
      set nNeg := if aSign == pSign then negS else negS + prod
      set nErr := errS + aMag * r + pMag + r
      have hforce :
          (if nPos + nNeg + nErr == 0 then accumSineNat m aSignFn aMagFn bs (idx + 1) 0 0 0
           else accumSineNat m aSignFn aMagFn bs (idx + 1) nPos nNeg nErr) =
          accumSineNat m aSignFn aMagFn bs (idx + 1) nPos nNeg nErr := by
        cases hbeq : (nPos + nNeg + nErr == 0)
        · rfl
        · have hz : nPos + nNeg + nErr = 0 := beq_iff_eq.mp hbeq
          have h1 : nPos = 0 := by omega
          have h2 : nNeg = 0 := by omega
          have h3 : nErr = 0 := by omega
          rw [h1, h2, h3]; rfl
      rw [hforce, accumSineNat_eq_aux m aSignFn aMagFn haSign bs (idx + 1) nPos nNeg nErr]
      have hmap_cons :
          ((List.range (b :: bs).length).map fun k =>
            (signedFromSignMag (aSignFn (idx + k)) (aMagFn (idx + k)),
             unpackCSR ((b :: bs).getD k 0))) =
          (signedFromSignMag aSign aMag, unpackCSR b) ::
            ((List.range bs.length).map fun k =>
              (signedFromSignMag (aSignFn (idx + 1 + k)) (aMagFn (idx + 1 + k)),
               unpackCSR (bs.getD k 0))) := by
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        refine List.map_congr_left fun k _ => ?_
        dsimp [Function.comp]
        have hidx : idx + (k + 1) = idx + 1 + k := by omega
        rw [hidx]; rfl
      rw [hmap_cons, evalSinePolyBallAux]
      dsimp only
      have hmul := signedFromSignMag_mul (m1 := aMag) (m2 := pMag) (haSign idx) hp1
      rw [hpS] at hmul
      have hdiff : (nPos : ℤ) - (nNeg : ℤ) =
          (posS : ℤ) - (negS : ℤ) +
            signedFromSignMag aSign aMag * phaseBallVal m (unpackCSR b) := by
        rw [← hmul]
        dsimp [nPos, nNeg, aSign, prod]
        cases heq : (aSignFn idx == pSign) <;> dsimp <;> ring
      have habs_a : (signedFromSignMag aSign aMag).natAbs = aMag :=
        signedFromSignMag_natAbs aSign aMag
      ext
      · dsimp; rw [hdiff]; congr 1; ring
      · dsimp [nErr, pMag, r]; rw [habs_a]; omega

lemma accumSineNat_sound (n : ℕ) (A ω : ℕ → ℝ) (m : ℕ) (t₀ : ℝ)
    (aSignFn aMagFn : ℕ → ℕ) (zbs : List ℕ)
    (hlen : zbs.length = n)
    (haSign : ∀ i, aSignFn i ≤ 1)
    (hamp : ∀ (i : ℕ), i < n →
      0 ≤ (tailScale : ℝ) * (A i * (ω i) ^ m) - (signedFromSignMag (aSignFn i) (aMagFn i) : ℝ) ∧
      (tailScale : ℝ) * (A i * (ω i) ^ m) - (signedFromSignMag (aSignFn i) (aMagFn i) : ℝ) ≤ 1)
    (hzb : ∀ (i : ℕ), i < n →
      ComplexBallS (circleExp (ω i * t₀)) (unpackCSR (zbs.getD i 0))) :
    let res := evalAbsErrNat m aSignFn aMagFn zbs
    (res.1 : ℝ) - (res.2 : ℝ) ≤ (tailScale : ℝ) ^ 2 * |sinePolyDeriv n A ω m t₀| ∧
    (tailScale : ℝ) ^ 2 * |sinePolyDeriv n A ω m t₀| ≤ (res.1 : ℝ) + (res.2 : ℝ) := by
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  have hsq : (0 : ℝ) < (tailScale : ℝ) ^ 2 := sq_pos_of_pos hS
  have heq := accumSineNat_eq_aux m aSignFn aMagFn haSign zbs 0 0 0 0
  simp only [zero_add, CharP.cast_eq_zero, sub_self] at heq
  rw [hlen] at heq
  have hlist := sinePolyDeriv_list_sound n A ω m t₀
    (fun i => signedFromSignMag (aSignFn i) (aMagFn i))
    (fun i => unpackCSR (zbs.getD i 0)) hamp hzb
  set sub := evalSinePolyBallAux m
    ((List.range n).map fun i =>
      (signedFromSignMag (aSignFn i) (aMagFn i), unpackCSR (zbs.getD i 0)))
  change |(tailScale : ℝ) ^ 2 * sinePolyDeriv n A ω m t₀ - (sub.1 : ℝ)| ≤ (sub.2 : ℝ) at hlist
  unfold evalAbsErrNat
  dsimp only at heq ⊢
  rw [heq]
  dsimp only
  have habs_sub : ((sub.1.natAbs : ℕ) : ℝ) = |(sub.1 : ℝ)| := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  rw [habs_sub]
  have hX : |(tailScale : ℝ) ^ 2 * sinePolyDeriv n A ω m t₀| =
      (tailScale : ℝ) ^ 2 * |sinePolyDeriv n A ω m t₀| := by
    rw [abs_mul, abs_of_pos hsq]
  have h1 := abs_abs_sub_abs_le_abs_sub ((tailScale : ℝ) ^ 2 * sinePolyDeriv n A ω m t₀) (sub.1 : ℝ)
  rw [hX] at h1
  rcases abs_le.mp (h1.trans hlist) with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

lemma evalUbNat_sound (n : ℕ) (A ω : ℕ → ℝ) (m mvtHi : ℕ) (t t₀ h : ℝ)
    {B_next : ℝ} (hB_next : ∀ u, |sinePolyDeriv n A ω (m + 1) u| ≤ B_next)
    (aSignFn aMagFn : ℕ → ℕ) (zbs : List ℕ)
    (hlen : zbs.length = n)
    (haSign : ∀ i, aSignFn i ≤ 1)
    (hamp : ∀ (i : ℕ), i < n →
      0 ≤ (tailScale : ℝ) * (A i * (ω i) ^ m) - (signedFromSignMag (aSignFn i) (aMagFn i) : ℝ) ∧
      (tailScale : ℝ) * (A i * (ω i) ^ m) - (signedFromSignMag (aSignFn i) (aMagFn i) : ℝ) ≤ 1)
    (hzb : ∀ (i : ℕ), i < n →
      ComplexBallS (circleExp (ω i * t₀)) (unpackCSR (zbs.getD i 0)))
    (hdist : |t - t₀| ≤ h)
    (hmvt : B_next * h ≤ (mvtHi : ℝ) / (tailScale : ℝ)) :
    |sinePolyDeriv n A ω m t| ≤
      (evalUbNat m mvtHi aSignFn aMagFn zbs : ℝ) / (tailScale : ℝ) := by
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  have hB_nn : 0 ≤ B_next := (abs_nonneg _).trans (hB_next 0)
  have hmvt_diff : |sinePolyDeriv n A ω m t - sinePolyDeriv n A ω m t₀| ≤
      (mvtHi : ℝ) / (tailScale : ℝ) :=
    (abs_sinePolyDeriv_sub_le n A ω m hB_next t t₀).trans
      ((mul_le_mul_of_nonneg_left hdist hB_nn).trans hmvt)
  rcases accumSineNat_sound n A ω m t₀ aSignFn aMagFn zbs hlen haSign hamp hzb with ⟨_, hhi⟩
  set res := evalAbsErrNat m aSignFn aMagFn zbs
  have hS_eq : (0x3fffffff : ℕ) = tailScale - 1 := rfl
  have hmid : |sinePolyDeriv n A ω m t₀| ≤
      (((((0x3fffffff + (res.1 + res.2)) >>> 30) + 1 : ℕ)) : ℝ) / (tailScale : ℝ) := by
    rw [shiftRight_30_eq_div, hS_eq]
    have hd1 : (tailScale : ℝ) * |sinePolyDeriv n A ω m t₀| ≤
        ((res.1 + res.2 : ℕ) : ℝ) / (tailScale : ℝ) := by
      rw [le_div_iff₀ hS]; push_cast; linarith
    have hd2 : (tailScale : ℝ) * |sinePolyDeriv n A ω m t₀| ≤
        (((((tailScale - 1) + (res.1 + res.2)) / tailScale + 1 : ℕ)) : ℝ) := by
      have hceil := real_div_le_nat_ceil_div (a := res.1 + res.2) tailScale_pos
      have heq_sub : res.1 + res.2 + tailScale - 1 = (tailScale - 1) + (res.1 + res.2) := by
        unfold tailScale; omega
      rw [heq_sub] at hceil
      refine hd1.trans (hceil.trans ?_)
      push_cast; linarith
    rw [le_div_iff₀ hS]; linarith
  unfold evalUbNat
  have htri := abs_sub_le (sinePolyDeriv n A ω m t) (sinePolyDeriv n A ω m t₀) 0
  rw [sub_zero, sub_zero] at htri
  calc
    |sinePolyDeriv n A ω m t|
        ≤ |sinePolyDeriv n A ω m t - sinePolyDeriv n A ω m t₀| +
            |sinePolyDeriv n A ω m t₀| := htri
    _ ≤ (mvtHi : ℝ) / (tailScale : ℝ) +
          (((((0x3fffffff + (res.1 + res.2)) >>> 30) + 1 : ℕ)) : ℝ) / (tailScale : ℝ) :=
          add_le_add hmvt_diff hmid
    _ = _ := by push_cast; ring


/-! ## Section 2: Certified 11 1D Gaussian Moments & 16 Degree-List Monomials (`checkInner165`) -/

private def innerCommonDen : ℕ := 2688000000000000000000000

private def innerAmpNumSign : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 1
  | 8 => 0
  | 9 => 1
  | _ => 1

private def innerAmpNumMag : ℕ → ℕ
  | 0 => 22168094721708075613698750
  | 1 => 1477872981447205040913250
  | 2 => 177344757773664604909590
  | 3 => 12926002753182551378250
  | 4 => 4933161909259603596648960
  | 5 => 1131227374024545516687360
  | 6 => 405585422372005597048320
  | 7 => 151907055381354611358720
  | 8 => 51075128985421033032960
  | 9 => 11485352701010286443520
  | _ => 0

private def innerFreqNum : ℕ → ℕ
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 7 | 4 => 6 | 5 => 12 | 6 => 18 | 7 => 24 | 8 => 30 | 9 => 36
  | _ => 0

private lemma innerHarmonic_nat_eq {i : ℕ} (hi : i < 10) :
    innerHarmonicAmp i =
      (signedFromSignMag (innerAmpNumSign i) (innerAmpNumMag i) : ℝ) / (innerCommonDen : ℝ) ∧
    innerHarmonicFreq i = (innerFreqNum i : ℝ) / 8 := by
  interval_cases i <;>
    simp only [innerHarmonicAmp, innerHarmonicFreq, pengLinearCoeff, ramp8PiCoeff, pengInnerAmp,
      innerAmpNumSign, innerAmpNumMag, innerFreqNum, innerCommonDen, signedFromSignMag] <;>
    norm_num

private def checkInAmpNat (m i : ℕ) : Bool :=
  let den := innerCommonDen * (8 ^ m)
  let exactMag := tailScale * innerAmpNumMag i * ((innerFreqNum i) ^ m)
  let eSign := innerAmpNumSign i
  let fSign := inAmpSign m i
  let fMag := inAmpMag m i * den
  if eSign == 1 then
    -- exact = +exactMag; floor must be +fMag with fMag ≤ exactMag ≤ fMag + den (or fSign=0, fMag=0 impossible since exact>0)
    (fSign == 1) && (fMag ≤ exactMag) && (exactMag ≤ fMag + den)
  else
    -- exact = -exactMag; floor is -fMag (fSign == 0) with exactMag ≤ fMag ∧ fMag ≤ exactMag + den
    (fSign == 0) && (exactMag ≤ fMag) && (fMag ≤ exactMag + den)

private lemma checkInAmpNat_all :
    ([1, 2, 3, 4].all fun m => (List.range 10).all fun i => checkInAmpNat m i) = true := by
  decide +kernel

lemma inAmp_sound (m : ℕ) (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    (∀ i, inAmpSign m i ≤ 1) ∧
    (∀ i, i < 10 →
      0 ≤ (tailScale : ℝ) * (innerHarmonicAmp i * (innerHarmonicFreq i) ^ m) -
          (signedFromSignMag (inAmpSign m i) (inAmpMag m i) : ℝ) ∧
      (tailScale : ℝ) * (innerHarmonicAmp i * (innerHarmonicFreq i) ^ m) -
          (signedFromSignMag (inAmpSign m i) (inAmpMag m i) : ℝ) ≤ 1) := by
  constructor
  · intro i; unfold inAmpSign; split <;> decide
  · intro i hi
    have hm_mem : m ∈ ([1, 2, 3, 4] : List ℕ) := by interval_cases m <;> decide
    have hi_mem : i ∈ List.range 10 := List.mem_range.mpr hi
    have hall := checkInAmpNat_all
    simp only [List.all_eq_true] at hall
    have hchk := hall m hm_mem i hi_mem
    unfold checkInAmpNat at hchk
    rcases innerHarmonic_nat_eq hi with ⟨hA, hF⟩
    rw [hA, hF]
    set den : ℕ := innerCommonDen * (8 ^ m)
    have hden_pos : (0 : ℝ) < (den : ℝ) := by
      dsimp [den, innerCommonDen]; positivity
    have hcd_ne : (innerCommonDen : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (by unfold innerCommonDen; decide))
    have hex_rew :
        (tailScale : ℝ) * (((signedFromSignMag (innerAmpNumSign i) (innerAmpNumMag i) : ℝ) /
          (innerCommonDen : ℝ)) * ((innerFreqNum i : ℝ) / 8) ^ m) =
        ((signedFromSignMag (innerAmpNumSign i)
          (tailScale * innerAmpNumMag i * (innerFreqNum i) ^ m) : ℤ) : ℝ) / (den : ℝ) := by
      rw [div_pow]
      dsimp [den, signedFromSignMag]
      cases (innerAmpNumSign i == 1) <;> simp <;> field_simp [hcd_ne]
    rw [hex_rew]
    dsimp only at hchk
    cases heS : (innerAmpNumSign i == 1)
    · rw [heS] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hfS, h1⟩, h2⟩
      have h1r : ((tailScale * innerAmpNumMag i * innerFreqNum i ^ m : ℕ) : ℝ) ≤
          ((inAmpMag m i * den : ℕ) : ℝ) := Nat.cast_le.mpr h1
      have h2r : ((inAmpMag m i * den : ℕ) : ℝ) ≤
          ((tailScale * innerAmpNumMag i * innerFreqNum i ^ m + den : ℕ) : ℝ) := Nat.cast_le.mpr h2
      unfold signedFromSignMag
      rw [heS, show (inAmpSign m i == 1) = false by rw [hfS]; rfl]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
      push_cast at h1r h2r ⊢
      constructor
      · rw [sub_nonneg, neg_div, neg_le_neg_iff, div_le_iff₀ hden_pos]; linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hden_pos]; linarith
    · rw [heS] at hchk
      simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hfS, h1⟩, h2⟩
      have h1r : ((inAmpMag m i * den : ℕ) : ℝ) ≤
          ((tailScale * innerAmpNumMag i * innerFreqNum i ^ m : ℕ) : ℝ) := Nat.cast_le.mpr h1
      have h2r : ((tailScale * innerAmpNumMag i * innerFreqNum i ^ m : ℕ) : ℝ) ≤
          ((inAmpMag m i * den + den : ℕ) : ℝ) := Nat.cast_le.mpr h2
      unfold signedFromSignMag
      rw [heS, show (inAmpSign m i == 1) = true by rw [hfS]; rfl]
      simp only [↓reduceIte, Int.cast_natCast]
      push_cast at h1r h2r ⊢
      constructor
      · rw [sub_nonneg, le_div_iff₀ hden_pos]; linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hden_pos]; linarith

lemma innerDerivBound_le_S (m : ℕ) (hm : m ≤ 5) :
    innerDerivBound m ≤ (innerDerivBoundS m : ℝ) / (tailScale : ℝ) := by
  interval_cases m <;> dsimp [innerDerivBound, innerDerivBoundS, tailScale] <;> norm_num

lemma inv_sqrt_two_pi_le_S :
    (√(2 * π))⁻¹ ≤ (invSqrtTwoPiHiS : ℝ) / (tailScale : ℝ) := by
  have hpi : (314159265 / 100000000 : ℝ) < π := by linarith [Real.pi_gt_d20]
  have hpos : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hInv : (0 : ℝ) < (invSqrtTwoPiHiS : ℝ) / (tailScale : ℝ) := by
    unfold invSqrtTwoPiHiS tailScale; norm_num
  rw [inv_le_comm₀ hpos hInv, inv_div]
  rw [Real.le_sqrt (by unfold invSqrtTwoPiHiS tailScale; norm_num) (by positivity)]
  have hnum : ((tailScale : ℝ) / (invSqrtTwoPiHiS : ℝ)) ^ 2 ≤
      2 * (314159265 / 100000000 : ℝ) := by
    unfold tailScale invSqrtTwoPiHiS; norm_num
  linarith

def innerMomReal (idx : ℕ) (x : ℝ) : ℝ :=
  let b1 := innerPeriodicWaveDeriv 1 x
  let b2 := innerPeriodicWaveDeriv 2 x
  let b3 := innerPeriodicWaveDeriv 3 x
  let b4 := innerPeriodicWaveDeriv 4 x
  match idx with
  | 0 => b1 ^ 2 | 1 => b1 ^ 4 | 2 => b1 ^ 6 | 3 => b1 ^ 8
  | 4 => b2 ^ 2 | 5 => b2 ^ 4 | 6 => b3 ^ 2 | 7 => b4 ^ 2
  | 8 => b1 ^ 2 * b2 ^ 2 | 9 => b1 ^ 4 * b2 ^ 2 | 10 => b1 ^ 2 * b3 ^ 2
  | _ => 0

lemma innerMomReal_le_innerMomTermS {idx u1 u2 u3 u4 : ℕ} (hidx : idx < 11) {x : ℝ}
    (h1 : |innerPeriodicWaveDeriv 1 x| ≤ (u1 : ℝ) / (tailScale : ℝ))
    (h2 : |innerPeriodicWaveDeriv 2 x| ≤ (u2 : ℝ) / (tailScale : ℝ))
    (h3 : |innerPeriodicWaveDeriv 3 x| ≤ (u3 : ℝ) / (tailScale : ℝ))
    (h4 : |innerPeriodicWaveDeriv 4 x| ≤ (u4 : ℝ) / (tailScale : ℝ)) :
    innerMomReal idx x ≤ (innerMomTermS idx u1 u2 u3 u4 : ℝ) / (tailScale : ℝ) := by
  have hsq_le : ∀ {v : ℝ} {u : ℕ}, |v| ≤ (u : ℝ) / (tailScale : ℝ) →
      v ^ 2 ≤ (tailMulHi u u : ℝ) / (tailScale : ℝ) := by
    intro v u hv
    have hv2 : v ^ 2 = |v| * |v| := by rw [← sq, sq_abs]
    rw [hv2]
    exact tailMulHi_sound (abs_nonneg v) (abs_nonneg v) hv hv
  have hb1_2 := hsq_le h1
  have hb2_2 := hsq_le h2
  have hb3_2 := hsq_le h3
  have hb4_2 := hsq_le h4
  have hb1_4 : (innerPeriodicWaveDeriv 1 x) ^ 4 ≤
      (tailMulHi (tailMulHi u1 u1) (tailMulHi u1 u1) : ℝ) / (tailScale : ℝ) := by
    rw [show (innerPeriodicWaveDeriv 1 x) ^ 4 =
        (innerPeriodicWaveDeriv 1 x) ^ 2 * (innerPeriodicWaveDeriv 1 x) ^ 2 by ring]
    exact tailMulHi_sound (by positivity) (by positivity) hb1_2 hb1_2
  have hb1_6 : (innerPeriodicWaveDeriv 1 x) ^ 6 ≤
      (tailMulHi (tailMulHi (tailMulHi u1 u1) (tailMulHi u1 u1)) (tailMulHi u1 u1) : ℝ) /
        (tailScale : ℝ) := by
    rw [show (innerPeriodicWaveDeriv 1 x) ^ 6 =
        (innerPeriodicWaveDeriv 1 x) ^ 4 * (innerPeriodicWaveDeriv 1 x) ^ 2 by ring]
    exact tailMulHi_sound (by positivity) (by positivity) hb1_4 hb1_2
  have hb1_8 : (innerPeriodicWaveDeriv 1 x) ^ 8 ≤
      (tailMulHi (tailMulHi (tailMulHi u1 u1) (tailMulHi u1 u1))
        (tailMulHi (tailMulHi u1 u1) (tailMulHi u1 u1)) : ℝ) / (tailScale : ℝ) := by
    rw [show (innerPeriodicWaveDeriv 1 x) ^ 8 =
        (innerPeriodicWaveDeriv 1 x) ^ 4 * (innerPeriodicWaveDeriv 1 x) ^ 4 by ring]
    exact tailMulHi_sound (by positivity) (by positivity) hb1_4 hb1_4
  have hb2_4 : (innerPeriodicWaveDeriv 2 x) ^ 4 ≤
      (tailMulHi (tailMulHi u2 u2) (tailMulHi u2 u2) : ℝ) / (tailScale : ℝ) := by
    rw [show (innerPeriodicWaveDeriv 2 x) ^ 4 =
        (innerPeriodicWaveDeriv 2 x) ^ 2 * (innerPeriodicWaveDeriv 2 x) ^ 2 by ring]
    exact tailMulHi_sound (by positivity) (by positivity) hb2_2 hb2_2
  interval_cases idx <;> simp only [innerMomReal, innerMomTermS]
  · exact hb1_2
  · exact hb1_4
  · exact hb1_6
  · exact hb1_8
  · exact hb2_2
  · exact hb2_4
  · exact hb3_2
  · exact hb4_2
  · exact tailMulHi_sound (by positivity) (by positivity) hb1_2 hb2_2
  · exact tailMulHi_sound (by positivity) (by positivity) hb1_4 hb2_2
  · exact tailMulHi_sound (by positivity) (by positivity) hb1_2 hb3_2

private lemma addList11_getD : ∀ (l1 l2 : List ℕ) (idx : ℕ),
    l1.length = l2.length → idx < l1.length →
    (addList11 l1 l2).getD idx 0 = l1.getD idx 0 + l2.getD idx 0
  | [], [], idx, _, h => by simp at h
  | a :: as_, [], idx, hlen, _ => by simp at hlen
  | [], b :: bs, idx, hlen, _ => by simp at hlen
  | a :: as_, b :: bs, idx, hlen, hlt => by
      unfold addList11
      have hstep : (if (a + b == 0) = true then 0 :: addList11 as_ bs
          else (a + b) :: addList11 as_ bs) = (a + b) :: addList11 as_ bs := by
        cases hbeq : (a + b == 0)
        · rfl
        · rw [beq_iff_eq.mp hbeq]; rfl
      dsimp only
      rw [hstep]
      cases idx with
      | zero => simp
      | succ k =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hk : k < as_.length := by simp at hlt; omega
          simpa using addList11_getD as_ bs k hlen hk

private lemma addList11_length : ∀ (l1 l2 : List ℕ),
    l1.length = l2.length → (addList11 l1 l2).length = l1.length
  | [], [], _ => rfl
  | a :: as_, [], h => by simp at h
  | [], b :: bs, h => by simp at h
  | a :: as_, b :: bs, h => by
      unfold addList11
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have hstep : (if (a + b == 0) = true then 0 :: addList11 as_ bs
          else (a + b) :: addList11 as_ bs) = (a + b) :: addList11 as_ bs := by
        cases hbeq : (a + b == 0)
        · rfl
        · rw [beq_iff_eq.mp hbeq]; rfl
      dsimp only
      rw [hstep, List.length_cons, addList11_length as_ bs h]
      rfl

private lemma pop_guards_12 {α : Type} {d : α}
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : Bool} {tail : Bool × α}
    (h : (if (!c0 || !c1) = true then (false, d) else
          if (!c2) = true then (false, d) else
          if (!c3) = true then (false, d) else
          if (!c4) = true then (false, d) else
          if (!c5) = true then (false, d) else
          if (!c6) = true then (false, d) else
          if (!c7) = true then (false, d) else
          if (!c8) = true then (false, d) else
          if (!c9) = true then (false, d) else
          if (!c10) = true then (false, d) else
          if (!c11) = true then (false, d) else
          if (!c12) = true then (false, d) else tail).1 = true) :
    c0 = true ∧ c1 = true ∧ c2 = true ∧ c3 = true ∧ c4 = true ∧ c5 = true ∧ c6 = true ∧
    c7 = true ∧ c8 = true ∧ c9 = true ∧ c10 = true ∧ c11 = true ∧ c12 = true ∧
    tail.1 = true ∧
    (if (!c0 || !c1) = true then (false, d) else
      if (!c2) = true then (false, d) else
      if (!c3) = true then (false, d) else
      if (!c4) = true then (false, d) else
      if (!c5) = true then (false, d) else
      if (!c6) = true then (false, d) else
      if (!c7) = true then (false, d) else
      if (!c8) = true then (false, d) else
      if (!c9) = true then (false, d) else
      if (!c10) = true then (false, d) else
      if (!c11) = true then (false, d) else
      if (!c12) = true then (false, d) else tail) = tail := by
  cases c0 <;> simp at h
  cases c1 <;> simp at h
  cases c2 <;> simp at h
  cases c3 <;> simp at h
  cases c4 <;> simp at h
  cases c5 <;> simp at h
  cases c6 <;> simp at h
  cases c7 <;> simp at h
  cases c8 <;> simp at h
  cases c9 <;> simp at h
  cases c10 <;> simp at h
  cases c11 <;> simp at h
  cases c12 <;> simp at h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h, by simp⟩

private lemma runInner165_spec :
    ∀ (rem : ℕ), rem ≤ 165 →
      ∀ (zCur zStep : ℕ) (acc : List ℕ),
        acc.length = 11 →
        validCSR zStep = true →
        ComplexBallS (circleExp ((2 : ℝ) / 480)) (unpackCSR zStep) →
        ((165 - rem) % 8 ≠ 0 →
          validCSR zCur = true ∧
          ComplexBallS (circleExp ((((2 * (165 - rem) + 1 : ℕ)) : ℝ) / 480)) (unpackCSR zCur)) →
        (runInner165 rem zCur zStep acc).1 = true →
        ∃ B : ℕ → ℕ → ℝ,
          (∀ b idx, 165 - rem ≤ b → b < 165 → idx < 11 → 0 ≤ B idx b) ∧
          (∀ b idx, 165 - rem ≤ b → b < 165 → idx < 11 →
            ∀ x ∈ Set.Icc ((b : ℝ) / 30) (((b + 1 : ℕ) : ℝ) / 30),
              innerMomReal idx x ≤ B idx b) ∧
          (∀ idx, idx < 11 →
            (acc.getD idx 0 : ℝ) / (tailScale : ℝ) +
              (1 / 15 : ℝ) *
                (∑ b ∈ Finset.Ico (165 - rem) 165,
                  B idx b * ((√(2 * π))⁻¹ * Real.exp (-(((b : ℝ) / 30) ^ 2) / 2))) ≤
              ((runInner165 rem zCur zStep acc).2.getD idx 0 : ℝ) / (tailScale : ℝ))
  | 0, _, _, _, acc, _, _, _, _, _ => by
      refine ⟨fun _ _ => 0, fun _ _ _ h => by omega, fun _ _ _ h => by omega, fun idx _ => ?_⟩
      simp [runInner165]
  | rem + 1, hrem, zCur, zStep, acc, hacc_len, hvStep, hzStep, hzCur, hrun => by
      set b := 165 - (rem + 1)
      have hb_lt : b < 165 := by omega
      set okInit := if b % 8 == 0 then trigNat12Valid (2 * b + 1) 480 else true
      set z1 := if b % 8 == 0 then trigNat12 (2 * b + 1) 480 else zCur
      set z2 := cMulNat z1 z1
      set z3 := cMulNat z2 z1
      set z5 := cMulNat z3 z2
      set z6 := cMulNat z3 z3
      set z7 := cMulNat z5 z2
      set z12 := cMulNat z6 z6
      set z18 := cMulNat z12 z6
      set z24 := cMulNat z12 z12
      set z30 := cMulNat z24 z6
      set z36 := cMulNat z18 z18
      set zbs : List ℕ := [z1, z3, z5, z7, z6, z12, z18, z24, z30, z36]
      set u1 := evalUbNat 1 ((innerDerivBoundS 2 + 59) / 60) (inAmpSign 1) (inAmpMag 1) zbs
      set u2 := evalUbNat 2 ((innerDerivBoundS 3 + 59) / 60) (inAmpSign 2) (inAmpMag 2) zbs
      set u3 := evalUbNat 3 ((innerDerivBoundS 4 + 59) / 60) (inAmpSign 3) (inAmpMag 3) zbs
      set u4 := evalUbNat 4 ((innerDerivBoundS 5 + 59) / 60) (inAmpSign 4) (inAmpMag 4) zbs
      set ehi := expNegHiS (b * b) 1800
      set wt := (tailMulHi invSqrtTwoPiHiS ehi + 14) / 15
      set row := (List.range 11).map fun idx => tailMulHi wt (innerMomTermS idx u1 u2 u3 u4)
      set zNext := cMulNat z1 zStep
      have hrun_def : runInner165 (rem + 1) zCur zStep acc =
        (if (!okInit || !validCSR z1) = true then (false, ([] : List ℕ)) else
        if (!validCSR z2) = true then (false, []) else
        if (!validCSR z3) = true then (false, []) else
        if (!validCSR z5) = true then (false, []) else
        if (!validCSR z6) = true then (false, []) else
        if (!validCSR z7) = true then (false, []) else
        if (!validCSR z12) = true then (false, []) else
        if (!validCSR z18) = true then (false, []) else
        if (!validCSR z24) = true then (false, []) else
        if (!validCSR z30) = true then (false, []) else
        if (!validCSR z36) = true then (false, []) else
        if (!validCSR zNext) = true then (false, []) else
        runInner165 rem zNext zStep (addList11 acc row)) := rfl
      have hrun' : (if (!okInit || !validCSR z1) = true then (false, ([] : List ℕ)) else
        if (!validCSR z2) = true then (false, []) else
        if (!validCSR z3) = true then (false, []) else
        if (!validCSR z5) = true then (false, []) else
        if (!validCSR z6) = true then (false, []) else
        if (!validCSR z7) = true then (false, []) else
        if (!validCSR z12) = true then (false, []) else
        if (!validCSR z18) = true then (false, []) else
        if (!validCSR z24) = true then (false, []) else
        if (!validCSR z30) = true then (false, []) else
        if (!validCSR z36) = true then (false, []) else
        if (!validCSR zNext) = true then (false, []) else
        runInner165 rem zNext zStep (addList11 acc row)).1 = true := hrun_def ▸ hrun
      rcases pop_guards_12 hrun' with
        ⟨hokInit, hv1, hv2, hv3, hv5, hv6, hv7, hv12, hv18, hv24, hv30, hv36, hvNext, hrun_tail, htree_eq⟩
      have hz1 : ComplexBallS (circleExp (((2 * b + 1 : ℕ) : ℝ) / 480)) (unpackCSR z1) := by
        by_cases hmod : b % 8 = 0
        · have hbeq : (b % 8 == 0) = true := beq_iff_eq.mpr hmod
          have hok : trigNat12Valid (2 * b + 1) 480 = true := by
            dsimp [okInit] at hokInit; rwa [hbeq, ite_eq_left rfl] at hokInit
          have h1 : z1 = trigNat12 (2 * b + 1) 480 := by
            dsimp [z1]; rw [hbeq, ite_eq_left rfl]
          rw [h1]
          exact (trigNat12_sound (by decide) (by omega) hok).2
        · have hbeq : (b % 8 == 0) = false := beq_eq_false_iff_ne.mpr hmod
          have h1 : z1 = zCur := by
            dsimp [z1]; rw [hbeq]; rfl
          rw [h1]
          exact (hzCur hmod).2
      set wBase : ℂ := circleExp (((2 * b + 1 : ℕ) : ℝ) / 480)
      have hz2 := cMulNat_sound hv1 hv1 hv2 hz1 hz1
      have hz3 := cMulNat_sound hv2 hv1 hv3 hz2 hz1
      have hz5 := cMulNat_sound hv3 hv2 hv5 hz3 hz2
      have hz6 := cMulNat_sound hv3 hv3 hv6 hz3 hz3
      have hz7 := cMulNat_sound hv5 hv2 hv7 hz5 hz2
      have hz12 := cMulNat_sound hv6 hv6 hv12 hz6 hz6
      have hz18 := cMulNat_sound hv12 hv6 hv18 hz12 hz6
      have hz24 := cMulNat_sound hv12 hv12 hv24 hz12 hz12
      have hz30 := cMulNat_sound hv24 hv6 hv30 hz24 hz6
      have hz36 := cMulNat_sound hv18 hv18 hv36 hz18 hz18
      let x₀ : ℝ := ((2 * b + 1 : ℕ) : ℝ) / 60
      have hzb_all : ∀ i, i < 10 →
          ComplexBallS (circleExp (innerHarmonicFreq i * x₀)) (unpackCSR (zbs.getD i 0)) := by
        have hw_pow : ∀ k : ℕ, circleExp (((k : ℝ) / 8) * x₀) = wBase ^ k := by
          intro k
          dsimp [wBase, x₀]
          rw [circleExp_pow]; unfold circleExp
          congr 2; push_cast; ring
        intro i hi
        rw [(innerHarmonic_nat_eq hi).2, hw_pow (innerFreqNum i)]
        interval_cases i <;> simp only [innerFreqNum, zbs, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        · rw [pow_one]; exact hz1
        · rw [show wBase ^ 3 = (wBase * wBase) * wBase by ring]; exact hz3
        · rw [show wBase ^ 5 = ((wBase * wBase) * wBase) * (wBase * wBase) by ring]; exact hz5
        · rw [show wBase ^ 7 = (((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase) by ring]; exact hz7
        · rw [show wBase ^ 6 = ((wBase * wBase) * wBase) * ((wBase * wBase) * wBase) by ring]; exact hz6
        · rw [show wBase ^ 12 = (((wBase * wBase) * wBase) * ((wBase * wBase) * wBase)) * (((wBase * wBase) * wBase) * ((wBase * wBase) * wBase)) by ring]; exact hz12
        · rw [show wBase ^ 18 = ((((wBase * wBase) * wBase) * ((wBase * wBase) * wBase)) * (((wBase * wBase) * wBase) * ((wBase * wBase) * wBase))) * (((wBase * wBase) * wBase) * ((wBase * wBase) * wBase)) by ring]; exact hz18
        · rw [show wBase ^ 24 = ((((wBase * wBase) * wBase) * ((wBase * wBase) * wBase)) * (((wBase * wBase) * wBase) * ((wBase * wBase) * wBase))) * ((((wBase * wBase) * wBase) * ((wBase * wBase) * wBase)) * (((wBase * wBase) * wBase) * ((wBase * wBase) * wBase))) by ring]; exact hz24
        · rw [show wBase ^ 30 = (((((wBase * wBase) * wBase) * ((wBase * wBase) * wBase)) * (((wBase * wBase) * wBase) * ((wBase * wBase) * wBase))) * ((((wBase * wBase) * wBase) * ((wBase * wBase) * wBase)) * (((wBase * wBase) * wBase) * ((wBase * wBase) * wBase)))) * (((wBase * wBase) * wBase) * ((wBase * wBase) * wBase)) by ring]; exact hz30
        · rw [show wBase ^ 36 = (((((wBase * wBase) * wBase) * ((wBase * wBase) * wBase)) * (((wBase * wBase) * wBase) * ((wBase * wBase) * wBase))) * (((wBase * wBase) * wBase) * ((wBase * wBase) * wBase))) * (((((wBase * wBase) * wBase) * ((wBase * wBase) * wBase)) * (((wBase * wBase) * wBase) * ((wBase * wBase) * wBase))) * (((wBase * wBase) * wBase) * ((wBase * wBase) * wBase))) by ring]; exact hz36
      have hub_m : ∀ (m : ℕ), 1 ≤ m → m ≤ 4 →
          ∀ x ∈ Set.Icc ((b : ℝ) / 30) (((b + 1 : ℕ) : ℝ) / 30),
            |innerPeriodicWaveDeriv m x| ≤
              (evalUbNat m ((innerDerivBoundS (m + 1) + 59) / 60) (inAmpSign m) (inAmpMag m) zbs : ℝ) /
                (tailScale : ℝ) := by
        intro m hm1 hm4 x hx
        rcases inAmp_sound m hm1 hm4 with ⟨haS, haB⟩
        have hdist : |x - x₀| ≤ 1 / 60 := by
          rcases hx with ⟨hlo, hhi⟩
          dsimp [x₀]; push_cast at hhi ⊢
          rw [abs_le]; constructor <;> linarith
        have hmvt : innerDerivBound (m + 1) * (1 / 60 : ℝ) ≤
            (((innerDerivBoundS (m + 1) + 59) / 60 : ℕ) : ℝ) / (tailScale : ℝ) := by
          calc
            innerDerivBound (m + 1) * (1 / 60 : ℝ)
                ≤ ((innerDerivBoundS (m + 1) : ℝ) / (tailScale : ℝ)) * (1 / 60 : ℝ) :=
                  mul_le_mul_of_nonneg_right (innerDerivBound_le_S (m + 1) (by omega)) (by norm_num)
            _ = ((innerDerivBoundS (m + 1) : ℝ) / 60) / (tailScale : ℝ) := by ring
            _ ≤ (((innerDerivBoundS (m + 1) + 59) / 60 : ℕ) : ℝ) / (tailScale : ℝ) :=
                  div_le_div_of_nonneg_right (real_div_le_nat_ceil_div (by decide : 0 < 60))
                    (le_of_lt tailScale_real_pos)
        exact evalUbNat_sound 10 innerHarmonicAmp innerHarmonicFreq m
          ((innerDerivBoundS (m + 1) + 59) / 60) x x₀ (1 / 60)
          (abs_innerPeriodicWaveDeriv_le (m + 1)) (inAmpSign m) (inAmpMag m) zbs
          rfl haS haB hzb_all hdist hmvt
      have hzNext_ball :
          ComplexBallS (circleExp (((2 * (165 - rem) + 1 : ℕ) : ℝ) / 480)) (unpackCSR zNext) := by
        have hmul_ce : circleExp (((2 * (165 - rem) + 1 : ℕ) : ℝ) / 480) =
            circleExp (((2 * b + 1 : ℕ) : ℝ) / 480) * circleExp ((2 : ℝ) / 480) := by
          unfold circleExp
          rw [← Complex.exp_add]
          have hb_succ : 165 - rem = b + 1 := by omega
          rw [hb_succ]
          congr 1; push_cast; ring
        rw [hmul_ce]
        exact cMulNat_sound hv1 hvStep hvNext hz1 hzStep
      have hrow_len : row.length = 11 := by simp [row]
      have hadd_len : (addList11 acc row).length = 11 := by
        rw [addList11_length acc row (hacc_len.trans hrow_len.symm), hacc_len]
      rcases runInner165_spec rem (by omega) zNext zStep (addList11 acc row) hadd_len
        hvStep hzStep (fun _ => ⟨hvNext, hzNext_ball⟩) hrun_tail with ⟨B_sub, hB_nn, hB_bd, hB_sum⟩
      let B_all : ℕ → ℕ → ℝ := fun idx k =>
        if k = b then (innerMomTermS idx u1 u2 u3 u4 : ℝ) / (tailScale : ℝ) else B_sub idx k
      refine ⟨B_all, ?_, ?_, ?_⟩
      · intro k idx hk_lo hk_hi hidx
        dsimp [B_all]
        split_ifs with hkb
        · positivity
        · exact hB_nn k idx (by omega) hk_hi hidx
      · intro k idx hk_lo hk_hi hidx x hx
        dsimp [B_all]
        split_ifs with hkb
        · subst hkb
          exact innerMomReal_le_innerMomTermS hidx
            (hub_m 1 (by decide) (by decide) x hx)
            (hub_m 2 (by decide) (by decide) x hx)
            (hub_m 3 (by decide) (by decide) x hx)
            (hub_m 4 (by decide) (by decide) x hx)
        · exact hB_bd k idx (by omega) hk_hi hidx x hx
      · intro idx hidx
        have hico_eq : Finset.Ico b 165 = insert b (Finset.Ico (165 - rem) 165) := by
          ext k
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hb_nmem : b ∉ Finset.Ico (165 - rem) 165 := by simp [Finset.mem_Ico]; omega
        rw [hico_eq, Finset.sum_insert hb_nmem]
        have hsum_congr :
            (∑ k ∈ Finset.Ico (165 - rem) 165,
              B_all idx k * ((√(2 * π))⁻¹ * Real.exp (-(((k : ℝ) / 30) ^ 2) / 2))) =
            ∑ k ∈ Finset.Ico (165 - rem) 165,
              B_sub idx k * ((√(2 * π))⁻¹ * Real.exp (-(((k : ℝ) / 30) ^ 2) / 2)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : k ≠ b := by simp [Finset.mem_Ico] at hk; omega
          simp [B_all, hne]
        have hBb : B_all idx b = (innerMomTermS idx u1 u2 u3 u4 : ℝ) / (tailScale : ℝ) := by
          simp [B_all]
        rw [hsum_congr, hBb]
        have hexp_b : Real.exp (-(((b : ℝ) / 30) ^ 2) / 2) ≤ (ehi : ℝ) / (tailScale : ℝ) := by
          have harg : -(((b : ℝ) / 30) ^ 2) / 2 = -((b * b : ℕ) : ℝ) / (1800 : ℝ) := by
            push_cast; ring
          rw [harg]
          exact exp_neg_le_expNegHiS (b * b) 1800 (by decide)
        have hwt_le : (1 / 15 : ℝ) * ((√(2 * π))⁻¹ * Real.exp (-(((b : ℝ) / 30) ^ 2) / 2)) ≤
            (wt : ℝ) / (tailScale : ℝ) := by
          have hprod := tailMulHi_sound (by positivity) (by positivity) inv_sqrt_two_pi_le_S hexp_b
          calc
            (1 / 15 : ℝ) * ((√(2 * π))⁻¹ * Real.exp (-(((b : ℝ) / 30) ^ 2) / 2))
                ≤ (1 / 15 : ℝ) * ((tailMulHi invSqrtTwoPiHiS ehi : ℝ) / (tailScale : ℝ)) :=
                  mul_le_mul_of_nonneg_left hprod (by norm_num)
            _ = ((tailMulHi invSqrtTwoPiHiS ehi : ℝ) / 15) / (tailScale : ℝ) := by ring
            _ ≤ (wt : ℝ) / (tailScale : ℝ) :=
                  div_le_div_of_nonneg_right (real_div_le_nat_ceil_div (by decide : 0 < 15))
                    (le_of_lt tailScale_real_pos)
        have hterm_le :
            (1 / 15 : ℝ) * (((innerMomTermS idx u1 u2 u3 u4 : ℝ) / (tailScale : ℝ)) *
              ((√(2 * π))⁻¹ * Real.exp (-(((b : ℝ) / 30) ^ 2) / 2))) ≤
            (row.getD idx 0 : ℝ) / (tailScale : ℝ) := by
          have hrow_idx : row.getD idx 0 = tailMulHi wt (innerMomTermS idx u1 u2 u3 u4) := by
            dsimp [row]
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
            rfl
          rw [hrow_idx]
          calc
            (1 / 15 : ℝ) * (((innerMomTermS idx u1 u2 u3 u4 : ℝ) / (tailScale : ℝ)) *
                ((√(2 * π))⁻¹ * Real.exp (-(((b : ℝ) / 30) ^ 2) / 2)))
                = ((1 / 15 : ℝ) * ((√(2 * π))⁻¹ * Real.exp (-(((b : ℝ) / 30) ^ 2) / 2))) *
                    ((innerMomTermS idx u1 u2 u3 u4 : ℝ) / (tailScale : ℝ)) := by ring
            _ ≤ (tailMulHi wt (innerMomTermS idx u1 u2 u3 u4) : ℝ) / (tailScale : ℝ) :=
                  tailMulHi_sound (by positivity) (by positivity) hwt_le le_rfl
        have hadd_get := addList11_getD acc row idx (hacc_len.trans hrow_len.symm)
          (by rw [hacc_len]; exact hidx)
        have hsub_idx := hB_sum idx hidx
        rw [hadd_get, Nat.cast_add, add_div] at hsub_idx
        have hres_snd : (runInner165 (rem + 1) zCur zStep acc).2 =
            (runInner165 rem zNext zStep (addList11 acc row)).2 :=
          congrArg Prod.snd (hrun_def.trans htree_eq)
        rw [hres_snd]
        linarith

private def checkInnerAux (tv : Bool) (zStep : ℕ) (res : Bool × List ℕ) : Bool :=
  if !tv then false else
  if !(validCSR zStep) then false else
  if !res.1 then false else
  let top (idx : ℕ) :=
    innerMomTermS idx (innerDerivBoundS 1) (innerDerivBoundS 2)
      (innerDerivBoundS 3) (innerDerivBoundS 4)
  (List.range 11).all fun idx =>
    res.2.getD idx 0 + tailMulHi 580 (top idx) ≤ innerWaveMomCapS idx &&
    innerWaveMomCapS idx * tailScale ≤ innerWaveSqrtMomCapS idx * innerWaveSqrtMomCapS idx &&
    0 < innerWaveSqrtMomCapS idx

private lemma checkInnerAux_unpack {tv : Bool} {zStep : ℕ} {res : Bool × List ℕ}
    (h : checkInnerAux tv zStep res = true) :
    tv = true ∧ validCSR zStep = true ∧ res.1 = true ∧
    ∀ idx, idx < 11 →
      res.2.getD idx 0 + tailMulHi 580
        (innerMomTermS idx (innerDerivBoundS 1) (innerDerivBoundS 2)
          (innerDerivBoundS 3) (innerDerivBoundS 4)) ≤ innerWaveMomCapS idx ∧
      innerWaveMomCapS idx * tailScale ≤ innerWaveSqrtMomCapS idx * innerWaveSqrtMomCapS idx ∧
      0 < innerWaveSqrtMomCapS idx := by
  unfold checkInnerAux at h
  cases tv with
  | false => simp at h
  | true =>
    cases hvs : validCSR zStep with
    | false => simp [hvs] at h
    | true =>
      cases hr1 : res.1 with
      | false => simp [hvs, hr1] at h
      | true =>
        simp only [hvs, hr1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨rfl, rfl, rfl, fun idx hidx =>
          ⟨(h idx hidx).1.1, (h idx hidx).1.2, (h idx hidx).2⟩⟩

private lemma integral_innerMomReal_le_gen (idx : ℕ) (hidx : idx < 11)
    (tv : Bool) (zStep : ℕ) (res : Bool × List ℕ)
    (hraw : checkInnerAux tv zStep res = true)
    (htrig : tv = true → ComplexBallS (circleExp ((2 : ℝ) / 480)) (unpackCSR zStep))
    (hspec : validCSR zStep = true →
      ComplexBallS (circleExp ((2 : ℝ) / 480)) (unpackCSR zStep) →
      res.1 = true →
      ∃ B : ℕ → ℕ → ℝ,
        (∀ (b j : ℕ), 0 ≤ b → b < 165 → j < 11 → 0 ≤ B j b) ∧
        (∀ (b j : ℕ), 0 ≤ b → b < 165 → j < 11 →
          ∀ x ∈ Set.Icc ((b : ℝ) / 30) (((b + 1 : ℕ) : ℝ) / 30),
            innerMomReal j x ≤ B j b) ∧
        (∀ j, j < 11 →
          (((List.replicate 11 0).getD j 0 : ℕ) : ℝ) / (tailScale : ℝ) +
            (1 / 15 : ℝ) *
              (∑ b ∈ Finset.Ico (165 - 165) 165,
                B j b * ((√(2 * π))⁻¹ * Real.exp (-(((b : ℝ) / 30) ^ 2) / 2))) ≤
            (res.2.getD j 0 : ℝ) / (tailScale : ℝ))) :
    (∫ x : ℝ, innerMomReal idx x ∂(gaussianReal 0 1)) ≤
      ((innerWaveSqrtMomCapS idx : ℝ) / (tailScale : ℝ)) ^ 2 ∧
    0 < innerWaveSqrtMomCapS idx := by
  rcases checkInnerAux_unpack hraw with ⟨htv, hvStep, hres1, hall⟩
  rcases hall idx hidx with ⟨hcap1, hcap2, hpos⟩
  refine ⟨?_, hpos⟩
  have hzStep := htrig htv
  rcases hspec hvStep hzStep hres1 with ⟨B, hB_nn, hB_bd, hB_sum⟩
  have hf_meas : Measurable (innerMomReal idx) := by
    unfold innerMomReal innerPeriodicWaveDeriv
    have h1 := (continuous_sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq 1).measurable
    have h2 := (continuous_sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq 2).measurable
    have h3 := (continuous_sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq 3).measurable
    have h4 := (continuous_sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq 4).measurable
    interval_cases idx <;> dsimp <;> fun_prop
  have hf_even : ∀ x, innerMomReal idx (-x) = innerMomReal idx x := by
    intro x
    have hp : ∀ m : ℕ, (innerPeriodicWaveDeriv m (-x)) ^ 2 = (innerPeriodicWaveDeriv m x) ^ 2 := by
      intro m
      have hneg : innerPeriodicWaveDeriv m (-x) =
          (if Even m then (-1 : ℝ) else 1) * innerPeriodicWaveDeriv m x := by
        unfold innerPeriodicWaveDeriv sinePolyDeriv
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have harg : innerHarmonicFreq i * (-x) = -(innerHarmonicFreq i * x) := by ring
        rw [harg, trigPhase_neg]; ring
      rw [hneg]
      by_cases hm : Even m <;> simp [hm]
    interval_cases idx <;> simp only [innerMomReal]
    · exact hp 1
    · calc (innerPeriodicWaveDeriv 1 (-x)) ^ 4 = ((innerPeriodicWaveDeriv 1 (-x)) ^ 2) ^ 2 := by ring
        _ = (innerPeriodicWaveDeriv 1 x) ^ 4 := by rw [hp 1]; ring
    · calc (innerPeriodicWaveDeriv 1 (-x)) ^ 6 = ((innerPeriodicWaveDeriv 1 (-x)) ^ 2) ^ 3 := by ring
        _ = (innerPeriodicWaveDeriv 1 x) ^ 6 := by rw [hp 1]; ring
    · calc (innerPeriodicWaveDeriv 1 (-x)) ^ 8 = ((innerPeriodicWaveDeriv 1 (-x)) ^ 2) ^ 4 := by ring
        _ = (innerPeriodicWaveDeriv 1 x) ^ 8 := by rw [hp 1]; ring
    · exact hp 2
    · calc (innerPeriodicWaveDeriv 2 (-x)) ^ 4 = ((innerPeriodicWaveDeriv 2 (-x)) ^ 2) ^ 2 := by ring
        _ = (innerPeriodicWaveDeriv 2 x) ^ 4 := by rw [hp 2]; ring
    · exact hp 3
    · exact hp 4
    · rw [hp 1, hp 2]
    · have h4 : (innerPeriodicWaveDeriv 1 (-x)) ^ 4 = (innerPeriodicWaveDeriv 1 x) ^ 4 := by
        calc (innerPeriodicWaveDeriv 1 (-x)) ^ 4 = ((innerPeriodicWaveDeriv 1 (-x)) ^ 2) ^ 2 := by ring
          _ = (innerPeriodicWaveDeriv 1 x) ^ 4 := by rw [hp 1]; ring
      rw [h4, hp 2]
    · rw [hp 1, hp 3]
  have hf_nn : ∀ x, 0 ≤ innerMomReal idx x := by
    intro x; interval_cases idx <;> simp only [innerMomReal] <;> positivity
  set topIdx := innerMomTermS idx (innerDerivBoundS 1) (innerDerivBoundS 2)
    (innerDerivBoundS 3) (innerDerivBoundS 4)
  have hf_top : ∀ x, innerMomReal idx x ≤ (topIdx : ℝ) / (tailScale : ℝ) := fun x =>
    innerMomReal_le_innerMomTermS hidx
      ((abs_innerPeriodicWaveDeriv_le 1 x).trans (innerDerivBound_le_S 1 (by decide)))
      ((abs_innerPeriodicWaveDeriv_le 2 x).trans (innerDerivBound_le_S 2 (by decide)))
      ((abs_innerPeriodicWaveDeriv_le 3 x).trans (innerDerivBound_le_S 3 (by decide)))
      ((abs_innerPeriodicWaveDeriv_le 4 x).trans (innerDerivBound_le_S 4 (by decide)))
  have hbox := integral_even_box_markov_gaussianReal_le hf_meas hf_even hf_nn hf_top
    (B idx) (fun i hi => hB_nn i idx (Nat.zero_le i) hi hidx)
    (fun i hi x hx => hB_bd i idx (Nat.zero_le i) hi hidx x hx)
  have hmk_const : ((oddDoubleFact 12 : ℝ) / ((11 / 2 : ℝ) ^ 24)) ≤ (580 : ℝ) / (tailScale : ℝ) := by
    dsimp [oddDoubleFact, tailScale]; norm_num
  have hmk_prod :
      ((topIdx : ℝ) / (tailScale : ℝ)) * ((oddDoubleFact 12 : ℝ) / ((11 / 2 : ℝ) ^ 24)) ≤
        (tailMulHi 580 topIdx : ℝ) / (tailScale : ℝ) := by
    rw [mul_comm]
    exact tailMulHi_sound (by positivity) (by positivity) hmk_const le_rfl
  have hsum_range : Finset.Ico (165 - 165) 165 = Finset.range 165 := by
    rw [Nat.sub_self, ← Finset.range_eq_Ico]
  have hrep0 : (((List.replicate 11 0).getD idx 0 : ℕ) : ℝ) / (tailScale : ℝ) = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hidx]; simp
  have hsum1 := hB_sum idx hidx
  rw [hrep0, zero_add, hsum_range] at hsum1
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  have hle_mom : (∫ x : ℝ, innerMomReal idx x ∂(gaussianReal 0 1)) ≤
      (innerWaveMomCapS idx : ℝ) / (tailScale : ℝ) := by
    calc
      (∫ x : ℝ, innerMomReal idx x ∂(gaussianReal 0 1))
          ≤ (res.2.getD idx 0 : ℝ) / (tailScale : ℝ) +
              (tailMulHi 580 topIdx : ℝ) / (tailScale : ℝ) :=
            hbox.trans (add_le_add hsum1 hmk_prod)
      _ = ((res.2.getD idx 0 + tailMulHi 580 topIdx : ℕ) : ℝ) / (tailScale : ℝ) := by
            push_cast; ring
      _ ≤ (innerWaveMomCapS idx : ℝ) / (tailScale : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hcap1) (le_of_lt hS)
  calc
    (∫ x : ℝ, innerMomReal idx x ∂(gaussianReal 0 1))
        ≤ ((innerWaveMomCapS idx * tailScale : ℕ) : ℝ) / ((tailScale : ℝ) ^ 2) := by
          refine hle_mom.trans_eq ?_
          push_cast; field_simp [ne_of_gt hS]
    _ ≤ (((innerWaveSqrtMomCapS idx * innerWaveSqrtMomCapS idx : ℕ)) : ℝ) /
          ((tailScale : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hcap2) (by positivity)
    _ = ((innerWaveSqrtMomCapS idx : ℝ) / (tailScale : ℝ)) ^ 2 := by push_cast; ring

theorem integral_innerMomReal_le (idx : ℕ) (hidx : idx < 11) :
    (∫ x : ℝ, innerMomReal idx x ∂(gaussianReal 0 1)) ≤
      ((innerWaveSqrtMomCapS idx : ℝ) / (tailScale : ℝ)) ^ 2 ∧
    0 < innerWaveSqrtMomCapS idx :=
  integral_innerMomReal_le_gen idx hidx
    (trigNat12Valid 2 480) (trigNat12 2 480)
    (runInner165 165 (trigNat12 2 480) (trigNat12 2 480) (List.replicate 11 0))
    all_three_tail_certificates_true.1
    (fun htv => (trigNat12_sound (by decide : 0 < 480) (by decide : 2 ≤ 4 * 480) htv).2)
    (fun hvStep hzStep hres1 =>
      runInner165_spec 165 le_rfl (trigNat12 2 480) (trigNat12 2 480) (List.replicate 11 0)
        (by simp) hvStep hzStep (by simp) hres1)

def degListProd : List ℕ → ℝ → ℝ
  | [], _ => 1
  | d :: ds, x => innerPeriodicWaveDeriv d x * degListProd ds x

def degListSqrtCapS : List ℕ → ℕ
  | [] => tailScale
  | [1] => innerWaveSqrtMomCapS 0
  | [1, 1] => innerWaveSqrtMomCapS 1
  | [1, 1, 1] => innerWaveSqrtMomCapS 2
  | [1, 1, 1, 1] => innerWaveSqrtMomCapS 3
  | [2] => innerWaveSqrtMomCapS 4
  | [2, 2] => innerWaveSqrtMomCapS 5
  | [3] => innerWaveSqrtMomCapS 6
  | [4] => innerWaveSqrtMomCapS 7
  | [1, 2] => innerWaveSqrtMomCapS 8
  | [2, 1] => innerWaveSqrtMomCapS 8
  | [1, 1, 2] => innerWaveSqrtMomCapS 9
  | [1, 2, 1] => innerWaveSqrtMomCapS 9
  | [2, 1, 1] => innerWaveSqrtMomCapS 9
  | [1, 3] => innerWaveSqrtMomCapS 10
  | [3, 1] => innerWaveSqrtMomCapS 10
  | _ => 0

def allValidDegLists : List (List ℕ) :=
  [[], [1], [1, 1], [1, 1, 1], [1, 1, 1, 1], [2], [2, 2], [3], [4],
   [1, 2], [2, 1], [1, 1, 2], [1, 2, 1], [2, 1, 1], [1, 3], [3, 1]]

def degListValid (dl : List ℕ) : Bool :=
  allValidDegLists.contains dl

lemma integral_degListProd_sq_le {dl : List ℕ} (hv : degListValid dl = true) :
    (∫ x : ℝ, (degListProd dl x) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((degListSqrtCapS dl : ℝ) / (tailScale : ℝ)) ^ 2 ∧
    0 < degListSqrtCapS dl ∧
    Measurable (degListProd dl) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |degListProd dl x| ≤ M := by
  have hmeas_all : ∀ l : List ℕ, Measurable (degListProd l) := by
    intro l
    induction l with
    | nil => change Measurable (fun _ : ℝ => (1 : ℝ)); fun_prop
    | cons d ds ih =>
        change Measurable (fun x : ℝ => innerPeriodicWaveDeriv d x * degListProd ds x)
        exact ((continuous_sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq d).measurable).mul ih
  have hbd_all : ∀ l : List ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |degListProd l x| ≤ M := by
    intro l
    induction l with
    | nil => exact ⟨1, by norm_num, fun _ => by simp [degListProd]⟩
    | cons d ds ih =>
        rcases ih with ⟨M, hM, hds⟩
        refine ⟨innerDerivBound d * M, mul_nonneg ((abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le d 0)) hM,
          fun x => ?_⟩
        unfold degListProd
        rw [abs_mul]
        exact mul_le_mul (abs_innerPeriodicWaveDeriv_le d x) (hds x) (abs_nonneg _)
          ((abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le d 0))
  unfold degListValid allValidDegLists at hv
  rw [List.contains_iff_mem] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, tailScale_pos, hmeas_all _, hbd_all _⟩
    simp [degListProd, degListSqrtCapS, div_self (ne_of_gt tailScale_real_pos)]
  · rcases integral_innerMomReal_le 0 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [1] x) ^ 2) = innerMomReal 0 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1
  · rcases integral_innerMomReal_le 1 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [1, 1] x) ^ 2) = innerMomReal 1 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1
  · rcases integral_innerMomReal_le 2 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [1, 1, 1] x) ^ 2) = innerMomReal 2 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1
  · rcases integral_innerMomReal_le 3 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [1, 1, 1, 1] x) ^ 2) = innerMomReal 3 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1
  · rcases integral_innerMomReal_le 4 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [2] x) ^ 2) = innerMomReal 4 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1
  · rcases integral_innerMomReal_le 5 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [2, 2] x) ^ 2) = innerMomReal 5 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1
  · rcases integral_innerMomReal_le 6 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [3] x) ^ 2) = innerMomReal 6 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1
  · rcases integral_innerMomReal_le 7 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [4] x) ^ 2) = innerMomReal 7 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1
  · rcases integral_innerMomReal_le 8 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [1, 2] x) ^ 2) = innerMomReal 8 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1
  · rcases integral_innerMomReal_le 8 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [2, 1] x) ^ 2) = innerMomReal 8 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1
  · rcases integral_innerMomReal_le 9 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [1, 1, 2] x) ^ 2) = innerMomReal 9 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1
  · rcases integral_innerMomReal_le 9 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [1, 2, 1] x) ^ 2) = innerMomReal 9 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1
  · rcases integral_innerMomReal_le 9 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [2, 1, 1] x) ^ 2) = innerMomReal 9 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1
  · rcases integral_innerMomReal_le 10 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [1, 3] x) ^ 2) = innerMomReal 10 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1
  · rcases integral_innerMomReal_le 10 (by decide) with ⟨h1, h2⟩
    refine ⟨?_, h2, hmeas_all _, hbd_all _⟩
    have hfn : (fun x : ℝ => (degListProd [3, 1] x) ^ 2) = innerMomReal 10 := by
      ext x; simp only [degListProd, innerMomReal]; ring
    rw [hfn]; exact h1

end

end TruthMines.RealGrothendieckConstant
