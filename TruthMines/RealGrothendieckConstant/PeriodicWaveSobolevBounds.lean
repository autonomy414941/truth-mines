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



/-! ## Section 3: Joint-`s` `w`-Conditional Outer Smoothed Jet Energy (`rn ∈ {164, 174}`) -/

lemma integral_sum_sq_le_sq_sum_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {k : ℕ} (f : Fin k → Ω → ℝ) (b : Fin k → ℝ) {M : ℝ}
    (hmeas : ∀ i, Measurable (f i))
    (hbd : ∀ i ω, |f i ω| ≤ M)
    (hb : ∀ i, 0 ≤ b i)
    (hsq : ∀ i, (∫ ω, (f i ω) ^ 2 ∂μ) ≤ (b i) ^ 2) :
    (∫ ω, (∑ i : Fin k, f i ω) ^ 2 ∂μ) ≤ (∑ i : Fin k, b i) ^ 2 := by
  by_cases hk : k = 0
  · subst hk; simp
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    let B : ℝ := ∑ i : Fin k, b i
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ => hb i
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let D : ℝ := 2 * ((k : ℝ) * B + (k : ℝ) ^ 2 + 1)
    have hD_pos : 0 < D := by positivity
    let δ : ℝ := min 1 (ε / D)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hD_pos)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le2 : δ ≤ ε / D := min_le_right _ _
    have hb_pos : ∀ i : Fin k, 0 < b i + δ := fun i => add_pos_of_nonneg_of_pos (hb i) hδ_pos
    have hsq_δ : ∀ i : Fin k, (∫ ω, (f i ω) ^ 2 ∂μ) ≤ (b i + δ) ^ 2 := fun i =>
      (hsq i).trans (by nlinarith [hb i])
    have hmain := integral_sum_sq_le_sq_sum f (fun i => b i + δ) hmeas hbd hb_pos hsq_δ
    have hsum_eq : (∑ i : Fin k, (b i + δ)) = B + (k : ℝ) * δ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum_eq] at hmain
    have hgap : (B + (k : ℝ) * δ) ^ 2 < B ^ 2 + ε := by
      have h1 : (B + (k : ℝ) * δ) ^ 2 - B ^ 2 = δ * (2 * (k : ℝ) * B + (k : ℝ) ^ 2 * δ) := by ring
      have h2 : 2 * (k : ℝ) * B + (k : ℝ) ^ 2 * δ < D := by
        dsimp [D]
        have : (k : ℝ) ^ 2 * δ ≤ (k : ℝ) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hδ_le1 (by positivity)
        nlinarith
      have h3 : δ * (2 * (k : ℝ) * B + (k : ℝ) ^ 2 * δ) < δ * D :=
        mul_lt_mul_of_pos_left h2 hδ_pos
      have h4 : δ * D ≤ ε := (le_div_iff₀ hD_pos).mp hδ_le2
      linarith
    exact lt_of_le_of_lt hmain hgap

/-- `k`-th derivative with respect to `s` (`0 ≤ k ≤ 4`) of
`s ↦ smoothedSign1DDeriv p r (√r * w + outerPeriodicShift s)`. -/
def outerSmoothedJet (r : ℝ) (p : ℕ) : ℕ → ℝ → ℝ → ℝ
  | 0, w, s => smoothedSign1DDeriv p r (√r * w + outerPeriodicShift s)
  | 1, w, s =>
      smoothedSign1DDeriv (p + 1) r (√r * w + outerPeriodicShift s) *
        outerPeriodicShiftDeriv 1 s
  | 2, w, s =>
      smoothedSign1DDeriv (p + 2) r (√r * w + outerPeriodicShift s) *
          (outerPeriodicShiftDeriv 1 s) ^ 2 +
        smoothedSign1DDeriv (p + 1) r (√r * w + outerPeriodicShift s) *
          outerPeriodicShiftDeriv 2 s
  | 3, w, s =>
      smoothedSign1DDeriv (p + 3) r (√r * w + outerPeriodicShift s) *
          (outerPeriodicShiftDeriv 1 s) ^ 3 +
        3 * smoothedSign1DDeriv (p + 2) r (√r * w + outerPeriodicShift s) *
          (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s) +
        smoothedSign1DDeriv (p + 1) r (√r * w + outerPeriodicShift s) *
          outerPeriodicShiftDeriv 3 s
  | 4, w, s =>
      smoothedSign1DDeriv (p + 4) r (√r * w + outerPeriodicShift s) *
          (outerPeriodicShiftDeriv 1 s) ^ 4 +
        6 * smoothedSign1DDeriv (p + 3) r (√r * w + outerPeriodicShift s) *
          ((outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 2 s) +
        smoothedSign1DDeriv (p + 2) r (√r * w + outerPeriodicShift s) *
          (3 * (outerPeriodicShiftDeriv 2 s) ^ 2 +
            4 * outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s) +
        smoothedSign1DDeriv (p + 1) r (√r * w + outerPeriodicShift s) *
          outerPeriodicShiftDeriv 4 s
  | _ + 5, _, _ => 0

lemma continuous_outerSmoothedJet {r : ℝ} (hr1 : r < 1) (p k : ℕ) :
    Continuous (fun ws : ℝ × ℝ => outerSmoothedJet r p k ws.1 ws.2) := by
  have hc_shift : Continuous outerPeriodicShift :=
    continuous_sinePolyDeriv 8 outerHarmonicAmp outerHarmonicFreq 0
  have hc_f : ∀ m : ℕ, Continuous (fun ws : ℝ × ℝ =>
      smoothedSign1DDeriv m r (√r * ws.1 + outerPeriodicShift ws.2)) := fun m =>
    (continuous_smoothedSign1DDeriv hr1 m).comp
      ((continuous_const.mul continuous_fst).add (hc_shift.comp continuous_snd))
  have hc_u : ∀ j : ℕ, Continuous (fun ws : ℝ × ℝ => outerPeriodicShiftDeriv j ws.2) := fun j =>
    (continuous_sinePolyDeriv 8 outerHarmonicAmp outerHarmonicFreq j).comp continuous_snd
  match k with
  | 0 => exact hc_f p
  | 1 => exact (hc_f (p + 1)).mul (hc_u 1)
  | 2 => exact ((hc_f (p + 2)).mul ((hc_u 1).pow 2)).add ((hc_f (p + 1)).mul (hc_u 2))
  | 3 =>
      exact (((hc_f (p + 3)).mul ((hc_u 1).pow 3)).add
        ((continuous_const.mul (hc_f (p + 2))).mul ((hc_u 1).mul (hc_u 2)))).add
        ((hc_f (p + 1)).mul (hc_u 3))
  | 4 =>
      exact ((((hc_f (p + 4)).mul ((hc_u 1).pow 4)).add
        ((continuous_const.mul (hc_f (p + 3))).mul (((hc_u 1).pow 2).mul (hc_u 2)))).add
        ((hc_f (p + 2)).mul (((continuous_const.mul ((hc_u 2).pow 2))).add
          ((continuous_const.mul (hc_u 1)).mul (hc_u 3))))).add
        ((hc_f (p + 1)).mul (hc_u 4))
  | _ + 5 => exact continuous_const

lemma exists_bound_outerSmoothedJet {r : ℝ} (hr1 : r < 1) (p k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w s, |outerSmoothedJet r p k w s| ≤ M := by
  rcases exists_bound_smoothedSign1DDeriv hr1 p with ⟨B0, hB0, h0⟩
  rcases exists_bound_smoothedSign1DDeriv hr1 (p + 1) with ⟨B1, hB1, h1⟩
  rcases exists_bound_smoothedSign1DDeriv hr1 (p + 2) with ⟨B2, hB2, h2⟩
  rcases exists_bound_smoothedSign1DDeriv hr1 (p + 3) with ⟨B3, hB3, h3⟩
  rcases exists_bound_smoothedSign1DDeriv hr1 (p + 4) with ⟨B4, hB4, h4⟩
  let D1 := outerDerivBound 1
  let D2 := outerDerivBound 2
  let D3 := outerDerivBound 3
  let D4 := outerDerivBound 4
  have hD1 : 0 ≤ D1 := (abs_nonneg _).trans (abs_outerPeriodicShiftDeriv_le 1 0)
  have hD2 : 0 ≤ D2 := (abs_nonneg _).trans (abs_outerPeriodicShiftDeriv_le 2 0)
  have hD3 : 0 ≤ D3 := (abs_nonneg _).trans (abs_outerPeriodicShiftDeriv_le 3 0)
  have hD4 : 0 ≤ D4 := (abs_nonneg _).trans (abs_outerPeriodicShiftDeriv_le 4 0)
  have hu1 : ∀ s, |outerPeriodicShiftDeriv 1 s| ≤ D1 := abs_outerPeriodicShiftDeriv_le 1
  have hu2 : ∀ s, |outerPeriodicShiftDeriv 2 s| ≤ D2 := abs_outerPeriodicShiftDeriv_le 2
  have hu3 : ∀ s, |outerPeriodicShiftDeriv 3 s| ≤ D3 := abs_outerPeriodicShiftDeriv_le 3
  have hu4 : ∀ s, |outerPeriodicShiftDeriv 4 s| ≤ D4 := abs_outerPeriodicShiftDeriv_le 4
  match k with
  | 0 => exact ⟨B0, hB0, fun w s => h0 _⟩
  | 1 =>
      refine ⟨B1 * D1, by positivity, fun w s => ?_⟩
      unfold outerSmoothedJet; rw [abs_mul]
      exact mul_le_mul (h1 _) (hu1 s) (abs_nonneg _) hB1
  | 2 =>
      refine ⟨B2 * D1 ^ 2 + B1 * D2, by positivity, fun w s => ?_⟩
      unfold outerSmoothedJet
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_pow]
        exact mul_le_mul (h2 _) (pow_le_pow_left₀ (abs_nonneg _) (hu1 s) 2) (by positivity) hB2
      · rw [abs_mul]; exact mul_le_mul (h1 _) (hu2 s) (abs_nonneg _) hB1
  | 3 =>
      refine ⟨B3 * D1 ^ 3 + 3 * B2 * (D1 * D2) + B1 * D3, by positivity, fun w s => ?_⟩
      unfold outerSmoothedJet
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul, abs_pow]
        exact mul_le_mul (h3 _) (pow_le_pow_left₀ (abs_nonneg _) (hu1 s) 3) (by positivity) hB3
      · rw [abs_mul, abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h2 _) (by norm_num))
          (mul_le_mul (hu1 s) (hu2 s) (abs_nonneg _) hD1) (by positivity) (by positivity)
      · rw [abs_mul]; exact mul_le_mul (h1 _) (hu3 s) (abs_nonneg _) hB1
  | 4 =>
      refine ⟨B4 * D1 ^ 4 + 6 * B3 * (D1 ^ 2 * D2) + B2 * (3 * D2 ^ 2 + 4 * D1 * D3) + B1 * D4,
        by positivity, fun w s => ?_⟩
      unfold outerSmoothedJet
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
      · rw [abs_mul, abs_pow]
        exact mul_le_mul (h4 _) (pow_le_pow_left₀ (abs_nonneg _) (hu1 s) 4) (by positivity) hB4
      · rw [abs_mul, abs_mul, abs_mul, abs_pow, show |(6 : ℝ)| = 6 by norm_num]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (h3 _) (by norm_num))
          (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hu1 s) 2) (hu2 s) (abs_nonneg _) (by positivity))
          (by positivity) (by positivity)
      · rw [abs_mul]
        refine mul_le_mul (h2 _) ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) hB2
        · rw [abs_mul, abs_pow, show |(3 : ℝ)| = 3 by norm_num]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hu2 s) 2) (by norm_num)
        · rw [abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
          nlinarith [hu1 s, hu3 s, abs_nonneg (outerPeriodicShiftDeriv 1 s),
            abs_nonneg (outerPeriodicShiftDeriv 3 s)]
      · rw [abs_mul]; exact mul_le_mul (h1 _) (hu4 s) (abs_nonneg _) hB1
  | _ + 5 => exact ⟨0, le_rfl, fun _ _ => by simp [outerSmoothedJet]⟩

lemma hasDerivAt_outerSmoothedJet {r : ℝ} (hr1 : r < 1) (p : ℕ) {k : ℕ} (hk : k ≤ 3)
    (w s : ℝ) :
    HasDerivAt (outerSmoothedJet r p k w) (outerSmoothedJet r p (k + 1) w s) s := by
  have hdf : ∀ m : ℕ,
      HasDerivAt (fun t : ℝ => smoothedSign1DDeriv m r (√r * w + outerPeriodicShift t))
        (smoothedSign1DDeriv (m + 1) r (√r * w + outerPeriodicShift s) *
          outerPeriodicShiftDeriv 1 s) s := by
    intro m
    have h1 := hasDerivAt_smoothedSign1DDeriv hr1 m (√r * w + outerPeriodicShift s)
    have h2 : HasDerivAt (fun t : ℝ => √r * w + outerPeriodicShift t)
        (outerPeriodicShiftDeriv 1 s) s := by
      unfold outerPeriodicShift outerPeriodicShiftDeriv
      simpa using (hasDerivAt_sinePolyDeriv 8 outerHarmonicAmp outerHarmonicFreq 0 s).const_add (√r * w)
    exact h1.comp s h2
  have hdu : ∀ j : ℕ,
      HasDerivAt (outerPeriodicShiftDeriv j) (outerPeriodicShiftDeriv (j + 1) s) s :=
    fun j => hasDerivAt_sinePolyDeriv 8 outerHarmonicAmp outerHarmonicFreq j s
  interval_cases k
  · exact hdf p
  · unfold outerSmoothedJet
    convert (hdf (p + 1)).mul (hdu 1) using 1
    ring
  · unfold outerSmoothedJet
    convert ((hdf (p + 2)).mul ((hdu 1).pow 2)).add ((hdf (p + 1)).mul (hdu 2)) using 1
    dsimp only [Pi.pow_apply, Pi.mul_apply]; push_cast; ring
  · unfold outerSmoothedJet
    have hterm1 := (hdf (p + 3)).mul ((hdu 1).pow 3)
    have hterm2 := ((hdf (p + 2)).const_mul 3).mul ((hdu 1).mul (hdu 2))
    have hterm3 := (hdf (p + 1)).mul (hdu 3)
    convert (hterm1.add hterm2).add hterm3 using 1
    dsimp only [Pi.pow_apply, Pi.mul_apply]; push_cast; ring

lemma exists_fundamental_domain_8pi (s : ℝ) :
    ∃ s₀ ∈ Set.Icc (0 : ℝ) (4 * π),
      ∀ m : ℕ, |outerPeriodicShiftDeriv m s| = |outerPeriodicShiftDeriv m s₀| := by
  have hper_int : ∀ (m : ℕ) (t : ℝ) (z : ℤ),
      outerPeriodicShiftDeriv m (t + (z : ℝ) * (8 * π)) = outerPeriodicShiftDeriv m t := by
    intro m t z
    induction z using Int.induction_on with
    | zero => simp
    | succ k ih =>
        push_cast at ih ⊢
        have hrew : t + ((k : ℝ) + 1) * (8 * π) = (t + (k : ℝ) * (8 * π)) + 8 * π := by ring
        rw [hrew, outerPeriodicShiftDeriv_periodic, ih]
    | pred k ih =>
        have hstep : t + (-(k : ℝ)) * (8 * π) =
            (t + ((-((k : ℤ)) - 1 : ℤ) : ℝ) * (8 * π)) + 8 * π := by push_cast; ring
        have hp := outerPeriodicShiftDeriv_periodic m (t + ((-((k : ℤ)) - 1 : ℤ) : ℝ) * (8 * π))
        rw [← hstep] at hp
        have hi : t + (-(k : ℝ)) * (8 * π) = t + ((-(k : ℤ) : ℤ) : ℝ) * (8 * π) := by push_cast; ring
        rw [← hp, hi, ih]
  have h8pi : (0 : ℝ) < 8 * π := by positivity
  let z : ℤ := Int.floor (s / (8 * π))
  let t : ℝ := s - (z : ℝ) * (8 * π)
  have hs_eq : s = t + (z : ℝ) * (8 * π) := by dsimp [t]; ring
  have ht_lo : 0 ≤ t := by
    have := (le_div_iff₀ h8pi).mp (Int.floor_le (s / (8 * π)))
    dsimp [t]; linarith
  have ht_hi : t < 8 * π := by
    have := (div_lt_iff₀ h8pi).mp (Int.lt_floor_add_one (s / (8 * π)))
    dsimp [t]; linarith
  by_cases h4 : t ≤ 4 * π
  · refine ⟨t, ⟨ht_lo, h4⟩, fun m => ?_⟩
    rw [hs_eq, hper_int]
  · push Not at h4
    refine ⟨8 * π - t, ⟨by linarith, by linarith⟩, fun m => ?_⟩
    rw [hs_eq, hper_int]
    have ht_eq : t = 8 * π - (8 * π - t) := by ring
    conv_lhs => rw [ht_eq]
    rw [outerPeriodicShiftDeriv_antiperiodic m (8 * π - t), abs_mul]
    have hsign : |(if Even m then (-1 : ℝ) else 1)| = 1 := by
      split_ifs <;> norm_num
    rw [hsign, one_mul]

private lemma integral_deg6_gaussianReal_sec3 (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    (∫ z : ℝ,
      (c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + c₄ * z ^ 4 + c₅ * z ^ 5 + c₆ * z ^ 6)
      ∂(gaussianReal 0 1)) =
    c₀ + c₂ + 3 * c₄ + 15 * c₆ := by
  have hint_pow : ∀ n : ℕ, Integrable (fun z : ℝ => gaussianPDFReal 0 1 z * z ^ n) := fun n => by
    simpa using integrable_eval_mul_gaussianPDFReal (Polynomial.X ^ n)
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  let f : ℕ → ℝ → ℝ := fun n z => gaussianPDFReal 0 1 z * z ^ n
  let c : ℕ → ℝ := fun n =>
    match n with
    | 0 => c₀ | 1 => c₁ | 2 => c₂ | 3 => c₃ | 4 => c₄ | 5 => c₅ | _ => c₆
  have hexpand :
      (fun z : ℝ =>
        gaussianPDFReal 0 1 z *
          (c₀ + c₁ * z + c₂ * z ^ 2 + c₃ * z ^ 3 + c₄ * z ^ 4 + c₅ * z ^ 5 + c₆ * z ^ 6)) =
      fun z : ℝ => ∑ n ∈ Finset.range 7, c n * f n z := by
    ext z; simp [Finset.sum_range_succ, c, f]; ring
  rw [hexpand, integral_finsetSum (Finset.range 7) fun n _ => (hint_pow n).const_mul (c n)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    integral_const_mul, c]
  have h0 : ∫ z : ℝ, f 0 z = 1 := by simpa [f, oddDoubleFact] using integral_pow_two_mul_gaussianPDFReal 0
  have h1 : ∫ z : ℝ, f 1 z = 0 := by simpa [f] using integral_pow_odd_mul_gaussianPDFReal 0
  have h2 : ∫ z : ℝ, f 2 z = 1 := by simpa [f, oddDoubleFact] using integral_pow_two_mul_gaussianPDFReal 1
  have h3 : ∫ z : ℝ, f 3 z = 0 := by simpa [f] using integral_pow_odd_mul_gaussianPDFReal 1
  have h4 : ∫ z : ℝ, f 4 z = 3 := by simpa [f, oddDoubleFact] using integral_pow_two_mul_gaussianPDFReal 2
  have h5 : ∫ z : ℝ, f 5 z = 0 := by simpa [f] using integral_pow_odd_mul_gaussianPDFReal 2
  have h6 : ∫ z : ℝ, f 6 z = 15 := by simpa [f, oddDoubleFact] using integral_pow_two_mul_gaussianPDFReal 3
  rw [h0, h1, h2, h3, h4, h5, h6]; ring

lemma integral_smoothedSign1DDeriv_exact_poly {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (L : ℝ) :
    (∫ w : ℝ, (smoothedSign1DDeriv 1 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) =
      (2 / (π * √(1 - r ^ 2))) * Real.exp (-(L ^ 2 / (1 + r))) ∧
    (∫ w : ℝ, (smoothedSign1DDeriv 2 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) =
      ((2 / (π * √(1 - r ^ 2))) * (1 - r ^ 2)⁻¹) * Real.exp (-(L ^ 2 / (1 + r))) *
        (r + (1 - r) * (L ^ 2 / (1 + r))) ∧
    (∫ w : ℝ, (smoothedSign1DDeriv 3 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) =
      ((2 / (π * √(1 - r ^ 2))) * ((1 - r ^ 2)⁻¹) ^ 2) * Real.exp (-(L ^ 2 / (1 + r))) *
        ((2 * r ^ 2 + 1) + 2 * (1 - r) * (2 * r - 1) * (L ^ 2 / (1 + r)) +
          (1 - r) ^ 2 * (L ^ 2 / (1 + r)) ^ 2) ∧
    (∫ w : ℝ, (smoothedSign1DDeriv 4 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) =
      ((2 / (π * √(1 - r ^ 2))) * ((1 - r ^ 2)⁻¹) ^ 3) * Real.exp (-(L ^ 2 / (1 + r))) *
        (3 * r * (2 * r ^ 2 + 3) + 9 * (1 - r) * (2 * r ^ 2 - 2 * r + 1) * (L ^ 2 / (1 + r)) +
          3 * (1 - r) ^ 2 * (3 * r - 2) * (L ^ 2 / (1 + r)) ^ 2 +
          (1 - r) ^ 3 * (L ^ 2 / (1 + r)) ^ 3) := by
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1pr_ne : (1 + r : ℝ) ≠ 0 := ne_of_gt h1pr
  have h1mr_ne : (1 - r : ℝ) ≠ 0 := ne_of_gt h1mr
  have hsq_ne : √(1 - r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mr2)
  have hpi_ne : (π : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  have h1mr_mul : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  have hinv_mul : (1 - r ^ 2)⁻¹ = ((1 - r) * (1 + r))⁻¹ := by rw [h1mr_mul]
  set x : ℝ := L ^ 2 / (1 + r)
  let a : ℝ := √r / √(1 + r)
  let μ : ℝ := (√(1 - r) / (1 + r)) * L
  have ha2 : a ^ 2 = r / (1 + r) := by
    dsimp [a]; rw [div_pow, Real.sq_sqrt (le_of_lt hr0), Real.sq_sqrt (le_of_lt h1pr)]
  have hμ2 : μ ^ 2 = ((1 - r) / (1 + r)) * x := by
    dsimp [μ, x]; rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt h1mr)]
    field_simp [h1pr_ne]
  have hex : -L ^ 2 / (1 + r) = -x := by dsimp [x]; ring
  have hh0 : ∀ u : ℝ, (realHermite 0).eval u = 1 := fun u => by simp [realHermite]
  have hh1 : ∀ u : ℝ, (realHermite 1).eval u = u := fun u => by
    rw [realHermite_succ]; simp [realHermite]
  have hh2 : ∀ u : ℝ, (realHermite 2).eval u = u ^ 2 - 1 := fun u => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, realHermite_succ, show (1 : ℕ) = 0 + 1 from rfl,
      realHermite_succ]; simp [realHermite]; ring
  have hh3 : ∀ u : ℝ, (realHermite 3).eval u = u ^ 3 - 3 * u := fun u => by
    have hr2 : realHermite 2 = Polynomial.X ^ 2 - 1 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, realHermite_succ, show (1 : ℕ) = 0 + 1 from rfl,
        realHermite_succ]; simp [realHermite]; ring
    rw [show (3 : ℕ) = 2 + 1 from rfl, realHermite_succ, hr2]
    simp [Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_X]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_smoothedSign1DDeriv_succ_sq_eq hr0 hr1 0 L, hex]
    simp_rw [hh0]
    simp [pow_zero, mul_one, one_pow]
  · rw [integral_smoothedSign1DDeriv_succ_sq_eq hr0 hr1 1 L, hex]
    simp_rw [hh1]
    have hp : (fun z : ℝ => (a * z + μ) ^ 2) =
        fun z : ℝ => μ ^ 2 + (2 * a * μ) * z + a ^ 2 * z ^ 2 + 0 * z ^ 3 +
          0 * z ^ 4 + 0 * z ^ 5 + 0 * z ^ 6 := by ext z; ring
    change (2 / (π * (1 - r) ^ 1 * √(1 - r ^ 2))) * Real.exp (-x) *
      (∫ z : ℝ, (a * z + μ) ^ 2 ∂(gaussianReal 0 1)) = _
    rw [hp, integral_deg6_gaussianReal_sec3, ha2, hμ2, hinv_mul]
    field_simp [hpi_ne, h1mr_ne, h1pr_ne, hsq_ne]; ring
  · rw [integral_smoothedSign1DDeriv_succ_sq_eq hr0 hr1 2 L, hex]
    simp_rw [hh2]
    have hp : (fun z : ℝ => ((a * z + μ) ^ 2 - 1) ^ 2) =
        fun z : ℝ => (μ ^ 4 - 2 * μ ^ 2 + 1) + (4 * a * μ ^ 3 - 4 * a * μ) * z +
          (6 * a ^ 2 * μ ^ 2 - 2 * a ^ 2) * z ^ 2 + (4 * a ^ 3 * μ) * z ^ 3 +
          a ^ 4 * z ^ 4 + 0 * z ^ 5 + 0 * z ^ 6 := by ext z; ring
    change (2 / (π * (1 - r) ^ 2 * √(1 - r ^ 2))) * Real.exp (-x) *
      (∫ z : ℝ, ((a * z + μ) ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1)) = _
    have ha4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
    have hμ4 : μ ^ 4 = (μ ^ 2) ^ 2 := by ring
    rw [hp, integral_deg6_gaussianReal_sec3, ha4, hμ4, ha2, hμ2, hinv_mul]
    field_simp [hpi_ne, h1mr_ne, h1pr_ne, hsq_ne]; ring
  · rw [integral_smoothedSign1DDeriv_succ_sq_eq hr0 hr1 3 L, hex]
    simp_rw [hh3]
    have hp : (fun z : ℝ => ((a * z + μ) ^ 3 - 3 * (a * z + μ)) ^ 2) =
        fun z : ℝ => (μ ^ 6 - 6 * μ ^ 4 + 9 * μ ^ 2) +
          (6 * a * μ ^ 5 - 24 * a * μ ^ 3 + 18 * a * μ) * z +
          (15 * a ^ 2 * μ ^ 4 - 36 * a ^ 2 * μ ^ 2 + 9 * a ^ 2) * z ^ 2 +
          (20 * a ^ 3 * μ ^ 3 - 24 * a ^ 3 * μ) * z ^ 3 +
          (15 * a ^ 4 * μ ^ 2 - 6 * a ^ 4) * z ^ 4 +
          (6 * a ^ 5 * μ) * z ^ 5 + a ^ 6 * z ^ 6 := by ext z; ring
    change (2 / (π * (1 - r) ^ 3 * √(1 - r ^ 2))) * Real.exp (-x) *
      (∫ z : ℝ, ((a * z + μ) ^ 3 - 3 * (a * z + μ)) ^ 2 ∂(gaussianReal 0 1)) = _
    have ha4 : a ^ 4 = (a ^ 2) ^ 2 := by ring
    have ha6 : a ^ 6 = (a ^ 2) ^ 3 := by ring
    have hμ4 : μ ^ 4 = (μ ^ 2) ^ 2 := by ring
    have hμ6 : μ ^ 6 = (μ ^ 2) ^ 3 := by ring
    rw [hp, integral_deg6_gaussianReal_sec3, ha4, ha6, hμ4, hμ6, ha2, hμ2, hinv_mul]
    field_simp [hpi_ne, h1mr_ne, h1pr_ne, hsq_ne]; ring

lemma two_div_pi_le_S : (2 : ℝ) / π ≤ (twoDivPiHiS : ℝ) / (tailScale : ℝ) := by
  have hpi : (314159265358 / 100000000000 : ℝ) < π := by linarith [Real.pi_gt_d20]
  rw [div_le_div_iff₀ Real.pi_pos tailScale_real_pos]
  unfold twoDivPiHiS tailScale; push_cast; linarith

lemma pi_div_two_le_S : π / 2 ≤ (piDivTwoHiS : ℝ) / (tailScale : ℝ) := by
  have hpi : π < (314159265359 / 100000000000 : ℝ) := by linarith [Real.pi_lt_d20]
  rw [div_le_div_iff₀ (by norm_num) tailScale_real_pos]
  unfold piDivTwoHiS tailScale; push_cast; linarith

lemma invSqrt1mr2_le_S {rn : ℕ} (hrn : rn = 164 ∨ rn = 174) :
    (√(1 - ((rn : ℝ) / 200) ^ 2))⁻¹ ≤ (invSqrt1mr2HiS rn : ℝ) / (tailScale : ℝ) := by
  rcases hrn with rfl | rfl <;> push_cast
  · have hpos : (0 : ℝ) < √(1 - (164 / 200 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have hInv : (0 : ℝ) < (invSqrt1mr2HiS 164 : ℝ) / (tailScale : ℝ) := by
      unfold invSqrt1mr2HiS tailScale; norm_num
    rw [inv_le_comm₀ hpos hInv, inv_div]
    rw [Real.le_sqrt (by unfold invSqrt1mr2HiS tailScale; norm_num) (by norm_num)]
    unfold invSqrt1mr2HiS tailScale; norm_num
  · have hpos : (0 : ℝ) < √(1 - (174 / 200 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have hInv : (0 : ℝ) < (invSqrt1mr2HiS 174 : ℝ) / (tailScale : ℝ) := by
      unfold invSqrt1mr2HiS tailScale; norm_num
    rw [inv_le_comm₀ hpos hInv, inv_div]
    rw [Real.le_sqrt (by unfold invSqrt1mr2HiS tailScale; norm_num) (by norm_num)]
    unfold invSqrt1mr2HiS tailScale; norm_num

private def checkOneRadiusBody
    (rn ew1 ew2 ew3 ew4 s1 s2 s3 s4 u1 u2 u3 u4 u1_2 u1_3 u1_4 : ℕ) : Bool :=
  ew1 * tailScale ≤ s1 * s1 &&
  ew2 * tailScale ≤ s2 * s2 &&
  ew3 * tailScale ≤ s3 * s3 &&
  ew4 * tailScale ≤ s4 * s4 &&
  s1 ≤ outerPsiCapS rn 1 0 &&
  s2 ≤ outerPsiCapS rn 2 0 &&
  s3 ≤ outerPsiCapS rn 3 0 &&
  s4 ≤ outerPsiCapS rn 4 0 &&
  tailMulHi s1 u1 ≤ outerPsiCapS rn 0 1 &&
  tailMulHi s2 u1 ≤ outerPsiCapS rn 1 1 &&
  tailMulHi s3 u1 ≤ outerPsiCapS rn 2 1 &&
  tailMulHi s4 u1 ≤ outerPsiCapS rn 3 1 &&
  tailMulHi s2 u1_2 + tailMulHi s1 u2 ≤ outerPsiCapS rn 0 2 &&
  tailMulHi s3 u1_2 + tailMulHi s2 u2 ≤ outerPsiCapS rn 1 2 &&
  tailMulHi s4 u1_2 + tailMulHi s3 u2 ≤ outerPsiCapS rn 2 2 &&
  tailMulHi s3 u1_3 + 3 * tailMulHi s2 (tailMulHi u1 u2) + tailMulHi s1 u3 ≤
    outerPsiCapS rn 0 3 &&
  tailMulHi s4 u1_3 + 3 * tailMulHi s3 (tailMulHi u1 u2) + tailMulHi s2 u3 ≤
    outerPsiCapS rn 1 3 &&
  tailMulHi s4 u1_4 + 6 * tailMulHi s3 (tailMulHi u1_2 u2) +
    tailMulHi s2 (3 * tailMulHi u2 u2 + 4 * tailMulHi u1 u3) +
    tailMulHi s1 u4 ≤ outerPsiCapS rn 0 4

private lemma split_bool_and {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private lemma pop_and_decide {a : Bool} {P : Prop} [Decidable P]
    (h : (a && decide P) = true) : a = true ∧ P := by
  rcases split_bool_and h with ⟨ha, hP⟩
  exact ⟨ha, of_decide_eq_true hP⟩

private lemma checkOneRadiusBody_sound
    {rn ew1 ew2 ew3 ew4 s1 s2 s3 s4 u1 u2 u3 u4 u1_2 u1_3 u1_4 : ℕ}
    (hrn : rn = 164 ∨ rn = 174)
    (hbody : checkOneRadiusBody rn ew1 ew2 ew3 ew4 s1 s2 s3 s4 u1 u2 u3 u4 u1_2 u1_3 u1_4 = true)
    {s : ℝ}
    (hEw1 : (∫ w : ℝ, (smoothedSign1DDeriv 1 ((rn : ℝ) / 200) (√((rn : ℝ) / 200) * w + outerPeriodicShift s)) ^ 2
      ∂(gaussianReal 0 1)) ≤ (ew1 : ℝ) / (tailScale : ℝ))
    (hEw2 : (∫ w : ℝ, (smoothedSign1DDeriv 2 ((rn : ℝ) / 200) (√((rn : ℝ) / 200) * w + outerPeriodicShift s)) ^ 2
      ∂(gaussianReal 0 1)) ≤ (ew2 : ℝ) / (tailScale : ℝ))
    (hEw3 : (∫ w : ℝ, (smoothedSign1DDeriv 3 ((rn : ℝ) / 200) (√((rn : ℝ) / 200) * w + outerPeriodicShift s)) ^ 2
      ∂(gaussianReal 0 1)) ≤ (ew3 : ℝ) / (tailScale : ℝ))
    (hEw4 : (∫ w : ℝ, (smoothedSign1DDeriv 4 ((rn : ℝ) / 200) (√((rn : ℝ) / 200) * w + outerPeriodicShift s)) ^ 2
      ∂(gaussianReal 0 1)) ≤ (ew4 : ℝ) / (tailScale : ℝ))
    (hu1 : |outerPeriodicShiftDeriv 1 s| ≤ (u1 : ℝ) / (tailScale : ℝ))
    (hu2 : |outerPeriodicShiftDeriv 2 s| ≤ (u2 : ℝ) / (tailScale : ℝ))
    (hu3 : |outerPeriodicShiftDeriv 3 s| ≤ (u3 : ℝ) / (tailScale : ℝ))
    (hu4 : |outerPeriodicShiftDeriv 4 s| ≤ (u4 : ℝ) / (tailScale : ℝ))
    (hu1_2 : |(outerPeriodicShiftDeriv 1 s) ^ 2| ≤ (u1_2 : ℝ) / (tailScale : ℝ))
    (hu1_3 : |(outerPeriodicShiftDeriv 1 s) ^ 3| ≤ (u1_3 : ℝ) / (tailScale : ℝ))
    (hu1_4 : |(outerPeriodicShiftDeriv 1 s) ^ 4| ≤ (u1_4 : ℝ) / (tailScale : ℝ))
    {p k : ℕ} (hpk : p + k ≤ 4) :
    (∫ w : ℝ, (outerSmoothedJet ((rn : ℝ) / 200) p k w s) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((outerPsiCapS rn p k : ℝ) / (tailScale : ℝ)) ^ 2 := by
  unfold checkOneRadiusBody at hbody
  rcases pop_and_decide hbody with ⟨hbody, hc04⟩
  rcases pop_and_decide hbody with ⟨hbody, hc13⟩
  rcases pop_and_decide hbody with ⟨hbody, hc03⟩
  rcases pop_and_decide hbody with ⟨hbody, hc22⟩
  rcases pop_and_decide hbody with ⟨hbody, hc12⟩
  rcases pop_and_decide hbody with ⟨hbody, hc02⟩
  rcases pop_and_decide hbody with ⟨hbody, hc31⟩
  rcases pop_and_decide hbody with ⟨hbody, hc21⟩
  rcases pop_and_decide hbody with ⟨hbody, hc11⟩
  rcases pop_and_decide hbody with ⟨hbody, hc01⟩
  rcases pop_and_decide hbody with ⟨hbody, hc40⟩
  rcases pop_and_decide hbody with ⟨hbody, hc30⟩
  rcases pop_and_decide hbody with ⟨hbody, hc20⟩
  rcases pop_and_decide hbody with ⟨hbody, hc10⟩
  rcases pop_and_decide hbody with ⟨hbody, hsq4⟩
  rcases pop_and_decide hbody with ⟨hbody, hsq3⟩
  rcases pop_and_decide hbody with ⟨hsq1', hsq2⟩
  have hsq1 : ew1 * tailScale ≤ s1 * s1 := of_decide_eq_true hsq1'
  let r : ℝ := (rn : ℝ) / 200
  let L : ℝ := outerPeriodicShift s
  have hr1 : r < 1 := by rcases hrn with rfl | rfl <;> dsimp [r] <;> norm_num
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  have to_sq : ∀ {I : ℝ} {ew sn : ℕ},
      I ≤ (ew : ℝ) / (tailScale : ℝ) → ew * tailScale ≤ sn * sn →
      I ≤ ((sn : ℝ) / (tailScale : ℝ)) ^ 2 := by
    intro I ew sn hI hcert
    calc
      I ≤ (ew : ℝ) / (tailScale : ℝ) := hI
      _ = ((ew * tailScale : ℕ) : ℝ) / ((tailScale : ℝ) ^ 2) := by
            push_cast; field_simp [ne_of_gt hS]
      _ ≤ ((sn * sn : ℕ) : ℝ) / ((tailScale : ℝ) ^ 2) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hcert) (by positivity)
      _ = ((sn : ℝ) / (tailScale : ℝ)) ^ 2 := by push_cast; ring
  have hs0 : (∫ w : ℝ, (smoothedSign1DDeriv 0 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤ 1 := by
    have := integral_smoothedSign1DDeriv_sq_le (r := r)
      (by rcases hrn with rfl | rfl <;> dsimp [r] <;> norm_num) hr1 (m := 0) (by decide) L
    simpa [smoothedSign1DEnergyBound] using this
  have hs1 : (∫ w : ℝ, (smoothedSign1DDeriv 1 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((s1 : ℝ) / (tailScale : ℝ)) ^ 2 := to_sq hEw1 hsq1
  have hs2 : (∫ w : ℝ, (smoothedSign1DDeriv 2 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((s2 : ℝ) / (tailScale : ℝ)) ^ 2 := to_sq hEw2 hsq2
  have hs3 : (∫ w : ℝ, (smoothedSign1DDeriv 3 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((s3 : ℝ) / (tailScale : ℝ)) ^ 2 := to_sq hEw3 hsq3
  have hs4 : (∫ w : ℝ, (smoothedSign1DDeriv 4 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((s4 : ℝ) / (tailScale : ℝ)) ^ 2 := to_sq hEw4 hsq4
  have hscaled : ∀ {m sm : ℕ} {c : ℝ} {cCap : ℕ},
      (∫ w : ℝ, (smoothedSign1DDeriv m r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
        ((sm : ℝ) / (tailScale : ℝ)) ^ 2 →
      |c| ≤ (cCap : ℝ) / (tailScale : ℝ) →
      (∫ w : ℝ, (smoothedSign1DDeriv m r (√r * w + L) * c) ^ 2 ∂(gaussianReal 0 1)) ≤
        ((tailMulHi sm cCap : ℝ) / (tailScale : ℝ)) ^ 2 := by
    intro m sm c cCap hsm hc
    have hrew : (fun w : ℝ => (smoothedSign1DDeriv m r (√r * w + L) * c) ^ 2) =
        fun w : ℝ => c ^ 2 * (smoothedSign1DDeriv m r (√r * w + L)) ^ 2 := by ext w; ring
    rw [hrew, integral_const_mul]
    have hprod : ((sm : ℝ) / (tailScale : ℝ)) * |c| ≤
        (tailMulHi sm cCap : ℝ) / (tailScale : ℝ) :=
      tailMulHi_sound (by positivity) (abs_nonneg c) le_rfl hc
    calc
      c ^ 2 * (∫ w : ℝ, (smoothedSign1DDeriv m r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1))
          ≤ c ^ 2 * (((sm : ℝ) / (tailScale : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsm (sq_nonneg c)
      _ = (((sm : ℝ) / (tailScale : ℝ)) * |c|) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ ((tailMulHi sm cCap : ℝ) / (tailScale : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hprod 2
  have hu1u2 : |outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s| ≤
      (tailMulHi u1 u2 : ℝ) / (tailScale : ℝ) := by
    rw [abs_mul]; exact tailMulHi_sound (abs_nonneg _) (abs_nonneg _) hu1 hu2
  have hcap_sq : ∀ {a b : ℕ}, a ≤ b →
      ((a : ℝ) / (tailScale : ℝ)) ^ 2 ≤ ((b : ℝ) / (tailScale : ℝ)) ^ 2 := fun hab =>
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (le_of_lt hS)) 2
  have hmeas_f : ∀ m : ℕ, Measurable (fun w : ℝ => smoothedSign1DDeriv m r (√r * w + L)) := fun m =>
    (continuous_smoothedSign1DDeriv hr1 m).measurable.comp ((measurable_id.const_mul _).add_const _)
  have hk2_step : ∀ {p sm2 sm1 : ℕ},
      (∫ w : ℝ, (smoothedSign1DDeriv (p + 2) r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
        ((sm2 : ℝ) / (tailScale : ℝ)) ^ 2 →
      (∫ w : ℝ, (smoothedSign1DDeriv (p + 1) r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
        ((sm1 : ℝ) / (tailScale : ℝ)) ^ 2 →
      (∫ w : ℝ, (smoothedSign1DDeriv (p + 2) r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 2 +
        smoothedSign1DDeriv (p + 1) r (√r * w + L) * outerPeriodicShiftDeriv 2 s) ^ 2
        ∂(gaussianReal 0 1)) ≤
        (((tailMulHi sm2 u1_2 + tailMulHi sm1 u2 : ℕ) : ℝ) / (tailScale : ℝ)) ^ 2 := by
    intro p' sm2 sm1 hsm2 hsm1
    rcases exists_bound_smoothedSign1DDeriv hr1 (p' + 2) with ⟨M2, hM2, hbd2⟩
    rcases exists_bound_smoothedSign1DDeriv hr1 (p' + 1) with ⟨M1, hM1, hbd1⟩
    let Mtot := M2 * |outerPeriodicShiftDeriv 1 s ^ 2| + M1 * |outerPeriodicShiftDeriv 2 s| + 1
    let g : Fin 2 → ℝ → ℝ := ![
      fun w => smoothedSign1DDeriv (p' + 2) r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 2,
      fun w => smoothedSign1DDeriv (p' + 1) r (√r * w + L) * outerPeriodicShiftDeriv 2 s]
    let b : Fin 2 → ℝ := ![
      (tailMulHi sm2 u1_2 : ℝ) / (tailScale : ℝ),
      (tailMulHi sm1 u2 : ℝ) / (tailScale : ℝ)]
    have hmink := integral_sum_sq_le_sq_sum_nonneg (μ := gaussianReal 0 1) g b (M := Mtot)
      (fun i => by fin_cases i <;> dsimp [g] <;> exact (hmeas_f _).mul_const _)
      (fun i w => by
        fin_cases i <;> dsimp [g, Mtot]
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd2 (√r * w + L)) (abs_nonneg (outerPeriodicShiftDeriv 1 s ^ 2))
          have h2 : 0 ≤ M1 * |outerPeriodicShiftDeriv 2 s| := by positivity
          linarith
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd1 (√r * w + L)) (abs_nonneg (outerPeriodicShiftDeriv 2 s))
          have h2 : 0 ≤ M2 * |outerPeriodicShiftDeriv 1 s ^ 2| := by positivity
          linarith)
      (fun i => by fin_cases i <;> dsimp [b] <;> positivity)
      (fun i => by
        fin_cases i <;> dsimp [g, b]
        · exact hscaled hsm2 hu1_2
        · exact hscaled hsm1 hu2)
    have hrew_int : (∫ w : ℝ, (smoothedSign1DDeriv (p' + 2) r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 2 +
        smoothedSign1DDeriv (p' + 1) r (√r * w + L) * outerPeriodicShiftDeriv 2 s) ^ 2 ∂(gaussianReal 0 1)) =
        ∫ w : ℝ, (∑ i : Fin 2, g i w) ^ 2 ∂(gaussianReal 0 1) := by
      congr 1; ext w; simp [Fin.sum_univ_two, g]
    have hb_sum : (∑ i : Fin 2, b i) =
        ((tailMulHi sm2 u1_2 + tailMulHi sm1 u2 : ℕ) : ℝ) / (tailScale : ℝ) := by
      simp [Fin.sum_univ_two, b]; ring
    rw [hrew_int, ← hb_sum]
    exact hmink
  have hk3_step : ∀ {p sm3 sm2 sm1 : ℕ},
      (∫ w : ℝ, (smoothedSign1DDeriv (p + 3) r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
        ((sm3 : ℝ) / (tailScale : ℝ)) ^ 2 →
      (∫ w : ℝ, (smoothedSign1DDeriv (p + 2) r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
        ((sm2 : ℝ) / (tailScale : ℝ)) ^ 2 →
      (∫ w : ℝ, (smoothedSign1DDeriv (p + 1) r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
        ((sm1 : ℝ) / (tailScale : ℝ)) ^ 2 →
      (∫ w : ℝ, (smoothedSign1DDeriv (p + 3) r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 3 +
        3 * smoothedSign1DDeriv (p + 2) r (√r * w + L) *
          (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s) +
        smoothedSign1DDeriv (p + 1) r (√r * w + L) * outerPeriodicShiftDeriv 3 s) ^ 2
        ∂(gaussianReal 0 1)) ≤
        (((tailMulHi sm3 u1_3 + 3 * tailMulHi sm2 (tailMulHi u1 u2) + tailMulHi sm1 u3 : ℕ) : ℝ) /
          (tailScale : ℝ)) ^ 2 := by
    intro p' sm3 sm2 sm1 hsm3 hsm2 hsm1
    rcases exists_bound_smoothedSign1DDeriv hr1 (p' + 3) with ⟨M3, hM3, hbd3⟩
    rcases exists_bound_smoothedSign1DDeriv hr1 (p' + 2) with ⟨M2, hM2, hbd2⟩
    rcases exists_bound_smoothedSign1DDeriv hr1 (p' + 1) with ⟨M1, hM1, hbd1⟩
    let c2 : ℝ := 3 * (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s)
    let Mtot := M3 * |outerPeriodicShiftDeriv 1 s ^ 3| + M2 * |c2| + M1 * |outerPeriodicShiftDeriv 3 s| + 1
    let g : Fin 3 → ℝ → ℝ := ![
      fun w => smoothedSign1DDeriv (p' + 3) r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 3,
      fun w => smoothedSign1DDeriv (p' + 2) r (√r * w + L) * c2,
      fun w => smoothedSign1DDeriv (p' + 1) r (√r * w + L) * outerPeriodicShiftDeriv 3 s]
    let b : Fin 3 → ℝ := ![
      (tailMulHi sm3 u1_3 : ℝ) / (tailScale : ℝ),
      ((3 * tailMulHi sm2 (tailMulHi u1 u2) : ℕ) : ℝ) / (tailScale : ℝ),
      (tailMulHi sm1 u3 : ℝ) / (tailScale : ℝ)]
    have hg1_sq : (∫ w : ℝ, (g 1 w) ^ 2 ∂(gaussianReal 0 1)) ≤ (b 1) ^ 2 := by
      dsimp [g, b, c2]
      have hrew : (fun w : ℝ => (smoothedSign1DDeriv (p' + 2) r (√r * w + L) *
          (3 * (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s))) ^ 2) =
          fun w : ℝ => 9 * (smoothedSign1DDeriv (p' + 2) r (√r * w + L) *
            (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s)) ^ 2 := by ext w; ring
      rw [hrew, integral_const_mul]
      have hsub := hscaled hsm2 hu1u2
      calc
        9 * (∫ w : ℝ, (smoothedSign1DDeriv (p' + 2) r (√r * w + L) *
            (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s)) ^ 2 ∂(gaussianReal 0 1))
            ≤ 9 * (((tailMulHi sm2 (tailMulHi u1 u2) : ℝ) / (tailScale : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hsub (by norm_num)
        _ = (((3 * tailMulHi sm2 (tailMulHi u1 u2) : ℕ) : ℝ) / (tailScale : ℝ)) ^ 2 := by
              push_cast; ring
    have hmink := integral_sum_sq_le_sq_sum_nonneg (μ := gaussianReal 0 1) g b (M := Mtot)
      (fun i => by fin_cases i <;> dsimp [g] <;> exact (hmeas_f _).mul_const _)
      (fun i w => by
        fin_cases i <;> dsimp [g, Mtot]
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd3 (√r * w + L)) (abs_nonneg (outerPeriodicShiftDeriv 1 s ^ 3))
          have h2 : 0 ≤ M2 * |c2| + M1 * |outerPeriodicShiftDeriv 3 s| := by positivity
          linarith
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd2 (√r * w + L)) (abs_nonneg c2)
          have h2 : 0 ≤ M3 * |outerPeriodicShiftDeriv 1 s ^ 3| + M1 * |outerPeriodicShiftDeriv 3 s| := by positivity
          linarith
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd1 (√r * w + L)) (abs_nonneg (outerPeriodicShiftDeriv 3 s))
          have h2 : 0 ≤ M3 * |outerPeriodicShiftDeriv 1 s ^ 3| + M2 * |c2| := by positivity
          linarith)
      (fun i => by fin_cases i <;> dsimp [b] <;> positivity)
      (fun i => by
        fin_cases i
        · exact hscaled hsm3 hu1_3
        · exact hg1_sq
        · exact hscaled hsm1 hu3)
    have hrew_int : (∫ w : ℝ, (smoothedSign1DDeriv (p' + 3) r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 3 +
        3 * smoothedSign1DDeriv (p' + 2) r (√r * w + L) *
          (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 2 s) +
        smoothedSign1DDeriv (p' + 1) r (√r * w + L) * outerPeriodicShiftDeriv 3 s) ^ 2 ∂(gaussianReal 0 1)) =
        ∫ w : ℝ, (∑ i : Fin 3, g i w) ^ 2 ∂(gaussianReal 0 1) := by
      congr 1; ext w; simp [Fin.sum_univ_three, g, c2]; ring
    have hb_sum : (∑ i : Fin 3, b i) =
        ((tailMulHi sm3 u1_3 + 3 * tailMulHi sm2 (tailMulHi u1 u2) +
          tailMulHi sm1 u3 : ℕ) : ℝ) / (tailScale : ℝ) := by
      simp [Fin.sum_univ_three, b]; ring
    rw [hrew_int, ← hb_sum]
    exact hmink
  have hk4 : k ≤ 4 := by omega
  interval_cases k
  · unfold outerSmoothedJet
    have hp4 : p ≤ 4 := by omega
    interval_cases p
    · refine hs0.trans (le_of_eq ?_)
      rcases hrn with rfl | rfl <;> unfold outerPsiCapS tailScale <;> norm_num
    · exact hs1.trans (hcap_sq hc10)
    · exact hs2.trans (hcap_sq hc20)
    · exact hs3.trans (hcap_sq hc30)
    · exact hs4.trans (hcap_sq hc40)
  · unfold outerSmoothedJet
    have hp3 : p ≤ 3 := by omega
    interval_cases p
    · exact (hscaled hs1 hu1).trans (hcap_sq hc01)
    · exact (hscaled hs2 hu1).trans (hcap_sq hc11)
    · exact (hscaled hs3 hu1).trans (hcap_sq hc21)
    · exact (hscaled hs4 hu1).trans (hcap_sq hc31)
  · unfold outerSmoothedJet
    have hp2 : p ≤ 2 := by omega
    interval_cases p
    · exact (hk2_step hs2 hs1).trans (hcap_sq hc02)
    · exact (hk2_step hs3 hs2).trans (hcap_sq hc12)
    · exact (hk2_step hs4 hs3).trans (hcap_sq hc22)
  · unfold outerSmoothedJet
    have hp1 : p ≤ 1 := by omega
    interval_cases p
    · exact (hk3_step hs3 hs2 hs1).trans (hcap_sq hc03)
    · exact (hk3_step hs4 hs3 hs2).trans (hcap_sq hc13)
  · have hp0 : p = 0 := by omega
    subst hp0
    unfold outerSmoothedJet
    simp only [zero_add]
    rcases exists_bound_smoothedSign1DDeriv hr1 4 with ⟨M4, hM4, hbd4⟩
    rcases exists_bound_smoothedSign1DDeriv hr1 3 with ⟨M3, hM3, hbd3⟩
    rcases exists_bound_smoothedSign1DDeriv hr1 2 with ⟨M2, hM2, hbd2⟩
    rcases exists_bound_smoothedSign1DDeriv hr1 1 with ⟨M1, hM1, hbd1⟩
    let c3 : ℝ := 6 * ((outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 2 s)
    let c2 : ℝ := 3 * (outerPeriodicShiftDeriv 2 s) ^ 2 +
      4 * outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s
    let Mtot := M4 * |outerPeriodicShiftDeriv 1 s ^ 4| + M3 * |c3| + M2 * |c2| +
      M1 * |outerPeriodicShiftDeriv 4 s| + 1
    let g : Fin 4 → ℝ → ℝ := ![
      fun w => smoothedSign1DDeriv 4 r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 4,
      fun w => smoothedSign1DDeriv 3 r (√r * w + L) * c3,
      fun w => smoothedSign1DDeriv 2 r (√r * w + L) * c2,
      fun w => smoothedSign1DDeriv 1 r (√r * w + L) * outerPeriodicShiftDeriv 4 s]
    let b : Fin 4 → ℝ := ![
      (tailMulHi s4 u1_4 : ℝ) / (tailScale : ℝ),
      ((6 * tailMulHi s3 (tailMulHi u1_2 u2) : ℕ) : ℝ) / (tailScale : ℝ),
      (tailMulHi s2 (3 * tailMulHi u2 u2 + 4 * tailMulHi u1 u3) : ℝ) / (tailScale : ℝ),
      (tailMulHi s1 u4 : ℝ) / (tailScale : ℝ)]
    have hu12_u2 : |(outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 2 s| ≤
        (tailMulHi u1_2 u2 : ℝ) / (tailScale : ℝ) := by
      rw [abs_mul]; exact tailMulHi_sound (abs_nonneg _) (abs_nonneg _) hu1_2 hu2
    have hg1_sq : (∫ w : ℝ, (g 1 w) ^ 2 ∂(gaussianReal 0 1)) ≤ (b 1) ^ 2 := by
      dsimp [g, b, c3]
      have hrew : (fun w : ℝ => (smoothedSign1DDeriv 3 r (√r * w + L) *
          (6 * ((outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 2 s))) ^ 2) =
          fun w : ℝ => 36 * (smoothedSign1DDeriv 3 r (√r * w + L) *
            ((outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 2 s)) ^ 2 := by ext w; ring
      rw [hrew, integral_const_mul]
      have hsub := hscaled hs3 hu12_u2
      calc
        36 * (∫ w : ℝ, (smoothedSign1DDeriv 3 r (√r * w + L) *
            ((outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 2 s)) ^ 2 ∂(gaussianReal 0 1))
            ≤ 36 * (((tailMulHi s3 (tailMulHi u1_2 u2) : ℝ) / (tailScale : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hsub (by norm_num)
        _ = (((6 * tailMulHi s3 (tailMulHi u1_2 u2) : ℕ) : ℝ) / (tailScale : ℝ)) ^ 2 := by
              push_cast; ring
    have hc2_bd : |c2| ≤ ((3 * tailMulHi u2 u2 + 4 * tailMulHi u1 u3 : ℕ) : ℝ) / (tailScale : ℝ) := by
      dsimp [c2]
      have ha : |(outerPeriodicShiftDeriv 2 s) ^ 2| ≤ (tailMulHi u2 u2 : ℝ) / (tailScale : ℝ) := by
        rw [abs_pow, sq]; exact tailMulHi_sound (abs_nonneg _) (abs_nonneg _) hu2 hu2
      have hb' : |outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s| ≤
          (tailMulHi u1 u3 : ℝ) / (tailScale : ℝ) := by
        rw [abs_mul]; exact tailMulHi_sound (abs_nonneg _) (abs_nonneg _) hu1 hu3
      calc
        |3 * (outerPeriodicShiftDeriv 2 s) ^ 2 +
            4 * outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s|
            ≤ |3 * (outerPeriodicShiftDeriv 2 s) ^ 2| +
                |4 * (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s)| := by
              rw [show 4 * outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s =
                4 * (outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s) by ring]
              exact abs_add_le _ _
        _ = 3 * |(outerPeriodicShiftDeriv 2 s) ^ 2| +
              4 * |outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s| := by
              rw [abs_mul, abs_mul]; norm_num
        _ ≤ ((3 * tailMulHi u2 u2 + 4 * tailMulHi u1 u3 : ℕ) : ℝ) / (tailScale : ℝ) := by
              push_cast; rw [add_div, mul_div_assoc, mul_div_assoc]; linarith
    have hmink := integral_sum_sq_le_sq_sum_nonneg (μ := gaussianReal 0 1) g b (M := Mtot)
      (fun i => by fin_cases i <;> dsimp [g] <;> exact (hmeas_f _).mul_const _)
      (fun i w => by
        fin_cases i <;> dsimp [g, Mtot]
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd4 (√r * w + L)) (abs_nonneg (outerPeriodicShiftDeriv 1 s ^ 4))
          have h2 : 0 ≤ M3 * |c3| + M2 * |c2| + M1 * |outerPeriodicShiftDeriv 4 s| := by positivity
          linarith
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd3 (√r * w + L)) (abs_nonneg c3)
          have h2 : 0 ≤ M4 * |outerPeriodicShiftDeriv 1 s ^ 4| + M2 * |c2| + M1 * |outerPeriodicShiftDeriv 4 s| := by positivity
          linarith
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd2 (√r * w + L)) (abs_nonneg c2)
          have h2 : 0 ≤ M4 * |outerPeriodicShiftDeriv 1 s ^ 4| + M3 * |c3| + M1 * |outerPeriodicShiftDeriv 4 s| := by positivity
          linarith
        · rw [abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hbd1 (√r * w + L)) (abs_nonneg (outerPeriodicShiftDeriv 4 s))
          have h2 : 0 ≤ M4 * |outerPeriodicShiftDeriv 1 s ^ 4| + M3 * |c3| + M2 * |c2| := by positivity
          linarith)
      (fun i => by fin_cases i <;> dsimp [b] <;> positivity)
      (fun i => by
        fin_cases i
        · exact hscaled hs4 hu1_4
        · exact hg1_sq
        · exact hscaled hs2 hc2_bd
        · exact hscaled hs1 hu4)
    have hrew_int : (∫ w : ℝ, (smoothedSign1DDeriv 4 r (√r * w + L) * (outerPeriodicShiftDeriv 1 s) ^ 4 +
        6 * smoothedSign1DDeriv 3 r (√r * w + L) *
          ((outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 2 s) +
        smoothedSign1DDeriv 2 r (√r * w + L) *
          (3 * (outerPeriodicShiftDeriv 2 s) ^ 2 +
            4 * outerPeriodicShiftDeriv 1 s * outerPeriodicShiftDeriv 3 s) +
        smoothedSign1DDeriv 1 r (√r * w + L) * outerPeriodicShiftDeriv 4 s) ^ 2 ∂(gaussianReal 0 1)) =
        ∫ w : ℝ, (∑ i : Fin 4, g i w) ^ 2 ∂(gaussianReal 0 1) := by
      congr 1; ext w
      simp [Fin.sum_univ_four, g, c3, c2]; ring
    rw [hrew_int]
    refine hmink.trans ?_
    have hb_sum : (∑ i : Fin 4, b i) =
        ((tailMulHi s4 u1_4 + 6 * tailMulHi s3 (tailMulHi u1_2 u2) +
          tailMulHi s2 (3 * tailMulHi u2 u2 + 4 * tailMulHi u1 u3) +
          tailMulHi s1 u4 : ℕ) : ℝ) / (tailScale : ℝ) := by
      simp [Fin.sum_univ_four, b]; ring
    rw [hb_sum]
    exact hcap_sq hc04

lemma checkOneRadiusAtBox_sound {rn lLo lHi u1 u2 u3 u4 : ℕ}
    (hrn : rn = 164 ∨ rn = 174)
    (hchk : checkOneRadiusAtBox rn lLo lHi u1 u2 u3 u4 = true)
    {s : ℝ}
    (hL_lo : (lLo : ℝ) / (tailScale : ℝ) ≤ |outerPeriodicShift s|)
    (hL_hi : |outerPeriodicShift s| ≤ (lHi : ℝ) / (tailScale : ℝ))
    (hu1 : |outerPeriodicShiftDeriv 1 s| ≤ (u1 : ℝ) / (tailScale : ℝ))
    (hu2 : |outerPeriodicShiftDeriv 2 s| ≤ (u2 : ℝ) / (tailScale : ℝ))
    (hu3 : |outerPeriodicShiftDeriv 3 s| ≤ (u3 : ℝ) / (tailScale : ℝ))
    (hu4 : |outerPeriodicShiftDeriv 4 s| ≤ (u4 : ℝ) / (tailScale : ℝ))
    {p k : ℕ} (hpk : p + k ≤ 4) :
    (∫ w : ℝ, (outerSmoothedJet ((rn : ℝ) / 200) p k w s) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((outerPsiCapS rn p k : ℝ) / (tailScale : ℝ)) ^ 2 := by
  let r : ℝ := (rn : ℝ) / 200
  have hr0 : 0 < r := by rcases hrn with rfl | rfl <;> dsimp [r] <;> norm_num
  have hr1 : r < 1 := by rcases hrn with rfl | rfl <;> dsimp [r] <;> norm_num
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  let inv1mr2 := (40000 * tailScale + (40000 - rn * rn) - 1) / (40000 - rn * rn)
  let p1 := tailMulHi twoDivPiHiS (invSqrt1mr2HiS rn)
  let p2 := tailMulHi p1 inv1mr2
  let p3 := tailMulHi p2 inv1mr2
  let p4 := tailMulHi p3 inv1mr2
  let q2_0 := (rn * tailScale + 199) / 200
  let q2_1 := ((200 - rn) * tailScale + 199) / 200
  let q3_0 := ((2 * rn * rn + 40000) * tailScale + 39999) / 40000
  let q3_1 := ((2 * (200 - rn) * (2 * rn - 200)) * tailScale + 39999) / 40000
  let q3_2 := (((200 - rn) * (200 - rn)) * tailScale + 39999) / 40000
  let d3 := 8000000
  let q4_0 := ((3 * rn * (2 * rn * rn + 120000)) * tailScale + d3 - 1) / d3
  let q4_1 := ((9 * (200 - rn) * (2 * rn * rn + 40000 - 400 * rn)) * tailScale + d3 - 1) / d3
  let q4_2 := ((3 * ((200 - rn) * (200 - rn)) * (3 * rn - 400)) * tailScale + d3 - 1) / d3
  let q4_3 := (((200 - rn) * (200 - rn) * (200 - rn)) * tailScale + d3 - 1) / d3
  let ehi := expNegHiS (tailMulLo lLo lLo * 200) (tailScale * (200 + rn))
  let xHi := (tailMulHi lHi lHi * 200 + (200 + rn) - 1) / (200 + rn)
  let x2Hi := tailMulHi xHi xHi
  let x3Hi := tailMulHi x2Hi xHi
  let ew1 := tailMulHi p1 ehi
  let ew2 := tailMulHi (tailMulHi p2 ehi) (q2_0 + tailMulHi q2_1 xHi)
  let ew3 := tailMulHi (tailMulHi p3 ehi)
    (q3_0 + tailMulHi q3_1 xHi + tailMulHi q3_2 x2Hi)
  let ew4 := tailMulHi (tailMulHi p4 ehi)
    (q4_0 + tailMulHi q4_1 xHi + tailMulHi q4_2 x2Hi + tailMulHi q4_3 x3Hi)
  let u1_2 := tailMulHi u1 u1
  let u1_3 := tailMulHi u1_2 u1
  let u1_4 := tailMulHi u1_2 u1_2
  let L : ℝ := outerPeriodicShift s
  let x : ℝ := L ^ 2 / (1 + r)
  have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have h1pr_eq : 1 + r = ((200 + rn : ℕ) : ℝ) / 200 := by dsimp [r]; push_cast; ring
  have h200pr_pos : 0 < 200 + rn := by omega
  have hexp_x : Real.exp (-x) ≤ (ehi : ℝ) / (tailScale : ℝ) := by
    have hL2_lo : (tailMulLo lLo lLo : ℝ) / (tailScale : ℝ) ≤ L ^ 2 := by
      rw [← sq_abs]; exact tailMulLo_sound hL_lo (by positivity)
    have hx_lo : ((tailMulLo lLo lLo * 200 : ℕ) : ℝ) / ((tailScale * (200 + rn) : ℕ) : ℝ) ≤ x := by
      dsimp [x]; rw [h1pr_eq]
      have h1 : ((tailMulLo lLo lLo * 200 : ℕ) : ℝ) / ((tailScale * (200 + rn) : ℕ) : ℝ) =
          ((tailMulLo lLo lLo : ℝ) / (tailScale : ℝ)) / (((200 + rn : ℕ) : ℝ) / 200) := by
        push_cast; field_simp [ne_of_gt hS]
      rw [h1]; exact div_le_div_of_nonneg_right hL2_lo (by positivity)
    have hneg_rew : -((tailMulLo lLo lLo * 200 : ℕ) : ℝ) / ((tailScale * (200 + rn) : ℕ) : ℝ) =
        -(((tailMulLo lLo lLo * 200 : ℕ) : ℝ) / ((tailScale * (200 + rn) : ℕ) : ℝ)) := by ring
    exact (Real.exp_le_exp.mpr (neg_le_neg hx_lo)).trans
      (by rw [← hneg_rew]; exact exp_neg_le_expNegHiS _ _ (Nat.mul_pos tailScale_pos h200pr_pos))
  have hx_hi : x ≤ (xHi : ℝ) / (tailScale : ℝ) := by
    have hL2_hi : L ^ 2 ≤ (tailMulHi lHi lHi : ℝ) / (tailScale : ℝ) := by
      rw [← sq_abs, sq]; exact tailMulHi_sound (abs_nonneg L) (abs_nonneg L) hL_hi hL_hi
    calc
      x = L ^ 2 / (((200 + rn : ℕ) : ℝ) / 200) := by dsimp [x]; rw [h1pr_eq]
      _ ≤ ((tailMulHi lHi lHi : ℝ) / (tailScale : ℝ)) / (((200 + rn : ℕ) : ℝ) / 200) :=
            div_le_div_of_nonneg_right hL2_hi (by positivity)
      _ = (((tailMulHi lHi lHi * 200 : ℕ) : ℝ) / ((200 + rn : ℕ) : ℝ)) / (tailScale : ℝ) := by
            push_cast; field_simp [ne_of_gt hS]
      _ ≤ (xHi : ℝ) / (tailScale : ℝ) :=
            div_le_div_of_nonneg_right (real_div_le_nat_ceil_div h200pr_pos) (le_of_lt hS)
  have hx2_hi : x ^ 2 ≤ (x2Hi : ℝ) / (tailScale : ℝ) := by
    rw [sq]; exact tailMulHi_sound hx_nn hx_nn hx_hi hx_hi
  have hx3_hi : x ^ 3 ≤ (x3Hi : ℝ) / (tailScale : ℝ) := by
    rw [show x ^ 3 = x ^ 2 * x by ring]
    exact tailMulHi_sound (sq_nonneg x) hx_nn hx2_hi hx_hi
  have hp1_le : 2 / (π * √(1 - r ^ 2)) ≤ (p1 : ℝ) / (tailScale : ℝ) := by
    have hrew : 2 / (π * √(1 - r ^ 2)) = ((2 : ℝ) / π) * (√(1 - r ^ 2))⁻¹ := by ring
    rw [hrew]
    exact tailMulHi_sound (by positivity) (by positivity) two_div_pi_le_S (invSqrt1mr2_le_S hrn)
  have hinv_le : (1 - r ^ 2)⁻¹ ≤ (inv1mr2 : ℝ) / (tailScale : ℝ) := by
    dsimp only [r, inv1mr2]
    rcases hrn with rfl | rfl <;> unfold tailScale <;> norm_num
  have h1mr2_pos : 0 < 1 - r ^ 2 := by
    dsimp only [r]
    rcases hrn with rfl | rfl <;> norm_num
  have hp2_le : (2 / (π * √(1 - r ^ 2))) * (1 - r ^ 2)⁻¹ ≤ (p2 : ℝ) / (tailScale : ℝ) :=
    tailMulHi_sound (by positivity) (by positivity) hp1_le hinv_le
  have hp3_le : (2 / (π * √(1 - r ^ 2))) * ((1 - r ^ 2)⁻¹) ^ 2 ≤ (p3 : ℝ) / (tailScale : ℝ) := by
    rw [show ((1 - r ^ 2)⁻¹) ^ 2 = (1 - r ^ 2)⁻¹ * (1 - r ^ 2)⁻¹ by ring, ← mul_assoc]
    exact tailMulHi_sound (by positivity) (by positivity) hp2_le hinv_le
  have hp4_le : (2 / (π * √(1 - r ^ 2))) * ((1 - r ^ 2)⁻¹) ^ 3 ≤ (p4 : ℝ) / (tailScale : ℝ) := by
    rw [show ((1 - r ^ 2)⁻¹) ^ 3 = ((1 - r ^ 2)⁻¹) ^ 2 * (1 - r ^ 2)⁻¹ by ring, ← mul_assoc]
    exact tailMulHi_sound (by positivity) (by positivity) hp3_le hinv_le
  have hq_bounds :
      r ≤ (q2_0 : ℝ) / (tailScale : ℝ) ∧
      0 ≤ 1 - r ∧ 1 - r ≤ (q2_1 : ℝ) / (tailScale : ℝ) ∧
      2 * r ^ 2 + 1 ≤ (q3_0 : ℝ) / (tailScale : ℝ) ∧
      0 ≤ 2 * (1 - r) * (2 * r - 1) ∧ 2 * (1 - r) * (2 * r - 1) ≤ (q3_1 : ℝ) / (tailScale : ℝ) ∧
      0 ≤ (1 - r) ^ 2 ∧ (1 - r) ^ 2 ≤ (q3_2 : ℝ) / (tailScale : ℝ) ∧
      3 * r * (2 * r ^ 2 + 3) ≤ (q4_0 : ℝ) / (tailScale : ℝ) ∧
      0 ≤ 9 * (1 - r) * (2 * r ^ 2 - 2 * r + 1) ∧
      9 * (1 - r) * (2 * r ^ 2 - 2 * r + 1) ≤ (q4_1 : ℝ) / (tailScale : ℝ) ∧
      0 ≤ 3 * (1 - r) ^ 2 * (3 * r - 2) ∧
      3 * (1 - r) ^ 2 * (3 * r - 2) ≤ (q4_2 : ℝ) / (tailScale : ℝ) ∧
      0 ≤ (1 - r) ^ 3 ∧ (1 - r) ^ 3 ≤ (q4_3 : ℝ) / (tailScale : ℝ) := by
    dsimp only [r, q2_0, q2_1, q3_0, q3_1, q3_2, q4_0, q4_1, q4_2, q4_3, d3]
    rcases hrn with rfl | rfl <;> unfold tailScale <;> norm_num
  rcases hq_bounds with ⟨hq20, h1mr_nn, hq21, hq30, hq31_nn, hq31, hq32_nn, hq32,
    hq40, hq41_nn, hq41, hq42_nn, hq42, hq43_nn, hq43⟩
  rcases integral_smoothedSign1DDeriv_exact_poly hr0 hr1 L with ⟨he1, he2, he3, he4⟩
  have hEw1 : (∫ w : ℝ, (smoothedSign1DDeriv 1 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      (ew1 : ℝ) / (tailScale : ℝ) := by
    rw [he1]; exact tailMulHi_sound (by positivity) (Real.exp_nonneg _) hp1_le hexp_x
  have hEw2 : (∫ w : ℝ, (smoothedSign1DDeriv 2 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      (ew2 : ℝ) / (tailScale : ℝ) := by
    rw [he2]
    have hpe := tailMulHi_sound (by positivity) (Real.exp_nonneg _) hp2_le hexp_x
    have hqx : r + (1 - r) * x ≤ ((q2_0 + tailMulHi q2_1 xHi : ℕ) : ℝ) / (tailScale : ℝ) := by
      have h1 := tailMulHi_sound h1mr_nn hx_nn hq21 hx_hi
      push_cast; rw [add_div]
      exact add_le_add hq20 h1
    exact tailMulHi_sound (by positivity) (add_nonneg (le_of_lt hr0) (mul_nonneg h1mr_nn hx_nn)) hpe hqx
  have hEw3 : (∫ w : ℝ, (smoothedSign1DDeriv 3 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      (ew3 : ℝ) / (tailScale : ℝ) := by
    rw [he3]
    have hpe := tailMulHi_sound (by positivity) (Real.exp_nonneg _) hp3_le hexp_x
    have hqx : (2 * r ^ 2 + 1) + 2 * (1 - r) * (2 * r - 1) * x + (1 - r) ^ 2 * x ^ 2 ≤
        ((q3_0 + tailMulHi q3_1 xHi + tailMulHi q3_2 x2Hi : ℕ) : ℝ) / (tailScale : ℝ) := by
      have h1 := tailMulHi_sound hq31_nn hx_nn hq31 hx_hi
      have h2 := tailMulHi_sound hq32_nn (sq_nonneg x) hq32 hx2_hi
      push_cast; rw [add_div, add_div]
      exact add_le_add (add_le_add hq30 h1) h2
    have hqx_nn : 0 ≤ (2 * r ^ 2 + 1) + 2 * (1 - r) * (2 * r - 1) * x + (1 - r) ^ 2 * x ^ 2 :=
      add_nonneg (add_nonneg (by positivity) (mul_nonneg hq31_nn hx_nn))
        (mul_nonneg hq32_nn (sq_nonneg x))
    exact tailMulHi_sound (by positivity) hqx_nn hpe hqx
  have hEw4 : (∫ w : ℝ, (smoothedSign1DDeriv 4 r (√r * w + L)) ^ 2 ∂(gaussianReal 0 1)) ≤
      (ew4 : ℝ) / (tailScale : ℝ) := by
    rw [he4]
    have hpe := tailMulHi_sound (by positivity) (Real.exp_nonneg _) hp4_le hexp_x
    have hqx : 3 * r * (2 * r ^ 2 + 3) + 9 * (1 - r) * (2 * r ^ 2 - 2 * r + 1) * x +
        3 * (1 - r) ^ 2 * (3 * r - 2) * x ^ 2 + (1 - r) ^ 3 * x ^ 3 ≤
        ((q4_0 + tailMulHi q4_1 xHi + tailMulHi q4_2 x2Hi + tailMulHi q4_3 x3Hi : ℕ) : ℝ) /
          (tailScale : ℝ) := by
      have h1 := tailMulHi_sound hq41_nn hx_nn hq41 hx_hi
      have h2 := tailMulHi_sound hq42_nn (sq_nonneg x) hq42 hx2_hi
      have h3 := tailMulHi_sound hq43_nn (by positivity) hq43 hx3_hi
      push_cast; rw [add_div, add_div, add_div]
      exact add_le_add (add_le_add (add_le_add hq40 h1) h2) h3
    have hqx_nn : 0 ≤ 3 * r * (2 * r ^ 2 + 3) + 9 * (1 - r) * (2 * r ^ 2 - 2 * r + 1) * x +
        3 * (1 - r) ^ 2 * (3 * r - 2) * x ^ 2 + (1 - r) ^ 3 * x ^ 3 :=
      add_nonneg
        (add_nonneg
          (add_nonneg (by positivity) (mul_nonneg hq41_nn hx_nn))
          (mul_nonneg hq42_nn (sq_nonneg x)))
        (mul_nonneg hq43_nn (by positivity))
    exact tailMulHi_sound (by positivity) hqx_nn hpe hqx
  have hu1_2 : |(outerPeriodicShiftDeriv 1 s) ^ 2| ≤ (u1_2 : ℝ) / (tailScale : ℝ) := by
    rw [abs_pow, sq]; exact tailMulHi_sound (abs_nonneg _) (abs_nonneg _) hu1 hu1
  have hu1_3 : |(outerPeriodicShiftDeriv 1 s) ^ 3| ≤ (u1_3 : ℝ) / (tailScale : ℝ) := by
    rw [show (outerPeriodicShiftDeriv 1 s) ^ 3 = (outerPeriodicShiftDeriv 1 s) ^ 2 * outerPeriodicShiftDeriv 1 s by ring, abs_mul]
    exact tailMulHi_sound (abs_nonneg _) (abs_nonneg _) hu1_2 hu1
  have hu1_4 : |(outerPeriodicShiftDeriv 1 s) ^ 4| ≤ (u1_4 : ℝ) / (tailScale : ℝ) := by
    rw [show (outerPeriodicShiftDeriv 1 s) ^ 4 = (outerPeriodicShiftDeriv 1 s) ^ 2 * (outerPeriodicShiftDeriv 1 s) ^ 2 by ring, abs_mul]
    exact tailMulHi_sound (abs_nonneg _) (abs_nonneg _) hu1_2 hu1_2
  exact checkOneRadiusBody_sound hrn hchk hEw1 hEw2 hEw3 hEw4
    hu1 hu2 hu3 hu4 hu1_2 hu1_3 hu1_4 hpk

private def outerCommonDen : ℕ := 5250000000000000000

private def outerAmpNumSign : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 0
  | 7 => 1
  | _ => 1

private def outerAmpNumMag : ℕ → ℕ
  | 0 => 25122070312500000000
  | 1 => 1674804687500000000
  | 2 => 200976562500000000
  | 3 => 14648437500000000
  | 4 => 717848030037832050
  | 5 => 441527160963884100
  | 6 => 224377244974975785
  | 7 => 80130411533512599
  | _ => 0

private def outerFreqNum : ℕ → ℕ
  | 0 => 1 | 1 => 3 | 2 => 5 | 3 => 7 | 4 => 8 | 5 => 16 | 6 => 24 | 7 => 32
  | _ => 0

private lemma outerHarmonic_nat_eq {i : ℕ} (hi : i < 8) :
    outerHarmonicAmp i =
      (signedFromSignMag (outerAmpNumSign i) (outerAmpNumMag i) : ℝ) / (outerCommonDen : ℝ) ∧
    outerHarmonicFreq i = (outerFreqNum i : ℝ) / 4 := by
  interval_cases i <;>
    simp only [outerHarmonicAmp, outerHarmonicFreq, ramp8PiCoeff, pengOuterAmp,
      outerAmpNumSign, outerAmpNumMag, outerFreqNum, outerCommonDen, signedFromSignMag] <;>
    norm_num

private def checkOutAmpNat (m i : ℕ) : Bool :=
  let den := outerCommonDen * (4 ^ m)
  let exSign := outerAmpNumSign i
  let exMag := tailScale * outerAmpNumMag i * ((outerFreqNum i) ^ m)
  if exSign == 1 then
    (outAmpSign m i == 1) &&
    (outAmpMag m i * den ≤ exMag) &&
    (exMag ≤ outAmpMag m i * den + den)
  else
    (outAmpSign m i == 0) &&
    (exMag ≤ outAmpMag m i * den) &&
    (outAmpMag m i * den ≤ exMag + den)

private lemma checkOutAmpNat_all :
    ((List.range 5).all fun m => (List.range 8).all fun i => checkOutAmpNat m i) = true := by
  decide +kernel

lemma outAmp_sound (m : ℕ) (hm4 : m ≤ 4) :
    (∀ i, outAmpSign m i ≤ 1) ∧
    (∀ i, i < 8 →
      0 ≤ (tailScale : ℝ) * (outerHarmonicAmp i * (outerHarmonicFreq i) ^ m) -
          (signedFromSignMag (outAmpSign m i) (outAmpMag m i) : ℝ) ∧
      (tailScale : ℝ) * (outerHarmonicAmp i * (outerHarmonicFreq i) ^ m) -
          (signedFromSignMag (outAmpSign m i) (outAmpMag m i) : ℝ) ≤ 1) := by
  constructor
  · intro i; unfold outAmpSign; split <;> decide
  · intro i hi
    have hall := checkOutAmpNat_all
    simp only [List.all_eq_true, List.mem_range] at hall
    have hchk := hall m (by omega) i hi
    unfold checkOutAmpNat at hchk
    rcases outerHarmonic_nat_eq hi with ⟨hA, hF⟩
    rw [hA, hF]
    set den : ℕ := outerCommonDen * (4 ^ m)
    have hden_pos : (0 : ℝ) < (den : ℝ) := by dsimp [den, outerCommonDen]; positivity
    have hcd_ne : (outerCommonDen : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (by unfold outerCommonDen; decide))
    have hex_rew :
        (tailScale : ℝ) * (((signedFromSignMag (outerAmpNumSign i) (outerAmpNumMag i) : ℝ) /
          (outerCommonDen : ℝ)) * ((outerFreqNum i : ℝ) / 4) ^ m) =
        ((signedFromSignMag (outerAmpNumSign i)
          (tailScale * outerAmpNumMag i * (outerFreqNum i) ^ m) : ℤ) : ℝ) / (den : ℝ) := by
      rw [div_pow]; dsimp [den, signedFromSignMag]
      cases (outerAmpNumSign i == 1) <;> simp <;> field_simp [hcd_ne]
    rw [hex_rew]
    dsimp only at hchk
    cases heS : (outerAmpNumSign i == 1)
    · rw [heS] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hfS, h1⟩, h2⟩
      have h1r : ((tailScale * outerAmpNumMag i * outerFreqNum i ^ m : ℕ) : ℝ) ≤
          ((outAmpMag m i * den : ℕ) : ℝ) := Nat.cast_le.mpr h1
      have h2r : ((outAmpMag m i * den : ℕ) : ℝ) ≤
          ((tailScale * outerAmpNumMag i * outerFreqNum i ^ m + den : ℕ) : ℝ) := Nat.cast_le.mpr h2
      unfold signedFromSignMag
      rw [heS, show (outAmpSign m i == 1) = false by rw [hfS]; rfl]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
      push_cast at h1r h2r ⊢
      constructor
      · rw [sub_nonneg, neg_div, neg_le_neg_iff, div_le_iff₀ hden_pos]; linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hden_pos]; linarith
    · rw [heS] at hchk
      simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hfS, h1⟩, h2⟩
      have h1r : ((outAmpMag m i * den : ℕ) : ℝ) ≤
          ((tailScale * outerAmpNumMag i * outerFreqNum i ^ m : ℕ) : ℝ) := Nat.cast_le.mpr h1
      have h2r : ((tailScale * outerAmpNumMag i * outerFreqNum i ^ m : ℕ) : ℝ) ≤
          ((outAmpMag m i * den + den : ℕ) : ℝ) := Nat.cast_le.mpr h2
      unfold signedFromSignMag
      rw [heS, show (outAmpSign m i == 1) = true by rw [hfS]; rfl]
      simp only [↓reduceIte, Int.cast_natCast]
      push_cast at h1r h2r ⊢
      constructor
      · rw [sub_nonneg, le_div_iff₀ hden_pos]; linarith
      · rw [sub_le_iff_le_add, div_le_iff₀ hden_pos]; linarith

lemma outerDerivBound_le_S (m : ℕ) (hm : m ≤ 5) :
    outerDerivBound m ≤ (outerDerivBoundS m : ℝ) / (tailScale : ℝ) := by
  interval_cases m <;> dsimp [outerDerivBound, outerDerivBoundS, tailScale] <;> norm_num

private lemma pop_guards_outer
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 tail : Bool}
    (h : (if (!c0 || !c1) = true then false else
          if (!c2) = true then false else
          if (!c3) = true then false else
          if (!c4) = true then false else
          if (!c5) = true then false else
          if (!c6) = true then false else
          if (!c7) = true then false else
          if (!c8) = true then false else
          if (!c9) = true then false else
          if (!c10) = true then false else
          if (c11 && c12) = true then tail else false) = true) :
    c0 = true ∧ c1 = true ∧ c2 = true ∧ c3 = true ∧ c4 = true ∧ c5 = true ∧
    c6 = true ∧ c7 = true ∧ c8 = true ∧ c9 = true ∧ c10 = true ∧
    c11 = true ∧ c12 = true ∧ tail = true := by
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
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h⟩

private lemma runOuter512_spec :
    ∀ (rem : ℕ), rem ≤ 512 →
      ∀ (zCur zStep : ℕ),
        validCSR zStep = true →
        ComplexBallS (circleExp ((2514 : ℝ) / 409600)) (unpackCSR zStep) →
        ((512 - rem) % 16 ≠ 0 →
          validCSR zCur = true ∧
          ComplexBallS (circleExp ((((2 * (512 - rem) + 1) * 1257 : ℕ) : ℝ) / 409600))
            (unpackCSR zCur)) →
        runOuter512 rem zCur zStep = true →
        ∀ (b : ℕ), 512 - rem ≤ b → b < 512 →
          ∀ s₁ ∈ Set.Icc (((b * 1257 : ℕ) : ℝ) / 51200) ((((b + 1) * 1257 : ℕ) : ℝ) / 51200),
            ∀ (s : ℝ), (∀ m : ℕ, |outerPeriodicShiftDeriv m s| = |outerPeriodicShiftDeriv m s₁|) →
              ∀ {rn : ℕ}, (rn = 164 ∨ rn = 174) →
                ∀ {p k : ℕ}, p + k ≤ 4 →
                  (∫ w : ℝ, (outerSmoothedJet ((rn : ℝ) / 200) p k w s) ^ 2 ∂(gaussianReal 0 1)) ≤
                    ((outerPsiCapS rn p k : ℝ) / (tailScale : ℝ)) ^ 2
  | 0, _, _, _, _, _, _, _, b, hb1, hb2 => by omega
  | rem + 1, hrem, zCur, zStep, hvStep, hzStep, hzCur, hrun, b_idx, hb_lo, hb_hi => by
      set b := 512 - (rem + 1)
      have hb_lt : b < 512 := by omega
      set okInit := if b % 16 == 0 then trigNat12Valid ((2 * b + 1) * 1257) 409600 else true
      set z1 := if b % 16 == 0 then trigNat12 ((2 * b + 1) * 1257) 409600 else zCur
      set z2 := cMulNat z1 z1
      set z3 := cMulNat z2 z1
      set z5 := cMulNat z3 z2
      set z7 := cMulNat z5 z2
      set z8 := cMulNat z7 z1
      set z16 := cMulNat z8 z8
      set z24 := cMulNat z16 z8
      set z32 := cMulNat z16 z16
      set zbs : List ℕ := [z1, z3, z5, z7, z8, z16, z24, z32]
      set res0 := evalAbsErrNat 0 (outAmpSign 0) (outAmpMag 0) zbs
      set rad0 := ((0x3fffffff + res0.2) >>> 30) + 1 +
        (102399 + outerDerivBoundS 1 * 1257) / 102400
      set lLo := (res0.1 >>> 30) - rad0
      set lHi := ((0x3fffffff + res0.1) >>> 30) + rad0
      set u1 := evalUbNat 1 ((102399 + outerDerivBoundS 2 * 1257) / 102400)
        (outAmpSign 1) (outAmpMag 1) zbs
      set u2 := evalUbNat 2 ((102399 + outerDerivBoundS 3 * 1257) / 102400)
        (outAmpSign 2) (outAmpMag 2) zbs
      set u3 := evalUbNat 3 ((102399 + outerDerivBoundS 4 * 1257) / 102400)
        (outAmpSign 3) (outAmpMag 3) zbs
      set u4 := evalUbNat 4 ((102399 + outerDerivBoundS 5 * 1257) / 102400)
        (outAmpSign 4) (outAmpMag 4) zbs
      set zNext := cMulNat z1 zStep
      have hrun_def : runOuter512 (rem + 1) zCur zStep =
        (if (!okInit || !validCSR z1) = true then false else
         if (!validCSR z2) = true then false else
         if (!validCSR z3) = true then false else
         if (!validCSR z5) = true then false else
         if (!validCSR z7) = true then false else
         if (!validCSR z8) = true then false else
         if (!validCSR z16) = true then false else
         if (!validCSR z24) = true then false else
         if (!validCSR z32) = true then false else
         if (!validCSR zNext) = true then false else
         if (checkOneRadiusAtBox 164 lLo lHi u1 u2 u3 u4 &&
             checkOneRadiusAtBox 174 lLo lHi u1 u2 u3 u4) = true then
           runOuter512 rem zNext zStep
         else false) := rfl
      rcases pop_guards_outer (hrun_def ▸ hrun) with
        ⟨hokInit, hv1, hv2, hv3, hv5, hv7, hv8, hv16, hv24, hv32, hvNext, hc164, hc174, htail⟩
      have hz1 : ComplexBallS (circleExp ((((2 * b + 1) * 1257 : ℕ) : ℝ) / 409600)) (unpackCSR z1) := by
        by_cases hmod : b % 16 = 0
        · have hbeq : (b % 16 == 0) = true := beq_iff_eq.mpr hmod
          have hok : trigNat12Valid ((2 * b + 1) * 1257) 409600 = true := by
            dsimp [okInit] at hokInit; rwa [hbeq, ite_eq_left rfl] at hokInit
          have h1 : z1 = trigNat12 ((2 * b + 1) * 1257) 409600 := by
            dsimp [z1]; rw [hbeq, ite_eq_left rfl]
          rw [h1]
          exact (trigNat12_sound (by decide) (by omega) hok).2
        · have hbeq : (b % 16 == 0) = false := beq_eq_false_iff_ne.mpr hmod
          have h1 : z1 = zCur := by dsimp [z1]; rw [hbeq]; rfl
          rw [h1]; exact (hzCur hmod).2
      by_cases hbb : b_idx = b
      · subst hbb
        intro s₁ hs₁ s hs_eq rn hrn p k hpk
        have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
        set wBase : ℂ := circleExp ((((2 * b + 1) * 1257 : ℕ) : ℝ) / 409600)
        have hz2 := cMulNat_sound hv1 hv1 hv2 hz1 hz1
        have hz3 := cMulNat_sound hv2 hv1 hv3 hz2 hz1
        have hz5 := cMulNat_sound hv3 hv2 hv5 hz3 hz2
        have hz7 := cMulNat_sound hv5 hv2 hv7 hz5 hz2
        have hz8 := cMulNat_sound hv7 hv1 hv8 hz7 hz1
        have hz16 := cMulNat_sound hv8 hv8 hv16 hz8 hz8
        have hz24 := cMulNat_sound hv16 hv8 hv24 hz16 hz8
        have hz32 := cMulNat_sound hv16 hv16 hv32 hz16 hz16
        let s₀ : ℝ := (((2 * b + 1) * 1257 : ℕ) : ℝ) / 102400
        have hdist : |s₁ - s₀| ≤ 1257 / 102400 := by
          rcases hs₁ with ⟨hlo, hhi⟩
          dsimp [s₀]; push_cast at hlo hhi ⊢
          rw [abs_le]; constructor <;> linarith
        have hzb_all : ∀ i, i < 8 →
            ComplexBallS (circleExp (outerHarmonicFreq i * s₀)) (unpackCSR (zbs.getD i 0)) := by
          have hw_pow : ∀ j : ℕ, circleExp (((j : ℝ) / 4) * s₀) = wBase ^ j := by
            intro j; dsimp [wBase, s₀]; rw [circleExp_pow]; unfold circleExp
            congr 2; push_cast; ring
          intro i hi
          rw [(outerHarmonic_nat_eq hi).2, hw_pow (outerFreqNum i)]
          interval_cases i <;>
            simp only [outerFreqNum, zbs, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD]
          · rw [pow_one]; exact hz1
          · rw [show wBase ^ 3 = (wBase * wBase) * wBase by ring]; exact hz3
          · rw [show wBase ^ 5 = ((wBase * wBase) * wBase) * (wBase * wBase) by ring]; exact hz5
          · rw [show wBase ^ 7 = (((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase) by ring]; exact hz7
          · rw [show wBase ^ 8 = ((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase by ring]; exact hz8
          · rw [show wBase ^ 16 = (((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase) *
              (((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase) by ring]; exact hz16
          · rw [show wBase ^ 24 = ((((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase) *
              (((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase)) *
              (((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase) by ring]; exact hz24
          · rw [show wBase ^ 32 = ((((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase) *
              (((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase)) *
              ((((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase) *
              (((((wBase * wBase) * wBase) * (wBase * wBase)) * (wBase * wBase)) * wBase)) by ring]; exact hz32
        have hmvt_m : ∀ (m : ℕ), m ≤ 4 →
            outerDerivBound (m + 1) * (1257 / 102400 : ℝ) ≤
              (((102399 + outerDerivBoundS (m + 1) * 1257) / 102400 : ℕ) : ℝ) / (tailScale : ℝ) := by
          intro m hm
          have hcomm : 102399 + outerDerivBoundS (m + 1) * 1257 =
              outerDerivBoundS (m + 1) * 1257 + 102400 - 1 := by omega
          rw [hcomm]
          calc
            outerDerivBound (m + 1) * (1257 / 102400 : ℝ)
                ≤ ((outerDerivBoundS (m + 1) : ℝ) / (tailScale : ℝ)) * (1257 / 102400 : ℝ) :=
                  mul_le_mul_of_nonneg_right (outerDerivBound_le_S (m + 1) (by omega)) (by norm_num)
            _ = (((outerDerivBoundS (m + 1) * 1257 : ℕ) : ℝ) / 102400) / (tailScale : ℝ) := by
                  push_cast; ring
            _ ≤ (((outerDerivBoundS (m + 1) * 1257 + 102400 - 1) / 102400 : ℕ) : ℝ) / (tailScale : ℝ) :=
                  div_le_div_of_nonneg_right (real_div_le_nat_ceil_div (by decide : 0 < 102400))
                    (le_of_lt hS)
        have hub_m : ∀ (m : ℕ), 1 ≤ m → m ≤ 4 →
            |outerPeriodicShiftDeriv m s| ≤
              (evalUbNat m ((102399 + outerDerivBoundS (m + 1) * 1257) / 102400)
                (outAmpSign m) (outAmpMag m) zbs : ℝ) / (tailScale : ℝ) := by
          intro m hm1 hm4
          rw [hs_eq m]
          rcases outAmp_sound m hm4 with ⟨haS, haB⟩
          exact evalUbNat_sound 8 outerHarmonicAmp outerHarmonicFreq m
            ((102399 + outerDerivBoundS (m + 1) * 1257) / 102400) s₁ s₀ (1257 / 102400)
            (abs_outerPeriodicShiftDeriv_le (m + 1)) (outAmpSign m) (outAmpMag m) zbs
            rfl haS haB hzb_all hdist (hmvt_m m hm4)
        rcases outAmp_sound 0 (by decide) with ⟨haS0, haB0⟩
        rcases accumSineNat_sound 8 outerHarmonicAmp outerHarmonicFreq 0 s₀
          (outAmpSign 0) (outAmpMag 0) zbs rfl haS0 haB0 hzb_all with ⟨hmid_lo, hmid_hi⟩
        change (res0.1 : ℝ) - (res0.2 : ℝ) ≤ (tailScale : ℝ) ^ 2 * |outerPeriodicShift s₀| at hmid_lo
        change (tailScale : ℝ) ^ 2 * |outerPeriodicShift s₀| ≤ (res0.1 : ℝ) + (res0.2 : ℝ) at hmid_hi
        have hmvt0 : |outerPeriodicShift s₁ - outerPeriodicShift s₀| ≤
            (((102399 + outerDerivBoundS 1 * 1257) / 102400 : ℕ) : ℝ) / (tailScale : ℝ) := by
          have hB1 : 0 ≤ outerDerivBound 1 := (abs_nonneg _).trans (abs_outerPeriodicShiftDeriv_le 1 0)
          exact (abs_sinePolyDeriv_sub_le 8 outerHarmonicAmp outerHarmonicFreq 0
            (abs_outerPeriodicShiftDeriv_le 1) s₁ s₀).trans
            ((mul_le_mul_of_nonneg_left hdist hB1).trans (hmvt_m 0 (by decide)))
        have herr2 : (res0.2 : ℝ) / (tailScale : ℝ) ≤
            ((((0x3fffffff + res0.2) >>> 30 : ℕ)) : ℝ) := by
          rw [Nat.shiftRight_eq_div_pow, show 2 ^ 30 = tailScale by rfl]
          have hc : 0x3fffffff + res0.2 = res0.2 + tailScale - 1 := by unfold tailScale; omega
          rw [hc]; exact real_div_le_nat_ceil_div tailScale_pos
        have hr1_lo : (((res0.1 >>> 30 : ℕ)) : ℝ) ≤ (res0.1 : ℝ) / (tailScale : ℝ) := by
          rw [Nat.shiftRight_eq_div_pow, show 2 ^ 30 = tailScale by rfl]
          exact nat_div_le_real_div _ _
        have hr1_hi : (res0.1 : ℝ) / (tailScale : ℝ) ≤
            ((((0x3fffffff + res0.1) >>> 30 : ℕ)) : ℝ) := by
          rw [Nat.shiftRight_eq_div_pow, show 2 ^ 30 = tailScale by rfl]
          have hc : 0x3fffffff + res0.1 = res0.1 + tailScale - 1 := by unfold tailScale; omega
          rw [hc]; exact real_div_le_nat_ceil_div tailScale_pos
        have hmid_lo_div : ((res0.1 : ℝ) - (res0.2 : ℝ)) / (tailScale : ℝ) ≤
            (tailScale : ℝ) * |outerPeriodicShift s₀| := by
          rw [div_le_iff₀ hS]; nlinarith
        have hmid_hi_div : (tailScale : ℝ) * |outerPeriodicShift s₀| ≤
            ((res0.1 : ℝ) + (res0.2 : ℝ)) / (tailScale : ℝ) := by
          rw [le_div_iff₀ hS]; nlinarith
        have hs_diff : |(tailScale : ℝ) * (|outerPeriodicShift s₁|) -
            (tailScale : ℝ) * (|outerPeriodicShift s₀|)| ≤
            (((102399 + outerDerivBoundS 1 * 1257) / 102400 : ℕ) : ℝ) := by
          rw [← mul_sub, abs_mul, abs_of_pos hS, mul_comm]
          have h1 := (abs_abs_sub_abs_le (outerPeriodicShift s₁) (outerPeriodicShift s₀)).trans hmvt0
          exact (le_div_iff₀ hS).mp h1
        have hshift_eq : |outerPeriodicShift s| = |outerPeriodicShift s₁| := hs_eq 0
        have hL_lo : (lLo : ℝ) / (tailScale : ℝ) ≤ |outerPeriodicShift s| := by
          rw [hshift_eq, div_le_iff₀ hS, mul_comm]
          by_cases hle : res0.1 >>> 30 ≤ rad0
          · have hz : lLo = 0 := Nat.sub_eq_zero_of_le hle
            rw [hz]; simp; positivity
          · push Not at hle
            have hcast : (lLo : ℝ) = (((res0.1 >>> 30 : ℕ)) : ℝ) - (rad0 : ℝ) := by
              dsimp [lLo]; rw [Nat.cast_sub (le_of_lt hle)]
            rw [hcast]; dsimp [rad0]; push_cast
            rw [sub_div] at hmid_lo_div
            rcases abs_le.mp hs_diff with ⟨hs1, _⟩
            linarith
        have hL_hi : |outerPeriodicShift s| ≤ (lHi : ℝ) / (tailScale : ℝ) := by
          rw [hshift_eq, le_div_iff₀ hS, mul_comm]
          dsimp [lHi, rad0]; push_cast
          rw [add_div] at hmid_hi_div
          rcases abs_le.mp hs_diff with ⟨_, hs2⟩
          linarith
        have hchk_rn : checkOneRadiusAtBox rn lLo lHi u1 u2 u3 u4 = true := by
          rcases hrn with rfl | rfl
          · exact hc164
          · exact hc174
        exact checkOneRadiusAtBox_sound hrn hchk_rn hL_lo hL_hi
          (hub_m 1 (by decide) (by decide))
          (hub_m 2 (by decide) (by decide))
          (hub_m 3 (by decide) (by decide))
          (hub_m 4 (by decide) (by decide)) hpk
      · intro s₁ hs₁ s hs_eq rn hrn p k hpk
        have hzNext_ball :
            ComplexBallS (circleExp ((((2 * (512 - rem) + 1) * 1257 : ℕ) : ℝ) / 409600))
              (unpackCSR zNext) := by
          have hmul_ce : circleExp ((((2 * (512 - rem) + 1) * 1257 : ℕ) : ℝ) / 409600) =
              circleExp ((((2 * b + 1) * 1257 : ℕ) : ℝ) / 409600) *
                circleExp ((2514 : ℝ) / 409600) := by
            unfold circleExp; rw [← Complex.exp_add]
            have hb_succ : 512 - rem = b + 1 := by omega
            rw [hb_succ]; congr 1; push_cast; ring
          rw [hmul_ce]
          exact cMulNat_sound hv1 hvStep hvNext hz1 hzStep
        exact runOuter512_spec rem (by omega) zNext zStep hvStep hzStep
          (fun _ => ⟨hvNext, hzNext_ball⟩) htail b_idx (by omega) hb_hi s₁ hs₁ s hs_eq hrn hpk

private def checkOuterAux (tv : Bool) (zStep : ℕ) (res : Bool) : Bool :=
  if !tv then false else
  if !(validCSR zStep) then false else
  res

private lemma checkOuterAux_unpack {tv : Bool} {zStep : ℕ} {res : Bool}
    (h : checkOuterAux tv zStep res = true) :
    tv = true ∧ validCSR zStep = true ∧ res = true := by
  unfold checkOuterAux at h
  cases tv with
  | false => simp at h
  | true =>
    cases hv : validCSR zStep with
    | false => simp [hv] at h
    | true => simp [hv] at h; exact ⟨rfl, rfl, h⟩

private lemma integral_outerSmoothedJet_sq_le_gen {rn : ℕ} (_hrn : rn = 164 ∨ rn = 174)
    {p k : ℕ} (_hpk : p + k ≤ 4) (s : ℝ)
    (tv : Bool) (zStep : ℕ) (res : Bool)
    (hraw : checkOuterAux tv zStep res = true)
    (htrig : tv = true → ComplexBallS (circleExp ((2514 : ℝ) / 409600)) (unpackCSR zStep))
    (hspec : validCSR zStep = true →
      ComplexBallS (circleExp ((2514 : ℝ) / 409600)) (unpackCSR zStep) →
      res = true →
      ∀ (b : ℕ), 0 ≤ b → b < 512 →
        ∀ s₁ ∈ Set.Icc (((b * 1257 : ℕ) : ℝ) / 51200) ((((b + 1) * 1257 : ℕ) : ℝ) / 51200),
          ∀ (s : ℝ), (∀ m : ℕ, |outerPeriodicShiftDeriv m s| = |outerPeriodicShiftDeriv m s₁|) →
            (∫ w : ℝ, (outerSmoothedJet ((rn : ℝ) / 200) p k w s) ^ 2 ∂(gaussianReal 0 1)) ≤
              ((outerPsiCapS rn p k : ℝ) / (tailScale : ℝ)) ^ 2) :
    (∫ w : ℝ, (outerSmoothedJet ((rn : ℝ) / 200) p k w s) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((outerPsiCapS rn p k : ℝ) / (tailScale : ℝ)) ^ 2 := by
  rcases checkOuterAux_unpack hraw with ⟨htv, hvStep, hres⟩
  rcases exists_fundamental_domain_8pi s with ⟨s₁, ⟨hs₁_0, hs₁_4pi⟩, hs_eq⟩
  have hpi_lt : π < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hs₁_lt : s₁ < 1257 / 100 := by linarith
  let b : ℕ := Nat.floor (s₁ * 51200 / 1257)
  have harg_nn : 0 ≤ s₁ * 51200 / 1257 := by positivity
  have harg_lt : s₁ * 51200 / 1257 < 512 := by linarith
  have hb_lt : b < 512 := (Nat.floor_lt harg_nn).mpr harg_lt
  have hb_lo : ((b * 1257 : ℕ) : ℝ) / 51200 ≤ s₁ := by
    have := Nat.floor_le harg_nn
    push_cast; linarith
  have hb_hi : s₁ ≤ (((b + 1) * 1257 : ℕ) : ℝ) / 51200 := by
    have := le_of_lt (Nat.lt_floor_add_one (s₁ * 51200 / 1257))
    push_cast at this ⊢; linarith
  exact hspec hvStep (htrig htv) hres b (Nat.zero_le b) hb_lt s₁ ⟨hb_lo, hb_hi⟩ s hs_eq

theorem integral_outerSmoothedJet_sq_le {rn : ℕ} (hrn : rn = 164 ∨ rn = 174)
    {p k : ℕ} (hpk : p + k ≤ 4) (s : ℝ) :
    (∫ w : ℝ, (outerSmoothedJet ((rn : ℝ) / 200) p k w s) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((outerPsiCapS rn p k : ℝ) / (tailScale : ℝ)) ^ 2 := by
  exact integral_outerSmoothedJet_sq_le_gen hrn hpk s
    (trigNat12Valid 2514 409600) (trigNat12 2514 409600)
    (runOuter512 512 (trigNat12 2514 409600) (trigNat12 2514 409600))
    all_three_tail_certificates_true.2.1
    (fun htv => (trigNat12_sound (by decide) (by decide) htv).2)
    (fun hv hz hr b _ hb s₁ hs₁ s' hseq =>
      runOuter512_spec 512 le_rfl _ _ hv hz (fun h => absurd rfl h) hr
        b (Nat.zero_le b) hb s₁ hs₁ s' hseq hrn hpk)



/-! ## Section 4: Four-Stream Fubini Product Bound, Sobolev Chain Assembly, and `fdb4Nat_sound` -/

/-- Four-coordinate tuple of `innerPeriodicWaveDeriv` degree lists, stored as first-order data
so kernel evaluation reduces without function closures. -/
abbrev QuadDegList : Type := List ℕ × List ℕ × List ℕ × List ℕ

def quadGet (q : QuadDegList) (i : Fin 4) : List ℕ :=
  match i.1 with
  | 0 => q.1
  | 1 => q.2.1
  | 2 => q.2.2.1
  | _ => q.2.2.2

def quadSet (q : QuadDegList) (i : Fin 4) (dl : List ℕ) : QuadDegList :=
  match i.1 with
  | 0 => (dl, q.2.1, q.2.2.1, q.2.2.2)
  | 1 => (q.1, dl, q.2.2.1, q.2.2.2)
  | 2 => (q.1, q.2.1, dl, q.2.2.2)
  | _ => (q.1, q.2.1, q.2.2.1, dl)

lemma quadGet_quadSet_same (q : QuadDegList) (i : Fin 4) (dl : List ℕ) :
    quadGet (quadSet q i dl) i = dl := by
  fin_cases i <;> rfl

lemma quadGet_quadSet_ne (q : QuadDegList) {i j : Fin 4} (dl : List ℕ) (hij : j ≠ i) :
    quadGet (quadSet q i dl) j = quadGet q j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

/-- Formal product-rule derivative of a single `degListProd` factor list. -/
def derivDegList : List ℕ → List (List ℕ)
  | [] => []
  | d :: ds => ((d + 1) :: ds) :: (derivDegList ds).map (fun r => d :: r)

private lemma list_mul_sum (c : ℝ) (L : List ℝ) :
    c * L.sum = (L.map (fun x => c * x)).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [mul_add, ih]

private lemma list_sum_mul (L : List ℝ) (c : ℝ) :
    L.sum * c = (L.map (fun x => x * c)).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [add_mul, ih]

lemma hasDerivAt_degListProd (dl : List ℕ) (x : ℝ) :
    HasDerivAt (degListProd dl)
      (((derivDegList dl).map (fun dl' => degListProd dl' x)).sum) x := by
  induction dl with
  | nil =>
      change HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x
      exact hasDerivAt_const x (1 : ℝ)
  | cons d ds ih =>
      have hd : HasDerivAt (innerPeriodicWaveDeriv d) (innerPeriodicWaveDeriv (d + 1) x) x := by
        unfold innerPeriodicWaveDeriv
        exact hasDerivAt_sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq d x
      have hfn : degListProd (d :: ds) = fun t => innerPeriodicWaveDeriv d t * degListProd ds t := by
        ext t; rfl
      rw [hfn]
      convert hd.mul ih using 1
      simp only [derivDegList, List.map_cons, List.sum_cons]
      rw [list_mul_sum]
      simp only [List.map_map]
      rfl

def degListSum : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + degListSum ds

private def checkDegListStepValid : Bool :=
  allValidDegLists.all (fun dl =>
    if degListSum dl ≤ 3 then
      degListValid (1 :: dl) &&
      (degListSum (1 :: dl) == degListSum dl + 1) &&
      (derivDegList dl).all (fun dl' =>
        degListValid dl' && (degListSum dl' == degListSum dl + 1))
    else true)

private lemma checkDegListStepValid_true : checkDegListStepValid = true := by
  decide +kernel

lemma degListStep_valid {dl : List ℕ} (hv : degListValid dl = true) (hsum : degListSum dl ≤ 3) :
    (degListValid (1 :: dl) = true ∧ degListSum (1 :: dl) = degListSum dl + 1) ∧
    ∀ dl' ∈ derivDegList dl, degListValid dl' = true ∧ degListSum dl' = degListSum dl + 1 := by
  have hall := checkDegListStepValid_true
  unfold checkDegListStepValid at hall
  rw [List.all_eq_true] at hall
  have hmem : dl ∈ allValidDegLists := List.contains_iff_mem.mp hv
  have hdl := hall dl hmem
  rw [ite_eq_left hsum] at hdl
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hdl
  exact ⟨⟨hdl.1.1, hdl.1.2⟩, hdl.2⟩

/-- Evaluation of a single auxiliary-derivative monomial `(k, q)` at `ω = (w, x)`. -/
def auxSingleTermEval (r : ℝ) (p : ℕ) (t : ℕ × QuadDegList) (ω : ℝ × (Fin 4 → ℝ)) : ℝ :=
  outerSmoothedJet r p t.1 ω.1 (∑ j : Fin 4, innerPeriodicWave (ω.2 j)) *
    ∏ j : Fin 4, degListProd (quadGet t.2 j) (ω.2 j)

/-- Sum of `auxSingleTermEval` across a formal list of monomials. -/
def auxTermListEval (r : ℝ) (p : ℕ) (ts : List (ℕ × QuadDegList)) (ω : ℝ × (Fin 4 → ℝ)) : ℝ :=
  (ts.map (fun t => auxSingleTermEval r p t ω)).sum

lemma auxTermListEval_nil (r : ℝ) (p : ℕ) (ω : ℝ × (Fin 4 → ℝ)) :
    auxTermListEval r p [] ω = 0 := rfl

lemma auxTermListEval_cons (r : ℝ) (p : ℕ) (t : ℕ × QuadDegList) (ts : List (ℕ × QuadDegList))
    (ω : ℝ × (Fin 4 → ℝ)) :
    auxTermListEval r p (t :: ts) ω =
      auxSingleTermEval r p t ω + auxTermListEval r p ts ω := rfl

lemma auxTermListEval_append (r : ℝ) (p : ℕ) (ts₁ ts₂ : List (ℕ × QuadDegList))
    (ω : ℝ × (Fin 4 → ℝ)) :
    auxTermListEval r p (ts₁ ++ ts₂) ω =
      auxTermListEval r p ts₁ ω + auxTermListEval r p ts₂ ω := by
  unfold auxTermListEval
  rw [List.map_append, List.sum_append]

/-- One-step auxiliary partial differentiation of a single monomial along coordinate `i₀`. -/
def stepSingleTerm (i₀ : Fin 4) (t : ℕ × QuadDegList) : List (ℕ × QuadDegList) :=
  let dl := quadGet t.2 i₀
  (t.1 + 1, quadSet t.2 i₀ (1 :: dl)) ::
    (derivDegList dl).map (fun dl' => (t.1, quadSet t.2 i₀ dl'))

/-- One-step auxiliary partial differentiation of a list of monomials along `i₀`. -/
def stepTermList (i₀ : Fin 4) : List (ℕ × QuadDegList) → List (ℕ × QuadDegList)
  | [] => []
  | t :: ts => stepSingleTerm i₀ t ++ stepTermList i₀ ts

def initQuadTerms : List (ℕ × QuadDegList) :=
  [(0, ([], [], [], []))]

/-- Left-to-right sequential differentiation matching `HasAuxDerivChain`. -/
def auxTermsChain : ∀ {s : ℕ}, (Fin s → Fin 4) → List (ℕ × QuadDegList) → List (ℕ × QuadDegList)
  | 0, _, ts => ts
  | _ + 1, ι, ts => auxTermsChain (Fin.tail ι) (stepTermList (ι 0) ts)

def quadSum (q : QuadDegList) : ℕ :=
  degListSum q.1 + degListSum q.2.1 + degListSum q.2.2.1 + degListSum q.2.2.2

lemma quadSum_eq_finset_sum (q : QuadDegList) :
    quadSum q = ∑ j : Fin 4, degListSum (quadGet q j) := by
  rw [Fin.sum_univ_four]
  change quadSum q = degListSum q.1 + degListSum q.2.1 + degListSum q.2.2.1 + degListSum q.2.2.2
  rfl

def validQuadTerm (m : ℕ) (t : ℕ × QuadDegList) : Prop :=
  t.1 ≤ m ∧ quadSum t.2 = m ∧ ∀ j : Fin 4, degListValid (quadGet t.2 j) = true

lemma stepSingleTerm_valid {m : ℕ} (hm : m ≤ 3) {t : ℕ × QuadDegList}
    (hv : validQuadTerm m t) (i₀ : Fin 4) :
    ∀ t' ∈ stepSingleTerm i₀ t, validQuadTerm (m + 1) t' := by
  rcases hv with ⟨hk, hqsum, hval⟩
  have hdl_le : degListSum (quadGet t.2 i₀) ≤ 3 := by
    have h1 : degListSum (quadGet t.2 i₀) ≤ ∑ j : Fin 4, degListSum (quadGet t.2 j) :=
      Finset.single_le_sum (f := fun j : Fin 4 => degListSum (quadGet t.2 j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    rw [← quadSum_eq_finset_sum] at h1
    omega
  rcases degListStep_valid (hval i₀) hdl_le with ⟨⟨hv1, hs1⟩, hderiv⟩
  have hq_upd : ∀ (dl' : List ℕ), degListSum dl' = degListSum (quadGet t.2 i₀) + 1 →
      quadSum (quadSet t.2 i₀ dl') = m + 1 := by
    intro dl' hdl'
    rw [quadSum_eq_finset_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    rw [quadGet_quadSet_same, hdl']
    have her : (∑ x ∈ Finset.univ.erase i₀, degListSum (quadGet (quadSet t.2 i₀ dl') x)) =
        ∑ x ∈ Finset.univ.erase i₀, degListSum (quadGet t.2 x) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [quadGet_quadSet_ne _ _ (Finset.ne_of_mem_erase hj)]
    rw [her]
    have horig : degListSum (quadGet t.2 i₀) +
        (∑ x ∈ Finset.univ.erase i₀, degListSum (quadGet t.2 x)) = m := by
      rw [Finset.add_sum_erase Finset.univ (fun j : Fin 4 => degListSum (quadGet t.2 j))
        (Finset.mem_univ i₀), ← quadSum_eq_finset_sum, hqsum]
    omega
  intro t' ht'
  unfold stepSingleTerm at ht'
  simp only [List.mem_cons, List.mem_map] at ht'
  rcases ht' with rfl | ⟨dl', hmem', rfl⟩
  · refine ⟨by omega, hq_upd _ hs1, fun j => ?_⟩
    by_cases hj : j = i₀
    · subst hj; rw [quadGet_quadSet_same]; exact hv1
    · rw [quadGet_quadSet_ne _ _ hj]; exact hval j
  · rcases hderiv dl' hmem' with ⟨hvd, hsd⟩
    refine ⟨by omega, hq_upd _ hsd, fun j => ?_⟩
    by_cases hj : j = i₀
    · subst hj; rw [quadGet_quadSet_same]; exact hvd
    · rw [quadGet_quadSet_ne _ _ hj]; exact hval j

lemma stepTermList_valid {m : ℕ} (hm : m ≤ 3) {ts : List (ℕ × QuadDegList)}
    (hv : ∀ t ∈ ts, validQuadTerm m t) (i₀ : Fin 4) :
    ∀ t' ∈ stepTermList i₀ ts, validQuadTerm (m + 1) t' := by
  induction ts with
  | nil => intro _ h; cases h
  | cons t ts ih =>
      intro t' ht'
      simp only [stepTermList, List.mem_append] at ht'
      rcases ht' with h1 | h2
      · exact stepSingleTerm_valid hm (hv t (List.mem_cons_self)) i₀ t' h1
      · exact ih (fun u hu => hv u (List.mem_cons_of_mem _ hu)) t' h2

lemma stepTermList_length_le {m : ℕ} (hm : m ≤ 3) {ts : List (ℕ × QuadDegList)}
    (hv : ∀ t ∈ ts, validQuadTerm m t) (i₀ : Fin 4) :
    (stepTermList i₀ ts).length ≤ 5 * ts.length := by
  have hlen_dl : ∀ dl : List ℕ, (derivDegList dl).length = dl.length := by
    intro dl; induction dl with
    | nil => rfl
    | cons d ds ih => simp [derivDegList, ih]
  have hlen_le_sum : ∀ dl : List ℕ, degListValid dl = true → dl.length ≤ degListSum dl := by
    have hchk : (allValidDegLists.all (fun dl => decide (dl.length ≤ degListSum dl))) = true := by
      decide +kernel
    rw [List.all_eq_true] at hchk
    intro dl hdl
    exact of_decide_eq_true (hchk dl (List.contains_iff_mem.mp hdl))
  induction ts with
  | nil => simp [stepTermList]
  | cons t ts ih =>
      simp only [stepTermList, List.length_append, List.length_cons]
      have ht := hv t (List.mem_cons_self)
      have h1 : (stepSingleTerm i₀ t).length ≤ 5 := by
        unfold stepSingleTerm
        simp only [List.length_cons, List.length_map, hlen_dl]
        have hl := hlen_le_sum (quadGet t.2 i₀) (ht.2.2 i₀)
        have hs : degListSum (quadGet t.2 i₀) ≤ m := by
          have := Finset.single_le_sum (f := fun j : Fin 4 => degListSum (quadGet t.2 j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
          rw [← quadSum_eq_finset_sum, ht.2.1] at this
          exact this
        omega
      have h2 := ih (fun u hu => hv u (List.mem_cons_of_mem _ hu))
      omega

lemma hasDerivAt_auxSingleTermEval {r : ℝ} (hr1 : r < 1) (p : ℕ)
    (t : ℕ × QuadDegList) (ht : t.1 ≤ 3) (i₀ : Fin 4) (w : ℝ) (x : Fin 4 → ℝ) :
    HasDerivAt (fun u : ℝ => auxSingleTermEval r p t (w, Function.update x i₀ u))
      (auxTermListEval r p (stepSingleTerm i₀ t) (w, x)) (x i₀) := by
  let sRest : ℝ := ∑ j ∈ Finset.univ.erase i₀, innerPeriodicWave (x j)
  let pRest : ℝ := ∏ j ∈ Finset.univ.erase i₀, degListProd (quadGet t.2 j) (x j)
  have hsum_eq : ∀ u : ℝ,
      (∑ j : Fin 4, innerPeriodicWave (Function.update x i₀ u j)) =
        innerPeriodicWave u + sRest := by
    intro u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hprod_eq : ∀ u : ℝ,
      (∏ j : Fin 4, degListProd (quadGet t.2 j) (Function.update x i₀ u j)) =
        degListProd (quadGet t.2 i₀) u * pRest := by
    intro u
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hfn : (fun u : ℝ => auxSingleTermEval r p t (w, Function.update x i₀ u)) =
      fun u : ℝ =>
        outerSmoothedJet r p t.1 w (innerPeriodicWave u + sRest) *
          (degListProd (quadGet t.2 i₀) u * pRest) := by
    ext u; unfold auxSingleTermEval; rw [hsum_eq, hprod_eq]
  rw [hfn]
  have hs_at : innerPeriodicWave (x i₀) + sRest = ∑ j : Fin 4, innerPeriodicWave (x j) := by
    have := hsum_eq (x i₀); rw [Function.update_eq_self] at this; exact this.symm
  have hd_inner : HasDerivAt (fun u : ℝ => innerPeriodicWave u + sRest)
      (innerPeriodicWaveDeriv 1 (x i₀)) (x i₀) := by
    unfold innerPeriodicWave innerPeriodicWaveDeriv
    simpa using (hasDerivAt_sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq 0 (x i₀)).add_const sRest
  have hd_jet : HasDerivAt
      (fun u : ℝ => outerSmoothedJet r p t.1 w (innerPeriodicWave u + sRest))
      (outerSmoothedJet r p (t.1 + 1) w (∑ j : Fin 4, innerPeriodicWave (x j)) *
        innerPeriodicWaveDeriv 1 (x i₀)) (x i₀) := by
    have h1 := hasDerivAt_outerSmoothedJet hr1 p ht w (innerPeriodicWave (x i₀) + sRest)
    have hcomp := HasDerivAt.comp (x i₀) h1 hd_inner
    rw [hs_at] at hcomp
    exact hcomp
  have hd_prod : HasDerivAt (fun u : ℝ => degListProd (quadGet t.2 i₀) u * pRest)
      ((((derivDegList (quadGet t.2 i₀)).map (fun dl' => degListProd dl' (x i₀))).sum) * pRest)
      (x i₀) := by
    simpa using (hasDerivAt_degListProd (quadGet t.2 i₀) (x i₀)).mul_const pRest
  convert hd_jet.mul hd_prod using 1
  unfold stepSingleTerm auxTermListEval
  simp only [List.map_cons, List.sum_cons]
  have hhead : auxSingleTermEval r p (t.1 + 1, quadSet t.2 i₀ (1 :: quadGet t.2 i₀)) (w, x) =
      (outerSmoothedJet r p (t.1 + 1) w (∑ j : Fin 4, innerPeriodicWave (x j)) *
        innerPeriodicWaveDeriv 1 (x i₀)) * (degListProd (quadGet t.2 i₀) (x i₀) * pRest) := by
    unfold auxSingleTermEval
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), quadGet_quadSet_same]
    have her : (∏ j ∈ Finset.univ.erase i₀,
        degListProd (quadGet (quadSet t.2 i₀ (1 :: quadGet t.2 i₀)) j) (x j)) = pRest := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [quadGet_quadSet_ne _ _ (Finset.ne_of_mem_erase hj)]
    rw [her]; dsimp [degListProd]; ring
  have htail :
      ((List.map
          (fun dl' => auxSingleTermEval r p (t.1, quadSet t.2 i₀ dl') (w, x))
          (derivDegList (quadGet t.2 i₀))).sum) =
      outerSmoothedJet r p t.1 w (∑ j : Fin 4, innerPeriodicWave (x j)) *
        ((((derivDegList (quadGet t.2 i₀)).map (fun dl' => degListProd dl' (x i₀))).sum) * pRest) := by
    rw [list_sum_mul, list_mul_sum, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun dl' _ => ?_
    unfold auxSingleTermEval
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), quadGet_quadSet_same]
    have her : (∏ j ∈ Finset.univ.erase i₀,
        degListProd (quadGet (quadSet t.2 i₀ dl') j) (x j)) = pRest := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [quadGet_quadSet_ne _ _ (Finset.ne_of_mem_erase hj)]
    rw [her]; dsimp [Function.comp]
  rw [List.map_map]
  change auxSingleTermEval r p (t.1 + 1, quadSet t.2 i₀ (1 :: quadGet t.2 i₀)) (w, x) +
      ((List.map (fun dl' => auxSingleTermEval r p (t.1, quadSet t.2 i₀ dl') (w, x))
        (derivDegList (quadGet t.2 i₀))).sum) = _
  rw [hhead, htail, hs_at]

lemma hasDerivAt_auxTermListEval {r : ℝ} (hr1 : r < 1) (p : ℕ)
    (ts : List (ℕ × QuadDegList)) (hts : ∀ t ∈ ts, t.1 ≤ 3)
    (i₀ : Fin 4) (w : ℝ) (x : Fin 4 → ℝ) :
    HasDerivAt (fun u : ℝ => auxTermListEval r p ts (w, Function.update x i₀ u))
      (auxTermListEval r p (stepTermList i₀ ts) (w, x)) (x i₀) := by
  induction ts with
  | nil =>
      simp only [stepTermList, auxTermListEval_nil]
      exact hasDerivAt_const (x i₀) (0 : ℝ)
  | cons t ts ih =>
      have hfn : (fun u : ℝ => auxTermListEval r p (t :: ts) (w, Function.update x i₀ u)) =
          fun u : ℝ => auxSingleTermEval r p t (w, Function.update x i₀ u) +
            auxTermListEval r p ts (w, Function.update x i₀ u) := by
        ext u; rfl
      rw [hfn, stepTermList, auxTermListEval_append]
      exact (hasDerivAt_auxSingleTermEval hr1 p t (hts t (List.mem_cons_self)) i₀ w x).add
        (ih (fun u hu => hts u (List.mem_cons_of_mem _ hu)))

lemma measurable_auxSingleTermEval {r : ℝ} (hr1 : r < 1) (p : ℕ) (t : ℕ × QuadDegList)
    (hval : ∀ j : Fin 4, degListValid (quadGet t.2 j) = true) :
    Measurable (auxSingleTermEval r p t) := by
  unfold auxSingleTermEval
  have hjet : Measurable (fun ω : ℝ × (Fin 4 → ℝ) =>
      outerSmoothedJet r p t.1 ω.1 (∑ j : Fin 4, innerPeriodicWave (ω.2 j))) := by
    have hc := (continuous_outerSmoothedJet hr1 p t.1).measurable
    have harg : Measurable (fun ω : ℝ × (Fin 4 → ℝ) =>
        (ω.1, ∑ j : Fin 4, innerPeriodicWave (ω.2 j))) :=
      measurable_fst.prodMk
        (Finset.measurable_sum Finset.univ fun j _ =>
          (continuous_sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq 0).measurable.comp
            ((measurable_pi_apply j).comp measurable_snd))
    exact hc.comp harg
  refine hjet.mul (Finset.measurable_prod Finset.univ fun j _ => ?_)
  exact (integral_degListProd_sq_le (hval j)).2.2.1.comp
    ((measurable_pi_apply j).comp measurable_snd)

lemma measurable_auxTermListEval {r : ℝ} (hr1 : r < 1) (p : ℕ) (ts : List (ℕ × QuadDegList))
    (hval : ∀ t ∈ ts, ∀ j : Fin 4, degListValid (quadGet t.2 j) = true) :
    Measurable (auxTermListEval r p ts) := by
  induction ts with
  | nil => change Measurable (fun _ => (0 : ℝ)); fun_prop
  | cons t ts ih =>
      have hfn : auxTermListEval r p (t :: ts) =
          fun ω => auxSingleTermEval r p t ω + auxTermListEval r p ts ω := by ext ω; rfl
      rw [hfn]
      exact (measurable_auxSingleTermEval hr1 p t (hval t (List.mem_cons_self))).add
        (ih (fun u hu => hval u (List.mem_cons_of_mem _ hu)))

/-- Uniform supremum bound across all valid single terms `(k ≤ 4, degListValid)` for fixed `r < 1, p`. -/
private lemma exists_uniform_singleTerm_bound {r : ℝ} (hr1 : r < 1) (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℕ × QuadDegList),
      t.1 ≤ 4 → (∀ j : Fin 4, degListValid (quadGet t.2 j) = true) →
      ∀ ω, |auxSingleTermEval r p t ω| ≤ B := by
  rcases exists_bound_outerSmoothedJet hr1 p 0 with ⟨J0, hJ0, hbd0⟩
  rcases exists_bound_outerSmoothedJet hr1 p 1 with ⟨J1, hJ1, hbd1⟩
  rcases exists_bound_outerSmoothedJet hr1 p 2 with ⟨J2, hJ2, hbd2⟩
  rcases exists_bound_outerSmoothedJet hr1 p 3 with ⟨J3, hJ3, hbd3⟩
  rcases exists_bound_outerSmoothedJet hr1 p 4 with ⟨J4, hJ4, hbd4⟩
  let Jmax : ℝ := J0 + J1 + J2 + J3 + J4
  have hJ_nn : 0 ≤ Jmax := by dsimp [Jmax]; positivity
  have hJ_le : ∀ (k : ℕ), k ≤ 4 → ∀ w s, |outerSmoothedJet r p k w s| ≤ Jmax := by
    intro k hk w s
    dsimp [Jmax]
    interval_cases k
    · linarith [hbd0 w s]
    · linarith [hbd1 w s]
    · linarith [hbd2 w s]
    · linarith [hbd3 w s]
    · linarith [hbd4 w s]
  let D1 : ℝ := 1 + innerDerivBound 1 + innerDerivBound 2 + innerDerivBound 3 + innerDerivBound 4
  have hD1_ge : 1 ≤ D1 := by
    dsimp [D1]
    have h1 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 1 0)
    have h2 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 2 0)
    have h3 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 3 0)
    have h4 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 4 0)
    linarith
  have hdl_bd : ∀ (dl : List ℕ), degListValid dl = true → ∀ x, |degListProd dl x| ≤ D1 ^ 4 := by
    have hstep_d : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∀ x, |innerPeriodicWaveDeriv d x| ≤ D1 := by
      intro d hd1 hd4 x
      have h1 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 1 0)
      have h2 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 2 0)
      have h3 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 3 0)
      have h4 := (abs_nonneg _).trans (abs_innerPeriodicWaveDeriv_le 4 0)
      dsimp [D1]
      interval_cases d
      · linarith [abs_innerPeriodicWaveDeriv_le 1 x]
      · linarith [abs_innerPeriodicWaveDeriv_le 2 x]
      · linarith [abs_innerPeriodicWaveDeriv_le 3 x]
      · linarith [abs_innerPeriodicWaveDeriv_le 4 x]
    have hall : (allValidDegLists.all (fun dl =>
        decide (dl.length ≤ 4) && dl.all (fun d => decide (1 ≤ d ∧ d ≤ 4)))) = true := by
      decide +kernel
    rw [List.all_eq_true] at hall
    intro dl hv x
    have hprop := hall dl (List.contains_iff_mem.mp hv)
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hprop
    rcases hprop with ⟨hlen, hmem⟩
    have hgen : ∀ (L : List ℕ), (∀ d ∈ L, 1 ≤ d ∧ d ≤ 4) → |degListProd L x| ≤ D1 ^ L.length := by
      intro L hL
      induction L with
      | nil => simp [degListProd]
      | cons d ds ih =>
          simp only [degListProd, abs_mul, List.length_cons, pow_succ']
          rcases hL d (List.mem_cons_self) with ⟨hd1, hd4⟩
          exact mul_le_mul (hstep_d d hd1 hd4 x)
            (ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))) (abs_nonneg _) (by positivity)
    exact (hgen dl hmem).trans (pow_le_pow_right₀ hD1_ge hlen)
  refine ⟨Jmax * (D1 ^ 4) ^ 4, by positivity, fun t hk hval ω => ?_⟩
  unfold auxSingleTermEval
  rw [abs_mul]
  have habs_p : |∏ j : Fin 4, degListProd (quadGet t.2 j) (ω.2 j)| =
      ∏ j : Fin 4, |degListProd (quadGet t.2 j) (ω.2 j)| := by
    simp only [Fin.prod_univ_four, abs_mul]
  rw [habs_p]
  have hp_le : (∏ j : Fin 4, |degListProd (quadGet t.2 j) (ω.2 j)|) ≤ (D1 ^ 4) ^ 4 := by
    rw [Fin.prod_univ_four]
    have h0 := hdl_bd _ (hval 0) (ω.2 0)
    have h1 := hdl_bd _ (hval 1) (ω.2 1)
    have h2 := hdl_bd _ (hval 2) (ω.2 2)
    have h3 := hdl_bd _ (hval 3) (ω.2 3)
    have hm01 := mul_le_mul h0 h1 (abs_nonneg _) (by positivity)
    have hm012 := mul_le_mul hm01 h2 (abs_nonneg _) (by positivity)
    have hm0123 := mul_le_mul hm012 h3 (abs_nonneg _) (by positivity)
    have hpow4 : ∀ E : ℝ, E * E * E * E = E ^ 4 := fun E => by ring
    exact hm0123.trans (le_of_eq (hpow4 (D1 ^ 4)))
  exact mul_le_mul (hJ_le t.1 hk _ _) hp_le (Finset.prod_nonneg fun _ _ => abs_nonneg _) hJ_nn

private lemma abs_auxTermListEval_le_of_single {r B : ℝ} (_hB : 0 ≤ B) {p : ℕ}
    (ts : List (ℕ × QuadDegList))
    (hpt : ∀ t ∈ ts, ∀ ω, |auxSingleTermEval r p t ω| ≤ B) (ω : ℝ × (Fin 4 → ℝ)) :
    |auxTermListEval r p ts ω| ≤ (ts.length : ℝ) * B := by
  induction ts with
  | nil => simp [auxTermListEval]
  | cons t ts ih =>
      simp only [auxTermListEval_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hpt t (List.mem_cons_self) ω
      have h2 := ih (fun u hu => hpt u (List.mem_cons_of_mem _ hu))
      have htri := abs_add_le (auxSingleTermEval r p t ω) (auxTermListEval r p ts ω)
      linarith

/-- Single-monomial `L²` energy integer cap (scaled by `tailScale = 2^30`). -/
def singleTermCapS (rn p : ℕ) (t : ℕ × QuadDegList) : ℕ :=
  let px := tailMulHi
    (tailMulHi (degListSqrtCapS t.2.1) (degListSqrtCapS t.2.2.1))
    (tailMulHi (degListSqrtCapS t.2.2.2.1) (degListSqrtCapS t.2.2.2.2))
  tailMulHi (outerPsiCapS rn p t.1) px

lemma integral_auxSingleTermEval_sq_le {rn : ℕ} (hrn : rn = 164 ∨ rn = 174)
    {p : ℕ} {t : ℕ × QuadDegList} (hpk : p + t.1 ≤ 4)
    (hval : ∀ j : Fin 4, degListValid (quadGet t.2 j) = true) :
    (∫ ω, (auxSingleTermEval ((rn : ℝ) / 200) p t ω) ^ 2 ∂(multiStreamStdGaussian 4)) ≤
      ((singleTermCapS rn p t : ℝ) / (tailScale : ℝ)) ^ 2 := by
  let r : ℝ := (rn : ℝ) / 200
  have hr1 : r < 1 := by dsimp only [r]; rcases hrn with rfl | rfl <;> norm_num
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  rcases exists_uniform_singleTerm_bound hr1 p with ⟨B, hB, hbd_all⟩
  have hbd : ∀ ω, |(auxSingleTermEval r p t ω) ^ 2| ≤ B ^ 2 := fun ω => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd_all t (by omega) hval ω) 2
  have hmeas : Measurable (fun ω => (auxSingleTermEval r p t ω) ^ 2) :=
    (measurable_auxSingleTermEval hr1 p t hval).pow_const 2
  have hint : Integrable (fun ω => (auxSingleTermEval r p t ω) ^ 2) (multiStreamStdGaussian 4) :=
    Integrable.of_bound hmeas.aestronglyMeasurable (B ^ 2)
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbd ω)
  unfold multiStreamStdGaussian at hint ⊢
  rw [MeasureTheory.integral_prod_symm _ hint]
  have hinner : ∀ x : Fin 4 → ℝ,
      (∫ w : ℝ, (auxSingleTermEval r p t (w, x)) ^ 2 ∂(gaussianReal 0 1)) ≤
        (((outerPsiCapS rn p t.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
          ∏ j : Fin 4, (degListProd (quadGet t.2 j) (x j)) ^ 2 := by
    intro x
    have hrew : (fun w : ℝ => (auxSingleTermEval r p t (w, x)) ^ 2) =
        fun w : ℝ =>
          (outerSmoothedJet r p t.1 w (∑ j : Fin 4, innerPeriodicWave (x j))) ^ 2 *
            (∏ j : Fin 4, (degListProd (quadGet t.2 j) (x j)) ^ 2) := by
      ext w; unfold auxSingleTermEval; rw [mul_pow, Finset.prod_pow]
    rw [hrew, integral_mul_const, mul_comm]
    have hjet := integral_outerSmoothedJet_sq_le hrn hpk (∑ j : Fin 4, innerPeriodicWave (x j))
    dsimp only [r]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hjet (Finset.prod_nonneg fun _ _ => sq_nonneg _)
  have hint_rhs : Integrable
      (fun x : Fin 4 → ℝ =>
        (((outerPsiCapS rn p t.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
          ∏ j : Fin 4, (degListProd (quadGet t.2 j) (x j)) ^ 2)
      (Measure.pi fun _ : Fin 4 => gaussianReal 0 1) := by
    have hprod_int : Integrable
        (fun x : Fin 4 → ℝ => ∏ j : Fin 4, (degListProd (quadGet t.2 j) (x j)) ^ 2)
        (Measure.pi fun _ : Fin 4 => gaussianReal 0 1) :=
      Integrable.fintype_prod (f := fun j (u : ℝ) => (degListProd (quadGet t.2 j) u) ^ 2) fun j => by
        rcases (integral_degListProd_sq_le (hval j)).2.2 with ⟨hmj, Mj, hMj, hbdj⟩
        exact Integrable.of_bound (hmj.pow_const 2).aestronglyMeasurable (Mj ^ 2)
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbdj u) 2)
    exact hprod_int.const_mul _
  have hle1 :
      (∫ x : Fin 4 → ℝ, (∫ w : ℝ, (auxSingleTermEval r p t (w, x)) ^ 2 ∂(gaussianReal 0 1))
        ∂(Measure.pi fun _ : Fin 4 => gaussianReal 0 1)) ≤
      ∫ x : Fin 4 → ℝ,
        ((((outerPsiCapS rn p t.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
          ∏ j : Fin 4, (degListProd (quadGet t.2 j) (x j)) ^ 2)
        ∂(Measure.pi fun _ : Fin 4 => gaussianReal 0 1) :=
    integral_mono hint.integral_prod_right hint_rhs hinner
  refine hle1.trans ?_
  rw [integral_const_mul,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun j (u : ℝ) => (degListProd (quadGet t.2 j) u) ^ 2)]
  have hj0 := (integral_degListProd_sq_le (hval 0)).1
  have hj1 := (integral_degListProd_sq_le (hval 1)).1
  have hj2 := (integral_degListProd_sq_le (hval 2)).1
  have hj3 := (integral_degListProd_sq_le (hval 3)).1
  simp only [Fin.prod_univ_four, quadGet] at hj0 hj1 hj2 hj3 ⊢
  have hp01 : ((degListSqrtCapS t.2.1 : ℝ) / (tailScale : ℝ)) *
      ((degListSqrtCapS t.2.2.1 : ℝ) / (tailScale : ℝ)) ≤
      (tailMulHi (degListSqrtCapS t.2.1) (degListSqrtCapS t.2.2.1) : ℝ) / (tailScale : ℝ) :=
    tailMulHi_sound (by positivity) (by positivity) le_rfl le_rfl
  have hp23 : ((degListSqrtCapS t.2.2.2.1 : ℝ) / (tailScale : ℝ)) *
      ((degListSqrtCapS t.2.2.2.2 : ℝ) / (tailScale : ℝ)) ≤
      (tailMulHi (degListSqrtCapS t.2.2.2.1) (degListSqrtCapS t.2.2.2.2) : ℝ) / (tailScale : ℝ) :=
    tailMulHi_sound (by positivity) (by positivity) le_rfl le_rfl
  let px := tailMulHi
    (tailMulHi (degListSqrtCapS t.2.1) (degListSqrtCapS t.2.2.1))
    (tailMulHi (degListSqrtCapS t.2.2.2.1) (degListSqrtCapS t.2.2.2.2))
  have hpx : (((degListSqrtCapS t.2.1 : ℝ) / (tailScale : ℝ)) *
      ((degListSqrtCapS t.2.2.1 : ℝ) / (tailScale : ℝ))) *
      (((degListSqrtCapS t.2.2.2.1 : ℝ) / (tailScale : ℝ)) *
        ((degListSqrtCapS t.2.2.2.2 : ℝ) / (tailScale : ℝ))) ≤
      (px : ℝ) / (tailScale : ℝ) :=
    tailMulHi_sound (by positivity) (by positivity) hp01 hp23
  have hprod_le :
      (∫ u : ℝ, (degListProd t.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
      (∫ u : ℝ, (degListProd t.2.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
      (∫ u : ℝ, (degListProd t.2.2.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
      (∫ u : ℝ, (degListProd t.2.2.2.2 u) ^ 2 ∂(gaussianReal 0 1)) ≤
      ((px : ℝ) / (tailScale : ℝ)) ^ 2 := by
    have hnn : ∀ l : List ℕ, 0 ≤ ∫ u : ℝ, (degListProd l u) ^ 2 ∂(gaussianReal 0 1) :=
      fun _ => integral_nonneg fun _ => sq_nonneg _
    have h4 :
        (∫ u : ℝ, (degListProd t.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
        (∫ u : ℝ, (degListProd t.2.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
        (∫ u : ℝ, (degListProd t.2.2.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
        (∫ u : ℝ, (degListProd t.2.2.2.2 u) ^ 2 ∂(gaussianReal 0 1)) ≤
        (((degListSqrtCapS t.2.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
        (((degListSqrtCapS t.2.2.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
        (((degListSqrtCapS t.2.2.2.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
        (((degListSqrtCapS t.2.2.2.2 : ℝ) / (tailScale : ℝ)) ^ 2) := by
      refine mul_le_mul (mul_le_mul (mul_le_mul hj0 hj1 (hnn _) (by positivity))
        hj2 (hnn _) (by positivity)) hj3 (hnn _) (by positivity)
    refine h4.trans ?_
    have halg :
        (((degListSqrtCapS t.2.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
        (((degListSqrtCapS t.2.2.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
        (((degListSqrtCapS t.2.2.2.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
        (((degListSqrtCapS t.2.2.2.2 : ℝ) / (tailScale : ℝ)) ^ 2) =
        ((((degListSqrtCapS t.2.1 : ℝ) / (tailScale : ℝ)) *
          ((degListSqrtCapS t.2.2.1 : ℝ) / (tailScale : ℝ))) *
          (((degListSqrtCapS t.2.2.2.1 : ℝ) / (tailScale : ℝ)) *
            ((degListSqrtCapS t.2.2.2.2 : ℝ) / (tailScale : ℝ)))) ^ 2 := by ring
    rw [halg]
    exact pow_le_pow_left₀ (by positivity) hpx 2
  have hfin : ((outerPsiCapS rn p t.1 : ℝ) / (tailScale : ℝ)) * ((px : ℝ) / (tailScale : ℝ)) ≤
      (singleTermCapS rn p t : ℝ) / (tailScale : ℝ) :=
    tailMulHi_sound (by positivity) (by positivity) le_rfl le_rfl
  calc
    (((outerPsiCapS rn p t.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
        ((∫ u : ℝ, (degListProd t.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
        (∫ u : ℝ, (degListProd t.2.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
        (∫ u : ℝ, (degListProd t.2.2.2.1 u) ^ 2 ∂(gaussianReal 0 1)) *
        (∫ u : ℝ, (degListProd t.2.2.2.2 u) ^ 2 ∂(gaussianReal 0 1)))
        ≤ (((outerPsiCapS rn p t.1 : ℝ) / (tailScale : ℝ)) ^ 2) *
            (((px : ℝ) / (tailScale : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = (((outerPsiCapS rn p t.1 : ℝ) / (tailScale : ℝ)) * ((px : ℝ) / (tailScale : ℝ))) ^ 2 := by
          ring
    _ ≤ ((singleTermCapS rn p t : ℝ) / (tailScale : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hfin 2

lemma integral_auxTermListEval_sq_le {rn : ℕ} (hrn : rn = 164 ∨ rn = 174)
    {p : ℕ} (ts : List (ℕ × QuadDegList))
    (hpk : ∀ t ∈ ts, p + t.1 ≤ 4)
    (hval : ∀ t ∈ ts, ∀ j : Fin 4, degListValid (quadGet t.2 j) = true) :
    (∫ ω, (auxTermListEval ((rn : ℝ) / 200) p ts ω) ^ 2 ∂(multiStreamStdGaussian 4)) ≤
      (((ts.map (singleTermCapS rn p)).sum : ℝ) / (tailScale : ℝ)) ^ 2 := by
  let r : ℝ := (rn : ℝ) / 200
  have hr1 : r < 1 := by dsimp only [r]; rcases hrn with rfl | rfl <;> norm_num
  rcases exists_uniform_singleTerm_bound hr1 p with ⟨B, hB, hbd_all⟩
  induction ts with
  | nil =>
      simp [auxTermListEval]
  | cons t ts ih =>
      have ht_mem : t ∈ t :: ts := List.mem_cons_self
      have hts_pk : ∀ u ∈ ts, p + u.1 ≤ 4 := fun u hu => hpk u (List.mem_cons_of_mem _ hu)
      have hts_val : ∀ u ∈ ts, ∀ j : Fin 4, degListValid (quadGet u.2 j) = true :=
        fun u hu => hval u (List.mem_cons_of_mem _ hu)
      let g : Fin 2 → (ℝ × (Fin 4 → ℝ)) → ℝ := ![
        auxSingleTermEval r p t,
        auxTermListEval r p ts]
      let b : Fin 2 → ℝ := ![
        (singleTermCapS rn p t : ℝ) / (tailScale : ℝ),
        ((ts.map (singleTermCapS rn p)).sum : ℝ) / (tailScale : ℝ)]
      let Mtot : ℝ := (ts.length + 1 : ℝ) * B + 1
      have hmink := integral_sum_sq_le_sq_sum_nonneg
        (μ := multiStreamStdGaussian 4) g b (M := Mtot)
        (fun i => by
          fin_cases i <;> dsimp [g]
          · exact measurable_auxSingleTermEval hr1 p t (hval t ht_mem)
          · exact measurable_auxTermListEval hr1 p ts hts_val)
        (fun i ω => by
          fin_cases i <;> dsimp [g, Mtot]
          · have h1 := hbd_all t (by have := hpk t ht_mem; omega) (hval t ht_mem) ω
            have h2 : 0 ≤ (ts.length : ℝ) * B := by positivity
            linarith
          · have h1 := abs_auxTermListEval_le_of_single hB ts
              (fun u hu => hbd_all u (by have := hts_pk u hu; omega) (hts_val u hu)) ω
            linarith)
        (fun i => by fin_cases i <;> dsimp [b] <;> positivity)
        (fun i => by
          fin_cases i <;> dsimp [g, b]
          · exact integral_auxSingleTermEval_sq_le hrn (hpk t ht_mem) (hval t ht_mem)
          · exact ih hts_pk hts_val)
      have hfn : (fun ω => (auxTermListEval ((rn : ℝ) / 200) p (t :: ts) ω) ^ 2) =
          fun ω => (∑ i : Fin 2, g i ω) ^ 2 := by
        ext ω; simp [Fin.sum_univ_two, g, r, auxTermListEval_cons]
      have hbsum : (∑ i : Fin 2, b i) =
          (((t :: ts).map (singleTermCapS rn p)).sum : ℝ) / (tailScale : ℝ) := by
        simp [Fin.sum_univ_two, b, add_div]
      rw [hfn]; refine hmink.trans (le_of_eq ?_); rw [hbsum]

/-- First-order recursive `ℕ` accumulator over all `4^s` auxiliary tuples `ι : Fin s → Fin 4`. -/
def auxTupleCapSumS (rn p : ℕ) : ℕ → List (ℕ × QuadDegList) → ℕ
  | 0, ts =>
      let sb := (ts.map (singleTermCapS rn p)).sum
      tailMulHi sb sb
  | s + 1, ts =>
      auxTupleCapSumS rn p s (stepTermList 0 ts) +
      auxTupleCapSumS rn p s (stepTermList 1 ts) +
      auxTupleCapSumS rn p s (stepTermList 2 ts) +
      auxTupleCapSumS rn p s (stepTermList 3 ts)

lemma sum_auxTermsChain_energy_le {rn : ℕ} (hrn : rn = 164 ∨ rn = 174)
    {p m s : ℕ} (hms : p + m + s ≤ 4) (ts : List (ℕ × QuadDegList))
    (hvt : ∀ t ∈ ts, validQuadTerm m t) :
    (∑ ι : Fin s → Fin 4,
      ∫ ω, (auxTermListEval ((rn : ℝ) / 200) p (auxTermsChain ι ts) ω) ^ 2
        ∂(multiStreamStdGaussian 4)) ≤
      (auxTupleCapSumS rn p s ts : ℝ) / (tailScale : ℝ) := by
  induction s generalizing m ts with
  | zero =>
      rw [Fintype.sum_subsingleton _ Fin.elim0]
      unfold auxTermsChain auxTupleCapSumS
      dsimp only []
      have hpm : p + m ≤ 4 := by omega
      have h1 := integral_auxTermListEval_sq_le hrn ts
        (fun t ht => (Nat.add_le_add_left (hvt t ht).1 p).trans hpm)
        (fun t ht => (hvt t ht).2.2)
      refine h1.trans ?_
      rw [sq]
      exact tailMulHi_sound (by positivity) (by positivity) le_rfl le_rfl
  | succ s ih =>
      have hsplit :
          (∑ ι : Fin (s + 1) → Fin 4,
            ∫ ω, (auxTermListEval ((rn : ℝ) / 200) p (auxTermsChain ι ts) ω) ^ 2
              ∂(multiStreamStdGaussian 4)) =
          ∑ i₀ : Fin 4, ∑ ι' : Fin s → Fin 4,
            ∫ ω, (auxTermListEval ((rn : ℝ) / 200) p
              (auxTermsChain ι' (stepTermList i₀ ts)) ω) ^ 2
              ∂(multiStreamStdGaussian 4) := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s + 1) => Fin 4))]
        rw [Fintype.sum_prod_type]
        rfl
      rw [hsplit, Fin.sum_univ_four]
      unfold auxTupleCapSumS
      have hm3 : m ≤ 3 := by omega
      have h0 := ih (m := m + 1) (by omega) (stepTermList 0 ts) (stepTermList_valid hm3 hvt 0)
      have h1 := ih (m := m + 1) (by omega) (stepTermList 1 ts) (stepTermList_valid hm3 hvt 1)
      have h2 := ih (m := m + 1) (by omega) (stepTermList 2 ts) (stepTermList_valid hm3 hvt 2)
      have h3 := ih (m := m + 1) (by omega) (stepTermList 3 ts) (stepTermList_valid hm3 hvt 3)
      push_cast; rw [add_div, add_div, add_div]
      linarith

lemma hasPrimaryDerivChain_outerJet {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1) (p : ℕ) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ {M : ℝ}, M₀ ≤ M →
      HasPrimaryDerivChain M p (smoothedShiftedSign doublyPeriodicShift r₀)
        (fun ω : ℝ × (Fin 4 → ℝ) =>
          (√r₀) ^ p * auxTermListEval r₀ p initQuadTerms ω) := by
  let g : ℕ → ℝ × (Fin 4 → ℝ) → ℝ := fun q ω =>
    (√r₀) ^ q * smoothedSign1DDeriv q r₀ (√r₀ * ω.1 + doublyPeriodicShift ω.2)
  have hmeas_g : ∀ q : ℕ, Measurable (g q) := fun q =>
    measurable_const.mul
      ((continuous_smoothedSign1DDeriv hr₀_lt q).measurable.comp
        ((measurable_fst.const_mul (√r₀)).add
          (measurable_doublyPeriodicShift.comp measurable_snd)))
  have hex_M : ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ q ≤ n, ∀ ω, |g q ω| ≤ B := by
    intro n
    induction n with
    | zero =>
        rcases exists_bound_smoothedSign1DDeriv hr₀_lt 0 with ⟨B0, hB0, h0⟩
        refine ⟨B0, hB0, fun q hq ω => ?_⟩
        have hq0 : q = 0 := by omega
        subst hq0; dsimp [g]; rw [pow_zero, one_mul]; exact h0 _
    | succ n ih =>
        rcases ih with ⟨Bn, hBn, hbdn⟩
        rcases exists_bound_smoothedSign1DDeriv hr₀_lt (n + 1) with ⟨Bs, hBs, hbds⟩
        let B1 := Bn + (√r₀) ^ (n + 1) * Bs
        refine ⟨B1, by dsimp [B1]; positivity, fun q hq ω => ?_⟩
        by_cases hlt : q ≤ n
        · exact (hbdn q hlt ω).trans (le_add_of_nonneg_right (by positivity))
        · have hqe : q = n + 1 := by omega
          subst hqe
          dsimp [g, B1]
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√r₀) ^ (n + 1))]
          have := mul_le_mul_of_nonneg_left (hbds (√r₀ * ω.1 + doublyPeriodicShift ω.2))
            (by positivity : 0 ≤ (√r₀) ^ (n + 1))
          linarith
  rcases hex_M p with ⟨M₀, hM₀, hbd₀⟩
  refine ⟨M₀, hM₀, fun {M} hM => ?_⟩
  have hchain : ∀ (k : ℕ) (hk : k ≤ p),
      HasPrimaryDerivChain M k (g (p - k)) (g p) := by
    intro k hk
    induction k with
    | zero =>
        simp only [Nat.sub_zero]
        exact HasPrimaryDerivChain.zero (hmeas_g p)
          (fun ω => (hbd₀ p le_rfl ω).trans hM)
    | succ k ih =>
        have hsub : p - k = (p - (k + 1)) + 1 := by omega
        refine HasPrimaryDerivChain.succ
          (hmeas_g (p - (k + 1)))
          (fun ω => (hbd₀ _ (by omega) ω).trans hM)
          (hmeas_g (p - k))
          (fun ω => (hbd₀ _ (by omega) ω).trans hM)
          (fun w x => ?_)
          (ih (by omega))
        dsimp [g]
        rw [hsub]
        have hd1 := hasDerivAt_smoothedSign1DDeriv hr₀_lt (p - (k + 1))
          (√r₀ * w + doublyPeriodicShift x)
        have hd2 : HasDerivAt (fun t : ℝ => √r₀ * t + doublyPeriodicShift x) (√r₀) w := by
          simpa using ((hasDerivAt_id w).const_mul (√r₀)).add_const (doublyPeriodicShift x)
        have hcomp := (HasDerivAt.comp w hd1 hd2).const_mul ((√r₀) ^ (p - (k + 1)))
        convert hcomp using 1
        · rfl
        · rw [pow_succ]; ring
  have h0 : g (p - p) = smoothedShiftedSign doublyPeriodicShift r₀ := by
    ext ω; simp [g, smoothedShiftedSign]; rfl
  have hp_end : g p = fun ω : ℝ × (Fin 4 → ℝ) =>
      (√r₀) ^ p * auxTermListEval r₀ p initQuadTerms ω := by
    ext ω
    simp only [g, doublyPeriodicShift, initQuadTerms, auxTermListEval, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, auxSingleTermEval, outerSmoothedJet,
      Fin.prod_univ_four]
    change (√r₀) ^ p * smoothedSign1DDeriv p r₀ (√r₀ * ω.1 + outerPeriodicShift (∑ i : Fin 4, innerPeriodicWave (ω.2 i))) =
      (√r₀) ^ p * (smoothedSign1DDeriv p r₀ (√r₀ * ω.1 + outerPeriodicShift (∑ i : Fin 4, innerPeriodicWave (ω.2 i))) *
        (1 * 1 * 1 * 1))
    ring
  have hres := hchain p le_rfl
  rw [h0, hp_end] at hres
  exact hres

lemma hasAuxDerivChain_outerJet {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (p : ℕ) {s : ℕ} (hs : s ≤ 4) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ {M : ℝ}, M₁ ≤ M → ∀ ι : Fin s → Fin 4,
      HasAuxDerivChain M
        (fun ω : ℝ × (Fin 4 → ℝ) => (√r₀) ^ p * auxTermListEval r₀ p initQuadTerms ω)
        ι
        (fun ω : ℝ × (Fin 4 → ℝ) =>
          (√r₀) ^ p * auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) := by
  rcases exists_uniform_singleTerm_bound hr₀_lt p with ⟨B, hB, hbd_single⟩
  let M₁ : ℝ := (√r₀) ^ p * (625 * B)
  have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; positivity
  refine ⟨M₁, hM₁_nn, fun {M} hM => ?_⟩
  have hgen : ∀ (q m : ℕ) (hqm : m + q ≤ 4) (ts : List (ℕ × QuadDegList))
      (hvt : ∀ t ∈ ts, validQuadTerm m t)
      (hlen : ts.length ≤ 5 ^ m)
      (ι : Fin q → Fin 4),
      HasAuxDerivChain M
        (fun ω => (√r₀) ^ p * auxTermListEval r₀ p ts ω)
        ι
        (fun ω => (√r₀) ^ p * auxTermListEval r₀ p (auxTermsChain ι ts) ω) := by
    intro q
    induction q with
    | zero =>
        intro m hqm ts hvt hlen ι
        have hι : ι = Fin.elim0 := Subsingleton.elim ι Fin.elim0
        subst hι
        unfold auxTermsChain
        refine HasAuxDerivChain.nil
          (measurable_const.mul (measurable_auxTermListEval hr₀_lt p ts (fun t ht => (hvt t ht).2.2)))
          (fun ω => ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√r₀) ^ p)]
        have h1 := abs_auxTermListEval_le_of_single hB ts
          (fun t ht => hbd_single t (by have := (hvt t ht).1; omega) (hvt t ht).2.2) ω
        have hl625 : (ts.length : ℝ) ≤ 625 := by
          have : ts.length ≤ 625 := hlen.trans (by
            have hm4 : m ≤ 4 := by omega
            interval_cases m <;> decide)
          exact Nat.cast_le.mpr this
        have h2 : (√r₀) ^ p * |auxTermListEval r₀ p ts ω| ≤ M₁ := by
          dsimp [M₁]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact h1.trans (mul_le_mul_of_nonneg_right hl625 hB)
        exact h2.trans hM
    | succ q ih =>
        intro m hqm ts hvt hlen ι
        have hm3 : m ≤ 3 := by omega
        let i₀ := ι 0
        let ι' := Fin.tail ι
        let ts₁ := stepTermList i₀ ts
        have hvt₁ : ∀ t ∈ ts₁, validQuadTerm (m + 1) t := stepTermList_valid hm3 hvt i₀
        have hlen₁ : ts₁.length ≤ 5 ^ (m + 1) := by
          have hstep := stepTermList_length_le hm3 hvt i₀
          rw [pow_succ']
          exact hstep.trans (Nat.mul_le_mul_left 5 hlen)
        have hbd_ts : ∀ ω, |(√r₀) ^ p * auxTermListEval r₀ p ts ω| ≤ M := by
          intro ω
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√r₀) ^ p)]
          have h1 := abs_auxTermListEval_le_of_single hB ts
            (fun t ht => hbd_single t (by have := (hvt t ht).1; omega) (hvt t ht).2.2) ω
          have hl625 : (ts.length : ℝ) ≤ 625 := by
            have : ts.length ≤ 625 := hlen.trans (by interval_cases m <;> decide)
            exact Nat.cast_le.mpr this
          exact ((mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hl625 hB))
            (by positivity)).trans hM)
        have hbd_ts₁ : ∀ ω, |(√r₀) ^ p * auxTermListEval r₀ p ts₁ ω| ≤ M := by
          intro ω
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (√r₀) ^ p)]
          have h1 := abs_auxTermListEval_le_of_single hB ts₁
            (fun t ht => hbd_single t (by have := (hvt₁ t ht).1; omega) (hvt₁ t ht).2.2) ω
          have hl625 : (ts₁.length : ℝ) ≤ 625 := by
            have : ts₁.length ≤ 625 := hlen₁.trans (by interval_cases m <;> decide)
            exact Nat.cast_le.mpr this
          exact ((mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hl625 hB))
            (by positivity)).trans hM)
        have hcons := HasAuxDerivChain.cons i₀ ι'
          (measurable_const.mul (measurable_auxTermListEval hr₀_lt p ts (fun t ht => (hvt t ht).2.2)))
          hbd_ts
          (measurable_const.mul (measurable_auxTermListEval hr₀_lt p ts₁ (fun t ht => (hvt₁ t ht).2.2)))
          hbd_ts₁
          (fun w x => (hasDerivAt_auxTermListEval hr₀_lt p ts
            (fun t ht => (hvt t ht).1.trans hm3) i₀ w x).const_mul ((√r₀) ^ p))
          (ih (m + 1) (by omega) ts₁ hvt₁ hlen₁ ι')
        have hι_eq : Fin.cons i₀ ι' = ι := Fin.cons_self_tail ι
        rw [hι_eq] at hcons
        exact hcons
  intro ι
  refine hgen s 0 (by omega) initQuadTerms ?_ (by simp [initQuadTerms]) ι
  intro t ht
  simp only [initQuadTerms, List.mem_singleton] at ht
  subst ht
  refine ⟨le_rfl, rfl, fun j => ?_⟩
  fin_cases j <;> decide

def mehlerPartialInnerCapS (rn p s : ℕ) : ℕ :=
  tailMulHi piDivTwoHiS (auxTupleCapSumS rn p s initQuadTerms)

theorem norm_complexMehlerPartial_doublyPeriodic_le
    {rn : ℕ} (hrn : rn = 164 ∨ rn = 174)
    {p s : ℕ} (hps : p + s ≤ 4)
    {a b : ℂ} (ha : ‖a‖ ≤ (rn : ℝ) / 200) (hb : ‖b‖ ≤ 1) :
    ‖complexMehlerPartial doublyPeriodicShift p s a b‖ ≤
      (mehlerPartialInnerCapS rn p s : ℝ) / (tailScale : ℝ) := by
  let r₀ : ℝ := (rn : ℝ) / 200
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; rcases hrn with rfl | rfl <;> norm_num
  have hr₀_lt : r₀ < 1 := by dsimp only [r₀]; rcases hrn with rfl | rfl <;> norm_num
  rcases hasPrimaryDerivChain_outerJet hr₀_pos hr₀_lt p with ⟨M₀, hM₀, hpChain⟩
  rcases hasAuxDerivChain_outerJet hr₀_pos hr₀_lt p (s := s) (by omega) with ⟨M₁, hM₁, hsChain⟩
  let M : ℝ := max M₀ M₁
  have hsob := norm_complexMehlerPartial_le_smoothedSobolev
    measurable_doublyPeriodicShift p s hr₀_pos hr₀_lt
    (hpChain (le_max_left M₀ M₁))
    (hsChain (le_max_right M₀ M₁))
    ha hb
  have hcancel :
      (π / 2) * (r₀⁻¹ ^ p) *
        (∑ ι : Fin s → Fin 4,
          ∫ ω, ((√r₀) ^ p * auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
            ∂(multiStreamStdGaussian 4)) =
      (π / 2) *
        (∑ ι : Fin s → Fin 4,
          ∫ ω, (auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
            ∂(multiStreamStdGaussian 4)) := by
    have hpt : ∀ ι : Fin s → Fin 4,
        (∫ ω, ((√r₀) ^ p * auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
          ∂(multiStreamStdGaussian 4)) =
        r₀ ^ p *
          (∫ ω, (auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
            ∂(multiStreamStdGaussian 4)) := by
      intro ι
      have hrew : (fun ω => ((√r₀) ^ p * auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2) =
          fun ω => r₀ ^ p * (auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2 := by
        ext ω
        rw [mul_pow, ← pow_mul, mul_comm p 2, pow_mul, Real.sq_sqrt (le_of_lt hr₀_pos)]
      rw [hrew, integral_const_mul]
    simp_rw [hpt, ← Finset.mul_sum]
    have hrinv : (r₀⁻¹ ^ p) * (r₀ ^ p) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hr₀_pos), one_pow]
    calc
      (π / 2) * (r₀⁻¹ ^ p) * (r₀ ^ p * ∑ ι : Fin s → Fin 4,
          ∫ ω, (auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
            ∂(multiStreamStdGaussian 4))
          = (π / 2) * ((r₀⁻¹ ^ p) * (r₀ ^ p)) * ∑ ι : Fin s → Fin 4,
              ∫ ω, (auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
                ∂(multiStreamStdGaussian 4) := by ring
      _ = (π / 2) * ∑ ι : Fin s → Fin 4,
            ∫ ω, (auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
              ∂(multiStreamStdGaussian 4) := by rw [hrinv, mul_one]
  rw [hcancel] at hsob
  refine hsob.trans ?_
  have hsum := sum_auxTermsChain_energy_le hrn (m := 0) (by omega) initQuadTerms (by
    intro t ht; simp only [initQuadTerms, List.mem_singleton] at ht; subst ht
    refine ⟨le_rfl, rfl, fun j => ?_⟩; fin_cases j <;> decide)
  have hnn_sum : 0 ≤ ∑ ι : Fin s → Fin 4,
      ∫ ω, (auxTermListEval r₀ p (auxTermsChain ι initQuadTerms) ω) ^ 2
        ∂(multiStreamStdGaussian 4) :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  exact tailMulHi_sound (by positivity) hnn_sum pi_div_two_le_S hsum

lemma eulerPolyDerivBound_peng_le_S :
    eulerPolyDerivBound pengPreprocessorPoly 1 ≤ (eulerA1S : ℝ) / (tailScale : ℝ) ∧
    eulerPolyDerivBound pengPreprocessorPoly 2 ≤ (eulerA2S : ℝ) / (tailScale : ℝ) ∧
    eulerPolyDerivBound pengPreprocessorPoly 3 ≤ (eulerA3S : ℝ) / (tailScale : ℝ) ∧
    eulerPolyDerivBound pengPreprocessorPoly 4 ≤ (eulerA4S : ℝ) / (tailScale : ℝ) := by
  rcases eulerPolyDerivBound_peng_le with ⟨h1, h2, h3, h4⟩
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_, h4.trans ?_⟩
  · unfold eulerA1S tailScale; norm_num
  · unfold eulerA2S tailScale; norm_num
  · unfold eulerA3S tailScale; norm_num
  · unfold eulerA4S tailScale; norm_num

lemma fdb4Nat_sound
    {m10 m01 m20 m11 m02 m30 m21 m12 m03 m40 m31 m22 m13 m04 : ℕ}
    {M : ℕ → ℕ → ℝ}
    (h10 : M 1 0 ≤ (m10 : ℝ) / (tailScale : ℝ))
    (h01 : M 0 1 ≤ (m01 : ℝ) / (tailScale : ℝ))
    (h20 : M 2 0 ≤ (m20 : ℝ) / (tailScale : ℝ))
    (h11 : M 1 1 ≤ (m11 : ℝ) / (tailScale : ℝ))
    (h02 : M 0 2 ≤ (m02 : ℝ) / (tailScale : ℝ))
    (h30 : M 3 0 ≤ (m30 : ℝ) / (tailScale : ℝ))
    (h21 : M 2 1 ≤ (m21 : ℝ) / (tailScale : ℝ))
    (h12 : M 1 2 ≤ (m12 : ℝ) / (tailScale : ℝ))
    (h03 : M 0 3 ≤ (m03 : ℝ) / (tailScale : ℝ))
    (h40 : M 4 0 ≤ (m40 : ℝ) / (tailScale : ℝ))
    (h31 : M 3 1 ≤ (m31 : ℝ) / (tailScale : ℝ))
    (h22 : M 2 2 ≤ (m22 : ℝ) / (tailScale : ℝ))
    (h13 : M 1 3 ≤ (m13 : ℝ) / (tailScale : ℝ))
    (h04 : M 0 4 ≤ (m04 : ℝ) / (tailScale : ℝ))
    (hnn : ∀ p s, 1 ≤ p + s → p + s ≤ 4 → 0 ≤ M p s) :
    mehlerFourthDerivMajorant
      (eulerPolyDerivBound pengPreprocessorPoly 1)
      (eulerPolyDerivBound pengPreprocessorPoly 2)
      (eulerPolyDerivBound pengPreprocessorPoly 3)
      (eulerPolyDerivBound pengPreprocessorPoly 4) M ≤
      (fdb4Nat m10 m01 m20 m11 m02 m30 m21 m12 m03 m40 m31 m22 m13 m04 : ℝ) /
        (tailScale : ℝ) := by
  rcases eulerPolyDerivBound_peng_le_S with ⟨ha1, ha2, ha3, ha4⟩
  have ha1_nn := eulerPolyDerivBound_nonneg pengPreprocessorPoly 1
  have ha2_nn := eulerPolyDerivBound_nonneg pengPreprocessorPoly 2
  have ha3_nn := eulerPolyDerivBound_nonneg pengPreprocessorPoly 3
  have ha4_nn := eulerPolyDerivBound_nonneg pengPreprocessorPoly 4
  let A1 := eulerPolyDerivBound pengPreprocessorPoly 1
  let A2 := eulerPolyDerivBound pengPreprocessorPoly 2
  let A3 := eulerPolyDerivBound pengPreprocessorPoly 3
  let A4 := eulerPolyDerivBound pengPreprocessorPoly 4
  let c20 := 4 * tailMulHi eulerA1S eulerA3S + 3 * tailMulHi eulerA2S eulerA2S
  let c11 := 4 * eulerA3S + 6 * eulerA2S + 4 * eulerA1S
  let a1_2 := tailMulHi eulerA1S eulerA1S
  let a1_3 := tailMulHi a1_2 eulerA1S
  let a1_4 := tailMulHi a1_2 a1_2
  let c30 := 6 * tailMulHi a1_2 eulerA2S
  let c21 := 12 * tailMulHi eulerA1S eulerA2S + 6 * a1_2
  let c12 := 6 * eulerA2S + 12 * eulerA1S
  have ha1_2 : A1 ^ 2 ≤ (a1_2 : ℝ) / (tailScale : ℝ) := by
    rw [sq]; exact tailMulHi_sound ha1_nn ha1_nn ha1 ha1
  have ha1_3 : A1 ^ 3 ≤ (a1_3 : ℝ) / (tailScale : ℝ) := by
    rw [show A1 ^ 3 = A1 ^ 2 * A1 by ring]
    exact tailMulHi_sound (by positivity) ha1_nn ha1_2 ha1
  have ha1_4 : A1 ^ 4 ≤ (a1_4 : ℝ) / (tailScale : ℝ) := by
    rw [show A1 ^ 4 = A1 ^ 2 * A1 ^ 2 by ring]
    exact tailMulHi_sound (by positivity) (by positivity) ha1_2 ha1_2
  have hc20 : 4 * A1 * A3 + 3 * A2 ^ 2 ≤ (c20 : ℝ) / (tailScale : ℝ) := by
    have h1 := tailMulHi_sound ha1_nn ha3_nn ha1 ha3
    have h2 : A2 ^ 2 ≤ (tailMulHi eulerA2S eulerA2S : ℝ) / (tailScale : ℝ) := by
      rw [sq]; exact tailMulHi_sound ha2_nn ha2_nn ha2 ha2
    dsimp only [c20]; push_cast; rw [add_div, mul_div_assoc, mul_div_assoc]
    linarith
  have hc11 : 4 * A3 + 6 * A2 + 4 * A1 ≤ (c11 : ℝ) / (tailScale : ℝ) := by
    dsimp only [c11]; push_cast
    rw [add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    linarith
  have hc30 : 6 * A1 ^ 2 * A2 ≤ (c30 : ℝ) / (tailScale : ℝ) := by
    have h1 := tailMulHi_sound (by positivity) ha2_nn ha1_2 ha2
    dsimp only [c30]; push_cast; rw [mul_div_assoc]; linarith
  have hc21 : 12 * A1 * A2 + 6 * A1 ^ 2 ≤ (c21 : ℝ) / (tailScale : ℝ) := by
    have h1 := tailMulHi_sound ha1_nn ha2_nn ha1 ha2
    dsimp only [c21]; push_cast; rw [add_div, mul_div_assoc, mul_div_assoc]; linarith
  have hc12 : 6 * A2 + 12 * A1 ≤ (c12 : ℝ) / (tailScale : ℝ) := by
    dsimp only [c12]; push_cast; rw [add_div, mul_div_assoc, mul_div_assoc]; linarith
  have t10 := tailMulHi_sound ha4_nn (hnn 1 0 (by decide) (by decide)) ha4 h10
  have t20 := tailMulHi_sound (by positivity) (hnn 2 0 (by decide) (by decide)) hc20 h20
  have t11 := tailMulHi_sound (by positivity) (hnn 1 1 (by decide) (by decide)) hc11 h11
  have t30 := tailMulHi_sound (by positivity) (hnn 3 0 (by decide) (by decide)) hc30 h30
  have t21 := tailMulHi_sound (by positivity) (hnn 2 1 (by decide) (by decide)) hc21 h21
  have t12 := tailMulHi_sound (by positivity) (hnn 1 2 (by decide) (by decide)) hc12 h12
  have t40 := tailMulHi_sound (by positivity) (hnn 4 0 (by decide) (by decide)) ha1_4 h40
  have t31 := tailMulHi_sound (by positivity) (hnn 3 1 (by decide) (by decide)) ha1_3 h31
  have t22 := tailMulHi_sound (by positivity) (hnn 2 2 (by decide) (by decide)) ha1_2 h22
  have t13 := tailMulHi_sound ha1_nn (hnn 1 3 (by decide) (by decide)) ha1 h13
  unfold mehlerFourthDerivMajorant fdb4Nat
  dsimp only []
  push_cast
  simp only [add_div, mul_div_assoc]
  linarith

private def checkInnerFdb4Caps : Bool :=
  (fdb4Nat
    (mehlerPartialInnerCapS 164 1 0) (mehlerPartialInnerCapS 164 0 1)
    (mehlerPartialInnerCapS 164 2 0) (mehlerPartialInnerCapS 164 1 1) (mehlerPartialInnerCapS 164 0 2)
    (mehlerPartialInnerCapS 164 3 0) (mehlerPartialInnerCapS 164 2 1) (mehlerPartialInnerCapS 164 1 2)
    (mehlerPartialInnerCapS 164 0 3)
    (mehlerPartialInnerCapS 164 4 0) (mehlerPartialInnerCapS 164 3 1) (mehlerPartialInnerCapS 164 2 2)
    (mehlerPartialInnerCapS 164 1 3) (mehlerPartialInnerCapS 164 0 4) ≤ innerFdb4CapS 164) &&
  (fdb4Nat
    (mehlerPartialInnerCapS 174 1 0) (mehlerPartialInnerCapS 174 0 1)
    (mehlerPartialInnerCapS 174 2 0) (mehlerPartialInnerCapS 174 1 1) (mehlerPartialInnerCapS 174 0 2)
    (mehlerPartialInnerCapS 174 3 0) (mehlerPartialInnerCapS 174 2 1) (mehlerPartialInnerCapS 174 1 2)
    (mehlerPartialInnerCapS 174 0 3)
    (mehlerPartialInnerCapS 174 4 0) (mehlerPartialInnerCapS 174 3 1) (mehlerPartialInnerCapS 174 2 2)
    (mehlerPartialInnerCapS 174 1 3) (mehlerPartialInnerCapS 174 0 4) ≤ innerFdb4CapS 174)

private lemma checkInnerFdb4Caps_true : checkInnerFdb4Caps = true := by
  decide +kernel

theorem norm_radialCircleDeriv_four_peng_inner_le
    {rn : ℕ} (hrn : rn = 164 ∨ rn = 174)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ)
    (ha : ‖evalComplexPoly pengPreprocessorPoly ((r : ℂ) * circleExp θ)‖ ≤ (rn : ℝ) / 200) :
    ‖radialCircleDeriv (multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly) 4 r θ‖ ≤
      (innerFdb4CapS rn : ℝ) / (tailScale : ℝ) := by
  let a : ℂ := evalComplexPoly pengPreprocessorPoly ((r : ℂ) * circleExp θ)
  let b : ℂ := -((r : ℂ) * circleExp θ)
  have hb : ‖b‖ ≤ 1 := by
    dsimp [b]
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
      norm_circleExp, mul_one]
    exact le_of_lt hr1
  let M : ℕ → ℕ → ℝ := fun p s => ‖complexMehlerPartial doublyPeriodicShift p s a b‖
  have hch := norm_radialCircleDeriv_four_mehler_le
    measurable_doublyPeriodicShift
    pengPreprocessorPoly_coeff_zero
    polyL1Norm_pengPreprocessorPoly_le_one
    hr0 hr1 θ
    le_rfl le_rfl le_rfl le_rfl
    (M := M) (fun _ _ _ _ => le_rfl)
  refine hch.trans ?_
  have hmp : ∀ p s, p + s ≤ 4 → M p s ≤ (mehlerPartialInnerCapS rn p s : ℝ) / (tailScale : ℝ) :=
    fun p s hps => norm_complexMehlerPartial_doublyPeriodic_le hrn hps ha hb
  have hf := fdb4Nat_sound
    (hmp 1 0 (by decide)) (hmp 0 1 (by decide))
    (hmp 2 0 (by decide)) (hmp 1 1 (by decide)) (hmp 0 2 (by decide))
    (hmp 3 0 (by decide)) (hmp 2 1 (by decide)) (hmp 1 2 (by decide)) (hmp 0 3 (by decide))
    (hmp 4 0 (by decide)) (hmp 3 1 (by decide)) (hmp 2 2 (by decide)) (hmp 1 3 (by decide))
    (hmp 0 4 (by decide))
    (fun _ _ _ _ => norm_nonneg _)
  refine hf.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (le_of_lt tailScale_real_pos))
  have hcaps := checkInnerFdb4Caps_true
  unfold checkInnerFdb4Caps at hcaps
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcaps
  rcases hrn with rfl | rfl
  · exact hcaps.1
  · exact hcaps.2

end

end TruthMines.RealGrothendieckConstant
