import TruthMines.RealGrothendieckConstant.PeriodicWaveSobolevBounds

/-!
# Certified Near-Boundary Fourth-Derivative Integration and Odd-Mode Fourier Tail Bounds

This module proves the soundness of the 41-term odd preprocessor evaluator `evalPengPoly41`,
the 1D Gaussian majorant `g1dOuterNat`, the 4-stream multinomial density majorants, and the
192-panel near-boundary circle integration `checkPanels192 = true`, concluding the pure-kernel
odd-mode `ℓ¹` Fourier tail bounds `tail_pengPreprocessorPoly_2943` (`≤ 40 / 10000000`) and
`tail_pengPreprocessorPoly_2687` (`≤ 55 / 10000000`).
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology BigOperators ENNReal NNReal

noncomputable section

private def checkPengAmpOne (d : ℕ) : Bool :=
  let num : ℤ := pengPolyNumerNat d
  let den : ℤ := (pengPolyDenomNat : ℤ)
  let sc : ℤ := (tailScale : ℤ)
  let sg : ℕ := pengAmpSign d
  let mg : ℕ := pengAmpMag d
  let q : ℤ := signedFromSignMag sg mg
  let diff : ℤ := sc * num - den * q
  decide (sg ≤ 1) && decide (0 ≤ diff) && decide (diff ≤ den)

private def checkPengAmpNat_all : Bool :=
  (List.range 41).all checkPengAmpOne

private lemma checkPengAmpNat_all_true : checkPengAmpNat_all = true := by
  decide +kernel

lemma pengAmp_sound {d : ℕ} (hd : d < 41) :
    pengAmpSign d ≤ 1 ∧
    |(tailScale : ℝ) * ((pengPolyNumerNat d : ℝ) / pengPolyDenom) -
      (signedFromSignMag (pengAmpSign d) (pengAmpMag d) : ℝ)| ≤ 1 := by
  have hall := checkPengAmpNat_all_true
  unfold checkPengAmpNat_all at hall
  rw [List.all_eq_true] at hall
  have h1 := hall d (List.mem_range.mpr hd)
  unfold checkPengAmpOne at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  rcases h1 with ⟨⟨hsg, hlo⟩, hhi⟩
  have hden_pos : (0 : ℝ) < pengPolyDenom := pengPolyDenom_pos
  have hlo_r : (0 : ℝ) ≤ (tailScale : ℝ) * (pengPolyNumerNat d : ℝ) -
      pengPolyDenom * (signedFromSignMag (pengAmpSign d) (pengAmpMag d) : ℝ) := by
    unfold pengPolyDenom
    exact_mod_cast hlo
  have hhi_r : (tailScale : ℝ) * (pengPolyNumerNat d : ℝ) -
      pengPolyDenom * (signedFromSignMag (pengAmpSign d) (pengAmpMag d) : ℝ) ≤ pengPolyDenom := by
    unfold pengPolyDenom
    exact_mod_cast hhi
  refine ⟨hsg, abs_le.mpr ⟨?_, ?_⟩⟩
  · have : 0 ≤ (tailScale : ℝ) * ((pengPolyNumerNat d : ℝ) / pengPolyDenom) -
        (signedFromSignMag (pengAmpSign d) (pengAmpMag d) : ℝ) := by
      have hrew : (tailScale : ℝ) * ((pengPolyNumerNat d : ℝ) / pengPolyDenom) -
          (signedFromSignMag (pengAmpSign d) (pengAmpMag d) : ℝ) =
          ((tailScale : ℝ) * (pengPolyNumerNat d : ℝ) -
            pengPolyDenom * (signedFromSignMag (pengAmpSign d) (pengAmpMag d) : ℝ)) /
            pengPolyDenom := by
        field_simp [ne_of_gt hden_pos]
      rw [hrew]; exact div_nonneg hlo_r (le_of_lt hden_pos)
    linarith
  · have hrew : (tailScale : ℝ) * ((pengPolyNumerNat d : ℝ) / pengPolyDenom) -
        (signedFromSignMag (pengAmpSign d) (pengAmpMag d) : ℝ) =
        ((tailScale : ℝ) * (pengPolyNumerNat d : ℝ) -
          pengPolyDenom * (signedFromSignMag (pengAmpSign d) (pengAmpMag d) : ℝ)) /
          pengPolyDenom := by
      field_simp [ne_of_gt hden_pos]
    rw [hrew, div_le_one hden_pos]
    exact hhi_r

private def pengUnitPartial (k : ℕ) (θ₀ : ℝ) : ℂ :=
  ∑ d ∈ Finset.range k,
    (((pengPolyNumerNat d : ℝ) / pengPolyDenom : ℝ) : ℂ) *
      circleExp (((2 * d + 1 : ℕ) : ℝ) * θ₀)

private lemma pengUnitPartial_41_eq (θ₀ : ℝ) :
    pengUnitPartial 41 θ₀ = evalComplexPoly pengPreprocessorPoly (circleExp θ₀) := by
  unfold pengUnitPartial evalComplexPoly pengPreprocessorPoly
  rw [Polynomial.eval₂_finsetSum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Polynomial.eval₂_monomial]
  unfold pengPolyCoeff pengPolyNumer pengPolyDeg
  rw [circleExp_pow]
  rfl

private lemma bilinear_step_err {A A₀ X X₀ rA rX : ℝ}
    (hA : |A - A₀| ≤ rA) (hX : |X - X₀| ≤ rX) (hrA : 0 ≤ rA) :
    |A * X - A₀ * X₀| ≤ |A₀| * rX + rA * |X₀| + rA * rX := by
  have hid : A * X - A₀ * X₀ = A₀ * (X - X₀) + (A - A₀) * X₀ + (A - A₀) * (X - X₀) := by ring
  rw [hid]
  have h1 : |A₀ * (X - X₀)| ≤ |A₀| * rX := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hX (abs_nonneg A₀)
  have h2 : |(A - A₀) * X₀| ≤ rA * |X₀| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hA (abs_nonneg X₀)
  have h3 : |(A - A₀) * (X - X₀)| ≤ rA * rX := by
    rw [abs_mul]; exact mul_le_mul hA hX (abs_nonneg _) hrA
  have ht1 := abs_add_le (A₀ * (X - X₀) + (A - A₀) * X₀) ((A - A₀) * (X - X₀))
  have ht2 := abs_add_le (A₀ * (X - X₀)) ((A - A₀) * X₀)
  linarith

private lemma of_not_eq_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b
  · cases h
  · rfl

private lemma pop_loop_guard {α : Type} {c : Bool} {rest : Bool × α} {zeroVal : α}
    (h : (if c then (false, zeroVal) else rest).1 = true) :
    c = false ∧ rest.1 = true ∧ (if c then (false, zeroVal) else rest) = rest := by
  cases c with
  | true => simp at h
  | false => exact ⟨rfl, h, rfl⟩

private lemma evalPengPolyLoop_valid_of_run (bases : ℕ → ℕ)
    {rem zcIn z2 rp rn ip in_ err : ℕ} (hrem : 0 < rem) (hmod : (41 - rem) % 8 ≠ 0)
    (h : (evalPengPolyLoop bases rem zcIn z2 rp rn ip in_ err).1 = true) :
    validCSR zcIn = true := by
  cases rem with
  | zero => omega
  | succ rem' =>
      have hbmod : ((41 - (rem' + 1)) % 8 == 0) = false := beq_eq_false_iff_ne.mpr hmod
      rw [evalPengPolyLoop.eq_2] at h
      rcases pop_loop_guard h with ⟨hgv, _, _⟩
      have hv := of_not_eq_false hgv
      rwa [hbmod, ite_eq_right Bool.noConfusion] at hv

private lemma signMag_of_offset (x : ℕ) :
    let s := if x ≥ csrOff then 1 else 0
    let m := if x ≥ csrOff then x - csrOff else csrOff - x
    s ≤ 1 ∧
    signedFromSignMag s m = (x : ℤ) - (csrOff : ℤ) ∧
    |(signedFromSignMag s m : ℝ)| = (m : ℝ) := by
  dsimp only []
  have h01 : (0 == 1) = false := rfl
  by_cases h : x ≥ csrOff
  · rw [ite_eq_left h, ite_eq_left h]
    refine ⟨le_rfl, ?_, ?_⟩
    · unfold signedFromSignMag
      rw [beq_self_eq_true, ite_eq_left rfl]
      omega
    · unfold signedFromSignMag
      rw [beq_self_eq_true, ite_eq_left rfl, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg (x - csrOff))]
  · have hle : x ≤ csrOff := by omega
    rw [ite_eq_right h, ite_eq_right h]
    refine ⟨by decide, ?_, ?_⟩
    · unfold signedFromSignMag
      rw [h01, ite_eq_right Bool.noConfusion]
      omega
    · unfold signedFromSignMag
      rw [h01, ite_eq_right Bool.noConfusion, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (csrOff - x))]

private lemma evalPengPolyLoop_spec (bases : ℕ → ℕ) (θ₀ : ℝ) {z2 : ℕ}
    (hv2 : validCSR z2 = true)
    (hz2 : ComplexBallS (circleExp (2 * θ₀)) (unpackCSR z2))
    (hbases : ∀ q < 6,
      validCSR (bases q) = true ∧
        ComplexBallS (circleExp (((16 * q + 1 : ℕ) : ℝ) * θ₀)) (unpackCSR (bases q))) :
    ∀ (rem : ℕ), rem ≤ 41 →
      ∀ (zcIn rp rn ip in_ err : ℕ),
        (0 < rem → (41 - rem) % 8 ≠ 0 →
          ComplexBallS (circleExp (((2 * (41 - rem) + 1 : ℕ) : ℝ) * θ₀)) (unpackCSR zcIn)) →
        |(tailScale : ℝ) ^ 2 * (pengUnitPartial (41 - rem) θ₀).re - ((rp : ℝ) - (rn : ℝ))| ≤
          (err : ℝ) →
        |(tailScale : ℝ) ^ 2 * (pengUnitPartial (41 - rem) θ₀).im - ((ip : ℝ) - (in_ : ℝ))| ≤
          (err : ℝ) →
        (evalPengPolyLoop bases rem zcIn z2 rp rn ip in_ err).1 = true →
        let out := evalPengPolyLoop bases rem zcIn z2 rp rn ip in_ err
        |(tailScale : ℝ) ^ 2 * (pengUnitPartial 41 θ₀).re -
          ((out.2.1 : ℝ) - (out.2.2.1 : ℝ))| ≤ (out.2.2.2.2.2 : ℝ) ∧
        |(tailScale : ℝ) ^ 2 * (pengUnitPartial 41 θ₀).im -
          ((out.2.2.2.1 : ℝ) - (out.2.2.2.2.1 : ℝ))| ≤ (out.2.2.2.2.2 : ℝ)
    := by
  intro rem
  induction rem with
  | zero =>
      intro _ zcIn rp rn ip in_ err _ hre him _
      simp only [Nat.sub_zero, evalPengPolyLoop] at hre him ⊢
      exact ⟨hre, him⟩
  | succ rem ih =>
      intro hrem zcIn rp rn ip in_ err hzcIn hre him hrun
      let d := 41 - (rem + 1)
      have hd41 : d < 41 := by omega
      let zcB := if d % 8 == 0 then bases (d / 8) else zcIn
      let cOff := zcB &&& mask64
      let sOff := (zcB >>> 64) &&& mask64
      let zr := zcB >>> 128
      let zcSign := if cOff ≥ csrOff then 1 else 0
      let zcMag := if cOff ≥ csrOff then cOff - csrOff else csrOff - cOff
      let zsSign := if sOff ≥ csrOff then 1 else 0
      let zsMag := if sOff ≥ csrOff then sOff - csrOff else csrOff - sOff
      let pSign := pengAmpSign d
      let pMag := pengAmpMag d
      let pr := pMag * zcMag
      let pi := pMag * zsMag
      let nrp := if pSign == zcSign then rp + pr else rp
      let nrn := if pSign == zcSign then rn else rn + pr
      let nip := if pSign == zsSign then ip + pi else ip
      let nin := if pSign == zsSign then in_ else in_ + pi
      let nerr := err + pMag * zr + zcMag + zsMag + 2 * zr
      let zNext := if rem == 0 || (d + 1) % 8 == 0 then zcB else cMulNat zcB z2
      have hfold : evalPengPolyLoop bases (rem + 1) zcIn z2 rp rn ip in_ err =
          (if (!validCSR zcB) = true then (false, 0, 0, 0, 0, 0)
           else if (nrp + nrn + nip + nin + nerr + zNext == 0) = true then
             evalPengPolyLoop bases rem 0 z2 0 0 0 0 0
           else
             evalPengPolyLoop bases rem zNext z2 nrp nrn nip nin nerr) := rfl
      rw [hfold] at hrun ⊢; clear hfold
      rcases pop_loop_guard hrun with ⟨hgvB, hrun, hevB⟩
      rw [hevB]; clear hevB
      have hvB : validCSR zcB = true := of_not_eq_false hgvB
      have hite0 :
          (if (nrp + nrn + nip + nin + nerr + zNext == 0) = true then
            evalPengPolyLoop bases rem 0 z2 0 0 0 0 0
          else
            evalPengPolyLoop bases rem zNext z2 nrp nrn nip nin nerr) =
          evalPengPolyLoop bases rem zNext z2 nrp nrn nip nin nerr := by
        by_cases h0 : (nrp + nrn + nip + nin + nerr + zNext == 0) = true
        · rw [ite_eq_left h0]
          rw [beq_iff_eq] at h0
          have : nrp = 0 ∧ nrn = 0 ∧ nip = 0 ∧ nin = 0 ∧ nerr = 0 ∧ zNext = 0 := by omega
          rcases this with ⟨h1, h2, h3, h4, h5, h6⟩
          rw [h1, h2, h3, h4, h5, h6]
        · rw [ite_eq_right h0]
      rw [hite0] at hrun ⊢
      have hzB : ComplexBallS (circleExp (((2 * d + 1 : ℕ) : ℝ) * θ₀)) (unpackCSR zcB) := by
        by_cases hmod : d % 8 = 0
        · have hb_eq : zcB = bases (d / 8) := by
            dsimp only [zcB]; rw [ite_eq_left (beq_iff_eq.mpr hmod)]
          rw [hb_eq]
          have hq6 : d / 8 < 6 := by omega
          have hdeg : 16 * (d / 8) + 1 = 2 * d + 1 := by omega
          have := (hbases (d / 8) hq6).2
          rwa [hdeg] at this
        · have hb_eq : zcB = zcIn := by
            dsimp only [zcB]; rw [ite_eq_right (by rw [beq_iff_eq]; exact hmod)]
          rw [hb_eq]
          exact hzcIn (Nat.succ_pos rem) hmod
      rcases pengAmp_sound hd41 with ⟨hpSign_raw, hpDiff_raw⟩
      have hpSign : pSign ≤ 1 := hpSign_raw
      have hpDiff : |(tailScale : ℝ) * ((pengPolyNumerNat d : ℝ) / pengPolyDenom) -
          (signedFromSignMag pSign pMag : ℝ)| ≤ 1 := hpDiff_raw
      have hzc_sm : zcSign ≤ 1 ∧
          signedFromSignMag zcSign zcMag = (unpackCSR zcB).1 ∧
          |(signedFromSignMag zcSign zcMag : ℝ)| = (zcMag : ℝ) :=
        signMag_of_offset cOff
      have hzs_sm : zsSign ≤ 1 ∧
          signedFromSignMag zsSign zsMag = (unpackCSR zcB).2.1 ∧
          |(signedFromSignMag zsSign zsMag : ℝ)| = (zsMag : ℝ) :=
        signMag_of_offset sOff
      have hp_abs : |(signedFromSignMag pSign pMag : ℝ)| = (pMag : ℝ) := by
        have := signedFromSignMag_natAbs pSign pMag
        have h1 : (|(signedFromSignMag pSign pMag : ℝ)|) =
            (((signedFromSignMag pSign pMag).natAbs : ℕ) : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1, this]
      have hzr_eq : ((unpackCSR zcB).2.2 : ℝ) = (zr : ℝ) := rfl
      have hzB_re := hzB.1
      have hzB_im := hzB.2
      rw [← hzc_sm.2.1, hzr_eq] at hzB_re
      rw [← hzs_sm.2.1, hzr_eq] at hzB_im
      have hnr_diff : ((nrp : ℝ) - (nrn : ℝ)) =
          ((rp : ℝ) - (rn : ℝ)) +
            (signedFromSignMag pSign pMag : ℝ) * (signedFromSignMag zcSign zcMag : ℝ) := by
        have hmul := signedFromSignMag_mul hpSign hzc_sm.1 (m1 := pMag) (m2 := zcMag)
        have hmul_r : (if pSign == zcSign then ((pMag * zcMag : ℕ) : ℝ) else -((pMag * zcMag : ℕ) : ℝ)) =
            (signedFromSignMag pSign pMag : ℝ) * (signedFromSignMag zcSign zcMag : ℝ) := by
          exact_mod_cast hmul
        dsimp only [nrp, nrn, pr]
        by_cases heq : (pSign == zcSign) = true
        · rw [ite_eq_left heq] at hmul_r
          rw [ite_eq_left heq, ite_eq_left heq, Nat.cast_add]; linarith
        · rw [ite_eq_right heq] at hmul_r
          rw [ite_eq_right heq, ite_eq_right heq, Nat.cast_add]; linarith
      have hni_diff : ((nip : ℝ) - (nin : ℝ)) =
          ((ip : ℝ) - (in_ : ℝ)) +
            (signedFromSignMag pSign pMag : ℝ) * (signedFromSignMag zsSign zsMag : ℝ) := by
        have hmul := signedFromSignMag_mul hpSign hzs_sm.1 (m1 := pMag) (m2 := zsMag)
        have hmul_r : (if pSign == zsSign then ((pMag * zsMag : ℕ) : ℝ) else -((pMag * zsMag : ℕ) : ℝ)) =
            (signedFromSignMag pSign pMag : ℝ) * (signedFromSignMag zsSign zsMag : ℝ) := by
          exact_mod_cast hmul
        dsimp only [nip, nin, pi]
        by_cases heq : (pSign == zsSign) = true
        · rw [ite_eq_left heq] at hmul_r
          rw [ite_eq_left heq, ite_eq_left heq, Nat.cast_add]; linarith
        · rw [ite_eq_right heq] at hmul_r
          rw [ite_eq_right heq, ite_eq_right heq, Nat.cast_add]; linarith
      have hsub_succ : 41 - rem = d + 1 := by omega
      have hpart_succ : pengUnitPartial (41 - rem) θ₀ =
          pengUnitPartial d θ₀ +
            (((pengPolyNumerNat d : ℝ) / pengPolyDenom : ℝ) : ℂ) *
              circleExp (((2 * d + 1 : ℕ) : ℝ) * θ₀) := by
        rw [hsub_succ]; unfold pengUnitPartial; rw [Finset.sum_range_succ]
      have hnerr_cast : (nerr : ℝ) =
          (err : ℝ) + (pMag : ℝ) * (zr : ℝ) + (zcMag : ℝ) + (zsMag : ℝ) + 2 * (zr : ℝ) := by
        dsimp only [nerr]; push_cast; ring
      have hre_next :
          |(tailScale : ℝ) ^ 2 * (pengUnitPartial (41 - rem) θ₀).re -
            ((nrp : ℝ) - (nrn : ℝ))| ≤ (nerr : ℝ) := by
        rw [hpart_succ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, hnr_diff]
        have herr_term := bilinear_step_err hpDiff hzB_re (by norm_num)
        rw [hp_abs, hzc_sm.2.2] at herr_term
        have hsplit : (tailScale : ℝ) ^ 2 *
              ((pengUnitPartial d θ₀).re +
                ((pengPolyNumerNat d : ℝ) / pengPolyDenom) *
                  (circleExp (((2 * d + 1 : ℕ) : ℝ) * θ₀)).re) -
              (((rp : ℝ) - (rn : ℝ)) +
                (signedFromSignMag pSign pMag : ℝ) * (signedFromSignMag zcSign zcMag : ℝ)) =
            ((tailScale : ℝ) ^ 2 * (pengUnitPartial d θ₀).re - ((rp : ℝ) - (rn : ℝ))) +
              (((tailScale : ℝ) * ((pengPolyNumerNat d : ℝ) / pengPolyDenom)) *
                ((tailScale : ℝ) * (circleExp (((2 * d + 1 : ℕ) : ℝ) * θ₀)).re) -
                (signedFromSignMag pSign pMag : ℝ) * (signedFromSignMag zcSign zcMag : ℝ)) := by
          ring
        change |(tailScale : ℝ) ^ 2 * (pengUnitPartial d θ₀).re - ((rp : ℝ) - (rn : ℝ))| ≤
          (err : ℝ) at hre
        rw [hsplit]
        have htri := abs_add_le
          ((tailScale : ℝ) ^ 2 * (pengUnitPartial d θ₀).re - ((rp : ℝ) - (rn : ℝ)))
          (((tailScale : ℝ) * ((pengPolyNumerNat d : ℝ) / pengPolyDenom)) *
            ((tailScale : ℝ) * (circleExp (((2 * d + 1 : ℕ) : ℝ) * θ₀)).re) -
            (signedFromSignMag pSign pMag : ℝ) * (signedFromSignMag zcSign zcMag : ℝ))
        rw [hnerr_cast]
        have hzs_nn : (0 : ℝ) ≤ (zsMag : ℝ) := Nat.cast_nonneg zsMag
        have hzr_nn : (0 : ℝ) ≤ (zr : ℝ) := Nat.cast_nonneg zr
        linarith
      have him_next :
          |(tailScale : ℝ) ^ 2 * (pengUnitPartial (41 - rem) θ₀).im -
            ((nip : ℝ) - (nin : ℝ))| ≤ (nerr : ℝ) := by
        rw [hpart_succ, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, hni_diff]
        have herr_term := bilinear_step_err hpDiff hzB_im (by norm_num)
        rw [hp_abs, hzs_sm.2.2] at herr_term
        have hsplit : (tailScale : ℝ) ^ 2 *
              ((pengUnitPartial d θ₀).im +
                ((pengPolyNumerNat d : ℝ) / pengPolyDenom) *
                  (circleExp (((2 * d + 1 : ℕ) : ℝ) * θ₀)).im) -
              (((ip : ℝ) - (in_ : ℝ)) +
                (signedFromSignMag pSign pMag : ℝ) * (signedFromSignMag zsSign zsMag : ℝ)) =
            ((tailScale : ℝ) ^ 2 * (pengUnitPartial d θ₀).im - ((ip : ℝ) - (in_ : ℝ))) +
              (((tailScale : ℝ) * ((pengPolyNumerNat d : ℝ) / pengPolyDenom)) *
                ((tailScale : ℝ) * (circleExp (((2 * d + 1 : ℕ) : ℝ) * θ₀)).im) -
                (signedFromSignMag pSign pMag : ℝ) * (signedFromSignMag zsSign zsMag : ℝ)) := by
          ring
        change |(tailScale : ℝ) ^ 2 * (pengUnitPartial d θ₀).im - ((ip : ℝ) - (in_ : ℝ))| ≤
          (err : ℝ) at him
        rw [hsplit]
        have htri := abs_add_le
          ((tailScale : ℝ) ^ 2 * (pengUnitPartial d θ₀).im - ((ip : ℝ) - (in_ : ℝ)))
          (((tailScale : ℝ) * ((pengPolyNumerNat d : ℝ) / pengPolyDenom)) *
            ((tailScale : ℝ) * (circleExp (((2 * d + 1 : ℕ) : ℝ) * θ₀)).im) -
            (signedFromSignMag pSign pMag : ℝ) * (signedFromSignMag zsSign zsMag : ℝ))
        rw [hnerr_cast]
        have hzc_nn : (0 : ℝ) ≤ (zcMag : ℝ) := Nat.cast_nonneg zcMag
        have hzr_nn : (0 : ℝ) ≤ (zr : ℝ) := Nat.cast_nonneg zr
        linarith
      have hzNext_step : 0 < rem → (41 - rem) % 8 ≠ 0 →
          ComplexBallS (circleExp (((2 * (41 - rem) + 1 : ℕ) : ℝ) * θ₀)) (unpackCSR zNext) := by
        intro hrem_pos hmod_next
        rw [hsub_succ] at hmod_next ⊢
        have hb0 : (rem == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hrem_pos)
        have hbmod : ((d + 1) % 8 == 0) = false := beq_eq_false_iff_ne.mpr hmod_next
        have hcond_f : (rem == 0 || (d + 1) % 8 == 0) = false := by rw [hb0, hbmod]; rfl
        have hzN_eq : zNext = cMulNat zcB z2 := by dsimp only [zNext]; rw [hcond_f, ite_eq_right Bool.noConfusion]
        have hvNext : validCSR zNext = true :=
          evalPengPolyLoop_valid_of_run bases hrem_pos (by rwa [hsub_succ]) hrun
        rw [hzN_eq] at hvNext ⊢
        have hce : circleExp (((2 * (d + 1) + 1 : ℕ) : ℝ) * θ₀) =
            circleExp (((2 * d + 1 : ℕ) : ℝ) * θ₀) * circleExp (2 * θ₀) := by
          unfold circleExp; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hce]
        exact cMulNat_sound hvB hv2 hvNext hzB hz2
      exact ih (by omega)
        zNext nrp nrn nip nin nerr hzNext_step hre_next him_next hrun

lemma evalPengPoly41_sound (bases : ℕ → ℕ) (θ₀ : ℝ) {z1 z2 : ℕ}
    (hv2 : validCSR z2 = true)
    (hz2 : ComplexBallS (circleExp (2 * θ₀)) (unpackCSR z2))
    (hbases : ∀ q < 6,
      validCSR (bases q) = true ∧
        ComplexBallS (circleExp (((16 * q + 1 : ℕ) : ℝ) * θ₀)) (unpackCSR (bases q)))
    (hok : (evalPengPoly41 bases z1 z2).1 = true) :
    let out := evalPengPoly41 bases z1 z2
    |(tailScale : ℝ) ^ 2 * (evalComplexPoly pengPreprocessorPoly (circleExp θ₀)).re -
      ((out.2.1 : ℝ) - (out.2.2.1 : ℝ))| ≤ (out.2.2.2.2.2 : ℝ) ∧
    |(tailScale : ℝ) ^ 2 * (evalComplexPoly pengPreprocessorPoly (circleExp θ₀)).im -
      ((out.2.2.2.1 : ℝ) - (out.2.2.2.2.1 : ℝ))| ≤ (out.2.2.2.2.2 : ℝ) := by
  rw [← pengUnitPartial_41_eq]
  unfold evalPengPoly41 evalPengPolyK at hok ⊢
  exact evalPengPolyLoop_spec bases θ₀ hv2 hz2 hbases 41 le_rfl z1 0 0 0 0 0
    (fun _ h => absurd rfl h)
    (by simp [pengUnitPartial])
    (by simp [pengUnitPartial])
    hok

private lemma one_sub_pow_le_mul (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ 1 - r ^ m ∧ 1 - r ^ m ≤ (m : ℝ) * (1 - r) := by
  refine ⟨sub_nonneg.mpr (pow_le_one₀ hr0 hr1), ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
      push_cast
      have hid : 1 - r ^ (m + 1) = (1 - r) + r * (1 - r ^ m) := by ring
      have h1 : r * (1 - r ^ m) ≤ 1 * ((m : ℝ) * (1 - r)) :=
        mul_le_mul hr1 ih (sub_nonneg.mpr (pow_le_one₀ hr0 hr1)) zero_le_one
      linarith

lemma norm_evalComplexPoly_radial_sub_le (P : Polynomial ℝ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    ‖evalComplexPoly P ((r : ℂ) * circleExp θ) - evalComplexPoly P (circleExp θ)‖ ≤
      eulerPolyDerivBound P 1 * (1 - r) := by
  rw [← eulerPolyDeriv_zero, ← eulerPolyDeriv_zero]
  unfold eulerPolyDeriv eulerPolyDerivBound
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  have hrew :
      (((m : ℂ) * Complex.I) ^ 0 * ((P.coeff m : ℝ) : ℂ)) * ((r : ℂ) * circleExp θ) ^ m -
        (((m : ℂ) * Complex.I) ^ 0 * ((P.coeff m : ℝ) : ℂ)) * (circleExp θ) ^ m =
      ((P.coeff m * (r ^ m - 1) : ℝ) : ℂ) * (circleExp θ) ^ m := by
    rw [pow_zero, one_mul, mul_pow]; push_cast; ring
  rw [hrew, norm_mul, norm_pow, norm_circleExp, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, pow_one]
  rcases one_sub_pow_le_mul m hr0 hr1 with ⟨hnn, hle⟩
  have habs : |r ^ m - 1| = 1 - r ^ m := by
    rw [← abs_neg, neg_sub, abs_of_nonneg hnn]
  rw [habs, show (m : ℝ) * |P.coeff m| * (1 - r) = |P.coeff m| * ((m : ℝ) * (1 - r)) by ring]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

lemma norm_evalComplexPoly_angular_sub_le (P : Polynomial ℝ) (θ θ₀ : ℝ) :
    ‖evalComplexPoly P (circleExp θ) - evalComplexPoly P (circleExp θ₀)‖ ≤
      eulerPolyDerivBound P 1 * |θ - θ₀| := by
  let f : ℝ → ℂ := fun t => eulerPolyDeriv P 0 ((1 : ℂ) * circleExp t)
  have hf_eq : ∀ t : ℝ, f t = evalComplexPoly P (circleExp t) := fun t => by
    dsimp [f]; rw [one_mul, eulerPolyDeriv_zero]
  rw [← hf_eq θ, ← hf_eq θ₀]
  have hbd : ∀ t ∈ (Set.univ : Set ℝ), ‖eulerPolyDeriv P 1 ((1 : ℂ) * circleExp t)‖ ≤
      eulerPolyDerivBound P 1 := by
    intro t _
    refine norm_eulerPolyDeriv_le P 1 ?_
    rw [one_mul, norm_circleExp]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t => eulerPolyDeriv P 1 ((1 : ℂ) * circleExp t))
    (s := Set.univ) (C := eulerPolyDerivBound P 1)
    (fun t _ => (hasDerivAt_eulerPolyDeriv P 0 1 t).hasDerivWithinAt)
    hbd convex_univ (Set.mem_univ θ₀) (Set.mem_univ θ)
  simpa [Real.norm_eq_abs] using hmvt

lemma norm_circleExp_sub_le (θ θ₀ : ℝ) :
    ‖circleExp θ - circleExp θ₀‖ ≤ |θ - θ₀| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => (circleExp t) ^ 1)
    (f' := fun t : ℝ => (((1 : ℕ) : ℂ) * Complex.I) * (circleExp t) ^ 1)
    (s := Set.univ) (C := 1)
    (fun t _ => (hasDerivAt_circleExp_pow 1 t).hasDerivWithinAt)
    (fun t _ => by simp [norm_circleExp])
    convex_univ (Set.mem_univ θ₀) (Set.mem_univ θ)
  simpa [pow_one, Real.norm_eq_abs] using hmvt

lemma g1dOuterNat_sound {k wc wsAbs wr gOut : ℕ} (hk : k ≤ 4)
    (hg : g1dOuterNat k wc wsAbs wr = (true, gOut))
    {ζ : ℂ}
    (hre : |(tailScale : ℝ) * ζ.re - (wc : ℝ)| ≤ (wr : ℝ))
    (him : |(tailScale : ℝ) * |ζ.im| - (wsAbs : ℝ)| ≤ (wr : ℝ)) :
    0 < ζ.re ∧ gaussian1DMajorant k ζ ≤ (gOut : ℝ) / (tailScale : ℝ) := by
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  unfold g1dOuterNat at hg
  by_cases h1 : wc ≤ wr + 100000
  · rw [ite_eq_left h1] at hg; cases hg
  · rw [ite_eq_right h1] at hg
    let reLo := wc - wr
    let ayLo := if wsAbs ≥ wr then wsAbs - wr else 0
    let n2Lo := reLo * reLo + ayLo * ayLo
    let normLo := fastIsqrtLo n2Lo
    by_cases h2 : (normLo ≤ 100000 || !(normLo * normLo ≤ n2Lo)) = true
    · rw [ite_eq_left h2] at hg; cases hg
    · rw [ite_eq_right h2] at hg
      have h2' : 100000 < normLo ∧ normLo * normLo ≤ n2Lo := by
        revert h2; simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not, not_or, not_le]; omega
      rcases h2' with ⟨hnormLo_gt, hnormLo_sq⟩
      let n2HiS := (0x3fffffff + ((wc + wr) * (wc + wr) + (wsAbs + wr) * (wsAbs + wr))) >>> 30
      let normHi := fastSqrtSHi n2HiS
      by_cases h3 : (!(n2HiS * tailScale ≤ normHi * normHi)) = true
      · rw [ite_eq_left h3] at hg; cases hg
      · rw [ite_eq_right h3] at hg
        have hnormHi_sq : n2HiS * tailScale ≤ normHi * normHi := by
          revert h3; simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]; exact id
        let ratioHi := (normHi * tailScale + reLo - 1) / reLo
        let sqRatio := fastSqrtSHi ratioHi
        by_cases h4 : (!(ratioHi * tailScale ≤ sqRatio * sqRatio)) = true
        · rw [ite_eq_left h4] at hg; cases hg
        · rw [ite_eq_right h4] at hg
          injection hg with _ hg
          have hsqRatio_sq : ratioHi * tailScale ≤ sqRatio * sqRatio := by
            revert h4; simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]; exact id
          have hreLo_pos : 0 < reLo := by dsimp [reLo]; omega
          have hnormLo_pos : 0 < normLo := by omega
          rcases abs_le.mp hre with ⟨hre_l, hre_u⟩
          rcases abs_le.mp him with ⟨him_l, him_u⟩
          have hζ_re_lo : (reLo : ℝ) / (tailScale : ℝ) ≤ ζ.re := by
            rw [div_le_iff₀ hS, mul_comm]
            have : (reLo : ℝ) = (wc : ℝ) - (wr : ℝ) := by
              dsimp [reLo]; rw [Nat.cast_sub (by omega)]
            linarith
          have hζ_re_pos : 0 < ζ.re := lt_of_lt_of_le (by positivity) hζ_re_lo
          have hζ_re_hi : ζ.re ≤ ((wc + wr : ℕ) : ℝ) / (tailScale : ℝ) := by
            rw [le_div_iff₀ hS, mul_comm]; push_cast; linarith
          have hζ_im_lo : (ayLo : ℝ) / (tailScale : ℝ) ≤ |ζ.im| := by
            rw [div_le_iff₀ hS, mul_comm]
            dsimp [ayLo]
            by_cases hws : wsAbs ≥ wr
            · rw [ite_eq_left hws, Nat.cast_sub hws]; linarith
            · rw [ite_eq_right hws]; push_cast; positivity
          have hζ_im_hi : |ζ.im| ≤ ((wsAbs + wr : ℕ) : ℝ) / (tailScale : ℝ) := by
            rw [le_div_iff₀ hS, mul_comm]; push_cast; linarith
          have hnorm_sq_eq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + |ζ.im| ^ 2 := by
            rw [sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
          have hnorm_lo : (normLo : ℝ) / (tailScale : ℝ) ≤ ‖ζ‖ := by
            rw [← Real.sqrt_sq (norm_nonneg ζ)]
            refine Real.le_sqrt_of_sq_le ?_
            rw [div_pow, hnorm_sq_eq]
            have hre2 : ((reLo : ℝ) / (tailScale : ℝ)) ^ 2 ≤ ζ.re ^ 2 :=
              pow_le_pow_left₀ (by positivity) hζ_re_lo 2
            have him2 : ((ayLo : ℝ) / (tailScale : ℝ)) ^ 2 ≤ |ζ.im| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hζ_im_lo 2
            have hnsq : (normLo : ℝ) ^ 2 ≤ (reLo : ℝ) ^ 2 + (ayLo : ℝ) ^ 2 := by
              have : normLo * normLo ≤ reLo * reLo + ayLo * ayLo := hnormLo_sq
              have hc : ((normLo * normLo : ℕ) : ℝ) ≤ ((reLo * reLo + ayLo * ayLo : ℕ) : ℝ) :=
                Nat.cast_le.mpr this
              push_cast at hc; nlinarith
            calc
              (normLo : ℝ) ^ 2 / (tailScale : ℝ) ^ 2
                  ≤ ((reLo : ℝ) ^ 2 + (ayLo : ℝ) ^ 2) / (tailScale : ℝ) ^ 2 :=
                    div_le_div_of_nonneg_right hnsq (by positivity)
              _ = ((reLo : ℝ) / (tailScale : ℝ)) ^ 2 + ((ayLo : ℝ) / (tailScale : ℝ)) ^ 2 := by ring
              _ ≤ ζ.re ^ 2 + |ζ.im| ^ 2 := add_le_add hre2 him2
          have hnorm_pos : 0 < ‖ζ‖ := lt_of_lt_of_le (by positivity) hnorm_lo
          have hnorm_hi : ‖ζ‖ ≤ (normHi : ℝ) / (tailScale : ℝ) := by
            have hn2_le : ‖ζ‖ ^ 2 ≤ (n2HiS : ℝ) / (tailScale : ℝ) := by
              rw [hnorm_sq_eq]
              have hre2 : ζ.re ^ 2 ≤ (((wc + wr : ℕ) : ℝ) / (tailScale : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (le_of_lt hζ_re_pos) hζ_re_hi 2
              have him2 : |ζ.im| ^ 2 ≤ (((wsAbs + wr : ℕ) : ℝ) / (tailScale : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hζ_im_hi 2
              let rawN2 := (wc + wr) * (wc + wr) + (wsAbs + wr) * (wsAbs + wr)
              have h1' : ζ.re ^ 2 + |ζ.im| ^ 2 ≤ ((rawN2 : ℝ) / (tailScale : ℝ)) / (tailScale : ℝ) := by
                have halg : (((wc + wr : ℕ) : ℝ) / (tailScale : ℝ)) ^ 2 +
                    (((wsAbs + wr : ℕ) : ℝ) / (tailScale : ℝ)) ^ 2 =
                    ((rawN2 : ℝ) / (tailScale : ℝ)) / (tailScale : ℝ) := by
                  dsimp [rawN2]; push_cast; ring
                linarith
              have h2' : (rawN2 : ℝ) / (tailScale : ℝ) ≤ (n2HiS : ℝ) := by
                dsimp [n2HiS]
                rw [Nat.shiftRight_eq_div_pow, show 2 ^ 30 = tailScale by rfl]
                have hc : 0x3fffffff + rawN2 = rawN2 + tailScale - 1 := by unfold tailScale; omega
                rw [hc]; exact real_div_le_nat_ceil_div tailScale_pos
              exact h1'.trans (div_le_div_of_nonneg_right h2' (le_of_lt hS))
            have hsq_hi : ‖ζ‖ ^ 2 ≤ ((normHi : ℝ) / (tailScale : ℝ)) ^ 2 := by
              calc
                ‖ζ‖ ^ 2 ≤ (n2HiS : ℝ) / (tailScale : ℝ) := hn2_le
                _ = ((n2HiS * tailScale : ℕ) : ℝ) / (tailScale : ℝ) ^ 2 := by
                      push_cast; field_simp [ne_of_gt hS]
                _ ≤ ((normHi * normHi : ℕ) : ℝ) / (tailScale : ℝ) ^ 2 :=
                      div_le_div_of_nonneg_right (Nat.cast_le.mpr hnormHi_sq) (by positivity)
                _ = ((normHi : ℝ) / (tailScale : ℝ)) ^ 2 := by push_cast; ring
            have := Real.sqrt_le_sqrt hsq_hi
            rwa [Real.sqrt_sq (norm_nonneg ζ), Real.sqrt_sq (by positivity)] at this
          have hsqrt_ratio : √(‖ζ‖ / ζ.re) ≤ (sqRatio : ℝ) / (tailScale : ℝ) := by
            have hrat_le : ‖ζ‖ / ζ.re ≤ (ratioHi : ℝ) / (tailScale : ℝ) := by
              calc
                ‖ζ‖ / ζ.re ≤ ((normHi : ℝ) / (tailScale : ℝ)) / ((reLo : ℝ) / (tailScale : ℝ)) :=
                      div_le_div₀ (by positivity) hnorm_hi (by positivity) hζ_re_lo
                _ = (((normHi * tailScale : ℕ) : ℝ) / (reLo : ℝ)) / (tailScale : ℝ) := by
                      push_cast; field_simp [ne_of_gt hS]
                _ ≤ (ratioHi : ℝ) / (tailScale : ℝ) :=
                      div_le_div_of_nonneg_right (real_div_le_nat_ceil_div hreLo_pos) (le_of_lt hS)
            have hrat_sq : ‖ζ‖ / ζ.re ≤ ((sqRatio : ℝ) / (tailScale : ℝ)) ^ 2 := by
              calc
                ‖ζ‖ / ζ.re ≤ (ratioHi : ℝ) / (tailScale : ℝ) := hrat_le
                _ = ((ratioHi * tailScale : ℕ) : ℝ) / (tailScale : ℝ) ^ 2 := by
                      push_cast; field_simp [ne_of_gt hS]
                _ ≤ ((sqRatio * sqRatio : ℕ) : ℝ) / (tailScale : ℝ) ^ 2 :=
                      div_le_div_of_nonneg_right (Nat.cast_le.mpr hsqRatio_sq) (by positivity)
                _ = ((sqRatio : ℝ) / (tailScale : ℝ)) ^ 2 := by push_cast; ring
            exact (Real.sqrt_le_iff).mpr ⟨by positivity, hrat_sq⟩
          let invSum := (0x1000000000000000 + normLo - 1) / normLo +
            (0x1000000000000000 + reLo - 1) / reLo
          have hinv_le : ‖ζ‖⁻¹ + (ζ.re)⁻¹ ≤ (invSum : ℝ) / (tailScale : ℝ) := by
            have hS2 : ((0x1000000000000000 : ℕ) : ℝ) = (tailScale : ℝ) * (tailScale : ℝ) := by
              unfold tailScale; norm_num
            have hi1 : ‖ζ‖⁻¹ ≤ (((0x1000000000000000 + normLo - 1) / normLo : ℕ) : ℝ) / (tailScale : ℝ) := by
              have h1a : ‖ζ‖⁻¹ ≤ (tailScale : ℝ) / (normLo : ℝ) := by
                have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (normLo : ℝ) / (tailScale : ℝ)) hnorm_lo
                simpa [one_div] using this
              have h1b : (tailScale : ℝ) / (normLo : ℝ) =
                  (((0x1000000000000000 : ℕ) : ℝ) / (normLo : ℝ)) / (tailScale : ℝ) := by
                rw [hS2]; field_simp [ne_of_gt hS]
              exact h1a.trans (h1b.le.trans
                (div_le_div_of_nonneg_right (real_div_le_nat_ceil_div hnormLo_pos) (le_of_lt hS)))
            have hi2 : (ζ.re)⁻¹ ≤ (((0x1000000000000000 + reLo - 1) / reLo : ℕ) : ℝ) / (tailScale : ℝ) := by
              have h2a : (ζ.re)⁻¹ ≤ (tailScale : ℝ) / (reLo : ℝ) := by
                have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (reLo : ℝ) / (tailScale : ℝ)) hζ_re_lo
                simpa [one_div] using this
              have h2b : (tailScale : ℝ) / (reLo : ℝ) =
                  (((0x1000000000000000 : ℕ) : ℝ) / (reLo : ℝ)) / (tailScale : ℝ) := by
                rw [hS2]; field_simp [ne_of_gt hS]
              exact h2a.trans (h2b.le.trans
                (div_le_div_of_nonneg_right (real_div_le_nat_ceil_div hreLo_pos) (le_of_lt hS)))
            dsimp only [invSum]; push_cast; rw [add_div]; linarith
          let pwFn (j : ℕ) : ℕ :=
            match j with
            | 0 => tailScale
            | 1 => invSum
            | 2 => tailMulHi invSum invSum
            | 3 => tailMulHi (tailMulHi invSum invSum) invSum
            | _ => tailMulHi (tailMulHi invSum invSum) (tailMulHi invSum invSum)
          have hpw_le : (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ k ≤ (pwFn k : ℝ) / (tailScale : ℝ) := by
            have hnn : 0 ≤ ‖ζ‖⁻¹ + (ζ.re)⁻¹ := by positivity
            have h2p : (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ 2 ≤ (tailMulHi invSum invSum : ℝ) / (tailScale : ℝ) := by
              rw [sq]; exact tailMulHi_sound hnn hnn hinv_le hinv_le
            interval_cases k
            · change (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ 0 ≤ (tailScale : ℝ) / (tailScale : ℝ)
              rw [pow_zero, div_self (ne_of_gt hS)]
            · change (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ 1 ≤ (invSum : ℝ) / (tailScale : ℝ)
              rw [pow_one]; exact hinv_le
            · change (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ 2 ≤ (tailMulHi invSum invSum : ℝ) / (tailScale : ℝ)
              exact h2p
            · change (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ 3 ≤
                (tailMulHi (tailMulHi invSum invSum) invSum : ℝ) / (tailScale : ℝ)
              rw [show (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ 3 = (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ 2 * (‖ζ‖⁻¹ + (ζ.re)⁻¹) by ring]
              exact tailMulHi_sound (by positivity) hnn h2p hinv_le
            · change (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ 4 ≤
                (tailMulHi (tailMulHi invSum invSum) (tailMulHi invSum invSum) : ℝ) / (tailScale : ℝ)
              rw [show (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ 4 = (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ 2 * (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ 2 by ring]
              exact tailMulHi_sound (by positivity) (by positivity) h2p h2p
          let odfFn (j : ℕ) : ℕ := match j with | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 15 | _ => 105
          have hodf_eq : oddDoubleFact k = odfFn k := by
            interval_cases k <;> rfl
          have hprod_le : √(‖ζ‖ / ζ.re) * (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ k ≤
              (tailMulHi sqRatio (pwFn k) : ℝ) / (tailScale : ℝ) :=
            tailMulHi_sound (Real.sqrt_nonneg _) (by positivity) hsqrt_ratio hpw_le
          refine ⟨hζ_re_pos, ?_⟩
          change ((odfFn k * tailMulHi sqRatio (pwFn k) + ((1 <<< k) - 1)) >>> k) = gOut at hg
          rw [← hg]
          unfold gaussian1DMajorant
          rw [hodf_eq]
          have hshift : (((odfFn k * tailMulHi sqRatio (pwFn k) + ((1 <<< k) - 1)) >>> k : ℕ) : ℝ) =
              (((odfFn k * tailMulHi sqRatio (pwFn k) + 2 ^ k - 1) / 2 ^ k : ℕ) : ℝ) := by
            congr 1
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
            congr 1
            have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
            omega
          rw [hshift]
          calc
            ((odfFn k : ℝ) / (2 : ℝ) ^ k) * √(‖ζ‖ / ζ.re) * (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ k
                = ((odfFn k : ℝ) / (2 : ℝ) ^ k) * (√(‖ζ‖ / ζ.re) * (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ k) := by ring
            _ ≤ ((odfFn k : ℝ) / (2 : ℝ) ^ k) * ((tailMulHi sqRatio (pwFn k) : ℝ) / (tailScale : ℝ)) :=
                  mul_le_mul_of_nonneg_left hprod_le (by positivity)
            _ = (((odfFn k * tailMulHi sqRatio (pwFn k) : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) / (tailScale : ℝ) := by
                  push_cast; ring
            _ ≤ (((odfFn k * tailMulHi sqRatio (pwFn k) + 2 ^ k - 1) / 2 ^ k : ℕ) : ℝ) / (tailScale : ℝ) :=
                  div_le_div_of_nonneg_right
                    (real_div_le_nat_ceil_div (Nat.pow_pos (by decide : 0 < 2))) (le_of_lt hS)

private lemma auxIndexCount_cons_local {s : ℕ} (i₀ : Fin 4) (ι : Fin s → Fin 4) (i : Fin 4) :
    auxIndexCount (Fin.cons i₀ ι) i = auxIndexCount ι i + if i₀ = i then 1 else 0 := by
  unfold auxIndexCount
  rw [Fin.card_filter_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases h : i₀ = i <;> simp [h, Nat.add_comm]

lemma auxDensityMajorant_four_eq (D : ℕ → ℝ) :
    auxDensityMajorant 4 0 D = D 0 ^ 4 ∧
    auxDensityMajorant 4 1 D = 4 * (D 1 * D 0 ^ 3) ∧
    auxDensityMajorant 4 2 D = 4 * (D 2 * D 0 ^ 3) + 12 * (D 1 ^ 2 * D 0 ^ 2) ∧
    auxDensityMajorant 4 3 D =
      4 * (D 3 * D 0 ^ 3) + 36 * ((D 2 * D 1) * D 0 ^ 2) + 24 * (D 1 ^ 3 * D 0) ∧
    auxDensityMajorant 4 4 D =
      4 * (D 4 * D 0 ^ 3) + 48 * ((D 3 * D 1) * D 0 ^ 2) +
        36 * (D 2 ^ 2 * D 0 ^ 2) + 144 * ((D 2 * D 1 ^ 2) * D 0) + 24 * D 1 ^ 4 := by
  let stepF (g : (Fin 4 → ℕ) → ℝ) (c : Fin 4 → ℕ) : ℝ :=
    ∑ i₀ : Fin 4, g (fun i => c i + if i₀ = i then 1 else 0)
  let P : (Fin 4 → ℕ) → ℝ := fun c => ∏ i : Fin 4, D (c i)
  have hrec : ∀ (s : ℕ) (f : (Fin 4 → ℕ) → ℝ),
      (∑ ι : Fin (s + 1) → Fin 4, f (fun i => auxIndexCount ι i)) =
        ∑ ι' : Fin s → Fin 4, stepF f (fun i => auxIndexCount ι' i) := by
    intro s f
    dsimp only [stepF]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s + 1) => Fin 4)), Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun ι' _ => Finset.sum_congr rfl fun i₀ _ => ?_
    congr 1; ext i; exact auxIndexCount_cons_local i₀ ι' i
  have hcnt0 : ∀ i : Fin 4, auxIndexCount (Fin.elim0 : Fin 0 → Fin 4) i = 0 := fun i => by
    unfold auxIndexCount; simp
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have hs0 : auxDensityMajorant 4 0 D = D 0 ^ 4 := by
    unfold auxDensityMajorant
    rw [Fintype.sum_subsingleton _ Fin.elim0]
    simp only [Fin.prod_univ_four, hcnt0]; ring
  have hs1 : auxDensityMajorant 4 1 D = 4 * (D 1 * D 0 ^ 3) := by
    unfold auxDensityMajorant
    change ∑ ι : Fin 1 → Fin 4, P (fun i => auxIndexCount ι i) = _
    rw [hrec 0 P, Fintype.sum_subsingleton _ Fin.elim0]
    dsimp only [stepF, P]
    simp only [Fin.sum_univ_four, Fin.prod_univ_four, hcnt0, ↓reduceIte,
      h01, h02, h03, h12, h13, h23,
      Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13, Ne.symm h23]
    ring
  have hs2 : auxDensityMajorant 4 2 D = 4 * (D 2 * D 0 ^ 3) + 12 * (D 1 ^ 2 * D 0 ^ 2) := by
    unfold auxDensityMajorant
    change ∑ ι : Fin 2 → Fin 4, P (fun i => auxIndexCount ι i) = _
    rw [hrec 1 P, hrec 0 (stepF P), Fintype.sum_subsingleton _ Fin.elim0]
    dsimp only [stepF, P]
    simp only [Fin.sum_univ_four, Fin.prod_univ_four, hcnt0, ↓reduceIte,
      h01, h02, h03, h12, h13, h23,
      Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13, Ne.symm h23]
    ring
  have hs3 : auxDensityMajorant 4 3 D =
      4 * (D 3 * D 0 ^ 3) + 36 * ((D 2 * D 1) * D 0 ^ 2) + 24 * (D 1 ^ 3 * D 0) := by
    unfold auxDensityMajorant
    change ∑ ι : Fin 3 → Fin 4, P (fun i => auxIndexCount ι i) = _
    rw [hrec 2 P, hrec 1 (stepF P), hrec 0 (stepF (stepF P)), Fintype.sum_subsingleton _ Fin.elim0]
    dsimp only [stepF, P]
    simp only [Fin.sum_univ_four, Fin.prod_univ_four, hcnt0, ↓reduceIte,
      h01, h02, h03, h12, h13, h23,
      Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13, Ne.symm h23]
    ring
  have hs4 : auxDensityMajorant 4 4 D =
      4 * (D 4 * D 0 ^ 3) + 48 * ((D 3 * D 1) * D 0 ^ 2) +
        36 * (D 2 ^ 2 * D 0 ^ 2) + 144 * ((D 2 * D 1 ^ 2) * D 0) + 24 * D 1 ^ 4 := by
    unfold auxDensityMajorant
    change ∑ ι : Fin 4 → Fin 4, P (fun i => auxIndexCount ι i) = _
    rw [hrec 3 P, hrec 2 (stepF P), hrec 1 (stepF (stepF P)), hrec 0 (stepF (stepF (stepF P))),
      Fintype.sum_subsingleton _ Fin.elim0]
    dsimp only [stepF, P]
    simp only [Fin.sum_univ_four, Fin.prod_univ_four, hcnt0, ↓reduceIte,
      h01, h02, h03, h12, h13, h23,
      Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13, Ne.symm h23]
    ring
  exact ⟨hs0, hs1, hs2, hs3, hs4⟩

private lemma pairDensityMajorant_bounds {gp0 gp1 gp2 gp3 gp4 gm0 gm1 gm2 gm3 gm4 : ℕ}
    {z : ℂ} (hz : |z.re| < 1)
    (hgp0 : gaussian1DMajorant 0 (1 + z) ≤ (gp0 : ℝ) / (tailScale : ℝ))
    (hgp1 : gaussian1DMajorant 1 (1 + z) ≤ (gp1 : ℝ) / (tailScale : ℝ))
    (hgp2 : gaussian1DMajorant 2 (1 + z) ≤ (gp2 : ℝ) / (tailScale : ℝ))
    (hgp3 : gaussian1DMajorant 3 (1 + z) ≤ (gp3 : ℝ) / (tailScale : ℝ))
    (hgp4 : gaussian1DMajorant 4 (1 + z) ≤ (gp4 : ℝ) / (tailScale : ℝ))
    (hgm0 : gaussian1DMajorant 0 (1 - z) ≤ (gm0 : ℝ) / (tailScale : ℝ))
    (hgm1 : gaussian1DMajorant 1 (1 - z) ≤ (gm1 : ℝ) / (tailScale : ℝ))
    (hgm2 : gaussian1DMajorant 2 (1 - z) ≤ (gm2 : ℝ) / (tailScale : ℝ))
    (hgm3 : gaussian1DMajorant 3 (1 - z) ≤ (gm3 : ℝ) / (tailScale : ℝ))
    (hgm4 : gaussian1DMajorant 4 (1 - z) ≤ (gm4 : ℝ) / (tailScale : ℝ)) :
    pairDensityMajorant 0 z ≤ (tailMulHi gp0 gm0 : ℝ) / (tailScale : ℝ) ∧
    pairDensityMajorant 1 z ≤
      ((tailMulHi gp0 gm1 + tailMulHi gp1 gm0 : ℕ) : ℝ) / (tailScale : ℝ) ∧
    pairDensityMajorant 2 z ≤
      ((tailMulHi gp0 gm2 + 2 * tailMulHi gp1 gm1 + tailMulHi gp2 gm0 : ℕ) : ℝ) / (tailScale : ℝ) ∧
    pairDensityMajorant 3 z ≤
      ((tailMulHi gp0 gm3 + 3 * tailMulHi gp1 gm2 + 3 * tailMulHi gp2 gm1 + tailMulHi gp3 gm0 : ℕ) : ℝ) /
        (tailScale : ℝ) ∧
    pairDensityMajorant 4 z ≤
      ((tailMulHi gp0 gm4 + 4 * tailMulHi gp1 gm3 + 6 * tailMulHi gp2 gm2 +
        4 * tailMulHi gp3 gm1 + tailMulHi gp4 gm0 : ℕ) : ℝ) / (tailScale : ℝ) := by
  rcases abs_lt.mp hz with ⟨hlo, hhi⟩
  have hp_re : 0 < (1 + z).re := by simp; linarith
  have hm_re : 0 < (1 - z).re := by simp; linarith
  have np : ∀ k, 0 ≤ gaussian1DMajorant k (1 + z) := fun k => gaussian1DMajorant_nonneg k hp_re
  have nm : ∀ k, 0 ≤ gaussian1DMajorant k (1 - z) := fun k => gaussian1DMajorant_nonneg k hm_re
  have t00 := tailMulHi_sound (np 0) (nm 0) hgp0 hgm0
  have t01 := tailMulHi_sound (np 0) (nm 1) hgp0 hgm1
  have t10 := tailMulHi_sound (np 1) (nm 0) hgp1 hgm0
  have t02 := tailMulHi_sound (np 0) (nm 2) hgp0 hgm2
  have t11 := tailMulHi_sound (np 1) (nm 1) hgp1 hgm1
  have t20 := tailMulHi_sound (np 2) (nm 0) hgp2 hgm0
  have t03 := tailMulHi_sound (np 0) (nm 3) hgp0 hgm3
  have t12 := tailMulHi_sound (np 1) (nm 2) hgp1 hgm2
  have t21 := tailMulHi_sound (np 2) (nm 1) hgp2 hgm1
  have t30 := tailMulHi_sound (np 3) (nm 0) hgp3 hgm0
  have t04 := tailMulHi_sound (np 0) (nm 4) hgp0 hgm4
  have t13 := tailMulHi_sound (np 1) (nm 3) hgp1 hgm3
  have t22 := tailMulHi_sound (np 2) (nm 2) hgp2 hgm2
  have t31 := tailMulHi_sound (np 3) (nm 1) hgp3 hgm1
  have t40 := tailMulHi_sound (np 4) (nm 0) hgp4 hgm0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold pairDensityMajorant
    simp only [zero_add, Finset.sum_range_one, Nat.choose_self, Nat.cast_one, one_mul]
    exact t00
  · unfold pairDensityMajorant; simp [Finset.sum_range_succ]; rw [add_div]; linarith
  · unfold pairDensityMajorant
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have c0 : (Nat.choose 2 0 : ℝ) = 1 := by norm_num
    have c1 : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
    have c2 : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
    rw [c0, c1, c2]; push_cast; simp only [add_div, mul_div_assoc]; linarith
  · unfold pairDensityMajorant
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have c0 : (Nat.choose 3 0 : ℝ) = 1 := by norm_num
    have c1 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num
    have c2 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
    have c3 : (Nat.choose 3 3 : ℝ) = 1 := by norm_num
    rw [c0, c1, c2, c3]; push_cast; simp only [add_div, mul_div_assoc]; linarith
  · unfold pairDensityMajorant
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have c0 : (Nat.choose 4 0 : ℝ) = 1 := by norm_num
    have c1 : (Nat.choose 4 1 : ℝ) = 4 := by norm_num
    have c2 : (Nat.choose 4 2 : ℝ) = 6 := by exact_mod_cast (by decide : Nat.choose 4 2 = 6)
    have c3 : (Nat.choose 4 3 : ℝ) = 4 := by norm_num
    have c4 : (Nat.choose 4 4 : ℝ) = 1 := by norm_num
    rw [c0, c1, c2, c3, c4]; push_cast; simp only [add_div, mul_div_assoc]; linarith

private lemma auxDensityMajorant_four_bounds {d0 d1 d2 d3_ d4 : ℕ}
    {D : ℕ → ℝ} (hD_nn : ∀ k, 0 ≤ D k)
    (hd0 : D 0 ≤ (d0 : ℝ) / (tailScale : ℝ))
    (hd1 : D 1 ≤ (d1 : ℝ) / (tailScale : ℝ))
    (hd2 : D 2 ≤ (d2 : ℝ) / (tailScale : ℝ))
    (hd3 : D 3 ≤ (d3_ : ℝ) / (tailScale : ℝ))
    (hd4 : D 4 ≤ (d4 : ℝ) / (tailScale : ℝ)) :
    let d0_2 := tailMulHi d0 d0
    let d0_3 := tailMulHi d0_2 d0
    let d0_4 := tailMulHi d0_2 d0_2
    let d1_2 := tailMulHi d1 d1
    let d1_3 := tailMulHi d1_2 d1
    let d1_4 := tailMulHi d1_2 d1_2
    let d2_2 := tailMulHi d2 d2
    auxDensityMajorant 4 0 D ≤ (d0_4 : ℝ) / (tailScale : ℝ) ∧
    auxDensityMajorant 4 1 D ≤ ((4 * tailMulHi d1 d0_3 : ℕ) : ℝ) / (tailScale : ℝ) ∧
    auxDensityMajorant 4 2 D ≤
      ((4 * tailMulHi d2 d0_3 + 12 * tailMulHi d1_2 d0_2 : ℕ) : ℝ) / (tailScale : ℝ) ∧
    auxDensityMajorant 4 3 D ≤
      ((4 * tailMulHi d3_ d0_3 + 36 * tailMulHi (tailMulHi d2 d1) d0_2 +
        24 * tailMulHi d1_3 d0 : ℕ) : ℝ) / (tailScale : ℝ) ∧
    auxDensityMajorant 4 4 D ≤
      ((4 * tailMulHi d4 d0_3 + 48 * tailMulHi (tailMulHi d3_ d1) d0_2 +
        36 * tailMulHi d2_2 d0_2 + 144 * tailMulHi (tailMulHi d2 d1_2) d0 +
        24 * d1_4 : ℕ) : ℝ) / (tailScale : ℝ) := by
  rcases auxDensityMajorant_four_eq D with ⟨e0, e1, e2, e3, e4⟩
  let d0_2 := tailMulHi d0 d0
  let d0_3 := tailMulHi d0_2 d0
  let d0_4 := tailMulHi d0_2 d0_2
  let d1_2 := tailMulHi d1 d1
  let d1_3 := tailMulHi d1_2 d1
  let d1_4 := tailMulHi d1_2 d1_2
  let d2_2 := tailMulHi d2 d2
  have h0_2 : D 0 ^ 2 ≤ (d0_2 : ℝ) / (tailScale : ℝ) := by
    rw [sq]; exact tailMulHi_sound (hD_nn 0) (hD_nn 0) hd0 hd0
  have h0_3 : D 0 ^ 3 ≤ (d0_3 : ℝ) / (tailScale : ℝ) := by
    rw [show D 0 ^ 3 = D 0 ^ 2 * D 0 by ring]
    exact tailMulHi_sound (sq_nonneg _) (hD_nn 0) h0_2 hd0
  have h0_4 : D 0 ^ 4 ≤ (d0_4 : ℝ) / (tailScale : ℝ) := by
    rw [show D 0 ^ 4 = D 0 ^ 2 * D 0 ^ 2 by ring]
    exact tailMulHi_sound (sq_nonneg _) (sq_nonneg _) h0_2 h0_2
  have h1_2 : D 1 ^ 2 ≤ (d1_2 : ℝ) / (tailScale : ℝ) := by
    rw [sq]; exact tailMulHi_sound (hD_nn 1) (hD_nn 1) hd1 hd1
  have h1_3 : D 1 ^ 3 ≤ (d1_3 : ℝ) / (tailScale : ℝ) := by
    rw [show D 1 ^ 3 = D 1 ^ 2 * D 1 by ring]
    exact tailMulHi_sound (sq_nonneg _) (hD_nn 1) h1_2 hd1
  have h1_4 : D 1 ^ 4 ≤ (d1_4 : ℝ) / (tailScale : ℝ) := by
    rw [show D 1 ^ 4 = D 1 ^ 2 * D 1 ^ 2 by ring]
    exact tailMulHi_sound (sq_nonneg _) (sq_nonneg _) h1_2 h1_2
  have h2_2 : D 2 ^ 2 ≤ (d2_2 : ℝ) / (tailScale : ℝ) := by
    rw [sq]; exact tailMulHi_sound (hD_nn 2) (hD_nn 2) hd2 hd2
  have h21 : D 2 * D 1 ≤ (tailMulHi d2 d1 : ℝ) / (tailScale : ℝ) :=
    tailMulHi_sound (hD_nn 2) (hD_nn 1) hd2 hd1
  have h31 : D 3 * D 1 ≤ (tailMulHi d3_ d1 : ℝ) / (tailScale : ℝ) :=
    tailMulHi_sound (hD_nn 3) (hD_nn 1) hd3 hd1
  have h2_12 : D 2 * D 1 ^ 2 ≤ (tailMulHi d2 d1_2 : ℝ) / (tailScale : ℝ) :=
    tailMulHi_sound (hD_nn 2) (sq_nonneg _) hd2 h1_2
  have m1_03 := tailMulHi_sound (hD_nn 1) (pow_nonneg (hD_nn 0) 3) hd1 h0_3
  have m2_03 := tailMulHi_sound (hD_nn 2) (pow_nonneg (hD_nn 0) 3) hd2 h0_3
  have m12_02 := tailMulHi_sound (sq_nonneg _) (sq_nonneg _) h1_2 h0_2
  have m3_03 := tailMulHi_sound (hD_nn 3) (pow_nonneg (hD_nn 0) 3) hd3 h0_3
  have m21_02 := tailMulHi_sound (mul_nonneg (hD_nn 2) (hD_nn 1)) (sq_nonneg _) h21 h0_2
  have m13_0 := tailMulHi_sound (pow_nonneg (hD_nn 1) 3) (hD_nn 0) h1_3 hd0
  have m4_03 := tailMulHi_sound (hD_nn 4) (pow_nonneg (hD_nn 0) 3) hd4 h0_3
  have m31_02 := tailMulHi_sound (mul_nonneg (hD_nn 3) (hD_nn 1)) (sq_nonneg _) h31 h0_2
  have m22_02 := tailMulHi_sound (sq_nonneg _) (sq_nonneg _) h2_2 h0_2
  have m212_0 := tailMulHi_sound (mul_nonneg (hD_nn 2) (sq_nonneg _)) (hD_nn 0) h2_12 hd0
  dsimp only []
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e0]; exact h0_4
  · rw [e1]; push_cast; rw [mul_div_assoc]; linarith
  · rw [e2]; push_cast; simp only [add_div, mul_div_assoc]; linarith
  · rw [e3]; push_cast; simp only [add_div, mul_div_assoc]; linarith
  · rw [e4]; push_cast; simp only [add_div, mul_div_assoc]; linarith

private def panelTheta (i : Fin 193) : ℝ :=
  if i.1 = 192 then π / 2
  else ((i.1 * 15707960 : ℕ) : ℝ) / 1920000000

private lemma panelTheta_zero : panelTheta 0 = 0 := by
  simp [panelTheta]

private lemma panelTheta_last : panelTheta (Fin.last 192) = π / 2 := by
  simp [panelTheta, Fin.last]

private lemma panelTheta_mono (i : Fin 192) : panelTheta i.castSucc ≤ panelTheta i.succ := by
  unfold panelTheta
  have hi : i.1 < 192 := i.2
  have hcs : i.castSucc.1 ≠ 192 := by simp; omega
  rw [ite_eq_right hcs]
  by_cases hs : i.succ.1 = 192
  · rw [ite_eq_left hs]
    have hpi : (31415926 / 10000000 : ℝ) < π := by linarith [Real.pi_gt_d20]
    have hi191 : i.1 ≤ 191 := by omega
    have hcast : ((i.1 * 15707960 : ℕ) : ℝ) ≤ (191 * 15707960 : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right 15707960 hi191
    dsimp [Fin.castSucc] at hcast ⊢
    linarith
  · rw [ite_eq_right hs]
    dsimp [Fin.castSucc, Fin.succ]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact_mod_cast Nat.mul_le_mul_right 15707960 (Nat.le_succ i.1)

private lemma pop_panel_guard {α : Type} {c : Bool} {rest : Bool × α} {zeroVal : α}
    (h : (if c then (false, zeroVal) else rest).1 = true) :
    c = false ∧ rest.1 = true ∧ (if c then (false, zeroVal) else rest) = rest := by
  cases c with
  | true => simp at h
  | false => exact ⟨rfl, h, rfl⟩

private def outerBpFromG1d
    (gp0 gp1 gp2 gp3 gp4 gm0 gm1 gm2 gm3 gm4
     hp0 hp1 hp2 hp3 hp4 hm0 hm1 hm2 hm3 hm4 : ℕ) : ℕ :=
  let pa0 := tailMulHi gp0 gm0
  let pa1 := tailMulHi gp0 gm1 + tailMulHi gp1 gm0
  let pa2 := tailMulHi gp0 gm2 + 2 * tailMulHi gp1 gm1 + tailMulHi gp2 gm0
  let pa3 := tailMulHi gp0 gm3 + 3 * tailMulHi gp1 gm2 + 3 * tailMulHi gp2 gm1 + tailMulHi gp3 gm0
  let pa4 := tailMulHi gp0 gm4 + 4 * tailMulHi gp1 gm3 + 6 * tailMulHi gp2 gm2 +
    4 * tailMulHi gp3 gm1 + tailMulHi gp4 gm0
  let d0 := tailMulHi hp0 hm0
  let d1 := tailMulHi hp0 hm1 + tailMulHi hp1 hm0
  let d2 := tailMulHi hp0 hm2 + 2 * tailMulHi hp1 hm1 + tailMulHi hp2 hm0
  let d3_ := tailMulHi hp0 hm3 + 3 * tailMulHi hp1 hm2 + 3 * tailMulHi hp2 hm1 + tailMulHi hp3 hm0
  let d4 := tailMulHi hp0 hm4 + 4 * tailMulHi hp1 hm3 + 6 * tailMulHi hp2 hm2 +
    4 * tailMulHi hp3 hm1 + tailMulHi hp4 hm0
  let d0_2 := tailMulHi d0 d0; let d0_3 := tailMulHi d0_2 d0; let d0_4 := tailMulHi d0_2 d0_2
  let d1_2 := tailMulHi d1 d1; let d1_3 := tailMulHi d1_2 d1; let d1_4 := tailMulHi d1_2 d1_2
  let d2_2 := tailMulHi d2 d2
  let aux0 := d0_4
  let aux1 := 4 * tailMulHi d1 d0_3
  let aux2 := 4 * tailMulHi d2 d0_3 + 12 * tailMulHi d1_2 d0_2
  let aux3 := 4 * tailMulHi d3_ d0_3 + 36 * tailMulHi (tailMulHi d2 d1) d0_2 + 24 * tailMulHi d1_3 d0
  let aux4 := 4 * tailMulHi d4 d0_3 + 48 * tailMulHi (tailMulHi d3_ d1) d0_2 +
    36 * tailMulHi d2_2 d0_2 + 144 * tailMulHi (tailMulHi d2 d1_2) d0 + 24 * d1_4
  let mOut (paV auxV : ℕ) := tailMulHi piDivTwoHiS (tailMulHi paV auxV)
  fdb4Nat
    (mOut pa1 aux0) (mOut pa0 aux1)
    (mOut pa2 aux0) (mOut pa1 aux1) (mOut pa0 aux2)
    (mOut pa3 aux0) (mOut pa2 aux1) (mOut pa1 aux2) (mOut pa0 aux3)
    (mOut pa4 aux0) (mOut pa3 aux1) (mOut pa2 aux2) (mOut pa1 aux3) (mOut pa0 aux4)

private lemma panel_outer_branch_sound
    {acSign acMag asMag radA c1Off s1Off radB : ℕ}
    {a b : ℂ} (ha_lt : ‖a‖ < 1) (hb_lt : ‖b‖ < 1)
    (ha_re : |(tailScale : ℝ) * a.re - (signedFromSignMag acSign acMag : ℝ)| ≤ (radA : ℝ))
    (ha_im : |(tailScale : ℝ) * |a.im| - (asMag : ℝ)| ≤ (radA : ℝ))
    (hacSign : acSign ≤ 1)
    (hb_re : |(tailScale : ℝ) * (-b).re - (((c1Off : ℤ) - (csrOff : ℤ) : ℤ) : ℝ)| ≤ (radB : ℝ))
    (hb_im : |(tailScale : ℝ) * |b.im| -
      ((if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off : ℕ) : ℝ)| ≤ (radB : ℝ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ)
    (ha_def : a = evalComplexPoly pengPreprocessorPoly ((r : ℂ) * circleExp θ))
    (hb_def : b = -((r : ℂ) * circleExp θ))
    {ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 ok8 ok9
     ok10 ok11 ok12 ok13 ok14 ok15 ok16 ok17 ok18 ok19 : Bool}
    {gp0 gp1 gp2 gp3 gp4 gm0 gm1 gm2 gm3 gm4
     hp0 hp1 hp2 hp3 hp4 hm0 hm1 hm2 hm3 hm4 : ℕ}
    (hac_lt : acMag < tailScale)
    (hg0 : g1dOuterNat 0 (if acSign == 1 then tailScale + acMag else tailScale - acMag) asMag radA = (ok0, gp0))
    (hg1 : g1dOuterNat 1 (if acSign == 1 then tailScale + acMag else tailScale - acMag) asMag radA = (ok1, gp1))
    (hg2 : g1dOuterNat 2 (if acSign == 1 then tailScale + acMag else tailScale - acMag) asMag radA = (ok2, gp2))
    (hg3 : g1dOuterNat 3 (if acSign == 1 then tailScale + acMag else tailScale - acMag) asMag radA = (ok3, gp3))
    (hg4 : g1dOuterNat 4 (if acSign == 1 then tailScale + acMag else tailScale - acMag) asMag radA = (ok4, gp4))
    (hg5 : g1dOuterNat 0 (if acSign == 1 then tailScale - acMag else tailScale + acMag) asMag radA = (ok5, gm0))
    (hg6 : g1dOuterNat 1 (if acSign == 1 then tailScale - acMag else tailScale + acMag) asMag radA = (ok6, gm1))
    (hg7 : g1dOuterNat 2 (if acSign == 1 then tailScale - acMag else tailScale + acMag) asMag radA = (ok7, gm2))
    (hg8 : g1dOuterNat 3 (if acSign == 1 then tailScale - acMag else tailScale + acMag) asMag radA = (ok8, gm3))
    (hg9 : g1dOuterNat 4 (if acSign == 1 then tailScale - acMag else tailScale + acMag) asMag radA = (ok9, gm4))
    (hg10 : g1dOuterNat 0 ((tailScale + csrOff) - c1Off)
      (if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off) radB = (ok10, hp0))
    (hg11 : g1dOuterNat 1 ((tailScale + csrOff) - c1Off)
      (if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off) radB = (ok11, hp1))
    (hg12 : g1dOuterNat 2 ((tailScale + csrOff) - c1Off)
      (if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off) radB = (ok12, hp2))
    (hg13 : g1dOuterNat 3 ((tailScale + csrOff) - c1Off)
      (if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off) radB = (ok13, hp3))
    (hg14 : g1dOuterNat 4 ((tailScale + csrOff) - c1Off)
      (if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off) radB = (ok14, hp4))
    (hg15 : g1dOuterNat 0 ((tailScale + c1Off) - csrOff)
      (if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off) radB = (ok15, hm0))
    (hg16 : g1dOuterNat 1 ((tailScale + c1Off) - csrOff)
      (if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off) radB = (ok16, hm1))
    (hg17 : g1dOuterNat 2 ((tailScale + c1Off) - csrOff)
      (if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off) radB = (ok17, hm2))
    (hg18 : g1dOuterNat 3 ((tailScale + c1Off) - csrOff)
      (if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off) radB = (ok18, hm3))
    (hg19 : g1dOuterNat 4 ((tailScale + c1Off) - csrOff)
      (if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off) radB = (ok19, hm4))
    (hoks : (ok0 && ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && ok8 && ok9 &&
             ok10 && ok11 && ok12 && ok13 && ok14 && ok15 && ok16 && ok17 && ok18 && ok19) = true) :
    ‖radialCircleDeriv (multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly) 4 r θ‖ ≤
      (outerBpFromG1d gp0 gp1 gp2 gp3 gp4 gm0 gm1 gm2 gm3 gm4
        hp0 hp1 hp2 hp3 hp4 hm0 hm1 hm2 hm3 hm4 : ℝ) / (tailScale : ℝ) := by
  unfold outerBpFromG1d
  simp only [Bool.and_eq_true] at hoks
  rcases hoks with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨t0, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩, t8⟩, t9⟩,
    t10⟩, t11⟩, t12⟩, t13⟩, t14⟩, t15⟩, t16⟩, t17⟩, t18⟩, t19⟩
  subst t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  let wcAp := if acSign == 1 then tailScale + acMag else tailScale - acMag
  let wcAm := if acSign == 1 then tailScale - acMag else tailScale + acMag
  let wcBp := (tailScale + csrOff) - c1Off
  let wcBm := (tailScale + c1Off) - csrOff
  let bsMag := if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off
  have h01 : (0 == 1) = false := rfl
  have hwcAp : |(tailScale : ℝ) * (1 + a).re - (wcAp : ℝ)| ≤ (radA : ℝ) := by
    dsimp only [wcAp]
    interval_cases acSign
    · simp only [h01, Bool.false_eq_true, ↓reduceIte, Nat.cast_sub (le_of_lt hac_lt),
        Complex.add_re, Complex.one_re]
      simp only [signedFromSignMag, h01, Bool.false_eq_true, ↓reduceIte,
        Int.cast_neg, Int.cast_natCast, sub_neg_eq_add] at ha_re
      have : (tailScale : ℝ) * (1 + a.re) - ((tailScale : ℝ) - (acMag : ℝ)) =
          (tailScale : ℝ) * a.re + (acMag : ℝ) := by ring
      rwa [this]
    · simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_add, Complex.add_re, Complex.one_re]
      simp only [signedFromSignMag, beq_self_eq_true, ↓reduceIte, Int.cast_natCast] at ha_re
      have : (tailScale : ℝ) * (1 + a.re) - ((tailScale : ℝ) + (acMag : ℝ)) =
          (tailScale : ℝ) * a.re - (acMag : ℝ) := by ring
      rwa [this]
  have hwcAm : |(tailScale : ℝ) * (1 - a).re - (wcAm : ℝ)| ≤ (radA : ℝ) := by
    dsimp only [wcAm]
    interval_cases acSign
    · simp only [h01, Bool.false_eq_true, ↓reduceIte, Nat.cast_add,
        Complex.sub_re, Complex.one_re]
      simp only [signedFromSignMag, h01, Bool.false_eq_true, ↓reduceIte,
        Int.cast_neg, Int.cast_natCast] at ha_re
      have : (tailScale : ℝ) * (1 - a.re) - ((tailScale : ℝ) + (acMag : ℝ)) =
          -((tailScale : ℝ) * a.re - -(acMag : ℝ)) := by ring
      rw [this, abs_neg]; exact ha_re
    · simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_sub (le_of_lt hac_lt),
        Complex.sub_re, Complex.one_re]
      simp only [signedFromSignMag, beq_self_eq_true, ↓reduceIte, Int.cast_natCast] at ha_re
      have : (tailScale : ℝ) * (1 - a.re) - ((tailScale : ℝ) - (acMag : ℝ)) =
          -((tailScale : ℝ) * a.re - (acMag : ℝ)) := by ring
      rw [this, abs_neg]; exact ha_re
  have himAp : |(tailScale : ℝ) * |(1 + a).im| - (asMag : ℝ)| ≤ (radA : ℝ) := by
    rw [Complex.add_im, Complex.one_im, zero_add]; exact ha_im
  have himAm : |(tailScale : ℝ) * |(1 - a).im| - (asMag : ℝ)| ≤ (radA : ℝ) := by
    rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]; exact ha_im
  have hwcBp_le : c1Off ≤ tailScale + csrOff := by
    have hg10' := hg10
    unfold g1dOuterNat at hg10'
    by_cases hc : wcBp ≤ radB + 100000
    · change (if wcBp ≤ radB + 100000 then (false, 0) else _) = (true, hp0) at hg10'
      rw [ite_eq_left hc] at hg10'; cases hg10'
    · dsimp only [wcBp] at hc; omega
  have hwcBm_le : csrOff ≤ tailScale + c1Off := by
    have hg15' := hg15
    unfold g1dOuterNat at hg15'
    by_cases hc : wcBm ≤ radB + 100000
    · change (if wcBm ≤ radB + 100000 then (false, 0) else _) = (true, hm0) at hg15'
      rw [ite_eq_left hc] at hg15'; cases hg15'
    · dsimp only [wcBm] at hc; omega
  have hwcBp : |(tailScale : ℝ) * (1 + b).re - (wcBp : ℝ)| ≤ (radB : ℝ) := by
    have hcast : (wcBp : ℝ) = (tailScale : ℝ) + (csrOff : ℝ) - (c1Off : ℝ) := by
      dsimp only [wcBp]; rw [Nat.cast_sub hwcBp_le, Nat.cast_add]
    rw [hcast, Complex.add_re, Complex.one_re]
    have : (tailScale : ℝ) * (1 + b.re) - ((tailScale : ℝ) + (csrOff : ℝ) - (c1Off : ℝ)) =
        -((tailScale : ℝ) * (-b).re - (((c1Off : ℤ) - (csrOff : ℤ) : ℤ) : ℝ)) := by
      rw [Complex.neg_re]; push_cast; ring
    rw [this, abs_neg]; exact hb_re
  have hwcBm : |(tailScale : ℝ) * (1 - b).re - (wcBm : ℝ)| ≤ (radB : ℝ) := by
    have hcast : (wcBm : ℝ) = (tailScale : ℝ) + (c1Off : ℝ) - (csrOff : ℝ) := by
      dsimp only [wcBm]; rw [Nat.cast_sub hwcBm_le, Nat.cast_add]
    rw [hcast, Complex.sub_re, Complex.one_re]
    have : (tailScale : ℝ) * (1 - b.re) - ((tailScale : ℝ) + (c1Off : ℝ) - (csrOff : ℝ)) =
        (tailScale : ℝ) * (-b).re - (((c1Off : ℤ) - (csrOff : ℤ) : ℤ) : ℝ) := by
      rw [Complex.neg_re]; push_cast; ring
    rw [this]; exact hb_re
  have himBp : |(tailScale : ℝ) * |(1 + b).im| - (bsMag : ℝ)| ≤ (radB : ℝ) := by
    rw [Complex.add_im, Complex.one_im, zero_add]; exact hb_im
  have himBm : |(tailScale : ℝ) * |(1 - b).im| - (bsMag : ℝ)| ≤ (radB : ℝ) := by
    rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]; exact hb_im
  have ha_re_lt : |a.re| < 1 := (Complex.abs_re_le_norm a).trans_lt ha_lt
  have hb_re_lt : |b.re| < 1 := (Complex.abs_re_le_norm b).trans_lt hb_lt
  rcases pairDensityMajorant_bounds ha_re_lt
    (g1dOuterNat_sound (by decide) hg0 hwcAp himAp).2
    (g1dOuterNat_sound (by decide) hg1 hwcAp himAp).2
    (g1dOuterNat_sound (by decide) hg2 hwcAp himAp).2
    (g1dOuterNat_sound (by decide) hg3 hwcAp himAp).2
    (g1dOuterNat_sound (by decide) hg4 hwcAp himAp).2
    (g1dOuterNat_sound (by decide) hg5 hwcAm himAm).2
    (g1dOuterNat_sound (by decide) hg6 hwcAm himAm).2
    (g1dOuterNat_sound (by decide) hg7 hwcAm himAm).2
    (g1dOuterNat_sound (by decide) hg8 hwcAm himAm).2
    (g1dOuterNat_sound (by decide) hg9 hwcAm himAm).2
    with ⟨hpa0, hpa1, hpa2, hpa3, hpa4⟩
  rcases pairDensityMajorant_bounds hb_re_lt
    (g1dOuterNat_sound (by decide) hg10 hwcBp himBp).2
    (g1dOuterNat_sound (by decide) hg11 hwcBp himBp).2
    (g1dOuterNat_sound (by decide) hg12 hwcBp himBp).2
    (g1dOuterNat_sound (by decide) hg13 hwcBp himBp).2
    (g1dOuterNat_sound (by decide) hg14 hwcBp himBp).2
    (g1dOuterNat_sound (by decide) hg15 hwcBm himBm).2
    (g1dOuterNat_sound (by decide) hg16 hwcBm himBm).2
    (g1dOuterNat_sound (by decide) hg17 hwcBm himBm).2
    (g1dOuterNat_sound (by decide) hg18 hwcBm himBm).2
    (g1dOuterNat_sound (by decide) hg19 hwcBm himBm).2
    with ⟨hd0, hd1, hd2, hd3, hd4⟩
  rcases auxDensityMajorant_four_bounds
    (fun k => pairDensityMajorant_nonneg k hb_re_lt) hd0 hd1 hd2 hd3 hd4
    with ⟨haux0, haux1, haux2, haux3, haux4⟩
  let M : ℕ → ℕ → ℝ := fun p s => ‖complexMehlerPartial doublyPeriodicShift p s a b‖
  have hmOut_sound : ∀ {p s paV auxV : ℕ},
      pairDensityMajorant p a ≤ (paV : ℝ) / (tailScale : ℝ) →
      auxDensityMajorant 4 s (fun k => pairDensityMajorant k b) ≤ (auxV : ℝ) / (tailScale : ℝ) →
      M p s ≤ (tailMulHi piDivTwoHiS (tailMulHi paV auxV) : ℝ) / (tailScale : ℝ) := by
    intro p s paV auxV hpaV hauxV
    have h1 := norm_complexMehlerPartial_le_densityMajorant
      measurable_doublyPeriodicShift p s ha_lt hb_lt
    have h2 := tailMulHi_sound
      (pairDensityMajorant_nonneg p ha_re_lt)
      (auxDensityMajorant_nonneg 4 s fun k => pairDensityMajorant_nonneg k hb_re_lt)
      hpaV hauxV
    rw [mul_assoc] at h1
    exact h1.trans (tailMulHi_sound (by positivity)
      (mul_nonneg (pairDensityMajorant_nonneg p ha_re_lt)
        (auxDensityMajorant_nonneg 4 s fun k => pairDensityMajorant_nonneg k hb_re_lt))
      pi_div_two_le_S h2)
  have hch := norm_radialCircleDeriv_four_mehler_le
    measurable_doublyPeriodicShift
    pengPreprocessorPoly_coeff_zero
    polyL1Norm_pengPreprocessorPoly_le_one
    hr0 hr1 θ
    le_rfl le_rfl le_rfl le_rfl
    (M := M) (fun p s _ _ => by dsimp [M]; rw [← ha_def, ← hb_def])
  refine hch.trans ?_
  exact fdb4Nat_sound
    (hmOut_sound hpa1 haux0) (hmOut_sound hpa0 haux1)
    (hmOut_sound hpa2 haux0) (hmOut_sound hpa1 haux1) (hmOut_sound hpa0 haux2)
    (hmOut_sound hpa3 haux0) (hmOut_sound hpa2 haux1) (hmOut_sound hpa1 haux2) (hmOut_sound hpa0 haux3)
    (hmOut_sound hpa4 haux0) (hmOut_sound hpa3 haux1) (hmOut_sound hpa2 haux2) (hmOut_sound hpa1 haux3)
    (hmOut_sound hpa0 haux4)
    (fun _ _ _ _ => norm_nonneg _)

private lemma real_div_le_nat_ceil_div_left {x m predM : ℕ} (hm : 0 < m) (hp : predM + 1 = m) :
    (x : ℝ) / (m : ℝ) ≤ (((predM + x) / m : ℕ) : ℝ) := by
  have heq : predM + x = x + m - 1 := by omega
  rw [heq]
  exact real_div_le_nat_ceil_div hm

private lemma panel_inner_branch_sound
    {acSign acMag asMag radA rnTarget : ℕ}
    (hrn : rnTarget = 164 ∨ rnTarget = 174)
    (_hacSign : acSign ≤ 1)
    {a : ℂ}
    (ha_re : |(tailScale : ℝ) * a.re - (signedFromSignMag acSign acMag : ℝ)| ≤ (radA : ℝ))
    (ha_im : |(tailScale : ℝ) * |a.im| - (asMag : ℝ)| ≤ (radA : ℝ))
    {na2S normAHi : ℕ}
    (hna2 : na2S = (0x3fffffff + ((acMag + radA) * (acMag + radA) + (asMag + radA) * (asMag + radA))) >>> 30)
    (hsq : na2S * tailScale ≤ normAHi * normAHi)
    (hcap : normAHi * 200 ≤ rnTarget * tailScale)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ)
    (ha_def : a = evalComplexPoly pengPreprocessorPoly ((r : ℂ) * circleExp θ)) :
    ‖radialCircleDeriv (multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly) 4 r θ‖ ≤
      (innerFdb4CapS rnTarget : ℝ) / (tailScale : ℝ) := by
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  have hare_ub : |a.re| ≤ ((acMag + radA : ℕ) : ℝ) / (tailScale : ℝ) := by
    rw [le_div_iff₀ hS, mul_comm]
    have habs_sm : |(signedFromSignMag acSign acMag : ℝ)| = (acMag : ℝ) := by
      have := signedFromSignMag_natAbs acSign acMag
      have h1 : (|(signedFromSignMag acSign acMag : ℝ)|) =
          (((signedFromSignMag acSign acMag).natAbs : ℕ) : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h1, this]
    have htri := abs_add_le ((tailScale : ℝ) * a.re - (signedFromSignMag acSign acMag : ℝ))
      (signedFromSignMag acSign acMag : ℝ)
    rw [sub_add_cancel, abs_mul, abs_of_pos hS, habs_sm] at htri
    push_cast; linarith
  have haim_ub : |a.im| ≤ ((asMag + radA : ℕ) : ℝ) / (tailScale : ℝ) := by
    rw [le_div_iff₀ hS, mul_comm]
    rcases abs_le.mp ha_im with ⟨_, hu⟩
    push_cast; linarith
  have hanorm_sq : ‖a‖ ^ 2 ≤ (na2S : ℝ) / (tailScale : ℝ) := by
    have hnsq_eq : ‖a‖ ^ 2 = |a.re| ^ 2 + |a.im| ^ 2 := by
      rw [sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnsq_eq]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hare_ub 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) haim_ub 2
    let raw := (acMag + radA) * (acMag + radA) + (asMag + radA) * (asMag + radA)
    have hsum : |a.re| ^ 2 + |a.im| ^ 2 ≤ ((raw : ℝ) / (tailScale : ℝ)) / (tailScale : ℝ) := by
      have halg : (((acMag + radA : ℕ) : ℝ) / (tailScale : ℝ)) ^ 2 +
          (((asMag + radA : ℕ) : ℝ) / (tailScale : ℝ)) ^ 2 =
          ((raw : ℝ) / (tailScale : ℝ)) / (tailScale : ℝ) := by
        dsimp [raw]; push_cast; ring
      linarith
    have hceil : (raw : ℝ) / (tailScale : ℝ) ≤ (na2S : ℝ) := by
      rw [hna2, Nat.shiftRight_eq_div_pow, show 2 ^ 30 = tailScale by rfl]
      exact real_div_le_nat_ceil_div_left tailScale_pos rfl
    exact hsum.trans (div_le_div_of_nonneg_right hceil (le_of_lt hS))
  have hanorm_le : ‖a‖ ≤ (rnTarget : ℝ) / 200 := by
    have hsq_hi : ‖a‖ ^ 2 ≤ ((normAHi : ℝ) / (tailScale : ℝ)) ^ 2 := by
      calc
        ‖a‖ ^ 2 ≤ (na2S : ℝ) / (tailScale : ℝ) := hanorm_sq
        _ = ((na2S * tailScale : ℕ) : ℝ) / (tailScale : ℝ) ^ 2 := by
              push_cast; field_simp [ne_of_gt hS]
        _ ≤ ((normAHi * normAHi : ℕ) : ℝ) / (tailScale : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr hsq) (by positivity)
        _ = ((normAHi : ℝ) / (tailScale : ℝ)) ^ 2 := by push_cast; ring
    have h1 := Real.sqrt_le_sqrt hsq_hi
    rw [Real.sqrt_sq (norm_nonneg a), Real.sqrt_sq (by positivity)] at h1
    have h2 : (normAHi : ℝ) / (tailScale : ℝ) ≤ (rnTarget : ℝ) / 200 := by
      rw [div_le_div_iff₀ hS (by norm_num)]
      exact_mod_cast hcap
    exact h1.trans h2
  rw [ha_def] at hanorm_le
  exact norm_radialCircleDeriv_four_peng_inner_le hrn hr0 hr1 θ hanorm_le

private lemma nat_div_sub_abs_le_one (m s : ℕ) (hs : 0 < s) :
    |(m : ℝ) / (s : ℝ) - ((m / s : ℕ) : ℝ)| ≤ 1 ∧
    |-((m : ℝ) / (s : ℝ)) - (-(((m / s : ℕ) : ℝ)))| ≤ 1 := by
  have hs_r : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hlo := nat_div_le_real_div m s
  have hlt : (m : ℝ) < ((m / s * s + s : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (Nat.lt_div_mul_add hs (a := m))
  have hmul_cast : ((m / s * s + s : ℕ) : ℝ) = (((m / s : ℕ) : ℝ) + 1) * (s : ℝ) := by
    push_cast; ring
  rw [hmul_cast] at hlt
  have hhi : (m : ℝ) / (s : ℝ) ≤ ((m / s : ℕ) : ℝ) + 1 :=
    le_of_lt ((div_lt_iff₀ hs_r).mpr hlt)
  constructor
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

private lemma of_not_or_not_eq_false {a b : Bool} (h : (!a || !b) = false) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp at h ⊢

private lemma of_not_decide_or_not_decide_eq_false {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (!(decide P) || !(decide Q)) = false) : P ∧ Q := by
  cases hP : decide P <;> cases hQ : decide Q <;> simp_all

private lemma panel_perturb_bounds {idx : ℕ} (hidx : idx < 192)
    {z1 rp rn ip in_ aErr : ℕ}
    (hv1 : validCSR z1 = true)
    (hz1 : ComplexBallS
      (circleExp ((((idx * 15707960) +
        (if idx == 191 then 192 * 15707964 else (idx + 1) * 15707960) : ℕ) : ℝ) /
          (2 * 1920000000 : ℝ)))
      (unpackCSR z1))
    (hp_re : |(tailScale : ℝ) ^ 2 *
        (evalComplexPoly pengPreprocessorPoly
          (circleExp ((((idx * 15707960) +
            (if idx == 191 then 192 * 15707964 else (idx + 1) * 15707960) : ℕ) : ℝ) /
              (2 * 1920000000 : ℝ)))).re -
        ((rp : ℝ) - (rn : ℝ))| ≤ (aErr : ℝ))
    (hp_im : |(tailScale : ℝ) ^ 2 *
        (evalComplexPoly pengPreprocessorPoly
          (circleExp ((((idx * 15707960) +
            (if idx == 191 then 192 * 15707964 else (idx + 1) * 15707960) : ℕ) : ℝ) /
              (2 * 1920000000 : ℝ)))).im -
        ((ip : ℝ) - (in_ : ℝ))| ≤ (aErr : ℝ))
    {r : ℝ} (hr_lo : 9999999 / 10000000 < r) (hr1 : r < 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (panelTheta (⟨idx, hidx⟩ : Fin 192).castSucc)
      (panelTheta (⟨idx, hidx⟩ : Fin 192).succ)) :
    let tLoN := idx * 15707960
    let tHiN := if idx == 191 then 192 * 15707964 else (idx + 1) * 15707960
    let dthN := tHiN - tLoN
    let acSign := if rp ≥ rn then 1 else 0
    let acMag := (if rp ≥ rn then rp - rn else rn - rp) >>> 30
    let asMag := (if ip ≥ in_ then ip - in_ else in_ - ip) >>> 30
    let radA := 2003 + ((0x3fffffff + aErr) >>> 30) +
      (3839999999 + eulerA1S * dthN) / 3840000000
    let c1Off := z1 &&& mask64
    let s1Off := (z1 >>> 64) &&& mask64
    let r1 := z1 >>> 128
    let radB := 2000 + r1 + (3839999999 + tailScale * dthN) / 3840000000
    let a := evalComplexPoly pengPreprocessorPoly ((r : ℂ) * circleExp θ)
    let b := -((r : ℂ) * circleExp θ)
    acSign ≤ 1 ∧ ‖a‖ < 1 ∧ ‖b‖ < 1 ∧
    |(tailScale : ℝ) * a.re - (signedFromSignMag acSign acMag : ℝ)| ≤ (radA : ℝ) ∧
    |(tailScale : ℝ) * |a.im| - (asMag : ℝ)| ≤ (radA : ℝ) ∧
    |(tailScale : ℝ) * (-b).re - (((c1Off : ℤ) - (csrOff : ℤ) : ℤ) : ℝ)| ≤ (radB : ℝ) ∧
    |(tailScale : ℝ) * |b.im| -
      ((if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off : ℕ) : ℝ)| ≤ (radB : ℝ) := by
  have _ := hv1
  have hr0 : 0 < r := by linarith
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  let tLoN := idx * 15707960
  let tHiN := if idx == 191 then 192 * 15707964 else (idx + 1) * 15707960
  let dthN := tHiN - tLoN
  let θ₀ : ℝ := ((tLoN + tHiN : ℕ) : ℝ) / (2 * 1920000000 : ℝ)
  have htLo_le_tHi : tLoN ≤ tHiN := by
    dsimp only [tLoN, tHiN]
    by_cases h191 : idx = 191
    · subst h191; decide
    · rw [beq_eq_false_iff_ne.mpr h191, ite_eq_right Bool.noConfusion]; omega
  have hθ_range : (tLoN : ℝ) / ((1920000000 : ℕ) : ℝ) ≤ θ ∧ θ ≤ (tHiN : ℝ) / ((1920000000 : ℕ) : ℝ) := by
    rcases hθ with ⟨hlo, hhi⟩
    unfold panelTheta at hlo hhi
    have hcs_ne : (⟨idx, hidx⟩ : Fin 192).castSucc.1 ≠ 192 := by simp; omega
    rw [ite_eq_right hcs_ne] at hlo
    refine ⟨hlo, ?_⟩
    by_cases h191 : idx = 191
    · subst h191
      have hsucc192 : (⟨191, hidx⟩ : Fin 192).succ.1 = 192 := rfl
      rw [ite_eq_left hsucc192] at hhi
      have hpi : π < 31415927 / 10000000 := by linarith [Real.pi_lt_d20]
      dsimp only [tHiN]; norm_num; linarith
    · have hsucc_ne : (⟨idx, hidx⟩ : Fin 192).succ.1 ≠ 192 := by simp; omega
      rw [ite_eq_right hsucc_ne] at hhi
      have hb191 : (idx == 191) = false := beq_eq_false_iff_ne.mpr h191
      dsimp only [tHiN]
      rw [hb191, ite_eq_right Bool.noConfusion]
      exact hhi
  have hθ_dist : |θ - θ₀| ≤ (dthN : ℝ) / ((3840000000 : ℕ) : ℝ) := by
    rcases hθ_range with ⟨h1, h2⟩
    have hdth_cast : (dthN : ℝ) = (tHiN : ℝ) - (tLoN : ℝ) := Nat.cast_sub htLo_le_tHi
    dsimp [θ₀]; push_cast; rw [hdth_cast]
    rw [abs_le]; constructor <;> (norm_num at h1 h2 ⊢; linarith)
  let a := evalComplexPoly pengPreprocessorPoly ((r : ℂ) * circleExp θ)
  let a₀ := evalComplexPoly pengPreprocessorPoly (circleExp θ₀)
  let b := -((r : ℂ) * circleExp θ)
  have hz_norm : ‖(r : ℂ) * circleExp θ‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, norm_circleExp, mul_one]
  have ha_lt : ‖a‖ < 1 :=
    (norm_evalComplexPoly_le_of_coeff_zero pengPreprocessorPoly_coeff_zero
      polyL1Norm_pengPreprocessorPoly_le_one (by rw [hz_norm]; exact le_of_lt hr1)).trans_lt
      (by rw [hz_norm]; exact hr1)
  have hb_lt : ‖b‖ < 1 := by
    dsimp [b]; rw [norm_neg, hz_norm]; exact hr1
  have ha_diff : (tailScale : ℝ) * ‖a - a₀‖ ≤
      2002 + (((3839999999 + eulerA1S * dthN) / 3840000000 : ℕ) : ℝ) := by
    let a₁ := evalComplexPoly pengPreprocessorPoly (circleExp θ)
    have htri := norm_add_le (a - a₁) (a₁ - a₀)
    rw [sub_add_sub_cancel] at htri
    have hrad := norm_evalComplexPoly_radial_sub_le pengPreprocessorPoly
      (le_of_lt hr0) (le_of_lt hr1) θ
    have hang := norm_evalComplexPoly_angular_sub_le pengPreprocessorPoly θ θ₀
    have hA1_rat := eulerPolyDerivBound_peng_le.1
    have hA1_S := eulerPolyDerivBound_peng_le_S.1
    have hA1_nn := eulerPolyDerivBound_nonneg pengPreprocessorPoly 1
    have hS_val : (tailScale : ℝ) = 1073741824 := by unfold tailScale; norm_num
    have hrad_S : (tailScale : ℝ) * (eulerPolyDerivBound pengPreprocessorPoly 1 * (1 - r)) ≤ 2002 := by
      have h1mr : 1 - r ≤ 1 / 10000000 := by linarith
      have hp : eulerPolyDerivBound pengPreprocessorPoly 1 * (1 - r) ≤
          (11904 / 10000) * (1 / 10000000) :=
        mul_le_mul hA1_rat h1mr (by linarith) (by norm_num)
      rw [hS_val]; linarith
    have hang_S : (tailScale : ℝ) * (eulerPolyDerivBound pengPreprocessorPoly 1 * |θ - θ₀|) ≤
        (((3839999999 + eulerA1S * dthN) / 3840000000 : ℕ) : ℝ) := by
      have hp : eulerPolyDerivBound pengPreprocessorPoly 1 * |θ - θ₀| ≤
          ((eulerA1S : ℝ) / (tailScale : ℝ)) * ((dthN : ℝ) / ((3840000000 : ℕ) : ℝ)) :=
        mul_le_mul hA1_S hθ_dist (abs_nonneg _) (by positivity)
      calc
        (tailScale : ℝ) * (eulerPolyDerivBound pengPreprocessorPoly 1 * |θ - θ₀|)
            ≤ (tailScale : ℝ) * (((eulerA1S : ℝ) / (tailScale : ℝ)) *
                ((dthN : ℝ) / ((3840000000 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hp (le_of_lt hS)
        _ = ((eulerA1S * dthN : ℕ) : ℝ) / ((3840000000 : ℕ) : ℝ) := by
              push_cast; field_simp [ne_of_gt hS]
        _ ≤ (((3839999999 + eulerA1S * dthN) / 3840000000 : ℕ) : ℝ) :=
              real_div_le_nat_ceil_div_left (by decide) (by rfl)
    have hmul_tri : (tailScale : ℝ) * ‖a - a₀‖ ≤
        (tailScale : ℝ) * (eulerPolyDerivBound pengPreprocessorPoly 1 * (1 - r)) +
          (tailScale : ℝ) * (eulerPolyDerivBound pengPreprocessorPoly 1 * |θ - θ₀|) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (htri.trans (add_le_add hrad hang)) (le_of_lt hS)
    linarith
  let acSign := if rp ≥ rn then 1 else 0
  let acMag := (if rp ≥ rn then rp - rn else rn - rp) >>> 30
  let asMag := (if ip ≥ in_ then ip - in_ else in_ - ip) >>> 30
  have hacSign : acSign ≤ 1 := by dsimp [acSign]; split_ifs <;> decide
  have haErr_ceil : (aErr : ℝ) / (tailScale : ℝ) ≤ (((0x3fffffff + aErr) >>> 30 : ℕ) : ℝ) := by
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ 30 = tailScale by rfl]
    exact real_div_le_nat_ceil_div_left tailScale_pos rfl
  have hac_trunc : |((rp : ℝ) - (rn : ℝ)) / (tailScale : ℝ) -
      (signedFromSignMag acSign acMag : ℝ)| ≤ 1 := by
    dsimp only [acSign, acMag]
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ 30 = tailScale by rfl]
    by_cases hge : rp ≥ rn
    · rw [ite_eq_left hge, ite_eq_left hge]
      unfold signedFromSignMag
      rw [beq_self_eq_true, ite_eq_left rfl, Int.cast_natCast, ← Nat.cast_sub hge]
      exact (nat_div_sub_abs_le_one (rp - rn) tailScale tailScale_pos).1
    · have h01 : (0 == 1) = false := rfl
      have hle : rp ≤ rn := by omega
      rw [ite_eq_right hge, ite_eq_right hge]
      unfold signedFromSignMag
      rw [h01, ite_eq_right Bool.noConfusion, Int.cast_neg, Int.cast_natCast]
      have hsub : (rp : ℝ) - (rn : ℝ) = -((rn - rp : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle]; ring
      rw [hsub, neg_div]
      exact (nat_div_sub_abs_le_one (rn - rp) tailScale tailScale_pos).2
  have has_trunc : |(|(ip : ℝ) - (in_ : ℝ)|) / (tailScale : ℝ) - (asMag : ℝ)| ≤ 1 := by
    dsimp only [asMag]
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ 30 = tailScale by rfl]
    have habs_eq : |(ip : ℝ) - (in_ : ℝ)| =
        ((if ip ≥ in_ then ip - in_ else in_ - ip : ℕ) : ℝ) := by
      by_cases hge : ip ≥ in_
      · rw [ite_eq_left hge, Nat.cast_sub hge,
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hge))]
      · have hle : ip ≤ in_ := by omega
        rw [ite_eq_right hge, Nat.cast_sub hle, ← abs_neg, neg_sub,
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    rw [habs_eq]
    exact (nat_div_sub_abs_le_one (if ip ≥ in_ then ip - in_ else in_ - ip)
      tailScale tailScale_pos).1
  have ha0_re : |(tailScale : ℝ) * a₀.re - ((rp : ℝ) - (rn : ℝ)) / (tailScale : ℝ)| ≤
      (aErr : ℝ) / (tailScale : ℝ) := by
    rw [le_div_iff₀ hS]
    have hrew : (|(tailScale : ℝ) * a₀.re - ((rp : ℝ) - (rn : ℝ)) / (tailScale : ℝ)|) * (tailScale : ℝ) =
        abs ((tailScale : ℝ) ^ 2 * a₀.re - ((rp : ℝ) - (rn : ℝ))) := by
      calc
        (|(tailScale : ℝ) * a₀.re - ((rp : ℝ) - (rn : ℝ)) / (tailScale : ℝ)|) * (tailScale : ℝ)
            = abs (((tailScale : ℝ) * a₀.re - ((rp : ℝ) - (rn : ℝ)) / (tailScale : ℝ)) * (tailScale : ℝ)) := by
              rw [abs_mul, abs_of_pos hS]
        _ = abs ((tailScale : ℝ) ^ 2 * a₀.re - ((rp : ℝ) - (rn : ℝ))) := by
              congr 1; field_simp [ne_of_gt hS]
    rw [hrew]; exact hp_re
  have ha0_im : |(tailScale : ℝ) * |a₀.im| - (|(ip : ℝ) - (in_ : ℝ)|) / (tailScale : ℝ)| ≤
      (aErr : ℝ) / (tailScale : ℝ) := by
    have h1 := (abs_abs_sub_abs_le ((tailScale : ℝ) ^ 2 * a₀.im) ((ip : ℝ) - (in_ : ℝ))).trans hp_im
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hS)] at h1
    rw [le_div_iff₀ hS]
    have hrew : (|(tailScale : ℝ) * |a₀.im| - (|(ip : ℝ) - (in_ : ℝ)|) / (tailScale : ℝ)|) * (tailScale : ℝ) =
        abs ((tailScale : ℝ) ^ 2 * |a₀.im| - |(ip : ℝ) - (in_ : ℝ)|) := by
      calc
        (|(tailScale : ℝ) * |a₀.im| - (|(ip : ℝ) - (in_ : ℝ)|) / (tailScale : ℝ)|) * (tailScale : ℝ)
            = abs (((tailScale : ℝ) * |a₀.im| - (|(ip : ℝ) - (in_ : ℝ)|) / (tailScale : ℝ)) * (tailScale : ℝ)) := by
              rw [abs_mul, abs_of_pos hS]
        _ = abs ((tailScale : ℝ) ^ 2 * |a₀.im| - |(ip : ℝ) - (in_ : ℝ)|) := by
              congr 1; field_simp [ne_of_gt hS]
    rw [hrew]; exact h1
  let radA := 2003 + ((0x3fffffff + aErr) >>> 30) +
    (3839999999 + eulerA1S * dthN) / 3840000000
  have ha_re_fin : |(tailScale : ℝ) * a.re - (signedFromSignMag acSign acMag : ℝ)| ≤ (radA : ℝ) := by
    have h1 : |(tailScale : ℝ) * a.re - (tailScale : ℝ) * a₀.re| ≤ (tailScale : ℝ) * ‖a - a₀‖ := by
      rw [← mul_sub, abs_mul, abs_of_pos hS, ← Complex.sub_re]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (a - a₀)) (le_of_lt hS)
    have ht1 := abs_add_le ((tailScale : ℝ) * a.re - (tailScale : ℝ) * a₀.re)
      ((tailScale : ℝ) * a₀.re - (signedFromSignMag acSign acMag : ℝ))
    have ht2 := abs_add_le ((tailScale : ℝ) * a₀.re - ((rp : ℝ) - (rn : ℝ)) / (tailScale : ℝ))
      (((rp : ℝ) - (rn : ℝ)) / (tailScale : ℝ) - (signedFromSignMag acSign acMag : ℝ))
    rw [sub_add_sub_cancel] at ht1 ht2
    dsimp [radA]; push_cast; linarith
  have ha_im_fin : |(tailScale : ℝ) * |a.im| - (asMag : ℝ)| ≤ (radA : ℝ) := by
    have h1 : |(tailScale : ℝ) * (|a.im|) - (tailScale : ℝ) * (|a₀.im|)| ≤ (tailScale : ℝ) * ‖a - a₀‖ := by
      rw [← mul_sub, abs_mul, abs_of_pos hS]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hS)
      exact (abs_abs_sub_abs_le a.im a₀.im).trans
        (by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm (a - a₀))
    have ht1 := abs_add_le ((tailScale : ℝ) * |a.im| - (tailScale : ℝ) * |a₀.im|)
      ((tailScale : ℝ) * |a₀.im| - (asMag : ℝ))
    have ht2 := abs_add_le ((tailScale : ℝ) * |a₀.im| - (|(ip : ℝ) - (in_ : ℝ)|) / (tailScale : ℝ))
      ((|(ip : ℝ) - (in_ : ℝ)|) / (tailScale : ℝ) - (asMag : ℝ))
    rw [sub_add_sub_cancel] at ht1 ht2
    dsimp [radA]; push_cast; linarith
  -- Now `b = -r * circleExp θ` vs `circleExp θ₀`:
  let c1Off := z1 &&& mask64
  let s1Off := (z1 >>> 64) &&& mask64
  let r1 := z1 >>> 128
  let radB := 2000 + r1 + (3839999999 + tailScale * dthN) / 3840000000
  have hb_diff : (tailScale : ℝ) * ‖(-b) - circleExp θ₀‖ ≤
      2000 + (((3839999999 + tailScale * dthN) / 3840000000 : ℕ) : ℝ) := by
    have hneg_b : -b = (r : ℂ) * circleExp θ := neg_neg _
    rw [hneg_b]
    have htri := norm_add_le ((r : ℂ) * circleExp θ - circleExp θ) (circleExp θ - circleExp θ₀)
    rw [sub_add_sub_cancel] at htri
    have hrad : ‖(r : ℂ) * circleExp θ - circleExp θ‖ = 1 - r := by
      have : (r : ℂ) * circleExp θ - circleExp θ = ((r - 1 : ℝ) : ℂ) * circleExp θ := by
        push_cast; ring
      rw [this, norm_mul, norm_circleExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
        ← abs_neg, neg_sub, abs_of_pos (by linarith)]
    have hang := norm_circleExp_sub_le θ θ₀
    have hS_val : (tailScale : ℝ) = 1073741824 := by unfold tailScale; norm_num
    have h1 : (tailScale : ℝ) * (1 - r) ≤ 2000 := by rw [hS_val]; linarith
    have h2 : (tailScale : ℝ) * |θ - θ₀| ≤
        (((3839999999 + tailScale * dthN) / 3840000000 : ℕ) : ℝ) := by
      calc
        (tailScale : ℝ) * |θ - θ₀|
            ≤ (tailScale : ℝ) * ((dthN : ℝ) / ((3840000000 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hθ_dist (le_of_lt hS)
        _ = ((tailScale * dthN : ℕ) : ℝ) / ((3840000000 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (((3839999999 + tailScale * dthN) / 3840000000 : ℕ) : ℝ) :=
              real_div_le_nat_ceil_div_left (by decide) (by rfl)
    have hsum_le : ‖(r : ℂ) * circleExp θ - circleExp θ₀‖ ≤ (1 - r) + |θ - θ₀| := by
      linarith
    have hmul_tri : (tailScale : ℝ) * ‖(r : ℂ) * circleExp θ - circleExp θ₀‖ ≤
        (tailScale : ℝ) * (1 - r) + (tailScale : ℝ) * |θ - θ₀| := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hsum_le (le_of_lt hS)
    linarith
  rcases hz1 with ⟨hz1_re, hz1_im⟩
  change |(tailScale : ℝ) * (circleExp θ₀).re - (((c1Off : ℤ) - (csrOff : ℤ) : ℤ) : ℝ)| ≤ (r1 : ℝ) at hz1_re
  change |(tailScale : ℝ) * (circleExp θ₀).im - (((s1Off : ℤ) - (csrOff : ℤ) : ℤ) : ℝ)| ≤ (r1 : ℝ) at hz1_im
  have hb_re_fin : |(tailScale : ℝ) * (-b).re - (((c1Off : ℤ) - (csrOff : ℤ) : ℤ) : ℝ)| ≤ (radB : ℝ) := by
    have h1 : |(tailScale : ℝ) * (-b).re - (tailScale : ℝ) * (circleExp θ₀).re| ≤
        (tailScale : ℝ) * ‖(-b) - circleExp θ₀‖ := by
      rw [← mul_sub, abs_mul, abs_of_pos hS, ← Complex.sub_re]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (le_of_lt hS)
    have ht := abs_add_le ((tailScale : ℝ) * (-b).re - (tailScale : ℝ) * (circleExp θ₀).re)
      ((tailScale : ℝ) * (circleExp θ₀).re - (((c1Off : ℤ) - (csrOff : ℤ) : ℤ) : ℝ))
    rw [sub_add_sub_cancel] at ht
    have hradB_cast : (radB : ℝ) =
        2000 + (r1 : ℝ) + (((3839999999 + tailScale * dthN) / 3840000000 : ℕ) : ℝ) := by
      dsimp only [radB]; push_cast; ring
    rw [hradB_cast]; linarith
  have hb_im_fin : |(tailScale : ℝ) * |b.im| -
      ((if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off : ℕ) : ℝ)| ≤ (radB : ℝ) := by
    have h1 : |(tailScale : ℝ) * (|(-b).im|) - (tailScale : ℝ) * (|(circleExp θ₀).im|)| ≤
        (tailScale : ℝ) * ‖(-b) - circleExp θ₀‖ := by
      rw [← mul_sub, abs_mul, abs_of_pos hS]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hS)
      exact (abs_abs_sub_abs_le (-b).im (circleExp θ₀).im).trans
        (by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _)
    have hs1_abs : ((if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off : ℕ) : ℝ) =
        |(((s1Off : ℤ) - (csrOff : ℤ) : ℤ) : ℝ)| := by
      by_cases hs : s1Off ≥ csrOff
      · rw [ite_eq_left hs, Nat.cast_sub hs]; push_cast
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hs))]
      · have hle : s1Off ≤ csrOff := by omega
        rw [ite_eq_right hs, Nat.cast_sub hle]; push_cast
        rw [← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    have h2 : |(tailScale : ℝ) * (|(circleExp θ₀).im|) -
        (|(((s1Off : ℤ) - (csrOff : ℤ) : ℤ) : ℝ)|)| ≤ (r1 : ℝ) := by
      have := (abs_abs_sub_abs_le ((tailScale : ℝ) * (circleExp θ₀).im)
        (((s1Off : ℤ) - (csrOff : ℤ) : ℤ) : ℝ)).trans hz1_im
      rwa [abs_mul, abs_of_pos hS] at this
    rw [Complex.neg_im, abs_neg] at h1
    rw [hs1_abs]
    have ht := abs_add_le ((tailScale : ℝ) * |b.im| - (tailScale : ℝ) * |(circleExp θ₀).im|)
      ((tailScale : ℝ) * |(circleExp θ₀).im| - |(((s1Off : ℤ) - (csrOff : ℤ) : ℤ) : ℝ)|)
    rw [sub_add_sub_cancel] at ht
    have hradB_cast : (radB : ℝ) =
        2000 + (r1 : ℝ) + (((3839999999 + tailScale * dthN) / 3840000000 : ℕ) : ℝ) := by
      dsimp only [radB]; push_cast; ring
    rw [hradB_cast]; linarith
  exact ⟨hacSign, ha_lt, hb_lt, ha_re_fin, ha_im_fin, hb_re_fin, hb_im_fin⟩

private lemma panel_step_accum {idx intSq bp dthN : ℕ} (hidx : idx < 192)
    (hdth_le : panelTheta (⟨idx, hidx⟩ : Fin 192).succ -
      panelTheta (⟨idx, hidx⟩ : Fin 192).castSucc ≤ (dthN : ℝ) / ((1920000000 : ℕ) : ℝ)) :
    let dthS := (1919999999 + dthN * tailScale) / 1920000000
    let nextSq := intSq + dthS * ((0x3fffffff + bp * bp) >>> 30)
    (intSq : ℝ) / (tailScale : ℝ) ^ 2 +
      (panelTheta (⟨idx, hidx⟩ : Fin 192).succ -
        panelTheta (⟨idx, hidx⟩ : Fin 192).castSucc) *
        ((bp : ℝ) / (tailScale : ℝ)) ^ 2 ≤
      (nextSq : ℝ) / (tailScale : ℝ) ^ 2 := by
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  let dthS := (1919999999 + dthN * tailScale) / 1920000000
  let nextSq := intSq + dthS * ((0x3fffffff + bp * bp) >>> 30)
  have hdth_S : panelTheta (⟨idx, hidx⟩ : Fin 192).succ -
      panelTheta (⟨idx, hidx⟩ : Fin 192).castSucc ≤
      (dthS : ℝ) / (tailScale : ℝ) := by
    refine hdth_le.trans ?_
    calc
      (dthN : ℝ) / ((1920000000 : ℕ) : ℝ)
          = (((dthN * tailScale : ℕ) : ℝ) / ((1920000000 : ℕ) : ℝ)) / (tailScale : ℝ) := by
            push_cast; field_simp [ne_of_gt hS]
      _ ≤ (((1919999999 + dthN * tailScale) / 1920000000 : ℕ) : ℝ) / (tailScale : ℝ) :=
            div_le_div_of_nonneg_right
              (real_div_le_nat_ceil_div_left (by decide) rfl) (le_of_lt hS)
      _ = (dthS : ℝ) / (tailScale : ℝ) := rfl
  have hbp_S : ((bp : ℝ) / (tailScale : ℝ)) ^ 2 ≤
      ((((0x3fffffff + bp * bp) >>> 30 : ℕ)) : ℝ) / (tailScale : ℝ) := by
    have hceil : ((bp * bp : ℕ) : ℝ) / (tailScale : ℝ) ≤
        ((((0x3fffffff + bp * bp) >>> 30 : ℕ)) : ℝ) := by
      rw [Nat.shiftRight_eq_div_pow, show 2 ^ 30 = tailScale by rfl]
      exact real_div_le_nat_ceil_div_left tailScale_pos rfl
    calc
      ((bp : ℝ) / (tailScale : ℝ)) ^ 2
          = (((bp * bp : ℕ) : ℝ) / (tailScale : ℝ)) / (tailScale : ℝ) := by push_cast; ring
      _ ≤ ((((0x3fffffff + bp * bp) >>> 30 : ℕ)) : ℝ) / (tailScale : ℝ) :=
            div_le_div_of_nonneg_right hceil (le_of_lt hS)
  have hpanel_nn : 0 ≤ panelTheta (⟨idx, hidx⟩ : Fin 192).succ -
      panelTheta (⟨idx, hidx⟩ : Fin 192).castSucc :=
    sub_nonneg.mpr (panelTheta_mono ⟨idx, hidx⟩)
  have hmul := mul_le_mul hdth_S hbp_S (by positivity) (by positivity)
  have hnext_cast : (nextSq : ℝ) / (tailScale : ℝ) ^ 2 =
      (intSq : ℝ) / (tailScale : ℝ) ^ 2 +
        ((dthS : ℝ) / (tailScale : ℝ)) *
          (((((0x3fffffff + bp * bp) >>> 30 : ℕ)) : ℝ) / (tailScale : ℝ)) := by
    dsimp only [nextSq]; push_cast; ring
  change (intSq : ℝ) / (tailScale : ℝ) ^ 2 +
      (panelTheta (⟨idx, hidx⟩ : Fin 192).succ -
        panelTheta (⟨idx, hidx⟩ : Fin 192).castSucc) *
        ((bp : ℝ) / (tailScale : ℝ)) ^ 2 ≤
      (nextSq : ℝ) / (tailScale : ℝ) ^ 2
  rw [hnext_cast]
  linarith


private lemma panelBuildBases_sound (θ₀ : ℝ) {z1 : ℕ}
    (hv1 : validCSR z1 = true)
    (hz1 : ComplexBallS (circleExp θ₀) (unpackCSR z1))
    (hok : (panelBuildBases z1).1 = true) :
    let out := panelBuildBases z1
    validCSR out.2.1 = true ∧
    ComplexBallS (circleExp (2 * θ₀)) (unpackCSR out.2.1) ∧
    (∀ q < 6, validCSR (out.2.2 q) = true ∧
      ComplexBallS (circleExp (((16 * q + 1 : ℕ) : ℝ) * θ₀)) (unpackCSR (out.2.2 q))) := by
  dsimp only []
  set z2 := cMulNat z1 z1
  set z4 := cMulNat z2 z2
  set z8 := cMulNat z4 z4
  set z16 := cMulNat z8 z8
  set z17 := cMulNat z16 z1
  set z33 := cMulNat z16 z17
  set z49 := cMulNat z16 z33
  set z65 := cMulNat z16 z49
  set z81 := cMulNat z16 z65
  set bases : ℕ → ℕ := fun q =>
    match q with | 0 => z1 | 1 => z17 | 2 => z33 | 3 => z49 | 4 => z65 | _ => z81
  have hdef : panelBuildBases z1 =
      (if (!validCSR z2) = true then (false, 0, fun _ => 0) else
       if (!validCSR z4) = true then (false, 0, fun _ => 0) else
       if (!validCSR z8) = true then (false, 0, fun _ => 0) else
       if (!validCSR z16) = true then (false, 0, fun _ => 0) else
       if (!validCSR z17) = true then (false, 0, fun _ => 0) else
       if (!validCSR z33) = true then (false, 0, fun _ => 0) else
       if (!validCSR z49) = true then (false, 0, fun _ => 0) else
       if (!validCSR z65) = true then (false, 0, fun _ => 0) else
       if (!validCSR z81) = true then (false, 0, fun _ => 0) else
       (true, z2, bases)) := rfl
  rw [hdef] at hok ⊢; clear hdef
  rcases pop_panel_guard hok with ⟨hg2, hok, he2⟩; rw [he2]; clear he2
  rcases pop_panel_guard hok with ⟨hg4, hok, he4⟩; rw [he4]; clear he4
  rcases pop_panel_guard hok with ⟨hg8, hok, he8⟩; rw [he8]; clear he8
  rcases pop_panel_guard hok with ⟨hg16, hok, he16⟩; rw [he16]; clear he16
  rcases pop_panel_guard hok with ⟨hg17, hok, he17⟩; rw [he17]; clear he17
  rcases pop_panel_guard hok with ⟨hg33, hok, he33⟩; rw [he33]; clear he33
  rcases pop_panel_guard hok with ⟨hg49, hok, he49⟩; rw [he49]; clear he49
  rcases pop_panel_guard hok with ⟨hg65, hok, he65⟩; rw [he65]; clear he65
  rcases pop_panel_guard hok with ⟨hg81, _, he81⟩; rw [he81]; clear he81
  dsimp only []
  have hv2 : validCSR z2 = true := of_not_eq_false hg2
  have hv4 : validCSR z4 = true := of_not_eq_false hg4
  have hv8 : validCSR z8 = true := of_not_eq_false hg8
  have hv16 : validCSR z16 = true := of_not_eq_false hg16
  have hv17 : validCSR z17 = true := of_not_eq_false hg17
  have hv33 : validCSR z33 = true := of_not_eq_false hg33
  have hv49 : validCSR z49 = true := of_not_eq_false hg49
  have hv65 : validCSR z65 = true := of_not_eq_false hg65
  have hv81 : validCSR z81 = true := of_not_eq_false hg81
  have hce_mul : ∀ a b : ℝ, circleExp (a * θ₀) * circleExp (b * θ₀) = circleExp ((a + b) * θ₀) := by
    intro a b; unfold circleExp; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hz2 : ComplexBallS (circleExp (2 * θ₀)) (unpackCSR z2) := by
    have := cMulNat_sound hv1 hv1 hv2 hz1 hz1
    have he : circleExp θ₀ * circleExp θ₀ = circleExp (2 * θ₀) := by
      simpa [one_mul, show (1 : ℝ) + 1 = 2 by norm_num] using hce_mul 1 1
    rwa [he] at this
  have hz4 : ComplexBallS (circleExp (4 * θ₀)) (unpackCSR z4) := by
    have := cMulNat_sound hv2 hv2 hv4 hz2 hz2
    have he := hce_mul 2 2; norm_num at he; rwa [he] at this
  have hz8 : ComplexBallS (circleExp (8 * θ₀)) (unpackCSR z8) := by
    have := cMulNat_sound hv4 hv4 hv8 hz4 hz4
    have he := hce_mul 4 4; norm_num at he; rwa [he] at this
  have hz16 : ComplexBallS (circleExp (16 * θ₀)) (unpackCSR z16) := by
    have := cMulNat_sound hv8 hv8 hv16 hz8 hz8
    have he := hce_mul 8 8; norm_num at he; rwa [he] at this
  have hz17 : ComplexBallS (circleExp (17 * θ₀)) (unpackCSR z17) := by
    have := cMulNat_sound hv16 hv1 hv17 hz16 hz1
    have he : circleExp (16 * θ₀) * circleExp θ₀ = circleExp (17 * θ₀) := by
      simpa [one_mul, show (16 : ℝ) + 1 = 17 by norm_num] using hce_mul 16 1
    rwa [he] at this
  have hz33 : ComplexBallS (circleExp (33 * θ₀)) (unpackCSR z33) := by
    have := cMulNat_sound hv16 hv17 hv33 hz16 hz17
    have he := hce_mul 16 17; norm_num at he; rwa [he] at this
  have hz49 : ComplexBallS (circleExp (49 * θ₀)) (unpackCSR z49) := by
    have := cMulNat_sound hv16 hv33 hv49 hz16 hz33
    have he := hce_mul 16 33; norm_num at he; rwa [he] at this
  have hz65 : ComplexBallS (circleExp (65 * θ₀)) (unpackCSR z65) := by
    have := cMulNat_sound hv16 hv49 hv65 hz16 hz49
    have he := hce_mul 16 49; norm_num at he; rwa [he] at this
  have hz81 : ComplexBallS (circleExp (81 * θ₀)) (unpackCSR z81) := by
    have := cMulNat_sound hv16 hv65 hv81 hz16 hz65
    have he := hce_mul 16 65; norm_num at he; rwa [he] at this
  refine ⟨hv2, hz2, fun q hq => ?_⟩
  interval_cases q
  · refine ⟨hv1, ?_⟩
    have he : (((16 * 0 + 1 : ℕ) : ℝ) * θ₀) = θ₀ := by norm_num
    rw [he]; exact hz1
  · exact ⟨hv17, by norm_num; exact hz17⟩
  · exact ⟨hv33, by norm_num; exact hz33⟩
  · exact ⟨hv49, by norm_num; exact hz49⟩
  · exact ⟨hv65, by norm_num; exact hz65⟩
  · exact ⟨hv81, by norm_num; exact hz81⟩

private lemma panelInnerBp_sound {idx acSign acMag asMag radA : ℕ}
    (hacSign : acSign ≤ 1)
    {a : ℂ}
    (ha_re : |(tailScale : ℝ) * a.re - (signedFromSignMag acSign acMag : ℝ)| ≤ (radA : ℝ))
    (ha_im : |(tailScale : ℝ) * |a.im| - (asMag : ℝ)| ≤ (radA : ℝ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ)
    (ha_def : a = evalComplexPoly pengPreprocessorPoly ((r : ℂ) * circleExp θ))
    (hok : (panelInnerBp idx acMag asMag radA).1 = true) :
    ‖radialCircleDeriv (multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly) 4 r θ‖ ≤
      ((panelInnerBp idx acMag asMag radA).2 : ℝ) / (tailScale : ℝ) := by
  rw [panelInnerBp.eq_1] at hok ⊢
  generalize hts : tailScale = ts at hok
  generalize hna2 :
    ((1073741823 + ((acMag + radA) * (acMag + radA) + (asMag + radA) * (asMag + radA))) >>> 30) = na2S at hok
  generalize hrn_eq : (if idx < 15 then (164 : ℕ) else 174) = rnTarget at hok ⊢
  generalize hnhi : fastSqrtSHi na2S = normAHi at hok
  rcases pop_panel_guard hok with ⟨hgin, _, hein⟩
  rw [hein]; clear hein
  dsimp only []
  rcases of_not_decide_or_not_decide_eq_false hgin with ⟨hsq, hcap⟩
  rw [← hts] at hsq hcap ⊢
  have hrn_ch : rnTarget = 164 ∨ rnTarget = 174 := by
    rw [← hrn_eq]; split_ifs <;> [left; right] <;> rfl
  exact panel_inner_branch_sound hrn_ch hacSign ha_re ha_im hna2.symm hsq hcap hr0 hr1 θ ha_def

private lemma peel_guard {α : Type} {c : Bool} {rest : Bool × α} {zeroVal : α}
    {out : Bool × α} (hout1 : out.1 = true)
    (h : (if c then (false, zeroVal) else rest) = out) :
    c = false ∧ rest = out := by
  cases c with
  | true => subst h; cases hout1
  | false => exact ⟨rfl, h⟩

private def outerBpFromG1dGen
    (tmh : ℕ → ℕ → ℕ)
    (fdb : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (piHi : ℕ)
    (gp0 gp1 gp2 gp3 gp4 gm0 gm1 gm2 gm3 gm4
     hp0 hp1 hp2 hp3 hp4 hm0 hm1 hm2 hm3 hm4 : ℕ) : ℕ :=
  let pa0 := tmh gp0 gm0
  let pa1 := tmh gp0 gm1 + tmh gp1 gm0
  let pa2 := tmh gp0 gm2 + 2 * tmh gp1 gm1 + tmh gp2 gm0
  let pa3 := tmh gp0 gm3 + 3 * tmh gp1 gm2 + 3 * tmh gp2 gm1 + tmh gp3 gm0
  let pa4 := tmh gp0 gm4 + 4 * tmh gp1 gm3 + 6 * tmh gp2 gm2 + 4 * tmh gp3 gm1 + tmh gp4 gm0
  let d0 := tmh hp0 hm0
  let d1 := tmh hp0 hm1 + tmh hp1 hm0
  let d2 := tmh hp0 hm2 + 2 * tmh hp1 hm1 + tmh hp2 hm0
  let d3_ := tmh hp0 hm3 + 3 * tmh hp1 hm2 + 3 * tmh hp2 hm1 + tmh hp3 hm0
  let d4 := tmh hp0 hm4 + 4 * tmh hp1 hm3 + 6 * tmh hp2 hm2 + 4 * tmh hp3 hm1 + tmh hp4 hm0
  let d0_2 := tmh d0 d0; let d0_3 := tmh d0_2 d0; let d0_4 := tmh d0_2 d0_2
  let d1_2 := tmh d1 d1; let d1_3 := tmh d1_2 d1; let d1_4 := tmh d1_2 d1_2
  let d2_2 := tmh d2 d2
  let aux0 := d0_4
  let aux1 := 4 * tmh d1 d0_3
  let aux2 := 4 * tmh d2 d0_3 + 12 * tmh d1_2 d0_2
  let aux3 := 4 * tmh d3_ d0_3 + 36 * tmh (tmh d2 d1) d0_2 + 24 * tmh d1_3 d0
  let aux4 := 4 * tmh d4 d0_3 + 48 * tmh (tmh d3_ d1) d0_2 +
    36 * tmh d2_2 d0_2 + 144 * tmh (tmh d2 d1_2) d0 + 24 * d1_4
  let mOut (paV auxV : ℕ) := tmh piHi (tmh paV auxV)
  fdb
    (mOut pa1 aux0) (mOut pa0 aux1)
    (mOut pa2 aux0) (mOut pa1 aux1) (mOut pa0 aux2)
    (mOut pa3 aux0) (mOut pa2 aux1) (mOut pa1 aux2) (mOut pa0 aux3)
    (mOut pa4 aux0) (mOut pa3 aux1) (mOut pa2 aux2) (mOut pa1 aux3) (mOut pa0 aux4)

set_option linter.auxLemma false in
private lemma panelOuterBp_gen_unpack
    (ts cOff : ℕ)
    (tmh : ℕ → ℕ → ℕ)
    (fdb : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (piHi : ℕ)
    (g1d : ℕ → ℕ → ℕ → ℕ → Bool × ℕ)
    (acSign acMag asMag radA c1Off s1Off radB : ℕ)
    (out : Bool × ℕ)
    (hok : out.1 = true)
    (hout :
      (let wcAp := if acSign == 1 then ts + acMag else ts - acMag
       let wcAm := if acSign == 1 then ts - acMag else ts + acMag
       let wcBp := (ts + cOff) - c1Off
       let wcBm := (ts + c1Off) - cOff
       let bsMag := if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 0 wcAp asMag radA) fun ok0 gp0 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 1 wcAp asMag radA) fun ok1 gp1 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 2 wcAp asMag radA) fun ok2 gp2 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 3 wcAp asMag radA) fun ok3 gp3 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 4 wcAp asMag radA) fun ok4 gp4 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 0 wcAm asMag radA) fun ok5 gm0 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 1 wcAm asMag radA) fun ok6 gm1 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 2 wcAm asMag radA) fun ok7 gm2 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 3 wcAm asMag radA) fun ok8 gm3 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 4 wcAm asMag radA) fun ok9 gm4 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 0 wcBp bsMag radB) fun ok10 hp0 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 1 wcBp bsMag radB) fun ok11 hp1 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 2 wcBp bsMag radB) fun ok12 hp2 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 3 wcBp bsMag radB) fun ok13 hp3 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 4 wcBp bsMag radB) fun ok14 hp4 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 0 wcBm bsMag radB) fun ok15 hm0 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 1 wcBm bsMag radB) fun ok16 hm1 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 2 wcBm bsMag radB) fun ok17 hm2 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 3 wcBm bsMag radB) fun ok18 hm3 =>
       panelOuterBp.match_1 (fun _ => Bool × ℕ) (g1d 4 wcBm bsMag radB) fun ok19 hm4 =>
       if !(ok0 && ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && ok8 && ok9 &&
            ok10 && ok11 && ok12 && ok13 && ok14 && ok15 && ok16 && ok17 && ok18 && ok19) then
         (false, 0)
       else
         let pa0 := tmh gp0 gm0
         let pa1 := tmh gp0 gm1 + tmh gp1 gm0
         let pa2 := tmh gp0 gm2 + 2 * tmh gp1 gm1 + tmh gp2 gm0
         let pa3 := tmh gp0 gm3 + 3 * tmh gp1 gm2 + 3 * tmh gp2 gm1 + tmh gp3 gm0
         let pa4 := tmh gp0 gm4 + 4 * tmh gp1 gm3 + 6 * tmh gp2 gm2 + 4 * tmh gp3 gm1 + tmh gp4 gm0
         let d0 := tmh hp0 hm0
         let d1 := tmh hp0 hm1 + tmh hp1 hm0
         let d2 := tmh hp0 hm2 + 2 * tmh hp1 hm1 + tmh hp2 hm0
         let d3_ := tmh hp0 hm3 + 3 * tmh hp1 hm2 + 3 * tmh hp2 hm1 + tmh hp3 hm0
         let d4 := tmh hp0 hm4 + 4 * tmh hp1 hm3 + 6 * tmh hp2 hm2 + 4 * tmh hp3 hm1 + tmh hp4 hm0
         let d0_2 := tmh d0 d0; let d0_3 := tmh d0_2 d0; let d0_4 := tmh d0_2 d0_2
         let d1_2 := tmh d1 d1; let d1_3 := tmh d1_2 d1; let d1_4 := tmh d1_2 d1_2
         let d2_2 := tmh d2 d2
         let aux0 := d0_4
         let aux1 := 4 * tmh d1 d0_3
         let aux2 := 4 * tmh d2 d0_3 + 12 * tmh d1_2 d0_2
         let aux3 := 4 * tmh d3_ d0_3 + 36 * tmh (tmh d2 d1) d0_2 + 24 * tmh d1_3 d0
         let aux4 := 4 * tmh d4 d0_3 + 48 * tmh (tmh d3_ d1) d0_2 +
           36 * tmh d2_2 d0_2 + 144 * tmh (tmh d2 d1_2) d0 + 24 * d1_4
         let mOut (paV auxV : ℕ) := tmh piHi (tmh paV auxV)
         let bp := fdb
           (mOut pa1 aux0) (mOut pa0 aux1)
           (mOut pa2 aux0) (mOut pa1 aux1) (mOut pa0 aux2)
           (mOut pa3 aux0) (mOut pa2 aux1) (mOut pa1 aux2) (mOut pa0 aux3)
           (mOut pa4 aux0) (mOut pa3 aux1) (mOut pa2 aux2) (mOut pa1 aux3) (mOut pa0 aux4)
         (true, bp)) = out) :
    ∃ (ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 ok8 ok9
       ok10 ok11 ok12 ok13 ok14 ok15 ok16 ok17 ok18 ok19 : Bool)
      (gp0 gp1 gp2 gp3 gp4 gm0 gm1 gm2 gm3 gm4
       hp0 hp1 hp2 hp3 hp4 hm0 hm1 hm2 hm3 hm4 : ℕ),
      g1d 0 (if acSign == 1 then ts + acMag else ts - acMag) asMag radA = (ok0, gp0) ∧
      g1d 1 (if acSign == 1 then ts + acMag else ts - acMag) asMag radA = (ok1, gp1) ∧
      g1d 2 (if acSign == 1 then ts + acMag else ts - acMag) asMag radA = (ok2, gp2) ∧
      g1d 3 (if acSign == 1 then ts + acMag else ts - acMag) asMag radA = (ok3, gp3) ∧
      g1d 4 (if acSign == 1 then ts + acMag else ts - acMag) asMag radA = (ok4, gp4) ∧
      g1d 0 (if acSign == 1 then ts - acMag else ts + acMag) asMag radA = (ok5, gm0) ∧
      g1d 1 (if acSign == 1 then ts - acMag else ts + acMag) asMag radA = (ok6, gm1) ∧
      g1d 2 (if acSign == 1 then ts - acMag else ts + acMag) asMag radA = (ok7, gm2) ∧
      g1d 3 (if acSign == 1 then ts - acMag else ts + acMag) asMag radA = (ok8, gm3) ∧
      g1d 4 (if acSign == 1 then ts - acMag else ts + acMag) asMag radA = (ok9, gm4) ∧
      g1d 0 ((ts + cOff) - c1Off) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB = (ok10, hp0) ∧
      g1d 1 ((ts + cOff) - c1Off) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB = (ok11, hp1) ∧
      g1d 2 ((ts + cOff) - c1Off) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB = (ok12, hp2) ∧
      g1d 3 ((ts + cOff) - c1Off) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB = (ok13, hp3) ∧
      g1d 4 ((ts + cOff) - c1Off) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB = (ok14, hp4) ∧
      g1d 0 ((ts + c1Off) - cOff) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB = (ok15, hm0) ∧
      g1d 1 ((ts + c1Off) - cOff) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB = (ok16, hm1) ∧
      g1d 2 ((ts + c1Off) - cOff) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB = (ok17, hm2) ∧
      g1d 3 ((ts + c1Off) - cOff) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB = (ok18, hm3) ∧
      g1d 4 ((ts + c1Off) - cOff) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB = (ok19, hm4) ∧
      (ok0 && ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && ok8 && ok9 &&
       ok10 && ok11 && ok12 && ok13 && ok14 && ok15 && ok16 && ok17 && ok18 && ok19) = true ∧
      out.2 = outerBpFromG1dGen tmh fdb piHi gp0 gp1 gp2 gp3 gp4 gm0 gm1 gm2 gm3 gm4
        hp0 hp1 hp2 hp3 hp4 hm0 hm1 hm2 hm3 hm4 := by
  dsimp only [] at hout
  rcases peel_guard hok hout with ⟨hgoks, hout⟩
  rcases hg0 : g1d 0 (if acSign == 1 then ts + acMag else ts - acMag) asMag radA with ⟨ok0, gp0⟩
  rcases hg1 : g1d 1 (if acSign == 1 then ts + acMag else ts - acMag) asMag radA with ⟨ok1, gp1⟩
  rcases hg2 : g1d 2 (if acSign == 1 then ts + acMag else ts - acMag) asMag radA with ⟨ok2, gp2⟩
  rcases hg3 : g1d 3 (if acSign == 1 then ts + acMag else ts - acMag) asMag radA with ⟨ok3, gp3⟩
  rcases hg4 : g1d 4 (if acSign == 1 then ts + acMag else ts - acMag) asMag radA with ⟨ok4, gp4⟩
  rcases hg5 : g1d 0 (if acSign == 1 then ts - acMag else ts + acMag) asMag radA with ⟨ok5, gm0⟩
  rcases hg6 : g1d 1 (if acSign == 1 then ts - acMag else ts + acMag) asMag radA with ⟨ok6, gm1⟩
  rcases hg7 : g1d 2 (if acSign == 1 then ts - acMag else ts + acMag) asMag radA with ⟨ok7, gm2⟩
  rcases hg8 : g1d 3 (if acSign == 1 then ts - acMag else ts + acMag) asMag radA with ⟨ok8, gm3⟩
  rcases hg9 : g1d 4 (if acSign == 1 then ts - acMag else ts + acMag) asMag radA with ⟨ok9, gm4⟩
  rcases hg10 : g1d 0 ((ts + cOff) - c1Off) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB with ⟨ok10, hp0⟩
  rcases hg11 : g1d 1 ((ts + cOff) - c1Off) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB with ⟨ok11, hp1⟩
  rcases hg12 : g1d 2 ((ts + cOff) - c1Off) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB with ⟨ok12, hp2⟩
  rcases hg13 : g1d 3 ((ts + cOff) - c1Off) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB with ⟨ok13, hp3⟩
  rcases hg14 : g1d 4 ((ts + cOff) - c1Off) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB with ⟨ok14, hp4⟩
  rcases hg15 : g1d 0 ((ts + c1Off) - cOff) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB with ⟨ok15, hm0⟩
  rcases hg16 : g1d 1 ((ts + c1Off) - cOff) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB with ⟨ok16, hm1⟩
  rcases hg17 : g1d 2 ((ts + c1Off) - cOff) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB with ⟨ok17, hm2⟩
  rcases hg18 : g1d 3 ((ts + c1Off) - cOff) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB with ⟨ok18, hm3⟩
  rcases hg19 : g1d 4 ((ts + c1Off) - cOff) (if s1Off ≥ cOff then s1Off - cOff else cOff - s1Off) radB with ⟨ok19, hm4⟩
  rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9,
      hg10, hg11, hg12, hg13, hg14, hg15, hg16, hg17, hg18, hg19] at hgoks hout
  refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9,
    ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19,
    gp0, gp1, gp2, gp3, gp4, gm0, gm1, gm2, gm3, gm4,
    hp0, hp1, hp2, hp3, hp4, hm0, hm1, hm2, hm3, hm4,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    of_not_eq_false hgoks, ?_⟩
  rw [← hout]
  rfl

private lemma panelOuterBp_sound
    {acSign acMag asMag radA c1Off s1Off radB : ℕ}
    {a b : ℂ} (ha_lt : ‖a‖ < 1) (hb_lt : ‖b‖ < 1)
    (ha_re : |(tailScale : ℝ) * a.re - (signedFromSignMag acSign acMag : ℝ)| ≤ (radA : ℝ))
    (ha_im : |(tailScale : ℝ) * |a.im| - (asMag : ℝ)| ≤ (radA : ℝ))
    (hacSign : acSign ≤ 1)
    (hb_re : |(tailScale : ℝ) * (-b).re - (((c1Off : ℤ) - (csrOff : ℤ) : ℤ) : ℝ)| ≤ (radB : ℝ))
    (hb_im : |(tailScale : ℝ) * |b.im| -
      ((if s1Off ≥ csrOff then s1Off - csrOff else csrOff - s1Off : ℕ) : ℝ)| ≤ (radB : ℝ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ)
    (ha_def : a = evalComplexPoly pengPreprocessorPoly ((r : ℂ) * circleExp θ))
    (hb_def : b = -((r : ℂ) * circleExp θ))
    (hok : (panelOuterBp acSign acMag asMag radA c1Off s1Off radB).1 = true) :
    ‖radialCircleDeriv (multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly) 4 r θ‖ ≤
      ((panelOuterBp acSign acMag asMag radA c1Off s1Off radB).2 : ℝ) / (tailScale : ℝ) := by
  generalize hout : panelOuterBp acSign acMag asMag radA c1Off s1Off radB = out at hok ⊢
  rw [panelOuterBp.eq_1] at hout
  by_cases hac_ge : acMag ≥ tailScale
  · rw [ite_eq_left hac_ge] at hout; subst hout; cases hok
  · rw [ite_eq_right hac_ge] at hout
    have hac_lt : acMag < tailScale := Nat.lt_of_not_le hac_ge
    obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9,
      ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19,
      gp0, gp1, gp2, gp3, gp4, gm0, gm1, gm2, gm3, gm4,
      hp0, hp1, hp2, hp3, hp4, hm0, hm1, hm2, hm3, hm4,
      hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9,
      hg10, hg11, hg12, hg13, hg14, hg15, hg16, hg17, hg18, hg19,
      hoks, hout_bp⟩ :=
      panelOuterBp_gen_unpack tailScale csrOff tailMulHi fdb4Nat piDivTwoHiS g1dOuterNat
        acSign acMag asMag radA c1Off s1Off radB out hok hout
    rw [hout_bp]
    exact panel_outer_branch_sound ha_lt hb_lt ha_re ha_im hacSign hb_re hb_im
      hr0 hr1 θ ha_def hb_def hac_lt
      hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9
      hg10 hg11 hg12 hg13 hg14 hg15 hg16 hg17 hg18 hg19 hoks

private lemma runPanels192_spec {r : ℝ} (hr_lo : 9999999 / 10000000 < r) (hr1 : r < 1)
    {zStep : ℕ} (hvStep : validCSR zStep = true)
    (hzStep : ComplexBallS (circleExp (((2 * 15707960 : ℕ) : ℝ) / ((2 * 1920000000 : ℕ) : ℝ)))
      (unpackCSR zStep)) :
    ∀ (rem : ℕ), rem ≤ 192 →
      ∀ (zCur intSq : ℕ),
        (0 < rem → 192 - rem ≠ 191 → (192 - rem) % 4 ≠ 0 →
          validCSR zCur = true ∧
            ComplexBallS
              (circleExp ((((2 * (192 - rem) + 1) * 15707960 : ℕ) : ℝ) /
                ((2 * 1920000000 : ℕ) : ℝ)))
              (unpackCSR zCur)) →
        (runPanels192 rem zCur zStep intSq).1 = true →
        ∃ B : Fin 192 → ℝ,
          (∀ i : Fin 192, 192 - rem ≤ i.1 →
            ∀ θ ∈ Set.Icc (panelTheta i.castSucc) (panelTheta i.succ),
              ‖radialCircleDeriv (multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly)
                4 r θ‖ ≤ B i) ∧
          (intSq : ℝ) / (tailScale : ℝ) ^ 2 +
            (∑ i ∈ Finset.univ.filter (fun i : Fin 192 => 192 - rem ≤ i.1),
              (panelTheta i.succ - panelTheta i.castSucc) * (B i) ^ 2) ≤
            ((runPanels192 rem zCur zStep intSq).2 : ℝ) / (tailScale : ℝ) ^ 2 := by
  intro rem
  induction rem with
  | zero =>
      intro _ zCur intSq _ _
      refine ⟨fun _ => 0, fun i hi => absurd i.2 (by omega), ?_⟩
      have hemp : Finset.univ.filter (fun i : Fin 192 => 192 - 0 ≤ i.1) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact Nat.not_le_of_lt i.2
      rw [hemp, Finset.sum_empty, add_zero]
      simp only [runPanels192, le_rfl]
  | succ rem ih =>
      intro hrem zCur intSq hzCur hrun
      have hr0 : 0 < r := by linarith
      generalize hout : runPanels192 (rem + 1) zCur zStep intSq = out at hrun ⊢
      rw [runPanels192.eq_2] at hout
      set idx := 192 - (rem + 1)
      have hidx : idx < 192 := by omega
      set tLoN := idx * 15707960
      set tHiN := if idx == 191 then 192 * 15707964 else (idx + 1) * 15707960
      set dthN := tHiN - tLoN
      set okInit :=
        if idx == 191 then trigNat12Valid (tLoN + tHiN) (2 * 1920000000)
        else if idx % 4 == 0 then trigNat12Valid ((2 * idx + 1) * 15707960) (2 * 1920000000)
        else true
      set z1 :=
        if idx == 191 then trigNat12 (tLoN + tHiN) (2 * 1920000000)
        else if idx % 4 == 0 then trigNat12 ((2 * idx + 1) * 15707960) (2 * 1920000000)
        else zCur
      rcases peel_guard hrun hout with ⟨hg0, hout⟩
      generalize hbOut_sym : panelBuildBases z1 = bOut at hout
      rcases bOut with ⟨okB, z2, bases⟩; dsimp only [] at hout
      rcases peel_guard hrun hout with ⟨hgB, hout⟩
      generalize hpOut_sym : evalPengPoly41 bases z1 z2 = pOut at hout
      rcases pOut with ⟨okP, rp, rn, ip, in_, aErr⟩; dsimp only [] at hout
      rcases peel_guard hrun hout with ⟨hgP, hout⟩
      generalize hacSign_sym : (if rp ≥ rn then (1 : ℕ) else 0) = acSign at hout
      generalize hacMag_sym : ((if rp ≥ rn then rp - rn else rn - rp) >>> 30) = acMag at hout
      generalize hasMag_sym : ((if ip ≥ in_ then ip - in_ else in_ - ip) >>> 30) = asMag at hout
      generalize hradA_sym :
        (2003 + ((0x3fffffff + aErr) >>> 30) +
          (2 * 1920000000 - 1 + eulerA1S * dthN) / (2 * 1920000000)) = radA at hout
      generalize hc1Off_sym : (z1 &&& mask64) = c1Off at hout
      generalize hs1Off_sym : ((z1 >>> 64) &&& mask64) = s1Off at hout
      generalize hr1_sym : (z1 >>> 128) = r1 at hout
      generalize hradB_sym :
        (2000 + r1 + (2 * 1920000000 - 1 + tailScale * dthN) / (2 * 1920000000)) = radB at hout
      generalize hzNext_sym :
        (if (decide (idx < 191) && (idx + 1) % 4 != 0) = true then cMulNat z1 zStep else z1) = zNext at hout
      have hacSign_def := hacSign_sym.symm
      have hacMag_def := hacMag_sym.symm
      have hasMag_def := hasMag_sym.symm
      have hradA_def := hradA_sym.symm
      have hc1Off_def := hc1Off_sym.symm
      have hs1Off_def := hs1Off_sym.symm
      have hr1_def := hr1_sym.symm
      have hradB_def := hradB_sym.symm
      have hzNext_def := hzNext_sym.symm
      rcases peel_guard hrun hout with ⟨hgN, hout⟩
      generalize hbpOut_sym :
        (if idx < 65 then panelInnerBp idx acMag asMag radA
         else panelOuterBp acSign acMag asMag radA c1Off s1Off radB) = bpOut at hout
      rcases bpOut with ⟨okBp, bp⟩; dsimp only [] at hout
      rcases peel_guard hrun hout with ⟨hgBp, hout⟩
      generalize hdthS_sym : ((1920000000 - 1 + dthN * tailScale) / 1920000000) = dthS at hout
      generalize hnextSq_sym : (intSq + dthS * ((0x3fffffff + bp * bp) >>> 30)) = nextSq at hout
      have hdthS_def := hdthS_sym.symm
      have hnextSq_def := hnextSq_sym.symm
      rcases of_not_or_not_eq_false hg0 with ⟨hokInit, hv1⟩
      have hokB : okB = true := of_not_eq_false hgB
      have hokP : okP = true := of_not_eq_false hgP
      have hvNext : validCSR zNext = true := of_not_eq_false hgN
      have hokBp : okBp = true := of_not_eq_false hgBp
      let θ₀ : ℝ := ((tLoN + tHiN : ℕ) : ℝ) / ((2 * 1920000000 : ℕ) : ℝ)
      have hz1 : ComplexBallS (circleExp θ₀) (unpackCSR z1) := by
        by_cases h191 : idx = 191
        · have hb191 : (idx == 191) = true := beq_iff_eq.mpr h191
          have hz1_eq : z1 = trigNat12 (tLoN + tHiN) (2 * 1920000000) := by
            dsimp only [z1]; rw [ite_eq_left hb191]
          have hok_eq : trigNat12Valid (tLoN + tHiN) (2 * 1920000000) = true := by
            dsimp only [okInit] at hokInit; rwa [ite_eq_left hb191] at hokInit
          rw [hz1_eq]
          exact (trigNat12_sound (by decide)
            (by dsimp only [tLoN, tHiN]; rw [hb191, ite_eq_left rfl]; dsimp only [idx] at h191 ⊢; rw [h191]; decide) hok_eq).2
        · have hb191 : (idx == 191) = false := beq_eq_false_iff_ne.mpr h191
          have hθ₀_eq : θ₀ = (((2 * idx + 1) * 15707960 : ℕ) : ℝ) / ((2 * 1920000000 : ℕ) : ℝ) := by
            dsimp only [θ₀, tLoN, tHiN]; rw [hb191, ite_eq_right Bool.noConfusion]
            have hnum : idx * 15707960 + (idx + 1) * 15707960 = (2 * idx + 1) * 15707960 := by omega
            rw [hnum]
          by_cases hmod4 : idx % 4 = 0
          · have hbmod4 : (idx % 4 == 0) = true := beq_iff_eq.mpr hmod4
            have hz1_eq : z1 = trigNat12 ((2 * idx + 1) * 15707960) (2 * 1920000000) := by
              dsimp only [z1]; rw [hb191, ite_eq_right Bool.noConfusion, ite_eq_left hbmod4]
            have hok_eq : trigNat12Valid ((2 * idx + 1) * 15707960) (2 * 1920000000) = true := by
              dsimp only [okInit] at hokInit
              rwa [hb191, ite_eq_right Bool.noConfusion, ite_eq_left hbmod4] at hokInit
            rw [hz1_eq, hθ₀_eq]
            exact (trigNat12_sound (by decide) (by omega) hok_eq).2
          · have hbmod4 : (idx % 4 == 0) = false := beq_eq_false_iff_ne.mpr hmod4
            have hz1_eq : z1 = zCur := by
              dsimp only [z1]
              rw [hb191, ite_eq_right Bool.noConfusion, hbmod4, ite_eq_right Bool.noConfusion]
            rw [hz1_eq, hθ₀_eq]
            exact (hzCur (Nat.succ_pos rem) h191 hmod4).2
      have hokB_raw : (panelBuildBases z1).1 = true := by
        rw [hbOut_sym]; exact hokB
      have hb_all := panelBuildBases_sound θ₀ hv1 hz1 hokB_raw
      dsimp only [] at hb_all
      rw [hbOut_sym] at hb_all
      rcases hb_all with ⟨hv2, hz2, hbases⟩
      have hokP_raw : (evalPengPoly41 bases z1 z2).1 = true := by
        rw [hpOut_sym]; exact hokP
      have hp_both := evalPengPoly41_sound bases θ₀ hv2 hz2 hbases hokP_raw
      dsimp only [] at hp_both
      rw [hpOut_sym] at hp_both
      rcases hp_both with ⟨hp_re, hp_im⟩
      have hzNext_inv :
          0 < rem → 192 - rem ≠ 191 → (192 - rem) % 4 ≠ 0 →
            validCSR zNext = true ∧
              ComplexBallS
                (circleExp ((((2 * (192 - rem) + 1) * 15707960 : ℕ) : ℝ) /
                  ((2 * 1920000000 : ℕ) : ℝ)))
                (unpackCSR zNext) := by
        intro hrem_pos hne191 hmod4_next
        have hidx_succ : 192 - rem = idx + 1 := by omega
        have hidx_lt191 : idx < 191 := by omega
        rw [hidx_succ] at hmod4_next ⊢
        have hcond : (decide (idx < 191) && (idx + 1) % 4 != 0) = true := by
          simp [hidx_lt191, hmod4_next]
        have hzN_eq : zNext = cMulNat z1 zStep := by
          rw [hzNext_def, hcond, ite_eq_left rfl]
        refine ⟨hvNext, ?_⟩
        rw [hzN_eq] at hvNext ⊢
        have hb191 : (idx == 191) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hθ₀_eq : θ₀ = (((2 * idx + 1) * 15707960 : ℕ) : ℝ) / ((2 * 1920000000 : ℕ) : ℝ) := by
          dsimp only [θ₀, tLoN, tHiN]; rw [hb191, ite_eq_right Bool.noConfusion]
          have hnum : idx * 15707960 + (idx + 1) * 15707960 = (2 * idx + 1) * 15707960 := by omega
          rw [hnum]
        have hmul_ce :
            circleExp ((((2 * (idx + 1) + 1) * 15707960 : ℕ) : ℝ) / ((2 * 1920000000 : ℕ) : ℝ)) =
              circleExp θ₀ *
                circleExp (((2 * 15707960 : ℕ) : ℝ) / ((2 * 1920000000 : ℕ) : ℝ)) := by
          rw [hθ₀_eq]; unfold circleExp; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hmul_ce]
        exact cMulNat_sound hv1 hvStep hvNext hz1 hzStep
      have hdth_panel :
          panelTheta (⟨idx, hidx⟩ : Fin 192).succ -
            panelTheta (⟨idx, hidx⟩ : Fin 192).castSucc ≤
            (dthN : ℝ) / ((1920000000 : ℕ) : ℝ) := by
        have htLo_le : tLoN ≤ tHiN := by
          dsimp only [tLoN, tHiN]
          by_cases h191 : idx = 191
          · rw [beq_iff_eq.mpr h191, ite_eq_left rfl]; dsimp only [idx] at h191 ⊢; rw [h191]; decide
          · rw [beq_eq_false_iff_ne.mpr h191, ite_eq_right Bool.noConfusion]; omega
        rw [show (dthN : ℝ) = (tHiN : ℝ) - (tLoN : ℝ) from Nat.cast_sub htLo_le]
        unfold panelTheta
        have hcs : (⟨idx, hidx⟩ : Fin 192).castSucc.1 ≠ 192 := by simp; omega
        have hcs_val : ((⟨idx, hidx⟩ : Fin 192).castSucc : ℕ) = idx := rfl
        rw [ite_eq_right hcs, hcs_val]
        by_cases h191 : idx = 191
        · have hb191 : (idx == 191) = true := beq_iff_eq.mpr h191
          have hs192 : (⟨idx, hidx⟩ : Fin 192).succ.1 = 192 := by dsimp [Fin.succ]; omega
          rw [ite_eq_left hs192]
          have hpi : π < 31415927 / 10000000 := by linarith [Real.pi_lt_d20]
          dsimp only [tHiN, tLoN]
          rw [hb191, ite_eq_left rfl]
          dsimp only [idx] at h191 ⊢
          rw [h191]; norm_num; linarith
        · have hs_ne : (⟨idx, hidx⟩ : Fin 192).succ.1 ≠ 192 := by simp; omega
          have hs_val : ((⟨idx, hidx⟩ : Fin 192).succ : ℕ) = idx + 1 := rfl
          rw [ite_eq_right hs_ne, hs_val]
          have hb191 : (idx == 191) = false := beq_eq_false_iff_ne.mpr h191
          dsimp only [tHiN, tLoN]
          rw [hb191, ite_eq_right Bool.noConfusion]; linarith
      have h2dTh_eq : ((2 * 1920000000 : ℕ) : ℝ) = (2 * 1920000000 : ℝ) := by norm_num
      have hz1_pert : ComplexBallS
          (circleExp ((((idx * 15707960) +
            (if idx == 191 then 192 * 15707964 else (idx + 1) * 15707960) : ℕ) : ℝ) /
              (2 * 1920000000 : ℝ)))
          (unpackCSR z1) := by
        have h := hz1; dsimp only [θ₀, tLoN, tHiN] at h; rwa [h2dTh_eq] at h
      have hp_re_pert : |(tailScale : ℝ) ^ 2 *
          (evalComplexPoly pengPreprocessorPoly
            (circleExp ((((idx * 15707960) +
              (if idx == 191 then 192 * 15707964 else (idx + 1) * 15707960) : ℕ) : ℝ) /
                (2 * 1920000000 : ℝ)))).re -
          ((rp : ℝ) - (rn : ℝ))| ≤ (aErr : ℝ) := by
        have h := hp_re; dsimp only [θ₀, tLoN, tHiN] at h; rwa [h2dTh_eq] at h
      have hp_im_pert : |(tailScale : ℝ) ^ 2 *
          (evalComplexPoly pengPreprocessorPoly
            (circleExp ((((idx * 15707960) +
              (if idx == 191 then 192 * 15707964 else (idx + 1) * 15707960) : ℕ) : ℝ) /
                (2 * 1920000000 : ℝ)))).im -
          ((ip : ℝ) - (in_ : ℝ))| ≤ (aErr : ℝ) := by
        have h := hp_im; dsimp only [θ₀, tLoN, tHiN] at h; rwa [h2dTh_eq] at h
      have hbp_bd :
          ∀ θ ∈ Set.Icc (panelTheta (⟨idx, hidx⟩ : Fin 192).castSucc)
            (panelTheta (⟨idx, hidx⟩ : Fin 192).succ),
            ‖radialCircleDeriv (multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly)
              4 r θ‖ ≤ (bp : ℝ) / (tailScale : ℝ) := by
        intro θ hθ
        rcases panel_perturb_bounds hidx hv1 hz1_pert hp_re_pert hp_im_pert hr_lo hr1 hθ
          with ⟨hacS, ha_lt, hb_lt, hare, haim, hbre, hbim⟩
        rw [← hacSign_def] at hacS hare
        rw [← hacMag_def] at hare
        rw [← hasMag_def] at haim
        have hradA_eq : 2003 + ((0x3fffffff + aErr) >>> 30) +
            (3839999999 + eulerA1S * dthN) / 3840000000 = radA := hradA_def.symm
        rw [hradA_eq] at hare haim
        rw [← hc1Off_def] at hbre
        rw [← hs1Off_def] at hbim
        have hradB_eq : 2000 + (z1 >>> 128) +
            (3839999999 + tailScale * dthN) / 3840000000 = radB := by
          rw [hr1_def] at hradB_def; exact hradB_def.symm
        rw [hradB_eq] at hbre hbim
        by_cases hbranch : idx < 65
        · rw [ite_eq_left hbranch] at hbpOut_sym
          have hok_in : (panelInnerBp idx acMag asMag radA).1 = true := by
            rw [hbpOut_sym]; exact hokBp
          have hbd_in := panelInnerBp_sound hacS hare haim hr0 hr1 θ rfl hok_in
          rwa [hbpOut_sym] at hbd_in
        · rw [ite_eq_right hbranch] at hbpOut_sym
          have hok_out : (panelOuterBp acSign acMag asMag radA c1Off s1Off radB).1 = true := by
            rw [hbpOut_sym]; exact hokBp
          have hbd_out := panelOuterBp_sound ha_lt hb_lt hare haim hacS hbre hbim
            hr0 hr1 θ rfl rfl hok_out
          rwa [hbpOut_sym] at hbd_out
      have hite_eq :
          (if nextSq == 0 then runPanels192 rem zNext zStep 0
           else runPanels192 rem zNext zStep nextSq) =
          runPanels192 rem zNext zStep nextSq := by
        by_cases h0 : (nextSq == 0) = true
        · rw [ite_eq_left h0]; rw [beq_iff_eq] at h0; rw [h0]
        · rw [ite_eq_right h0]
      rw [hite_eq] at hout
      rw [← hout] at hrun ⊢
      rcases ih (by omega) zNext nextSq hzNext_inv hrun with ⟨B_rest, hB_rest, hsum_rest⟩
      let i₀ : Fin 192 := ⟨idx, hidx⟩
      let B : Fin 192 → ℝ := Function.update B_rest i₀ ((bp : ℝ) / (tailScale : ℝ))
      have hidx_succ : 192 - rem = idx + 1 := by omega
      rw [hidx_succ] at hB_rest hsum_rest
      refine ⟨B, fun i hi θ hθ => ?_, ?_⟩
      · by_cases hieq : i = i₀
        · subst hieq; dsimp [B]; rw [Function.update_self]; exact hbp_bd θ hθ
        · dsimp [B]; rw [Function.update_of_ne hieq]
          have hne_val : i.1 ≠ idx := fun h => hieq (Fin.ext h)
          exact hB_rest i (by omega) θ hθ
      · have hfilt : Finset.univ.filter (fun i : Fin 192 => idx ≤ i.1) =
            insert i₀ (Finset.univ.filter (fun i : Fin 192 => idx + 1 ≤ i.1)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hle
            by_cases he : i.1 = idx
            · left; exact Fin.ext he
            · right; omega
          · rintro (rfl | hgt)
            · exact le_rfl
            · omega
        have hnot_mem : i₀ ∉ Finset.univ.filter (fun i : Fin 192 => idx + 1 ≤ i.1) := by
          simp [i₀]
        rw [hfilt, Finset.sum_insert hnot_mem]
        have hBi₀ : B i₀ = (bp : ℝ) / (tailScale : ℝ) := by dsimp [B]; rw [Function.update_self]
        have hrest_eq :
            (∑ i ∈ Finset.univ.filter (fun i : Fin 192 => idx + 1 ≤ i.1),
              (panelTheta i.succ - panelTheta i.castSucc) * (B i) ^ 2) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin 192 => idx + 1 ≤ i.1),
              (panelTheta i.succ - panelTheta i.castSucc) * (B_rest i) ^ 2 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := fun h => hnot_mem (h ▸ hi)
          dsimp [B]; rw [Function.update_of_ne hne]
        rw [hBi₀, hrest_eq]
        have hstep := panel_step_accum (intSq := intSq) (bp := bp) hidx hdth_panel
        dsimp only [] at hstep
        have hdthS_eq : (1919999999 + dthN * tailScale) / 1920000000 = dthS := hdthS_def.symm
        rw [hdthS_eq] at hstep
        rw [← hnextSq_def] at hstep
        linarith

private lemma peel_bool_guard {c : Bool} {rest : Bool}
    (h : (if c then false else rest) = true) :
    c = false ∧ rest = true := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

private lemma checkPanels192_unpack (h : checkPanels192 = true) :
    ∃ (zStep : ℕ) (res : Bool × ℕ),
      trigNat12Valid (2 * 15707960) (2 * 1920000000) = true ∧
      zStep = trigNat12 (2 * 15707960) (2 * 1920000000) ∧
      validCSR zStep = true ∧
      res = runPanels192 192 zStep zStep 0 ∧
      res.1 = true ∧
      tailMulHi twoDivPiHiS ((0x3fffffff + res.2) >>> 30) ≤
        certifiedC4Cap * certifiedC4Cap * tailScale := by
  rw [checkPanels192.eq_1] at h
  rcases peel_bool_guard h with ⟨hg1, h⟩
  change
    (if (!validCSR (trigNat12 (2 * 15707960) (2 * 1920000000))) = true then false
     else if (!(runPanels192 192 (trigNat12 (2 * 15707960) (2 * 1920000000))
       (trigNat12 (2 * 15707960) (2 * 1920000000)) 0).1) = true then false
     else decide
       (tailMulHi twoDivPiHiS
         ((0x3fffffff + (runPanels192 192 (trigNat12 (2 * 15707960) (2 * 1920000000))
           (trigNat12 (2 * 15707960) (2 * 1920000000)) 0).2) >>> 30) ≤
         certifiedC4Cap * certifiedC4Cap * tailScale)) = true at h
  generalize hres_sym :
    runPanels192 192 (trigNat12 (2 * 15707960) (2 * 1920000000))
      (trigNat12 (2 * 15707960) (2 * 1920000000)) 0 = res at h
  generalize hzStep_sym : trigNat12 (2 * 15707960) (2 * 1920000000) = zStep at h hres_sym
  rcases peel_bool_guard h with ⟨hg2, h⟩
  rcases peel_bool_guard h with ⟨hg3, h⟩
  refine ⟨zStep, res, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact of_not_eq_false hg1
  · rfl
  · exact of_not_eq_false hg2
  · exact hres_sym.symm
  · exact of_not_eq_false hg3
  · exact decide_eq_true_eq.mp h

theorem integral_radialCircleDeriv_four_peng_sq_le
    {r : ℝ} (hr_lo : 9999999 / 10000000 < r) (hr1 : r < 1) :
    (2 / π) *
      (∫ θ in Set.Icc (0 : ℝ) (π / 2),
        ‖radialCircleDeriv (multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly)
          4 r θ‖ ^ 2) ≤
      (certifiedC4Cap : ℝ) ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hS : (0 : ℝ) < (tailScale : ℝ) := tailScale_real_pos
  rcases checkPanels192_unpack all_three_tail_certificates_true.2.2 with
    ⟨zStep, res, htv, hzStep_def, hvStep, hres_def, hres1, hcap⟩
  have hzStep : ComplexBallS
      (circleExp (((2 * 15707960 : ℕ) : ℝ) / ((2 * 1920000000 : ℕ) : ℝ)))
      (unpackCSR zStep) := by
    rw [hzStep_def]
    exact (trigNat12_sound (by decide) (by decide) htv).2
  have hres1_run : (runPanels192 192 zStep zStep 0).1 = true := by
    rw [← hres_def]; exact hres1
  rcases runPanels192_spec hr_lo hr1 hvStep hzStep 192 le_rfl zStep 0
    (fun _ _ h => absurd rfl h) hres1_run with ⟨B, hB_raw, hsum_raw⟩
  rw [← hres_def] at hsum_raw
  have hB : ∀ i : Fin 192,
      ∀ θ ∈ Set.Icc (panelTheta i.castSucc) (panelTheta i.succ),
        ‖radialCircleDeriv (multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly)
          4 r θ‖ ≤ B i := fun i => hB_raw i (Nat.zero_le _)
  have hsumB : (∑ i : Fin 192, (panelTheta i.succ - panelTheta i.castSucc) * (B i) ^ 2) ≤
      (res.2 : ℝ) / (tailScale : ℝ) ^ 2 := by
    have hfilt : Finset.univ.filter (fun i : Fin 192 => 192 - 192 ≤ i.1) = Finset.univ := by
      ext i; simp
    rw [hfilt, Nat.cast_zero, zero_div, zero_add] at hsum_raw
    exact hsum_raw
  have hsum_abs := (summable_and_tsum_multiGaussianPolyCoeff
    measurable_doublyPeriodicShift polyL1Norm_pengPreprocessorPoly_le_one).1
  have hcont : Continuous
      (radialCircleDeriv (multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly) 4 r) :=
    continuous_iff_continuousAt.mpr fun θ =>
      (hasDerivAt_radialCircleDeriv hsum_abs 4 (le_of_lt hr0) hr1 θ).continuousAt
  have hpan := integral_Icc_norm_sq_le_panels hcont panelTheta B
    panelTheta_zero panelTheta_last panelTheta_mono hB
  have hint_nn : 0 ≤ ∫ θ in Set.Icc (0 : ℝ) (π / 2),
      ‖radialCircleDeriv (multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly)
        4 r θ‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hint_S :
      (∫ θ in Set.Icc (0 : ℝ) (π / 2),
        ‖radialCircleDeriv (multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly)
          4 r θ‖ ^ 2) ≤
      ((((0x3fffffff + res.2) >>> 30 : ℕ)) : ℝ) / (tailScale : ℝ) := by
    have hceil : (res.2 : ℝ) / (tailScale : ℝ) ≤ ((((0x3fffffff + res.2) >>> 30 : ℕ)) : ℝ) := by
      rw [Nat.shiftRight_eq_div_pow, show 2 ^ 30 = tailScale by rfl]
      exact real_div_le_nat_ceil_div_left tailScale_pos rfl
    calc
      (∫ θ in Set.Icc (0 : ℝ) (π / 2),
          ‖radialCircleDeriv (multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly)
            4 r θ‖ ^ 2)
          ≤ (res.2 : ℝ) / (tailScale : ℝ) ^ 2 := hpan.trans hsumB
      _ = ((res.2 : ℝ) / (tailScale : ℝ)) / (tailScale : ℝ) := by ring
      _ ≤ ((((0x3fffffff + res.2) >>> 30 : ℕ)) : ℝ) / (tailScale : ℝ) :=
            div_le_div_of_nonneg_right hceil (le_of_lt hS)
  have hprod := tailMulHi_sound (by positivity) hint_nn two_div_pi_le_S hint_S
  refine hprod.trans ?_
  rw [div_le_iff₀ hS]
  have hcap_r : (tailMulHi twoDivPiHiS ((0x3fffffff + res.2) >>> 30) : ℝ) ≤
      ((certifiedC4Cap * certifiedC4Cap * tailScale : ℕ) : ℝ) := Nat.cast_le.mpr hcap
  push_cast at hcap_r
  nlinarith

lemma pengPreprocessorPoly_coeff_even_eq_zero {m : ℕ} (hm : Even m) :
    pengPreprocessorPoly.coeff m = 0 := by
  unfold pengPreprocessorPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [Polynomial.coeff_monomial]
  have hne : pengPolyDeg d ≠ m := fun heq =>
    (Nat.not_even_iff_odd.mpr (odd_pengPolyDeg d)) (heq ▸ hm)
  exact ite_eq_right hne

/-- **Certified Odd-Mode `ℓ¹` Tail Bound at Degree `N = 2943`**:
`∑_{k ≥ 0} |c(k + 2945)| ≤ 40 / 10000000 = 4 × 10⁻⁶` for `(doublyPeriodicShift, pengPreprocessorPoly)`. -/
theorem tail_pengPreprocessorPoly_2943 :
    (∑' k : ℕ,
      |multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly (k + 2943 + 2)|) ≤
      40 / 10000000 := by
  have heven : ∀ m, Even m →
      multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly m = 0 :=
    fun m hm => multiGaussianPolyCoeff_even_eq_zero
      measurable_doublyPeriodicShift doublyPeriodicShift_neg
      (fun _ h => pengPreprocessorPoly_coeff_even_eq_zero h) hm
  have hsum := (summable_and_tsum_multiGaussianPolyCoeff
    measurable_doublyPeriodicShift polyL1Norm_pengPreprocessorPoly_le_one).1
  refine odd_tail_le_of_near_one_radial_fourth_deriv_bound
    (r₀ := (9999999 / 10000000 : ℝ)) (C := (certifiedC4Cap : ℝ))
    heven hsum (by norm_num)
    (fun r hr_max hr1 => integral_radialCircleDeriv_four_peng_sq_le
      ((le_max_right (0 : ℝ) (9999999 / 10000000)).trans_lt hr_max) hr1)
    (N := 2943) ⟨1471, by decide⟩
    (T := (40 / 10000000 : ℝ)) (by norm_num)
    (by unfold certifiedC4Cap; norm_num)

/-- Companion certified tail bound at cutoff `N = 2687`: `tail ≤ 55 / 10000000 = 5.5 × 10⁻⁶`. -/
theorem tail_pengPreprocessorPoly_2687 :
    (∑' k : ℕ,
      |multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly (k + 2687 + 2)|) ≤
      55 / 10000000 := by
  have heven : ∀ m, Even m →
      multiGaussianPolyCoeff doublyPeriodicShift pengPreprocessorPoly m = 0 :=
    fun m hm => multiGaussianPolyCoeff_even_eq_zero
      measurable_doublyPeriodicShift doublyPeriodicShift_neg
      (fun _ h => pengPreprocessorPoly_coeff_even_eq_zero h) hm
  have hsum := (summable_and_tsum_multiGaussianPolyCoeff
    measurable_doublyPeriodicShift polyL1Norm_pengPreprocessorPoly_le_one).1
  refine odd_tail_le_of_near_one_radial_fourth_deriv_bound
    (r₀ := (9999999 / 10000000 : ℝ)) (C := (certifiedC4Cap : ℝ))
    heven hsum (by norm_num)
    (fun r hr_max hr1 => integral_radialCircleDeriv_four_peng_sq_le
      ((le_max_right (0 : ℝ) (9999999 / 10000000)).trans_lt hr_max) hr1)
    (N := 2687) ⟨1343, by decide⟩
    (T := (55 / 10000000 : ℝ)) (by norm_num)
    (by unfold certifiedC4Cap; norm_num)

end

end TruthMines.RealGrothendieckConstant
