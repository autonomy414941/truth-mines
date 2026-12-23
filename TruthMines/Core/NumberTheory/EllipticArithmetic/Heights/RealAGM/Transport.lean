/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeight
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Transport of the actual local Tate height along homogeneous Kummer maps -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.RealAGM

open WeierstrassCurve
open Filter
open scoped Matrix Topology BigOperators
open TateKummer

noncomputable section

private theorem iterDup_rep (W : WeierstrassCurve ℝ) (P : W.toAffine.Point) (n : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ (duplicationLift W)^[n] P.xRep = c • ((2 ^ n : ℕ) • P).xRep := by
  induction n with
  | zero => exact ⟨1,one_ne_zero,by simp⟩
  | succ n ih =>
    have hm : (2 ^ (n+1) : ℕ) • P = (2 : ℕ) • ((2 ^ n : ℕ) • P) := by
      rw [pow_succ,mul_nsmul]
    rw [hm,Function.iterate_succ_apply']
    exact duplicationLift_eq_smul_of_rep W ih

/-- The genuine homogeneous duplication lift is nonzero at every step of an actual point orbit. -/
theorem iterDup_ne_zero (W : WeierstrassCurve ℝ) (P : W.toAffine.Point) (n : ℕ) :
    (duplicationLift W)^[n] P.xRep ≠ 0 := by
  obtain ⟨c,hc,h⟩ := iterDup_rep W P n
  rw [h]
  exact smul_ne_zero hc ((2 ^ n : ℕ) • P).xRep_ne_zero

private theorem iterDup_log_eq (v : AbsoluteValue ℝ ℝ)
    (W : WeierstrassCurve ℝ) (P : W.toAffine.Point) (n : ℕ) :
    (1/4 : ℝ)^n * Real.log (radius v ((duplicationLift W)^[n] P.xRep)) =
      Real.log (radius v P.xRep) + ∑ j ∈ Finset.range n, localTateSeriesTerm v W P j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlog := logDuplicationRatio_eq_of_scaled_representative v W ((2 ^ n : ℕ) • P)
      (iterDup_rep W P n)
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, localTateSeriesTerm, hlog, Function.iterate_succ_apply',
      pow_succ]
    ring

/-- The log-radius limit of repeated genuine Kummer duplication is the existing local Tate height in the full x-height convention. -/
theorem iterDup_log_tendsto (v : AbsoluteValue ℝ ℝ)
    (W : WeierstrassCurve ℝ) [W.IsElliptic] (P : W.toAffine.Point) :
    Tendsto (fun n ↦ (1/4 : ℝ)^n * Real.log (radius v ((duplicationLift W)^[n] P.xRep)))
      atTop (𝓝 (2 * localNumberFieldNeronTateHeight v W P)) := by
  have htarget : 2 * localNumberFieldNeronTateHeight v W P =
      Real.log (radius v P.xRep) + ∑' j, localTateSeriesTerm v W P j := by
    unfold localNumberFieldNeronTateHeight radius
    ring
  simp_rw [iterDup_log_eq,htarget]
  exact tendsto_const_nhds.add ((summable_localTateSeriesTerm v W P).hasSum.tendsto_sum_nat)

private theorem iterDup_smul (W : WeierstrassCurve ℝ) (x : Fin 2 → ℝ) (c : ℝ) (n : ℕ) :
    (duplicationLift W)^[n] (c • x) =
      c^(4^n : ℕ) • (duplicationLift W)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,duplicationLift_smul, ← pow_mul,
      ← pow_succ,Function.iterate_succ_apply']

private theorem normalizedIterDup_log_smul (v : AbsoluteValue ℝ ℝ)
    (W : WeierstrassCurve ℝ) (P : W.toAffine.Point) (c : ℝ) (hc : c ≠ 0) (n : ℕ) :
    (1/4 : ℝ)^n * Real.log (radius v ((duplicationLift W)^[n] (c • P.xRep))) =
      Real.log (v c) + (1/4 : ℝ)^n * Real.log (radius v ((duplicationLift W)^[n] P.xRep)) := by
  rw [iterDup_smul, logRadius_smul _ (pow_ne_zero _ hc) (iterDup_ne_zero W P n),
    v.map_pow,Real.log_pow]
  push_cast
  have h : (1/4 : ℝ)^n * (4:ℝ)^n = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (Real.log (v c)) * h

/-- A discrepancy bounded by a constant times the duplication-decay factor vanishes. -/
theorem comparePowerLog (f g : ℕ → ℝ) (C : ℝ)
    (h : ∀ n, ‖f n - g n‖ ≤ (1/4 : ℝ)^n * C) :
    Tendsto (fun n ↦ f n - g n) atTop (𝓝 0) := by
  have hd := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) < 1)).mul_const C
  exact squeeze_zero_norm' (.of_forall h) (by simpa only [zero_mul] using hd)

/-- A homogeneous semiconjugacy of the actual quartics transports local Tate heights with its representative scale. -/
theorem tateHeight_semiconjugacy (v : AbsoluteValue ℝ ℝ)
    (W V : WeierstrassCurve ℝ) [W.IsElliptic] [V.IsElliptic]
    (P : W.toAffine.Point) (Q : V.toAffine.Point) (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (e C c : ℝ) (hc : c ≠ 0) (hPQ : Φ P.xRep = c • Q.xRep)
    (hΦ : ∀ X, Φ (duplicationLift W X) = duplicationLift V (Φ X))
    (hbound : ∀ X, X ≠ 0 →
      |Real.log (radius v (Φ X)) - e * Real.log (radius v X)| ≤ C) :
    Real.log (v c) + 2 * localNumberFieldNeronTateHeight v V Q =
      e * (2 * localNumberFieldNeronTateHeight v W P) := by
  let F (n : ℕ) := (1/4 : ℝ)^n * Real.log (radius v ((duplicationLift V)^[n] (Φ P.xRep)))
  let G (n : ℕ) := (1/4 : ℝ)^n * Real.log (radius v ((duplicationLift W)^[n] P.xRep))
  have hIter (n : ℕ) :
      (duplicationLift V)^[n] (Φ P.xRep) = Φ ((duplicationLift W)^[n] P.xRep) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,hΦ]
  have hF : Tendsto F atTop (𝓝 (Real.log (v c)+2*localNumberFieldNeronTateHeight v V Q)) := by
    simp_rw [F,hPQ,normalizedIterDup_log_smul v V Q c hc]
    exact tendsto_const_nhds.add (iterDup_log_tendsto v V Q)
  have hG : Tendsto G atTop (𝓝 (2*localNumberFieldNeronTateHeight v W P)) :=
    iterDup_log_tendsto v W P
  have hdiff := comparePowerLog F (fun n ↦ e * G n) C (fun n ↦ by
    have heq : F n - e * G n = (1/4:ℝ)^n *
        (Real.log (radius v (Φ ((duplicationLift W)^[n] P.xRep))) -
          e * Real.log (radius v ((duplicationLift W)^[n] P.xRep))) := by
      unfold F G
      rw [hIter]
      ring
    rw [heq, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1/4:ℝ)^n)]
    exact mul_le_mul_of_nonneg_left (hbound _ (iterDup_ne_zero W P n)) (by positivity))
  exact sub_eq_zero.mp (tendsto_nhds_unique (hF.sub (hG.const_mul e)) hdiff)

private theorem realKummerRadius_eq_norm (X : Fin 2 → ℝ) :
    radius (NormedField.toAbsoluteValue ℝ) X = ‖X‖ := by
  refine le_antisymm (radius_le _ _ fun i ↦ norm_le_pi_norm X i) ?_
  apply (pi_norm_le_iff_of_nonneg (radius_nonneg _ _)).mpr
  intro j
  exact Finite.le_ciSup ((NormedField.toAbsoluteValue ℝ) ∘ X) j

/-- A continuous homogeneous map that is nonzero away from zero has bounded logarithmic norm distortion on the real Kummer plane. -/
theorem homMap_log_distortion
    (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (d : ℕ)
    (hc : Continuous Φ)
    (hn : ∀ X, X ≠ 0 → Φ X ≠ 0)
    (hs : ∀ (c : ℝ) X, Φ (c • X) = c^d • Φ X) :
    ∃ C : ℝ, ∀ X, X ≠ 0 →
      |Real.log (radius (NormedField.toAbsoluteValue ℝ) (Φ X)) -
        (d:ℝ)*Real.log (radius (NormedField.toAbsoluteValue ℝ) X)| ≤ C := by
  let S := Metric.sphere (0 : Fin 2 → ℝ) 1
  have hSn : S.Nonempty := ⟨(fun _ ↦ 1), by simp [S]⟩
  have hSc : IsCompact S := isCompact_sphere 0 1
  have hNz {Z} (hZ : Z ∈ S) : Z ≠ 0 := by
    intro hz
    simp [S,hz] at hZ
  obtain ⟨L,hL,hmin⟩ := hSc.exists_isMinOn hSn (continuous_norm.comp hc).continuousOn
  obtain ⟨U,hU,hmax⟩ := hSc.exists_isMaxOn hSn (continuous_norm.comp hc).continuousOn
  refine ⟨max (-Real.log ‖Φ L‖) (Real.log ‖Φ U‖), fun X hX ↦ ?_⟩
  simp only [realKummerRadius_eq_norm]
  have hXp := norm_pos_iff.mpr hX
  let Y := ‖X‖⁻¹ • X
  have hY : Y ∈ S := by
    simp [S,Y,norm_smul,inv_mul_cancel₀ hXp.ne']
  have hLog : Real.log ‖Φ Y‖ = Real.log ‖Φ X‖ - (d:ℝ) * Real.log ‖X‖ := by
    have hRel : ‖Φ Y‖ = (‖X‖⁻¹)^d * ‖Φ X‖ := by
      change ‖Φ (‖X‖⁻¹ • X)‖ = _
      rw [hs,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [hRel,Real.log_mul (pow_ne_zero _ (inv_ne_zero hXp.ne'))
      (norm_pos_iff.mpr (hn X hX)).ne', Real.log_pow, Real.log_inv]
    ring
  rw [← hLog,abs_le]
  have hlo := Real.log_le_log (norm_pos_iff.mpr (hn L (hNz hL))) (isMinOn_iff.mp hmin Y hY)
  have hhi := Real.log_le_log (norm_pos_iff.mpr (hn Y (hNz hY))) (isMaxOn_iff.mp hmax Y hY)
  change Real.log ‖Φ L‖ ≤ Real.log ‖Φ Y‖ at hlo
  change Real.log ‖Φ Y‖ ≤ Real.log ‖Φ U‖ at hhi
  exact ⟨by linarith only [hlo,le_max_left (-Real.log ‖Φ L‖) (Real.log ‖Φ U‖)],
    hhi.trans (le_max_right _ _)⟩

/-- Transport a native affine point across equality of its Weierstrass equations. -/
def affCast {W V : WeierstrassCurve ℝ} (e : W=V) (P : W.toAffine.Point) :
    V.toAffine.Point := e ▸ P

/-- Casting an affine point does not change its homogeneous x-coordinate. -/
theorem xRep_affCast {W V : WeierstrassCurve ℝ} (e : W=V)
    (P : W.toAffine.Point) : (affCast e P).xRep = P.xRep := by cases e; rfl

/-- Casting an affine point does not change its local Tate height. -/
theorem localHeight_affCast (v : AbsoluteValue ℝ ℝ) {W V : WeierstrassCurve ℝ}
    (e : W=V) (P : W.toAffine.Point) :
    localNumberFieldNeronTateHeight v V (affCast e P) =
      localNumberFieldNeronTateHeight v W P := by cases e; rfl

/-- The local Tate height depends only on the homogeneous x-coordinate of the point. -/
theorem tateHeight_same_xRep (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (P Q : W.toAffine.Point) (h : P.xRep = Q.xRep) :
    localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) W P =
      localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) W Q := by
  have hP := iterDup_log_tendsto (NormedField.toAbsoluteValue ℝ) W P
  rw [h] at hP
  have hQ := iterDup_log_tendsto (NormedField.toAbsoluteValue ℝ) W Q
  linarith only [tendsto_nhds_unique hP hQ]

/-- The unnormalized real local Tate summand at the identity is zero. -/
theorem localTateReal_zero (W : WeierstrassCurve ℝ) :
    localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) W 0 = 0 := by
  change (1/2:ℝ)*(Real.log (radius (NormedField.toAbsoluteValue ℝ)
      (0 : W.toAffine.Point).xRep) +
        ∑' n, localTateSeriesTerm (NormedField.toAbsoluteValue ℝ) W 0 n) = 0
  rw [radius_fin_two]
  simp [localTateSeriesTerm, logDuplicationRatio_zero, Affine.Point.xRep]

/-- The real local Tate summand in the full x-height convention of Müller–Stoll. -/
abbrev rawHeight (W : WeierstrassCurve ℝ) (P : W.toAffine.Point) : ℝ :=
  2*localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) W P

/-- The homogeneous form of the real local duplication identity, also valid when the doubled point is the identity. -/
theorem rawHeight_double (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (P : W.toAffine.Point) {c : ℝ} (hc : c ≠ 0)
    (hD : duplicationLift W P.xRep = c • ((2:ℕ) • P).xRep) :
    rawHeight W P = (rawHeight W ((2:ℕ) • P) + Real.log ‖c‖)/4 := by
  let v := NormedField.toAbsoluteValue ℝ
  have h₁ := logDuplicationRatio_eq_log_radius_duplicationLift v W P
  rw [hD,logRadius_smul v hc ((2:ℕ) • P).xRep_ne_zero] at h₁
  have h₂ := localTateSeries_sum_double v W P
  change 2*((1/2:ℝ)*(Real.log (radius v P.xRep)+∑' j, localTateSeriesTerm v W P j)) =
     (2*((1/2:ℝ)*(Real.log (radius v ((2:ℕ) • P).xRep)+
       ∑' j, localTateSeriesTerm v W ((2:ℕ) • P) j)) + Real.log (v c))/4
  linarith only [h₁,h₂]

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.RealAGM

end
