/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTateOrbit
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
  rw [iterDup_smul, logRadius_smul _ (pow_ne_zero _ hc) (iterate_duplicationLift_xRep_ne_zero W P n),
    v.map_pow,Real.log_pow]
  push_cast
  have h : (1/4 : ℝ)^n * (4:ℝ)^n = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (Real.log (v c)) * h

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
    exact tendsto_const_nhds.add (orbitLog_tendsto v V Q)
  have hG : Tendsto G atTop (𝓝 (2*localNumberFieldNeronTateHeight v W P)) :=
    orbitLog_tendsto v W P
  have hE := scaled_error_tendsto_zero (g := fun n ↦
    Real.log (radius v (Φ ((duplicationLift W)^[n] P.xRep))) -
      e * Real.log (radius v ((duplicationLift W)^[n] P.xRep))) (C := C)
    (fun n ↦ hbound _ (iterate_duplicationLift_xRep_ne_zero W P n))
  have hdiff : Tendsto (fun n ↦ F n - e * G n) atTop (𝓝 0) := by
    convert hE using 1
    funext n
    unfold F G orbitFactor
    rw [hIter]
    ring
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

/-- The shared native affine coordinate equivalence preserves the homogeneous x-coordinate. -/
theorem xRep_affineCurveEqPointEquiv {W V : WeierstrassCurve ℝ} (e : W=V)
    (P : W.toAffine.Point) :
    (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine e) P).xRep = P.xRep := by
  cases e
  cases P <;> rfl

/-- The shared native affine coordinate equivalence preserves the local Tate height. -/
theorem localHeight_affineCurveEqPointEquiv (v : AbsoluteValue ℝ ℝ) {W V : WeierstrassCurve ℝ}
    (e : W=V) (P : W.toAffine.Point) :
    localNumberFieldNeronTateHeight v V
        (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine e) P) =
      localNumberFieldNeronTateHeight v W P := by
  cases e
  cases P <;> rfl

/-- The local Tate height depends only on the homogeneous x-coordinate of the point. -/
theorem tateHeight_same_xRep (W : WeierstrassCurve ℝ) [W.IsElliptic]
    (P Q : W.toAffine.Point) (h : P.xRep = Q.xRep) :
    localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) W P =
      localNumberFieldNeronTateHeight (NormedField.toAbsoluteValue ℝ) W Q := by
  have hP := orbitLog_tendsto (NormedField.toAbsoluteValue ℝ) W P
  have hQ := orbitLog_tendsto (NormedField.toAbsoluteValue ℝ) W Q
  unfold orbitLog at hP hQ
  rw [h] at hP
  linarith only [tendsto_nhds_unique hP hQ]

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
