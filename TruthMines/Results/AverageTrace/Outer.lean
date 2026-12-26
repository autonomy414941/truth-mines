module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Analytic.Polynomial

/-!
# A harmonic majorant for the logarithm of a polynomial on the unit disk
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open Finset Real
open scoped ComplexConjugate

open Metric Polynomial InnerProductSpace

lemma mirror_sq (z a : ℂ) :
    ‖1-conj a*z‖^2 - ‖z-a‖^2 = (1-‖z‖^2)*(1-‖a‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_mul,
    Complex.normSq_conj,Complex.normSq_one,one_mul,Complex.conj_re]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

lemma mirror (a : ℂ) (ha : ‖a‖ ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ Q : ℂ[X], (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0 ∧ ‖z-a‖ ≤ ‖Q.eval z‖) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ ‖z-a‖ + δ := by
  let Q : ℂ[X] := C (1+(δ:ℂ)) - C (conj a)*X
  have he (z : ℂ) : Q.eval z = 1 - conj a*z + δ := by simp [Q]; ring
  refine ⟨Q,?_,?_⟩
  · intro z hz
    have hu : ‖conj a*z‖ ≤ 1 := by
      rw [norm_mul,RCLike.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hz
    have hr : 0 ≤ (1-conj a*z).re := by
      simp only [Complex.sub_re,Complex.one_re]
      linarith [Complex.re_le_norm (conj a*z)]
    rw [he]
    have hh : ‖1-conj a*z‖^2 < ‖1-conj a*z+δ‖^2 := by
      rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
        Complex.normSq_add,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.normSq_ofReal]
      nlinarith
    have hl := mirror_sq z a
    have h₁ := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg z) hz (n := 2)))
      (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg a) ha (n := 2)))
    have hh' : ‖z-a‖ < ‖1-conj a*z+δ‖ := by nlinarith [norm_nonneg (1-conj a*z+δ)]
    exact ⟨norm_pos_iff.mp ((norm_nonneg _).trans_lt hh'),hh'.le⟩
  intro z hz
  have hs := mirror_sq z a
  rw [hz] at hs
  have h : ‖1-conj a*z‖ = ‖z-a‖ := by
    nlinarith [norm_nonneg (1-conj a*z),norm_nonneg (z-a)]
  rw [he,← h]
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] using
    norm_add_le (1-conj a*z) (δ:ℂ)

lemma poly_analytic (P : ℂ[X]) : AnalyticOnNhd ℂ P.eval Set.univ :=
  AnalyticOnNhd.eval_polynomial P

lemma outer_poly (P : ℂ[X]) (hP : P ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : ℂ[X], (∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0 ∧ ‖P.eval z‖ ≤ ‖Q.eval z‖) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ ‖P.eval z‖ + ε := by
  by_cases h : ∀ a : ℂ, ‖a‖ ≤ 1 → P.eval a ≠ 0
  · exact ⟨P,fun z hz => ⟨h z hz,le_rfl⟩,fun _ _ => le_add_of_nonneg_right he.le⟩
  push Not at h
  obtain ⟨a,ha,hr⟩ := h
  obtain ⟨R,rfl⟩ := dvd_iff_isRoot.mpr (show P.IsRoot a from hr)
  have hR : R ≠ 0 := right_ne_zero_of_mul hP
  obtain ⟨Q,hq,hb⟩ := outer_poly R hR (show 0 < ε/4 by positivity)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    ((poly_analytic Q).continuousOn.mono (Set.subset_univ _))
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  let δ := ε/2/(M+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨S,hs,ht⟩ := mirror a ha hd
  refine ⟨S*Q,?_,?_⟩
  · intro z hz
    rw [eval_mul,eval_mul,eval_sub,eval_X,eval_C,norm_mul,norm_mul]
    exact ⟨mul_ne_zero (hs z hz).1 (hq z hz).1,
      mul_le_mul (hs z hz).2 (hq z hz).2 (norm_nonneg _) (norm_nonneg _)⟩
  intro z hz
  have hx : ‖z-a‖ ≤ 2 := by linarith [norm_sub_le z a]
  have hw : δ * (M+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  have hu : ‖Q.eval z‖ ≤ M := hM z (by simp [hz])
  rw [eval_mul,eval_mul,eval_sub,eval_X,eval_C,norm_mul,norm_mul]
  calc
    _ ≤ (‖z-a‖ + δ) * ‖Q.eval z‖ := mul_le_mul_of_nonneg_right (ht z hz) (norm_nonneg _)
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg (z-a))]
termination_by P.natDegree
decreasing_by
  subst P
  rw [natDegree_mul (left_ne_zero_of_mul hP) hR,natDegree_X_sub_C]; omega

end

end TruthMines.Results.AverageTrace
