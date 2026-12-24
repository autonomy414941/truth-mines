module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.HighDerivatives
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.MangoldtMoments
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.ZeroFreeRegion
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.PowerSums
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Data.Fintype.BigOperators

/-!
# Local poles in the log-free zero detector

The positive real zero kernel bounds the second moment of the scaled poles. Thus the number
of poles in a ball of radius a fixed multiple of the scale is proportional to the scale times
the conductor-height logarithm. The finite power-sum theorem then detects at least one large
normalized logarithmic derivative while the farther poles decay geometrically.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Metric Set Filter
open scoped BigOperators Topology Classical LSeries.notation

private theorem term_mangoldt_norm_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (s : ℂ) (n : ℕ) :
    ‖LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) s n‖ ≤
      ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-s.re) := by
  by_cases hn : n=0
  · subst n; simp
  rw [LSeries.term_of_ne_zero hn,norm_div]
  change ‖χ n * (ArithmeticFunction.vonMangoldt n:ℂ)‖ / ‖(n:ℂ)^s‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    ← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn),
    div_eq_mul_inv,← Real.rpow_neg (by positivity : (0:ℝ) ≤ n)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
    (DirichletCharacter.norm_le_one χ _)) (Real.rpow_nonneg (by positivity) _)

/-- The ordinary logarithmic derivative is bounded by the positive right-line moment. -/
theorem norm_logDeriv_right_line :
    ∃ A : ℝ, 0 < A ∧ ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
      (η t : ℝ), 0 < η → η ≤ 1 →
      ‖logDeriv (LFunction χ) (densityEvaluationPoint η t)‖ ≤ A/η := by
  obtain ⟨A,hA,hM⟩ := mangoldt_right_moment
  refine ⟨A,hA,?_⟩
  intro N _ χ η t hη hη'
  let s := densityEvaluationPoint η t
  have hs : 1 < s.re := by simp [s]; linarith
  obtain ⟨hsum,hb⟩ := hM η hη hη'
  rw [← norm_neg,← logDeriv_eq_series χ hs]
  unfold LSeries
  have hcs := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).norm
  calc
    _ ≤ ∑' n, ‖LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) s n‖ :=
      norm_tsum_le_tsum_norm hcs
    _ ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n*(n:ℝ)^(-(1+η)) :=
      hcs.tsum_le_tsum (fun n => by simpa [s] using term_mangoldt_norm_le χ s n) hsum
    _ ≤ _ := hb

private theorem rightDisk_zero_data {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (t : ℝ) {w : ℂ} (hw : w ∈ dirichletRightDiskZeros χ t) :
    0 < w.re ∧ w.re < 1 ∧ LFunction χ w = 0 ∧
      w ∈ closedBall (dirichletZeroCenter t) (7/4) := by
  have hc : poleFreeLFunction χ (dirichletZeroCenter t) ≠ 0 :=
    poleFreeLFunction_ne_zero_of_one_le_re χ (by simp)
  obtain ⟨hball,hz⟩ := (mem_zerosInClosedDisc (differentiable_poleFreeLFunction χ) hc).mp hw
  have hr := (Complex.abs_re_le_norm (w-dirichletZeroCenter t)).trans (mem_closedBall_iff_norm.mp hball)
  rw [sub_re,dirichletZeroCenter_re,abs_le] at hr
  have h1 : w.re < 1 := lt_of_not_ge fun h => (poleFreeLFunction_ne_zero_of_one_le_re χ h) hz
  exact ⟨by linarith [hr.1],h1,(poleFree_eq_zero_iff_strip χ h1).mp hz,hball⟩

private theorem density_pole_distance {η t : ℝ} {w : ℂ} (_hη : 0 < η)
    (hw : w.re ≤ 1) : η ≤ ‖densityEvaluationPoint η t-w‖ := by
  have h := Complex.re_le_norm (densityEvaluationPoint η t-w)
  rw [sub_re,densityEvaluationPoint_re] at h
  linarith

/-- Absolute scaled second-moment bound for the actual zeros in the fixed right-hand disc. -/
theorem density_right_poles_second_moment :
    ∃ A : ℝ, 0 < A ∧ ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
      (η t : ℝ), 0 < η → η ≤ 1 →
      (∑ w ∈ dirichletRightDiskZeros χ t,
        (analyticOrderNatAt (poleFreeLFunction χ) w:ℝ)*
          (η/‖densityEvaluationPoint η t-w‖)^2) ≤
          A*(1+η*Real.log ((N:ℝ)*(|t|+2))) := by
  obtain ⟨A,hA,hNorm⟩ := norm_logDeriv_right_line
  obtain ⟨C,hC,hReal⟩ := dirichlet_neg_re_logDeriv_le
  refine ⟨A+C+1,by positivity,?_⟩
  intro N _ χ η t hη hη'
  let s := densityEvaluationPoint η t
  let S := dirichletRightDiskZeros χ t
  let m := analyticOrderNatAt (poleFreeLFunction χ)
  let lg := Real.log ((N:ℝ)*(|t|+2))
  have hs : 1 < s.re := by simp [s]; linarith
  have hs2 : s.re ≤ 2 := by simp [s]; linarith
  have hL : 0 ≤ lg := Real.log_nonneg (by
    have hN : (1:ℝ)≤N := by exact_mod_cast NeZero.pos N
    nlinarith [abs_nonneg t])
  have hreal := hReal χ s hs hs2 S (fun w hw => by
    simpa [s] using rightDisk_zero_data χ t hw)
  have hreal' : (∑ w ∈ S, ((m w:ℂ)/(s-w)).re) ≤
      dirichletPrincipalLogPole χ s + C*lg + (logDeriv (LFunction χ) s).re := by
    have heq : (∑ w ∈ S, ((dirichletNontrivialZeroOrder χ w:ℂ)/(s-w)).re) =
        ∑ w ∈ S, ((m w:ℂ)/(s-w)).re := by
      apply Finset.sum_congr rfl
      intro w hw
      obtain ⟨h0,h1,_,_⟩ := rightDisk_zero_data χ t hw
      rw [dirichletNontrivialZeroOrder_eq_poleFree χ h0 h1]
    rw [heq] at hreal
    simp only [s,densityEvaluationPoint_im] at hreal
    change _ ≤ _ + C*lg - _ at hreal
    linarith
  have hprincipal : dirichletPrincipalLogPole χ s ≤ 1/η := by
    unfold dirichletPrincipalLogPole
    split_ifs
    · refine (Complex.re_le_norm _).trans ?_
      rw [norm_inv,one_div]
      exact inv_anti₀ hη (density_pole_distance hη (by norm_num : (1:ℂ).re≤1))
    · positivity
  have hnorm : (logDeriv (LFunction χ) s).re ≤ A/η :=
    (Complex.re_le_norm _).trans (hNorm χ η t hη hη')
  have hpoint (w : ℂ) (hw : w ∈ S) :
      (m w:ℝ)*(η/‖s-w‖)^2 ≤ η*((m w:ℂ)/(s-w)).re := by
    have hβ := (rightDisk_zero_data χ t hw).2.1.le
    have hdist : 0 < ‖s-w‖ := hη.trans_le (density_pole_distance hη hβ)
    rw [real_zero_kernel_eq,← Complex.sq_norm,div_pow]
    calc
      _ = (m w:ℝ)*η^2/‖s-w‖^2 := by ring
      _ ≤ η*((m w:ℝ)*(s.re-w.re))/‖s-w‖^2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hβ' : η ≤ s.re-w.re := by simp [s]; linarith
        nlinarith [mul_nonneg (show 0≤η*(m w:ℝ) by positivity) (sub_nonneg.mpr hβ')]
      _ = _ := by ring
  change (∑ w ∈ S,(m w:ℝ)*(η/‖s-w‖)^2) ≤ _
  calc
    _ ≤ ∑ w ∈ S, η*((m w:ℂ)/(s-w)).re := Finset.sum_le_sum hpoint
    _ = η*∑ w ∈ S, ((m w:ℂ)/(s-w)).re := (Finset.mul_sum ..).symm
    _ ≤ η*(1/η+C*lg+A/η) := mul_le_mul_of_nonneg_left (hreal'.trans (by linarith)) hη.le
    _ ≤ (A+C+1)*(1+η*lg) := by
      rw [show η*(1/η+C*lg+A/η)=1+C*(η*lg)+A by field_simp]
      nlinarith [mul_nonneg hA.le (mul_nonneg hη.le hL),mul_nonneg hη.le hL]

end TruthMines.Core.NumberTheory.Analytic
