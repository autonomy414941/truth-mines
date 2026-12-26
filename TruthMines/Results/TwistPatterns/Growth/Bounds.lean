module

public import TruthMines.Results.TwistPatterns.Growth.Strip
public import TruthMines.Results.TwistPatterns.Polar.Pair

/-! # Entire functions of order at most one and bounded in strips -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Growth

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Polar Metric

lemma absorb (x : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    x ≤ Real.exp (coeff x * scale M) :=
  le_trans (by linarith [Real.add_one_le_exp x] : x ≤ Real.exp x)
    (Real.exp_le_exp.mpr (const_le x hM))

lemma ratio_le' (a : ℝ) (s : ℂ) (hs : 1 ≤ ‖s - 1 / 2‖) :
    ‖ratio a s‖ ≤ 1 + |a| := by
  rw [ratio, norm_div, div_le_iff₀ (by linarith)]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  nlinarith [abs_nonneg a]

variable {c B : ℝ} {A : Step c} {L : ℕ} {hL : Large L} {hL' : Large (L + 8)}
variable {S T : Local (parameters B)}

lemma bound {n : ℕ} {hn : 8 ≤ n} (R : Realized hn hL A S) (he : Even n) (i : Twist) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℝ, 0 ≤ M → ∀ s : ℂ, |s.re| ≤ M →
      ‖R.moved i s‖ ≤ Real.exp (K * scale M) := by
  obtain ⟨b, hb⟩ := (isCompact_closedBall (1 / 2 : ℂ) 1).exists_bound_of_continuousOn
    (R.entire i).continuous.continuousOn
  let d := preFactor L i * (1 + |A.a i|)
  refine ⟨max (coeff b) (coeff d + cost n L i),
    (coeff_pos b).trans_le (le_max_left _ _), ?_⟩
  intro M hM s hs
  have h₀ := (scale_pos hM).le
  by_cases h : ‖s - 1 / 2‖ ≤ 1
  · have hc : s ∈ closedBall (1 / 2 : ℂ) 1 := by rw [mem_closedBall, dist_eq_norm]; exact h
    exact (hb s hc).trans ((absorb b hM).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) h₀)))
  · have h' := le_of_not_ge h
    have hne : s ≠ 1 / 2 := by intro hx; simp [hx] at h
    rw [R.away he i hne, norm_mul]
    refine (mul_le_mul (auxiliary R i hM hs) (ratio_le' _ _ h') (norm_nonneg _)
      (mul_nonneg (preFactor_pos _ _).le (Real.exp_pos _).le)).trans ?_
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (absorb d hM) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← add_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) h₀)

variable (R : Realized (n := 8) (le_refl 8) hL A S)
variable (R' : Realized (n := 12) (Nat.le_add_right 8 4) hL' A.neg T)

lemma both (i : Twist) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℝ, 0 ≤ M → ∀ s : ℂ, |s.re| ≤ M →
      ‖pair R R' i s‖ ≤ Real.exp (K * scale M) := by
  obtain ⟨a, ha, h⟩ := bound R (by decide) i
  obtain ⟨b, hb, g⟩ := bound R' (by decide) i
  refine ⟨a + b, add_pos ha hb, fun M hM s hs => ?_⟩
  rw [pair, Pi.mul_apply, norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (h M hM s hs) (g M hM s hs) (norm_nonneg _) (Real.exp_pos _).le

lemma order (i : Twist) : ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ,
    ‖pair R R' i s‖ ≤ Real.exp (K * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
  obtain ⟨a, ha, h⟩ := both R R' i
  refine ⟨a, ha, fun s => ?_⟩
  rw [mul_assoc]
  exact h _ (norm_nonneg _) s (abs_re_le_norm _)

lemma strips (i : Twist) (a b : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖pair R R' i s‖ ≤ C := by
  obtain ⟨x, _, h⟩ := both R R' i
  refine ⟨Real.exp (x * scale (|a| + |b|)), fun s ha hb => h _ (by positivity) s ?_⟩
  exact abs_le.mpr ⟨by linarith [neg_abs_le a, abs_nonneg b],
    by linarith [le_abs_self b, abs_nonneg a]⟩

end TruthMines.Results.TwistPatterns.Growth
