module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistClusters.Sieve
public import TruthMines.Results.TwistClusters.Frequency

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (height_add)

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # A uniform mean square up to the square of the conductor bound -/

open HybridDensity.LogFree

variable {d : ℕ} {F : Family d} {S : Finset Twist} {A Q : ℝ} {s : ℂ}

theorem length_le (hQ : 2 ≤ Q) :
    (⌈Q^2⌉₊:ℝ) - 1 ≤ Q^2 ∧ Real.log ⌈Q^2⌉₊ ≤ 3 * Real.log Q := by
  have h := Nat.ceil_lt_add_one (sq_nonneg Q)
  have hl := Nat.le_ceil (Q^2)
  have hp : 0 < Q := by linarith
  have h1 : 1 ≤ Q^2 := one_le_pow₀ (by linarith)
  have hc : 0 < (⌈Q^2⌉₊:ℝ) := by linarith
  refine ⟨by linarith,?_⟩
  have hn : (⌈Q^2⌉₊:ℝ) ≤ Q^3 := by nlinarith [mul_le_mul_of_nonneg_left hQ (sq_nonneg Q)]
  simpa using (Real.log_le_log hc hn).trans_eq (Real.log_pow Q 3)

private theorem eval_sq (hQ : 2 ≤ Q) (hb : Budget F S Q) (hs : 1/2 ≤ s.re)
    (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) (v : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖evaluations S ⌈Q^2⌉₊ (shifted F v) w s‖^2 ≤
      (2*Q^2) * ∑ n ∈ Icc 1 ⌈Q^2⌉₊, localEnergy F h v n := by
  let a := fun n : ℕ => shifted F v n * (n:ℂ)^(-s) * w n
  have he : evaluations S ⌈Q^2⌉₊ (shifted F v) w s =
      vec S fun x => ∑ n ∈ Icc 1 ⌈Q^2⌉₊, a n * x.χ n := by
    unfold evaluations
    exact congrArg (vec S) (funext fun x => sum_congr rfl fun n _ => by
      simp only [a,twist]; ac_rfl)
  rw [he]
  refine (sieve (by linarith : 0 ≤ Q) hb _ a).trans ?_
  refine mul_le_mul (by linarith [(length_le hQ).1]) (sum_le_sum fun n hn => ?_)
    (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hn0 : 0 < (n:ℝ) := by linarith
  have h1 : ((n:ℝ)^(-s.re))^2 ≤ (n:ℝ)⁻¹ := by
    rw [sq,← Real.rpow_add hn0,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  unfold a
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) (hw n)) 2).trans ?_
  rw [norm_mul,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hn0,neg_re,mul_pow]
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans ?_
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hn0 (weight_pos hh n))
    (mul_le_of_le_one_right hn0.le (weight_le_one hh n))

private theorem uncut_mean (hf : F.Admissible) (hf' : PrimeBound F A) (ha : 1 ≤ A) :
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧ ∀ Q : ℝ, 2 ≤ Q → ∀ S : Finset Twist, Budget F S Q →
      ∀ s : ℂ, 1/2 ≤ s.re → ∀ w : ℕ → ℝ, (∀ n, |w n| ≤ 1) → ∀ t : ℝ,
        ‖evaluations S ⌈Q^2⌉₊ (shifted F (t / Real.log Q)) w s‖ ≤ C * Q * (1+|t|)^m := by
  obtain ⟨B,m,hB,hb⟩ := energy_polynomial hf hf' ha (by norm_num : (1:ℝ) ≤ 3)
  have hp : 0 < B := by linarith
  refine ⟨Real.sqrt (2*B),m,by positivity,fun Q hQ S hS s hs w hw t => ?_⟩
  have hq : 0 < Q := by linarith
  have hl := Real.log_pos (by linarith : 1 < Q)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := shift_parameters hl t
  apply le_of_sq_le_sq _ (by positivity)
  refine (eval_sq hQ hS hs w hw _ h₂).trans ?_
  refine (mul_le_mul_of_nonneg_left (hb _ _ _ _ h₁ hl h₂ h₃ h₄ _ (length_le hQ).2)
    (by positivity : 0 ≤ 2*Q^2)).trans ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ = 2*B*Q^2*(1+|t|)^m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ h₁) (by decide)) (by positivity)

def ShortMean (F : Family d) (P : Cutoff) (C : ℝ) (m : ℕ) : Prop :=
  ∀ Q : ℝ, 2 ≤ Q → ∀ S : Finset Twist, Budget F S Q → ∀ s : ℂ, 1/2 ≤ s.re →
    ∀ w : ℕ → ℝ, (∀ n, |w n| ≤ 1) → ∀ u : ℝ,
      ‖evaluations S ⌈Q^2⌉₊ (combined F P (Real.log Q) u) w s‖ ≤ C * Q * (1+|u|)^m

theorem short_mean (hf : F.Admissible) (hf' : PrimeBound F A) (ha : 1 ≤ A) (P : Cutoff) :
    ∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧ ShortMean F P C m := by
  obtain ⟨B,m,hB,hb⟩ := uncut_mean hf hf' ha
  let g := fun t : ℝ => ‖P.transform t‖ * (1+|t|)^m
  refine ⟨max 1 ((∫ t, g t)*B),m,le_max_left _ _,fun Q hQ S hS s hs w hw u => ?_⟩
  have hq : 0 < Q := by linarith
  rw [fourier_poly F P (Real.log_pos (by linarith : 1 < Q))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le) (by positivity))
  rw [mul_assoc,mul_assoc,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((P.integrable_transform m).mul_const _)
  filter_upwards with t
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (hb Q hQ S hS s hs w hw (u+t)) (norm_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (height_add u t) m) (by positivity)) (norm_nonneg _)).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

end TruthMines.Results.TwistClusters
