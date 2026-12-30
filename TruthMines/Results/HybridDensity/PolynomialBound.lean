module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Results.HybridDensity.Approximation
public import TruthMines.Results.HybridDensity.Linear

/-! # A central value and a maximum bound for the Riesz polynomial -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity.LogFree

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (cutoff cutoff_nonneg cutoff_le_one poly)

open HybridDensity Complex Finset

variable {d k : ℕ} {a D ξ T K B A : ℝ} {F : Family d} {p : Parameters d k a D ξ}

def controls (F : Family d) (ha : 0 < a) (D K : ℝ) : Prop :=
  ∀ T : ℝ, 2 ≤ T → 1 ≤ Real.log T →
    ∀ (y : ℕ → ℂ) (E : ℝ), 0 ≤ E → (∀ n ∈ Icc 1 (length a D T), ‖y n‖ ≤ E / n) →
    ‖∑ n ∈ Icc 1 (length a D T), coeff F ha (Real.log T) n * y n‖ ≤ K * E

theorem exists_control (hf : F.Admissible) (hF : PrimeBound F A) (hA : 1 ≤ A)
    (p : Parameters d k a D ξ) :
    ∃ K : ℝ, 1 ≤ K ∧ controls F p.apos D K := by
  obtain ⟨K,hK,hc⟩ := linear_bound hf hF hA p.apos (B := D+a+1)
    (by linarith [p.apos,p.ale])
  exact ⟨K,hK,fun T hT hl => hc _ hl _ (log_length_le p.apos p.ale hT)⟩

private def term (x : Twist) (s : ℂ) (k : ℕ) (Y : ℝ) (n : ℕ) : ℂ :=
  x.χ n * (n:ℂ)^(-s) * (cutoff k Y n : ℂ)

private theorem term_le (x : Twist) (s : ℂ) (k : ℕ) {Y : ℝ} (hY : 0 ≤ Y)
    {n : ℕ} (hn : 0 < (n:ℝ)) :
    ‖term x s k Y n‖ ≤ Real.exp (Real.log n * (1 - s.re)) / n := by
  rw [term,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (cutoff_nonneg _ _ _)]
  refine (mul_le_of_le_one_right (norm_nonneg _) (cutoff_le_one _ hY _)).trans ?_
  rw [norm_mul,← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn,neg_re]
  refine (mul_le_of_le_one_left (by positivity) (x.χ.norm_le_one _)).trans (le_of_eq ?_)
  rw [← Real.rpow_def_of_pos hn, Real.rpow_sub hn, Real.rpow_one,Real.rpow_neg hn.le]
  field_simp

theorem poly_max (hc : controls F p.apos D K) (r : Ready F p T)
    (x : Twist) {s : ℂ} {v : ℝ} (hv : 0 ≤ v) (hs : 1-v ≤ s.re) :
    ‖poly (twist x (coeff F p.apos (Real.log T))) (length a D T) (cutoff k (T^D)) s‖ ≤
      K * Real.exp ((D+a+1) * Real.log T * v) := by
  have hT := r.height
  have ht : 0 < T := by linarith
  have hl : 1 ≤ Real.log T := by linarith [r.log_ge]
  have he := hc T hT hl (term x s k (T^D)) (Real.exp ((D+a+1) * Real.log T * v))
    (by positivity) (fun n hn => by
      obtain ⟨h1,h2⟩ := mem_Icc.mp hn
      have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast h1
      have hn0 : 0 < (n:ℝ) := by linarith
      have hh := (Real.log_le_log hn0 (by exact_mod_cast h2)).trans
        (log_length_le p.apos p.ale hT)
      refine (term_le _ _ _ (by positivity) hn0).trans ?_
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left (by linarith : 1-s.re ≤ v) (Real.log_nonneg hn1)).trans
          (mul_le_mul_of_nonneg_right hh hv))) hn0.le)
  refine le_trans (le_of_eq (congrArg norm ?_)) he
  refine sum_congr rfl fun n _ => ?_
  unfold term twist
  ring

theorem poly_center (hf : F.Admissible) (hc : controls F p.apos D K) (r : Ready F p T)
    (x : Twist) {s : ℂ} (hB : 1 ≤ B) (hs : s.re = 1 + B / Real.log T) :
    ‖poly (twist x (coeff F p.apos (Real.log T))) (length a D T) (cutoff k (T^D)) s -
      (cutoff k (T^D) 1 : ℂ)‖ ≤ K * Real.exp (-(a*B)) := by
  have hT := r.height
  have ht : 0 < T := by linarith
  have hl : 1 ≤ Real.log T := by linarith [r.log_ge]
  have hL : 0 < Real.log T := by linarith
  have ha := p.apos
  let y := fun n : ℕ => if Real.log n ≤ a * Real.log T then (0:ℂ) else term x s k (T^D) n
  have hy (n : ℕ) (hn : n ∈ Icc 1 (length a D T)) :
      ‖y n‖ ≤ Real.exp (-(a*B)) / n := by
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    unfold y
    split
    · rw [norm_zero]; positivity
    next hn' =>
      refine (term_le _ _ _ (by positivity) hn0).trans ?_
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hn0.le
      rw [hs,show 1 - (1+B/Real.log T) = -(B/Real.log T) by ring,
        mul_neg,neg_le_neg_iff,← mul_div_assoc,le_div_iff₀ hL]
      nlinarith [mul_le_mul_of_nonneg_right (not_le.mp hn').le (by linarith : 0 ≤ B)]
  have he := hc T hT hl y _ (Real.exp_pos _).le hy
  have hN := length_ge p.apos p.ale hT
  have h1 : (cutoff k (T^D) 1 : ℂ) =
      ∑ n ∈ Icc 1 (length a D T), if n = 1 then (cutoff k (T^D) 1 : ℂ) else 0 := by simp [hN]
  refine le_trans (le_of_eq (congrArg norm ?_)) he
  rw [poly,h1,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
  rcases eq_or_ne n 1 with rfl | h1'
  · simp [twist,coeff_one hf ha hL,y,(mul_pos ha hL).le]
  by_cases h : Real.log n ≤ a * Real.log T
  · simp [twist,coeff_flat hf ha hL hn0 h,ArithmeticFunction.one_apply_ne h1',h1']
  simp only [y,ite_eq_right h,ite_eq_right h1',sub_zero,twist,term]
  ring

end TruthMines.Results.HybridDensity.LogFree
