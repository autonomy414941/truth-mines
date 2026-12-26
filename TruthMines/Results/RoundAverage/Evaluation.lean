module

public import TruthMines.Results.RoundAverage.Counts

/-!
# Generating functions for unknown mixtures of input words
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace CircularTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

open SyncTrace Polynomial

def within (P : Experiment Bits) (n : ℕ) := ∀ x, 0 < P.mass x → x.length ≤ n

lemma within.trace (h : within P n) (p : Parameter) : within (P.bind (AverageTrace.trace p)) n := by
  intro u hu
  obtain ⟨x,hx,ht⟩ := from_bind hu
  exact (trace_le ht).trans (h _ hx)

def value (P : Experiment Bits) (w : Bits) (z : ℂ) :=
  cm P (pull z w (fun _ => 1))

lemma poly_value (P : Experiment Bits) (w : Bits) :
    ∃ F : ℂ[X], ∀ z, F.eval z = value P w z := by
  obtain ⟨s,hs⟩ := P.expand
  refine ⟨∑ x ∈ s, C (P.mass x:ℂ)*pattern w x,fun z => ?_⟩
  simp only [value,expand_cm hs,eval_finsetSum,eval_mul,eval_C,pattern,pull]

lemma through_trace (P : Experiment Bits) (p : Parameter) (w : Bits) (z : ℂ) :
    value (P.bind (trace p)) w z =
      (rate p:ℂ)^w.length * value P w (p.d+rate p*z) := by
  have he (x : Bits) : score p (fun _ => 1) x = 1 := cm_const _ _
  have hs : score p (fun _ => 1) = fun _ => 1 := funext he
  rw [value,value,← cm_mul]
  change cm P (score p (pull z w (fun _ => 1))) = _
  simp only [show score p (pull z w (fun _ => 1)) = _ from
    funext (score_pull p z w (fun _ => 1)),hs]

lemma value_series (h : within P n) (w : Bits) (z : ℂ) :
    value P w z = ∑ i ∈ range (n+1), powerWeight w z i * (P.E (tally w i):ℂ) := by
  have hc : value P w z = cm P (fun x =>
      ∑ i ∈ range (n+1), powerWeight w z i * (tally w i x:ℂ)) := by
    apply Complex.ext <;> simp only [value,cm] <;> apply econgr <;> intro x hx <;>
      rw [expand_read w z (h x hx)]
  rw [hc]
  have hs (F : ℕ → Signal) : cm P (fun x => ∑ i ∈ range (n+1), F i x) =
      ∑ i ∈ range (n+1), cm P (F i) := by
    apply Complex.ext <;> simp [cm,Complex.re_sum,Complex.im_sum,P.sum]
  rw [hs (fun i x => powerWeight w z i * (tally w i x:ℂ))]
  simp only [cm_mul,cm_real]

lemma power_bound (w : Bits) (hz : ‖z‖ ≤ 1/4) (n : ℕ) :
    ∑ i ∈ range n, ‖powerWeight w z i‖ ≤ (2:ℝ)^w.length * 2 := by
  have ht : ∑ i ∈ range n, ((1:ℝ)/2)^i ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)]
    rw [div_le_iff_of_neg (by norm_num : (1:ℝ)/2 - 1 < 0)]
    linarith [show 0 ≤ ((1:ℝ)/2)^n by positivity]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2:ℝ)^w.length))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [powerWeight,norm_mul,norm_pow,norm_pow,show ‖(2:ℂ)‖=2 by norm_num,pow_add,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

lemma value_close (hp : within P n) (hq : within Q n) (hz : ‖z‖ ≤ 1/4) (hε : 0 ≤ ε)
    (ht : ∀ i ≤ n, |P.E (tally w i) - Q.E (tally w i)| ≤ ε) :
    ‖value P w z - value Q w z‖ ≤ 2^w.length * 2 * ε := by
  rw [value_series hp,value_series hq,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (power_bound w hz (n+1)) hε))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ht i (Nat.le_of_lt_succ (mem_range.mp hi))) (norm_nonneg _)

end

end TruthMines.Results.RoundAverage
