module

public import TruthMines.Results.AverageTrace.Mark

/-!
# The contribution past a trace window
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}
variable {P Q : Mark}

private lemma inv_increment (h : Live a δ r P) (H : Room p a δ R N B)
    (hr : r ≤ R) (hz : Disk a δ 1 z) (hx : x.length ≤ N) (b : Sym) :
    ‖invTest p (totalMark z P) (x++[b]) - invTest p (totalMark z P) x‖ ≤
      (1 / rate p)*B^r*exp (-(a/8)*x.length) := by
  rw [inv_dynamic p _ (weighted z (P b)) x b (total_append z P · b),
    inverse_one,one_mul,add_sub_cancel_left,norm_mul,norm_div,norm_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rate_pos p),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h b).inverse H hr hz hx)
    (one_div_nonneg.mpr (rate_pos p).le)

private lemma inv_partial (h : Live a δ r P) (H : Room p a δ R N B)
    (hr : r ≤ R) (hz : Disk a δ 1 z) (hx : x.length ≤ N) (W : ℕ) :
    ‖invTest p (totalMark z P) x - invTest p (totalMark z P) (x.take W)‖ ≤
      x.length*((1 / rate p)*B^r*exp (-(a/8)*W)) := by
  have hb := H.base
  have hp := rate_pos p
  have ha := H.pos
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x b ih =>
    by_cases hw : (x++[b]).length ≤ W
    · rw [List.take_of_length_le hw,sub_self,norm_zero]
      positivity
    simp only [List.length_append,List.length_singleton] at hw hx ⊢
    have hu : W ≤ x.length := by omega
    rw [List.take_append_of_le_length hu,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (invTest p (totalMark z P) x) _).trans
      (add_le_add ((inv_increment h H hr hz (by omega : x.length ≤ N) b).trans ?_)
        (ih (by omega)))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    gcongr

lemma Live.tail (h : Live a δ r P) (H : Room p a δ R N B)
    (hr : r ≤ R) (hz : Disk a δ 1 z) (hx : x.length ≤ N) (W : ℕ) :
    ‖invTest p (totalMark z P) x - invTest p (totalMark z P) (x.take W)‖ ≤
      B^(r+1)*exp (-(a/8)*W) := by
  have hb := H.base
  have hp := rate_pos p
  have hu := H.le (Nat.zero_le R)
  rw [pow_zero] at hu
  refine (inv_partial h H hr hz hx W).trans ?_
  rw [← mul_assoc,← mul_assoc,pow_succ,mul_comm (B^r)]
  have he : x.length*(1 / rate p) ≤ B := by
    refine le_trans ?_ (show B/2 ≤ B by linarith)
    refine le_trans ?_ hu
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [show (x.length:ℝ) ≤ N from Nat.cast_le.mpr hx]
  gcongr

lemma Live.testBound (h : Live a δ r P) (H : Room p a δ R N B)
    (hr : r ≤ R) (hz : Disk a δ 1 z) (hx : x.length ≤ N) :
    ‖invTest p (totalMark z P) x‖ ≤ B^(r+1) := by
  simpa [totalMark] using h.tail H hr hz hx 0

end

end TruthMines.Results.AverageTrace
