module

public import TruthMines.Results.UserGap.Difference
public import TruthMines.Results.UserGap.Characters

/-!
# The log binomial score has strictly negative nonconstant even Walsh coefficients
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder

variable {h : ℕ}

private theorem transform (v : Word h) (f : ℕ → ℝ)
    (hf : ∀ a, 0 < diff (count v).val f a) (a : ℕ) :
    0 < ∑ x, chi v x * f (a+(count x).val) := by
  induction h generalizing f a with
  | zero =>
    rw [Fintype.sum_unique]
    have hn (z : Word 0) : (count z).val = 0 := by simp
    rw [hn] at hf
    simpa [chi,hn,diff] using hf a
  | succ h ih =>
    rw [← Fin.cons_self_tail v] at *
    generalize v 0 = b at *
    rw [count_cons] at hf
    rw [BinaryAdder.sum_cons,Fintype.sum_bool]
    simp only [chi_cons,count_cons,Bool.toNat_true,Bool.toNat_false,zero_add]
    cases b
    · simp only [Bool.toNat_false,zero_add] at hf
      simp only [Bool.false_eq_true,ite_false,one_mul,← add_assoc]
      exact add_pos (ih _ _ hf (a+1)) (ih _ _ hf a)
    · rw [Bool.toNat_true, Nat.add_comm, diff_step] at hf
      have hh := ih _ _ hf a
      simp only [ite_true,spin,Bool.false_eq_true,ite_false,neg_one_mul,one_mul,
        ← sum_add_distrib]
      refine hh.trans_eq (sum_congr rfl fun x _ ↦ ?_)
      rw [step,add_comm 1,add_assoc]
      ring

private theorem score_eq (k : Count h) :
    score k = logFact h-h*log 2 - logFact k.val - logFact (h-k.val) := by
  have he : ways k * (k.val.factorial:ℝ) * ((h-k.val).factorial:ℝ) = h.factorial := by
    unfold ways
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ k.isLt)
  have he' := congrArg log he
  rw [log_mul (mul_pos (ways_pos _) (by positivity)).ne' (by positivity),
    log_mul (ways_pos _).ne' (by positivity)] at he'
  rw [bin_score]
  unfold logFact
  linarith

private theorem flip_size (x : Word h) :
    (count (swap (flat h true) x)).val = h - (count x).val := by
  have he : (count (swap (flat h true) x)).val + (count x).val = h := by
    rw [count_sum, count_sum,← sum_add_distrib]
    have hb (i : Fin h) : (swap (flat h true) x i).toNat + (x i).toNat = 1 := by
      unfold swap flat
      cases x i <;> rfl
    simp only [hb,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  omega

private theorem at_least_two {v : Word h} (hv : v ≠ flat h false)
    (he : chi v (flat h true) = 1) : 2 ≤ (count v).val := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hn : 0 < (count v).val := card_pos.mpr
    ⟨i, mem_filter.mpr ⟨mem_univ _, by simpa [flat] using hi⟩⟩
  rw [chi_ones] at he
  by_contra! h
  rw [show (count v).val = 1 by omega] at he
  norm_num at he

def price (v : Word h) := -(U h).mean (fun x ↦ chi v x * score (count x))

theorem price_pos {v : Word h} (hv : v ≠ flat h false)
    (he : chi v (flat h true) = 1) : 0 < price v := by
  let f (x : Word h) := chi v x * logFact (count x).val
  have h₁ : 0 < (U h).mean f := by
    rw [uniform]
    apply mul_pos (by positivity)
    simpa only [zero_add] using transform v logFact (diff_logFact (at_least_two hv he)) 0
  have h₂ : (U h).mean (fun x ↦ chi v x * logFact (h-(count x).val)) = (U h).mean f := by
    rw [← mean_swap f (flat h true)]
    exact Law.congr _ fun x _ ↦ by
      unfold f
      rw [swap_comm x,chi_swap,he,one_mul,flip_size]
  have h₃ := chi_uniform v
  rw [ite_eq_right hv] at h₃
  simp only [price, score_eq, mul_sub,Law.sub,Law.rmul, h₃, zero_mul, h₂]
  unfold f at h₁ ⊢
  linarith

end TruthMines.Results.UserGap
