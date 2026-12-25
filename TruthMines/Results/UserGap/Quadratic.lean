module

public import TruthMines.Results.UserGap.Deficit
public import TruthMines.Results.UserGap.Reweight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Extracting the sum of squared biases from oriented counting scores
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder
open TruthMines.Core.InformationTheory.ExponentialPacking

variable {h : ℕ}

def biasScore (u : ℝ) (k : Count h) : ℝ := score k + u*(h-2*(k.val:ℝ)) - h*(u^2/2)

private theorem prob (u : ℝ) (k : Count h) :
    exp (biasScore u k) =
      bin (1/2) k * term k (exp (-u)) (exp u) * (exp (h*(u^2/2)))⁻¹ := by
  have he : u*(h-2*(k.val:ℝ)) = k.val*(-u)+(h-k.val:ℕ)*u := by
    rw [Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
    ring
  rw [biasScore,score,he,exp_sub,exp_add,exp_log (bin_pos _ (by norm_num) (by norm_num)),
    exp_add,exp_nat_mul,exp_nat_mul,term,div_eq_mul_inv]

theorem bias_budget (h : ℕ) (u : ℝ) : ∑ k : Count h, exp (biasScore u k) ≤ 1 := by
  simp only [prob,← sum_mul,eval_bin]
  have he : 1/2 * exp (-u) + (1-1/2) * exp u = cosh u := by rw [cosh_eq]; ring
  rw [he,← div_eq_mul_inv,div_le_one (exp_pos _),exp_nat_mul]
  exact pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq u) h

def proj (y : Fin h → ℝ) (s : Word h) := ∑ i, spin (s i) * y i

private theorem orthogonal (i j : Fin h) :
    (U h).mean (fun s ↦ spin (s i)*spin (s j)) = if i=j then 1 else 0 := by
  by_cases e : i = j
  · subst j
    simp [← sq,spin_sq]
  let a : Word h := fun k ↦ decide (k=i)
  have he : (U h).mean (fun s ↦ spin (swap s a i)*spin (swap s a j)) =
      (U h).mean (fun s ↦ spin (s i)*spin (s j)) :=
    mean_swap (fun s ↦ spin (s i)*spin (s j)) a
  have hi : spin (a i) = -1 := by simp [spin,a]
  have hj : spin (a j) = 1 := by simp [spin,a,Ne.symm e]
  simp only [spin_swap,hi,hj,mul_neg_one,mul_one,neg_mul,Law.neg] at he
  rw [ite_eq_right e]
  linarith

private theorem square (y : Fin h → ℝ) :
    (U h).mean (fun s ↦ proj y s ^ 2) = energy y := by
  simp only [proj,sq,sum_mul,mul_sum,Law.sum_mean]
  unfold energy
  refine sum_congr rfl fun i _ ↦ ?_
  have he (j : Fin h) :
      (U h).mean (fun s ↦ spin (s j)*y j*(spin (s i)*y i)) =
        (if i=j then 1 else 0)*(y i*y j) := by
    rw [← orthogonal, ← Law.rmul]
    exact Law.congr _ fun _ _ ↦ by ring
  simp [he,ite_mul,sq]

theorem proj_count (x s : Word h) :
    (h:ℝ)-2*(count (swap s x)).val = proj (fun i ↦ spin (x i)) s := by
  have he (i : Fin h) :
      spin (s i)*spin (x i) = 1-2*((swap s x i).toNat:ℝ) := by
    rw [← spin_swap]
    cases swap s x i <;> norm_num [spin]
  simp only [proj,he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    ← mul_sum,count_sum,Nat.cast_sum]

variable {A : Type} [Fintype A] (p : Law A) (X : A → Word h)

def means (i : Fin h) := p.mean (fun z ↦ spin (X z i))

theorem means_le (i : Fin h) : |means p X i| ≤ 1 := by
  refine abs_le.mpr ⟨p.le_mean ?_,p.mean_le ?_⟩ <;> intro z _ <;>
    cases X z i <;> norm_num [spin]

def parameter (s : Word h) := proj (means p X) s / h

theorem mean_bias_score (hh : 3 ≤ h) :
    (U h).mean (fun s ↦ p.mean (fun z ↦ biasScore (parameter p X s) (count (swap s (X z))))) =
      -benchmark h + energy (means p X)/(2*h) := by
  have hp : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have he (s : Word h) : p.mean (fun z ↦ (h:ℝ)-2*(count (swap s (X z))).val) =
      proj (means p X) s := by
    simp only [proj_count,proj,means,p.sum_mean,p.mul]
  have hu (s : Word h) :
      p.mean (fun z ↦ biasScore (parameter p X s) (count (swap s (X z)))) =
      p.mean (fun z ↦ score (count (swap s (X z)))) +
        (2*(h:ℝ))⁻¹ * proj (means p X) s ^ 2 := by
    simp only [biasScore]
    rw [p.sub,p.add,p.mul,he,p.const,parameter]
    field_simp
    ring
  have hm (x : Word h) : (U h).mean (fun s ↦ score (count (swap s x))) = -benchmark h := by
    rw [mean_swap (fun b ↦ score (count b)),mean_score]
  simp only [hu,Law.add,Law.mul,square]
  rw [mean_mean (U h) p (fun s z ↦ score (count (swap s (X z))))]
  simp only [hm, Law.const, div_eq_mul_inv]
  ring

end TruthMines.Results.UserGap
