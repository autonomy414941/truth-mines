module

public import TruthMines.Results.ProjectiveSplitting.Circle
public import TruthMines.Results.ProjectiveSplitting.Height

/-!
# Averaging over the p+1 roots
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProjectiveSplitting

open Core.NumberTheory.Arith Emb Core.NumberTheory.TotallyPadic Finset Real
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {e c b x : A}

theorem Coeff.average (h : Coeff p e c) (B : ℝ)
    (ha : ∀ σ : A →+* ℂ, ∑ x ∈ rootsIn p.val e c, localHeight x ⟨none,σ⟩ ≤ B) :
    ∃ x ∈ rootsIn p.val e c, height x ≤ (log p.val + B) / (p.val+1 : ℝ) := by
  have hn := card_pos.mp ((Nat.succ_pos p.val).trans_eq h.card.symm)
  apply exists_le_of_sum_le (g := fun _ ↦ (log p.val + B)/(p.val+1:ℝ)) hn
  rw [sum_const,h.card,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]
  exact h.height_sum ha

def recover (p : Nat.Primes) (e x : A) :=
  (-(p.val * (x^(p.val+1)-e)) / (x^p.val-x))^2 / e

lemma Twist.recover_eq (h : Twist p e) (hc : c^2 = e*b) (hx : x ∈ rootsIn p.val e c) :
    recover p e x = b := by
  have H := mem_rootsIn.mp hx
  rw [equation,one_mul] at H
  have ht : -(p.val * (x^(p.val+1)-e)) / (x^p.val-x) = c := by
    rw [div_eq_iff (sub_ne_zero.mpr (h.no_fixed hx))]
    linear_combination -H
  rw [recover,ht,hc,mul_div_cancel_left₀ _ h.ne]

theorem Twist.small (h : Twist p e) (hb : Input p b) :
    ∃ x ∈ totallyPadic p, Nontorsion x ∧ height x ≤ log p.val / (p.val+1 : ℝ) ∧
      recover p e x = b := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (e*b) (by decide : 0 < 2)
  have he := h.coeff hb hc
  have ha (σ : A →+* ℂ) : ∑ x ∈ rootsIn p.val e c, localHeight x ⟨none,σ⟩ ≤ 0 := by
    exact le_of_eq (sum_eq_zero (fun x hx ↦ local_low (h.arch hb hc hx σ).le))
  obtain ⟨x,hx,hsmall⟩ := he.average 0 ha
  rw [add_zero] at hsmall
  exact ⟨x,he.totally hx,h.nt he hx,hsmall,h.recover_eq hc hx⟩

end TruthMines.Results.ProjectiveSplitting
