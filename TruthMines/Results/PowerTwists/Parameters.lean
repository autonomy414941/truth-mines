module

public import TruthMines.Results.PowerTwists.Slots
public import TruthMines.Core.NumberTheory.PowerFree.BinaryForms

/-!
# Recovering squarefree parameters

For the lower bound we impose squarefreeness of the product of
the parameters. A prime in slot i then occurs in the denominator
with valuation exactly i+1. Thus the rational argument determines
all the parameters.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace PowerTwists

variable {m : ℕ}

lemma factors_pos {ι : Type} [Fintype ι] {s : ι → ℕ} (h : Squarefree (∏ i, s i)) (i : ι) :
    0 < s i := Nat.pos_of_ne_zero (prod_ne_zero_iff.mp h.ne_zero i (mem_univ _))

private lemma identify_slot {s : Fin m → ℕ} (h : Squarefree (∏ i, s i)) (p : ℕ)
    (i : Fin m) (hi : (s i).factorization p ≠ 0) :
    (s i).factorization p = 1 ∧ (denom s).factorization p = place i := by
  have hp := h.natFactorization_le_one p
  rw [Nat.factorization_prod_apply (fun j _ => (factors_pos h j).ne'),
    ← add_sum_erase _ _ (mem_univ i)] at hp
  have hv : (s i).factorization p = 1 := by omega
  refine ⟨hv,?_⟩
  rw [denom,slot_valuation (factors_pos h),sum_eq_single_of_mem i (mem_univ _) ?_,hv,mul_one]
  intro j _ hj
  have he := single_le_sum (f := fun j => (s j).factorization p)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hj,mem_univ _⟩)
  rw [show (s j).factorization p = 0 by omega,mul_zero]

private lemma recover_valuation {s : Fin m → ℕ} (h : Squarefree (∏ i, s i)) (p : ℕ)
    (i : Fin m) : (s i).factorization p = if (denom s).factorization p = place i then 1 else 0 := by
  by_cases hi : (s i).factorization p = 0
  · rw [hi]
    symm
    apply ite_eq_right
    intro he
    have hu : ∃ j, (s j).factorization p ≠ 0 := by
      by_contra! h₀
      rw [denom,slot_valuation (factors_pos h)] at he
      simp only [h₀,mul_zero,sum_const_zero] at he
      exact (place_pos _).ne he
    obtain ⟨j,hj⟩ := hu
    have hh := (identify_slot h p j hj).2
    have he' : j = i := Fin.ext (Nat.succ.inj (hh.symm.trans he))
    exact hj (he'.symm ▸ hi)
  obtain ⟨h₁,h₂⟩ := identify_slot h p i hi
  rw [ite_eq_left h₂,h₁]

private lemma denom_inj {s t : Fin m → ℕ} (hs : Squarefree (∏ i, s i))
    (ht : Squarefree (∏ i, t i)) (he : denom s = denom t) : s = t := by
  funext i
  apply Nat.eq_of_factorization_eq (factors_pos hs i).ne' (factors_pos ht i).ne'
  intro p
  rw [recover_valuation hs,recover_valuation ht,he]

def argument (x : Option (Fin m) → ℕ) : Point := (x none,denom (x ∘ some))

lemma primitive_argument {x : Option (Fin m) → ℕ} (h : Squarefree (∏ i, x i)) :
    prim (argument x) := by
  have hp := denom_pos (s := x ∘ some) (fun i => factors_pos h _)
  rw [Fintype.prod_option] at h
  simp only [prim,argument,Int.natAbs_natCast,Nat.cast_pos]
  exact ⟨hp,Nat.Coprime.of_dvd_right (denom_dvd _)
    ((Nat.coprime_of_squarefree_mul h).pow_right _)⟩

lemma argument_inj : Set.InjOn (argument (m := m)) {x | Squarefree (∏ i, x i)} := by
  intro x hx y hy hxy
  change Squarefree (∏ i, x i) at hx
  change Squarefree (∏ i, y i) at hy
  rw [Fintype.prod_option] at hx hy
  simp only [argument,Prod.mk.injEq,Int.ofNat_inj] at hxy
  have he := denom_inj (s := x ∘ some) (t := y ∘ some) hx.of_mul_right hy.of_mul_right hxy.2
  funext i
  cases i with
  | none => exact hxy.1
  | some i => exact congrFun he i

end PowerTwists
