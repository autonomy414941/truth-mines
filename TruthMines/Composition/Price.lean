module

public import TruthMines.Composition.Centered

/-!
# Gaussian prices on the lattice of zero-sum differences
-/

@[expose] public section

noncomputable section

namespace TruthMines.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} {q a b s : ℕ} {t : ℝ}

def price (t : ℝ) (z : Fin q → Grid s) :=
  if ∑ c, displacement z c = 0 then exp (t * (variance q s - normSq z)) else 0

def partition (q s : ℕ) (t : ℝ) := ∑ z : Fin q → Grid s, price t z

theorem price_nonneg (t : ℝ) (z : Fin q → Grid s) : 0 ≤ price t z := by
  unfold price
  split <;> positivity

theorem partition_gt (hq : 2 ≤ q) (hs : 2 ≤ s) (ht : 0 < t) :
    1 < partition q s t := by
  let z : Fin q → Grid s := fun _ ↦ ⟨s,by omega⟩
  have he : normSq z = 0 := by simp [z,normSq,displacement]
  refine lt_of_lt_of_le ?_ (single_le_sum (f := @price q s t)
    (fun z _ ↦ price_nonneg _ _) (mem_univ z))
  rw [price,he,sub_zero,ite_eq_left (by simp [z,displacement]),one_lt_exp_iff]
  exact mul_pos ht (var_pos hq hs)

theorem partition_ge (hq : 2 ≤ q) (hs : 2 ≤ s) (ht : 0 ≤ t) :
    1 ≤ partition q s t := by
  rcases ht.eq_or_lt with he|he
  · subst t
    let z : Fin q → Grid s := fun _ ↦ ⟨s,by omega⟩
    refine le_trans ?_ (single_le_sum (f := @price q s 0)
      (fun z _ ↦ price_nonneg _ _) (mem_univ z))
    simp [price,z,displacement]
  exact (partition_gt hq hs he).le

def splitRows (q b s : ℕ) : (Fin (b*q) → Grid s) ≃ (Fin b → Fin q → Grid s) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

def payment (q b : ℕ) (t : ℝ) (z : Fin (b*q) → Grid s) :=
  ∏ i, price t (splitRows q b s z i)

theorem payment_sum (q b s : ℕ) (t : ℝ) :
    ∑ z : Fin (b*q) → Grid s, payment q b t z = partition q s t ^ b := by
  unfold payment
  rw [Equiv.sum_comp (splitRows q b s) (fun d ↦ ∏ i, price t (d i)),
    ← Fintype.prod_sum (fun _ : Fin b ↦ @price q s t),prod_const,card_univ,Fintype.card_fin]
  rfl

def bill (t : ℝ) (g : A → Column q b) (u : Tuple s A) :=
  1 + t * (b * variance q s - ∑ i, normSq (diff g u i))

theorem bill_le (t : ℝ) (g : A → Column q b) (u : Tuple s A) :
    bill t g u ≤ payment q b t (delta (expand g) u) := by
  change _ ≤ ∏ i, price t (diff g u i)
  simp_rw [price,sum_diff, ite_true]
  rw [← Real.exp_sum,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    bill,add_comm]
  exact add_one_le_exp _

theorem bill_lower [Fintype A] (hq : 2 ≤ q) (hs : 2 ≤ s) (ht : 0 ≤ t)
    (f : A → Word a) (g : A → Column q b) :
    energy s f ≤ ∑ u ∈ hits s f, bill t g u := by
  have he := sum_le_sum (s := univ) (fun i _ ↦ average hq hs f g i)
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hl := mul_le_mul_of_nonneg_left he ht
  simp only [bill, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  unfold energy at *
  linarith

end TruthMines.Composition
