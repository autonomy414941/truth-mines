module

public import TruthMines.BinarySidon.Correlation

/-!
# Unique signed differences bound the multiplicity at each XOR displacement
-/

@[expose] public section

noncomputable section

namespace TruthMines.BinarySidon

open Finset Function Real
open scoped Classical

variable {n : ℕ}

/-- Distinct unordered pairs, with repetition allowed, have distinct
coordinatewise integer sums. In particular no reduction modulo 2 is made. -/
def IsSidon (C : Finset (Word n)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, ∀ d ∈ C,
    (∀ i, (a i).toNat + (b i).toNat = (c i).toNat + (d i).toNat) →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def origin (n : ℕ) : Word n := fun _ ↦ false

def pairsAt (C : Finset (Word n)) (z : Word n) : Finset (Word n × Word n) :=
  (C ×ˢ C).filter fun w ↦ shift w.1 w.2 = z

theorem shift_self (x : Word n) : shift x x = origin n := by
  funext i
  simp [shift, origin]

theorem shift_origin {x y : Word n} (h : shift x y = origin n) : x = y := by
  funext i
  have he : (x i ^^ y i) = false := congrFun h i
  revert he
  cases x i <;> cases y i <;> decide

theorem pairs_origin (C : Finset (Word n)) :
    (pairsAt C (origin n)).card ≤ C.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro w hw
    exact (mem_product.mp (mem_filter.mp hw).1).1
  · intro w hw u hu h
    exact Prod.ext h ((shift_origin (mem_filter.mp hw).2).symm.trans
      (h.trans (shift_origin (mem_filter.mp hu).2)))

private theorem bit_difference (a b c d z : Bool) (h1 : (a ^^ b) = z) (h2 : (c ^^ d) = z)
    (h3 : z → a = c) : a.toNat + d.toNat = c.toNat + b.toNat := by
  revert h1 h2 h3
  cases a <;> cases b <;> cases c <;> cases d <;> cases z <;> decide

theorem wt_card (z : Word n) : Fintype.card {i // z i = true} = wt z := by
  have he (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simp only [Fintype.card_subtype, wt, he, sum_boole, Nat.cast_id]

/-- At fixed nonzero XOR, the first word on the differing coordinates
specifies the signed difference and hence specifies the entire ordered pair. -/
theorem pairs_bound {C : Finset (Word n)} (hc : IsSidon C) {z : Word n} (hz : z ≠ origin n) :
    (pairsAt C z).card ≤ 2 ^ wt z := by
  let f (w : Word n × Word n) (i : {i // z i = true}) := w.1 i
  have hi : Set.InjOn f (pairsAt C z) := by
    rintro ⟨a,b⟩ hw ⟨c,d⟩ hu h
    obtain ⟨hw, e1⟩ := mem_filter.mp hw
    obtain ⟨hu, e2⟩ := mem_filter.mp hu
    obtain ⟨ha,hb⟩ := mem_product.mp hw
    obtain ⟨hc',hd⟩ := mem_product.mp hu
    have e (i : Fin n) : (a i).toNat + (d i).toNat = (c i).toNat + (b i).toNat :=
      bit_difference _ _ _ _ (z i) (congrFun e1 i) (congrFun e2 i)
        (fun hh ↦ congrFun h ⟨i, hh⟩)
    rcases hc a ha d hd c hc' b hb e with h1 | h2
    · exact Prod.ext h1.1 h1.2.symm
    · exact False.elim (hz (e1.symm.trans (h2.1 ▸ shift_self b)))
  refine (card_le_card_of_injOn f (fun w _ ↦ mem_univ _) hi).trans_eq ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, wt_card]

theorem pair_count (C : Finset (Word n)) (f : Word n → ℝ) :
    ∑ x ∈ C, ∑ y ∈ C, f (shift x y) = ∑ z, (pairsAt C z).card * f z := by
  have h := sum_fiberwise (C ×ˢ C) (fun w ↦ shift w.1 w.2) (fun w ↦ f (shift w.1 w.2))
  rw [sum_product] at h
  rw [← h]
  refine sum_congr rfl fun z _ ↦ ?_
  calc
    _ = ∑ _w ∈ pairsAt C z, f z := by
      exact sum_congr rfl fun w hw ↦ congrArg f (mem_filter.mp hw).2
    _ = _ := by simp

end TruthMines.BinarySidon
