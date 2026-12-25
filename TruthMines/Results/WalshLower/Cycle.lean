module

public import TruthMines.Results.WalshLower.Fourier
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The masks in the cycle construction of Koshta
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.WalshLower

open Finset Real
open scoped Classical BigOperators

/-! The coordinates at each site are a vertex of the cycle and a private
pair. A word J says which sites use the edge to their predecessor. A
second word b chooses one of the two ends of each edge or pair. -/

variable {r : ℕ}

abbrev Site (r : ℕ) := Fin r × (Unit ⊕ Bool)
abbrev Word (r : ℕ) := Fin r → Bool

def siteMask (J b : Word r) : Site r → Bool
  | (i, .inl _) => (J i && !b i) ^^ (J (finRotate r i) && b (finRotate r i))
  | (i, .inr t) => !J i && (b i == t)

def proper (r : ℕ) : Finset (Word r) := univ.erase (fun _ => true)

theorem missing {J : Word r} (h : J ∈ proper r) : ∃ i, J i = false := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (mem_erase.mp h).1
  exact ⟨i, by simpa using hi⟩

theorem siteMask_ne {J : Word r} (h : J ∈ proper r) (b : Word r) :
    siteMask J b ≠ fun _ => false := by
  obtain ⟨i,hi⟩ := missing h
  intro he
  simpa [siteMask, hi] using congrFun he (i, .inr (b i))

theorem around [NeZero r] (P : Fin r → Prop)
    (step : ∀ i, P i → P (finRotate r i)) {i : Fin r} (h : P i) (j : Fin r) : P j := by
  have aux (n : ℕ) : P ((finRotate r)^[n] i) := by
    induction n with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
  have hh := aux (j-i).val
  rwa [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel] at hh

private theorem private_bits {u v a b : Bool}
    (h : ∀ t : Bool, (!u && (a == t)) = (!v && (b == t))) :
    u = v ∧ (u = false → a = b) := by
  have h₀ := h false
  have h₁ := h true
  cases u <;> cases v <;> cases a <;> cases b <;> simp_all

private theorem edge_bits {u v a b c d : Bool}
    (h : ((u && !a) ^^ (v && c)) = ((u && !b) ^^ (v && d)))
    (hu : u = false → a = b) (ha : a ≠ b) : c ≠ d := by
  intro he
  subst d
  cases u <;> cases a <;> cases b <;> cases v <;> cases c <;> simp_all

theorem siteMask_inj [NeZero r] {J K b c : Word r} (hJ : J ∈ proper r)
    (he : siteMask J b = siteMask K c) : J = K ∧ b = c := by
  have h (i : Fin r) := private_bits (u := J i) (v := K i) (a := b i) (b := c i)
    (fun t => congrFun he (i, .inr t))
  have hj : J = K := funext fun i => (h i).1
  subst K
  refine ⟨rfl, ?_⟩
  funext i
  by_contra hi
  obtain ⟨j,hj⟩ := missing hJ
  apply around (fun k => b k ≠ c k) _ hi j ((h j).2 hj)
  intro k hk
  exact edge_bits (v := J (finRotate r k)) (congrFun he (k, .inl ())) (h k).2 hk

private theorem bit_cost (u v a b : Bool) :
    (if ((u && !a) ^^ (v && b)) then 1 else 0) +
      ((if (!u && (a == true)) then 1 else 0) +
        (if (!u && (a == false)) then 1 else 0)) ≤
    (if (u && a) then 0 else 1) + (if (v && b) then 1 else 0) := by
  cases u <;> cases v <;> cases a <;> cases b <;> decide

theorem siteMask_wt (J b : Word r) : wt (siteMask J b) ≤ r := by
  let f (i : Fin r) := if J i && b i then 1 else 0
  let g (i : Fin r) := if J i && b i then 0 else 1
  unfold wt
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, (g i + f (finRotate r i)) := by
      refine sum_le_sum fun i _ => ?_
      rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_unique]
      exact bit_cost _ _ _ _
    _ = ∑ i, (g i + f i) := by
      rw [sum_add_distrib, Equiv.sum_comp, ← sum_add_distrib]
    _ = ∑ _i : Fin r, 1 := by
      refine sum_congr rfl fun i _ => ?_
      unfold f g
      split <;> rfl
    _ = _ := by simp

end TruthMines.Results.WalshLower
