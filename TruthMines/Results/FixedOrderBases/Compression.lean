module

import TruthMines.Core.NumberTheory.MixedRadix
public import TruthMines.Results.FixedOrderBases.Coverage
public import Mathlib.Data.Sym.Card

/-! # A short code for the signed support -/

@[expose] public section

open TruthMines.Core.NumberTheory.MixedRadix

open Finset TruthMines.Results.CyclicTripleBasis

namespace TruthMines.Results.FixedOrderBases.Codec

variable {T J : Type} [Fintype J] [DecidableEq J] {L K C R : ℕ} {w : J ↪ T}
    (E : Codec w L K C R)

def skew (z : E.U × E.U × (J → E.U) × (J → E.U)) : E.G :=
  (E.render (E.special true z.1) - E.render (E.special false z.2.1)) +
    (E.plain w z.2.2.1 - E.plain w z.2.2.2)

def specialCode (u v : E.U) :=
  ((fun l => s(u (.inl l), v (.inl l))), fun k => (u (.inr k), v (.inr k)))

def quietCode (x y : J → E.U) :=
  ((fun l j => (E.gap w x y (.inl l) (some (some j)) : ZMod (E.mid (.inl l) j))),
    fun k i => diffCode (x i (.inr k)) (y i (.inr k)))

lemma code_special {u v x y : E.U} (h : E.specialCode u v = E.specialCode x y) :
    E.render (E.special true u) - E.render (E.special false v) =
    E.render (E.special true x) - E.render (E.special false y) := by
  have hm (l : Fin (L + 1)) := Sym2.eq_iff.mp
    (show s(u (.inl l), v (.inl l)) = s(x (.inl l), y (.inl l)) from
      congrFun (congrArg Prod.fst h) l)
  have hs (k : Fin (K+1)) : u (.inr k) = x (.inr k) ∧ v (.inr k) = y (.inr k) :=
    Prod.mk.inj (congrFun (congrArg Prod.snd h) k)
  rw [← map_sub, ← map_sub]
  apply congrArg E.render
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · funext t
    rcases t with l | k
    · rcases hm l with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [special, expDigit, hu, hv, add_comm]
    · simp [special, (hs k).1, (hs k).2]
  · funext t
    rcases t with l | k
    · rcases hm l with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [special, instant, hu, hv, add_comm]
    · simp [special, (hs k).1, (hs k).2]

lemma code_quiet {u v x y : J → E.U} (h : E.quietCode u v = E.quietCode x y) :
    E.plain w u - E.plain w v = E.plain w x - E.plain w y := by
  have hs (k : Fin (K+1)) (j : AllRows J) :
      E.gap w u v (.inr k) j = E.gap w x y (.inr k) j := by
    apply sum_congr rfl
    intro i _
    exact congrArg (_ * ·) (diffCode_eq (congrFun (congrFun (congrArg Prod.snd h) k) i))
  have hm (l : Fin (L+1)) (j : AllRows J) (h0 : ∀ i, E.a.d (.inl l) (w i) j = 0) :
      E.gap w u v (.inl l) j = E.gap w x y (.inl l) j := by simp [gap, h0]
  have hb (t : Stage L K) :
      E.gap w u v t (some none) = E.gap w x y t (some none) := by
    rcases t with l | k
    · exact hm _ _ fun i => (E.a.quiet l i).2
    · exact hs _ _
  rw [plain, plain, plain, plain, ← map_sub, ← map_sub, E.diff_eq, E.diff_eq]
  refine Prod.ext ?_ ?_
  · apply congrArg (pack E.radix)
    funext l
    exact hm _ _ fun i => (E.a.quiet l i).1
  · funext j
    rcases j with t | ⟨l | k, i⟩ | k
    · exact congrArg (Int.cast : ℤ → ZMod _) (hb _)
    · exact congrFun (congrFun (congrArg Prod.fst h) l) i
    · exact congrArg (Int.cast : ℤ → ZMod _) (hs k _)
    · exact congrArg (Int.cast : ℤ → ZMod _) (hs k _)

theorem skew_bound :
    (outputs E.skew).card ≤
      ((E.s.N + 1).choose 2 ^ (L + 1) * (E.s.N * E.s.N) ^ (K + 1)) *
        ((E.s.top ^ Fintype.card J) ^ (L + 1) *
          ((2 * E.s.N) ^ Fintype.card J) ^ (K + 1)) := by
  let code (x : E.U × E.U × (J → E.U) × (J → E.U)) :=
    (E.specialCode x.1 x.2.1, E.quietCode x.2.2.1 x.2.2.2)
  have : ∀ l j, NeZero (E.mid (.inl l) j) := fun _ _ => ⟨(E.prime _).1.ne_zero⟩
  apply le_trans (outputs_bound E.skew code
    (fun _ _ h => congrArg₂ (· + ·) (E.code_special (Prod.mk.inj h).1)
      (E.code_quiet (Prod.mk.inj h).2)))
  have ht : Fintype.card ((l : Fin (L+1)) → (j : J) → ZMod (E.mid (.inl l) j)) ≤
      (E.s.top ^ Fintype.card J) ^ (L+1) := by
    rw [Fintype.card_pi]
    conv_rhs => rw [← Fintype.card_fin (L+1), ← card_univ (α := Fin (L+1)), ← prod_const]
    apply prod_le_prod
    intro l _
    rw [Fintype.card_pi, ← card_univ, ← prod_const]
    apply prod_le_prod
    intro j _
    rw [ZMod.card]
    exact (E.prime _).below.le
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Sym2.card]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)

end TruthMines.Results.FixedOrderBases.Codec
