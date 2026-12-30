module

import TruthMines.Core.NumberTheory.MixedRadix
public import TruthMines.Results.CyclicTripleBasis.NonlinearSums
public import Mathlib.Data.Sym.Card

/-! # Compression of differences in the nonlinear block

The main digits of the two special inputs can be exchanged independently.
At the quiet label the differences at these same digits use only the
auxiliary coordinates. In a starter the difference of the quiet inputs
is sufficient.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.MixedRadix

namespace TruthMines.Results.CyclicTripleBasis.Encoding

variable {T : Type} {L K C R : ℕ} {w : T} (E : Encoding w L K C R)

def specials (u v : E.U) :=
  ((fun l => s(u (.inl l), v (.inl l))), fun k => (u (.inr k), v (.inr k)))

def quietCode (x y : E.U) :=
  ((fun l => ((E.second (.inl l) (.inr w) (x (.inl l)) : ZMod (E.aux (.inl l))) -
    (E.second (.inl l) (.inr w) (y (.inl l)) : ℤ))), fun k => diffCode (x (.inr k)) (y (.inr k)))

lemma specials_eq {u v x y : E.U} (h : E.specials u v = E.specials x y) :
    E.points (.inl true) u - E.points (.inl false) v =
    E.points (.inl true) x - E.points (.inl false) y := by
  have hm (l : Fin (L + 1)) := Sym2.eq_iff.mp
    (show s(u (.inl l), v (.inl l)) = s(x (.inl l), y (.inl l)) from
      congrFun (congrArg Prod.fst h) l)
  have hs (k : Fin (K+1)) : u (.inr k) = x (.inr k) ∧ v (.inr k) = y (.inr k) :=
    Prod.mk.inj (congrFun (congrArg Prod.snd h) k)
  apply Prod.ext
  · simp only [points, Prod.fst_sub]
    unfold M
    rw [← map_sub, ← map_sub]
    apply congrArg (pack E.radix)
    ext l
    rcases hm l with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [first, hu, hv, add_comm]
  · ext j
    rcases j with (l | k) | (t | k)
    · simp only [Prod.snd_sub, points, Pi.sub_apply, rows, high_special, instant]
      rcases hm l with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu, hv, add_comm]
    · simp only [Prod.snd_sub, points, Pi.sub_apply, rows, high_special, (hs k).1, (hs k).2]
    · simp only [Prod.snd_sub, points, Pi.sub_apply, rows, second]
    · simp only [Prod.snd_sub, points, Pi.sub_apply, rows, (hs k).1, (hs k).2]

lemma quiet_eq {u v x y : E.U} (h : E.quietCode u v = E.quietCode x y) :
    E.points (.inr w) u - E.points (.inr w) v =
    E.points (.inr w) x - E.points (.inr w) y := by
  have hs (k : Fin (K+1)) : delta (u (.inr k)) (v (.inr k)) =
      delta (x (.inr k)) (y (.inr k)) := diffCode_eq (congrFun (congrArg Prod.snd h) k)
  have hb (t : Stage L K) :
      (E.a.d t w).b * delta (u t) (v t) = (E.a.d t w).b * delta (x t) (y t) := by
    cases t with
    | inl l => simp [E.a.quiet_main, quiet]
    | inr k => rw [hs]
  apply Prod.ext
  · simp [points, first, E.a.quiet_main, quiet]
  · ext j
    rcases j with t | ((l | k) | k)
    · simp only [Prod.snd_sub, points, Pi.sub_apply, rows, high_ord, ← Int.cast_sub, ← mul_sub]
      exact congrArg (Int.cast : ℤ → ZMod _) (hb _)
    · exact congrFun (congrArg Prod.fst h) l
    · simp only [Prod.snd_sub, points, Pi.sub_apply, rows, second, ← Int.cast_sub, ← mul_sub]
      exact congrArg (Int.cast : ℤ → ZMod _) (congrArg (_ * ·) (hs k))
    · simp only [Prod.snd_sub, points, Pi.sub_apply, rows, first, ← Int.cast_sub, ← mul_sub]
      exact congrArg (Int.cast : ℤ → ZMod _) (congrArg (_ * ·) (hs k))

theorem overlap_bound :
    (outputs (overlap E.points (.inl true) (.inl false) (.inr w))).card ≤
      ((E.s.N + 1).choose 2 ^ (L + 1) * (E.s.N * E.s.N) ^ (K + 1)) *
        (E.s.top ^ (L + 1) * (2 * E.s.N) ^ (K + 1)) := by
  let code (x : E.U × E.U × E.U × E.U) := (E.specials x.1 x.2.1, E.quietCode x.2.2.1 x.2.2.2)
  have : ∀ l, NeZero (E.aux (.inl l)) := fun l => ⟨(E.prime _).1.ne_zero⟩
  apply le_trans (outputs_bound _ code
    (fun _ _ h => congrArg₂ (· + ·) (E.specials_eq (Prod.mk.inj h).1)
      (E.quiet_eq (Prod.mk.inj h).2)))
  have h : Fintype.card ((l : Fin (L+1)) → ZMod (E.aux (.inl l))) ≤ E.s.top ^ (L+1) := by
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun l => E.aux (.inl l))
      (g := fun _ => E.s.top) (fun l _ => (E.prime _).below.le)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Sym2.card]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

end TruthMines.Results.CyclicTripleBasis.Encoding
