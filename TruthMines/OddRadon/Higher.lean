module

public import TruthMines.OddRadon.TwoForm
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Vanishing of exterior coefficients in degrees at least three

With a fixed origin a basis of the sum-zero space consists of the
edges from that origin. Among three or more endpoints two have the
same membership in the subset indexing the tensor. Their exchange
fixes the coefficient and acts by the alternating sign.
-/

@[expose] public section

namespace TruthMines.OddRadon

noncomputable section

namespace Node

open Finset

variable {I J P : Type*} [DecidableEq I] [DecidableEq J] [Fintype J]
  [AddCommGroup P] [IsAddTorsionFree P] {s : Finset I}

omit [Fintype J] in
theorem swap_comp {x : J → I} (hx : Function.Injective x) (a b : J) :
    Equiv.swap (x a) (x b) ∘ x = x ∘ Equiv.swap a b := by
  ext u
  by_cases ha : u = a
  · simp [ha]
  by_cases hb : u = b
  · simp [hb]
  simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha hb,
    Equiv.swap_apply_of_ne_of_ne (hx.ne ha) (hx.ne hb)]

theorem higher (hJ : 2 < Fintype.card J) (o : I) (v : (J → I) → P)
    (zero : ∀ x, ¬Function.Injective x → v x = 0)
    (alt : ∀ x a b, a ≠ b → v (x ∘ Equiv.swap a b) = -v x)
    (symm : ∀ (σ : Equiv.Perm I), s.map σ.toEmbedding = s → σ o = o →
      ∀ x, v (σ ∘ x) = v x)
    (x : J → I) (ho : ∀ j, x j ≠ o) :
    v x = 0 := by
  by_cases hx : Function.Injective x
  · obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i => decide (x i ∈ s)) (by simpa using hJ)
    have hs : x a ∈ s ↔ x b ∈ s := by simpa using he
    have hfix := symm _ (stabilized hs)
      (Equiv.swap_apply_of_ne_of_ne (ho a).symm (ho b).symm) x
    rw [swap_comp hx, alt x _ _ hne] at hfix
    exact neg_eq_self.mp hfix
  exact zero _ hx

end Node

end

end TruthMines.OddRadon
