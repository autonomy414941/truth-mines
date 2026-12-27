module

public import TruthMines.Results.SymplecticOdd.Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticOdd

open SymplecticTorus
open SymplecticTorus.Action

open Function

variable {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ}
  {w : V [⋀^Fin n]→ₗ[ℝ] ℝ} {v : Fin n → V}

/-- Choose generators separately in each input of a nonzero evaluation. -/
lemma choose_inputs {B : Fin n → Set V} (hv : w v ≠ 0)
    (hb : ∀ i, v i ∈ Submodule.span ℝ (B i)) :
    ∃ u, w u ≠ 0 ∧ ∀ i, u i ∈ B i := by
  suffices ∀ s : Finset (Fin n), ∃ u, w u ≠ 0 ∧
      (∀ j ∈ s, u j ∈ B j) ∧ ∀ j ∉ s, u j = v j by
    obtain ⟨u,h,hu,_⟩ := this Finset.univ
    exact ⟨u,h,fun i => hu i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨v,hv,by simp,fun _ _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu,he,hf⟩ := ih
    have hex : ∃ x ∈ B i, w (update u i x) ≠ 0 := by
      by_contra! hm
      have h (x : V) (hx : x ∈ Submodule.span ℝ (B i)) : w (update u i x) = 0 := by
        induction hx using Submodule.span_induction with
        | mem x hx => exact hm x hx
        | zero => exact w.map_update_zero _ _
        | add x y _ _ a b => rw [w.map_update_add,a,b,add_zero]
        | smul a x _ h => rw [w.map_update_smul,h,smul_zero]
      apply hu
      simpa using h (u i) (by rw [hf i hi]; exact hb i)
    obtain ⟨x,hx,hw⟩ := hex
    refine ⟨update u i x,hw,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa using hx
      · rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
        exact he j hj
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      rw [update_of_ne hj.1,hf j hj.2]

lemma odd_fiber {ι : Type} [DecidableEq ι] [Finite ι] (h : Odd n) (p : Fin n → ι) :
    ∃ a, Odd (Finset.univ.filter fun i => p i = a).card := by
  let := Fintype.ofFinite ι
  by_contra! he
  have hsum := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ p
  simp only [Finset.mem_univ,Finset.filter_true,Finset.card_univ,Fintype.card_fin] at hsum
  have hev (a : ι) : Even (Finset.univ.filter fun i => p i = a).card :=
    Nat.not_odd_iff_even.mp (he a)
  choose k hk using hev
  simp_rw [hk, Finset.sum_add_distrib] at hsum
  obtain ⟨j,hj⟩ := h
  omega

lemma sign_inputs {s : Finset (Fin n)} (hs : Odd s.card)
    {u : Fin n → V} (hu : w u = w v)
    (hp : ∀ i ∈ s, u i = -v i) (hm : ∀ i ∉ s, u i = v i) : w v = 0 := by
  have e : u = fun i => (if i ∈ s then (-1:ℝ) else 1) • v i := by
    funext i
    by_cases h : i ∈ s
    · simp [h,hp i h]
    · simp [h,hm i h]
  rw [e,w.map_smul_univ,← Finset.prod_filter] at hu
  simp [hs.neg_one_pow] at hu
  linarith

/-- Rotating two inputs x, Tx by T, with T² + T + 1 = 0, preserves
their bivector. All other inputs may be arbitrary. -/
lemma rotate_two {i j : Fin n} (h : i ≠ j) {u : Fin n → V}
    (hi : u i = v j) (hj : u j = -(v i + v j))
    (he : ∀ k, k ≠ i → k ≠ j → u k = v k) : w u = w v := by
  let q := v ∘ Equiv.swap i j
  have e : u = update q j (-(q j + q i)) := by
    funext k
    by_cases hj' : k = j
    · subst k
      simp [q,hj]
    rw [update_of_ne hj']
    by_cases hi' : k = i
    · subst k
      simp [q,hi]
    simp [q,he k hi' hj',Equiv.swap_apply_of_ne_of_ne hi' hj']
  rw [e,w.map_update_neg,w.map_update_add,update_eq_self,w.map_update_self q h.symm,
      add_zero,w.map_swap v h,neg_neg]

end TruthMines.Results.SymplecticOdd
