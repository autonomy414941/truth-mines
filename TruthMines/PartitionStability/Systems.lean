import TruthMines.PartitionStability.Elimination
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card

/-!
Process all equations with the same last slot simultaneously. At most
one pivot per scalar equation is used across the entire system.
-/

open Finset

namespace TruthMines.PartitionStability

variable {R A B : Type} [CommRing R] [IsDomain R] [Fintype A] [Fintype B] {n : ℕ}

theorem solve (X : Fin n → B → R) (last : A → Fin n) (good : A → (Fin n → B → R) → Prop)
    (keep : ∀ a x y, (∀ i, i ≤ last a → x i = y i) → good a x → good a y)
    (step : ∀ a x, ∃ M : B → R, ∀ v, ∑ j, M j * v j = 0 →
      good a (Function.update x (last a) v)) :
    ∃ (y : Fin n → B → R) (q : Fin n → R) (p : Finset (Fin n × B)),
      (∀ i, q i ≠ 0) ∧ p.card ≤ Fintype.card A ∧
      (∀ i j, (i,j) ∉ p → y i j = q i * X i j) ∧ ∀ a, good a y := by
  classical
  let done (e : ℕ) := univ.filter (fun a => (last a).val < e)
  suffices hh : ∀ e ≤ n, ∃ (y : Fin n → B → R) (q : Fin n → R) (p : Finset (Fin n × B)),
      (∀ i, q i ≠ 0) ∧ p.card ≤ (done e).card ∧
      (∀ i j, (i,j) ∉ p → y i j = q i * X i j) ∧ ∀ a ∈ done e, good a y by
    obtain ⟨y,q,p,hq,hp,hy,hg⟩ := hh n le_rfl
    exact ⟨y,q,p,hq,hp.trans (card_le_univ _),hy,
      fun a => hg a (mem_filter.mpr ⟨mem_univ _,(last a).isLt⟩)⟩
  intro e he
  induction e with
  | zero => exact ⟨X,fun _ => 1,∅,fun _ => one_ne_zero,by simp,by simp,by simp [done]⟩
  | succ e ih =>
    let k : Fin n := ⟨e,he⟩
    let s := univ.filter (fun a => last a = k)
    obtain ⟨x,q,p,hq,hp,hx,hg⟩ := ih (by omega)
    choose M hM using fun a => step a x
    obtain ⟨v,u,t,hu,ht,hv,hm⟩ := eliminate s (X k) M
    refine ⟨Function.update x k v, Function.update q k u, p ∪ t.image (Prod.mk k),?_,?_,?_,?_⟩
    · intro i
      by_cases h : i = k
      · simpa [h] using hu
      · simpa [h] using hq i
    · have hdis : Disjoint (done e) s := by
        refine disjoint_left.mpr fun a ha hs => ?_
        have h := (mem_filter.mp ha).2
        rw [(mem_filter.mp hs).2] at h
        exact lt_irrefl _ h
      have heq : done (e+1) = done e ∪ s := by
        ext a
        simp [done,s,Fin.ext_iff,k]
        omega
      rw [heq, card_union_of_disjoint hdis]
      exact (card_union_le _ _).trans (Nat.add_le_add hp (card_image_le.trans ht))
    · intro i j hij
      simp only [mem_union, not_or] at hij
      by_cases h : i = k
      · subst i
        rw [Function.update_self, Function.update_self]
        exact hv _ fun hj => hij.2 (mem_image_of_mem _ hj)
      · rw [Function.update_of_ne h, Function.update_of_ne h]
        exact hx _ _ hij.1
    intro a ha
    by_cases h : last a = k
    · have hs : a ∈ s := mem_filter.mpr ⟨mem_univ _,h⟩
      simpa only [h] using hM a v (hm a hs)
    have hlt : (last a).val < e := by
      have hl := (mem_filter.mp ha).2
      have hne : (last a).val ≠ e := fun h' => h (Fin.ext h')
      omega
    refine keep a x _ (fun i hi => ?_) (hg _ (mem_filter.mpr ⟨mem_univ _,hlt⟩))
    exact (Function.update_of_ne (show i ≠ k from ne_of_lt (lt_of_le_of_lt hi hlt)) _ _).symm

end TruthMines.PartitionStability
