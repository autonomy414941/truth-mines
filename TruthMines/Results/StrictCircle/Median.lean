module

public import TruthMines.Core.Combinatorics.Pentagon
public import TruthMines.Results.StrictCircle.Law
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Median thresholds, first for a single set, then for a pooled
pair of samples. The threshold may have positive mass. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.Combinatorics.Pentagon
namespace TruthMines.Results.StrictCircle

variable {I : Type} {n : ℕ}

theorem median (s : Finset I) (f : I → ℝ) :
    ∃ c : ℝ, 2 * #(s.filter fun x => f x < c) ≤ #s ∧ 2 * #(s.filter fun x => c < f x) ≤ #s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact ⟨0,by simp⟩
  let t := s.filter fun y => 2 * #(s.filter fun x => f x < f y) ≤ #s
  have ht : t.Nonempty := by
    obtain ⟨x,hx,p⟩ := exists_min_image s f hs
    have e : (s.filter fun y => f y < f x) = ∅ := by
      exact filter_eq_empty_iff.mpr fun y hy => (p y hy).not_gt
    exact ⟨x,mem_filter.mpr ⟨hx,by simp [e]⟩⟩
  obtain ⟨x,hx,p⟩ := exists_max_image t f ht
  refine ⟨f x,(mem_filter.mp hx).2,?_⟩
  by_contra! e
  have hk : (s.filter fun y => f x < f y).Nonempty := card_pos.mp (by omega)
  obtain ⟨y,hy,q⟩ := exists_min_image _ f hk
  apply (mem_filter.mp hy).2.not_ge
  apply p y
  refine mem_filter.mpr ⟨(mem_filter.mp hy).1,?_⟩
  have h : (s.filter fun z => f z < f y) ⊆ (s.filter fun z => ¬f x < f z) := by
    intro z hz
    obtain ⟨hz',lt⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz',fun h => lt.not_ge (q _ (mem_filter.mpr ⟨hz',h⟩))⟩
  have := card_le_card h
  have := card_filter_add_card_filter_not (s := s) fun z => f x < f z
  omega

theorem median_mass [Fintype I] (s : Finset I) (f : I → ℝ) :
    ∃ c : ℝ, mass s ≤ 2 * mass (s.filter fun x => c ≤ f x) ∧
      mass s ≤ 2 * mass (s.filter fun x => f x ≤ c) := by
  obtain ⟨c,hl,hr⟩ := median s f
  have a := card_filter_add_card_filter_not (s := s) fun z => f z < c
  have b := card_filter_add_card_filter_not (s := s) fun z => c < f z
  simp only [not_lt] at a b
  refine ⟨c,?_,?_⟩ <;> unfold mass <;> rw [← mul_div_assoc] <;>
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _) <;> exact_mod_cast (by omega)

private theorem filter_sum (s t : Finset I) (p : I ⊕ I → Prop) [DecidablePred p] :
    #((s.disjSum t).filter p) =
      #(s.filter fun x => p (.inl x)) + #(t.filter fun x => p (.inr x)) := by
  rw [← card_disjSum]
  congr 1
  ext x
  cases x <;> simp

theorem median_pool (s t : Finset (Vec n)) (f g : Vec n → ℝ) :
    ∃ c : ℝ, pool (s.filter fun x => f x < c) (t.filter fun y => g y < c) ≤ pool s t / 2 ∧
      pool (s.filter fun x => c < f x) (t.filter fun y => c < g y) ≤ pool s t / 2 := by
  obtain ⟨c,hl,hr⟩ := median (s.disjSum t) (Sum.elim f g)
  rw [filter_sum,card_disjSum] at hl hr
  simp only [Sum.elim_inl,Sum.elim_inr] at hl hr
  have p : (0 : ℝ) < Fintype.card (Vec n) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mul_comm 2] at hl hr
  refine ⟨c,?_,?_⟩ <;> unfold pool mass <;> field_simp <;>
    first | exact_mod_cast hl | exact_mod_cast hr

end TruthMines.Results.StrictCircle
