import TruthMines.PowerMoment.Triples
import Mathlib.Analysis.Real.Sqrt

/-! # Cauchy–Schwarz and finite representation counts -/

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

variable {α β γ ι : Type} [DecidableEq γ]

def pairSet (f : α → γ) (s : Finset α) (g : β → γ) (t : Finset β) :=
  (s ×ˢ t).filter fun z => f z.1 = g z.2

def energy (f : α → γ) (s : Finset α) : ℝ := #(pairSet f s f s)

lemma energy_nn (f : α → γ) (s : Finset α) : 0 ≤ energy f s := Nat.cast_nonneg _

lemma pairSet_fibers {f : α → γ} {s : Finset α} (g : β → γ) (t : Finset β) {u : Finset γ}
    (hs : Set.MapsTo f (↑s) (↑u)) :
    (#(pairSet f s g t) : ℝ) =
      ∑ n ∈ u, (#{x ∈ s | f x = n} : ℝ) * #{y ∈ t | g y = n} := by
  have hm : Set.MapsTo (fun p : α × β => f p.1) (↑(pairSet f s g t)) (↑u) :=
    by
      intro p hp
      exact hs (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  refine sum_congr rfl fun n _ => ?_
  have he : {z ∈ pairSet f s g t | f z.1 = n} =
      {x ∈ s | f x = n} ×ˢ {y ∈ t | g y = n} := by
    ext z
    simp only [pairSet,mem_filter,mem_product]
    grind
  change (#{z ∈ pairSet f s g t | f z.1 = n} : ℝ) = _
  rw [he,card_product,Nat.cast_mul]

lemma energy_fibers {f : α → γ} {s : Finset α} {u : Finset γ}
    (hs : Set.MapsTo f (↑s) (↑u)) :
    energy f s = ∑ n ∈ u, (#{x ∈ s | f x = n} : ℝ)^2 := by
  simpa only [energy,sq] using pairSet_fibers f s hs

lemma cross (f : α → γ) (s : Finset α) (g : β → γ) (t : Finset β) :
    (#(pairSet f s g t) : ℝ) ≤ √(energy f s) * √(energy g t) := by
  let u := s.image f ∪ t.image g
  have hs : Set.MapsTo f (↑s) (↑u) := fun x hx => mem_union_left _ (mem_image_of_mem _ hx)
  have ht : Set.MapsTo g (↑t) (↑u) := fun y hy => mem_union_right _ (mem_image_of_mem _ hy)
  rw [pairSet_fibers g t hs,energy_fibers hs,energy_fibers ht]
  exact sum_mul_le_sqrt_mul_sqrt _ _ _

lemma energy_cover (f : α → γ) {s : Finset α} {u : Finset ι} {t : ι → Finset α}
    (hc : ∀ x ∈ s, ∃ i ∈ u, x ∈ t i) :
    energy f s ≤ (∑ i ∈ u, √(energy f (t i)))^2 := by
  let r (p : ι × ι) := pairSet f (t p.1) f (t p.2)
  have h : pairSet f s f s ⊆ (u ×ˢ u).biUnion r := by
    intro z hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    obtain ⟨i,hi,hx⟩ := hc _ (mem_product.mp hm).1
    obtain ⟨j,hj,hy⟩ := hc _ (mem_product.mp hm).2
    exact mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,he⟩⟩
  calc
    _ ≤ ∑ p ∈ u ×ˢ u, (#(r p):ℝ) := by
      unfold energy
      exact_mod_cast (card_le_card h).trans card_biUnion_le
    _ ≤ ∑ p ∈ u ×ˢ u, √(energy f (t p.1)) * √(energy f (t p.2)) :=
      sum_le_sum fun p _ => cross _ _ _ _
    _ = _ := by rw [sum_product,sq,sum_mul_sum]

lemma energy_max (f : α → γ) (s : Finset α) (M : ℕ)
    (h : ∀ n, #{x ∈ s | f x = n} ≤ M) :
    energy f s ≤ (#s:ℝ) * M := by
  have hs : Set.MapsTo f (↑s) (↑(s.image f)) := fun x hx => mem_image_of_mem _ hx
  rw [energy_fibers hs,card_eq_sum_card_fiberwise hs,Nat.cast_sum,sum_mul]
  exact sum_le_sum fun i _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h i)) (by positivity)

end PowerMoment
