module

public import TruthMines.OddSums.Deletion

/-!
# Weighted counting with the identity of the omitted item
-/

@[expose] public section

noncomputable section

namespace TruthMines.OddSums

open Finset Function Real
open scoped Classical

open EvenSums

variable {A : Type} {a b s : ℕ}

theorem Shared.separate {f : A → Word a} {g : A → Word b}
    (hc : Shared s f g) {u v : Tuple s A} {c : A → Slots s}
    (hu : LeftInverse c u) (hv : LeftInverse c v)
    (hu' : Match f u) (hv' : Match f v) (j : Slots s) (hj : u j = v j)
    (hd : digit j g u = digit j g v) : u = v := by
  have h1 := cross_color hu hv
  have h2 := cross_color hv hu
  have he : Set.range (cross u v) = Set.range (cross v u) := by
    refine hc _ _ j h1.injective h2.injective (by simp [cross, hj]) ?_ ?_ <;>
      funext i <;> rw [cross_total, cross_total]
    · rw [hu' i, hv' i, add_comm]
    · exact delta_eq g (recover j g hj hd) i
  funext i
  have hx : cross u v i ∈ Set.range (cross v u) := by rw [← he]; exact ⟨i,rfl⟩
  obtain ⟨l,hl⟩ := hx
  have hil := congrArg c hl
  rw [h1 i, h2 l] at hil
  subst l
  unfold cross at hl
  split at hl
  · exact hl.symm
  · exact hl

def record (j : Slots s) (g : A → Word b) (p : Tuple s A × (A → Slots s)) :=
  (digit j g p.1, p.1 j, paint p.1 p.2, p.2 ∘ p.1)

variable [Fintype A]

theorem decoder (j : Slots s) {f : A → Word a} {g : A → Word b} (hc : Shared s f g) :
    Set.InjOn (record j g) ↑(simple s f ×ˢ univ : Finset (Tuple s A × (A → Slots s))) := by
  rintro ⟨u,c⟩ hp ⟨v,d⟩ hq he
  simp only [mem_coe, mem_product, simple, mem_filter, mem_hits, mem_univ, and_true] at hp hq
  simp only [record, Prod.mk.injEq] at he
  obtain ⟨h1,hj,h2,h3⟩ := he
  have h : u = v := hc.separate (painted hp.2 c)
    (by rw [h2]; exact painted hq.2 d) hp.1 hq.1 j hj h1
  subst v
  rw [restore h2 h3]

theorem packing_for_item (j : Slots s) {f : A → Word a} {g : A → Word b} (hc : Shared s f g)
    (w : A → (Fin b → Count s) → ℝ) (hw : ∀ x z, 0 ≤ w x z) :
    ∑ u ∈ simple s f, w (u j) (digit j g u) ≤ labels s * ∑ x, ∑ z, w x z := by
  let _ : Nonempty (Slots s) := ⟨j⟩
  let S := simple s f ×ˢ (univ : Finset (A → Slots s))
  let Y := (Fin b → Count s) × A × (A → Slots s) × (Slots s → Slots s)
  have he := sum_le_sum_of_subset_of_nonneg
    (subset_univ (S.image (record j g)))
    (f := fun z : Y ↦ w z.2.1 z.1) (fun z _ _ ↦ hw _ _)
  rw [sum_image (decoder j hc), sum_product, Fintype.sum_prod_type] at he
  simp_rw [Fintype.sum_prod_type (α₁ := A)] at he
  simp only [record, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod,
    Nat.cast_mul, ← mul_sum] at he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr
    (Fintype.card_pos (α := A → Slots s)) : (0:ℝ) < _)
  unfold labels
  rw [sum_comm (s := (univ : Finset (Fin b → Count s))) (t := (univ : Finset A))] at he
  exact he.trans_eq (by ring)

theorem packing (j : Slots s) {f : A → Word a} {g : A → Word b} (hc : Shared s f g)
    (w : (Fin b → Count s) → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∑ u ∈ simple s f, w (digit j g u) ≤ labels s * Fintype.card A * ∑ z, w z := by
  have he := packing_for_item j hc (fun _ z ↦ w z) (fun _ z ↦ hw z)
  rwa [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at he

end TruthMines.OddSums
