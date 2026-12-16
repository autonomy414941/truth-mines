import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Elementary zero probabilities on finite spaces. -/

namespace TruthMines.ExponentialRank
open Finset
open scoped Classical
noncomputable section

variable {X Y Z : Type} [Fintype X] [Fintype Y]

def chance (p : X → Prop) : ℝ :=
  (∑ x, if p x then (1 : ℝ) else 0) / Fintype.card X

theorem chance_eq (p : X → Prop) :
    chance p = (Fintype.card {x // p x} : ℝ) / Fintype.card X := by
  rw [chance, sum_boole, Fintype.card_subtype]

theorem chance_pos [Nonempty X] {p : X → Prop} (hp : ∃ x, p x) : 0 < chance p := by
  rw [chance_eq]
  have : Nonempty {x // p x} := Set.nonempty_coe_sort.mpr hp
  exact div_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Fintype.card_pos)

theorem chance_mono {p p' : X → Prop} (h : ∀ x, p x → p' x) : chance p ≤ chance p' := by
  unfold chance
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  by_cases hx : p x
  · simp [hx, h x hx]
  · simp [hx]; split <;> simp

theorem chance_equiv (e : X ≃ Y) (p : Y → Prop) :
    chance (p ∘ e) = chance p := by
  rw [chance, chance, Fintype.card_congr e, ← e.sum_comp]
  rfl

theorem chance_product (W : Type) [Fintype W] [DecidableEq W] (p : X → Prop) :
    chance (fun x : W → X => ∀ w, p (x w)) = chance p ^ Fintype.card W := by
  unfold chance
  rw [div_pow, Fintype.card_fun, Nat.cast_pow]
  congr 1
  rw [← card_univ (α := W), ← prod_const,
    Fintype.prod_sum (κ := fun _ : W => X) (fun _ x => if p x then (1 : ℝ) else 0)]
  apply sum_congr rfl
  intro x _
  by_cases hx : ∀ w, p (x w)
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

end
end TruthMines.ExponentialRank
