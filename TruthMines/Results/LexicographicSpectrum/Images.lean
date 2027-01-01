module

public import TruthMines.Results.LexicographicSpectrum.Contexts
public import TruthMines.Core.Combinatorics.GraphSpectrum.GraphPowers
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

/-!
# Images of powers of the eighteen-letter graph

Each fibre of a homomorphism is independent. Projecting onto each
coordinate bounds its size by four to the length, regardless of
the target.
-/

@[expose] public noncomputable section

open scoped Classical
open TruthMines.Core.Combinatorics.GraphSpectrum
namespace TruthMines.Results.LexicographicSpectrum

open Finset

theorem few_words {k : ℕ} (s : Finset (Fin k → Fin 18))
    (h : ∀ x ∈ s, ∀ y ∈ s, ¬ (base.power k).D.Adj x y) : #s ≤ 4 ^ k := by
  let p (i : Fin k) := s.image (fun w => w i)
  have hp (i : Fin k) : #(p i) ≤ 4 := by
    apply few_letters
    intro x hx y hy adj
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact h u hu v hv ⟨i, adj⟩
  have sub : s ⊆ Fintype.piFinset p := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun i => mem_image.mpr ⟨x, hx, rfl⟩
  refine (card_le_card sub).trans ?_
  rw [Fintype.card_piFinset]
  simpa using prod_le_prod (s := (univ : Finset (Fin k)))
    (f := fun i => #(p i)) (g := fun _ => 4) (fun i _ => hp i)

theorem many_images {k : ℕ} {Y : Type} [DecidableEq Y] (f : (Fin k → Fin 18) → Y)
    (h : ∀ x y, (base.power k).D.Adj x y → f x ≠ f y) :
    (18 / 4 : ℝ) ^ k ≤ #((univ : Finset (Fin k → Fin 18)).image f) := by
  let s := univ.image f
  have bound (y : Y) : #{x | f x = y} ≤ 4 ^ k := by
    apply few_words
    intro x hx z hz a
    exact h x z a ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
  have a : 18 ^ k ≤ #s * 4 ^ k := calc
    18 ^ k = #(univ : Finset (Fin k → Fin 18)) := by simp
    _ = ∑ y ∈ s, #{x | f x = y} := by
      exact card_eq_sum_card_fiberwise (fun x hx => mem_image.mpr ⟨x, hx, rfl⟩)
    _ ≤ ∑ _ ∈ s, 4 ^ k := sum_le_sum (fun y _ => bound y)
    _ = #s * 4 ^ k := by simp
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast a

end TruthMines.Results.LexicographicSpectrum
