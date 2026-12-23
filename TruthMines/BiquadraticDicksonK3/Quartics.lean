module

public import TruthMines.BiquadraticDicksonK3.Sheets
public import TruthMines.BiquadraticDicksonK3.Degree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quartic equations for both ratios

Each folded parameter recovers its ratio up to at most four choices.
This provides the upper bound complementary to the explicit sheets.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K L : Type*} [Field K] [Field L]

theorem Bound.fold {i : K →+* L} {x : L} (hx : x ≠ 0) {a : K} (he : i a = folded x) :
    Bound i x 4 := by
  refine ⟨X ^ 4 - C a * X ^ 2 + 1, ?_, ?_, ?_⟩
  · intro h
    have e := congrArg (eval 0) h
    simp at e
  · compute_degree!
  · rw [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_pow, eval₂_C, eval₂_X, eval₂_one,
      he, folded]
    field_simp
    ring

namespace Base

variable (K : Type*) [Field K] [CharZero K]

theorem folding_bound :
    0 < fieldDegree (folding K).hom ∧ fieldDegree (folding K).hom ≤ 4 * 4 := by
  let h := independent (K := K)
  apply fieldDegree_bound _ (first : Base K) (second : Base K)
  · apply Bound.fold h.ne_zero (a := (second : Base K) - 2)
    rw [map_sub, map_ofNat, PairMap.second, folded_add_two h.ne_zero, add_sub_cancel_right]
  · intro S hs _
    have hy : folded (second : Base K) ∈ S := by
      rw [← (folding K).first]
      exact hs _
    exact Bound.fold h.swap.ne_zero (a := ⟨_, hy⟩) rfl
  · intro S hs hx hy
    apply Base.generators (closed_mem S) _ hx hy
    intro k
    rw [← (folding K).constants k]
    exact hs _

theorem folding_degree : fieldDegree (folding K).hom = 16 := by
  obtain ⟨hp, hb⟩ := folding_bound K
  apply Nat.le_antisymm hb
  have h := card_le_fieldDegree (folding K).hom hp
    (fun c : Choice × Choice => (sheets K c.1 c.2).hom)
    (sheets_fixed K) (sheets_injective K)
  simpa [Choice, Nat.card_prod, Nat.card_eq_fintype_card] using h

end Base


end TruthMines.BiquadraticDicksonK3
