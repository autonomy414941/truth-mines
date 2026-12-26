module

public import TruthMines.Results.LogBipartisation.Examples

/-!
# A four-coloring of the example

Use colors 2 and 3 along the punctured bottom cycle and give the
remaining bottom vertex color 1. Its two neighbors of color 1 in the
checkerboard above can both switch to 2.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

namespace Rings

open SimpleGraph

private def paint (v : Site) : ℕ :=
  if v.1 = 0 then
    if v.2 = 0 then 1 else 2 + v.2%2
  else if v.1 = 1 ∧ (v.2 = 0 ∨ v.2 = 2) then 2
  else (plain v).val

private lemma paint_lt (v : Site) : paint v < 4 := by
  unfold paint
  split_ifs <;> omega

private lemma recover {v : Site} (h : 0 < v.1) :
    (if paint v = 2 then 1 else paint v) = (plain v).val := by
  simp only [paint, ite_eq_right (Nat.ne_of_gt h)]
  split
  next h₀ =>
    simp only [plain, shade, h₀.1, ite_false]
    rcases h₀.2 with he | he <;> rw [he] <;> decide
  next => split <;> omega

private lemma first_row {m : ℕ} (ho : m%2 = 1)
    {i q : ℕ} (hi : i ≤ 2*m) (hq : q = 0 ∨ (q = 2 ∧ i < 2*m)) :
    paint (site m 0 i) ≠ paint (site m 1 (3*i+q)) := by
  have hw : width m 1 = 3*m := width_succ m 0 |>.trans (by rw [width_zero])
  intro hh
  simp only [paint, site, width_zero, hw, plain, shade, ite_true, ite_false,
    zero_add, true_and, Nat.one_ne_zero, false_and] at hh
  split_ifs at hh <;> omega

private lemma paint_valid {m : ℕ} (hm : 3 ≤ m) (ho : m%2 = 1)
    {u v : Site} (e : Step m u v) : paint u ≠ paint v := by
  by_cases hu : 0 < u.1
  · intro he
    have := step_order e
    apply plain_valid e hu
    apply Fin.ext
    rw [← recover hu, ← recover (v := v) (by omega), he]
  have h : u.1 = 0 := by omega
  cases e with
  | along j i _ hi =>
    rw [row] at h
    subst j
    rw [width_zero] at hi
    intro hh
    simp only [paint, site, width_zero, ite_true, true_and] at hh
    split_ifs at hh <;> omega
  | up j i _ hi =>
    rw [row] at h
    subst j
    rw [width_zero] at hi
    exact first_row ho (q := 0) hi (Or.inl rfl)
  | across j i _ hi =>
    rw [row] at h
    subst j
    rw [width_zero] at hi
    exact first_row ho hi.le (Or.inr ⟨rfl, hi⟩)
  | cap => exact (Nat.ne_of_gt (Nat.pow_pos (by decide)) h).elim

theorem example_four : exampleGraph.Colorable 4 := by
  refine ⟨Coloring.mk (fun v => ⟨paint v.2, paint_lt _⟩) ?_⟩
  rintro ⟨k,u⟩ ⟨l,v⟩ e
  have hm : 3 ≤ size k := by have := size_lower k; omega
  rcases (adj_iff.mp e).2.2 with h | h
  · exact fun he => paint_valid hm (odd_size k) h (congrArg Fin.val he)
  · exact fun he => paint_valid hm (odd_size k) h (congrArg Fin.val he.symm)

end Rings
end TruthMines.Results.LogBipartisation
