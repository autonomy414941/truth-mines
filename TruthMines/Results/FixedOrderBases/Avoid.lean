module

public import TruthMines.Results.FixedOrderBases.Statement
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Avoiding finitely many affine constraints over the integers and rationals -/

@[expose] public section

open Finset Filter
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

/-- Each forbidden condition holds either on a whole line or at most once.
Use integral parameters, so an integer lattice suffices. -/
theorem avoid {I X : Type} [Fintype I] [Nonempty X] (bad : I → X → Prop)
    (line : X → X → ℕ → X)
    (htwo : ∀ i x y a b, a ≠ b → bad i (line x y a) → bad i (line x y b) →
      bad i x ∧ bad i y)
    (h : ∀ i, ∃ x, ¬bad i x) : ∃ x, ∀ i, ¬bad i x := by
  suffices ∀ s : Finset I, ∃ x, ∀ i ∈ s, ¬bad i x by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary X, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := h i
    have hu : ∀ᶠ n in atTop, ∀ j ∈ insert i s, ¬bad j (line x y n) := by
      apply (eventually_all_finite (insert i s).finite_toSet).mpr
      intro j hj
      by_cases he : ∃ m, bad j (line x y m)
      · obtain ⟨m, hm⟩ := he
        filter_upwards [eventually_gt_atTop m] with n hn
        intro hh
        obtain ⟨ha, hb⟩ := htwo j x y m n hn.ne hm hh
        rcases mem_insert.mp hj with rfl | hj
        · exact hy hb
        · exact hx j hj ha
      · exact Eventually.of_forall (not_exists.mp he)
    obtain ⟨n, hn⟩ := hu.exists
    exact ⟨_, hn⟩

variable {E : Type} [AddCommGroup E] [Module ℚ E]

theorem two_mem (W : Submodule ℚ E) (x y : E) {a b : ℕ} (hne : a ≠ b)
    (ha : x + (a : ℚ) • (y - x) ∈ W) (hb : x + (b : ℚ) • (y - x) ∈ W) :
    x ∈ W ∧ y ∈ W := by
  have hd := W.sub_mem ha hb
  rw [add_sub_add_left_eq_sub, ← sub_smul] at hd
  have hm := (W.smul_mem_iff (sub_ne_zero.mpr (show (a : ℚ) ≠ b by exact_mod_cast hne))).mp hd
  have hx := W.sub_mem ha (W.smul_mem (a : ℚ) hm)
  rw [add_sub_cancel_right] at hx
  exact ⟨hx, by simpa using W.add_mem hm hx⟩

theorem avoid_spaces {I : Type} [Fintype I] (V : Submodule ℚ E) (W : I → Submodule ℚ E) :
    ∃ x ∈ V, ∀ i, x ∈ W i → V ≤ W i := by
  let bad (i : I) (x : V) := x.val ∈ W i ∧ ¬V ≤ W i
  obtain ⟨x, hx⟩ := avoid bad (fun x y n => x + (n : ℚ) • (y - x))
    (fun i x y _ _ h ha hb => by
      obtain ⟨hu, hv⟩ := two_mem (W i) x.val y.val h ha.1 hb.1
      exact ⟨⟨hu, ha.2⟩, ⟨hv, ha.2⟩⟩)
    (fun i => by
      by_cases h : V ≤ W i
      · exact ⟨0, fun he => he.2 h⟩
      · obtain ⟨x, hx, hn⟩ := Set.not_subset.mp (show ¬(V : Set E) ⊆ W i from h)
        exact ⟨⟨x, hx⟩, fun he => hn he.1⟩)
  exact ⟨x, x.property, fun i hi => by_contra fun hn => hx i ⟨hi, hn⟩⟩

end TruthMines.Results.FixedOrderBases
