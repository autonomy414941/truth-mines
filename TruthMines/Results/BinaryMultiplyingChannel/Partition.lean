module

public import TruthMines.Results.BinaryMultiplyingChannel.Selection

/-!
# Reassembling the branches

A finite family of conditional protocols may be run one after the other.
Their budgets add. Keeping both observation words and the flags allows
the two terminals to put all the recovered symbols back in order.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter
open scoped Classical

variable {Ω X Y J : Type} [Fintype Ω]

section Collect

variable {W : ℕ → Type} [∀ n, Fintype (W n)] {U V C : ℕ → Type}

/-- Parallel targets on the same pair of inputs, with a default outside
the requested set. -/
private theorem collect {a : ∀ n, W n → U n} {b : ∀ n, W n → V n}
    (d : ∀ n, C n) {c : J → ∀ n, W n → C n} {r : J → ℝ}
    (h : ∀ j, Within a b (c j) (c j) (r j)) (s : Finset J) :
    Within a b (fun n w j ↦ if j ∈ s then c j n w else d n)
      (fun n w j ↦ if j ∈ s then c j n w else d n) (∑ j ∈ s, r j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [notMem_empty, ↓reduceIte, sum_empty]
    intro t ht ε hε
    filter_upwards with n
    refine ⟨0, by simpa using mul_nonneg (Nat.cast_nonneg n) ht.le, ?_⟩
    exact (does_exact (.done (fun _ _ ↦ d n) (fun _ _ ↦ d n))
      (fun _ ↦ rfl) (fun _ ↦ rfl)).mono le_rfl hε.le
  | @insert j s hj ih =>
    rw [sum_insert hj]
    apply ((h j).parallel ih).post
      (fun _ _ z i ↦ if i = j then z.1 else z.2 i)
      (fun _ _ z i ↦ if i = j then z.1 else z.2 i)
    all_goals
      intro n w
      funext i
      by_cases hi : i = j <;> simp [hi, both]

end Collect

def piece (f : Ω → J) (j : J) (x : Ω → X) := branch (fun w ↦ f w = j) x

private def assemble [Nonempty Ω] (n : ℕ) {A : Type} (a : A × Twin J n)
    (v : J → Twin (Option Ω) n) : Twin Ω n :=
  (fun i ↦ ((v (a.2.1 i)).1 i).getD (Classical.arbitrary _),
   fun i ↦ ((v (a.2.2 i)).2 i).getD (Classical.arbitrary _))

variable [Fintype J] [Fintype X] [Fintype Y]

theorem Joint.follow [Nonempty Ω] {x : Ω → X} {y : Ω → Y} (h : Joint x y)
    (f : Ω → J) :
    Within (known f x y) (known f y x) (fun _ ↦ id) (fun _ ↦ id)
      (∑ j, portion (fun w ↦ f w = j) * cost (piece f j x) (piece f j y)) := by
  have hc := collect (fun _ ↦ (fun _ ↦ none, fun _ ↦ none))
    (fun j ↦ h.selection f (fun a ↦ a = j)) univ
  simp only [mem_univ, ↓reduceIte] at hc
  apply hc.post (fun n ↦ assemble n) (fun n ↦ assemble n)
  all_goals
    intro n w
    ext i <;> simp [assemble, known, samples, both, part, Padding.select]

theorem Joint.cost_split [Nonempty Ω] {x : Ω → X} {y : Ω → Y} (h : Joint x y)
    (f : Ω → J) {r : ℝ} (hshare : Within (samples x y) (samples y x)
      (known f x y) (known f y x) r) :
    cost x y ≤ r + ∑ j, portion (fun w ↦ f w = j) * cost (piece f j x) (piece f j y) :=
  cost_le (hshare.trans (h.follow f))

omit [Fintype Ω] [Fintype X] [Fintype Y] [Fintype J] in
theorem Joint.on_piece {x : Ω → X} {y : Ω → Y} (h : Joint x y) (f : Ω → J) (j : J) :
    Joint (piece f j x) (piece f j y) :=
  h.restrict (fun w ↦ f w = j)

end TruthMines.BMC
