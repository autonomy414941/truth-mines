module

public import TruthMines.Results.GappedDeck.Model

/-!
# Moving the distinguished position along a card
-/

@[expose] public section

namespace TruthMines.Results.GappedDeck

noncomputable section

open Finset Polynomial

variable {i j k l m n N a b t r : ℕ} {x y : ℕ → Bool} {d : ℕ → ℝ}

lemma sum_choices {M : Type} [AddCommMonoid M] (i j : ℕ) (F : List ℕ → M) :
    ∑ u ∈ choices i (j+1), F u = ∑ a ∈ range (i-1), ∑ w ∈ choices a j, F (a::w) := by
  rw [choices,sum_image,sum_sigma]
  intro a _ b _ he
  cases a
  cases b
  simpa using he

lemma pairs {M : Type} [AddCommMonoid M] (N : ℕ) (F : ℕ → ℕ → M) :
    ∑ i ∈ range (N+1), ∑ a ∈ range (i-1), F a i =
      ∑ a ∈ range (N+1), ∑ b ∈ range (N-a-1), F a (N-b) := by
  trans ∑ i ∈ range (N+1), ∑ a ∈ range (N+1), if a+2 ≤ i then F a i else 0
  · apply sum_congr rfl
    intro i hi
    have hi := mem_range.mp hi
    rw [← sum_filter,show (range (N+1)).filter (fun a => a+2 ≤ i) = range (i-1) by
      ext a; simp; omega]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  rw [← sum_filter,show (range (N+1)).filter (fun b => a+2 ≤ N-b) = range (N-a-1) by
    ext b; simp; omega]

def link (N j t : ℕ) (x : ℕ → Bool) (F : List Bool → ℝ) (a i : ℕ) :=
  ∑ u ∈ choices a j, ∑ v ∈ choices (N-i) t,
    F (u.reverse.map x ++ x a :: x i :: v.map (fun b => x (N-b)))

lemma move (N j t : ℕ) (x : ℕ → Bool) (F : List Bool → ℝ) :
    deck N (j+1) t x F = deck N j (t+1) x F := by
  unfold deck
  refine Eq.trans ?_ ((pairs N (link N j t x F)).trans ?_)
  · apply sum_congr rfl
    intro i _
    rw [sum_choices]
    simp [link]
  apply sum_congr rfl
  intro a _
  simp_rw [sum_choices]
  rw [sum_comm (s := choices a j)]
  apply sum_congr rfl
  intro b hb
  have hb := mem_range.mp hb
  simp [link,Nat.sub_sub_self (by omega : b ≤ N)]

lemma move_all (N j t : ℕ) (x : ℕ → Bool) (F : List Bool → ℝ) :
    deck N j t x F = deck N 0 (j+t) x F := by
  induction j generalizing t with
  | zero => simp
  | succ j ih => rw [move,ih,show j+1+t=j+(t+1) by omega]

end

end TruthMines.Results.GappedDeck
