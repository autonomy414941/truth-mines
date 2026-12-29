module

public import TruthMines.Core.Combinatorics.FiniteRelationCounting
public import TruthMines.Results.SetRendezvous.Capacity

/-!
# Three layers of pair capacity

If a fiber of size `s` cannot grow by `i` in `iL` letters for any
`i = 1, 2, 3, 4`, at most three further inputs can share any other
destination. Each unit has its own pair-distance constraint. Reserve
`n` letters for initial steering and `h` letters for a common continuation.
-/

@[expose] public section

open TruthMines.Core.Automata Finset
open scoped Classical

open TruthMines.Core.Combinatorics.FiniteRelationCounting

namespace TruthMines.Results.SetRendezvous.Column

variable {Q α : Type*} [Fintype Q] {A : Automaton Q α}

/-- Time budget per additional input in a growing fiber. -/
def price (n s : ℕ) := (49*(n*n) + 100*(n*s)) / 300 + 11*n

/-- The final horizon for the bound on mass in a single fiber. -/
def early (n : ℕ) := n*n / 125

def horizon (n : ℕ) := early n + 10*n

def time (n s h i : ℕ) := i * price n s - (n+h)

lemma ample (s : ℕ) {n h : ℕ} (hn : 300 ≤ n) (hh : h ≤ horizon n) :
    n+h ≤ price n s ∧ n*(n-1) ≤ 2*time n s h 4 := by
  have he := Nat.mul_le_mul_right n hn
  have hl := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  unfold time
  unfold horizon early at hh
  unfold price
  omega

noncomputable def layer (A : Automaton Q α) (s h i : ℕ) (x y : Q) : ℕ :=
  if Slow A (time (Fintype.card Q) s h i) x y then 1 else 0

noncomputable def upper (A : Automaton Q α) (s h : ℕ) (x y : Q) : ℕ :=
  layer A s h 2 x y + layer A s h 3 x y

noncomputable def room (A : Automaton Q α) (s h : ℕ) (x y : Q) : ℕ :=
  layer A s h 1 x y + upper A s h x y

lemma layer_le (A : Automaton Q α) (s h i : ℕ) (x y : Q) :
    layer A s h i x y ≤ 1 := by unfold layer; split <;> omega

lemma upper_le (A : Automaton Q α) (s h : ℕ) (x y : Q) :
    upper A s h x y ≤ 2 := Nat.add_le_add (layer_le ..) (layer_le ..)

lemma room_le (A : Automaton Q α) (s h : ℕ) (x y : Q) :
    room A s h x y ≤ 3 := Nat.add_le_add (layer_le ..) (upper_le ..)

lemma room_symm (A : Automaton Q α) (s h : ℕ) (x y : Q) :
    room A s h x y = room A s h y x := by
  have hs (t : ℕ) : Slow A t x y ↔ Slow A t y x := by
    unfold Slow
    rw [ne_comm]
    exact and_congr_right fun _ => not_congr ⟨A.areMergedWithin_symm, A.areMergedWithin_symm⟩
  simp only [room, upper, layer, hs]

variable [DecidableEq Q]

private lemma layer_sum (hsync : A.IsSynchronizing) (s h i : ℕ) :
    ∑ y, ∑ x, layer A s h i x y ≤
      Fintype.card Q * Fintype.card Q - 2*time (Fintype.card Q) s h i := by
  rw [sum_comm]
  have hh := slow_bound hsync (time (Fintype.card Q) s h i)
  rw [count_rows] at hh
  simp only [bipartiteAbove, card_filter] at hh
  exact hh.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)

/-- The extra charge for the starting fiber pays for twice its size
in the deficit estimate. If the third layer has disappeared, the first
two suffice. With only one layer left, the mass condition is impossible. -/
lemma initial_room (hsync : A.IsSynchronizing) (hn : 300 ≤ Fintype.card Q)
    {s : ℕ} (hs : 3*s ≤ 2*Fintype.card Q)
    (hlo : Fintype.card Q * Fintype.card Q ≤
      (∑ y, ∑ x, room A s 0 x y) + Fintype.card Q*s) :
    1000 * ((∑ y, ∑ x, room A s 0 x y) + 2*(Fintype.card Q*s)) ≤
      1041 * (Fintype.card Q * Fintype.card Q) := by
  have h₁ := layer_sum hsync s 0 1
  have h₂ := layer_sum hsync s 0 2
  have h₃ := layer_sum hsync s 0 3
  have he := Nat.mul_le_mul_right (Fintype.card Q) hn
  have hh := Nat.mul_le_mul_left (Fintype.card Q) hs
  rw [mul_left_comm, mul_left_comm (Fintype.card Q) 2] at hh
  simp only [room, upper, sum_add_distrib] at hlo ⊢
  unfold time price at h₁ h₂ h₃
  omega

omit [DecidableEq Q] in
private lemma small_column [Nonempty Q] {f : Q → Q → ℕ} {c : ℕ}
    (hs : 1000 * (∑ y, ∑ x, f x y) ≤ c * (Fintype.card Q * Fintype.card Q)) :
    ∃ y, 1000 * (∑ x, f x y) ≤ c * Fintype.card Q := by
  have hh : ∑ y, 1000 * (∑ x, f x y) ≤ ∑ _y : Q, c * Fintype.card Q := by
    rw [← mul_sum, sum_const, card_univ, smul_eq_mul, mul_left_comm]
    exact hs
  obtain ⟨y, _, hy⟩ := exists_le_of_sum_le univ_nonempty hh
  exact ⟨y, hy⟩

/-- Two steering targets, one chosen for the upper layers and one for
the sum of all three layers. -/
lemma targets [Nonempty Q] (s : ℕ) (hsync : A.IsSynchronizing) (hn : 300 ≤ Fintype.card Q)
    (h : ℕ) (hh : h ≤ horizon (Fintype.card Q)) :
    (∃ y, 1000 * (∑ x, upper A s h x y) ≤ 400 * Fintype.card Q) ∧
    (∃ y, 1000 * (∑ x, room A s h x y) ≤ 1090 * Fintype.card Q) := by
  have h₁ := layer_sum hsync s h 1
  have h₂ := layer_sum hsync s h 2
  have h₃ := layer_sum hsync s h 3
  have he := Nat.mul_le_mul_right (Fintype.card Q) hn
  unfold horizon early at hh
  unfold time price at h₁ h₂ h₃
  constructor <;> apply small_column <;> simp only [room, upper, sum_add_distrib] <;> omega

end TruthMines.Results.SetRendezvous.Column
