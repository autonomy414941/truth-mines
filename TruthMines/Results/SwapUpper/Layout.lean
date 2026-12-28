module

public import TruthMines.Results.SwapUpper.Packing
public import TruthMines.Results.SwapUpper.Model

/-!
# Data coordinates and confirmation marks

The first array holds a codeword and 6n+1 marks. A clean estimate
of the array will have at most n errors. In particular it estimates
the number of marks with additive error at most n.
-/

@[expose] public section

namespace TruthMines.Results.SwapUpper

open Finset Function
open CodedConsensus
  (Bits gap errors gap_self gap_comm gap_triangle gap_change gap_correct mem_errors)

variable {n q l : ℕ} {i j : Fin n} {v d : Fin q}

noncomputable section

abbrev Mark (n : ℕ) := Fin (6*n+1)
abbrev Addr (n l : ℕ) := Fin l ⊕ Mark n
abbrev Bank (n l : ℕ) := Bits (Addr n l)

def data (u : Bank n l) : Word l := fun x => u (.inl x)
def marks (u : Bank n l) : Bits (Mark n) := fun y => u (.inr y)
def count (u : Bank n l) := gap (marks u) (fun _ => false)

variable {u w : Bank n l} {x : Fin l} {y : Mark n}

@[simp] theorem data_bit (u : Bank n l) (x : Fin l) (b : Bool) :
    data (update u (.inl x) b) = update (data u) x b := by
  ext j
  by_cases e : j = x <;> simp [data,e]

@[simp] theorem data_mark (u : Bank n l) (y : Mark n) (b : Bool) :
    data (update u (.inr y) b) = data u := by ext; simp [data]

@[simp] theorem marks_bit (u : Bank n l) (x : Fin l) (b : Bool) :
    marks (update u (.inl x) b) = marks u := by ext; simp [marks]

@[simp] theorem marks_mark (u : Bank n l) (y : Mark n) (b : Bool) :
    marks (update u (.inr y) b) = update (marks u) y b := by
  ext j
  by_cases e : j = y <;> simp [marks,e]

@[simp] theorem count_bit (u : Bank n l) (x : Fin l) (b : Bool) :
    count (update u (.inl x) b) = count u := by simp [count]

theorem count_le (u : Bank n l) : count u ≤ 6*n+1 := by
  unfold count gap
  simpa using card_le_univ (errors (marks u) (fun _ => false))

theorem count_full (h : ∀ y, marks u y = true) : count u = 6*n+1 := by
  simp [count,gap,errors,h]

theorem count_empty (h : ∀ y, marks u y = false) : count u = 0 := by
  rw [count,funext h,gap_self]

theorem count_raise (u : Bank n l) (y : Mark n) :
    count u ≤ count (update u (.inr y) true) ∧
    count (update u (.inr y) true) ≤ count u + 1 := by
  simp only [count,marks_mark]
  refine ⟨card_le_card ?_,gap_change ..⟩
  intro z hz
  by_cases e : z = y
  · simp [e]
  simpa [e] using hz

theorem count_more (e : marks u y = false) :
    count u < count (update u (.inr y) true) := by
  simp only [count,marks_mark,gap]
  apply card_lt_card
  constructor
  · intro j hj
    by_cases h : j = y
    · simp [h]
    simpa [h] using hj
  exact fun le => (mem_errors.mp (le (show y ∈ _ from mem_errors.mpr (by simp)))) e

theorem count_drop (u : Bank n l) (y : Mark n) :
    count (update u (.inr y) false) ≤ count u ∧
    count u ≤ count (update u (.inr y) false) + 1 := by
  simp only [count,marks_mark]
  refine ⟨CodedConsensus.gap_copy _ (fun _ => false) _,?_⟩
  have h := gap_change (update (marks u) y false) (fun _ => false) y (marks u y)
  simpa using h

theorem count_less (e : marks u y = true) :
    count (update u (.inr y) false) < count u := by
  simp only [count,marks_mark]
  exact gap_correct (v := fun _ => false) (by simp [e])

theorem close_data (h : gap u w ≤ n) : gap (data u) (data w) ≤ n := by
  apply le_trans _ h
  exact card_le_card_of_injOn Sum.inl
    (fun _ hx => mem_errors.mpr ((mem_errors (u := data u) (v := data w)).mp hx))
    Sum.inl_injective.injOn

theorem close_count (h : gap u w ≤ n) : count u ≤ count w + n := by
  have low : gap (marks u) (marks w) ≤ n := by
    apply le_trans _ h
    exact card_le_card_of_injOn Sum.inr
      (fun _ hx => mem_errors.mpr ((mem_errors (u := marks u) (v := marks w)).mp hx))
      Sum.inr_injective.injOn
  have := gap_triangle (marks u) (marks w) (fun _ => false)
  unfold count
  omega

end

end TruthMines.Results.SwapUpper
