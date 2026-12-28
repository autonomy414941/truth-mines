module

public import TruthMines.Results.SwapUpper.Layout

/-!
# A protocol without reads

A probe swaps in zero, then restores one if it found a one. Every
probe and deliberate change is followed by notifications to the
other processes. The per-process flag is tested and cleared by a
single swap. A clean collection leads to a plan for one change
or a return. A dirty collection is discarded.
-/

@[expose] public section

namespace TruthMines.Results.SwapUpper

open Finset Function
open CodedConsensus
  (Bits gap errors gap_self gap_comm gap_triangle gap_change gap_correct mem_errors)

variable {n q l : ℕ} {i j : Fin n} {v d : Fin q}

noncomputable section

inductive Phase (n q l : ℕ)
  | scan (todo : List (Addr n l)) (buf : Bank n l)
  | restore (x : Addr n l) (todo : List (Addr n l)) (buf : Bank n l)
  | tell (x : Addr n l) (jobs : List (Fin n)) (todo : List (Addr n l)) (buf : Bank n l)
  | put (x : Addr n l) (b : Bool)
  | done (v : Fin q)

abbrev Config (n q l : ℕ) := State n (Addr n l) (Phase n q l)

def fresh (n q l : ℕ) : Phase n q l := .scan univ.toList (fun _ => false)

def jobs (i : Fin n) : List (Fin n) := (univ.erase i).toList

@[simp] theorem mem_jobs : j ∈ jobs i ↔ j ≠ i := by simp [jobs]

namespace Book

variable (B : Book n q l)

def decode (d : Fin q) (u : Bank n l) : Fin q :=
  if h : ∃ v, gap (data u) (B.word v) ≤ 3*n then h.choose else d

theorem decoded (d : Fin q) {u : Bank n l}
    (h : gap (data u) (B.word v) ≤ 3*n) : B.decode d u = v := by
  have ex : ∃ w, gap (data u) (B.word w) ≤ 3*n := ⟨v,h⟩
  rw [decode,dite_eq_left ex]
  by_contra ne
  have := B.far _ _ ne
  have bound := gap_triangle (B.word ex.choose) (data u) (B.word v)
  rw [gap_comm (B.word ex.choose) (data u)] at bound
  have := ex.choose_spec
  omega

def Promote (d : Fin q) (u : Bank n l) : Prop :=
  3*n < count u ∨ data u = B.word d

open Classical in
def plan (d : Fin q) (u : Bank n l) : Phase n q l :=
  if B.Promote d u then
    if e : ∃ y, marks u y = false then .put (.inr e.choose) true
    else .done (B.decode d u)
  else
    if e : ∃ y, marks u y = true then .put (.inr e.choose) false
    else if e : ∃ x, data u x ≠ B.word d x then .put (.inl e.choose) (B.word d e.choose)
    else .done d

inductive Plan (d : Fin q) (u : Bank n l) : Phase n q l → Prop
  | more (h : B.Promote d u) {y} (e : marks u y = false) : Plan d u (.put (.inr y) true)
  | endRun (h : count u = 6*n+1) : Plan d u (.done (B.decode d u))
  | less (h : ¬ B.Promote d u) {y} (e : marks u y = true) : Plan d u (.put (.inr y) false)
  | change (h : ¬ B.Promote d u) (c : count u = 0) {x} (e : data u x ≠ B.word d x) :
      Plan d u (.put (.inl x) (B.word d x))

theorem plan_spec (d : Fin q) (u : Bank n l) : B.Plan d u (B.plan d u) := by
  unfold plan
  split
  next h =>
    split
    next e => exact .more h e.choose_spec
    next e => exact .endRun (count_full fun y =>
      Bool.eq_true_of_not_eq_false (fun g => e ⟨y,g⟩))
  next h =>
    split
    next e => exact .less h e.choose_spec
    next e =>
      split
      next ne => exact .change h (count_empty (fun y =>
        Bool.eq_false_of_not_eq_true (fun g => e ⟨y,g⟩))) ne.choose_spec
      next ne => exact (h (.inr (funext fun x => not_not.mp fun g => ne ⟨x,g⟩))).elim

def machine : Protocol n q (Addr n l) (Phase n q l) where
  start := fresh n q l
  next i d s :=
    match s with
    | .scan (x :: xs) u => .swap x false fun b =>
      if b then .restore x xs (update u x true) else .tell x (jobs i) xs (update u x false)
    | .scan [] u => .signal i false fun b => if b then fresh n q l else B.plan d u
    | .restore x xs u => .swap x true fun _ => .tell x (jobs i) xs u
    | .tell x (j :: js) xs u => .signal j true fun _ => .tell x js xs u
    | .tell _ [] xs u => .signal i false fun b => if b then fresh n q l else .scan xs u
    | .put x b => .swap x b fun _ => .tell x (jobs i) univ.toList (fun _ => false)
    | .done v => .done v

end Book

end

end TruthMines.Results.SwapUpper
