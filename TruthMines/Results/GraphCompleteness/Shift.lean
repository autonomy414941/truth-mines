module

public import TruthMines.Core.Combinatorics.GraphSpectrum.Maximum
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Large finite shift graphs

An edge shifts a strictly increasing window one step to the right.
A colouring of windows with one extra position gives a colouring by
sets of colours of all left extensions. This is the usual elementary
chromatic lower bound for shift graphs.
-/

@[expose] public noncomputable section

open scoped Classical

namespace TruthMines.Results.GraphCompleteness

abbrev Window (d n : ℕ) := {w : Fin (d+1) → Fin n // StrictMono w}

variable {d n : ℕ}

def Shift (x y : Window d n) : Prop :=
  x.val 0 < y.val 0 ∧ ∀ i : Fin d, x.val i.succ = y.val i.castSucc

def push (a : Fin n) (x : Window d n) (ha : a < x.val 0) : Window (d+1) n := by
  refine ⟨Fin.cons (α := fun _ => Fin n) a x.val, ?_⟩
  intro i j h
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact False.elim (lt_irrefl _ h)
    | succ j => exact ha.trans_le (x.property.monotone (Fin.zero_le j))
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim (not_lt.mpr (Fin.zero_le _) h)
    | succ j => exact x.property (Fin.succ_lt_succ_iff.mp h)

theorem Shift.push_left {x y : Window d n} (e : Shift x y) (a : Fin n) (ha : a < x.val 0) :
    Shift (push a x ha) (push (x.val 0) y e.1) := by
  refine ⟨ha, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact e.2 i

def tower : ℕ → ℕ → ℕ
  | 0, m => m
  | d+1, m => tower d (2^m)

theorem tower_mono (d : ℕ) : Monotone (tower d) := by
  induction d with
  | zero => exact fun _ _ h => h
  | succ d ih => exact fun _ _ h => ih (Nat.pow_le_pow_right (by decide : 0 < 2) h)

private def single (a : Fin n) : Window 0 n :=
  ⟨fun _ => a, fun i j h => False.elim (h.ne (by omega))⟩

theorem shift_bound {C : Type} [Fintype C] (c : Window d n → C)
    (hc : ∀ x y, Shift x y → c x ≠ c y) : n ≤ tower d (Fintype.card C) := by
  induction d generalizing C with
  | zero =>
    have inj : Function.Injective (fun a => c (single a)) := by
      intro a b eq
      rcases lt_trichotomy a b with h | h | h
      · exact False.elim (hc _ _ ⟨h, fun i => Fin.elim0 i⟩ eq)
      · exact h
      · exact False.elim (hc _ _ ⟨h, fun i => Fin.elim0 i⟩ eq.symm)
    simpa [tower] using Fintype.card_le_of_injective _ inj
  | succ d ih =>
    let f (x : Window d n) : Set C :=
      {z | ∃ a : Fin n, ∃ ha : a < x.val 0, z = c (push a x ha)}
    have proper (x y : Window d n) (e : Shift x y) : f x ≠ f y := by
      intro h
      have hy : c (push (x.val 0) y e.1) ∈ f y := ⟨_, e.1, rfl⟩
      rw [← h] at hy
      obtain ⟨a, ha, eq⟩ := hy
      exact hc _ _ (e.push_left a ha) eq.symm
    simpa only [Fintype.card_set, tower] using ih f proper

/-- At step k the surviving fraction of the windows in a partial
two-colouring will be at least k'/(k'+1), where k'=(k+1)(k+2). -/
def blocks (k : ℕ) : ℕ := (k+1)*(k+2)

def width (k : ℕ) : ℕ := 2 * blocks k + 1

def alphabet (k : ℕ) : ℕ := tower (width k) k + 1

abbrev Words (k : ℕ) := Window (width k) (alphabet k)

theorem equal_on_shift {C : Type} [Fintype C] {k : ℕ} (size : Fintype.card C ≤ k)
    (c : Words k → C) : ∃ x y, Shift x y ∧ c x = c y := by
  by_contra! h
  exact Nat.not_succ_le_self _ ((shift_bound c h).trans (tower_mono (width k) size))

end TruthMines.Results.GraphCompleteness
