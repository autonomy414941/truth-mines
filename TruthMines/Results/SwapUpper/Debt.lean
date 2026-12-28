module

public import TruthMines.Results.SwapUpper.Shadow

/-!
# Unfinished notifications

A discrepancy in a clean partial scan is covered by one process
owing the reader a notification about that address. This includes
a zero read while another process has the missing one in hand.
-/

@[expose] public section

namespace TruthMines.Results.SwapUpper

open Finset Function
open CodedConsensus
  (Bits gap errors gap_self gap_comm gap_triangle gap_change gap_correct mem_errors)

variable {n q l : ℕ} {i j : Fin n} {v d : Fin q}

noncomputable section

variable {B : Book n q l} {a : Input n q} {c c' : Config n q l}
  {u w : Bank n l} {x y : Addr n l} {s : Phase n q l}

def Phase.owes (j : Fin n) : Phase n q l → Option (Addr n l)
  | .restore x .. => some x
  | .tell x js .. => if j ∈ js then some x else none
  | _ => none

def Covered (c : Config n q l) (j : Fin n) (x : Addr n l) :=
  ∃ i, i ≠ j ∧ (c.pc i).owes j = some x

theorem Event.debt (h : Event B a c i c') (ne : j ≠ i) (clear : c'.flags j = false)
    (debt : (c.pc i).owes j = some x) : (c'.pc i).owes j = some x := by
  cases h with
  | zero p _ | one p _ | again p _ | clean p _ _ | store p | idle p =>
    simp [p,Phase.owes] at debt
  | retry p _ =>
    rcases p with ⟨_,_,_,p⟩|⟨_,p⟩ <;> simp [p,Phase.owes] at debt
  | restore p => simpa [raw,p,Phase.owes,ne] using debt
  | ping p =>
    rename_i y r js _ _
    have diff : j ≠ r := by rintro rfl; simp [flag] at clear
    simpa [flag,p,Phase.owes,diff] using debt

theorem Covered.step (hc : Covered c j x) (h : Event B a c i c')
    (clear : c'.flags j = false) : Covered c' j x := by
  obtain ⟨r,ne,e⟩ := hc
  refine ⟨r,ne,?_⟩
  by_cases eq : r = i
  · subst r; exact h.debt ne.symm clear e
  rw [h.other eq,e]

theorem Event.covers_change (h : Event B a c i c') (ne : i ≠ j)
    (e : logical c' x ≠ logical c x) : Covered c' j x := by
  have post : ∃ b, c.pc i = .put x b := by
    by_contra no
    exact e (h.unchanged fun b p => no ⟨b,p⟩)
  obtain ⟨b,p⟩ := post
  refine ⟨i,ne,?_⟩
  cases h with
  | zero g _ | one g _ | restore g | ping g | again g _ | clean g _ _ | idle g =>
    simp [p] at g
  | retry g _ => simp [p] at g
  | store g =>
    rw [p] at g
    cases g
    simp [raw,Phase.owes,Ne.symm ne]

theorem covered_missing (e : c.mem x = false) (ne : logical c x ≠ false)
    (empty : (c.pc i).held = none) : Covered c i x := by
  have ht := (logically c x).mp (Bool.eq_true_of_not_eq_false ne)
  rcases ht with eq | ⟨j,hj⟩
  · simp [eq] at e
  have diff : j ≠ i := by rintro rfl; rw [empty] at hj; contradiction
  refine ⟨j,diff,?_⟩
  cases g : c.pc j <;> simp [g,Phase.held,Phase.owes] at hj ⊢
  exact hj

theorem covered_bound (all : ∀ x, u x ≠ logical c x → Covered c i x) :
    gap u (logical c) ≤ n := by
  let who (x : Addr n l) (h : x ∈ errors u (logical c)) :=
    (all x (mem_errors.mp h)).choose
  have key (x) (hx : x ∈ errors u (logical c)) :
      (c.pc (who x hx)).owes i = some x := (all x (mem_errors.mp hx)).choose_spec.2
  let pick (x : Addr n l) := if h : x ∈ errors u (logical c) then who x h else i
  have inj : Set.InjOn pick (errors u (logical c)) := by
    intro x hx y hy eq
    change x ∈ errors u (logical c) at hx
    change y ∈ errors u (logical c) at hy
    have e : who x hx = who y hy := by
      unfold pick at eq
      rw [dite_eq_left hx,dite_eq_left hy] at eq
      exact eq
    have f := key x hx
    rw [e,key y hy] at f
    exact (Option.some.inj f).symm
  have le := card_le_card_of_injOn (t := univ) pick (fun _ _ => mem_univ _) inj
  simpa [gap] using le

end

end TruthMines.Results.SwapUpper
