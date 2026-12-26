module

public import TruthMines.Results.ReadNext.Flags
public import TruthMines.Results.ReadNext.Signals

/-!
# The published inputs and the choices recorded by the flags
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ReadNext

open scoped Classical
open Finset Function

open Interference

abbrev Memory (P A D : Type) (g : ℕ) := Place (Fin g) A P → Word D
abbrev Snapshot (P A D : Type) (g d : ℕ) :=
  State P D (Phase P D g d) (Memory P A D g)

variable {P A D : Type} {E : A → A → Prop} {g d : ℕ}
  {F : Assignment P g d} {C : Ring E d}
  {u : P → D} {m m' : Memory P A D g}
  {y z : Bell P g d} {i j : P} {a : Seat g d} {s : Phase P D g d}

def Sent (u : P → D) (m : Memory P A D g) (i : P) :=
  m (.inr i) = some (some (u i))

def Local (F : Assignment P g d) (u : P → D) (m : Memory P A D g)
    (y : Bell P g d) (i : P) : Phase P D g d → Prop
  | .publish v => v = u i ∧ m (.inr i) = none
  | .ring a _ => F a = i ∧ Sent u m i ∧ y a = none
  | .fetch j _ => Selected F y i j ∧ Sent u m j
  | .result v => ∃ j, Selected F y i j ∧ Sent u m j ∧ u j = v

structure Valid (C : Ring E d) (F : Assignment P g d) (x : Snapshot P A D g d)
    (y : Bell P g d) : Prop where
  local_ok : ∀ i, Local F x.input x.mem y i (x.pc i)
  flag : ∀ a, (x.mem (address P C a)).isSome = (y a).isSome
  posted : ∀ a, y a ≠ none → Sent x.input x.mem (F a)
  first : ∀ q, Leader F y q

theorem Local.published (h : Local F u m y j s)
    (ext : ∀ p, Sent u m p → Sent u m' p) (own : m' (.inr j) = m (.inr j)) : Local F u m' y j s := by
  cases s with
  | publish _ => exact ⟨h.1,own.trans h.2⟩
  | ring a v => exact ⟨h.1,ext _ h.2.1,h.2.2⟩
  | fetch p v => exact ⟨h.1,ext _ h.2⟩
  | result v =>
    obtain ⟨p,hp,pub,e⟩ := h
    exact ⟨p,hp,ext _ pub,e⟩

theorem Local.signaled (h : Local F u m y j s) (ne : j ≠ F a) (e : y a = none) :
    Local F u m (sound F y a) j s := by
  cases s with
  | publish _ => exact h
  | ring b v =>
    have diff : b ≠ a := by rintro rfl; exact ne h.1.symm
    exact ⟨h.1,h.2.1,by rw [sound,update_of_ne diff,h.2.2]⟩
  | fetch p v => exact ⟨h.1.later e,h.2⟩
  | result v =>
    obtain ⟨p,hp,pub,hv⟩ := h
    exact ⟨p,hp.later e,pub,hv⟩

def replace [DecidableEq P] (x : Snapshot P A D g d) (i : P)
    (m : Memory P A D g) (s : Phase P D g d) : Snapshot P A D g d :=
  ⟨x.input,m,update x.pc i s,x.time+1⟩

variable [DecidableEq P] {x : Snapshot P A D g d}

theorem Valid.replace (h : Valid C F x y) (hi : Local F x.input x.mem y i s) :
    Valid C F (TruthMines.Results.ReadNext.replace x i x.mem s) y := by
  refine ⟨?_,h.flag,h.posted,h.first⟩
  intro j
  change Local F _ _ _ _ (update x.pc i s j)
  by_cases ne : j = i
  · subst j; rw [update_self]; exact hi
  rw [update_of_ne ne]
  exact h.local_ok j

end TruthMines.Results.ReadNext
