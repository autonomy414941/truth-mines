module

public import TruthMines.Results.SwapUpper.Events

/-!
# Accounting for a one held by a probe

Call a position logically one when it is physically one or some
process is about to restore one there. Probes and restorations leave
this word unchanged. A deliberate clear can leave its target logically
one, but it can never turn a logical zero into a one.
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

def Phase.held : Phase n q l → Option (Addr n l)
  | .restore x .. => some x
  | _ => none

open Classical in
def logical (c : Config n q l) : Bank n l :=
  fun x => decide (c.mem x = true ∨ ∃ i, (c.pc i).held = some x)

theorem logically (c : Config n q l) (x : Addr n l) :
    logical c x = true ↔ c.mem x = true ∨ ∃ i, (c.pc i).held = some x := by
  simp [logical]

theorem at_worker (c : Config n q l) (i : Fin n) (x : Addr n l) :
    logical c x = true ↔ c.mem x = true ∨ (c.pc i).held = some x ∨
      ∃ j, j ≠ i ∧ (c.pc j).held = some x := by
  rw [logically]
  refine or_congr_right ?_
  constructor
  · rintro ⟨j,h⟩
    by_cases e : j = i
    · exact .inl (e ▸ h)
    exact .inr ⟨j,e,h⟩
  rintro (h|⟨j,_,h⟩)
  · exact ⟨i,h⟩
  exact ⟨j,h⟩

theorem same_at (h : Event B a c i c')
    (he : (c'.mem x = true ∨ (c'.pc i).held = some x) ↔
      (c.mem x = true ∨ (c.pc i).held = some x)) :
    logical c' x = logical c x := by
  apply Bool.eq_iff_iff.mpr
  rw [at_worker c' i,at_worker c i,← or_assoc,← or_assoc,he]
  refine or_congr_right (exists_congr fun j => and_congr_right fun hj => ?_)
  rw [h.other hj]

theorem Event.unchanged (h : Event B a c i c')
    (absent : ∀ b, c.pc i ≠ .put x b) : logical c' x = logical c x := by
  apply same_at h
  cases h with
  | zero p e =>
    rename_i y _ _
    by_cases ne : x = y
    · subst x; simp [raw,p,Phase.held,e]
    simp [raw,p,Phase.held,ne]
  | one p e =>
    rename_i y _ _
    by_cases ne : x = y
    · subst x; simp [raw,p,Phase.held,e]
    simp [raw,p,Phase.held,ne,Ne.symm ne]
  | restore p =>
    rename_i y _ _
    by_cases ne : x = y
    · subst x; simp [raw,p,Phase.held]
    simp [raw,p,Phase.held,ne,Ne.symm ne]
  | ping p | again p _ => simp [flag,p,Phase.held]
  | retry p _ =>
    rcases p with ⟨_,_,_,p⟩|⟨_,p⟩ <;> simp [flag,p,fresh,Phase.held]
  | clean p _ plan => cases plan <;> simp [flag,p,Phase.held]
  | store p =>
    rename_i y b
    have ne : x ≠ y := by rintro rfl; exact absent b p
    simp [raw,p,Phase.held,ne]
  | idle => rfl

theorem Event.before (h : Event B a c i c')
    (none : ∀ y b, c.pc i ≠ .put y b) : logical c' = logical c :=
  funext fun _ => h.unchanged (none _)

theorem store_logical {b : Bool} (p : c.pc i = .put x b) (B : Book n q l) (a : Input n q) :
    let r := raw c i x b (.tell x (jobs i) univ.toList (fun _ => false))
    logical r = logical c ∨ logical r = update (logical c) x b := by
  intro r
  have move : Event B a c i r := .store p
  have other (y) (ne : y ≠ x) : logical r y = logical c y := by
    apply move.unchanged
    simp [p,Ne.symm ne]
  by_cases e : logical r x = b
  · right
    ext y
    by_cases ne : y = x
    · simp [ne,e]
    rw [update_of_ne ne,other y ne]
  left
  ext y
  by_cases ne : y = x
  · subst y
    have pos : b ≠ true := fun ht => e ((logically r x).mpr
      (.inl (by simp [r,raw,ht])) |>.trans ht.symm)
    have yes : logical r x = true := by cases b <;> simp_all
    rw [yes]
    symm
    rw [logically] at yes ⊢
    obtain (h|⟨j,h⟩) := yes
    · simp [r,raw,pos] at h
    by_cases hj : j = i
    · simp [r,raw,hj,Phase.held] at h
    exact .inr ⟨j,by rwa [move.other hj] at h⟩
  exact other y ne

end

end TruthMines.Results.SwapUpper
