module

public import TruthMines.Results.CapacityLift.Tag
public import Mathlib.Logic.Equiv.Basic

/-! At each column, add one all-apex row group and transmit its location.
A different location guarantees an apex versus clone edge. -/

@[expose] public noncomputable section

open scoped Classical
open Finset SimpleGraph
namespace TruthMines.Results.CapacityLift

variable {J V I R D : Type} {G : SimpleGraph V} {w : I → J → R → Letter V}

/-- One column carries |D| payloads and an extra apex packet. -/
def addApex (w : I → J → R → Letter V) (x : D → I) (j : J) :
    Option D → R → Letter V
  | none => fun _ => none
  | some d => w (x d) j

def send (w : I → J → R → Letter V) (x : (J → Option D) × (D → I))
    (p : J × Option D × R) :=
  addApex w x.2 p.1 (Equiv.swap none (x.1 p.1) p.2.1) p.2.2

theorem swap_ne {a b : Option D} (ne : a ≠ b) :
    ∃ d, Equiv.swap none b a = some d := by
  cases h : Equiv.swap none b a with
  | none => exact (ne ((Equiv.swap none b).injective (h.trans
      (Equiv.swap_apply_right none b).symm))).elim
  | some d => exact ⟨d,rfl⟩

theorem inserted (h : Tagged G w) :
    IsCode (M G) (send (D := D) w) := by
  rintro ⟨s,a⟩ ⟨t,b⟩ ne
  by_cases e : s = t
  · subst t
    obtain ⟨d,hd⟩ := Function.ne_iff.mp
      (show a ≠ b from fun h => ne (by rw [h]))
    obtain ⟨j,r,hj⟩ := h.code _ _ hd
    refine ⟨(j,(Equiv.swap none (s j)).symm (some d),r), ?_⟩
    simp only [send, Equiv.apply_symm_apply, addApex]
    exact hj
  obtain ⟨j,hj⟩ := Function.ne_iff.mp e
  obtain ⟨d,hd⟩ := swap_ne hj
  obtain ⟨r,hr⟩ := h.tag (b d) j
  refine ⟨(j,s j,r), ?_⟩
  simp only [send, Equiv.swap_apply_right, hd, addApex]
  exact hr

end TruthMines.Results.CapacityLift
