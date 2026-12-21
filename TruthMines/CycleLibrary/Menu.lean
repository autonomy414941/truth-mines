module

public import TruthMines.CycleLibrary.Parity

/-!
# Three inequivalent menus of perfect matchings
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

def row (a b c d e f : Ix) : Ix → Ix
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

/-- All menus contain the edges of a common hexagon. -/
def mate (c : Hue) : Hue → Ix → Ix
  | 0 => row 1 0 3 2 5 4
  | 1 => row 5 2 1 4 3 0
  | _ => match c with
    | 0 => row 3 4 5 0 1 2
    | 1 => row 1 0 4 5 2 3
    | _ => row 1 0 5 4 3 2

theorem flip_twice : ∀ c d i, mate c d (mate c d i) = i := by decide
theorem different : ∀ c d i, mate c d i ≠ i := by decide

theorem hit : ∀ c d e, (∀ i, mate c d i = mate c e i) → d = e := by decide

theorem around {A : Type} (f : Ix → A) (c : Hue)
    (h : ∀ d i, f (mate c d i) = f i) (i : Ix) : f i = f 0 := by
  have a : f 1 = f 0 := h 0 0
  have b : f 2 = f 0 := (h 1 1).trans a
  have u : f 3 = f 0 := (h 0 2).trans b
  have v : f 4 = f 0 := (h 1 3).trans u
  have w : f 5 = f 0 := h 1 0
  have t : ∀ j : Ix, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  rcases t i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | assumption

def Repeat (c : Hue) (i : Ix) := ∃ d e, d ≠ e ∧ mate c d i = mate c e i
instance (c : Hue) (i : Ix) : Decidable (Repeat c i) := by unfold Repeat; infer_instance

def repeated (c : Hue) := univ.filter (Repeat c)

theorem sizes : ∀ c, (repeated c).card = 2 * c.val := by decide

theorem menu_rigid (c v : Hue) (f : Ix ≃ Ix)
    (h : ∀ d, ∃ e, ∀ i, f (mate c e i) = mate v d (f i)) : c = v := by
  choose e he using h
  have inj : Injective e := by
    intro a b eq
    apply hit v
    intro i
    obtain ⟨j,rfl⟩ := f.surjective i
    rw [← he,← he,eq]
  have rep (i : Ix) : Repeat c i ↔ Repeat v (f i) := by
    constructor
    · rintro ⟨d,k,ne,t⟩
      obtain ⟨a,rfl⟩ := Finite.surjective_of_injective inj d
      obtain ⟨b,rfl⟩ := Finite.surjective_of_injective inj k
      exact ⟨a,b,ne_of_apply_ne _ ne,by rw [← he,← he,t]⟩
    · rintro ⟨d,k,ne,t⟩
      exact ⟨e d,e k,fun a => ne (inj a),
        f.injective (by rw [he,he,t])⟩
  have im : (repeated c).image f = repeated v := by
    ext i
    obtain ⟨j,rfl⟩ := f.surjective i
    simp [repeated,mem_image,rep]
  have hc := congrArg Finset.card im
  rw [card_image_of_injective _ f.injective,sizes,sizes] at hc
  exact Fin.ext (by omega)

end TruthMines.CycleLibrary
