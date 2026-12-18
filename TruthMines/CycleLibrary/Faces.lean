module

public import TruthMines.CycleLibrary.Menu

/-!
# Blocks and their refinements on the projective plane
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

abbrev Patch := Option Pt

def block (r : Patch) (x : Pt) : Set Pt :=
  match r with
  | none => {x}
  | some l => if On l x then {y | On l y} else {x}

def turn (r : Patch) (c d : Hue) (x : Pt) : Pt :=
  match r with
  | none => x
  | some l =>
    if h : On l x then pt l (mate c d h.choose) else x

def face (r : Patch) (c d : Hue) (x : Pt) : Set Pt := {x,turn r c d x}

variable {r s : Patch} {x y a b : Pt} {c d : Hue}

@[simp] theorem turn_pt (a : Pt) (c d : Hue) (i : Ix) :
    turn (some a) c d (pt a i) = pt a (mate c d i) := by
  have h : On a (pt a i) := ⟨i,rfl⟩
  have eq : h.choose = i := pt_inj a h.choose_spec
  simp only [turn,dite_eq_left h,eq]

theorem turn_back (r : Patch) (c d : Hue) : Involutive (turn r c d) := by
  intro x
  cases r with
  | none => rfl
  | some a =>
    by_cases h : On a x
    · obtain ⟨i,rfl⟩ := h; simp [flip_twice]
    · simp [turn,h]

@[simp] theorem face_turn (r : Patch) (c d : Hue) (x : Pt) :
    face r c d (turn r c d x) = face r c d x := by
  simp only [face,turn_back r c d x,Set.pair_comm (turn r c d x) x]

theorem face_eq (r : Patch) (c d : Hue) (x y : Pt) :
    face r c d x = face r c d y ↔ x = y ∨ turn r c d x = y := by
  constructor
  · intro h
    have e : y ∈ face r c d x := h.symm ▸ (show y ∈ face r c d y from .inl rfl)
    exact (show y = x ∨ y = turn r c d x from e).imp Eq.symm Eq.symm
  · rintro (rfl | rfl) <;> simp

@[simp] theorem block_pt (a : Pt) (i : Ix) :
    block (some a) (pt a i) = {y | On a y} := ite_eq_left ⟨i,rfl⟩

theorem in_block (h : block r x = block r y) (ne : x ≠ y) :
    ∃ a, r = some a ∧ On a x ∧ On a y := by
  cases r with
  | none => simp [block,ne] at h
  | some a =>
    have hx : x ∈ block (some a) y := by rw [← h]; simp [block]; split <;> simp_all
    have hy : y ∈ block (some a) x := by rw [h]; simp [block]; split <;> simp_all
    exact ⟨a,rfl,by by_contra v; simp [block,v,Ne.symm ne] at hy,
      by by_contra v; simp [block,v,ne] at hx⟩

theorem coarse (h : face r c d x = face r c d y) : block r x = block r y := by
  rcases (face_eq ..).mp h with rfl | rfl
  · rfl
  cases r with
  | none => rfl
  | some a =>
    by_cases h : On a x
    · obtain ⟨i,rfl⟩ := h; simp
    · simp [turn,h]

theorem same_patch (hb : block r x = block r y) (hf : face s c d x = face s c d y)
    (ne : x ≠ y) : r = s := by
  obtain ⟨a,rfl,u,v⟩ := in_block hb ne
  obtain ⟨b,rfl,w,z⟩ := in_block (coarse hf) ne
  exact congrArg some (line_eq ne u v w z)

theorem separate (r : Patch) (c : Hue) (ne : x ≠ y) :
    ∃ d, face r c d x ≠ face r c d y := by
  by_contra! h
  obtain ⟨a,rfl,⟨i,rfl⟩,_⟩ := in_block (coarse (h 0)) ne
  have he (d : Hue) := ((face_eq ..).mp (h d)).resolve_left ne
  have ht := (he 0).trans (he 1).symm
  rw [turn_pt,turn_pt] at ht
  exact (by decide : ∀ c i, mate c 0 i ≠ mate c 1 i) c i (pt_inj a ht)

end TruthMines.CycleLibrary
