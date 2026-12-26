module

public import TruthMines.Results.CycleLibrary.Faces

/-!
# Odd fibers force a surjection onto the target line
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

def delta (y x : Pt) : F := if x = y then 1 else 0
def weight (f : Ix → Pt) (y : Pt) : F := ∑ i, delta y (f i)

def Reads (f : Ix → Pt) (s : Hue) (r : Patch) (c : Hue) :=
  ∀ d : Hue, ∃ e : Hue, ∀ i, face r c d (f (mate s e i)) = face r c d (f i)

variable {f : Ix → Pt} {s c d : Hue} {r : Patch} {a y : Pt}

theorem Reads.zero (h : Reads f s r c) (d : Hue) (u : Pt → F)
    (hu : ∀ x, u (turn r c d x) = u x) : ∑ i, u (f i) = 0 := by
  obtain ⟨e,he⟩ := h d
  refine parity_pair _ (mate s e) (flip_twice s e) (different s e) ?_
  intro i
  have E := (face_eq ..).mp (he i).symm
  rcases E with a | a
  · rw [←a]
  · rw [←a]; exact hu _

theorem Reads.fixed (h : Reads f s r c) (hy : turn r c d y = y) : weight f y = 0 := by
  apply h.zero d
  intro x
  have hx : turn r c d x = y ↔ x = y := by
    conv => lhs; rhs; rw [← hy]
    exact (turn_back r c d).injective.eq_iff
  simp [delta,hx]

theorem Reads.symm (h : Reads f s r c) (d : Hue) (y : Pt) :
    weight f (turn r c d y) = weight f y := by
  have hz : (∑ i, (delta (turn r c d y) (f i) + delta y (f i))) = 0 := by
    apply h.zero d (fun x => delta (turn r c d y) x + delta y x)
    intro x
    have e : turn r c d x = y ↔ x = turn r c d y := by
      rw [← (turn_back r c d).injective.eq_iff (a := x) (b := turn r c d y), turn_back r c d y]
    simp only [delta,(turn_back r c d).injective.eq_iff,e,add_comm]
  rw [sum_add_distrib] at hz
  exact add_right_cancel (hz.trans (zero_twice (weight f y)).symm)

theorem weight_mem (hn : weight f y ≠ 0) : ∃ i, f i = y := by
  by_contra! h
  exact hn (by simp [weight,delta,h])

theorem Reads.line (h : Reads f s r c) (hn : weight f y ≠ 0) :
    ∃ a : Pt, r = some a ∧ ∀ j, weight f (pt a j) ≠ 0 := by
  cases r with
  | none => exact (hn (h.fixed (d := 0) rfl)).elim
  | some a =>
    have onL : On a y := by
      by_contra v
      exact hn (h.fixed (d := 0) (by simp [turn,v]))
    obtain ⟨i,rfl⟩ := onL
    have e : ∀ d j, weight f (pt a (mate c d j)) = weight f (pt a j) :=
      fun d j => by rw [← turn_pt,h.symm]
    have hc := around (fun j => weight f (pt a j)) c e
    exact ⟨a,rfl,fun j => (show weight f (pt a j) = weight f (pt a i)
      from (hc j).trans (hc i).symm).trans_ne hn⟩

end TruthMines.Results.CycleLibrary
