module

public import TruthMines.CycleLibrary.Uniform

/-!
# Marker clients, role assignments and requests on a single target cycle
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

def markers : Finset Reader := univ.erase none

@[simp] theorem in_markers (p : Reader) : p ∈ markers ↔ p ≠ none := by simp [markers]

theorem marker_count : markers.card = n := by
  rw [markers,card_erase_of_mem (mem_univ _),card_univ,readers,Nat.add_sub_cancel]

theorem more : n < Fintype.card Reader := by rw [readers]; exact Nat.lt_succ_self _

theorem many : 3 < (univ : Finset Reader).card := by
  rw [card_univ]; exact lt_trans (lt_trans (by decide) plenty) more

abbrev Roles := Reader ≃ Reader

structure Test (b : ℕ) where
  role : Roles
  fixed : role none = none
  requests : Pattern
  valid : Admissible {b} requests

namespace Test
variable {b : ℕ} (e : Test b)

def index (p : Reader) : Pt := (patch (e.role p)).getD (if p = none then 1 else 0)

def vertex (p : Reader) := e.requests (e.index p)
def line (p : Reader) := patch (e.role p)
def coarseAt (p : Reader) (x : Pt) := block (e.line p) x
def fineAt (p : Reader) (d : Hue) (x : Pt) := face (e.line p) (e.vertex p).color d x

@[simp] theorem line_none : e.line none = none := by rw [line,e.fixed]; rfl

@[simp] theorem vertex_none : e.vertex none = e.requests 1 := by
  simp [vertex,index,e.fixed,patch]

theorem vertex_of_line {p : Reader} {r : Pt} (h : e.line p = some r) :
    e.vertex p = e.requests r := by
  unfold line at h
  simp [vertex,index,h]

theorem project {p q : Reader} {x y : Pt} {d : Hue}
    (hb : e.coarseAt p x = e.coarseAt p y) (hf : e.fineAt q d x = e.fineAt q d y) :
    e.fineAt p d x = e.fineAt p d y := by
  by_cases ne : x = y
  · rw [ne]
  have hs : e.line p = e.line q := same_patch hb hf ne
  obtain ⟨r,hp,_⟩ := in_block hb ne
  have hq : e.line q = some r := hs.symm.trans hp
  unfold fineAt at *
  rwa [hs,e.vertex_of_line hp,←e.vertex_of_line hq]

def plainReaders : Finset Reader := univ.filter (fun p => e.line p = none)
def watchers := markers.filter (fun p => e.line p = none)

@[simp] theorem plain_iff (p : Reader) : p ∈ e.plainReaders ↔ e.line p = none := by
  simp [plainReaders]

@[simp] theorem watches (p : Reader) : p ∈ e.watchers ↔ p ∈ markers ∧ e.line p = none :=
  mem_filter

theorem enough : 186 < e.watchers.card := by
  let A := univ.image (fun z : Pt × Hue => e.role.symm (copy z.1 z.2))
  have small : A.card ≤ 93 := card_image_le.trans (by
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin])
  have he : markers ⊆ e.watchers ∪ A := by
    intro p hp
    cases hv : e.line p with
    | none => exact mem_union_left _ ((e.watches p).mpr ⟨hp,hv⟩)
    | some a =>
      obtain ⟨j,hj⟩ := copy_of_patch hv
      exact mem_union_right _ (mem_image.mpr ⟨(a,j),mem_univ _,by dsimp only; rw [←hj]; simp⟩)
  have h := (card_le_card he).trans (card_union_le _ _)
  rw [marker_count] at h; have := plenty; omega

theorem crowd : Audience markers e.watchers :=
  ⟨filter_subset _ _,lt_trans (by decide) e.enough⟩

theorem large : 3 < e.plainReaders.card :=
  e.crowd.large.trans_le (card_le_card (fun p hp => (e.plain_iff p).mpr ((e.watches p).mp hp).2))

def standard (hb : 0 < b) (j : ℕ) : Test b := ⟨Equiv.refl _,rfl,_,mono_ok hb j⟩

end Test

end TruthMines.CycleLibrary
