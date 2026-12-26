module

public import TruthMines.Results.CycleLibrary.Fibers

/-!
# When a menu is necessary, its color is determined
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {f : Ix → Pt} {s c : Hue} {r : Patch} {a b y : Pt}

def Onto (f : Ix → Pt) (a : Pt) : Prop := ∃ e : Ix ≃ Ix, ∀ i, f i = pt a (e i)

theorem onto_of_cover (h : ∀ i, ∃ j, f j = pt a i) : Onto f a := by
  choose z hz using h
  have inj : Injective z := fun i j he => pt_inj a ((hz i).symm.trans ((congrArg f he).trans (hz j)))
  let e := Equiv.ofBijective z ⟨inj,Finite.surjective_of_injective inj⟩
  exact ⟨e.symm,fun i => (congrArg f (e.apply_symm_apply i)).symm.trans (hz _)⟩

theorem Onto.unique (h : Onto f a) (k : Onto f b) : a = b := by
  obtain ⟨e,u⟩ := h
  obtain ⟨d,v⟩ := k
  have ne : f 0 ≠ f 1 := by rw [u,u]; exact (pt_inj a).ne (e.injective.ne (by decide))
  exact line_eq ne ⟨_,(u 0).symm⟩ ⟨_,(u 1).symm⟩ ⟨_,(v 0).symm⟩ ⟨_,(v 1).symm⟩

theorem Reads.forced (h : Reads f s r c) (hn : weight f y ≠ 0) :
    ∃ a : Pt, r = some a ∧ Onto f a ∧ s = c := by
  obtain ⟨a,rfl,hw⟩ := h.line hn
  obtain ⟨e,he⟩ := onto_of_cover (fun j => weight_mem (hw j))
  refine ⟨a,rfl,⟨e,he⟩,menu_rigid s c e ?_⟩
  intro d
  obtain ⟨v,hv⟩ := h d
  refine ⟨v,fun i => ?_⟩
  have hi := (face_eq ..).mp (hv i).symm
  simp only [he,turn_pt,(pt_inj a).eq_iff,e.injective.eq_iff] at hi
  exact (hi.resolve_left (different s v i).symm).symm

def Varies {A : Type} (t : Pt → A) : Prop := ∃ x y, t x ≠ t y

theorem must_vary {A : Type} {t : Pt → A} (h : Varies t) :
    ∃ r : Pt, ∀ c d, ∃ i, t (pt r (mate c d i)) ≠ t (pt r i) := by
  obtain ⟨x,y,ne⟩ := h
  by_contra! h
  let f (z : Pt) : F := if t z = t x then 1 else 0
  have hz (r : Pt) : ∑ i, f (pt r i) = 0 := by
    obtain ⟨c,d,e⟩ := h r
    exact parity_pair _ (mate c d) (flip_twice c d) (different c d)
      (fun i => by simp only [f,e])
  have e := (constant_sums f hz x).trans (constant_sums f hz y).symm
  simp [f,ne.symm] at e

end TruthMines.Results.CycleLibrary
