module

public import TruthMines.Results.CycleLibrary.Lifting

/-!
# A necessary serial history for complete test executions
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {S T : Set ℕ} {a : Name} {b : ℕ} {e : Test b} {p q : Reader} {d : Hue}

theorem slot_eq {r : Reader} {l : Pt} (h : patch r = some l) : r = copy l (slot r l) := by
  have he := copy_of_patch h
  rw [slot,dite_eq_left he]
  exact he.choose_spec

def display (r : Reader) (o t : Output) := if patch r = none then o.2.2 else t.2.2

def evidence (r : Reader) (o : Report) : Evidence := (o.1.2.2,display r o.1 o.2)

namespace Test

def entries (e : Test b) (c : Set Reader) : Book := (fun p => (e.role p,e.vertex p)) '' c

def tries (e : Test b) (d : Hue) (a : Name) (s : Set Reader) : Trials :=
  {z | e.role.symm (copy z.1.1 z.1.2) ∈ s ∧ z.2.1 = d ∧ z.2.2 = a.key z.1.1}

def model (e : Test b) (d : Hue) (a : Name) (m : Set Name) (c s : Set Reader) : Cell :=
  (.empty,.live a m (e.entries c) (e.tries d a s))

theorem compatible (e : Test b) (hb : b ∈ T) (c : Set Reader) : Coherent T (e.entries c) := by
  constructor
  · rintro r t ⟨p,_,eq⟩
    rw [←show e.vertex p = t from congrArg Prod.snd eq]
    have hh := e.valid.good (e.index p)
    have he : (e.vertex p).size = b := hh.1
    exact ⟨he.symm ▸ hb,hh.2⟩
  · rintro r t w u ⟨p,_,eq⟩ ⟨q,_,eq'⟩
    rw [←show e.vertex p = t from congrArg Prod.snd eq,←show e.vertex q = u from congrArg Prod.snd eq']
    exact e.valid.near _ _
  · rintro l i j t u ⟨p,_,hp⟩ ⟨q,_,hq⟩
    have e₁ : e.line p = some l := by
      unfold line; rw [show e.role p = copy l i from congrArg Prod.fst hp,patch_copy]
    have e₂ : e.line q = some l := by
      unfold line; rw [show e.role q = copy l j from congrArg Prod.fst hq,patch_copy]
    rw [←show e.vertex p = t from congrArg Prod.snd hp,
        ←show e.vertex q = u from congrArg Prod.snd hq,e.vertex_of_line e₁,e.vertex_of_line e₂]

theorem used (e : Test b) (c : Set Reader) (p : Reader) :
    Reserved (e.entries c) (e.role p) ↔ p ∈ c := by
  constructor
  · rintro ⟨_,q,hq,eq⟩; exact (e.role.injective (congrArg Prod.fst eq)) ▸ hq
  · exact fun hp => ⟨_,_,hp,rfl⟩

end Test

end TruthMines.Results.CycleLibrary
