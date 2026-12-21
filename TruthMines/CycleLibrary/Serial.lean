module

public import TruthMines.CycleLibrary.Lifting

/-!
# A necessary serial history for complete test executions
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {S T : Set ℕ} {a : Name} {b : ℕ} {e : Test b} {p q : Reader} {d : Hue}

/-- Recover the slot from a special role. -/
def slot (r : Reader) (l : Pt) : Hue :=
  if h : ∃ j, r = copy l j then h.choose else 0

theorem slot_eq {r : Reader} {l : Pt} (h : patch r = some l) : r = copy l (slot r l) := by
  have he := copy_of_patch h
  rw [slot,dite_eq_left he]
  exact he.choose_spec

def firstJob (p : Reader) : Command := .job (.mark (p.getD (markName 0)))

def secondJob (r : Reader) (v : Tag) : Command := .job (.reserve r v)

/-- Ordinary clients do an ignored pulse-component read. Special
clients return the key bit they received, with a matching challenge. -/
def lastJob (r : Reader) (d : Hue) (o : Output) : Command :=
  match patch r with
  | none => .base .read
  | some l => .job (.trial l (slot r l) d o.2.1)

def display (r : Reader) (o t : Output) := if patch r = none then o.2.2 else t.2.2

abbrev Report := Output × Output

def evidence (r : Reader) (o : Report) : Evidence := (o.1.2.2,display r o.1 o.2)

/-- The first participant is specified separately. After its opening we
even drop precedence constraints between clients. Each recorded reply
comes from one actual application of the target transition. -/
inductive Serial (T : Set ℕ) {b : ℕ} (e : Test b) (d : Hue) (out : Reader → Report)
    (a : Name) : Set Name → Set Reader → Set Reader → Cell → Prop
  | first : Serial T e d out a {a} ∅ ∅ ((transition T (firstJob (some a)) (.empty,.fresh)).1)
  | mark {m c s z} (q : Name) : Serial T e d out a m c s z → q ∉ m →
      Serial T e d out a (insert q m) c s (transition T (firstJob (some q)) z).1
  | reserve {m c s z} (p : Reader) : Serial T e d out a m c s z → p ∉ c →
      (transition T (secondJob (e.role p) (e.vertex p)) z).2 = (out p).1 →
      Serial T e d out a m (insert p c) s
        (transition T (secondJob (e.role p) (e.vertex p)) z).1
  | trial {m c s z} (p : Reader) : Serial T e d out a m c s z → p ∈ c → p ∉ s →
      (transition T (lastJob (e.role p) d (out p).1) z).2 = (out p).2 →
      Serial T e d out a m c (insert p s)
        (transition T (lastJob (e.role p) d (out p).1) z).1

def Complete (T : Set ℕ) {b : ℕ} (e : Test b) (d : Hue) (out : Reader → Report) (a : Name) :=
  ∃ z, Serial T e d out a Set.univ Set.univ Set.univ z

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

end TruthMines.CycleLibrary
