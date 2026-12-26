module

public import TruthMines.Results.CycleLibrary.Direct

/-!
# Phase and response invariants for the direct implementation
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

namespace Direct
variable {S T : Set ℕ} {f : Simulation (library T) (library S)} {b : ℕ} {e : Test b} {d : Hue}
  {x y : Store S} {p q a : Reader} {m : Set Name} {c s : Set Reader} {z : Cell}
  {out : Reader → Report} {l : List Reader}

def Consistent (v : Report) : Phase Command → Prop
  | .testing a _ => a = v.1
  | .over w => w = v
  | _ => True

def Fits (x : Store S) (out : Reader → Report) : Prop :=
  ∀ p : Reader, Consistent (out p) (x.pc p)

theorem other (h : q ≠ p) : (tick f e d x p).pc q = x.pc q :=
  System.other _ _ h

theorem Fits.back (h : Fits (tick f e d x p) out) : Fits x out := by
  intro q
  have he := h q
  by_cases ne : q = p
  · subst q; rw [own] at he
    rcases hz : x.pc p with ((_ | _) | (_ | _) | ⟨a,_|_⟩ | _) <;>
      simp only [hz,next,Consistent] at he ⊢ <;> first | trivial | exact congrArg Prod.fst he
  · rwa [other ne] at he

def correct (o : Command) : Local Command → Prop
  | .idle _ => True
  | .busy u => u = o

def present (m : Set Name) (p : Reader) := ∀ j, p = some j → j ∈ m

def PhaseFits (e : Test b) (d : Hue) (m : Set Name) (c s : Set Reader)
    (p : Reader) : Phase Command → Prop
  | .marking u => p ≠ none ∧ ¬ present m p ∧ p ∉ c ∧ p ∉ s ∧ correct (firstJob p) u
  | .reserving u => present m p ∧ p ∉ c ∧ p ∉ s ∧ correct (secondJob (e.role p) (e.vertex p)) u
  | .testing a u => present m p ∧ p ∈ c ∧ p ∉ s ∧ correct (lastJob (e.role p) d a) u
  | .over _ => present m p ∧ p ∈ c ∧ p ∈ s

def Phases (e : Test b) (d : Hue) (m : Set Name) (c s : Set Reader) (x : Store S) :=
  ∀ p, PhaseFits e d m c s p (x.pc p)

theorem Phases.step (hp : Phases e d m c s x)
    {m' : Set Name} {c' s' : Set Reader}
    (hm : ∀ q, q ≠ p → (present m' q ↔ present m q))
    (hc : ∀ q, q ≠ p → (q ∈ c' ↔ q ∈ c))
    (hs : ∀ q, q ≠ p → (q ∈ s' ↔ q ∈ s))
    (he : PhaseFits e d m' c' s' p (next f e d p x (x.pc p))) :
    Phases e d m' c' s' (tick f e d x p) := by
  intro q
  by_cases ne : q = p
  · subst q; rwa [own]
  · rw [other ne]
    have hq := hp q
    cases ex : x.pc q <;> rw [ex] at hq <;>
      simpa only [PhaseFits,hm q ne,hc q ne,hs q ne] using hq

theorem present_mark {j : Name} (ne : q ≠ some j) :
    present (insert j m) q ↔ present m q := by
  unfold present
  constructor
  · intro h l hl; exact (Set.mem_insert_iff.mp (h l hl)).resolve_left fun eq => ne (by rw [hl,eq])
  · exact fun h l hl => .inr (h l hl)

theorem Phases.none (h : Phases e d ∅ c s x) : ¬ Library.HasMark x := by
  rintro ⟨p,hp,hn⟩
  have he := h p
  cases p with
  | none => simp at hp
  | some p =>
    cases hu : x.pc (some p) with
    | marking => exact hn _ hu
    | _ => rw [hu] at he; exact he.1 p rfl

theorem Phases.finished (h : Phases e d m c s x)
    (he : ∀ p, x.pc p = .over (out p)) : m = Set.univ ∧ c = Set.univ ∧ s = Set.univ := by
  have all (p) : present m p ∧ p ∈ c ∧ p ∈ s := by
    have := h p; rw [he] at this; exact this
  exact ⟨Set.eq_univ_of_forall (fun j => (all (some j)).1 j rfl),
    Set.eq_univ_of_forall (fun p => (all p).2.1),Set.eq_univ_of_forall (fun p => (all p).2.2)⟩

end Direct

end TruthMines.Results.CycleLibrary
