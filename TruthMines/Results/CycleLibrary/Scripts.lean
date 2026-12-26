module

public import TruthMines.Results.CycleLibrary.Experiments

/-!
# Late inputs to a finite family of client scripts
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {P I R V D E : Type} {S : Set ℕ} {x y : Run P S I R V D} {i j : I}
  {p q : P} {k m : ℕ} {A W : Finset P} {z z' : Page}

def appendCode (x : Run P S I R V D) (f : P → D → Words P S I R V E) : Run P S I R V E :=
  ⟨x.mem,fun p => (x.pc p).bind (f p)⟩

theorem append_step {c : Request P S I R V} {g : c.Result → Words P S I R V D}
    (h : x.pc p = .ask c g) (f : P → D → Words P S I R V E) :
    (appendCode x f).move p = appendCode (x.move p) f := by
  have he : (appendCode x f).pc p = .ask c (fun t => (g t).bind (f p)) := by
    simp [appendCode,h]
  rw [moved he,moved h]
  simp only [appendCode,Config.mk.injEq,true_and]
  funext j
  by_cases hj : j = p
  · subst j; simp
  · simp [hj]

theorem append_run (x : Run P S I R V D) (l : List P) (f : P → D → Words P S I R V E) :
    ∃ r, Only l.toFinset r ∧ (appendCode x f).run r = appendCode (x.run l) f := by
  induction l generalizing x with
  | nil => exact ⟨[],Only.nil _,rfl⟩
  | cons p l ih =>
    obtain ⟨r,hr,e⟩ := ih (x.move p)
    have hs : Only (p::l).toFinset r := by
      intro q hq; rw [List.toFinset_cons]; exact mem_insert_of_mem (hr q hq)
    cases h : x.pc p with
    | done => exact ⟨r,hs,by rw [frozen h] at e; rw [run_cons,frozen h]; exact e⟩
    | ask => exact ⟨p::r,hs.cons (by simp),by rw [run_cons,append_step h]; exact e⟩

/-- A reservation returns a block and retains arbitrary private code
for each possible later challenge. -/
structure Slip (S : Set ℕ) (I R V : Type) where
  seen : Set Pt
  more : Hue → Words Reader S I R V (Set Pt)

abbrev Queries (S : Set ℕ) (I R V : Type) := Run Reader S I R V (Slip S I R V)
abbrev Evidence := Set Pt × Set Pt
abbrev Finals (S : Set ℕ) (I R V : Type) := Run Reader S I R V Evidence

def respond (d : Hue) (r : Slip S I R V) : Words Reader S I R V Evidence :=
  (r.more d).bind (fun a => .done (r.seen,a))

def launch (x : Queries S I R V) (d : Hue) : Finals S I R V :=
  appendCode x (fun _ => respond d)

abbrev Next (S : Set ℕ) (I R V : Type) :=
  Reader → Tag → Words Reader S I R V (Slip S I R V)

abbrev OpeningPlay (S : Set ℕ) (I R V : Type) := Run Reader S I R V (Next S I R V)

def request {b : ℕ} (x : OpeningPlay S I R V) (e : Test b) : Queries S I R V :=
  appendCode x (fun p f => f (e.role p) (e.vertex p))

def TrueRun {b : ℕ} (e : Test b) (d : Hue) (y : Finals S I R V) :=
  ∃ x : Pt, ∀ p v, y.pc p = .done v → v = (e.coarseAt p x,e.fineAt p d x)

structure Legal {b : ℕ} (e : Test b) (x : Queries S I R V) (k : ℕ) : Prop where
  bound : x.Bound k
  lasts : ∀ l d, (launch (x.run l) d).Bound k
  valid : ∀ l d w, TrueRun e d ((launch (x.run l) d).run w)

end TruthMines.Results.CycleLibrary
