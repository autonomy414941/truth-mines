module

public import TruthMines.CycleLibrary.Interpret

/-!
# An unrestricted implementation and a necessary serialization test
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

/-- Private state persists between calls. A library sees only the
invocation at entry, and its own base responses while serving it. -/
structure Library (S : Set ℕ) (I R V U : Type) where
  mem : Memory Reader (kit S I R V)
  init : Reader → U
  enter : Reader → U → Command → U
  command : Reader → U → Request Reader S I R V
  ordinary : ∀ p u q v, command p u ≠ .post q v
  resume : ∀ p u, (command p u).Result → U × Option Output

inductive Local (U : Type)
  | idle (u : U)
  | busy (u : U)

inductive Phase (U : Type)
  | marking (z : Local U)
  | reserving (z : Local U)
  | testing (o : Output) (z : Local U)
  | over (o : Report)

abbrev Scene (S : Set ℕ) (I R V U : Type) := World Reader (kit S I R V) (Phase U)

namespace Library
variable {I R V U : Type} {S T : Set ℕ} {M : Library S I R V U} {b N k m : ℕ}
  {e : Test b} {p q : Reader} {d : Hue} {l : List Reader}
variable (M)

def ask (p : Reader) : Local U → Request Reader S I R V
  | .idle _ => .read
  | .busy u => M.command p u

def after (p : Reader) (o : Command) :
    (z : Local U) → (M.ask p z).Result → Local U ⊕ (U × Output)
  | .idle u, _ => .inl (.busy (M.enter p u o))
  | .busy u, v =>
    match M.resume p u v with
    | (w,none) => .inl (.busy w)
    | (w,some a) => .inr (w,a)

def start (p : Reader) : Phase U :=
  if p = none then .reserving (.idle (M.init p)) else .marking (.idle (M.init p))

def perform (p : Reader) (o : Command) (z : Local U) (more : Local U → Phase U)
    (finish : U × Output → Phase U) : Instruction Reader (kit S I R V) (Phase U) Unit :=
  .ask (M.ask p z) (fun v => (M.after p o z v).elim more finish)

def machine (e : Test b) (d : Hue) : System Reader (kit S I R V) (Phase U) Unit where
  mem := M.mem
  start p _ := M.start p
  next p
    | .marking z => M.perform p (firstJob p) z .marking (fun a => .reserving (.idle a.1))
    | .reserving z => M.perform p (secondJob (e.role p) (e.vertex p)) z .reserving
        (fun a => .testing a.2 (.idle a.1))
    | .testing a z => M.perform p (lastJob (e.role p) d a) z (.testing a) (fun r => .over (a,r.2))
    | .over _ => .done ()

def play (e : Test b) (d : Hue) (l : List Reader) := (M.machine e d).run (fun _ => ()) l

def HasMark (z : Scene S I R V U) :=
  ∃ p ∈ markers, ∀ u, z.pc p ≠ .marking u

/-- Only complete executions are tested. Before activating the extra
reader we require a returned mark. For a solo prefix through that
return the first mark in any linearization is prescribed. -/
def Passes (T : Set ℕ) :=
  ∀ b ∈ T, ∀ (e : Test b) d,
    (M.machine e d).WaitFree ∧
    ∀ l, Only markers l → HasMark (M.play e d l) →
    ∀ r out, (∀ p, (M.play e d (l++r)).pc p = .over (out p)) →
      ∃ a : Name, Complete T e d out a ∧ ∀ p ∈ markers, Only {p} l → some a = p

end Library

/-- A necessary test for implementing even one initially empty target
from arbitrarily initialized copies of the source and registers. -/
def Supports (S T : Set ℕ) :=
  ∃ (I R V U : Type) (M : Library S I R V U), M.Passes T

end TruthMines.CycleLibrary
