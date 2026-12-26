module

public import TruthMines.Results.CycleLibrary.Profile

/-!
# A concrete library issuing one source operation per invocation
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

namespace Direct

variable {S T : Set ℕ} (f : Simulation (library T) (library S)) {b : ℕ} {e : Test b} {d : Hue}

abbrev Store (S : Set ℕ) := Scene S Unit Unit Unit Command

def proxy : Library S Unit Unit Unit Command where
  mem := ⟨fun _ => f.state (.empty,.fresh),fun _ => (),fun _ => []⟩
  init _ := .base .read
  enter _ _ o := o
  command _ o := .use () (f.send o)
  ordinary := by intro p u q v h; cases h
  resume _ o r := (o,some (f.receive r))

def count : Phase Command → ℕ
  | .marking (.idle _) => 6
  | .marking (.busy _) => 5
  | .reserving (.idle _) => 4
  | .reserving (.busy _) => 3
  | .testing _ (.idle _) => 2
  | .testing _ (.busy _) => 1
  | .over _ => 0

def response (x : Store S) (o : Command) := f.receive ((library S).run (f.send o) (x.mem.cells ())).2

def next (e : Test b) (d : Hue) (p : Reader) (x : Store S) : Phase Command → Phase Command
  | .marking (.idle _) => .marking (.busy (firstJob p))
  | .marking (.busy o) => .reserving (.idle o)
  | .reserving (.idle _) => .reserving (.busy (secondJob (e.role p) (e.vertex p)))
  | .reserving (.busy o) => .testing (response f x o) (.idle o)
  | .testing a (.idle _) => .testing a (.busy (lastJob (e.role p) d a))
  | .testing a (.busy o) => .over (a,response f x o)
  | .over a => .over a

def sent : Phase Command → Option Command
  | .marking (.busy o) | .reserving (.busy o) | .testing _ (.busy o) => some o
  | _ => none

def tick (e : Test b) (d : Hue) (x : Store S) (p : Reader) :=
  ((proxy f).machine e d).step x p

theorem own (e : Test b) (d : Hue) (x : Store S) (p : Reader) :
    (tick f e d x p).pc p = next f e d p x (x.pc p) := by
  rcases he : x.pc p with ((_ | _) | (_ | _) | ⟨a,_|_⟩ | _) <;>
    simp [tick,System.step,Library.machine,Library.perform,Library.ask,Library.after,
      proxy,he,next,response,Call.eval]

theorem cell (e : Test b) (d : Hue) (x : Store S) (p : Reader) :
    (tick f e d x p).mem.cells () = (sent (x.pc p)).elim (x.mem.cells ())
      (fun o => ((library S).run (f.send o) (x.mem.cells ())).1) := by
  rcases he : x.pc p with ((_ | _) | (_ | _) | ⟨a,_|_⟩ | _) <;>
    simp [tick,System.step,Library.machine,Library.perform,Library.ask,Library.after,
      proxy,he,sent,Call.eval]

theorem wait (e : Test b) (d : Hue) : ((proxy f).machine e d).WaitFree := by
  intro u s x hi ht p hp
  by_contra! h
  have move (t : ℕ) : count ((x (t+1)).pc p) ≤ count ((x t).pc p) ∧
      (s t = p → count ((x (t+1)).pc p) < count ((x t).pc p)) := by
    rw [ht]
    by_cases ne : s t = p
    · have hown := own f e d (x t) p
      unfold tick at hown
      rw [ne,hown]
      rcases he : (x t).pc p with ((_ | _) | (_ | _) | ⟨a,_|_⟩ | _)
      all_goals first | solve | simp [count,next] |
        exact (h t () (by simp [System.Decided,Library.machine,he])).elim
    · rw [System.other _ _ (Ne.symm ne)]; exact ⟨le_rfl,fun e => (ne e).elim⟩
  have low : ∃ t, ∀ j, count ((x t).pc p) ≤ count ((x j).pc p) :=
    by
      have ex : ∃ n, ∃ t, count ((x t).pc p) = n := ⟨_,0,rfl⟩
      obtain ⟨t,he⟩ := Nat.find_spec ex
      exact ⟨t,fun j => by rw [he]; exact Nat.find_min' ex ⟨j,rfl⟩⟩
  obtain ⟨t,low⟩ := low
  obtain ⟨j,hj,hp⟩ := hp t
  exact not_lt.mpr (low (j+1)) (lt_of_lt_of_le ((move j).2 hp)
    ((antitone_nat_of_succ_le (f := fun t => count ((x t).pc p)) (fun i => (move i).1)) hj))

end Direct

end TruthMines.Results.CycleLibrary
