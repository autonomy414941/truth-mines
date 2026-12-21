module

public import TruthMines.SubConsensus.Lift
public import TruthMines.SubConsensus.Prune
public import TruthMines.SubConsensus.Lower
public import TruthMines.SubConsensus.Publish

/-!
# A fixed finite type of consensus number one and infinite two-set agreement number
-/

@[expose] public section

namespace TruthMines.SubConsensus

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems

variable {P D : Type}

namespace Reduce

variable [Fintype P] [Nonempty P]

noncomputable def algorithm (P D : Type) [Fintype P] : System P (kit P D) (Code P D D) D :=
  Lift.system (init P D) (run (all P))

/-- Extend a finite prefix to a complete run. Previously decided
processes retain their decisions. -/
theorem extend_run (u : P → D) (l : List P) :
    ∃ out : P → D, Two out ∧ (∀ p, ∃ q, out p = u q) ∧
      ∀ p d, (algorithm P D).Decided ((algorithm P D).run u l) p d → out p = d := by
  let c := start (all P) u
  have hb : c.Bound (1+(4*(all P).length+1)) := fun p => (run_cost (all P) p (u p)).short
  obtain ⟨r,hr⟩ := Config.finish (Config.bound_run hb l)
  have he : (c.run (l ++ r)).Finished := by rwa [Config.run_append]
  choose out ho using he
  have hf : Fresh (c.tape (l ++ r)) := fun _ => rfl
  obtain ⟨ht,hv⟩ := complete (u := u) (out := out) hf (Config.did ho)
  refine ⟨out,ht,hv,?_⟩
  intro p d hd
  have hx : (Lift.config ((algorithm P D).run u l)).pc p = .done d := Lift.decided.mp hd
  unfold algorithm at hx
  rw [Lift.run] at hx
  have hh : (c.run l).pc p = .done d := hx
  have e := ho p
  rw [Config.run_append] at e
  exact Tree.done.inj (e.symm.trans (Config.retain hh r))

theorem solves : (algorithm P D).SolvesTwo := by
  refine ⟨Lift.waitFree (n := 1+(4*(all P).length+1)) (fun p d => (run_cost _ p d).short),
    Lift.ordinary (fun p d => (run_cost _ p d).ordinary),?_,?_⟩
  · intro u l p d hd
    obtain ⟨out,_,hv,h⟩ := extend_run u l
    obtain ⟨q,hq⟩ := hv p
    exact ⟨q,hq.symm.trans (h p d hd)⟩
  · intro u l
    obtain ⟨out,⟨a,b,ho⟩,_,h⟩ := extend_run u l
    exact ⟨a,b,fun p d hd => by rw [← h p d hd]; exact ho p⟩

end Reduce

/-- Solve one-process consensus and, for every finite nonempty process
set and every proposal type, two-set agreement. No bank, even with extra
proper-subset helpers, can solve binary consensus for two or more processes. -/
theorem power :
    (Finite device.State ∧ Finite device.Op ∧ Finite device.Reply) ∧
    ((Reduce.algorithm Unit Bool).Solves ∧ (Reduce.algorithm Unit Bool).Ordinary) ∧
    (∀ (P : Type) [Fintype P] [Nontrivial P] (I K V S : Type)
      (M : System P (bank I K V) S Bool), ¬M.Solves) ∧
    (∀ (P D : Type) [Fintype P] [Nonempty P], (Reduce.algorithm P D).SolvesTwo) := by
  have h := Reduce.solves (P := Unit) (D := Bool)
  refine ⟨⟨inferInstanceAs (Finite State),inferInstanceAs (Finite Op),
    inferInstanceAs (Finite Letter)⟩,⟨⟨h.live,h.valid,?_⟩,h.ordinary⟩,?_,fun _ _ _ _ => Reduce.solves⟩
  · intro u l p q d e hd he
    obtain ⟨i,hi⟩ := h.valid u l p d hd
    obtain ⟨j,hj⟩ := h.valid u l q e he
    rw [← hi,← hj,Subsingleton.elim i j]
  · intro P _ _ I K V S M hs
    obtain ⟨n,hn⟩ := hs.compile
    exact impossible _ hn

end TruthMines.SubConsensus
