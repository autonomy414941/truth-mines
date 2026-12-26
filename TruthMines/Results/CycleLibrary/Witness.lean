module

public import TruthMines.Results.CycleLibrary.Running

/-!
# The direct implementation passes the complete-execution test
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

theorem init (f : Simulation (library T) (library S)) (e : Test b) (d : Hue) (out) :
    Trace f e d none out ((proxy f).play e d []) := by
  refine ⟨∅,∅,∅,(State.empty,Page.fresh),?_,rfl,rfl,rfl,rfl,rfl⟩
  intro p
  change PhaseFits e d _ _ _ p ((proxy f).start p)
  cases p <;> simp [Library.start,PhaseFits,present,correct]

theorem snoc (f : Simulation (library T) (library S)) (e : Test b) (d : Hue) (l : List Reader)
    (p : Reader) :
    (proxy f).play e d (l++[p]) = tick f e d ((proxy f).play e d l) p := by
  simp only [Library.play,System.run,List.foldl_append,List.foldl_cons,List.foldl_nil,tick]

theorem before (hl : Only markers l) (ok : Fits ((proxy f).play e d l) out) :
    ∃ a, Trace f e d a out ((proxy f).play e d l) ∧ (a = none ∨ a ∈ l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨none,init _ _ _ _,.inl rfl⟩
  | append_singleton l p ih =>
    rw [snoc] at ok ⊢
    obtain ⟨a,h,ha⟩ := ih (fun q hq => hl q (by simp [hq])) ok.back
    obtain ⟨a',he,hh⟩ := h.advance (.inr (hl p (by simp))) ok
    refine ⟨_,hh,?_⟩
    rcases he with rfl | ⟨_,rfl⟩ <;> simp_all; tauto

theorem after {r : List Reader} (ok : Fits ((proxy f).play e d (l++r)) out) (hl : Only markers l)
    (ho : Library.HasMark ((proxy f).play e d l)) :
    ∃ a : Name, Trace f e d (some a) out ((proxy f).play e d (l++r)) ∧ some a ∈ l := by
  induction r using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at ok ⊢
    obtain ⟨a,h,ha⟩ := before hl ok
    cases a with
    | none =>
      obtain ⟨_,_,_,_,hh,_,hb⟩ := h.data
      rw [hb.1] at hh
      exact (hh.none ho).elim
    | some a => exact ⟨a,h,ha.resolve_left (by simp)⟩
  | append_singleton r p ih =>
    rw [←List.append_assoc,snoc] at ok ⊢
    obtain ⟨a,h,ha⟩ := ih ok.back
    obtain ⟨a',he,hh⟩ := h.advance (.inl (by simp)) ok
    have eq := he.resolve_right (by simp)
    exact ⟨a,eq ▸ hh,ha⟩

theorem passes (f : Simulation (library T) (library S)) : (proxy f).Passes T := by
  intro b _ e d
  refine ⟨wait _ _ _,fun l hl ho r out he => ?_⟩
  have ok : Fits ((proxy f).play e d (l++r)) out := by
    intro p; rw [he]; exact rfl
  obtain ⟨a,h,ha⟩ := after ok hl ho
  obtain ⟨_,_,_,z,hp,_,hb⟩ := h.data
  obtain ⟨rfl,rfl,rfl⟩ := hp.finished he
  exact ⟨a,⟨z,hb⟩,fun p _ hs => mem_singleton.mp (hs _ ha)⟩

end Direct

theorem support_iff {S T : Set ℕ} (hs : PrimeSet S) (ht : PrimeSet T) :
    Supports S T ↔ T ⊆ S :=
  ⟨fun h => h.subset hs ht,fun h => ⟨_,_,_,_,_,Direct.passes (Include.simulation h)⟩⟩

theorem simulation_iff {S T : Set ℕ} (hs : PrimeSet S) (ht : PrimeSet T) :
    Nonempty (Simulation (library T) (library S)) ↔ T ⊆ S := by
  refine ⟨?_,fun h => ⟨Include.simulation h⟩⟩
  rintro ⟨f⟩
  exact (support_iff hs ht).mp ⟨_,_,_,_,_,Direct.passes f⟩

end TruthMines.Results.CycleLibrary
