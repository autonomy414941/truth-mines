module

public import TruthMines.CycleLibrary.Transfer

/-!
# Implementing a target requires all its prime cycles
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

variable {I R V U : Type} {S T : Set ℕ} {M : Library S I R V U} {b N k m : ℕ}
  {e : Test b} {p q : Reader} {d : Hue} {l : List Reader}

def Test.number (e : Test b) (p : Pt) : Fin (3*b) :=
  ⟨(e.requests p).index,lt_of_lt_of_eq (e.valid.good p).2
    (congrArg (3*·) (show (e.requests p).size = b from (e.valid.good p).1))⟩

instance : Finite (Test b) := by
  let f (e : Test b) : (Reader → Reader) × (Pt → Fin (3*b)) := (e.role,e.number)
  apply Finite.of_injective f
  intro e t he
  have roles : e.role = t.role := Equiv.ext (fun p => congrFun (congrArg Prod.fst he) p)
  have req : e.requests = t.requests := by
    funext p
    have hs : (e.requests p).size = b := (e.valid.good p).1
    have hu : (t.requests p).size = b := (t.valid.good p).1
    have eq : (e.requests p).index = (t.requests p).index :=
      congrArg Fin.val (congrFun (congrArg Prod.snd he) p)
    generalize e.requests p = a at hs eq ⊢
    generalize t.requests p = c at hu eq ⊢
    cases a; cases c; simp_all
  cases e; cases t; simp_all

theorem Library.cap (h : M.Passes T) (hb : b ∈ T) : ∃ N, M.Cap b N := by
  let : Fintype (Test b) := Fintype.ofFinite _
  choose r hr using fun z : Test b × Hue => (h b hb z.1 z.2).1.depth (fun _ => ())
  refine ⟨∑ z, r z,fun e d => ⟨r (e,d),?_,hr (e,d)⟩⟩
  exact single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_univ _)

def PrimeSet (S : Set ℕ) := ∀ p ∈ S, Nat.Prime p

theorem Supports.subset (h : Supports S T) (hs : PrimeSet S) (ht : PrimeSet T) : T ⊆ S := by
  obtain ⟨I,R,V,U,M,hm⟩ := h
  intro b hb
  obtain ⟨N,hn⟩ := Library.cap hm hb
  exact required (ht b hb) hs (Library.sound hm hb hn) (Library.mixed hm hb (ht b hb).pos hn)

end TruthMines.CycleLibrary
