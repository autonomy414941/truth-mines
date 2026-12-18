module

public import TruthMines.CycleLibrary.Witness
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# The inclusion order of all subsets of the naturals inside one profile
-/

@[expose] public noncomputable section

namespace TruthMines.CycleLibrary

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus
open Core.Distributed.SharedMemory.Config

def Room (S : Set ℕ) := PrimeSet S ∧ ∃ f : ℕ ↪ ℕ, ∀ j, (f j).Prime ∧ f j ∉ S

theorem starting_room : Room ∅ := by
  let f := Nat.infinite_setOfPred_prime.natEmbedding
  exact ⟨by simp [PrimeSet],⟨fun j => (f j).val,fun _ _ h => f.injective (Subtype.ext h)⟩,
    fun j => ⟨(f j).property,Set.notMem_empty _⟩⟩

theorem maximal_flags :
    ∃ S, Room S ∧ ∀ T, Room T → S ⊆ T → flags S = flags T := by
  let P (m : ℕ) := ∃ S, Room S ∧ (flags S).card = m
  have bound (S) : (flags S).card ≤ n+1 :=
    (card_filter_le _ _).trans (le_of_eq (card_range _))
  obtain ⟨S,hS,eq⟩ := Nat.findGreatest_spec (P := P) (bound ∅) ⟨_,starting_room,rfl⟩
  refine ⟨S,hS,fun T hT sub => eq_of_subset_of_card_le (flags_mono sub) ?_⟩
  rw [eq]
  exact Nat.le_findGreatest (bound T) ⟨T,hT,rfl⟩

/-- All profiles agree. Inclusion is sufficient by a one-call simulation
of every transition, and necessary even for the much weaker library test. -/
structure Family where
  primes : Set ℕ → Set ℕ
  good : ∀ A, PrimeSet (primes A)
  order : ∀ A B, primes A ⊆ primes B ↔ A ⊆ B
  same : ∀ A B, SameProfile (library (primes A)) (library (primes B))

theorem family : Nonempty Family := by
  obtain ⟨S,⟨hS,f,hf⟩,maximal⟩ := maximal_flags
  let F (A : Set ℕ) := S ∪ (fun i => f (2*i)) '' A
  have room (A : Set ℕ) : Room (F A) := by
    refine ⟨?_,⟨fun j => f (2*j+1),?_⟩,?_⟩
    · rintro p (hp|⟨j,_,rfl⟩)
      · exact hS p hp
      · exact (hf _).1
    · intro i j e
      have := f.injective e; omega
    · intro j
      refine ⟨(hf _).1,?_⟩
      rintro (e|⟨i,_,e⟩)
      · exact (hf _).2 e
      · have := f.injective e; omega
  have eq (A) := maximal _ (room A) (Set.subset_union_left ..)
  refine ⟨⟨F,fun A => (room A).1,?_,fun A B => same_profile ((eq A).symm.trans (eq B))⟩⟩
  intro A B
  constructor
  · intro sub i hi
    rcases sub (show f (2*i) ∈ F A from .inr ⟨i,hi,rfl⟩) with h | ⟨j,hj,he⟩
    · exact ((hf _).2 h).elim
    · have := f.injective he
      rwa [show i = j by omega]
  · exact fun sub => Set.union_subset_union (Set.Subset.refl _) (Set.image_mono sub)

def Family.obj (f : Family) (A : Set ℕ) := library (f.primes A)

theorem Family.implements (f : Family) (A B : Set ℕ) :
    Supports (f.primes B) (f.primes A) ↔ A ⊆ B :=
  (support_iff (f.good B) (f.good A)).trans (f.order A B)

theorem Family.atomic (f : Family) (A B : Set ℕ) :
    Nonempty (Simulation (f.obj A) (f.obj B)) ↔ A ⊆ B :=
  (simulation_iff (f.good B) (f.good A)).trans (f.order A B)

theorem Family.inj (f : Family) : Injective f.obj := by
  have sub (A B : Set ℕ) (e : f.obj A = f.obj B) : A ⊆ B := by
    apply (f.atomic A B).mp
    rw [e]; exact (f.atomic B B).mpr (Set.Subset.refl _)
  exact fun A B e => Set.Subset.antisymm (sub _ _ e) (sub _ _ e.symm)

def picks (A : Set ℕ) : Set ℕ := Set.range fun j => 2*j + if j ∈ A then 1 else 0

theorem picks_eq {A B : Set ℕ} (h : picks A ⊆ picks B) : A = B := by
  ext i
  obtain ⟨j,he⟩ := h (Set.mem_range_self (f := fun j => 2*j + if j ∈ A then 1 else 0) i)
  change 2*j + (if j ∈ B then 1 else 0) = 2*i + if i ∈ A then 1 else 0 at he
  have eq : j = i := by split_ifs at he <;> omega
  subst j; split_ifs at he <;> first | omega | simp_all

/-- A continuum-sized antichain within a single set agreement profile.
The failure of implementation is witnessed at one fixed system size. -/
theorem antichain :
    ∃ F : Set ℕ → Set ℕ,
      Injective (fun A => library (F A)) ∧
      (∀ A B, SameProfile (library (F A)) (library (F B))) ∧
      ∀ A B, Supports (F A) (F B) ↔ A = B := by
  obtain ⟨f⟩ := family
  refine ⟨f.primes ∘ picks,f.inj.comp (fun _ _ e => picks_eq (le_of_eq e)),
    fun _ _ => f.same _ _,fun A B => ?_⟩
  rw [comp_apply,comp_apply,f.implements]
  exact ⟨fun h => (picks_eq h).symm,fun e => by rw [e]⟩

end TruthMines.CycleLibrary
