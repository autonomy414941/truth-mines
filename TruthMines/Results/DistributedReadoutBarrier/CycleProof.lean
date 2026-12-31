module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.CycleEnergy
public import TruthMines.Results.DistributedReadoutBarrier.CycleFaults
public import TruthMines.Results.DistributedReadoutBarrier.TransmissionProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
/-! A robust ideal amplifier whose compiled spectrum loses fixed separation. -/

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section
namespace ParityCycle

variable {n d : ℕ} [NeZero n]


@[expose] public def stage (n d : ℕ) [NeZero n] (j : ℕ) : Word n :=
  fun p => if p.1.val < j then paths d (oneSign n) p else 0

public theorem first (d n : ℕ) [NeZero n] : stage n d 0 = paths d (0 : Bits n) := by
  rw [paths_zero]
  funext p
  simp [stage]

public theorem last (d n : ℕ) [NeZero n] : stage n d n = paths d (oneSign n) := by
  funext p
  simp [stage]

private theorem one_flip (hd : d ≤ n) (i : Fin n) :
    ∃ b, paths d (oneSign n) (i,b) = 1 ∧ paths d (oneSign n) (i,!b) = 0 := by
  have h := (sum_paths hd (oneSign n) i).trans (odd_one n)
  have both (a b : Fin 2) (h : a+b = 1) : a = 1 ∧ b = 0 ∨ b = 1 ∧ a = 0 := by
    revert a b
    decide
  rcases both _ _ h with h' | h'
  · exact ⟨false,h'⟩
  · exact ⟨true,h'⟩

public theorem stage_change {j : ℕ} (hd : d ≤ n) (hj : j < n) :
    let i : Fin n := ⟨j,hj⟩
    ∃ b, stage n d j (i,b) = 0 ∧ stage n d (j+1) (i,b) = 1 ∧
      ∀ p, p ≠ (i,b) → stage n d j p = stage n d (j+1) p := by
  let i : Fin n := ⟨j,hj⟩
  obtain ⟨b,hb,ho⟩ := one_flip hd i
  refine ⟨b,?_,?_,?_⟩
  · simp [stage]
  · rw [stage, ite_eq_left (show i.val < j+1 by exact Nat.lt_succ_self j)]
    exact hb
  · rintro ⟨l,c⟩ hne
    by_cases he : l = i
    · subst l
      have hcb : c = !b := by
        have h : c ≠ b := fun e => hne (by rw [e])
        cases c <;> cases b <;> simp_all
      rw [hcb]
      simp [stage,ho]
    · have h : l.val ≠ j := fun hv => he (Fin.ext hv)
      simp only [stage, show l.val < j+1 ↔ l.val < j by omega]

private theorem row_step {α : Type} [Fintype α] [DecidableEq α]
    {m k j : ℕ} {F : Word n → Fin m → Op α} {owner : Fin m → ℕ}
    (hd : d ≤ n) (hf : localSigns F k owner) (hj : j < n) :
    signStep (F (stage n d j)) (F (stage n d (j+1))) k j owner := by
  obtain ⟨b,h1,h2,h3⟩ := stage_change hd hj
  exact hf _ _ ⟨j,hj⟩ b h1 h2 h3

end ParityCycle

open ParityCycle

public theorem cycle_verified : Claim.cycle_barrier := by
  intro n d _ hd hn
  have he : d ≤ n := by omega
  refine ⟨executed he, zero_input d n, all_inputs he, faults he, ?_⟩
  intro α _ _ k m F owner hf
  have hp := return_packets_verified α n k m (fun j => F (stage n d j)) owner
      (fun _ h => row_step he hf h)
  simp only [first,last] at hp
  exact hp

end
end TruthMines.Results.DistributedReadoutBarrier
