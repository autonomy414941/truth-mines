module

public import TruthMines.Core.NumberTheory.TotallyPadic.Orbit
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statements for Strict Separation of the Three Height Infima at p = 3
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ThreeAdic

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic Real

abbrev three : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- All three sets exclude zero and roots of unity. -/
def heights (s : Set A) : Set ℝ :=
  height '' {x : A | x ∈ totallyPadic three ∧ Nontorsion x ∧ x ∈ s}

def numberInf : ℝ := sInf (heights Set.univ)

def integerInf : ℝ := sInf (heights {x | IsIntegral ℤ x})

def unitInf : ℝ := sInf (heights {x | IsIntegral ℤ x ∧ IsIntegral ℤ x⁻¹})

def Claim.separation_bounds : Prop :=
  numberInf ≤ log 3 / 4 ∧ 401 * log 3 / 1600 ≤ integerInf ∧
  integerInf ≤ log 2 / 2 ∧ (5 * log 3 - log 12) / 8 ≤ unitInf

/-- The nonzero nontorsion height infima for all totally 3-adic numbers,
algebraic integers and algebraic units are pairwise distinct. -/
def Claim.totally_padic_separation : Prop :=
  numberInf < integerInf ∧ integerInf < unitInf

end TruthMines.Results.ThreeAdic
