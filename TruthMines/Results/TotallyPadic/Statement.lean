module

public import TruthMines.Core.NumberTheory.TotallyPadic.Orbit
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Statements for Sharp Large-Prime Height Asymptotics over Totally p-adic Fields
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TotallyPadic

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic Real Filter Topology

def cap (p : Nat.Primes) : ℝ := log (p.val + 1 : ℝ) / (p.val - 1 : ℝ)

/-- Infimum of the positive heights at exact relative degree `n`. -/
def infimum (p : Nat.Primes) (n : ℕ) : ℝ :=
  sInf (height '' {x : A | Nontorsion x ∧ relativeDegree p x = n})

def exceptFinite (p : Nat.Primes) (n : ℕ) (s : Finset A) : ℝ :=
  sInf (height '' {x : A | x ∉ s ∧ relativeDegree p x = n})

/-- The liminf at exact relative degree `n`, taken over the cofinite filter. -/
def essentialMinimum (p : Nat.Primes) (n : ℕ) : ℝ :=
  sSup (Set.range (exceptFinite p n))

/-- The same explicit interval contains both quantities. -/
def Claim.extrema_bounds : Prop :=
  ∀ (p : Nat.Primes) {n : ℕ}, 0 < n →
    let I := Set.Icc ((log p.val - n * log 2) / (n * (p.val + 1 : ℝ))) (cap p / n)
    infimum p n ∈ I ∧ essentialMinimum p n ∈ I

/-- As `p` runs over the primes, both the least possible nontorsion height
(infimum) and the first accumulation level (liminf over points) are
asymptotic to `log p / (n p)`, for any relative degrees `n = o(log p)`. -/
def Claim.relative_height_asymptotic : Prop :=
  ∀ (n : Nat.Primes → ℕ), (∀ p, 0 < n p) →
    Tendsto (fun p ↦ (n p : ℝ) / log p.val) cofinite (𝓝 0) →
    Tendsto (fun p ↦ n p * p.val * infimum p (n p) / log p.val) cofinite (𝓝 1) ∧
    Tendsto (fun p ↦ n p * p.val * essentialMinimum p (n p) / log p.val) cofinite (𝓝 1)

end TruthMines.Results.TotallyPadic
