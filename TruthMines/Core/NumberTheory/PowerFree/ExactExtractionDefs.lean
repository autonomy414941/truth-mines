module

public import TruthMines.Core.NumberTheory.PowerFree.EulerSieve

/-!
# Exact power-factor extraction and its sieve mass

Definitions for the full prime-power extraction of a nonzero integer value
and its inclusion-exclusion density. These are the original definitions
used in the integral and rational twist counting proofs.
-/

@[expose] public noncomputable section

open Polynomial Real Finset
open scoped Classical

namespace TruthMines.Core.NumberTheory.PowerFree

/-- The nonzero integer of absolute value `a` has maximal k-th power divisor `y^k`. -/
def Exact (k y a : ℕ) : Prop :=
  a ≠ 0 ∧ y^k ∣ a ∧ ∀ p : Nat.Primes, ¬(y*p.val)^k ∣ a

/-- Number of extractions of a given size on [0,N). -/
def extracted (F : ℤ[X]) (k N y : ℕ) :=
  #((range N).filter (fun n => Exact k y (value F n)))

/-- The inclusion-exclusion series for the exact extraction density. -/
def mass (F : ℤ[X]) (k y : ℕ) : ℝ :=
  ∑' s : Finset Nat.Primes, (-1 : ℝ)^#s * frequency F k (y * modulus s)

end TruthMines.Core.NumberTheory.PowerFree
