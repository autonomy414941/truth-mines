module

public import TruthMines.Core.Combinatorics.CancellativeFamily
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Topology.Basic

/-!
# Statement: Growth rate of uniform cancellative pairs

Specification for `finite_bounds` and `uniform_rate`, determining the
asymptotic growth rate of Janzer's cₖ(n) for k-uniform cancellative pairs.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Density

open Finset
open TruthMines.Core.Combinatorics.CancellativeFamily
open scoped Classical

def pairs (n k : ℕ) :=
  let L := ((univ : Finset (Fin n)).powersetCard k).powerset
  (L ×ˢ L).filter fun z ↦ Decodes z.1 z.2 ∧ Decodes z.2 z.1

/-- Janzer's cₖ(n), the maximum product for k-uniform cancellative pairs. -/
def maximum (n k : ℕ) := (pairs n k).sup fun z ↦ z.1.card * z.2.card

end TruthMines.Cancellative.Density

namespace TruthMines.Results.CancellativeDensity

open Filter Real Topology TruthMines.Cancellative.Density

def Claim.finite_bounds : Prop :=
  ∀ {n k : ℕ}, 0 < n → 2*k ≤ n →
    let p := (k:ℝ)/n
    let R := 2 * (binEntropy p - p*log 2)
    R - 2*log (4*((n:ℝ)+1))/n ≤ log (maximum n k)/n ∧ log (maximum n k)/n ≤ R

/-- Sharp exponential rate of the maximum product. -/
def Claim.uniform_rate : Prop :=
  ∀ (k : ℕ → ℕ) {p : ℝ}, (∀ᶠ n in atTop, 2*k n ≤ n) →
    Tendsto (fun n ↦ (k n : ℝ)/n) atTop (𝓝 p) →
    Tendsto (fun n ↦ log (maximum n (k n))/n) atTop
      (𝓝 (2*(binEntropy p - p*log 2)))

end TruthMines.Results.CancellativeDensity
