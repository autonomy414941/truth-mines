module

public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Statements for Upper and Lower Bounds on the Sidon Reciprocal Sum (Distinct Distance Constant)
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SidonDistinctDistanceConstant

/-- A subset `S ⊆ ℕ` is a **positive Sidon set** (`B₂`-sequence) if every element is at least `1`
and ordered pairwise sums `a + b` (`a ≤ b`) uniquely determine `(a, b)`. -/
def IsPositiveSidonSet (S : Set ℕ) : Prop :=
  (∀ s ∈ S, 1 ≤ s) ∧
  ∀ ⦃a b c d : ℕ⦄, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    a ≤ b → c ≤ d → a + b = c + d → a = c ∧ b = d

/-- Finite-set specialization of `IsPositiveSidonSet`. -/
def IsPositiveSidonFinset (F : Finset ℕ) : Prop :=
  IsPositiveSidonSet (F : Set ℕ)

/-- Reciprocal sum `∑'_{s ∈ S} 1 / s` of a subset `S ⊆ ℕ`. -/
noncomputable def sidonReciprocalSum (S : Set ℕ) : ℝ :=
  ∑' s : S, (1 : ℝ) / (s.1 : ℝ)

/-- Finite reciprocal sum `∑_{s ∈ F} 1 / s` of a `Finset ℕ`. -/
noncomputable def finsetReciprocalSum (F : Finset ℕ) : ℝ :=
  ∑ s ∈ F, (1 : ℝ) / (s : ℝ)

/-- The **Distinct Distance Constant** (`DDC` / `S(B₂)`): the supremum of `∑'_{s ∈ S} 1 / s`
over all positive Sidon sets `S ⊆ ℕ⁺`. -/
noncomputable def distinctDistanceConstant : ℝ :=
  sSup { x : ℝ | ∃ S : Set ℕ, IsPositiveSidonSet S ∧ x = sidonReciprocalSum S }

/-- Infinite doubling completion `K ∪ { 2^m * top | m ≥ 1 }` of a finite set `K` above `top`. -/
def doublingCompletion (K : Finset ℕ) (top : ℕ) : Set ℕ :=
  (K : Set ℕ) ∪ { n : ℕ | ∃ m : ℕ, 1 ≤ m ∧ n = 2 ^ m * top }

/-- Lower bound `2.161546498 = 2161546498 / 10^9 < distinctDistanceConstant`. -/
def Claim.distinctDistanceConstant_gt_beam_bound : Prop :=
  (2161546498 : ℝ) / 1000000000 < distinctDistanceConstant

/-- Certified rational upper bound `distinctDistanceConstant ≤ 2183998999999 / 10^{12}`. -/
def Claim.distinctDistanceConstant_le_certified_bound : Prop :=
  distinctDistanceConstant ≤ (2183998999999 : ℝ) / (1000000000000 : ℝ)

/-- Sharpened upper bound `distinctDistanceConstant < 273 / 125 = 2.184`. -/
def Claim.distinctDistanceConstant_lt_273_div_125 : Prop :=
  distinctDistanceConstant < (273 : ℝ) / 125

/-- Two-sided certified enclosure `2161546498 / 10^9 < DDC ≤ 2183998999999 / 10^{12}`. -/
def Claim.distinctDistanceConstant_certified_enclosure : Prop :=
  (2161546498 : ℝ) / 1000000000 < distinctDistanceConstant ∧
    distinctDistanceConstant ≤ (2183998999999 : ℝ) / (1000000000000 : ℝ)

/-- Universal summability and uniform upper bound for every positive Sidon set `S ⊆ ℕ⁺`. -/
def Claim.summable_and_sidonReciprocalSum_le : Prop :=
  ∀ {S : Set ℕ}, IsPositiveSidonSet S →
    Summable (fun s : S => (1 : ℝ) / (s.1 : ℝ)) ∧
      sidonReciprocalSum S ≤ (2183998999999 : ℝ) / (1000000000000 : ℝ)

/-- Equivalence of `distinctDistanceConstant` with the supremum over finite positive Sidon sets. -/
def Claim.distinctDistanceConstant_eq_sSup_finset : Prop :=
  distinctDistanceConstant =
    sSup { x : ℝ | ∃ F : Finset ℕ, IsPositiveSidonFinset F ∧ x = finsetReciprocalSum F }

/-- Infinite doubling completion of any nonempty finite positive Sidon set is an infinite positive
Sidon set. -/
def Claim.isPositiveSidonSet_doublingCompletion : Prop :=
  ∀ {K : Finset ℕ}, IsPositiveSidonFinset K → ∀ (hne : K.Nonempty),
    IsPositiveSidonSet (doublingCompletion K (K.max' hne)) ∧
      (doublingCompletion K (K.max' hne)).Infinite

/-- Reciprocal sum identity for the infinite doubling completion of a finite positive Sidon set. -/
def Claim.sidonReciprocalSum_doublingCompletion : Prop :=
  ∀ {F : Finset ℕ}, IsPositiveSidonFinset F → ∀ (hne : F.Nonempty),
    sidonReciprocalSum (doublingCompletion F (F.max' hne)) =
      finsetReciprocalSum F + 1 / (F.max' hne : ℝ)

end TruthMines.Results.SidonDistinctDistanceConstant
