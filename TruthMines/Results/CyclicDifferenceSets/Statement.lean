module

public import Mathlib.Data.ZMod.Basic
public import TruthMines.Results.CyclicDifferenceSets.Statement.Certificates

/-!
# Statements for Cyclic Difference Sets Excluded by Quotient Moments

Defines difference sets (`mixed`, `IsDifferenceSet`) and closed `Claim.*` propositions ruling out
2,225 distinct cyclic difference set parameter triples via quotient moments and prime-order
multipliers.
-/

@[expose] public section

namespace TruthMines.Results.CyclicDifferenceSets

/-- Count of pairs `(x, y)` in `D` with `f x - y = t`, i.e., `f x - t ∈ D`. -/
def mixed {G : Type*} [AddCommGroup G] [DecidableEq G] (D : Finset G) (f : G → G) (t : G) : ℕ :=
  (D.filter fun x => f x - t ∈ D).card

/-- A `k`-set with every nonzero difference occurring exactly `l` times. -/
structure IsDifferenceSet {G : Type*} [AddCommGroup G] [DecidableEq G]
    (D : Finset G) (k l : ℕ) : Prop where
  card : D.card = k
  diff : ∀ t : G, t ≠ 0 → mixed D id t = l

/-! ## Claims -/

/-- Each of the 2,225 listed parameter triples is impossible in the cyclic group. -/
def Claim.no_cyclic_difference_set : Prop :=
  ∀ {v k l : ℕ}, (v, k, l) ∈ parameters →
    ¬ ∃ D : Finset (ZMod v), IsDifferenceSet D k l

def Claim.no_cyclic_3991 : Prop := ¬ ∃ D : Finset (ZMod 3991), IsDifferenceSet D 1330 443
def Claim.no_cyclic_5317 : Prop := ¬ ∃ D : Finset (ZMod 5317), IsDifferenceSet D 1329 332
def Claim.no_cyclic_6231 : Prop := ¬ ∃ D : Finset (ZMod 6231), IsDifferenceSet D 1246 249
def Claim.no_cyclic_6245 : Prop := ¬ ∃ D : Finset (ZMod 6245), IsDifferenceSet D 1561 390
def Claim.no_cyclic_6559 : Prop := ¬ ∃ D : Finset (ZMod 6559), IsDifferenceSet D 1093 182
def Claim.no_cyclic_6799 : Prop := ¬ ∃ D : Finset (ZMod 6799), IsDifferenceSet D 2266 755
def Claim.no_cyclic_10587 : Prop := ¬ ∃ D : Finset (ZMod 10587), IsDifferenceSet D 5293 2646
def Claim.parameters_nodup : Prop := parameters.Nodup
def Claim.parameters_length : Prop := parameters.length = 2225
def Claim.hadamard_length : Prop := hadamardParameters.length = 1015
def Claim.hadamard_below_length : Prop :=
  (hadamardParameters.filter fun p => p.1 < 100000).length = 154
def Claim.gap_count : Prop := (certificates.filter Certificate.gap).length = 1999
def Claim.higher_gap_count : Prop :=
  (certificates.filter fun c => c.gap && 0 < c.b).length = 543
def Claim.parity_count : Prop :=
  (certificates.filter fun c => !c.gap && c.parityGap).length = 24
def Claim.spacing_count : Prop :=
  (certificates.filter fun c => !c.gap && !c.parityGap && c.spacingGap).length = 202
def Claim.orbit_count_comparison : Prop := certificates.all admitsOrbitCounts = true
def Claim.admissible_parameters : Prop :=
  (parameters.all fun p => decide (2 < p.2.1 ∧ 2*p.2.1 < p.1 ∧ p.1 < 750000 ∧
    2 < p.2.1 - p.2.2 ∧ p.2.1 * (p.2.1-1) = p.2.2 * (p.1-1))) = true

end TruthMines.Results.CyclicDifferenceSets
