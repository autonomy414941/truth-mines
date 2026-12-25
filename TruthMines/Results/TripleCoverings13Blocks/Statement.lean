module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

/-!
# Statements for Thirteen-Block Triple-Covering Density Bounds and `C(2k - c, k, 3) = 14`

Declares triple coverings `IsTripleCovering`, the covering number `coveringNumber3`, three-wise
intersecting support families, label loads, feasible/positive/normalized weightings, the
capacity-11 and capacity-12 reduction predicates, and the formally settled claims (`Claim.*`).
-/

@[expose] public section

namespace TruthMines.Results.TripleCoverings13Blocks

open Finset

/-- A family of `b` blocks of size `k` in `Fin v` covers all triples when every block has
cardinality `k` and every `3`-element subset of `Fin v` lies in at least one block. -/
def IsTripleCovering (v k b : ℕ) (blocks : Fin b → Finset (Fin v)) : Prop :=
  (∀ j : Fin b, (blocks j).card = k) ∧
    ∀ T : Finset (Fin v), T.card = 3 → ∃ j : Fin b, T ⊆ blocks j

/-- The covering number `C(v, k, 3)`: the least `b` admitting a triple covering of `Fin v`
by `k`-element blocks. -/
noncomputable def coveringNumber3 (v k : ℕ) : ℕ :=
  sInf {b : ℕ | ∃ blocks : Fin b → Finset (Fin v), IsTripleCovering v k b blocks}

/-- A family `S` of subsets of `Fin 13` is three-wise intersecting if every three (not necessarily
distinct) members of `S` share a common label in `Fin 13`. -/
def IsThreeWiseIntersecting (S : Finset (Finset (Fin 13))) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, (a ∩ b ∩ c).Nonempty

/-- The total weight assigned to supports in `S` that contain label `i`. -/
def labelLoad (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ) (i : Fin 13) : ℝ :=
  ∑ s ∈ S.filter (i ∈ ·), w s

/-- A weighting `w` on `S` is feasible at capacity `K` if all weights on `S` are nonnegative and
each of the thirteen labels has total load at most `K`. -/
def IsFeasibleWeighting (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ) (K : ℝ) : Prop :=
  (∀ s ∈ S, 0 ≤ w s) ∧ ∀ i : Fin 13, labelLoad S w i ≤ K

/-- The incidence map argument only requires positive weights, with no density threshold. -/
structure PositiveWeighting (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ)
    (M k : ℝ) : Prop where
  threeWise : IsThreeWiseIntersecting S
  pos : ∀ s ∈ S, 0 < w s
  sum_eq : ∑ s ∈ S, w s = M
  load_le : ∀ i : Fin 13, labelLoad S w i ≤ k

/-- Positive weighting in the range needed for the degree and pair counts. -/
structure WeightingAt (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ)
    (M k : ℝ) : Prop where
  threeWise : IsThreeWiseIntersecting S
  pos : ∀ s ∈ S, 0 < w s
  sum_eq : ∑ s ∈ S, w s = M
  load_le : ∀ i : Fin 13, labelLoad S w i ≤ k
  lower : 12 ≤ k
  upper : k ≤ 27 / 2
  mass : 2 * k - 1 ≤ M

namespace SupportLinks

abbrev Support := Finset (Fin 13)
abbrev Family := Finset Support

/-- The exact normalized instance tested by the finite verifiers. -/
def Compressed (S : Family) (w : Support → ℝ) : Prop :=
  S.card ≤ 13 ∧ PositiveWeighting S w 21 11

end SupportLinks

namespace SupportPrices

abbrev Support := Finset (Fin 13)
abbrev Family := Finset Support

/-- `H` consists of the heavies and `R` of its degree-seven rows.
There can be at most one exceptional row, necessarily of degree eight. -/
structure Profile (H R : Family) (w : Support → ℝ) : Prop where
  lower : 10 + (H.card : ℝ) < ∑ s ∈ H, w s
  regular : 2 * (H.card : ℝ) + 2 < ∑ s ∈ R, w s
  cases : (R = H ∧ 5 ≤ H.card ∧ H.card ≤ 7) ∨
    (4 ≤ R.card ∧ R.card ≤ 5 ∧ ∃ x, x ∉ R ∧ x.card = 8 ∧ H = insert x R)

end SupportPrices

/-- Every three-wise intersecting support family on thirteen labels with per-label load at most
`K > 0` has total weight strictly below `(52 / 27) * K`. -/
def Claim.fractional13BlockObstruction : Prop :=
  ∀ (S : Finset (Finset (Fin 13))) (w : Finset (Fin 13) → ℝ) (K : ℝ),
    IsThreeWiseIntersecting S →
    IsFeasibleWeighting S w K →
    0 < K →
    ∑ s ∈ S, w s < (52 : ℝ) / 27 * K

/-- For all integers `c ≥ 2` and `k` with `27 * c ≤ 2 * k`, the triple-covering number
`C(2k - c, k, 3)` (`coveringNumber3 (2 * k - c) k`) equals `14`. -/
def Claim.coveringNumber3_2kMinusC_eq_14 : Prop :=
  ∀ c k : ℕ, 2 ≤ c → 27 * c ≤ 2 * k → coveringNumber3 (2 * k - c) k = 14

/-- The triple-covering number `C(79, 41, 3)` (`coveringNumber3 79 41`) equals `14`. -/
def Claim.coveringNumber3_79_41 : Prop :=
  coveringNumber3 79 41 = 14

/-- The triple-covering number for 77 points and blocks of size 40. -/
def Claim.coveringNumber3_77_40 : Prop :=
  coveringNumber3 77 40 = 14

/-- At capacity `K`, a three-wise intersecting family on thirteen labels has total weight at most
`25 * K / 13`. -/
def Claim.fractional_density_le : Prop :=
  ∀ {S : Finset (Finset (Fin 13))} {w : Finset (Fin 13) → ℝ} {K : ℝ},
    IsThreeWiseIntersecting S → IsFeasibleWeighting S w K → 0 < K →
    13 * (∑ s ∈ S, w s) ≤ 25 * K

/-- Exact triple-covering number `C(2k - c, k, 3) = 14` for all offsets `c ≥ 2` and `k > 13 * c`. -/
def Claim.coveringNumber3_eq_14_of_offset : Prop :=
  ∀ {c k : ℕ}, 2 ≤ c → 13 * c < k → coveringNumber3 (2 * k - c) k = 14

/-- A violation of `23 * K ≥ 12 * ∑ w s` at any positive capacity reduces to a compressed profile
at capacity twelve. -/
def Claim.supportPrices_reduction : Prop :=
  ∀ {S : SupportPrices.Family} {w : SupportPrices.Support → ℝ} {K : ℝ},
    IsThreeWiseIntersecting S →
    IsFeasibleWeighting S w K →
    0 < K →
    23 * K < 12 * ∑ s ∈ S, w s →
    ∃ (T : SupportPrices.Family) (v : SupportPrices.Support → ℝ) (m : ℝ),
      23 < m ∧ T.card ≤ 13 ∧ WeightingAt T v m 12 ∧
      let H := T.filter fun s => 1 < v s
      SupportPrices.Profile H (H.filter fun s => s.card = 7) v

/-- Conditional on the finite capacity-11 compressed exclusion, `C(2k - c, k, 3) = 14` for all
`c ≥ 2` and `11 * c ≤ k`. -/
def Claim.supportLinks_offset_of_exclusion : Prop :=
  (∀ T v, ¬ SupportLinks.Compressed T v) →
    ∀ {c k : ℕ}, 2 ≤ c → 11 * c ≤ k → coveringNumber3 (2 * k - c) k = 14

end TruthMines.Results.TripleCoverings13Blocks
