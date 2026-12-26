module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.WellFoundedSet

/-!
# Statement: Minimum-Comparison Sorting Refractory-Island Penetration

Defines the comparison decision-tree model (`CompTree`, `CompTree.depth`, `CompTree.eval`,
`IsSortedFor`, `CompTree.Sorts`, `SortableIn`, `minSortingComparisons`, `fordJohnsonStep`,
`fordJohnsonComparisons`) and states the finite-`n` (`n = 89`) and infinite upper-refractory-endpoint
(`u_k + 4`) penetration theorems together with the open frontier questions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.MinimumComparisonSorting

/-- A binary comparison decision tree over `n` input positions `Fin n`.
At `branch leftIdx rightIdx ltTree gtTree`, the algorithm compares `v leftIdx < v rightIdx`;
at `leaf perm`, it outputs the sorted index permutation `perm`. -/
inductive CompTree (n : ℕ) where
  | leaf (perm : List (Fin n)) : CompTree n
  | branch (leftIdx rightIdx : Fin n) (ltTree gtTree : CompTree n) : CompTree n
  deriving DecidableEq, Repr

/-- Worst-case number of comparisons (height) of a comparison decision tree. -/
def CompTree.depth {n : ℕ} : CompTree n → ℕ
  | .leaf _ => 0
  | .branch _ _ ltTree gtTree => 1 + max ltTree.depth gtTree.depth

/-- Evaluate a comparison decision tree on an input valuation `v : Fin n → ℤ`. -/
def CompTree.eval {n : ℕ} : CompTree n → (Fin n → ℤ) → List (Fin n)
  | .leaf perm, _ => perm
  | .branch leftIdx rightIdx ltTree gtTree, v =>
      if v leftIdx < v rightIdx then ltTree.eval v else gtTree.eval v

/-- Output list `out` sorts valuation `v` when `out` is a permutation of `List.finRange n`
whose values under `v` are strictly increasing. -/
def IsSortedFor (n : ℕ) (v : Fin n → ℤ) (out : List (Fin n)) : Prop :=
  out.Perm (List.finRange n) ∧ out.Pairwise (fun a b => v a < v b)

/-- A comparison decision tree sorts `n` elements if it produces a strictly sorted
permutation of `0, ..., n - 1` on every injective valuation `v : Fin n → ℤ`. -/
def CompTree.Sorts {n : ℕ} (t : CompTree n) : Prop :=
  ∀ v : Fin n → ℤ, Function.Injective v → IsSortedFor n v (t.eval v)

/-- `n` distinct elements can be sorted in at most `c` worst-case comparisons. -/
def SortableIn (n c : ℕ) : Prop :=
  ∃ t : CompTree n, t.Sorts ∧ t.depth ≤ c

/-- Minimum worst-case number of comparisons $S(n)$ required to sort `n` distinct elements. -/
noncomputable def minSortingComparisons (n : ℕ) : ℕ :=
  sInf {c : ℕ | SortableIn n c}

/-- The single-step Ford–Johnson increment $\lceil \log_2(3k/4) \rceil$, expressed in integer
arithmetic as `Nat.clog 2 ((3 * k + 3) / 4)` for $k \ge 1$. -/
def fordJohnsonStep (k : ℕ) : ℕ :=
  Nat.clog 2 ((3 * k + 3) / 4)

/-- The Ford–Johnson merge-insertion comparison count
$F(n) = \sum_{k=1}^n \lceil \log_2(3k/4) \rceil$ (OEIS A001768). -/
def fordJohnsonComparisons (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, fordJohnsonStep k

/-- **Refractory-Island Penetration at $n = 89 = u_6 + 4$**:
$S(89) \le 456 < 457 = F(89)$, penetrating the $k = 6$ refractory island $[79, 89]$ around
$u_6 = 85$ below Schulte Mönting's (1981) and Bui & Thanh's (1985) sort-then-merge threshold
$u_6 + 5 = 90$. -/
def RefractoryIslandPenetrationAt89 : Prop :=
  minSortingComparisons 89 ≤ 456 ∧
  minSortingComparisons 89 + 1 ≤ fordJohnsonComparisons 89

/-- **Infinite Upper-Refractory-Endpoint Penetration ($u_k + 4$ for all $k = r + 5 \ge 6$)**:
for every $r \ge 1$ ($n = 89, 174, 345, 686, 1369, \dots$), iterated stride-two chain dilation of
unordered 4-element batch insertion proves
$S(\lfloor 2^{r + 7} / 3 \rfloor + 4) + 1 \le F(\lfloor 2^{r + 7} / 3 \rfloor + 4)$,
shrinking the upper refractory boundary above $u_k = \lfloor 4 \cdot 2^k / 3 \rfloor$ from
Schulte Mönting's (1981) sort-then-merge threshold $u_k + 5$ down to $u_k + 4$. -/
def RefractoryUpperEndpointPenetration : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    minSortingComparisons (2 ^ (r + 7) / 3 + 4) + 1 ≤
      fordJohnsonComparisons (2 ^ (r + 7) / 3 + 4)

/-- **Smallest Open Value $S(23)$**:
Does sorting $23$ distinct elements require only $\lceil \log_2(23!) \rceil = 75$ worst-case
comparisons, or is $S(23) = F(23) = 76$? -/
def MinSortingComparisons23Eq75 : Prop :=
  minSortingComparisons 23 = 75

/-- **Optimality of Ford–Johnson Below $n = 26$**:
Does Ford–Johnson merge-insertion achieve the exact worst-case minimum comparison count
$S(n) = F(n)$ for every $n \le 25$ (i.e. $S(23) = 76$, $S(24) = 81$, $S(25) = 86$)? -/
def FordJohnsonOptimalBelow26 : Prop :=
  ∀ n : ℕ, n ≤ 25 → minSortingComparisons n = fordJohnsonComparisons n

/-- **Exact Value of $S(26)$**:
Since $\lceil \log_2(26!) \rceil = 89$ and Sager (2026) established $S(26) \le 90 < F(26) = 91$,
is the exact optimal comparison count $S(26) = 90$, or can $26$ elements be sorted in $89$
comparisons? -/
def MinSortingComparisons26Eq90 : Prop :=
  minSortingComparisons 26 = 90

end TruthMines.MinimumComparisonSorting

namespace TruthMines.Results.MinimumComparisonSorting.Claim

open TruthMines.MinimumComparisonSorting

/-- Refractory-island penetration at `n = 89 = u_6 + 4` (`S(89) ≤ 456 < 457 = F(89)`). -/
def refractoryIslandPenetrationAt89 : Prop :=
  RefractoryIslandPenetrationAt89

/-- Infinite upper-refractory-endpoint penetration (`u_k + 4` for all `k = r + 5 ≥ 6`). -/
def refractoryUpperEndpointPenetration : Prop :=
  RefractoryUpperEndpointPenetration

end TruthMines.Results.MinimumComparisonSorting.Claim
