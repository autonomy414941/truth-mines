module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Card

/-!
# Statements for Openly Disjoint Cycles in Regular Digraphs

Defines finite simple digraphs (`Digraph`), regularity (`Digraph.IsRegular`), directed cycles
through a vertex (`Digraph.CycleThrough`), openly disjoint cycle bounds (`Digraph.CycleBound`),
Seymour's number `seymourNumber r`, the uncapped transitive-chain parameter definitions
(`uncappedDegree`, `uncappedBound`, `AdmissibleUncapped`), and the sharp quartic asymptotic
constant `quarticConstant`, together with the two settled headline claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.OpenlyDisjointCycles

/-- A digraph without loops and without parallel arcs. -/
structure Digraph (V : Type*) where
  /-- `Adj u w` says that there is an arc from `u` to `w`. -/
  Adj : V → V → Prop
  loopless : ∀ v, ¬Adj v v

namespace Digraph

variable {V : Type*}

/-- Every vertex has exactly `r` out-neighbours and exactly `r` in-neighbours. `Set.ncard` is `0`
for an infinite set, so this is the intended notion only when `V` is finite. -/
def IsRegular (D : Digraph V) (r : ℕ) : Prop :=
  ∀ v, {w | D.Adj v w}.ncard = r ∧ {u | D.Adj u v}.ncard = r

/-- `D.Closes v u l` says that `u → l₁ → ⋯ → lₖ → v` is a walk of `D`, where `l = [l₁, …, lₖ]`. -/
def Closes (D : Digraph V) (v : V) : V → List V → Prop
  | u, [] => D.Adj u v
  | u, w :: l => D.Adj u w ∧ D.Closes v w l

/-- A directed cycle through `v`. The list `inner` holds its other vertices in order; it is not
empty because `D` has no loops. -/
structure CycleThrough (D : Digraph V) (v : V) where
  /-- The vertices of the cycle other than `v`, in the order in which the cycle visits them. -/
  inner : List V
  nodup : inner.Nodup
  notMem : v ∉ inner
  closes : D.Closes v v inner

/-- Cycles through `v` that pairwise share only `v` number at most `t`, for every vertex `v`. -/
def CycleBound (D : Digraph V) (t : ℕ) : Prop :=
  ∀ (v : V) (cs : List (D.CycleThrough v)),
    cs.Pairwise (fun a b => a.inner.Disjoint b.inner) → cs.length ≤ t

end Digraph

/-- The number `c_r` of Seymour's problem: the least `t` such that some finite nonempty
`r`-regular digraph has at most `t` openly disjoint cycles through each vertex. -/
noncomputable def seymourNumber (r : ℕ) : ℕ :=
  sInf {t | ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (D : Digraph V),
    D.IsRegular r ∧ D.CycleBound t}

/-- Recursive triangular sum `0 + 1 + 2 + ⋯ + m = m(m + 1) / 2`. -/
def triStep : ℕ → ℕ
  | 0 => 0
  | m + 1 => triStep m + (m + 1)

/-- Regularity degree `r = l(l + 1) / (2b)` of `D*(b, l)`. -/
def uncappedDegree (b l : ℕ) : ℕ :=
  l * (l + 1) / (2 * b)

/-- Number of head vertices per side `k = r - l` in `D*(b, l)`. -/
def uncappedHeads (b l : ℕ) : ℕ :=
  uncappedDegree b l - l

/-- Half the number of sides per stage `p = ⌈l / (2b)⌉` in `D*(b, l)`. -/
def uncappedHalfSides (b l : ℕ) : ℕ :=
  (l + 2 * b - 1) / (2 * b)

/-- Total joints per stage `G = 2 b p` in `D*(b, l)`. -/
def uncappedJoints (b l : ℕ) : ℕ :=
  2 * b * uncappedHalfSides b l

/-- Total own-chain-to-head arcs per side `A = (l - b)(l - b + 1) / 2`. -/
def uncappedOwnArcs (b l : ℕ) : ℕ :=
  triStep (l - b)

/-- Upper bound `⌈A / k⌉` on the number of own-chain vertices pointing to any single head. -/
def uncappedHeadOwnIn (b l : ℕ) : ℕ :=
  (uncappedOwnArcs b l + uncappedHeads b l - 1) / uncappedHeads b l

/-- Certified cycle-separator bound `t*(b, l) = max(k + b + ⌈A / k⌉, k + 2b, G)` for `D*(b, l)`. -/
def uncappedBound (b l : ℕ) : ℕ :=
  max (max (uncappedHeads b l + b + uncappedHeadOwnIn b l) (uncappedHeads b l + 2 * b))
    (uncappedJoints b l)

/-- Admissibility predicates for the uncapped transitive-chain digraph `D*(b, l)`. -/
structure AdmissibleUncapped (b l : ℕ) : Prop where
  b_pos : 0 < b
  two_b_le_l : 2 * b ≤ l
  dvd_deg : 2 * b ∣ l * (l + 1)
  lb_le_heads : l - b ≤ uncappedHeads b l

/-- The asymptotic rational envelope `Φ(w) = (w⁴ + 4 w³ - 2 w² + 4 w + 1) / (8 w)` of `D*(b, l)`,
parameterized by `w = 1 - 2 b / l ∈ (0, 1)`. -/
noncomputable def quarticEnvelope (w : ℝ) : ℝ :=
  (w ^ 4 + 4 * w ^ 3 - 2 * w ^ 2 + 4 * w + 1) / (8 * w)

/-- The sharp asymptotic constant `C* = inf_{w ∈ (0, 1)} Φ(w)` of `D*(b, l)`. -/
noncomputable def quarticConstant : ℝ :=
  sInf (quarticEnvelope '' Set.Ioo (0 : ℝ) 1)

/-- **Upper Bounds Below `5/6` for Seymour's Openly Disjoint Cycles Number `c_r`**:
non-vacuity `c_r ≥ 1` (`r ≥ 1`), `c_10 ≤ 8`, `c_27 ≤ 21`, and the all-degree bounds
`c_r ≤ 8 ⌈r / 10⌉`, `c_r ≤ 21 ⌈r / 27⌉`, and `9 c_r ≤ 7 r + 182`. -/
def Claim.openlyDisjointCyclesSevenNinthsBound : Prop :=
  (∀ r : ℕ, 0 < r → 0 < seymourNumber r) ∧
  seymourNumber 10 ≤ 8 ∧
  seymourNumber 27 ≤ 21 ∧
  (∀ r : ℕ, seymourNumber r ≤ 8 * ((r + 9) / 10)) ∧
  (∀ r : ℕ, seymourNumber r ≤ 21 * ((r + 26) / 27)) ∧
  (∀ r : ℕ, 9 * seymourNumber r ≤ 7 * r + 182)

/-- **Sub-`(3 - √5)` Quartic Asymptotic Upper Bound `C* ≈ 0.7618195944` for Openly Disjoint Cycles
in Regular Digraphs**: symbolic verification of the infinite uncapped transitive-chain regular
digraph family `D*(b, l)` (`2 b r = l(l + 1)`), proving `50000 c_r ≤ 38091 r + 60952450000` for all
`r`, `limsup_{r → ∞} c_r / r ≤ C*` with `0.761819594 < C* < 0.761819595 < 3 - √5`, and strict
family optimality `C* < t*(b, l) / r(b, l)` across all admissible `(b, l)`. -/
def Claim.openlyDisjointCyclesQuarticAsymptoticBound : Prop :=
  (∀ b l : ℕ, AdmissibleUncapped b l →
    seymourNumber (uncappedDegree b l) ≤ uncappedBound b l) ∧
  (∀ b l : ℕ, AdmissibleUncapped b l →
    quarticConstant < (uncappedBound b l : ℝ) / (uncappedDegree b l : ℝ)) ∧
  ((761819594 / 1000000000 : ℝ) < quarticConstant ∧
    quarticConstant < (761819595 / 1000000000 : ℝ) ∧
    (38091 / 50000 : ℝ) < 3 - Real.sqrt 5) ∧
  (seymourNumber 34 ≤ 27 ∧ seymourNumber 58 ≤ 45 ∧ seymourNumber 99 ≤ 76 ∧
    seymourNumber 342 ≤ 261 ∧ seymourNumber 1600180 ≤ 1219049) ∧
  (∀ r : ℕ, 38 * seymourNumber r ≤ 29 * r + 9889) ∧
  (∀ r : ℕ, 50000 * seymourNumber r ≤ 38091 * r + 60952450000) ∧
  (∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    (seymourNumber r : ℝ) / (r : ℝ) < quarticConstant + ε)

end TruthMines.Results.OpenlyDisjointCycles
