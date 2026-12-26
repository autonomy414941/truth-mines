module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Statements for the sharp exponential rate for circulants and additive bases
-/

@[expose] public section

open Finset Filter

namespace TruthMines.Results.CirculantBases

def sign {b : ℕ} (i : Fin b) : ℤ := if i.val = 0 then 1 else -1

/-- All residues are signed sums of exactly k labels with distinct indices. -/
def Restricted (k b w : ℕ) {ι : Type} (a : ι → ZMod w) : Prop :=
  ∀ x : ZMod w, ∃ (e : Fin k ↪ ι) (s : Fin k → Fin b),
    ∑ i, (sign (s i) : ZMod w) * a (e i) = x

/-- An additive basis with at most d elements. For b = 2 it must be
symmetric. Zero is allowed and counts towards the budget if present. -/
def HasBasis (k b d n : ℕ) : Prop :=
  ∃ S : Finset (ZMod n), #S ≤ d ∧ (b = 2 → ∀ x ∈ S, -x ∈ S) ∧
    ∀ x : ZMod n, ∃ y : Fin k → ZMod n, (∀ i, y i ∈ S) ∧ ∑ i, y i = x

/-- An interval covered with exactly k summands from at most d
nonnegative denominations. A zero denomination, if used, costs one. -/
def Stamps (k d n : ℕ) : Prop :=
  ∃ S : Finset ℕ, #S ≤ d ∧ ∀ x ≤ n,
    ∃ y : Fin k → ℕ, (∀ i, y i ∈ S) ∧ ∑ i, y i = x

/-- A step may be zero, so this expresses reachability in at most k steps
when S contains zero. Translation invariance reduces all pairs to one source. -/
def Reaches {n : ℕ} (k : ℕ) (S : Finset (ZMod n)) :=
  ∀ x : ZMod n, ∃ y : Fin k → ZMod n, (∀ i, y i ∈ S) ∧ ∑ i, y i = x

/-- S consists of the d generators together with zero, a null step.
For b = 2 the graph is undirected. For b = 1 it has a non-reversible arc. -/
def Circulant (k b d n : ℕ) : Prop :=
  ∃ S : Finset (ZMod n), 0 ∈ S ∧ #S = d+1 ∧
    ((∀ x ∈ S, -x ∈ S) ↔ b = 2) ∧ Reaches k S ∧ ¬ Reaches (k-1) S

/-- Construction at *all* sufficiently large budgets, for each fixed order.
Choose b = 1 for an unrestricted basis or b = 2 for a symmetric basis. -/
def Claim.factorial_bound : Prop :=
  ∀ {b k : ℕ}, 0 < k → 1 ≤ b → b ≤ 2 →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ n : ℕ, 0 < n ∧ HasBasis k b d n ∧
      d ^ k ≤ 128 * b * k ^ 2 * k.factorial * n

/-- The interval version, again for every sufficiently large budget.
Here k+1 is the number of stamps. -/
def Claim.postage_bound : Prop :=
  ∀ {k : ℕ}, 0 < k →
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ N : ℕ, 0 < N ∧ Stamps (k+1) d N ∧
      d^(k+1) ≤ 2048*k^2*(k+1).factorial*N

/-- For each fixed diameter at least two, every sufficiently large
degree occurs, with order within a polynomial factor of counting. -/
def Claim.circulant_bound : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ (b : ℕ),
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ N : ℕ, 0 < N ∧ Circulant (k+1) b d N ∧
      d^(k+1) ≤ 4096*k^2*(k+1).factorial*N

/-- Every sufficiently large target N admits both a symmetric basis
modulo N and a postage basis through N, each within the given budget. -/
def Claim.prescribed_bound : Prop :=
  ∀ {k : ℕ}, 0 < k →
    ∀ᶠ N : ℕ in atTop, ∃ d : ℕ, HasBasis (k+1) 2 d N ∧ Stamps (k+1) d N ∧
      d^(k+1) ≤ 16384*k^2*(k+1).factorial*N

/-- Both the directed and symmetric versions have sharp constant e.
The threshold in d can depend on k. -/
def Claim.cyclic_rate : Prop :=
  ∀ {c : ℝ}, 0 < c → c < Real.exp 1 →
    ∀ {b : ℕ}, 1 ≤ b → b ≤ 2 →
    ∀ᶠ k : ℕ in atTop, ∀ᶠ d : ℕ in atTop,
      (∃ n : ℕ, 0 < n ∧ HasBasis k b d n ∧ (c * d / k)^k ≤ (n : ℝ)) ∧
      (∀ n : ℕ, 0 < n → HasBasis k b d n → (n : ℝ) ≤ (Real.exp 1 * d / k)^k)

/-- The same sharp constant for covering an initial interval of integers.
The construction charges one denomination for zero. The upper bound
allows zero for free, so also applies to sums of at most k stamps. -/
def Claim.postage_rate : Prop :=
  ∀ {c : ℝ}, 0 < c → c < Real.exp 1 →
    ∀ᶠ k : ℕ in atTop, ∀ᶠ d : ℕ in atTop,
      (∃ N : ℕ, Stamps k d N ∧ (c * d / k)^k ≤ (N : ℝ)) ∧
      (∀ N : ℕ, Stamps k (d+1) N → (N : ℝ) ≤ (Real.exp 1 * d / k)^k)

/-- For undirected (b = 2) and directed (b = 1) circulants, the
normalized exponential rate for exact diameter and degree is e. -/
def Claim.circulant_rate : Prop :=
  ∀ {c : ℝ}, 0 < c → c < Real.exp 1 → ∀ (b : ℕ),
    ∀ᶠ k : ℕ in atTop, ∀ᶠ d : ℕ in atTop,
      (∃ n : ℕ, 0 < n ∧ Circulant k b d n ∧ (c * d / k)^k ≤ (n : ℝ)) ∧
      (∀ n : ℕ, 0 < n → Circulant k b d n → (n : ℝ) ≤ (Real.exp 1 * d / k)^k)

/-- The optimal exponential scale also holds with the target prescribed.
The converse holds for every budget covering either target, even without
the symmetry restriction and allowing a free zero denomination. -/
def Claim.prescribed_rate : Prop :=
  ∀ {c : ℝ}, 0 < c → c < Real.exp 1 →
    ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      (∃ d : ℕ, HasBasis k 2 d N ∧ Stamps k d N ∧ (c * d / k)^k ≤ (N : ℝ)) ∧
      (∀ d : ℕ, HasBasis k 1 (d+1) N ∨ Stamps k (d+1) N → (N : ℝ) ≤ (Real.exp 1 * d / k)^k)

end TruthMines.Results.CirculantBases
