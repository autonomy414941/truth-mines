module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Int.Defs

/-!
# Statements for Discrete Circle Filling Threshold

Declares the bipartite hull, square chains, arbitrary distance profiles, and the
six threshold claims (`Claim.minimum_small`, `Claim.minimum_seven`, `Claim.gap`,
`Claim.saving_iff`, `Claim.rational_saving_iff`, `Claim.profile_threshold`).
-/

@[expose] public section

namespace TruthMines.Results.DiscreteCircle

/-- Two consecutive integers, in either order. -/
def UnitStep (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a

def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x % 2 + ones n (x / 2)

/-- Distance to anchor `i`. Each of the first `i` bits contributes its
complement, and each remaining bit contributes its value. -/
def height : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, x, 0 => ones (n+1) x
  | n+1, x, i+1 => 1 - x % 2 + height n (x / 2) i

def Adj (n x y : ℕ) : Prop :=
  x < 2^n ∧ y < 2^n ∧ ∀ i ≤ n, UnitStep (height n x i) (height n y i)

/-- The first half of the rim turns the bits on in order. -/
def rise (i : ℕ) := 2^i - 1

/-- The second half turns them off in the same order. -/
def fall (n i : ℕ) := 2^n - 2^i

structure Square where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving Repr

def Square.valid (n : ℕ) (q : Square) : Prop :=
  Adj n q.a q.b ∧ Adj n q.b q.c ∧ Adj n q.c q.d ∧ Adj n q.d q.a

abbrev Weight := ℕ → ℕ → ℤ

def Skew (w : Weight) : Prop := ∀ x y, w x y = -w y x

def Square.value (w : Weight) (q : Square) : ℤ :=
  w q.a q.b + w q.b q.c + w q.c q.d + w q.d q.a

def segment (w : Weight) (p : ℕ → ℕ) (n : ℕ) : ℤ :=
  ((List.range n).map fun i ↦ w (p i) (p (i+1))).sum

def rim (w : Weight) (n : ℕ) : ℤ := segment w rise n + segment w (fall n) n

def total (w : Weight) (Q : List Square) : ℤ := (Q.map (Square.value w)).sum

def Fills (n m : ℕ) (Q : List Square) : Prop :=
  (∀ q ∈ Q, q.valid n) ∧ ∀ w, Skew w → total w Q = m * rim w n

def Possible (n m a : ℕ) : Prop := ∃ Q : List Square, Fills n m Q ∧ Q.length = a

def Minimum (n m a : ℕ) : Prop := Possible n m a ∧ ∀ b, Possible n m b → a ≤ b

/-- Twice the rational optimum is `b`. The second conjunct checks
the lower bound across all common denominators. -/
def RationalMinimumTwice (n b : ℕ) : Prop :=
  (∃ m a, 0 < m ∧ Possible n m a ∧ 2*a = m*b) ∧
  ∀ m a, 0 < m → Possible n m a → m*b ≤ 2*a

/-- Distance along a half-cycle. The distances from the opposite
half-cycle to the same anchors are `n` minus this value. -/
def along (i j : ℕ) := (i-j) + (j-i)

/-- No condition on the size of the vertex set or the heights.
Only finitely many labels occur in any one chain. -/
def ProfileFilling (n m a : ℕ) : Prop :=
  ∃ (d : ℕ → ℕ → ℕ) (u v : ℕ → ℕ) (Q : List Square),
    u n = v 0 ∧ v n = u 0 ∧
    (∀ x i, i < n → UnitStep (d x i) (d x (i+1))) ∧
    (∀ i ≤ n, ∀ j ≤ n, d (u i) j = along i j ∧ d (v i) j = n - along i j) ∧
    (∀ q ∈ Q, ∀ j ≤ n,
      UnitStep (d q.a j) (d q.b j) ∧ UnitStep (d q.b j) (d q.c j) ∧
      UnitStep (d q.c j) (d q.d j) ∧ UnitStep (d q.d j) (d q.a j)) ∧
    (∀ w, Skew w → total w Q = m * (segment w u n + segment w v n)) ∧
    Q.length = a

/-- On cycles through length twelve there is no saving at any multiplicity. -/
def Claim.minimum_small : Prop :=
  ∀ {n : ℕ}, n ≤ 6 → ∀ (m : ℕ), Minimum n m (m * n.choose 2)

/-- Exact optimum for every integral multiple of the 14-cycle. -/
def Claim.minimum_seven : Prop :=
  ∀ (m : ℕ), Minimum 7 m ((41 * m + 1) / 2)

/-- The gap at the 14-cycle is genuine even after minimizing over
all integral fillings. -/
def Claim.gap : Prop :=
  Minimum 7 1 21 ∧ RationalMinimumTwice 7 41

/-- For each `m ≥ 2`, the usual `m` times the triangular number can be
beaten precisely when the cycle has length at least fourteen. -/
def Claim.saving_iff : Prop :=
  ∀ {m : ℕ} (n : ℕ), 2 ≤ m → ((∃ a, Possible n m a ∧ a < m * n.choose 2) ↔ 7 ≤ n)

/-- Rational saving, quantifying over all positive common denominators. -/
def Claim.rational_saving_iff : Prop :=
  ∀ (n : ℕ), (∃ m a, 0 < m ∧ Possible n m a ∧ a < m * n.choose 2) ↔ 7 ≤ n

/-- The same threshold in terms of ordinary distance profiles to
consecutive anchors, without restricting the labels to the hull. -/
def Claim.profile_threshold : Prop :=
  ∀ {n m : ℕ}, 2 ≤ n → 2 ≤ m → ((∃ a, ProfileFilling n m a ∧ a < m * n.choose 2) ↔ 7 ≤ n)

end TruthMines.Results.DiscreteCircle
