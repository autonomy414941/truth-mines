module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Generalized modular gates and the switching parameters
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

abbrev Point (n : ℕ) := Finset (Fin n)

variable {n s m : ℕ}

/-- A generalized bottom gate reads one affine residue. Its table gives
its natural number contribution to the top sum. Zero and the gate's
wire multiplicity as table values give the usual Boolean bottom gate.
Allowing an arbitrary table includes constants, negations and direct wires. -/
structure Bank (n s m : ℕ) where
  weight : Fin s → Fin n → ZMod m
  shift : Fin s → ZMod m
  table : Fin s → ZMod m → ℕ

def Bank.total (C : Bank n s m) (x : Point n) : ℕ :=
  ∑ i, C.table i (C.shift i + ∑ j ∈ x, C.weight i j)

/-- The top accepting set and the target accepting set are arbitrary. -/
def Computes {u q : ℕ} (C : Bank n s m) (A : ZMod u → Bool) (R : ZMod q → Bool) : Prop :=
  ∀ x : Point n, A (C.total x : ZMod u) = R (x.card : ZMod q)

/-- The degree needed to detect equality of the two top p-parts.
The top p-part has order P and the bottom modulus is m. -/
def cost (P m : ℕ) : ℕ := (P-1)*(m-1)

/-- Repeat each bit this many times, and turn on exactly P*m copies. -/
def copies (P m : ℕ) : ℕ := P*m + cost P m

def tests (P m : ℕ) : ℕ := (copies P m).choose (P*m)


/-! ## Claims -/

/-- A finite exponential lower bound for every nonconstant weight test
modulo `q`. Here `p` and `r` are distinct primes, both coprime to `q`. The top
modulus is `p^a r^b` and the bottom modulus is `p^c`. -/
def Claim.modular_switch : Prop :=
  ∀ {p r a b c n N s q : ℕ} [Fact p.Prime] [Fact r.Prime],
    p ≠ r → 2 ≤ q → Nat.Coprime q (p * r) →
    copies (p ^ a) (p ^ c) * (N + q) ≤ n →
    ∀ (C : Bank n s (p ^ c)) (A : ZMod (p ^ a * r ^ b) → Bool) (R : ZMod q → Bool),
    (∃ u v, R u ≠ R v) → Computes C A R →
    (p ^ c) ^ N ≤ (1 + s * p ^ c) ^ ((r ^ b - 1) * tests (p ^ a) (p ^ c)) * (p ^ c - 1) ^ N

/-- For fixed moduli the needed length for `s ≥ 2^k` is linear in `k`. -/
def Claim.size_exponential : Prop :=
  ∀ {p r a b c n k s q : ℕ} [Fact p.Prime] [Fact r.Prime],
    p ≠ r → 0 < b → 0 < c → 2 ≤ q → Nat.Coprime q (p * r) →
    copies (p ^ a) (p ^ c) *
      ((p ^ c - 1) * ((k + p ^ c) * ((r ^ b - 1) * tests (p ^ a) (p ^ c))) + q) ≤ n →
    ∀ (C : Bank n s (p ^ c)) (A : ZMod (p ^ a * r ^ b) → Bool) (R : ZMod q → Bool),
    (∃ u v, R u ≠ R v) → Computes C A R → 2 ^ k ≤ s

/-- The modulus-six case includes the six cyclic intervals. -/
def Claim.six_over_three : Prop :=
  ∀ {n N s q : ℕ}, 2 ≤ q → Nat.Coprime q 6 →
    13 * (N + q) ≤ n → ∀ (C : Bank n s 3) (A : ZMod 6 → Bool) (R : ZMod q → Bool),
    (∃ u v, R u ≠ R v) → Computes C A R →
    3 ^ N ≤ (1 + s * 3) ^ 715 * 2 ^ N

/-- An explicit specialization with no asymptotic notation. -/
def Claim.six_exponential : Prop :=
  ∀ {n k s q : ℕ}, 2 ≤ q → Nat.Coprime q 6 →
    18590 * (k + 2) + 13 * q ≤ n → ∀ (C : Bank n s 3) (A : ZMod 6 → Bool) (R : ZMod q → Bool),
    (∃ u v, R u ≠ R v) → Computes C A R → 2 ^ k ≤ s

end TruthMines.Results.ModularSwitch
