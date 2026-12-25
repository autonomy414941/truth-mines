module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Statements for Shorter Templates for Generalized Sidon Sets

Declares the template construction, improvement over Martin–O'Bryant,
extra finite witnesses (`g = 12, 14, 16`), and Bose–Chowla lifted lower bounds
for `B₂[g]` sets.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.GeneralizedSidon

open Finset

/-- Ordered representations of `s` by one member of each set. -/
def reps (A B : Finset ℕ) (s : ℕ) : ℕ :=
  ((A ×ˢ B).filter fun z => z.1 + z.2 = s).card

/-- Number of points in the four-block template at budget `g`. -/
def size (g : ℕ) : ℕ := g + 2 * (g / 3) + (g + 1) / 6

/-- Width of the four-block template at budget `g`. -/
def width (g : ℕ) : ℕ :=
  16 * (g / 6) + if g % 6 = 0 then 1 else if g % 6 ≤ 2 then 2 else
    if g % 6 ≤ 4 then 8 else 12

/-- Martin and O'Bryant, *Constructions of generalized Sidon sets*,
Theorem 2(vi), the template size used in their Theorem 4. -/
def previousSize (g : ℕ) : ℕ := g + 2 * (g / 3) + g / 6

/-- Martin and O'Bryant template width at budget `g`. -/
def previousWidth (g : ℕ) : ℕ := 3 * g - g / 3 + 1

/-- At most `g` representations, counting each unordered pair once. -/
def IsB2 (g : ℕ) (S : Finset ℕ) : Prop :=
  ∀ s : ℕ, ((S ×ˢ S).filter fun z => z.1 ≤ z.2 ∧ z.1 + z.2 = s).card ≤ g

/-- A consequence of the prime number theorem, isolated as an input for
the eventual bound. -/
def RelativePrimeGaps : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M, ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ k * (n + 1) ≤ (k + 1) * p

def Claim.template : Prop :=
  ∀ (g : ℕ), 6 ≤ g →
    ∃ A : Finset ℕ, A.card = size g ∧ (∀ x ∈ A, x < width g) ∧
      ∀ s, reps A A s ≤ g

def Claim.template_improvement : Prop :=
  ∀ {g : ℕ}, 6 ≤ g → g % 6 ≠ 0 →
    previousSize g ≤ size g ∧ width g < previousWidth g ∧
    (previousSize g) ^ 2 * width g < (size g) ^ 2 * previousWidth g

def Claim.template_improvement_scaled : Prop :=
  ∀ {g h d : ℕ}, 6 ≤ g → g % 6 ≠ 0 → 0 < h → 0 < d → d * h ≤ g →
    d * (previousSize h) ^ 2 * width g < (size g) ^ 2 * previousWidth h

def Claim.template_12 : Prop :=
  ∃ A : Finset ℕ, A.card = 26 ∧ (∀ x ∈ A, x < 46) ∧ (∀ s, reps A A s ≤ 12) ∧
    (size 12) ^ 2 * 46 < A.card ^ 2 * width 12

def Claim.template_14 : Prop :=
  ∃ A : Finset ℕ, A.card = 29 ∧ (∀ x ∈ A, x < 49) ∧ (∀ s, reps A A s ≤ 14) ∧
    (size 14) ^ 2 * 49 < A.card ^ 2 * width 14

def Claim.template_16 : Prop :=
  ∃ A : Finset ℕ, A.card = 32 ∧ (∀ x ∈ A, x < 52) ∧ (∀ s, reps A A s ≤ 16) ∧
    (size 16) ^ 2 * 52 < A.card ^ 2 * width 16

def Claim.lift_at_prime : Prop :=
  ∀ {g p w : ℕ} {A : Finset ℕ},
    (∀ a ∈ A, a < w) → (∀ s, reps A A s ≤ g) → p.Prime →
    ∃ S : Finset ℕ, S.card = A.card * p ∧
      (∀ x ∈ S, 1 ≤ x ∧ x ≤ w * (p ^ 2 - 1)) ∧ IsB2 g S

def Claim.lower_at_prime : Prop :=
  ∀ {g p : ℕ}, 6 ≤ g → p.Prime →
    ∃ S : Finset ℕ, S.card = size g * p ∧
      (∀ x ∈ S, 1 ≤ x ∧ x ≤ width g * (p ^ 2 - 1)) ∧ IsB2 g S

def Claim.uniform_arbitrarily_large : Prop :=
  ∀ {g : ℕ}, 18 ≤ g → ∀ (N₀ : ℕ),
    ∃ N ≥ N₀, ∃ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧ IsB2 g S ∧
      578 * g * N < 475 * S.card ^ 2

def Claim.even_arbitrarily_large : Prop :=
  ∀ {g : ℕ}, 12 ≤ g → g % 2 = 0 → ∀ (N₀ : ℕ),
    ∃ N ≥ N₀, ∃ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧ IsB2 g S ∧
      169 * g * N < 138 * S.card ^ 2

def Claim.lift_eventually : Prop :=
  RelativePrimeGaps → ∀ {g w : ℕ} {A : Finset ℕ},
    0 < w → (∀ a ∈ A, a < w) → (∀ s, reps A A s ≤ g) → ∀ (k : ℕ),
    ∃ M : ℕ, ∀ N ≥ M, ∃ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧ IsB2 g S ∧
      (k * A.card) ^ 2 * N ≤ ((k + 1) * S.card) ^ 2 * w

def Claim.lower_eventually : Prop :=
  RelativePrimeGaps → ∀ {g : ℕ}, 6 ≤ g → ∀ (k : ℕ),
    ∃ M : ℕ, ∀ N ≥ M, ∃ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧ IsB2 g S ∧
      (k * size g) ^ 2 * N ≤ ((k + 1) * S.card) ^ 2 * width g

end TruthMines.Results.GeneralizedSidon
