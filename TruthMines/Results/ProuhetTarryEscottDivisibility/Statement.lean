module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Primorial
public import TruthMines.Core.Algebra.IdealPte

/-!
# Statements for Sharp Prime-Power Thresholds for the Ideal Prouhet–Tarry–Escott Constant

Defines `gap`, `Moments`, `constant`, `Balanced`, and `threshold`, together with all settled
integer and `p`-adic divisibility, local sharpness, existence, and prescribed-constant claims.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility

open Finset Function Polynomial Core.Algebra.IdealPte
open scoped Classical

/-- The difference between the sums of a test function on two lists. -/
def gap {n : ℕ} (a b : Fin n → ℤ) (f : ℤ → ℤ) : ℤ := (∑ i, f (a i)) - ∑ i, f (b i)

/-- The moments of positive order strictly below the list length agree. -/
def Moments {n : ℕ} (a b : Fin n → ℤ) : Prop :=
  ∀ j : ℕ, 0 < j → j < n → (∑ i, a i ^ j) = ∑ i, b i ^ j

/-- The signed constant, with the products taken in the order of the lists. -/
def constant {n : ℕ} (a b : Fin n → ℤ) : ℤ := (∏ i, a i) - ∏ i, b i

/-- Agreement on every test function of period `q`. -/
def Balanced {n : ℕ} (a b : Fin n → ℤ) (q : ℕ) : Prop :=
  ∀ f : ℤ → ℤ, Periodic f (q : ℤ) → gap a b f = 0

/-- Sufficient degree for a further factor p^t after taking out the factorial.
The positive levels for p ≥ 5 cost exactly φ(p^t). -/
def threshold (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 => if p = 2 then (if s = 0 then 2 else 5 * 2^(s-1))
           else if p = 3 then 3^(s+1)
           else p^s * (p-1)


/-- Number of entries in one residue class modulo `p^s`. -/
noncomputable def residueCount {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (p s : ℕ) (r : R) : ℕ :=
  #{i | (p : R)^s ∣ a i - r}

/-! ## Claims -/

/-- Primorial-factorial divisor for every ideal integer PTE pair of size `k + 1`. -/
def Claim.moments_primorial_factorial : Prop :=
  ∀ {k : ℕ} {a b : Fin (k + 1) → ℤ}, Moments a b →
    (primorial k : ℤ) * k.factorial ∣ constant a b

/-- Earlier uniform prime-power threshold bound. -/
def Claim.moments_prime_power_threshold : Prop :=
  ∀ {k p s : ℕ} {a b : Fin (k + 1) → ℤ}, Moments a b → p.Prime →
    6 ≤ k → 1 ≤ s → (s + 1) * (p ^ s * (p - 1)) ≤ k →
    (p : ℤ) ^ (s + 1) * k.factorial ∣ constant a b

/-- `8 * k! ∣ constant a b` for `k ≥ 10`. -/
def Claim.moments_mul_8_factorial_dvd : Prop :=
  ∀ {k : ℕ} {a b : Fin (k + 1) → ℤ}, Moments a b → 10 ≤ k →
    (8 : ℤ) * k.factorial ∣ constant a b

/-- `9 * k! ∣ constant a b` for `k ≥ 9`. -/
def Claim.moments_mul_9_factorial_dvd : Prop :=
  ∀ {k : ℕ} {a b : Fin (k + 1) → ℤ}, Moments a b → 9 ≤ k →
    (9 : ℤ) * k.factorial ∣ constant a b

/-- `12 * primorial k * k! ∣ constant a b` for `k ≥ 10`. -/
def Claim.moments_mul_12_primorial_factorial_dvd : Prop :=
  ∀ {k : ℕ} {a b : Fin (k + 1) → ℤ}, Moments a b → 10 ≤ k →
    (↑(12 * primorial k) : ℤ) * k.factorial ∣ constant a b

/-- Unrestricted size-11 integer divisibility: `2^11 * 3^6 * 5^3 * 7^2 ∣ ∏ a_i - ∏ b_i`. -/
def Claim.size_11_divisibility : Prop :=
  ∀ (a b : Fin 11 → ℤ),
    (∀ j : ℕ, 1 ≤ j → j ≤ 10 → (∑ i, a i ^ j) = ∑ i, b i ^ j) →
    (2 : ℤ) ^ 11 * 3 ^ 6 * 5 ^ 3 * 7 ^ 2 ∣ (∏ i, a i) - ∏ i, b i

/-- Size-10 witness attaining `3^7 ∤ constant a b`. -/
def Claim.size_10_witness : Prop :=
  ∃ a b : Fin 10 → ℤ, Moments a b ∧ ¬ (3 : ℤ) ^ 7 ∣ constant a b

/-- Exact universal exponent of `3` at size `10`: `3^e ∣ constant a b` for all pairs iff `e ≤ 6`. -/
def Claim.size_10_pow3_dvd_iff : Prop :=
  ∀ (e : ℕ), (∀ a b : Fin 10 → ℤ, Moments a b → (3 : ℤ) ^ e ∣ constant a b) ↔ e ≤ 6

/-- Sharp integer residue-matching threshold: `k ≥ threshold p t` implies `Balanced a b (p^t)`. -/
def Claim.moments_balanced_threshold : Prop :=
  ∀ {k p t : ℕ} {a b : Fin (k + 1) → ℤ}, Moments a b → p.Prime →
    threshold p t ≤ k → Balanced a b (p ^ t)

/-- Sharp integer divisibility threshold: `k ≥ threshold p t` implies `p^t * k! ∣ constant a b`. -/
def Claim.moments_threshold_factorial : Prop :=
  ∀ {k p t : ℕ} {a b : Fin (k + 1) → ℤ}, Moments a b → p.Prime →
    threshold p t ≤ k → (p : ℤ) ^ t * k.factorial ∣ constant a b

/-- Sharp `p`-adic residue-matching threshold over `ℤ_[p]`. -/
def Claim.padic_balanced_threshold : Prop :=
  ∀ {p k t : ℕ} [Fact p.Prime] {x y : Fin (k + 1) → ℤ_[p]} {c : ℤ_[p]},
    monicTuplePoly x - monicTuplePoly y = C c →
    threshold p t ≤ k → ∀ r, residueCount x p t r = residueCount y p t r

/-- Sharp `p`-adic divisibility threshold over `ℤ_[p]`: `p^t * k! ∣ c`. -/
def Claim.padic_threshold_factorial : Prop :=
  ∀ {p k t : ℕ} [Fact p.Prime] {x y : Fin (k + 1) → ℤ_[p]} {c : ℤ_[p]},
    monicTuplePoly x - monicTuplePoly y = C c →
    threshold p t ≤ k → (p : ℤ_[p]) ^ t * k.factorial ∣ c

/-- Local sharpness counterexample: for every `t > 0`, the bound fails at `k = threshold p t - 1`
even for simple roots over `ℤ_[p]`. -/
def Claim.padic_threshold_counterexample : Prop :=
  ∀ {p t : ℕ} [Fact p.Prime], 0 < t →
    ∃ (x y : Fin (threshold p t) → ℤ_[p]) (c : ℤ_[p]),
      Function.Injective x ∧ Function.Injective y ∧ IsIdealPtePolyPair x y c ∧
        ¬ (p : ℤ_[p]) ^ t * (threshold p t - 1).factorial ∣ c

/-- Exact uniform threshold characterization over `ℤ_[p]`. -/
def Claim.padic_threshold_iff : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t l : ℕ),
    (∀ k ≥ l, ∀ (x y : Fin (k + 1) → ℤ_[p]) (c : ℤ_[p]), Function.Injective x →
      Function.Injective y → IsIdealPtePolyPair x y c → (p : ℤ_[p]) ^ t * k.factorial ∣ c) ↔
      threshold p t ≤ l

/-- Prescribed nonzero constants over `ℤ_[p]` for every size `k < p^s`. -/
def Claim.padic_all_sizes : Prop :=
  ∀ {p k s : ℕ} [Fact p.Prime], k < p ^ s → ∀ {c : ℤ_[p]}, c ≠ 0 →
    (p : ℤ_[p]) ^ s * k.factorial ∣ c →
    ∃ x y : Fin (k + 1) → ℤ_[p], Function.Injective x ∧ Function.Injective y ∧
      IsIdealPtePolyPair x y c

/-- Existence of a distinct-root ideal pair over `ℤ_[p]` for every prime `p` and every size `k + 1`. -/
def Claim.padic_exists_pair : Prop :=
  ∀ (p k : ℕ) [Fact p.Prime],
    ∃ (x y : Fin (k + 1) → ℤ_[p]) (c : ℤ_[p]), Function.Injective x ∧ Function.Injective y ∧
      IsIdealPtePolyPair x y c

/-- Exact characterization of attainable nonzero constants over `ℤ_[p]` for `threshold p s ≤ k < p^s`. -/
def Claim.padic_constant_iff : Prop :=
  ∀ {p k s : ℕ} [Fact p.Prime], threshold p s ≤ k → k < p ^ s → ∀ {c : ℤ_[p]}, c ≠ 0 →
    ((∃ x y : Fin (k + 1) → ℤ_[p], Function.Injective x ∧ Function.Injective y ∧
      IsIdealPtePolyPair x y c) ↔ (p : ℤ_[p]) ^ s * k.factorial ∣ c)

end TruthMines.Results.ProuhetTarryEscottDivisibility
