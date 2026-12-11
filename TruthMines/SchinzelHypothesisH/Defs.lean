import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Schinzel's Hypothesis H, Bunyakovsky's Conjecture, and Dickson's Conjecture

This module formalizes **Schinzel's Hypothesis H** (Schinzel and Sierpiński, *Acta Arithmetica* **4**
(1958), 185–208) together with its classical specializations (**Bunyakovsky's Conjecture** for a
single polynomial and **Dickson's Conjecture** for finite families of linear polynomials).

Two standard irreducibility conventions appear in the literature for a finite family
`F : Finset (Polynomial ℤ)` of non-constant polynomials with positive leading coefficients and no
fixed prime divisor (`HasNoFixedPrimeDivisor F`):
1. `IsSchinzelTupleZ F`: every `f ∈ F` is irreducible in `ℤ[X]`, and
2. `IsSchinzelTupleQ F`: every `f ∈ F` is irreducible over `ℚ` (`Irreducible (f.map (Int.castRingHom ℚ))`).

We prove unconditionally (`isSchinzelTupleZ_iff_isSchinzelTupleQ`) that under
`HasNoFixedPrimeDivisor F`, every member of `F` is automatically primitive in `ℤ[X]`, so by Gauss's
Lemma the `ℤ[X]`-irreducible and `ℚ[X]`-irreducible formulations of Schinzel tuples — and hence of
Schinzel's Hypothesis H itself — are strictly equivalent.
-/

set_option autoImplicit false

namespace TruthMines.SchinzelHypothesisH

open Polynomial

/-- **Schinzel's Condition `(S)` (No Fixed Prime Divisor)**:
A finite set `F` of integer polynomials has no fixed prime divisor if for every prime `p : ℕ`
there exists an integer `n : ℤ` such that `(p : ℤ)` does not divide `∏ f ∈ F, f.eval n`. -/
def HasNoFixedPrimeDivisor (F : Finset ℤ[X]) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ n : ℤ, ¬ ((p : ℤ) ∣ ∏ f ∈ F, f.eval n)

/-- A finite family `F ⊆ ℤ[X]` is a **`ℤ`-irreducible Schinzel tuple** if every `f ∈ F` has
positive degree, positive leading coefficient, and is irreducible in `ℤ[X]`, and `F` has no fixed
prime divisor. -/
def IsSchinzelTupleZ (F : Finset ℤ[X]) : Prop :=
  (∀ f ∈ F, 0 < f.natDegree ∧ 0 < f.leadingCoeff ∧ Irreducible f) ∧
    HasNoFixedPrimeDivisor F

/-- A finite family `F ⊆ ℤ[X]` is a **`ℚ`-irreducible Schinzel tuple** if every `f ∈ F` has
positive degree, positive leading coefficient, and is irreducible in `ℚ[X]`, and `F` has no fixed
prime divisor. -/
def IsSchinzelTupleQ (F : Finset ℤ[X]) : Prop :=
  (∀ f ∈ F, 0 < f.natDegree ∧ 0 < f.leadingCoeff ∧ Irreducible (f.map (Int.castRingHom ℚ))) ∧
    HasNoFixedPrimeDivisor F

/-- An integer `z : ℤ` is a **positive prime** if `0 < z` and `z.natAbs` is a natural prime. -/
def IsPositivePrimeInt (z : ℤ) : Prop :=
  0 < z ∧ Nat.Prime z.natAbs

theorem isPositivePrimeInt_iff_exists_natPrime {z : ℤ} :
    IsPositivePrimeInt z ↔ ∃ p : ℕ, Nat.Prime p ∧ z = (p : ℤ) := by
  constructor
  · rintro ⟨hz, hp⟩
    refine ⟨z.natAbs, hp, ?_⟩
    exact (Int.natAbs_of_nonneg hz.le).symm
  · rintro ⟨p, hp, rfl⟩
    exact ⟨by exact_mod_cast hp.pos, by simpa using hp⟩

theorem isPositivePrimeInt_iff_prime {z : ℤ} :
    IsPositivePrimeInt z ↔ 0 < z ∧ Prime z := by
  constructor
  · intro h
    rcases isPositivePrimeInt_iff_exists_natPrime.mp h with ⟨p, hp, rfl⟩
    exact ⟨by exact_mod_cast hp.pos, Nat.prime_iff_prime_int.mp hp⟩
  · rintro ⟨hz, hp⟩
    refine ⟨hz, ?_⟩
    have heq : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz.le
    rw [← heq] at hp
    exact Nat.prime_iff_prime_int.mpr hp

/-- Every `f ∈ F` evaluates at `n : ℤ` to a positive prime integer. -/
def IsSimultaneousPrimeAt (F : Finset ℤ[X]) (n : ℤ) : Prop :=
  ∀ f ∈ F, IsPositivePrimeInt (f.eval n)

/-- **Schinzel's Hypothesis H** (`ℤ[X]` formulation):
For every finite `ℤ`-irreducible Schinzel tuple `F ⊆ ℤ[X]`, there exist infinitely many natural
numbers `n : ℕ` at which all polynomials `f ∈ F` simultaneously take positive prime values. -/
def HypothesisH : Prop :=
  ∀ F : Finset ℤ[X], IsSchinzelTupleZ F →
    Set.Infinite {n : ℕ | IsSimultaneousPrimeAt F (n : ℤ)}

/-- **Schinzel's Hypothesis H** (`ℚ[X]` formulation). -/
def HypothesisHQ : Prop :=
  ∀ F : Finset ℤ[X], IsSchinzelTupleQ F →
    Set.Infinite {n : ℕ | IsSimultaneousPrimeAt F (n : ℤ)}

/-- **Bunyakovsky's Conjecture (1857)**: the single-polynomial (`|F| = 1`) case of Hypothesis H. -/
def BunyakovskyConjecture : Prop :=
  ∀ f : ℤ[X], IsSchinzelTupleZ {f} →
    Set.Infinite {n : ℕ | IsPositivePrimeInt (f.eval (n : ℤ))}

/-- **Dickson's Conjecture (1904)**: the all-linear (`∀ f ∈ F, deg f = 1`) case of Hypothesis H. -/
def DicksonConjecture : Prop :=
  ∀ F : Finset ℤ[X], IsSchinzelTupleZ F → (∀ f ∈ F, f.natDegree = 1) →
    Set.Infinite {n : ℕ | IsSimultaneousPrimeAt F (n : ℤ)}

/-! ## Automatic Primitivity and `ℤ[X]` vs `ℚ[X]` Equivalence under Condition `(S)` -/

/-- Under `HasNoFixedPrimeDivisor F`, every polynomial `f ∈ F` is automatically primitive in `ℤ[X]`. -/
theorem isPrimitive_of_hasNoFixedPrimeDivisor {F : Finset ℤ[X]}
    (hS : HasNoFixedPrimeDivisor F) {f : ℤ[X]} (hf : f ∈ F) :
    f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rcases hr with ⟨q, hfq⟩
  by_contra hnu
  have hna1 : r.natAbs ≠ 1 := fun h1 => hnu (Int.isUnit_iff_natAbs_eq.mpr h1)
  let p : ℕ := r.natAbs.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hna1
  have hp_dvd_r : (p : ℤ) ∣ r :=
    Int.ofNat_dvd_left.mpr (Nat.minFac_dvd r.natAbs)
  obtain ⟨n, hn⟩ := hS p hp
  apply hn
  have hdvd_f : (p : ℤ) ∣ f.eval n := by
    rw [hfq, Polynomial.eval_mul, Polynomial.eval_C]
    exact dvd_mul_of_dvd_left hp_dvd_r (q.eval n)
  exact dvd_trans hdvd_f (Finset.dvd_prod_of_mem (fun g : ℤ[X] => g.eval n) hf)

/-- **Exact Equivalence of the `ℤ[X]` and `ℚ[X]` Schinzel Tuple Formulations**:
Because `HasNoFixedPrimeDivisor F` forces every `f ∈ F` to be primitive, Gauss's Lemma identifies
`ℤ[X]`-irreducibility with `ℚ[X]`-irreducibility. -/
theorem isSchinzelTupleZ_iff_isSchinzelTupleQ {F : Finset ℤ[X]} :
    IsSchinzelTupleZ F ↔ IsSchinzelTupleQ F := by
  constructor
  · rintro ⟨hF, hS⟩
    refine ⟨fun f hf => ?_, hS⟩
    obtain ⟨hdeg, hlc, hirr⟩ := hF f hf
    have hprim : f.IsPrimitive := isPrimitive_of_hasNoFixedPrimeDivisor hS hf
    exact ⟨hdeg, hlc, (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr⟩
  · rintro ⟨hF, hS⟩
    refine ⟨fun f hf => ?_, hS⟩
    obtain ⟨hdeg, hlc, hirrQ⟩ := hF f hf
    have hprim : f.IsPrimitive := isPrimitive_of_hasNoFixedPrimeDivisor hS hf
    exact ⟨hdeg, hlc, (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr hirrQ⟩

/-- **Equivalence of `ℤ[X]` and `ℚ[X]` Formulations of Schinzel's Hypothesis H**. -/
theorem hypothesisH_iff_Q : HypothesisH ↔ HypothesisHQ := by
  unfold HypothesisH HypothesisHQ
  constructor <;> intro h F hF
  · exact h F (isSchinzelTupleZ_iff_isSchinzelTupleQ.mpr hF)
  · exact h F (isSchinzelTupleZ_iff_isSchinzelTupleQ.mp hF)

theorem HypothesisH.bunyakovsky (h : HypothesisH) : BunyakovskyConjecture := by
  intro f hf
  have hinf := h {f} hf
  simpa [IsSimultaneousPrimeAt] using hinf

theorem HypothesisH.dickson (h : HypothesisH) : DicksonConjecture :=
  fun F hF _ => h F hF

end TruthMines.SchinzelHypothesisH
