-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Include the definitions from Primes.Excess.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Dirichlet
public import TruthMines.Core.NumberTheory.Arith.Place.Below
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale

/-!
# Frobenius and prime weights

The `mass` used here is the place sum on the left of (a:placeweight).
We'll directly express its Dirichlet series in terms of *abelian*
characters over a cyclic subextension. In particular there's no
need to choose a representative of a conjugacy class here.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes

open NumberField TruthMines.Core.NumberTheory.Arith
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- The place is unramified, and `g` acts as *arithmetic* Frobenius.
Thus to get `h(x)^p ≡ x`, use `g = h⁻¹`. -/
def IsFrob (v : FinPlace K) (g : Gal(K/ℚ)) : Prop :=
  v.e = 1 ∧ ∀ x : 𝓞 K, g • x - x ^ v.resPrime.val ∈ v.asIdeal

/-- The places above `p` with prescribed Frobenius. -/
def frobPlaces (g : Gal(K/ℚ)) (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (IsFrob · g)

theorem mem_frobPlaces {g : Gal(K/ℚ)} {p : Nat.Primes} {v : FinPlace K} :
    v ∈ frobPlaces g p ↔ v.resPrime = p ∧ IsFrob v g := by
  rw [frobPlaces, Finset.mem_filter, mem_pPlaces]
  exact and_congr_left fun _ => Nat.Primes.coe_nat_injective.eq_iff

/-- Total place weight with prescribed Frobenius. -/
def mass (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  ∑ v ∈ frobPlaces g p, v.place.weight

/-- `mass` times the local weight `d_p log p`. -/
def primeWeight (g : Gal(K/ℚ)) (p : Nat.Primes) : ℝ :=
  mass g p * dLog p

variable (K)

/-- Completely split in `K`. -/
def Splits (p : Nat.Primes) : Prop :=
  ∀ v : FinPlace K, v.resPrime = p → v.deg = 1

/-- Analytic properties of all prime weights over `K`. -/
def FrobAnalytic : Prop :=
  ∀ g : Gal(K/ℚ), ∃ r : ℂ → ℂ, PrimeAnalytic (primeWeight g) r (Module.finrank ℚ K)

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes

/-!
# Prime excess
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- Prime excess at a regular scale (equation a:excess).
`h` is the *inverse* of the selected arithmetic Frobenius.
The weight already includes `(p-1)/p^2 * log p`. -/
def Scale.Excess {K : Type} [Field K] [NumberField K] {q : ℕ} {P : ScaleParams}
    (s : Scale q P) (h : Gal(K/ℚ)) : Prop :=
  BandExcess s.b s.m q s.H s.core (Module.finrank ℚ K) (primeWeight h⁻¹)

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes
