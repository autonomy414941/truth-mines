module

public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.Basic.Real.Basic

@[expose] public section

universe u

namespace TruthMines.Results.LocalBettiGrowth

open CategoryTheory IsLocalRing

/-- The native Tor length computing a local Betti number. The theorem will
in particular show that this length is finite. -/
noncomputable def bettiLength (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) : ℕ∞ :=
  Module.length R
    (((CategoryTheory.Tor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R (ResidueField R))).obj (ModuleCat.of R M))

/-- The Betti numbers over the residue field, expressed using the actual
module-category Tor functor. -/
noncomputable def betti (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) : ℕ :=
  (bettiLength R M n).toNat

/-- Removing an exponential factor r leaves a sequence of subexponential
growth. For r=1 this is the usual subexponential Betti growth condition,
in particular that in Avramov's Problem 4.3.7. -/
def exponentialUpperRate (β : ℕ → ℕ) (r : ℝ) : Prop :=
  ∀ γ : ℝ, 1 < γ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, (β n : ℝ) ≤ C * (r*γ)^n

/-- There is a finite bound, depending only on the commutative Noetherian
local ring, on the polynomial exponent of any finite module after removing
any exponential upper rate r ≥ 1. In particular there is no intermediate
superpolynomial subexponential Betti growth (Avramov, Problem 4.3.7). -/
def Claim.uniformPolynomialMultiplicity : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    ∃ D : ℕ,
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
        (∀ n : ℕ, bettiLength R M n ≠ ⊤) ∧
        ∀ r : ℝ, 1 ≤ r → exponentialUpperRate (betti R M) r →
          ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
            (betti R M n : ℝ) ≤ C * ((n+1 : ℕ) : ℝ)^D * r^n

end TruthMines.Results.LocalBettiGrowth
