/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Spectrum
public import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# Can the fiber multipliers realize triple-product reciprocity?

Getz–Gu–Hsu–Leslie, *Triple product L-functions and the fiber bundle method*,
arXiv:2503.21648v3, §§1.5, 10, 11, propose combining two transforms to get the
functional equation needed for the automorphic tensor product. The ordinary
one acts on the scalar variables. For the other one the multiplier formula is
Getz–Gu–Hsu, arXiv:2608.09446v2, Corollary 9.3.

This is the spectral obstruction to using only that information. Test the first
block of ranks (4,4,3) on two equal quadratic inductions with a common unramified
quartic twist, with principal series auxiliary parameter. The second block is
the untwisted dual and the third is unramified with all three eigenvalues one.
Every level of character tests in the first block is supplied, together with
the determinant and even arbitrary angular weights in the Tate sums.

Allow an arbitrary rule on these data, without any continuity, linearity,
complexity or rationality requirement on the output. Ask for the correct
ratio of the two triple-product Euler denominators only on a progression
and only eventually. All missing epsilon constants and conductor powers
are allowed. Even rational corrections mixing all the other primes can
depend separately on the full input. The obstruction is to this whole
spectral construction. The unrestricted Poisson formula could use information
outside the two multiplier tables.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Core.NumberTheory
open Filter

/-- Finite exponential polynomials away from 19. Rational bases can have
arbitrary positive or negative valuation at any of the other primes.
This includes products of the exceptional local Laurent polynomials on
an arithmetic progression after clearing fractional exponents. -/
def Away (a : ℕ → ℂ) : Prop :=
  ∃ (s : Finset ℚ) (c : ℚ → ℂ),
    (∀ r ∈ s, padicNorm 19 r = 1) ∧
    ∀ n, a n = ∑ r ∈ s, c r * (r : ℂ) ^ n

/-- Evaluate at u = dn in the convention L(u) = det(1 - 19⁻ᵘ F)⁻¹.
The reflected variable is 19^(u-1) and acts on the contragredient.
Writing the condition after cross multiplication avoids assigning
values at the poles. The factors away from 19 must be nonzero eventually.
Both may vary with the quadruple of input parameters. -/
def Realizes (d : ℕ) (A : Artin ℂ Tame) (response : ℕ → ℂ) : Prop :=
  ∃ (a b : ℕ → ℂ) (k : ℤ), Away a ∧ Away b ∧
    ∀ᶠ n in atTop, a n ≠ 0 ∧ b n ≠ 0 ∧
      response n * a n * (euler A.dual).eval ((19 : ℂ) ^ (d * n) / 19) =
        ((19 : ℂ) ^ k) ^ n * b n * (euler A).eval (((19 : ℂ) ^ (d * n))⁻¹)

/-- Even an arbitrary rule given the full first-block spectral data cannot
match the triple-product functional equation, allowing unrelated exceptional
corrections for each input and any common positive integral step. -/
def Claim.noFiberReciprocity : Prop :=
  ∀ d : ℕ, 0 < d →
    ¬ ∃ rule : FiberData → ℕ → ℂ, ∀ z : Quartic, Realizes d (triple z) (rule (data z))

end TruthMines.Results.TripleProductFiberObstruction
