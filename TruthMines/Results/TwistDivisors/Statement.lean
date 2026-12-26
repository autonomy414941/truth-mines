module

public import TruthMines.Results.TwistDivisors.Statement.Selberg
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.Analytic.Order

/-!
# Prescribing failures of the critical-line property in a full twist family

The twists are indexed once each at the conductor, including conductor one.
All completions use the same finite Euler factors and the same archimedean
parameters. There is no automorphy hypothesis on these data.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors

open HybridDensity Complex DirichletCharacter
open scoped ComplexConjugate

/-- The contragredient primitive character. -/
def dual (i : Twist) : Twist := ⟨i.q, i.pos, i.χ⁻¹, by
  rw [isPrimitive_def, conductor_inv]
  exact i.primitive⟩

/-- Normalized Gauss sum, using the positive exponential. -/
def gauss (i : Twist) : ℂ :=
  letI : NeZero i.q := ⟨i.pos.ne'⟩
  gaussSum i.χ (ZMod.stdAddChar (N := i.q)) / (Real.sqrt i.q : ℂ)

/-- Each even block used below is real, monic and reciprocal with constant
term one. Thus the two blocks together encode forty parameters, stable
under inversion, with product one. -/
def block (m : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  1 - t * z - t * z ^ (m - 1) + z ^ m

def localPoly (t v : Nat.Primes → ℝ) (p : Nat.Primes) (z : ℂ) : ℂ :=
  block 16 (t p) z * block 24 (v p) z

/-- Twenty complex gamma factors of consecutive half-integral shifts,
as for discrete series of weights 2(L+j), 1 ≤ j ≤ 20. The conductor
is the fortieth power of the conductor of the twist. -/
def arch (L : ℕ) (i : Twist) (s : ℂ) : ℂ :=
  (i.q : ℂ) ^ (20 * s) *
    ∏ j ∈ Finset.range 20, Gammaℂ (s + (L : ℂ) + (j : ℂ) + 1 / 2)

/-- The analytic conditions hold for all primitive characters with
one set of local factors. The order bound is individual. -/
structure FullTwists (L : ℕ) (t v : Nat.Primes → ℝ) (Λ : Twist → ℂ → ℂ) : Prop where
  /-- All forty local parameters are distinct and unimodular. -/
  tempered : ∀ p z, localPoly t v p z = 0 →
    ‖z‖ = 1 ∧ deriv (localPoly t v p) z ≠ 0
  /-- Bounded diagonal prime sum for the first coefficients. -/
  diagonal : Summable (fun p : Nat.Primes => (t p + v p) ^ 2 / (p : ℝ))
  euler : ∀ i : Twist, ∀ s : ℂ, 2 / 3 < s.re →
    ∃ w : ℂ, HasProd (fun p : Nat.Primes =>
      (localPoly t v p (i.χ p * (p : ℂ) ^ (-s)))⁻¹) w ∧ Λ i s = arch L i s * w
  entire : ∀ i, Differentiable ℂ (Λ i)
  order : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
    ‖Λ i s‖ ≤ Real.exp (C * (1 + ‖s‖) * Real.log (2 + ‖s‖))
  strips : ∀ i, ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Λ i s‖ ≤ C
  conjugate : ∀ i s, Λ (dual i) (conj s) = conj (Λ i s)
  /-- The classical Gauss sum normalization, verified in the proof. -/
  unit : ∀ i, ‖gauss i‖ = 1
  equation : ∀ i s, Λ i s = gauss i ^ 40 * Λ (dual i) (1 - s)

/-- A single coefficient sequence gives the entire family. Every twist of
the product belongs to the Selberg class. The factors have matching
exceptions to membership, and one primitive factorization works
simultaneously at all the exceptional characters. -/
def Factorization (a : Twist → ℝ) (L : ℕ) (Λ : Twist → ℂ → ℂ) : Prop :=
  ∃ f g : Selberg.Coeff,
    (∀ i, Selberg.Member (Selberg.twist (f*g) i)) ∧
    (∀ i (s : ℂ), 1 < s.re → Λ i s = arch L i s * LSeries (Selberg.twist (f*g) i) s) ∧
    (∀ i, Selberg.Member (Selberg.twist f i) ↔ a i = 0) ∧
    (∀ i, Selberg.Member (Selberg.twist g i) ↔ a i = 0) ∧
    ((∀ i, i.q = 1 → a i = 0) → Selberg.Member (f*g) ∧
      ∃ fs : List Selberg.Coeff, fs.prod = f*g ∧ (∀ u ∈ fs, Selberg.Primitive u) ∧
        ∀ i, a i ≠ 0 → ∃ u ∈ fs, ¬ Selberg.Member (Selberg.twist u i))

/-- Independently move a pair of central zeros in each real twist.
The allowed displacement is positive at every conductor. There are
no other off-line zeros in any twist, real or complex. -/
def Claim.twistDivisors : Prop :=
  ¬ Selberg.TwistsConjecture ∧
  ∃ c : ℝ, 0 < c ∧ c < 1 / 2 ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ a : Twist → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ c / (i.q : ℝ) ^ 4) →
      (∀ i, dual i ≠ i → a i = 0) →
      ∃ (t v : Nat.Primes → ℝ) (Λ : Twist → ℂ → ℂ),
        FullTwists L t v Λ ∧ Factorization a L Λ ∧
        (∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 →
          (Λ i s = 0 ↔ s = 1 / 2 + (a i : ℂ) ∨ s = 1 / 2 - (a i : ℂ))) ∧
        (∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Λ i s = 0 → deriv (Λ i) s ≠ 0) ∧
        ∀ i, dual i = i → analyticOrderAt (Λ i) (1 / 2) = if a i = 0 then 2 else 0

end TruthMines.Results.TwistDivisors
