module

public import TruthMines.Core.InformationTheory.FiniteProductInformation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Module.Pi
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Noisy support in a table of set-multilinear coefficients

Three steps in the comparison with an information-set code. The finite
probability claims use natural logs. They allow a surviving law dominated
by twice the original uniform product measure.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SparseTableScreening

open TruthMines.Core.InformationTheory
open Finset Real
open scoped Classical

/-- Columns of a linear test. The case of no output coordinates is allowed. -/
def mix {F I J : Type} [Field F] [Fintype I] (L : I → J → F) (x : I → F) :
    J → F := ∑ i, x i • L i

/-- Pick a single additive test killing all but an inverse-range fraction
of the erroneous entries. The list of nonzero syndromes may repeat. -/
def Claim.screen : Prop :=
  ∀ (F I J E : Type) [Field F] [Fintype F] [Fintype I] [Fintype J] [Fintype E]
    (σ : E → I → F), (∀ x, σ x ≠ 0) →
    ∃ L : I → J → F, mix L 0 = 0 ∧ (∀ x y, mix L (x + y) = mix L x + mix L y) ∧
      (univ.filter (fun e => mix L (σ e) = 0)).card * Fintype.card (J → F) ≤
        Fintype.card E

/-- Pin coordinates to retain at least half the original density without
more than doubling the ratio of errors to hits. -/
def Claim.pinning : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (g b : I → ℕ),
    ∃ i, (∑ j, g j) ≤ 2 * Fintype.card I * g i ∧
      (∑ j, g j) * b i ≤ 2 * (∑ j, b j) * g i

/-- Apply the same observation separately in all slots. -/
def project {Ω A : Type} {n : ℕ} (f : Ω → A) (x : Fin n → Ω) : Fin n → A :=
  fun i => f (x i)

/-- An observation has at most u good preimages per value, with at most
v bad words in the entire alphabet. Bound its entropy after arbitrary
deletion of up to half of a tensor power. No independence survives the
deletion in general. -/
def Claim.retention : Prop :=
  ∀ (Ω A : Type) [Fintype Ω] [Nonempty Ω] [Fintype A] (n u v : ℕ)
    (f : Ω → A) (B : Finset Ω) (p : Law (Fin n → Ω)),
    0 < u → u ≤ v → B.card ≤ v →
    (∀ y, (univ.filter (fun x => x ∉ B ∧ f x = y)).card ≤ u) →
    (∀ x, p.w x ≤ 2 * ((Law.uniform Ω).iid n).w x) →
    (n : ℝ) * (log (Fintype.card Ω) - log (2 * (u : ℝ))) - log 2 -
        (2 * n * (B.card : ℝ) / Fintype.card Ω) * log ((v : ℝ) / u) ≤
      p.info (project f)

/-- A sum of p simple tensors over the prime field, with a polynomial
parameter. The first factor absorbs the shift by p−1. -/
def mask (p : ℕ) [Fact p.Prime] (a b c : ℕ) : Polynomial (ZMod p) :=
  - ∑ x : ZMod p, (Polynomial.C x * Polynomial.X + 1) ^ (p - 1 + a) *
    (Polynomial.C x * Polynomial.X + 1) ^ b * (Polynomial.C x * Polynomial.X + 1) ^ c

/-- A degeneration of the additive zero test valid even in the
characteristic dividing the order of the label group. -/
def Claim.leading : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℕ),
    (∀ j < p - 1, (mask p a b c).coeff j = 0) ∧
    (mask p a b c).coeff (p - 1) = if p ∣ a + b + c then 1 else 0

end TruthMines.Results.SparseTableScreening
