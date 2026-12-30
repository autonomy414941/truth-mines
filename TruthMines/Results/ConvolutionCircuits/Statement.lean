module

public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A support bound for convolution circuits

Weights are nonnegative. Multiplication adds indices and sums the weights
of all such representations. In particular, on the binary cube with XOR
this is multiplication in the group algebra. Each new gate may reuse any
wire from the current set, including the same wire for both operands.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ConvolutionCircuits

open scoped NNReal

abbrev Weights (G : Type) := AddMonoidAlgebra ℝ≥0 G

variable {G : Type} [Fintype G]

def width (p : Weights G) : ℕ := p.coeff.support.card

def mass (p : Weights G) : ℝ≥0 := ∑ x, p.coeff x

/-- After normalization, every point has probability at most 1/d.
Zero is allowed. -/
def Diffuse (d : ℕ) (p : Weights G) : Prop :=
  ∀ x, (d : ℝ≥0) * p.coeff x ≤ mass p

def covered (S : Finset G) (p : Weights G) : ℝ≥0 :=
  ∑ x ∈ S, min 1 (p.coeff x)

variable [AddCommMonoid G]

/-- Free inputs are arbitrary scaled point masses. The cost counts binary
additions and convolutions in a straight-line program. -/
inductive Run : ℕ → Set (Weights G) → Prop
  | start : Run 0 {p | width p ≤ 1}
  | gate {s : ℕ} {V : Set (Weights G)} {p q r : Weights G} :
      Run s V → p ∈ V → q ∈ V → (r = p + q ∨ r = p * q) →
        Run (s + 1) (insert r V)

/-- A sum of convolutions, each containing two diffuse factors.
The third factor is an arbitrary context, including the unit. -/
inductive Pairs (d : ℕ) : Weights G → Prop
  | zero : Pairs d 0
  | pair {p q : Weights G} (r : Weights G) :
      Diffuse d p → Diffuse d q → Pairs d (p * q * r)
  | add {p q : Weights G} : Pairs d p → Pairs d q → Pairs d (p + q)

/-- One-sided test for sums of independent variables. -/
def Test (d : ℕ) (S : Finset G) (δ : ℝ≥0) : Prop :=
  ∀ (p q r : Weights G), Diffuse d p → Diffuse d q →
    (∑ x ∈ S, (p * q * r).coeff x) ≤ δ * mass (p * q * r)

/-- A single sparse remainder is charged by the number of gates,
independently of how many times each wire is used. -/
def Claim.normalForm : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommMonoid G] (d s : ℕ) (V : Set (Weights G)),
    2 ≤ d → Run s V → ∀ f ∈ V, ∃ a b, f = a + b ∧
      width a ≤ d + s * d ^ 3 ∧ Pairs d b

/-- Clipping caps the contribution of arbitrarily large coefficients at a
single point. Applied to unsigned parse weights this also bounds the
coverage of any pointwise dominated signed computation. -/
def Claim.coverage : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommMonoid G] (d s : ℕ) (V : Set (Weights G))
    (S : Finset G) (δ : ℝ≥0), 2 ≤ d → Run s V → Test d S δ →
    ∀ f ∈ V, covered S f ≤ ↑(d + s * d ^ 3) + δ * mass f

/-- If the output is supported on the target, the weight bound drops out. -/
def Claim.contained : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommMonoid G] (d s : ℕ) (V : Set (Weights G))
    (S : Finset G) (δ : ℝ≥0), 2 ≤ d → Run s V → Test d S δ → δ < 1 →
    ∀ f ∈ V, f.coeff.support ⊆ S → width f ≤ d + s * d ^ 3

/-- On an additive group the context is redundant in the test. -/
def Claim.twoSources : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G] (d : ℕ) (S : Finset G) (δ : ℝ≥0),
    Test d S δ ↔ ∀ (p q : Weights G), Diffuse d p → Diffuse d q →
      (∑ x ∈ S, (p * q).coeff x) ≤ δ * mass (p * q)

end TruthMines.Results.ConvolutionCircuits
