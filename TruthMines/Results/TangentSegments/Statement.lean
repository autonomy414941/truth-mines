module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.Star.Real

/-! Determinant bounds near a degenerate intersection form.

The first summand is the prospective kernel. It has a transverse term
u A, a second-order term v w E, and couplings v B and w C to a
nonsingular complementary block D. The complementary form need not be
positive. The sign condition concerns A and the quadratic correction
E - B D⁻¹ C on the first summand only.

All statements are about real matrices. For v = w they apply to the
real pairing on a Hodge type after taking the primitive phase. They
make no assumption or conclusion about geometric coniveau. -/

@[expose] public section

namespace TruthMines.Results.TangentSegments

open Matrix Filter Set Topology


variable {ι κ : Type*}

/-- The two couplings can be varied separately. -/
noncomputable def coupled (A E : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ)
    (D : Matrix κ κ ℝ) (u v w : ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks (u • A + (v*w) • E) (v • B) (w • C) D

/-- After multiplying by the fixed nonzero determinant at the base point,
the determinant is uniformly comparable to (u + v w)^r, where r is the
size of the first summand. In particular it has constant sign when the
scale is positive, even for independently varying continuous blocks. -/
def Claim.uniform : Prop :=
  ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {X : Type*} [TopologicalSpace X] (x₀ : X)
    (A E : X → Matrix ι ι ℝ) (B : X → Matrix ι κ ℝ) (C : X → Matrix κ ι ℝ)
    (D : X → Matrix κ κ ℝ), Continuous A → Continuous E → Continuous B →
    Continuous C → Continuous D → (D x₀).det ≠ 0 → (A x₀).PosDef →
    (E x₀ - B x₀ * (D x₀)⁻¹ * C x₀).PosDef →
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ x in 𝓝 x₀, ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v*w →
      (D x₀).det * (coupled (A x) (E x) (B x) (C x) (D x) u v w).det ∈
        Icc ((u + v*w)^Fintype.card ι * a) ((u + v*w)^Fintype.card ι * b)

/-- Exact contact on the path v = t^p, w = t^q, u = 0. The normalized
determinant has an explicit continuous extension which is nonzero at zero.
The order is 2r in the symmetric linear case p = q = 1. -/
def Claim.contact : Prop :=
  ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (E : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (C : ℝ → Matrix κ ι ℝ)
    (D : ℝ → Matrix κ κ ℝ), Continuous E → Continuous B → Continuous C → Continuous D →
    (D 0).det ≠ 0 → (E 0 - B 0 * (D 0)⁻¹ * C 0).det ≠ 0 →
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 ≠ 0 ∧
      g 0 = (D 0).det * (E 0 - B 0 * (D 0)⁻¹ * C 0).det ∧
      ∀ (p q : ℕ) (t : ℝ), (coupled 0 (E t) (B t) (C t) (D t) 0 (t^p) (t^q)).det =
        t ^ ((p + q) * Fintype.card ι) * g t


end TruthMines.Results.TangentSegments
