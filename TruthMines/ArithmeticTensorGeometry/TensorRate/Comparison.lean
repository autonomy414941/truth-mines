/- Ported from openai/math (Apache-2.0, commit 0a7d702ba75db81ba09de7600adeefcd637588c1)
   Original module: OAI.NumberTheory.Transcendence.TensorRate.Comparison -/
module

public import TruthMines.ArithmeticTensorGeometry.TensorRate.Basic

/-!
# Spectral comparison and uniform approximation
-/

@[expose] public noncomputable section

namespace TruthMines.ArithmeticTensorGeometry.TensorRate

open Tensor
open TruthMines.ArithmeticTensorGeometry.Schanuel TensorPrice
open scoped Classical

/-- Proposition 3.1: compactness, strict comparison, and equality
of all possible joint evaluations after scalar extension. -/
class Spectral : Prop where
  compact (K S : Type) [Field K] [Finite S] [Nontrivial S] :
    CompactSpace (Point K S)

  strict {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (x y : Obj K S) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ φ : Point K S, φ x < φ y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ((Raw.label K id (Fin C)).obj * y^n).Res (x^n)

  extension {K F S : Type} [Field K] [Field F] [Finite S] [Nontrivial S]
    (σ : K →+* F) (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ φ : Point F S, ∀ x, φ (Obj.base σ x) = f x

class PointApprox : Prop where
  approx {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (f : Point K S → ℝ) (hf : Continuous f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (x y : Obj K S) (m : ℕ), x ≠ 0 ∧ y ≠ 0 ∧ 0 < m ∧
      ∀ φ : Point K S, |(Real.logb 2 (φ x) - Real.logb 2 (φ y)) / m - f φ| ≤ ε

end TruthMines.ArithmeticTensorGeometry.TensorRate
