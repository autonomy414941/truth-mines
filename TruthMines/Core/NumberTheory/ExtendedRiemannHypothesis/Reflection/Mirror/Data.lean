-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Include the definitions from Mirror.Spec.
module

public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Price
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs

/-!
# Mirror geometry

Geometric data of ERH manuscript Theorem `t:mirrorbound`.
-/

@[expose] public section

noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Holding sets `K₀ ⊆ K₁` and controls `S`, with mirror cutoff `T`.
We express support inequalities by elementary inner products, using finiteness of the sets.
`zero_cone` together with `origin` means `K₀` has support zero in this cone.
`same_support` with `subset` means the holding sets have equal support in that cone. -/
structure MirrorData (T : ℝ) (K₀ K₁ S : Finset Plane) : Prop where
  one_le : 1 ≤ T
  origin : 0 ∈ K₀
  subset : K₀ ⊆ K₁
  upper : ∀ x ∈ K₀, 0 ≤ x 1
  zero_cone : ∀ P : Plane, 0 < P 0 → P 1 ≤ -P 0 → ∀ x ∈ K₀, ⟪P,x⟫ ≤ 0
  same_support : ∀ P : Plane, 0 < P 0 → -T * P 0 ≤ P 1 → ∀ x ∈ K₁, ∃ y ∈ K₀, ⟪P,x⟫ ≤ ⟪P,y⟫
  shared : 0 ∈ S
  lower : ∀ x ∈ S, x 1 ≤ 0
  axis : ∃ a b : ℝ, a ≤ -T ∧ T ≤ b ∧ !₂[a,0] ∈ S ∧ !₂[b,0] ∈ S ∧
    ∀ x ∈ K₀, x 0 ∈ Set.Icc a b

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-!
# Mirror bound statement

Interface for the input from ERH manuscript `t:mirrorbound`. We will establish a limit lower
bound in the proof, but expose just the eventual lower bound needed for the digit theorem.
We use a coarse tail estimate (4/T) and allow a further (1/T) loss in going to sufficiently
many finite lanes.
-/

@[expose] public noncomputable section

open Filter
open TruthMines.Core.NumberTheory.Transcendence.Tensor

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Permuted vector `b` for reveal. -/
def permuted {q n : ℕ} (p : (Fin n → ZMod q) × Equiv.Perm (Fin n)) : Fin n → ZMod q :=
  p.1 ∘ p.2.symm

/-- Independent diagonals with `Y` on `K₁` and the permutation `π` on `S`. -/
def baseView (q n : ℕ) (S K₁ : Finset Plane) :
    View Plane ((Fin n → ZMod q) × Equiv.Perm (Fin n)) :=
  View.copies K₁ Prod.fst ⊔ View.copies S Prod.snd

/-- Mirror bound in the form used downstream. -/
def MirrorBound : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] (J : PlanePrice (trivAV (ZMod q)))
    {T : ℝ} {K₀ K₁ S : Finset Plane}, MirrorData T K₀ K₁ S →
    ∀ᶠ (n : ℕ) in atTop,
      n * (Real.log q *
        ((∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular) - 5 / T)) ≤
      J.center (baseView q n S K₁ ⊔ View.copy !₂[-1,1] permuted) - J.center (baseView q n S K₁)

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
