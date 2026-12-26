module

public import TruthMines.Results.Estimation.Orthogonal
public import TruthMines.Results.Estimation.Order
public import TruthMines.Results.Estimation.Span
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mitter's conjecture from a restricted order test

In the Euclidean estimation algebra the Mitter conjecture asserts that
every multiplication operator is affine, and the Levine conjecture
bounds every differential order by two. See Yau, Chen, Jiao, Kang,
Sun and Tao, “Principles of Nonlinear Filtering Theory”, §6.1.

For affine observations, even the restriction of the Levine test to
two repetitions of a single affine multiplier from the algebra followed
by one arbitrary smooth multiplier implies the full Mitter conclusion.
In fact the algebra is solvable. There is no rank hypothesis.

Affineness of the original observations is explicit. For the filtering
operator this is the weak Mitter conjecture, treated in Z. He, “Finite
Euclidean estimation algebras force affine observations”, Theorem 1.
The argument below is independent of that result. The general implication
works for arbitrary lower order coefficients, where affine observations
are a substantive assumption. -/

@[expose] public noncomputable section

open scoped Classical ContDiff RealInnerProductSpace
open Finset Module LieAlgebra
namespace TruthMines.Results.Estimation

attribute [local instance high] lieRingSelfModule

variable {V : Type*} [Fintype V]

variable [DecidableEq V] {J : Type*}

theorem solvable_of_affine_test_proof (L : Op V) (hL : Euclidean L) (h : J → Smooth V)
    [FiniteDimensional ℝ (generated L h)] (ha : ∀ i, IsAffine (h i))
    (ht : AffineTest (generated L h)) : IsSolvable ↥(generated L h) := by
  apply solvable_span
  intro i x hx
  exact affine_radical hL (drift_mem L h) ht x hx (ha i)

/-- Full multiplier rigidity in all ranks under the restricted order test. -/
theorem affine_of_test_proof (L : Op V) (hL : Euclidean L) (h : J → Smooth V)
    [FiniteDimensional ℝ (generated L h)] (ha : ∀ i, IsAffine (h i))
    (ht : AffineTest (generated L h)) (g : Smooth V) (hg : mult g ∈ generated L h) :
    IsAffine g := by
  let _ := solvable_of_affine_test_proof L hL h ha ht
  exact solvable_affine hL (drift_mem L h) (⊤ : LieIdeal ℝ (generated L h))
    ⟨_, hg⟩ (LieSubmodule.mem_top _) rfl

/-- In particular, with affine observations the conjectured Levine order
bound implies the Mitter conjecture for the Stratonovich Zakai operator. -/
theorem mitter_of_levine_proof [Fintype J] (f : V → Smooth V) (h : J → Smooth V)
    [FiniteDimensional ℝ (estimation f h)] (ha : ∀ i, IsAffine (h i))
    (hl : Levine (estimation f h)) (g : Smooth V) (hg : mult g ∈ estimation f h) :
    ∃ (u : Space V) (c : ℝ), ∀ x, g.val x = ⟪u, x⟫ + c := by
  let _ : FiniteDimensional ℝ (generated (zakai f h) h) :=
    inferInstanceAs (FiniteDimensional ℝ (estimation f h))
  exact affine_of_test_proof (zakai f h) (diffusion_euclidean _ _) h ha hl.orderTwo.test g hg

end TruthMines.Results.Estimation
