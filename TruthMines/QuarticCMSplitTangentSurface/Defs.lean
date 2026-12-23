module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Subtori
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Split-tangent holomorphic surface definitions on real-multiplication complex four-tori

This module sets up the geometric and exterior-algebraic definitions for studying holomorphic
immersions `f : M → ComplexTorus L` of compact connected complex surfaces into a four-dimensional
complex torus `ComplexTorus L = V ⧸ L` equipped with a real-multiplication eigenplane decomposition
`V = T₁ ⊕ T₂` (`dim_ℂ T₁ = dim_ℂ T₂ = 2`, `L ∩ T₁ = L ∩ T₂ = {0}`).

References:
- E. Markman, *Weil classes on abelian varieties* (`https://arxiv.org/abs/2509.23079`, Question 11.2.2).
- D. Bhattacharjee and U. Bhattacharya, *Secant Objects for Weil Classes on Abelian Varieties*
  (`https://doi.org/10.20944/preprints202611.0672.v1`, Lemma `lem:freegerm`,
  Theorem `thm:quarticlocal`, and Remark `rem:question1122`).
-/

namespace TruthMines.QuarticCMSplitTangentSurface

@[expose] public section

open TruthMines.Core.Geometry.Hodge
open scoped Manifold Topology ContDiff

noncomputable section

/-- Real-multiplication eigenplane decomposition of the universal cover `V` of a complex four-torus
`ComplexTorus L = V ⧸ L`: `V = T₁ ⊕ T₂` splits into two complementary two-dimensional complex
eigenplanes `T₁, T₂`, each meeting the discrete period lattice `L` only at `0` (equivalently, both
eigenprojections `pr₁|_L : L → T₁` and `pr₂|_L : L → T₂` are injective, as holds for every full
real-multiplication lattice over a real quadratic field `F₀`). -/
structure RMEigenDecomposition (V : Type*) [AddCommGroup V] [Module ℂ V]
    (L : Submodule ℤ V) where
  /-- First two-dimensional complex eigenplane `T₁ ≤ V`. -/
  T₁ : Submodule ℂ V
  /-- Second two-dimensional complex eigenplane `T₂ ≤ V`. -/
  T₂ : Submodule ℂ V
  /-- Direct-sum decomposition `V = T₁ ⊕ T₂`. -/
  isCompl : IsCompl T₁ T₂
  /-- Complex dimension `dim_ℂ T₁ = 2`. -/
  finrank_T₁ : Module.finrank ℂ T₁ = 2
  /-- Complex dimension `dim_ℂ T₂ = 2`. -/
  finrank_T₂ : Module.finrank ℂ T₂ = 2
  /-- Chosen complex basis of `T₁` specifying the generator `π₁ ∈ ⋀² T₁ ⊂ ⋀² V`. -/
  basis₁ : Module.Basis (Fin 2) ℂ T₁
  /-- Chosen complex basis of `T₂` specifying the generator `π₂ ∈ ⋀² T₂ ⊂ ⋀² V`. -/
  basis₂ : Module.Basis (Fin 2) ℂ T₂
  /-- Injectivity of `pr₂|_L`: no nonzero period lies in `T₁`. -/
  lattice_disjoint_T₁ : ∀ l ∈ L, l ∈ T₁ → l = 0
  /-- Injectivity of `pr₁|_L`: no nonzero period lies in `T₂`. -/
  lattice_disjoint_T₂ : ∀ l ∈ L, l ∈ T₂ → l = 0

namespace RMEigenDecomposition

section Algebraic

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {L : Submodule ℤ V}

/-- Swapping the two real-multiplication eigenplanes `T₁` and `T₂`. -/
def symm (D : RMEigenDecomposition V L) : RMEigenDecomposition V L where
  T₁ := D.T₂
  T₂ := D.T₁
  isCompl := D.isCompl.symm
  finrank_T₁ := D.finrank_T₂
  finrank_T₂ := D.finrank_T₁
  basis₁ := D.basis₂
  basis₂ := D.basis₁
  lattice_disjoint_T₁ := D.lattice_disjoint_T₂
  lattice_disjoint_T₂ := D.lattice_disjoint_T₁

/-- Ambient complex dimension `dim_ℂ V = 4` of any space admitting `RMEigenDecomposition`. -/
theorem finrank_ambient (D : RMEigenDecomposition V L) : Module.finrank ℂ V = 4 := by
  have h1 : Module.Finite ℂ D.T₁ := Module.finite_of_finrank_pos (by rw [D.finrank_T₁]; omega)
  have h2 : Module.Finite ℂ D.T₂ := Module.finite_of_finrank_pos (by rw [D.finrank_T₂]; omega)
  have heq := D.T₁.prodEquivOfIsCompl D.T₂ D.isCompl
  rw [← heq.finrank_eq, Module.finrank_prod, D.finrank_T₁, D.finrank_T₂]

/-- Fundamental eigen-bivector `π₁ = e₀ ∧ e₁ ∈ ExteriorAlgebra ℂ V` of the first eigenplane `T₁`. -/
def eigenBivector₁ (D : RMEigenDecomposition V L) : ExteriorAlgebra ℂ V :=
  ExteriorAlgebra.ι ℂ (D.basis₁ 0 : V) * ExteriorAlgebra.ι ℂ (D.basis₁ 1 : V)

/-- Fundamental eigen-bivector `π₂ = f₀ ∧ f₁ ∈ ExteriorAlgebra ℂ V` of the second eigenplane `T₂`. -/
def eigenBivector₂ (D : RMEigenDecomposition V L) : ExteriorAlgebra ℂ V :=
  ExteriorAlgebra.ι ℂ (D.basis₂ 0 : V) * ExteriorAlgebra.ι ℂ (D.basis₂ 1 : V)

end Algebraic

section ContinuousProjections

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : Submodule ℤ V}

/-- Continuous `ℂ`-linear projection `V →L[ℂ] T₁` along `T₂`. -/
def proj₁ (D : RMEigenDecomposition V L) : V →L[ℂ] D.T₁ :=
  (D.T₁.projectionOnto D.T₂ D.isCompl).toContinuousLinearMap

/-- Continuous `ℂ`-linear projection `V →L[ℂ] T₂` along `T₁`. -/
def proj₂ (D : RMEigenDecomposition V L) : V →L[ℂ] D.T₂ :=
  (D.T₂.projectionOnto D.T₁ D.isCompl.symm).toContinuousLinearMap

theorem proj₁_add_proj₂ (D : RMEigenDecomposition V L) (v : V) :
    (D.proj₁ v : V) + (D.proj₂ v : V) = v :=
  Submodule.projection_add_projection_eq_self D.isCompl v

end ContinuousProjections

end RMEigenDecomposition

/-- Canonical exterior-algebra projection `⋀* V →ₐ[ℂ] ⋀* (V ⧸ W)` onto the normal exterior algebra
of a complex subspace `W ≤ V`. -/
def normalExteriorProj {V : Type*} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) :
    ExteriorAlgebra ℂ V →ₐ[ℂ] ExteriorAlgebra ℂ (V ⧸ W) :=
  ExteriorAlgebra.lift ℂ ⟨(ExteriorAlgebra.ι ℂ).comp W.mkQ, fun _ => by simp⟩

/-- The local free-germ annihilation condition of Bhattacharjee–Bhattacharya (`lem:freegerm` and
`thm:quarticlocal(ii)-(iii)`): both real-multiplication eigen-bivectors `π₁, π₂ ∈ ⋀² V` map to `0`
in the normal exterior algebra `⋀* (V ⧸ W)`. -/
def RMEigenDecomposition.KillsBothEigenBivectors {V : Type*} [AddCommGroup V] [Module ℂ V]
    {L : Submodule ℤ V} (D : RMEigenDecomposition V L) (W : Submodule ℂ V) : Prop :=
  normalExteriorProj W D.eigenBivector₁ = 0 ∧ normalExteriorProj W D.eigenBivector₂ = 0

/-- The complex tangent plane `Df_p(T_p M) ≤ V` of a map `f : M → ComplexTorus L` at `p : M`,
measured in the canonical translation-invariant tangent coordinates of `torusChartedSpace L`. -/
def tangentPlane {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L : Submodule ℤ V) [DiscreteTopology L]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (f : M → ComplexTorus L) (p : M) : Submodule ℂ V :=
  let _ := torusChartedSpace L
  LinearMap.range (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) f p).toLinearMap

end
end
end TruthMines.QuarticCMSplitTangentSurface
