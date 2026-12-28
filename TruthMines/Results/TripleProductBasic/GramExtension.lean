/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Extension from the Gram matrices of translates
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open scoped Classical InnerProductSpace

namespace Fourier

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type}

/-- The generators span a dense subspace, without a freeness assumption. -/
@[expose] public def Total (X : I → E) : Prop :=
  Dense (Submodule.span ℂ (Set.range X) : Set E)

variable {X Y : I → E}

public lemma Total.congr_range (hx : Total X) (he : Set.range X ⊆ Set.range Y) : Total Y :=
  Dense.mono (Submodule.span_mono he) hx

public lemma Total.dense (hx : Total X) : DenseRange (Finsupp.linearCombination ℂ X) := by
  change Dense (LinearMap.range (Finsupp.linearCombination ℂ X) : Set E)
  rw [Finsupp.range_linearCombination]
  exact hx

public lemma Total.ext (hx : Total X) {U V : E ≃ₗᵢ[ℂ] E}
    (h : ∀ i, U (X i) = V (X i)) : U = V := by
  let A := U.toLinearIsometry.toContinuousLinearMap
  let B := V.toLinearIsometry.toContinuousLinearMap
  have he : A = B := ContinuousLinearMap.ext_on hx (by rintro _ ⟨i,rfl⟩; exact h i)
  exact LinearIsometryEquiv.ext fun x => DFunLike.congr_fun he x

private lemma norm_combination
    (h : ∀ i j, ⟪Y i, Y j⟫_ℂ = ⟪X i, X j⟫_ℂ) (a : I →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ Y a‖ = ‖Finsupp.linearCombination ℂ X a‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,inner_sum,sum_inner,inner_smul_left,
    inner_smul_right,h]

/-- A Gram-preserving assignment on total families determines a unitary. -/
public lemma Total.unitary [CompleteSpace E] (hx : Total X) (hy : Total Y)
    (h : ∀ i j, ⟪Y i, Y j⟫_ℂ = ⟪X i, X j⟫_ℂ) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ i, U (X i) = Y i := by
  let T := LinearEquiv.refl ℂ (I →₀ ℂ)
  let A := Finsupp.linearCombination ℂ X
  let B := Finsupp.linearCombination ℂ Y
  have hn : ∀ a, ‖B (T a)‖ = ‖A a‖ := norm_combination h
  refine ⟨T.extendOfIsometry A B hx.dense hy.dense hn,fun i => ?_⟩
  have he := T.extendOfIsometry_eq A B hx.dense hy.dense hn (Finsupp.single i 1)
  simpa only [A,B,T,LinearEquiv.refl_apply,Finsupp.linearCombination_single,one_smul] using he

end Fourier

end TruthMines.Results.TripleProductBasic
