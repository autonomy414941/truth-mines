module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Interlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TruthMines.Results.DistributedReadoutBarrier.Rayleigh
/-! Orthogonal projections in the column-vector convention. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace Interlace

variable {β : Type} [Fintype β] [DecidableEq β]


variable {S T : ColSpace β}

@[expose] public def asEuclidean (S : ColSpace β) : Submodule ℂ (EuclideanSpace ℂ β) :=
  S.comap ((WithLp.linearEquiv 2 ℂ (β → ℂ)).toLinearMap)

@[expose] public def proj (S : ColSpace β) : Op β :=
  Matrix.toEuclideanLin.symm (asEuclidean S).starProjection.toLinearMap

public theorem self (S : ColSpace β) : (proj S).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff,proj,LinearEquiv.apply_symm_apply]
  exact Submodule.starProjection_isSymmetric (asEuclidean S)

private theorem apply_proj (S : ColSpace β) (x : β → ℂ) :
    WithLp.toLp 2 (proj S *ᵥ x) = (asEuclidean S).starProjection (WithLp.toLp 2 x) := by
  change (Matrix.toEuclideanLin (proj S)) (WithLp.toLp 2 x) = _
  rw [proj, LinearEquiv.apply_symm_apply]
  rfl

public theorem projected (S : ColSpace β) (x : β → ℂ) : proj S *ᵥ x ∈ S := by
  have h := (asEuclidean S).starProjection_apply_mem (WithLp.toLp 2 x)
  rw [← apply_proj] at h
  exact h

public theorem fixes {x : β → ℂ} (h : x ∈ S) : proj S *ᵥ x = x := by
  apply WithLp.toLp_injective 2
  rw [apply_proj]
  exact Submodule.starProjection_eq_self_iff.mpr h

public theorem absorbs (h : S ≤ T) : proj T * proj S = proj S := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, fixes (h (projected _ _))]

public theorem absorbs' (h : S ≤ T) : proj S * proj T = proj S := by
  have he := congrArg Matrix.conjTranspose (absorbs h)
  rwa [Matrix.conjTranspose_mul, (self T).eq, (self S).eq] at he

public theorem commutes {A : Op β} (ha : A.IsHermitian) (hp : preserves A S) :
    A * proj S = proj S * A := by
  have he : proj S * A * proj S = A * proj S := by
    apply Matrix.ext_of_mulVec_single
    intro i
    simp only [← Matrix.mulVec_mulVec]
    exact fixes (hp _ (projected _ _))
  have he' := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ha.eq,(self S).eq,← Matrix.mul_assoc] at he'
  exact he.symm.trans he'

public theorem kills {x : β → ℂ} (h : ∀ y ∈ S, star x ⬝ᵥ y = 0) :
    proj S *ᵥ x = 0 := by
  have hz : vectorNormSq (proj S *ᵥ x) = 0 := by
    rw [← norm_self]
    unfold overlap
    rw [Matrix.star_mulVec, (self S).eq, ← Matrix.dotProduct_mulVec, fixes (projected _ _),
      h _ (projected _ _),Complex.zero_re]
  funext i
  simpa using (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (mem_univ i)

end Interlace

end
end TruthMines.Results.DistributedReadoutBarrier
