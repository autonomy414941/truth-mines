module

public import TruthMines.Results.OptimalMatrixOrbitDimension.SingleRowOrbit
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Equal Gram factorizations align by an actual orthogonal or unitary matrix -/

@[expose] public section

open WithLp Matrix
open scoped InnerProductSpace BigOperators Matrix.Norms.Frobenius
namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Extend a range isometry, including rank-deficient maps. -/
theorem align_of_equal_output_norm {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (f g : E →ₗ[𝕜] V) (h : ∀ x, ‖f x‖=‖g x‖) :
    ∃ U : V ≃ₗᵢ[𝕜] V, ∀ x, U (f x)=g x := by
  let q := f.rangeRestrict
  have hq : Function.Surjective q := by
    intro y; obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  have hker : LinearMap.ker q≤LinearMap.ker g := by
    intro x hx
    change g x=0; apply norm_eq_zero.mp; rw [←h]
    change q x=0 at hx
    have hf : f x=0 := congrArg Subtype.val hx
    rw [hf,norm_zero]
  let L : LinearMap.range f →ₗ[𝕜] V := q.liftOfSurjective hq ⟨g,hker⟩
  have hL (x) : L (q x)=g x := LinearMap.equivOfSurjective_apply hq hker
  have hnorm (y : LinearMap.range f) : ‖L y‖=‖y‖ := by
    obtain ⟨x,rfl⟩ := hq y
    rw [hL]; exact (h x).symm
  let e : LinearMap.range f →ₗᵢ[𝕜] V := ⟨L,hnorm⟩
  let U := e.extend
  let E' := LinearIsometryEquiv.ofSurjective U (LinearMap.surjective_of_injective (f:=U.toLinearMap) U.injective)
  refine ⟨E',fun x => ?_⟩
  change e.extend (q x : LinearMap.range f).val=g x
  exact (e.extend_apply (q x)).trans (hL x)

theorem equal_gram_alignment {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    (A B : Matrix ι ν 𝕜) (hg : Aᴴ*A=Bᴴ*B) :
    ∃ U : Matrix.unitaryGroup ι 𝕜, (U : Matrix ι ι 𝕜)*A=B := by
  let f := Matrix.toEuclideanLin A
  let g := Matrix.toEuclideanLin B
  have hop := congrArg (fun X : Matrix ν ν 𝕜 => Matrix.toEuclideanLin X) hg
  change Matrix.toLpLin 2 2 (Aᴴ*A)=Matrix.toLpLin 2 2 (Bᴴ*B) at hop
  rw [Matrix.toLpLin_mul 2 2 2,Matrix.toLpLin_mul 2 2 2] at hop
  change (Matrix.toEuclideanLin Aᴴ).comp f=(Matrix.toEuclideanLin Bᴴ).comp g at hop
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hop
  have hnorm (x) : ‖f x‖=‖g x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hp := congrArg (fun L : EuclideanSpace 𝕜 ν →ₗ[𝕜] EuclideanSpace 𝕜 ν =>
      RCLike.re ⟪L x,x⟫_𝕜) hop
    simpa only [f,g,LinearMap.comp_apply,LinearMap.adjoint_inner_left,inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow,RCLike.ofReal_re] using hp
  obtain ⟨U,hU⟩ := align_of_equal_output_norm f g hnorm
  let b := EuclideanSpace.basisFun ι 𝕜
  let T := U.toMatrix b.toBasis b.toBasis
  refine ⟨⟨T,U.toMatrix_mem_unitaryGroup b b⟩,?_⟩
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLin 2 2 (T*A)=g
  rw [Matrix.toLpLin_mul 2 2 2]
  have hT : Matrix.toEuclideanLin T=U.toLinearMap := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (LinearMap.toMatrix b.toBasis b.toBasis).symm_apply_apply U.toLinearMap
  change (Matrix.toEuclideanLin T).comp f=g
  rw [hT]; exact LinearMap.ext hU

end TruthMines.Results.OptimalMatrixOrbitDimension
