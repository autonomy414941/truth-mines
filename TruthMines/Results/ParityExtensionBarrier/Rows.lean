module
public import TruthMines.Results.ParityExtensionBarrier.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An orthonormal description of all rows with a common linear factor. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.ParityExtensionBarrier
noncomputable section

open Module

variable {I : Type} [Fintype I] {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

private theorem coordinates (W : Submodule ℝ (EuclideanSpace ℝ I)) (v : I → W)
    (B : I → I → ℝ) (he : ∀ s t, (v s).val t = B s t) :
    ∃ e : Fin (finrank ℝ W) → I → ℝ, (∀ i, ∑ t, (e i t)^2 = 1) ∧
      ∀ s t, ∑ i, (∑ u, B s u * e i u) * e i t = B s t := by
  let b := stdOrthonormalBasis ℝ W
  let e := fun i t => (b i).val t
  refine ⟨e,?_,?_⟩
  · intro i
    have h : ⟪(b i).val,(b i).val⟫_ℝ = 1 := by
      change ⟪b i,b i⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq,b.norm_eq_one]; norm_num
    simpa only [PiLp.inner_apply,Real.inner_apply,star_trivial,sq,e] using h
  · intro s t
    have hb (i) : (b.repr (v s)) i = ∑ u, B s u * e i u := by
      rw [b.repr_apply_apply]
      change ⟪(b i).val,(v s).val⟫_ℝ = _
      simp only [PiLp.inner_apply,Real.inner_apply,he,e,mul_comm]
    have hh := congrArg (fun x : W => x.val t) (b.sum_repr (v s))
    simpa only [Submodule.coe_sum,WithLp.ofLp_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
      WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,hb,he,e] using hh

public theorem rows (v : I → F) (f : I → F →ₗ[ℝ] ℝ) (r c : I → ℝ)
    (B : I → I → ℝ) (he : ∀ s t, r s * f t (v s) * c t = B s t) :
    ∃ d ≤ finrank ℝ F, ∃ e : Fin d → I → ℝ, (∀ i, ∑ t, (e i t)^2 = 1) ∧
      ∀ s t, ∑ i, (∑ u, B s u * e i u) * e i t = B s t := by
  let g : F →ₗ[ℝ] EuclideanSpace ℝ I := (EuclideanSpace.equiv I ℝ).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.pi fun i => c i • f i)
  let w := fun s => g.rangeRestrict (r s • v s)
  refine ⟨_,LinearMap.finrank_range_le g, coordinates (LinearMap.range g) w B ?_⟩
  intro s t
  change c t * f t (r s • v s) = _
  rw [map_smul,smul_eq_mul,mul_comm,he]

end
end TruthMines.Results.ParityExtensionBarrier
