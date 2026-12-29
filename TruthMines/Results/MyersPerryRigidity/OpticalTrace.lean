module
public import TruthMines.Results.MyersPerryRigidity.OpticalProjection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

/-! The wave trace of functions vanishing on a null level. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Multiplier
namespace Optics

variable {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {u : Scalar}

theorem cd_radial (h : Patch m U) (hr : ContDiffOn ℝ ∞ radius U) (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (radial u) U := by
  unfold radial cov dotProduct
  exact ContDiffOn.sum fun i _ => (cd_deriv h hr i).mul (cd_deriv h hu i)

theorem symm_Hess (h : Patch m U) (hx : x ∈ U) (hu : ContDiffOn ℝ ∞ u U) :
    (of (Hess m u x)).IsSymm := by
  ext i j
  exact hess_symm h hx hu j i

theorem trace_shape (h : Patch m U) (hx : x ∈ U) (u : Scalar) :
    (shape m u x).trace = scalarBox m u x := by
  simp only [trace,shape,diag_apply,mul_apply,of_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· * Hess m u x j i) (inv_symm h hx _ _)

/-- On the null cylinder, symmetry determines the missing normal derivative
after the tangential identity has been differentiated. -/
theorem trace_normal {G : Mat} {n d w : E} (hg : G.IsSymm)
    (hu : n ⬝ᵥ n = 1) (hn : n ⬝ᵥ (G *ᵥ n) = 0)
    (hs : (vecMulVec d n + vecMulVec n w).IsSymm) :
    (G * (vecMulVec d n + vecMulVec n w)).trace = 2 * ((G *ᵥ n) ⬝ᵥ d) := by
  have he := selfAdj hs n (G *ᵥ n)
  simp only [add_mulVec,outer,hu,hn,one_smul,zero_smul,zero_add,dotProduct_smul,
    add_dotProduct,smul_dotProduct,smul_eq_mul,mul_one,mul_zero,add_zero] at he
  rw [mul_add,mul_vecMulVec,mul_vecMulVec,trace_add,trace_vecMulVec,trace_vecMulVec,
    ← selfAdj hg,dotProduct_comm (G *ᵥ n) w,he,dotProduct_comm (G *ᵥ n) d]
  ring

theorem normal_remainder (h : Patch m U) (hx : x ∈ U) (hx' : radius x = 1)
    (hr : ContDiffOn ℝ ∞ radius U) (hu : ContDiffOn ℝ ∞ u U)
    (hc : horizon ⊆ U) (hz : ∀ y, radius y = 1 → u y = 0) :
    ∃ w : E, of (Hess m u x) - radial u x • of (Hess m radius x) =
      vecMulVec (cov (radial u) x) (cov radius x) + vecMulVec (cov radius x) w := by
  let b := fun j y => pderiv5 j u y - radial u y * pderiv5 j radius y
  have hf := cd_radial h hr hu
  have hb (j) : ContDiffOn ℝ ∞ (b j) U :=
    (cd_deriv h hu j).sub (hf.mul (cd_deriv h hr j))
  have hz' (j) (y : Vec5) (hy : radius y = 1) : b j y = 0 :=
    sub_eq_zero.mpr (proportional hy (diff h (hc hy) hu) hz j)
  refine ⟨fun j => radial (b j) x,?_⟩
  ext i j
  have hd := proportional hx' (diff h hx (hb j)) (hz' j) i
  have hs : pderiv5 i (b j) x = pderiv5 i (pderiv5 j u) x -
      pderiv5 i (fun z => radial u z * pderiv5 j radius z) x :=
    Coordinate.partialAlong_sub basisVec5 (diff h hx (cd_deriv h hu j))
      (diff h hx (hf.mul (cd_deriv h hr j))) _
  rw [hs,pd_prod (diff h hx hf) (diff h hx (cd_deriv h hr j))] at hd
  have hΓ :
      (∑ k, christoffel5 m x k i j * pderiv5 k u x) =
      radial u x * (∑ k, christoffel5 m x k i j * pderiv5 k radius x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [proportional hx' (diff h hx hu) hz k,mul_left_comm]
    rfl
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,of_apply,Hess,hΓ,
    smul_eq_mul,vecMulVec_apply,cov]
  unfold cov at hd
  linear_combination hd

theorem null_cov (m : Sym2Field5) (x : Vec5) (hn : pair m radius radius x = 0) :
    cov radius x ⬝ᵥ ((m x)⁻¹ *ᵥ cov radius x) = 0 := by
  rw [dotProduct_comm]
  exact hn

theorem box_restriction (h : Patch m U) (hx : x ∈ U) (hx' : radius x = 1)
    (hr : ContDiffOn ℝ ∞ radius U) (hu : ContDiffOn ℝ ∞ u U)
    (hc : horizon ⊆ U) (hz : ∀ y, radius y = 1 → u y = 0) (hn : pair m radius radius x = 0) :
    scalarBox m u x = radial u x * scalarBox m radius x + 2 * pair m radius (radial u) x := by
  obtain ⟨w,hw⟩ := normal_remainder h hx hx' hr hu hc hz
  have hs : (vecMulVec (cov (radial u) x) (cov radius x) +
      vecMulVec (cov radius x) w).IsSymm := by
    rw [← hw, IsSymm,transpose_sub,transpose_smul,(symm_Hess h hx hu).eq,(symm_Hess h hx hr).eq]
  have he := trace_normal (h.hs x hx).inv (unit_cov (zero_lt_one.trans_le hx'.ge))
    (null_cov m x hn) hs
  rw [← hw,mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul] at he
  rw [← trace_shape h hx,← trace_shape h hx,add_comm]
  exact sub_eq_iff_eq_add.mp he

end Optics

end TruthMines.Results.MyersPerryRigidity
