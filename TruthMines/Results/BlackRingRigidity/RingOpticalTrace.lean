/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingOpticalProjection
public import TruthMines.Results.MyersPerryRigidity.ComponentBounds
import TruthMines.Results.MyersPerryRigidity.OpticalTrace
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Trace on a null level using an arbitrary geometrically normalized
transverse ray. The normalization is dρ(R)=1, not ‖dρ‖=1. -/

@[expose] public noncomputable section
open Set Matrix
open scoped ContDiff
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open TruthMines.Results.MyersPerryRigidity (coords scalarBox)
open TruthMines.Results.MyersPerryRigidity.Multiplier
open TruthMines.Results.MyersPerryRigidity.Optics (cov shape symm_Hess trace_shape outer selfAdj)
namespace TruthMines.Results.BlackRingRigidity.RingOptics

variable {ν : ℝ} {m : Sym2Field5} {U : Set Vec5} {x : Vec5} {u : Scalar}

theorem cd_rate (hν : 0<ν) (h : Patch m U) (hU : U⊆domain ν)
    (hu : ContDiffOn ℝ ∞ u U) : ContDiffOn ℝ ∞ (rate ν u) U :=
  (hu.fderiv_of_isOpen h.ho (by simp)).clm_apply ((ray_cd hν).mono hU)

/-- The two transverse entries of the symmetric Hessian remainder
have equal contraction against the null direction. -/
theorem trace_normal_general {G : Matrix I I ℝ} {n d w R : E} (hg : G.IsSymm)
    (hu : n ⬝ᵥ R=1) (hn : n ⬝ᵥ (G *ᵥ n)=0)
    (hs : (vecMulVec d n+vecMulVec n w).IsSymm) :
    (G*(vecMulVec d n+vecMulVec n w)).trace=2*((G *ᵥ n) ⬝ᵥ d) := by
  have he := selfAdj hs R (G *ᵥ n)
  simp only [add_mulVec,outer,hu,hn,one_smul,zero_smul,zero_add,dotProduct_smul,
    add_dotProduct,smul_dotProduct,smul_eq_mul,mul_one,mul_zero,add_zero] at he
  rw [dotProduct_comm R n,hu] at he
  simp only [mul_one] at he
  rw [mul_add,mul_vecMulVec,mul_vecMulVec,trace_add,trace_vecMulVec,trace_vecMulVec,
    ← selfAdj hg,dotProduct_comm (G *ᵥ n) w,he,dotProduct_comm (G *ᵥ n) d]
  ring

theorem normal_remainder (hν : 0<ν) (hν1 : ν<1) (h : Patch m U) (hx : x∈U)
    (hx' : level ν x=1) (hU : U⊆domain ν) (hu : ContDiffOn ℝ ∞ u U)
    (hc : ∀ y,level ν y=1→y∈U) (hz : ∀ y,level ν y=1→u y=0) :
    ∃ w : E, of (Hess m u x)-rate ν u x • of (Hess m (level ν) x)=
      vecMulVec (cov (rate ν u) x) (cov (level ν) x)+vecMulVec (cov (level ν) x) w := by
  let b := fun j y=>pderiv5 j u y-rate ν u y*pderiv5 j (level ν) y
  have hr := (level_cd hν).mono hU
  have hf := cd_rate hν h hU hu
  have hb (j) : ContDiffOn ℝ ∞ (b j) U :=
    (cd_deriv h hu j).sub (hf.mul (cd_deriv h hr j))
  have hz' (j) (y : Vec5) (hy : level ν y=1) : b j y=0 :=
    sub_eq_zero.mpr (proportional hν hν1 hy (diff h (hc y hy) hu) hz j)
  refine ⟨fun j=>rate ν (b j) x,?_⟩
  ext i j
  have hd := proportional hν hν1 hx' (diff h hx (hb j)) (hz' j) i
  have hs : pderiv5 i (b j) x=pderiv5 i (pderiv5 j u) x-
      pderiv5 i (fun z=>rate ν u z*pderiv5 j (level ν) z) x :=
    TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong_sub basisVec5
      (diff h hx (cd_deriv h hu j)) (diff h hx (hf.mul (cd_deriv h hr j))) _
  rw [hs,pd_prod (diff h hx hf) (diff h hx (cd_deriv h hr j))] at hd
  have hΓ : (∑ k, christoffel5 m x k i j*pderiv5 k u x)=
      rate ν u x*(∑ k, christoffel5 m x k i j*pderiv5 k (level ν) x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _=>?_
    rw [proportional hν hν1 hx' (diff h hx hu) hz k,mul_left_comm]
    rfl
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,of_apply,Hess,hΓ,
    smul_eq_mul,vecMulVec_apply,cov]
  unfold cov at hd
  linear_combination hd

theorem null_cov (ν : ℝ) (m : Sym2Field5) (x : Vec5) (hn : pair m (level ν) (level ν) x=0) :
    cov (level ν) x ⬝ᵥ ((m x)⁻¹ *ᵥ cov (level ν) x)=0 := by
  rw [dotProduct_comm]
  exact hn

theorem box_restriction (hν : 0<ν) (hν1 : ν<1) (h : Patch m U) (hx : x∈U)
    (hx' : level ν x=1) (hU : U⊆domain ν) (hu : ContDiffOn ℝ ∞ u U)
    (hc : ∀ y,level ν y=1→y∈U) (hz : ∀ y,level ν y=1→u y=0)
    (hn : pair m (level ν) (level ν) x=0) :
    scalarBox m u x=rate ν u x*scalarBox m (level ν) x+2*pair m (level ν) (rate ν u) x := by
  obtain ⟨w,hw⟩ := normal_remainder hν hν1 h hx hx' hU hu hc hz
  have hs : (vecMulVec (cov (rate ν u) x) (cov (level ν) x)+
      vecMulVec (cov (level ν) x) w).IsSymm := by
    rw [← hw,IsSymm,transpose_sub,transpose_smul,(symm_Hess h hx hu).eq,
      (symm_Hess h hx ((level_cd hν).mono hU)).eq]
  have he := trace_normal_general (h.hs x hx).inv (ray_cov hν (hU hx)) (null_cov ν m x hn) hs
  rw [← hw,mul_sub,Matrix.mul_smul,trace_sub,trace_smul,smul_eq_mul] at he
  rw [← trace_shape h hx,← trace_shape h hx,add_comm]
  exact sub_eq_iff_eq_add.mp he

end TruthMines.Results.BlackRingRigidity.RingOptics
