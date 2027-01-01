/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingStationaryFlowDifferential5
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.UnadaptedRigidityPushforward5
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma bilinForm5_dotProduct (M : Matrix (Fin 5) (Fin 5) ℝ) (u v : Vec5) :
    bilinForm5 M u v=(fun i => u i) ⬝ᵥ M *ᵥ (fun i => v i) := by
  unfold bilinForm5 Matrix.mulVec dotProduct
  simp_rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma jacobianMat5_mulVec_deriv {F : Vec5→Vec5} {x : Vec5} (hF : DifferentiableAt ℝ F x) (v : Vec5) :
    jacobianMat5 F x *ᵥ (fun i => v i)=(fun i => fderiv ℝ F x v i) := by
  funext i
  have h : ∀ k, jacobianMat5 F x i k=(fderiv ℝ F x (basisVec5 k)) i := by
    intro k
    unfold jacobianMat5 Coordinate.jacobian Coordinate.partialAlong
    change fderiv ℝ ((proj5CLM i : Vec5→ℝ) ∘ F) x (basisVec5 k)=_
    rw [fderiv_comp x (proj5CLM i).differentiableAt hF,ContinuousLinearMap.comp_apply,ContinuousLinearMap.fderiv]
    rfl
  simp only [Matrix.mulVec,dotProduct,h]
  conv_rhs => rw [vec5_eq_sum_proj_basis v,map_sum]
  simp only [map_smul,piLp_sum_apply,PiLp.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun k _ => mul_comm _ _

lemma bilinForm5_pullback {F : Vec5→Vec5} {x : Vec5} (hF : DifferentiableAt ℝ F x)
    (g : Sym2Field5) (u v : Vec5) :
    bilinForm5 (pullbackSym2_5 F g x) u v=
      bilinForm5 (g (F x)) (fderiv ℝ F x u) (fderiv ℝ F x v) := by
  simp only [bilinForm5_dotProduct,pullbackSym2_5]
  rw [←jacobianMat5_mulVec_deriv hF u,←jacobianMat5_mulVec_deriv hF v]
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]

lemma pullbackSym2_5_smooth {U V : Set Vec5} (hU : IsOpen U)
    {F : Vec5→Vec5} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) {g : Sym2Field5}
    (hg : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g y i j) V) (hm : MapsTo F U V) (i j : Fin 5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => pullbackSym2_5 F g x i j) U := by
  simp only [pullbackSym2_5,Matrix.mul_apply,Matrix.transpose_apply]
  exact ContDiffOn.sum fun k _ => (ContDiffOn.sum fun l _ =>
    (Coordinate.smooth_jacobian_entry basisVec5 proj5CLM hU hF l i).mul ((hg l k).comp hF hm)).mul
      (Coordinate.smooth_jacobian_entry basisVec5 proj5CLM hU hF k j)

lemma derivative_inverse_right {U V : Set Vec5} (hU : IsOpen U) (hV : IsOpen V)
    {F G : Vec5→Vec5} (hf : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) G V)
    (hmF : MapsTo F U V) (hmG : MapsTo G V U) (hl : ∀ x∈U, G (F x)=x) (hr : ∀ y∈V, F (G y)=y)
    {x : Vec5} (hx : x∈U) (v : Vec5) :
    fderiv ℝ F x (fderiv ℝ G (F x) v)=v := by
  have hy := hmF hx
  have hdF := ((hf.contDiffAt (hU.mem_nhds (hmG hy))).differentiableAt (by simp)).hasFDerivAt
  have hdG := ((hg.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hh := hdF.comp (F x) hdG
  have he : (F ∘ G)=ᶠ[𝓝 (F x)] id := by
    filter_upwards [hV.mem_nhds hy] with y hy
    exact hr y hy
  have h := DFunLike.congr_fun ((hh.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id (F x))) v
  rw [hl x hx] at h
  exact h

lemma pullback_lorentzian_of_inverse {U V : Set Vec5} (hU : IsOpen U) (hV : IsOpen V)
    {F G : Vec5→Vec5} (hf : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) G V)
    (hmF : MapsTo F U V) (hmG : MapsTo G V U) (hl : ∀ x∈U, G (F x)=x) (hr : ∀ y∈V, F (G y)=y)
    {g : Sym2Field5} (h : IsLorentzianMetric5 g V) :
    IsLorentzianMetric5 (pullbackSym2_5 F g) U := by
  intro x hx
  let J := jacobianMat5 F x
  let M := g (F x)
  have hM := h _ (hmF hx)
  have hJ := (jacobianMat5_left_right_inv hU hV hf hg hmF hmG hl hr).1 x hx
  have hd := congr_arg Matrix.det hJ
  rw [Matrix.det_mul,Matrix.det_one] at hd
  have hJn : J.det≠0 := by intro hz; change _ * J.det=1 at hd; rw [hz,mul_zero] at hd; norm_num at hd
  have hdF := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hright := derivative_inverse_right hU hV hf hg hmF hmG hl hr hx
  refine ⟨?_,?_,?_,?_⟩
  · change (J.transpose*M*J).transpose=J.transpose*M*J
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hM.isSymm]
    exact (Matrix.mul_assoc _ _ _).symm
  · change (J.transpose*M*J).det<0
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
    calc
      J.det*M.det*J.det=J.det^2*M.det := by ring
      _ <0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hJn) hM.det_neg
  · obtain ⟨t,ht⟩ := hM.timelike_exists
    refine ⟨fderiv ℝ G (F x) t,?_⟩
    unfold quadForm5
    rw [bilinForm5_pullback hdF,hright]
    exact ht
  · obtain ⟨e,he⟩ := hM.spacelike4_exists
    refine ⟨fun i => fderiv ℝ G (F x) (e i),?_⟩
    intro c hc
    unfold quadForm5
    rw [bilinForm5_pullback hdF,map_sum]
    simp_rw [map_smul,hright]
    exact he c hc

theorem pullback_vacuum_of_inverse {U V : Set Vec5} (hU : IsOpen U)
    {F G : Vec5→Vec5} (hf : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hG : ContDiffOn ℝ (⊤ : ℕ∞) G V)
    (hmF : MapsTo F U V) (hmG : MapsTo G V U) (hl : ∀ x∈U, G (F x)=x) (hr : ∀ y∈V, F (G y)=y)
    {g : Sym2Field5} (hg : SatisfiesEinsteinVacuum5 g V) :
    SatisfiesEinsteinVacuum5 (pullbackSym2_5 F g) U := by
  have hreg := pullbackSym2_5_smooth hU hf hg.smooth hmF
  have hLor := pullback_lorentzian_of_inverse hU hg.isOpen_domain hf hG hmF hmG hl hr hg.lorentzian
  refine ⟨hU,hreg,hLor,?_⟩
  intro x hx i j
  have he := Coordinate.ricci_pullback basisVec5 proj5CLM vec5_eq_sum_proj_basis hU hg.isOpen_domain hf hmF hg.smooth
    (fun y hy => (hg.lorentzian y hy).isSymm) hreg (fun _ _ => rfl)
    (fun y hy => (hLor y hy).det_neg.ne) (fun y hy => (hg.lorentzian y hy).det_neg.ne) hx i j
  change ricci5 (pullbackSym2_5 F g) x i j=∑ a : Fin 5,∑ b : Fin 5,
    ricci5 g (F x) a b*jacobianMat5 F x a i*jacobianMat5 F x b j at he
  rw [he]
  simp [hg.ricci_zero _ (hmF hx)]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
