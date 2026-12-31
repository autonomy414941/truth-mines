/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFrameTransportIdentity
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.Algebra
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.EuclideanNormalChart
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeContravariantLie5
import Mathlib.Tactic.NoncommRing

/-!
# The leading divergence and inverse-metric symmetries

For the actual covariant section Killing equation, contraction with
the inverse matrix gives the derivative of the true Riemannian
density. Differentiating the inverse identity also gives preservation
of the contravariant principal tensor. These are local matrix
identities; no divergence or inverse-metric Killing condition is
assumed independently.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

def cylVectorJacobian (X:E→E) (z:E) : Matrix I I ℝ :=
  fun i j=>D j (fun y=>X y i) z

def cylCovariantLie (X:E→E) (G:MetricField) (z:E) : Matrix I I ℝ :=
  matrixDirection X G z+(cylVectorJacobian X z)ᵀ*G z+G z*cylVectorJacobian X z

open TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-- Transport the existing native contravariant Lie derivative result
through the coordinate norm equivalence. This needs no second
implementation of inverse-matrix differentiation. -/
theorem cylKilling_inverse_principal {U:Set E} (hU:IsOpen U) {G:MetricField}
    (hG:∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) U)
    (hd:∀ y∈U,(G y).det≠0) {X:E→E}
    (hX:∀ i,ContDiffOn ℝ ∞ (fun y=>X y i) U)
    {z:E} (hz:z∈U) (hKill:cylCovariantLie X G z=0) :
    cylPrincipalLie X (fun y=>(G y)⁻¹) z=0 := by
  let V:=euclideanCoordinates5 ⁻¹' U
  let x:=euclideanCoordinates5.symm z
  let Y:=euclideanCoordinates5.symm ∘ X ∘ euclideanCoordinates5
  let M:=G ∘ euclideanCoordinates5
  have hx:x∈V := by change euclideanCoordinates5 x∈U;simpa [x] using hz
  have hV:IsOpen V:=hU.preimage euclideanCoordinates5.continuous
  have hM (i j:I):ContDiffOn ℝ ∞ (fun y=>M y i j) V:=
    (hG i j).comp euclideanCoordinates5.contDiff.contDiffOn (fun _ h=>h)
  have hdet (y:Vec5) (hy:y∈V):(M y).det≠0:=hd _ hy
  have hY (y:Vec5) (i:I):Y y i=X (euclideanCoordinates5 y) i:=rfl
  have hj : nativeVectorJacobian5 Y x=cylVectorJacobian X z := by
    ext i j
    unfold nativeVectorJacobian5 cylVectorJacobian
    simp only [hY]
    have h := pderiv5_comp_euclideanCoordinates5 (f:=fun y=>X y i) (x:=x)
      (by simpa only [x,ContinuousLinearEquiv.apply_symm_apply] using
        ((hX i).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) j
    simpa only [Function.comp_def,x,ContinuousLinearEquiv.apply_symm_apply] using h
  have hD (N:MetricField) (hN:∀ i j,ContDiffOn ℝ ∞ (fun y=>N y i j) U) :
      nativeDirectionalMatrix5 Y (N∘euclideanCoordinates5) x=matrixDirection X N z := by
    ext i j
    unfold nativeDirectionalMatrix5 matrixPderiv5 matrixDirection cylDirection
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hY,x,ContinuousLinearEquiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun a _=>?_
    change X z a*pderiv5 a (fun y=>N (euclideanCoordinates5 y) i j) (euclideanCoordinates5.symm z)=
      X z a*D a (fun y=>N y i j) z
    congr 1
    simpa only [Function.comp_def,ContinuousLinearEquiv.apply_symm_apply] using
      pderiv5_comp_euclideanCoordinates5 (f:=fun y=>N y i j) (x:=euclideanCoordinates5.symm z)
        (by simpa using ((hN i j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) a
  have hInv (i j:I):ContDiffOn ℝ ∞ (fun y=>(G y)⁻¹ i j) U := by
    intro y hy
    exact (TruthMines.Core.Analysis.MatrixSmoothness.contDiffAt_inv_entry
      (fun a b=>(hG a b).contDiffAt (hU.mem_nhds hy)) (hd y hy) i j).contDiffWithinAt
  have hcov:nativeLieCovariantMatrix5 Y M x=cylCovariantLie X G z := by
    unfold nativeLieCovariantMatrix5 cylCovariantLie
    rw [hj,hD G hG]
    simp [M,x]
  have hcontra:nativeLieContravariantMatrix5 Y (fun y=>(M y)⁻¹) x=
      cylPrincipalLie X (fun y=>(G y)⁻¹) z := by
    unfold nativeLieContravariantMatrix5
    rw [hj,show (fun y=>(M y)⁻¹)=(fun y=>(G y)⁻¹)∘euclideanCoordinates5 from rfl,
      hD _ hInv]
    ext i j
    simp [cylPrincipalLie,matrixDirection,cylVectorJacobian,M,x,
      Matrix.mul_apply,Matrix.sub_apply,Finset.sum_add_distrib]
    ring
  rw [←hcontra,nativeLieContravariant_inv5 hV Y hM hdet hx,hcov,hKill,mul_zero,zero_mul,neg_zero]

/-- An actual coordinate vector directional derivative is evaluation
of the Fréchet derivative on that vector. -/
lemma cylDirection_eq_fderiv (X:E→E) (f:E→ℝ) (z:E) :
    cylDirection X f z=fderiv ℝ f z (X z) := by
  unfold cylDirection D Coordinate.partialAlong
  conv_rhs => rw [←NormalChart4.sum_e (X z)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _=>by rw [map_smul]; rfl

def cylMetricDensity (G:MetricField) (z:E) : ℝ := Real.sqrt |(G z).det|

/-- Jacobi's determinant formula gives the exact density derivative
in the true local coordinates. -/
lemma cylMetricDensity_direction {U:Set E} (hU:IsOpen U) {G:MetricField}
    (hG:∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) U) {X:E→E}
    {z:E} (hz:z∈U) (hd:(G z).det≠0) :
    cylDirection X (cylMetricDensity G) z=
      (cylMetricDensity G z/2)*Matrix.trace ((G z)⁻¹*matrixDirection X G z) := by
  have h := TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.hasFDerivWithinAt_sqrt_abs_det (s:=U)
    (fun i j=>((hG i j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt.hasFDerivWithinAt)
    (isUnit_iff_ne_zero.mpr hd)
  have hh:=h.hasFDerivAt (hU.mem_nhds hz)
  rw [cylDirection_eq_fderiv]
  unfold cylMetricDensity
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,smul_eq_mul,Matrix.trace,
    Matrix.diag,Matrix.mul_apply,matrixDirection,cylDirection_eq_fderiv]
  rw [div_eq_mul_inv,mul_comm (Real.sqrt _) ((2:ℝ)⁻¹)]

theorem cylKilling_density_divergence {U:Set E} (hU:IsOpen U) {G:MetricField}
    (hG:∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) U)
    {X:E→E} {z:E} (hz:z∈U) (hd:(G z).det≠0)
    (hKill:cylCovariantLie X G z=0) :
    cylDiv (cylMetricDensity G) X z=0 := by
  let A:=cylVectorJacobian X z
  let B:=G z
  let μ:=cylMetricDensity G
  have hμpos:0<μ z:=Real.sqrt_pos.mpr (abs_pos.mpr hd)
  have he:matrixDirection X G z=-(Aᵀ*B)-B*A := by
    change matrixDirection X G z+Aᵀ*B+B*A=0 at hKill
    have hh:=eq_neg_of_add_eq_zero_left (show matrixDirection X G z+(Aᵀ*B+B*A)=0 by
      rw [←add_assoc];exact hKill)
    rw [hh]
    abel
  have hB₁:B⁻¹*B=1:=Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)
  have hB₂:B*B⁻¹=1:=Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)
  have hm: B⁻¹*matrixDirection X G z=-(B⁻¹*Aᵀ*B)-A := by
    rw [he]
    calc
      _=-(B⁻¹*Aᵀ*B)-(B⁻¹*B)*A := by noncomm_ring
      _=_ := by rw [hB₁,one_mul]
  have ht:Matrix.trace (B⁻¹*Aᵀ*B)=Matrix.trace A := by
    rw [Matrix.trace_mul_comm (B⁻¹*Aᵀ) B,←mul_assoc,hB₂,one_mul,Matrix.trace_transpose]
  have hdir:=cylMetricDensity_direction hU hG (X:=X) hz hd
  rw [hm,Matrix.trace_sub,Matrix.trace_neg,ht] at hdir
  have hdiff : DifferentiableAt ℝ μ z := by
    let H:=cylMetricDensity G
    have h := TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.hasFDerivWithinAt_sqrt_abs_det (s:=U)
      (fun i j=>((hG i j).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt.hasFDerivWithinAt)
      (isUnit_iff_ne_zero.mpr hd)
    exact (h.hasFDerivAt (hU.mem_nhds hz)).differentiableAt
  have hlog:cylDirection X (fun y=>Real.log (μ y)) z=(μ z)⁻¹*cylDirection X μ z := by
    rw [cylDirection_eq_fderiv,cylDirection_eq_fderiv,
      (hdiff.hasFDerivAt.log hμpos.ne').fderiv]
    rfl
  change cylDiv μ X z=0
  unfold cylDiv cylPlainDiv
  rw [hlog,hdir]
  change Matrix.trace A+(μ z)⁻¹*(μ z/2*(-Matrix.trace A-Matrix.trace A))=0
  field_simp [hμpos.ne']
  ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
