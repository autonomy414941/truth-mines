/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicScalarDivergence
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingWaveAlgebra5

/-!
# Scalar wave naturality in the genuine logarithmic chart

The already verified coordinate Levi-Civita pullback law cancels
the second differential of the coordinate map in the scalar
Hessian. Contracting by the exact inverse pullback metric gives
the scalar wave naturality needed for each actual affine-frame
curvature component. No coordinate-invariant scalar wave
assumption is added.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

def chartJacobian (F:E→E) (z:E) : Matrix I I ℝ :=
  Coordinate.jacobian e (fun i=>ContinuousLinearMap.proj i) F z

lemma chartJacobian_apply {F:E→E} {z:E} (hF:DifferentiableAt ℝ F z) (i j:I) :
    chartJacobian F z i j=fderiv ℝ F z (e j) i := by
  unfold chartJacobian Coordinate.jacobian Coordinate.partialAlong
  have h:=((ContinuousLinearMap.proj i:E→L[ℝ]ℝ).hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  exact congrArg (fun L:E→L[ℝ]ℝ=>L (e j)) h

lemma chartD_comp {F:E→E} {f:E→ℝ} {z:E} (hF:DifferentiableAt ℝ F z)
    (hf:DifferentiableAt ℝ f (F z)) (i:I) :
    D i (f∘F) z=∑ j:I,chartJacobian F z j i*D j f (F z) := by
  unfold D Coordinate.partialAlong
  rw [fderiv_comp z hf hF,ContinuousLinearMap.comp_apply]
  conv_lhs => rw [←NormalChart4.sum_e (fderiv ℝ F z (e i))]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [map_smul,smul_eq_mul,chartJacobian_apply hF]

def chartScalarHessian (g:MetricField) (f:E→ℝ) (z:E) (i j:I) : ℝ :=
  D i (D j f) z-∑ k:I,Coordinate.christoffel D g z k i j*D k f z

/-- The true Hessian pullback, derived explicitly from the actual
coordinate connection transformation. -/
theorem chartScalarHessian_pullback {U V:Set E} (hU:IsOpen U) (hV:IsOpen V)
    {F:E→E} (hF:ContDiffOn ℝ ∞ F U) (hm:MapsTo F U V)
    {G g:MetricField}
    (hG:∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) V)
    (hs:∀ y∈V,(G y).IsSymm)
    (hdetG:∀ y∈V,(G y).det≠0) (hdetg:∀ z∈U,(g z).det≠0)
    (hpb:∀ z∈U,g z=(chartJacobian F z)ᵀ*G (F z)*chartJacobian F z)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f V) {z:E} (hz:z∈U) (a b:I) :
    chartScalarHessian g (f∘F) z a b=
      ∑ i:I,∑ j:I,chartJacobian F z i a*chartJacobian F z j b*chartScalarHessian G f (F z) i j := by
  let J:=chartJacobian F
  let d:=fun i=>D i f
  have hfd (z:E) (hz:z∈U):DifferentiableAt ℝ F z:=
    ((hF.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  have hd (z:E) (hz:z∈V):DifferentiableAt ℝ f z:=
    ((hf.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp))
  have hds (i:I):ContDiffOn ℝ ∞ (d i) V:=D_smooth hV hf i
  have hJ (i j:I):ContDiffOn ℝ ∞ (fun y=>J y i j) U :=
    Coordinate.smooth_jacobian_entry e (fun i=>ContinuousLinearMap.proj i) hU hF i j
  have hD (i:I) (y:E) (hy:y∈U):D i (f∘F) y=∑ j:I,J y j i*d j (F y) :=
    chartD_comp (hfd y hy) (hd _ (hm hy)) i
  have hD2:D a (D b (f∘F)) z=
      ∑ j:I,(D a (fun y=>J y j b) z*d j (F z)+
        J z j b*∑ i:I,J z i a*D i (d j) (F z)) := by
    have ht : D b (f∘F)=ᶠ[𝓝 z] (fun y=>∑ j:I,J y j b*d j (F y)) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      exact hD b y hy
    rw [D_congr_nhds ht]
    have hd' (j:I):DifferentiableAt ℝ (fun y=>d j (F y)) z :=
      (((hds j).comp hF hm).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hJd (j:I):DifferentiableAt ℝ (fun y=>J y j b) z :=
      ((hJ j b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    unfold D
    rw [Coordinate.partialAlong_sum e univ (f:=fun j y=>J y j b*d j (F y))
      (fun j _=>(hJd j).fun_mul (hd' j))]
    simp_rw [Coordinate.partialAlong_mul e (hJd _) (hd' _)]
    change _ = ∑ j:I,(D a (fun y=>J y j b) z*d j (F z)+
      J z j b*(∑ i:I,J z i a*D i (d j) (F z)))
    congr 1
    funext j
    change D a (fun y=>J y j b) z*d j (F z)+J z j b*D a ((d j)∘F) z=_
    exact congrArg (fun q:ℝ=>D a (fun y=>J y j b) z*d j (F z)+J z j b*q)
        (chartD_comp (hfd z hz) (((hds j).contDiffAt (hV.mem_nhds (hm hz))).differentiableAt (by simp)) a)
  let π:I→E→L[ℝ]ℝ:=fun i=>ContinuousLinearMap.proj i
  have hframe:∀ u:E,u=∑ i:I,π i u • e i:=fun u=>(NormalChart4.sum_e u).symm
  have hJder (j:I):D a (fun y=>J y j b) z=
      (∑ r:I,J z j r*Coordinate.christoffel D g z r a b)-
      ∑ i:I,∑ k:I,Coordinate.christoffel D G (F z) j i k*J z i a*J z k b :=
    Coordinate.christoffel_pullback e π hframe hU hV hF hm hG hs hpb hz (hdetg z hz) (hdetG _ (hm hz)) j a b
  unfold chartScalarHessian
  rw [hD2]
  have hD0 (k:I):D k (f∘F) z=∑ j:I,J z j k*d j (F z):=hD k z hz
  simp only [hJder,hD0,mul_add,sub_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
  have hcancel :
      (∑ j:I,∑ r:I,J z j r*Coordinate.christoffel D g z r a b*d j (F z))=
      ∑ r:I,∑ j:I,Coordinate.christoffel D g z r a b*J z j r*d j (F z) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _=>Finset.sum_congr rfl fun j _=>by ring
  have hSecond :
      (∑ j:I,∑ i:I,J z j b*(J z i a*D i (d j) (F z)))=
      ∑ i:I,∑ j:I,J z i a*J z j b*D i (D j f) (F z) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
  have hLower :
      (∑ j:I,∑ i:I,∑ k:I,Coordinate.christoffel D G (F z) j i k*J z i a*J z k b*d j (F z))=
      ∑ i:I,∑ k:I,∑ j:I,J z i a*J z k b*(Coordinate.christoffel D G (F z) j i k*D j f (F z)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _=>?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun j _=>by ring
  rw [hcancel,hSecond,hLower]
  simp only [J,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib,←mul_assoc]
  ring

theorem coordinateScalarWave_pullback {U V:Set E} (hU:IsOpen U) (hV:IsOpen V)
    {F:E→E} (hF:ContDiffOn ℝ ∞ F U) (hm:MapsTo F U V)
    {G g:MetricField}
    (hG:∀ i j,ContDiffOn ℝ ∞ (fun y=>G y i j) V)
    (hs:∀ y∈V,(G y).IsSymm)
    (hdetG:∀ y∈V,(G y).det≠0) (hdetg:∀ z∈U,(g z).det≠0)
    (hpb:∀ z∈U,g z=(chartJacobian F z)ᵀ*G (F z)*chartJacobian F z)
    {f:E→ℝ} (hf:ContDiffOn ℝ ∞ f V) {z:E} (hz:z∈U) :
    coordinateScalarWave g (f∘F) z=coordinateScalarWave G f (F z) := by
  let J:=chartJacobian F z
  let X:Matrix I I ℝ:=fun i j=>chartScalarHessian G f (F z) i j
  have hJ:J.det≠0 := by
    intro h
    have he:=congrArg Matrix.det (hpb z hz)
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose] at he
    change (g z).det=J.det*_*J.det at he
    rw [h,zero_mul,mul_zero] at he
    exact hdetg z hz he
  have hInv:J*(g z)⁻¹*Jᵀ=(G (F z))⁻¹ := by
    rw [hpb z hz]
    exact nativeFrameInverse_congruence5 _ _ (hdetG _ (hm hz)) hJ
  change (∑ i:I,∑ j:I,(g z)⁻¹ i j*chartScalarHessian g (f∘F) z i j)=_
  simp_rw [chartScalarHessian_pullback hU hV hF hm hG hs hdetG hdetg hpb hf hz]
  change (∑ i:I,∑ j:I,(g z)⁻¹ i j*(∑ a:I,∑ b:I,J a i*J b j*X a b))=
    ∑ a:I,∑ b:I,(G (F z))⁻¹ a b*X a b
  rw [frame_contraction5,hInv]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
