/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedPeriodicity
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCollarPackaging

/-!
# From the transported inverse basis to the actual metric

The ordinary generator derivative of the inverse basis is one of
the transported variables. If those variables vanish at a point,
the forward basis derivative vanishes by differentiating the
true inverse identity. The boosted parallel frame has the
stationary reference Gram. The genuine metric derivative
therefore vanishes once the transformed basis derivative does.
The final step transfers this equality through the actual
spacetime chart, whose Jacobian is generator-independent.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

lemma matrixPartial_transpose (i:I) (B:MetricField) (z:E):
    matrixPartial i (fun y=>(B y)ᵀ) z=(matrixPartial i B z)ᵀ:=by
  ext a b
  rfl

namespace PreparedRadialFrame
variable {S:HorizonShell4} {c:NormalChart4 S} {g:MetricField} (P:PreparedRadialFrame c g)

theorem metric_D0_zero_of_inverseBasis {Ω δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) {z:E} (hz:z∈P.V)
    (hzero:∀ i j:I,P.variation Γ z (.invBasis i j)=0):
    ∀ i j:I,D 0 (fun y=>c.metric g y i j) z=0 := by
  let E0:=c.scaledFrameMatrix Γ
  let B:=P.boost Γ
  let m:=c.metric g
  have hzL:matrixPartial 0 (P.invBasis Γ) z=0:=by
    ext i j
    exact hzero i j
  have hzP:matrixPartial 0 (P.basis Γ) z=0:=by
    rw [P.basis_D0_eq hg hΩ hz.1,hzL,mul_zero,zero_mul,neg_zero]
  have hzE:matrixPartial 0 E0 z=0:=by
    ext i j
    exact c.chartScaledFrame_D0_zero hg P.open_U P.W_sub hz.1 hz.2 j i
  have hB:matrixPartial 0 B z=0:=by
    rw [matrixPartial_congr P.V_open (P.boost_factor hg) hz 0,
      matrixPartial_mul P.V_open (c.scaledFrameMatrix_smooth hg P.W_sub P.open_U)
        (fun i j=>(P.basis_smooth hg hΩ i j).mono inter_subset_left) hz,
      hzP,hzE,zero_mul,mul_zero,add_zero]
  have hN:matrixPartial 0 (P.refGram Γ) z=0:=by
    ext i j
    exact D0_invariant_line (((c.regularReferenceGram_smooth hg P.W_sub i j).contDiffAt
      (P.W_open.mem_nhds hz.1)).differentiableAt (by simp))
      (fun s=>congrFun (congrFun (P.refGram_time hg hΩ hz.1 s) i) j)
  have hg0(i j:I):ContDiffOn ℝ ∞ (fun y=>m y i j) P.V:=
    (c.metric_smooth hg.toGaussianNullVacuumData4 i j).mono
      (fun _ hy=>P.W_sub hy.1)
  have hBs:=P.boost_smooth hg hΩ
  have hBts(i j:I):ContDiffOn ℝ ∞ (fun y=>(B y)ᵀ i j) P.V:=hBs j i
  have hprod(i j:I):ContDiffOn ℝ ∞ (fun y=>((B y)ᵀ*m y) i j) P.V:=by
    change ContDiffOn ℝ ∞ (fun y=>∑ a:I,(B y)ᵀ i a*m y a j) P.V
    exact ContDiffOn.sum fun a _=>(hBts i a).mul (hg0 a j)
  have hN':matrixPartial 0 (fun y=>(B y)ᵀ*m y*B y) z=0:=
    (matrixPartial_congr P.V_open (fun y hy=>P.gram_eq hg y hy) hz 0).trans hN
  rw [matrixPartial_mul P.V_open hprod hBs hz,matrixPartial_mul P.V_open hBts hg0 hz,
    matrixPartial_transpose,hB,Matrix.transpose_zero,zero_mul,mul_zero,zero_add,add_zero] at hN'
  have hdet:=P.boost_det hg z hz
  have hBt:(B z).transpose.det≠0:=by rw [Matrix.det_transpose];exact hdet
  have h':matrixPartial 0 m z=0:=by
    have hr:=congrArg (fun A:Matrix I I ℝ=>(B z).transpose⁻¹*A*(B z)⁻¹) hN'
    change (B z).transpose⁻¹*((B z).transpose*matrixPartial 0 m z*B z)*(B z)⁻¹=
      (B z).transpose⁻¹*(0:Matrix I I ℝ)*(B z)⁻¹ at hr
    rw [mul_zero,zero_mul] at hr
    calc
      _=((B z).transpose⁻¹*(B z).transpose)*matrixPartial 0 m z*(B z*(B z)⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hBt),
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),one_mul,mul_one]
      _=(B z).transpose⁻¹*((B z).transpose*matrixPartial 0 m z*B z)*(B z)⁻¹:=by noncomm_ring
      _=_:=hr
  intro i j
  exact congrFun (congrFun h' i) j

end PreparedRadialFrame
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
