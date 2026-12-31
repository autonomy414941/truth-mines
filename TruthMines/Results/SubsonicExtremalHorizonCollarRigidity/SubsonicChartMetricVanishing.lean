/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedMetricVanishing

/-!
# Generator vanishing in the original shell

A normal spacetime chart is the identity on the generator
coordinate. Its actual Jacobian is independent of that coordinate
and invertible throughout the chart. Differentiating the exact
metric pullback therefore transfers vanishing of the chart metric
generator derivative to the original metric, also on the horizon.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Core.Geometry.Lorentzian

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

def inverseJacobian:MetricField:=chartJacobian c.spacetimeInverse

lemma inverseJacobian_smooth (a b:I):
    ContDiffOn ℝ ∞ (fun z=>c.inverseJacobian z a b) c.spacetimeDomain :=by
  have hf:ContDiffOn ℝ ∞ (fun y=>fderiv ℝ c.spacetimeInverse y (e b) a) c.spacetimeDomain :=
    ((ContinuousLinearMap.proj a:E→L[ℝ]ℝ).contDiff.comp_contDiffOn
      ((c.spacetimeInverse_smooth.fderiv_of_isOpen c.spacetimeDomain_open (by simp)).clm_apply
        contDiffOn_const))
  exact hf.congr (fun z hz=>c.jacobian_spacetimeInverse hz a b)

lemma inverseJacobian_time {z:E} (hz:z∈c.spacetimeDomain) (s:ℝ):
    c.inverseJacobian (z+s • e 0)=c.inverseJacobian z :=by
  have hs:proj4 (z+s • e 0)=proj4 z:=by
    rw [←congrFun (HorizonShell4.vTranslationFlow_eq_add s) z]
    simp [HorizonShell4.vTranslationFlow]
  have hzs:z+s • e 0∈c.spacetimeDomain:=by
    change proj4 (z+s • e 0)∈c.coord.target
    rwa [hs]
  ext a b
  unfold inverseJacobian chartJacobian
  rw [c.jacobian_spacetimeInverse hzs,c.jacobian_spacetimeInverse hz,
    c.spacetimeInverse_fderiv hzs,c.spacetimeInverse_fderiv hz,hs]

theorem chartMetric_D0_zero_to_original {Ω:ℝ} {g:MetricField}
    (hg:GaussianNullVacuumData4 S Ω g) {z:E} (hz:z∈c.spacetimeDomain)
    (hzero:∀ i j:I,D 0 (fun y=>c.metric g y i j) z=0):
    ∀ i j:I,D 0 (fun y=>g y i j) (c.spacetimeInverse z)=0 :=by
  let J:=c.inverseJacobian
  let G:=fun y=>g (c.spacetimeInverse y)
  have hJ:=c.inverseJacobian_smooth
  have hzJ:matrixPartial 0 J z=0:=by
    ext a b
    exact D0_invariant_line (((hJ a b).contDiffAt
      (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp))
      (fun s=>congrFun (congrFun (c.inverseJacobian_time hz s) a) b)
  have hG(a b:I):ContDiffOn ℝ ∞ (fun y=>G y a b) c.spacetimeDomain:=
    (hg.smooth a b).comp c.spacetimeInverse_smooth c.spacetimeInverse_mapsTo
  have hJt(a b:I):ContDiffOn ℝ ∞ (fun y=>(J y)ᵀ a b) c.spacetimeDomain:=hJ b a
  have hprod(a b:I):ContDiffOn ℝ ∞ (fun y=>((J y)ᵀ*G y) a b) c.spacetimeDomain:=by
    change ContDiffOn ℝ ∞ (fun y=>∑ l:I,(J y)ᵀ a l*G y l b) c.spacetimeDomain
    exact ContDiffOn.sum fun l _=>(hJt a l).mul (hG l b)
  have h0:matrixPartial 0 (c.metric g) z=0:=by ext a b;exact hzero a b
  rw [matrixPartial_congr c.spacetimeDomain_open
    (fun y hy=>c.metric_eq_pullback_matrix g hy) hz 0] at h0
  change matrixPartial 0 (fun y=>(J y)ᵀ*G y*J y) z=0 at h0
  rw [matrixPartial_mul c.spacetimeDomain_open hprod hJ hz,
    matrixPartial_mul c.spacetimeDomain_open hJt hG hz,
    matrixPartial_transpose,hzJ,Matrix.transpose_zero,zero_mul,mul_zero,zero_add,add_zero] at h0
  have hdet:(J z).det≠0:=c.jacobian_spacetimeInverse_det_ne_zero hz
  have hdt:(J z).transpose.det≠0:=by rw [Matrix.det_transpose];exact hdet
  have hG0:matrixPartial 0 G z=0:=by
    have h:=congrArg (fun A:Matrix I I ℝ=>(J z).transpose⁻¹*A*(J z)⁻¹) h0
    change (J z).transpose⁻¹*((J z).transpose*matrixPartial 0 G z*J z)*(J z)⁻¹=
      (J z).transpose⁻¹*(0:Matrix I I ℝ)*(J z)⁻¹ at h
    rw [mul_zero,zero_mul] at h
    calc
      _=((J z).transpose⁻¹*(J z).transpose)*matrixPartial 0 G z*(J z*(J z)⁻¹):=by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdt),
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),one_mul,mul_one]
      _=(J z).transpose⁻¹*((J z).transpose*matrixPartial 0 G z*J z)*(J z)⁻¹:=by noncomm_ring
      _=_:=h
  intro i j
  have hh:=congrFun (congrFun hG0 i) j
  change D 0 ((fun y=>g y i j)∘c.spacetimeInverse) z=0 at hh
  have hd:= (c.spacetimeInverse_smooth.contDiffAt
    (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hgd:=((hg.smooth i j).contDiffAt
    ((S.collar_isOpen S.r₀).mem_nhds (c.spacetimeInverse_mapsTo hz))).differentiableAt (by simp)
  unfold D Coordinate.partialAlong at hh ⊢
  rw [fderiv_comp z hgd hd,ContinuousLinearMap.comp_apply,c.spacetimeInverse_fderiv_time hz] at hh
  exact hh

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
