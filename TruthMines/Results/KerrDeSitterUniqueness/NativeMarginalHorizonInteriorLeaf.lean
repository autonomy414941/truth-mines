/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonReparam
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonReparam
import Mathlib.Tactic

/-! # Actual compact normal strip and equality of its leaf areas

The recentered physical family is a genuine LapseNormalFamily
on the whole compact meridian. Its true normal equations extend
to the two axes by continuity, because their lapses are positive.
The already proved marginal pointwise density equality implies
both ordinary mean zero and the actual minimum-area inequality. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace MarginalHorizonGraph

variable {S:Space}{x:ℝ}{d:ℝ→ℝ}(F:MarginalHorizonGraph S x d)

private theorem leafFlow_lapse_pos {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀))(hx:x=0∨x=Real.pi):
    0<S.U (F.interiorLeafFlow t₀ z):=
  mul_pos (Real.sin_pos_of_pos_of_lt_pi (F.leafFlow_inward ht hz hx).1
    (F.leafFlow_inward ht hz hx).2) (uProfile_pos S _)

private theorem leafFlow_logLapse_regular {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀))(hx:x=0∨x=Real.pi):
    ContDiffAt ℝ ∞ (fun p=>S.a p-Real.log (S.U p)) (F.interiorLeafFlow t₀ z):=
  S.a_smooth.contDiffAt.sub ((U_smooth S).contDiffAt.log (F.leafFlow_lapse_pos ht hz hx).ne')

private theorem leafFlow_pair_continuous {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀))(hx:x=0∨x=Real.pi)
    (i j:OrbitSlot):
    ContinuousAt (fun w=>conformalAreaPair S.μ (fun p=>S.a p-Real.log (S.U p))
      (F.interiorLeafFlow t₀ w) (planeD i (F.interiorLeafFlow t₀) w)
      (planeD j (F.interiorLeafFlow t₀) w)) z:=by
  let φ:=F.interiorLeafFlow t₀
  let b:=fun p=>S.a p-Real.log (S.U p)
  have R:=F.interiorLeafFlow_regular ht hz
  have A:ContinuousAt (planeD i φ) z:=(smooth_planeD R i).continuousAt
  have B:ContinuousAt (planeD j φ) z:=(smooth_planeD R j).continuousAt
  have c:ContinuousAt (fun w=>b (φ w)) z:=((F.leafFlow_logLapse_regular ht hz hx).comp z R).continuousAt
  simp only [conformalAreaPair,smul_apply,smul_eq_mul,flatAreaPair_apply]
  change ContinuousAt (fun w=>Real.exp (2*b (φ w))*
    (S.μ^2*(planeD i φ w).1*(planeD j φ w).1+(planeD i φ w).2*(planeD j φ w).2)) z
  exact (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul c)).mul
    (((continuousAt_const.mul A.fst).mul B.fst).add (A.snd.mul B.snd))

private theorem leafFlow_acceleration_continuous {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀))(hx:x=0∨x=Real.pi):
    ContinuousAt (fun w=>conformalAcceleration S.μ (fun p=>S.a p-Real.log (S.U p))
      (F.interiorLeafFlow t₀ w) (planeD 1 (F.interiorLeafFlow t₀) w)) z:=by
  let φ:=F.interiorLeafFlow t₀
  let A:=planeD 1 φ
  let b:=fun p=>S.a p-Real.log (S.U p)
  have R:=F.interiorLeafFlow_regular ht hz
  have br:=F.leafFlow_logLapse_regular ht hz hx
  have aC:ContinuousAt A z:=(smooth_planeD R 1).continuousAt
  have dR(i:OrbitSlot):ContDiffAt ℝ ∞ (orbitD i b) (φ z):=
    (br.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have dc(i:OrbitSlot):ContinuousAt (fun w=>orbitD i b (φ w)) z:=((dR i).comp z R).continuousAt
  change ContinuousAt (fun w=>conformalAcceleration S.μ b (φ w) (A w)) z
  unfold conformalAcceleration
  simp_rw [directional_components]
  exact ((continuousAt_const.mul ((aC.fst.mul (dc 0)).add (aC.snd.mul (dc 1)))).neg.smul aC).add
    ((((continuousAt_const.mul (aC.fst.pow 2)).add (aC.snd.pow 2))).smul
      ((continuousAt_const.mul (dc 0)).prodMk (dc 1)))

private theorem leafFlow_unit_orth_inner {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Ioo 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀))(hx:x=0∨x=Real.pi):
    let b:=fun p=>S.a p-Real.log (S.U p)
    conformalAreaPair S.μ b (F.interiorLeafFlow t₀ z) (planeD 1 (F.interiorLeafFlow t₀) z)
      (planeD 1 (F.interiorLeafFlow t₀) z)=1∧
    conformalAreaPair S.μ b (F.interiorLeafFlow t₀ z) (planeD 0 (F.interiorLeafFlow t₀) z)
      (planeD 1 (F.interiorLeafFlow t₀) z)=0:=by
  have h:=F.leafLogParameter_inner ht hz
  have H:=F.normalFlow_unit_orth h hx
  have hz':z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀):=⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  dsimp only
  rw [F.leafFlow_time ht hz,F.leafFlow_tangent ht hz',
    show planeD 0 F.physical (F.leafRegularParameter t₀ z)=planeD 0 F.normalFlow (F.leafLogParameter t₀ z) from
      (F.normalFlow_space_derivative h).symm]
  change _=1∧conformalAreaPair S.μ _ (F.normalFlow (F.leafLogParameter t₀ z))
    (Real.pi•planeD 0 F.normalFlow (F.leafLogParameter t₀ z)) _=0
  refine ⟨H.1,?_⟩
  rw [map_smul,smul_apply,smul_eq_mul,H.2.1,mul_zero]

theorem leafFlow_family {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ)(hx:x=0∨x=Real.pi):
    LapseNormalFamily S (F.interiorLeaf t₀) (F.interiorLeafFlow t₀) (F.leafHalfWidth t₀):=by
  let φ:=F.interiorLeafFlow t₀
  let b:=fun p=>S.a p-Real.log (S.U p)
  let R:=F.leafHalfWidth t₀
  have R0:=F.leafHalfWidth_pos ht
  have h0:(0:ℝ)∈Ioo (-R) R:=⟨neg_lt_zero.mpr R0,R0⟩
  refine ⟨R0,fun z hz=>(F.interiorLeafFlow_regular ht hz).of_le (by simp),
    fun z hz=>F.leafFlow_closed ht hz hx,
    fun z hz=>F.normalFlow_interior (F.leafLogParameter_inner ht hz) hx,
    fun z hz=>F.leafFlow_tangent_nonzero ht hz,?_,?_,?_,?_⟩
  · intro s hs
    exact ⟨rfl,(planeD_space_section ((F.interiorLeafFlow_regular ht
      (show (s,0)∈Icc 0 1×ˢIoo (-R) R from ⟨hs,h0⟩)).differentiableAt (by simp))).deriv.symm⟩
  · exact closed_strip_eq (fun z hz=>F.leafFlow_pair_continuous ht hz hx 1 1)
      (fun _ _=>continuousAt_const) (fun z hz=>(F.leafFlow_unit_orth_inner ht hz hx).1)
  · exact closed_strip_eq (fun z hz=>F.leafFlow_pair_continuous ht hz hx 0 1)
      (fun _ _=>continuousAt_const) (fun z hz=>(F.leafFlow_unit_orth_inner ht hz hx).2)
  · exact closed_strip_eq (fun z hz=>(smooth_planeD (smooth_planeD
      (F.interiorLeafFlow_regular ht hz) 1) 1).continuousAt)
      (fun z hz=>F.leafFlow_acceleration_continuous ht hz hx)
      (fun z hz=>F.leafFlow_affine ht hz hx)

theorem leafFlow_density (W:GlobalTwist S){t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀))(hx:x=0∨x=Real.pi):
    lapseFlowDensity S W (F.interiorLeafFlow t₀) z=
      Real.pi*F.characteristicDensity (F.leafRegularParameter t₀ z):=by
  unfold lapseFlowDensity
  rw [F.leafFlow_tangent ht hz,areaSpeed_smul S.μ (comparisonFields S W) _ _ Real.pi_pos.le]
  exact congrArg (fun v=>Real.pi*v)
    (F.physical_characteristic_density W (F.leafParameter_source ht hz) (F.leafFlow_closed ht hz hx))

theorem leafFlow_density_constant (W:GlobalTwist S)(hx:minimumHorizon S x)
    (hn:∀s∈Icc 0 Real.pi,graphJacobiResidual S x d s=0)
    {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ){z:OrbitPlane}
    (hz:z∈Icc 0 1×ˢIoo (-F.leafHalfWidth t₀) (F.leafHalfWidth t₀)):
    lapseFlowDensity S W (F.interiorLeafFlow t₀) z=
      Real.pi*F.characteristicDensity (Real.pi*z.1,0):=by
  rw [F.leafFlow_density W ht hz hx.1]
  have hr:=(F.leafParameter_mem ht hz).2
  have hR:(F.leafRegularParameter t₀ z)=(Real.pi*z.1,(F.leafRegularParameter t₀ z).2):=rfl
  rw [hR]
  have h:=hz.1
  have E:Real.pi*z.1∈Icc 0 Real.pi:=(F.leafParameter_mem ht hz).1
  rcases eq_or_lt_of_le E.1 with e|e
  · rw [←e]
    have hr':(F.leafRegularParameter t₀ z).2∈Ioo (-F.δ) F.δ:=
      ⟨(neg_lt_zero.mpr F.δ_pos).trans hr.1,hr.2⟩
    rw [(F.characteristicDensity_axis_zero hr').1,
      (F.characteristicDensity_axis_zero ⟨neg_lt_zero.mpr F.δ_pos,F.δ_pos⟩).1]
  rcases eq_or_lt_of_le E.2 with e'|e'
  · rw [e']
    have hr':(F.leafRegularParameter t₀ z).2∈Ioo (-F.δ) F.δ:=
      ⟨(neg_lt_zero.mpr F.δ_pos).trans hr.1,hr.2⟩
    rw [(F.characteristicDensity_axis_zero hr').2,
      (F.characteristicDensity_axis_zero ⟨neg_lt_zero.mpr F.δ_pos,F.δ_pos⟩).2]
  exact congrArg (fun v=>Real.pi*v)
    ((F.marginal_area_density_equality W hx hn hr).2 (Real.pi*z.1) ⟨e,e'⟩)

theorem leafFlow_initial_conditions (W:GlobalTwist S)(hx:minimumHorizon S x)
    (hn:∀s∈Icc 0 Real.pi,graphJacobiResidual S x d s=0)
    {t₀:ℝ}(ht:t₀∈Ioo 0 F.δ):
    let β:=F.interiorLeaf t₀
    let φ:=F.interiorLeafFlow t₀
    let R:=F.leafHalfWidth t₀
    (∀s∈Icc 0 1,ContDiffAt ℝ ∞ β s) ∧
    (∀s∈Ioo 0 1,lapseFlowMean S W φ (s,0)=0) ∧
    (∀t∈Ioo (-R) R,(∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,0))≤
      ∫s in (0:ℝ)..1,lapseFlowDensity S W φ (s,t)) ∧
    (∀s∈Icc 0 1,(β s).1∈Ioo 0 Real.pi) ∧
    (φ (0,0)).2=0 ∧ (φ (1,0)).2=Real.pi:=by
  dsimp only
  let φ:=F.interiorLeafFlow t₀
  let R:=F.leafHalfWidth t₀
  have R0:=F.leafHalfWidth_pos ht
  have h0:(0:ℝ)∈Ioo (-R) R:=⟨neg_lt_zero.mpr R0,R0⟩
  have f:=F.leafFlow_family ht hx.1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    exact (F.interiorLeafFlow_regular ht
      (show (s,0)∈Icc 0 1×ˢIoo (-R) R from ⟨hs,h0⟩)).comp s (contDiffAt_id.prodMk contDiffAt_const)
  · intro s hs
    have hd:HasDerivAt (fun t=>lapseFlowDensity S W φ (s,t)) 0 0:=
      (hasDerivAt_const 0 (Real.pi*F.characteristicDensity (Real.pi*s,0))).congr_of_eventuallyEq
        ((show ∀ᶠ t in 𝓝 (0:ℝ),t∈Ioo (-R) R from isOpen_Ioo.mem_nhds h0).mono
          fun t ht'=>F.leafFlow_density_constant W hx hn ht
            (show (s,t)∈Icc 0 1×ˢIoo (-R) R from ⟨Ioo_subset_Icc_self hs,ht'⟩))
    have hz:(s,0)∈Ioo 0 1×ˢIoo (-R) R:=⟨hs,h0⟩
    have e: S.U (φ (s,0))*lapseFlowMean S W φ (s,0)*lapseFlowDensity S W φ (s,0)=0:=
      (f.flow_rates W hz).2.unique hd
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (f.density_pos W hz).ne')).resolve_left
      (U_pos S (f.interiorImage hz)).ne'
  · intro t ht'
    apply le_of_eq
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact (F.leafFlow_density_constant W hx hn ht
      (show (s,0)∈Icc 0 1×ˢIoo (-R) R from ⟨hs,h0⟩)).trans
      (F.leafFlow_density_constant W hx hn ht
      (show (s,t)∈Icc 0 1×ˢIoo (-R) R from ⟨hs,ht'⟩)).symm
  · intro s hs
    exact F.leafFlow_inward ht (show (s,0)∈Icc 0 1×ˢIoo (-R) R from ⟨hs,h0⟩) hx.1
  · have hP:=F.leafParameter_mem ht (show (0,0)∈Icc 0 1×ˢIoo (-R) R from ⟨⟨le_rfl,zero_le_one⟩,h0⟩)
    have e:=F.edge (F.leafRegularParameter t₀ (0,0)).2
      ⟨(neg_lt_zero.mpr F.δ_pos).trans hP.2.1,hP.2.2⟩
    change graphCharY F.X (Real.pi*0,(F.leafRegularParameter t₀ (0,0)).2)=0
    rw [mul_zero]
    exact e.1
  · have hP:=F.leafParameter_mem ht (show (1,0)∈Icc 0 1×ˢIoo (-R) R from ⟨⟨zero_le_one,le_rfl⟩,h0⟩)
    have e:=F.edge (F.leafRegularParameter t₀ (1,0)).2
      ⟨(neg_lt_zero.mpr F.δ_pos).trans hP.2.1,hP.2.2⟩
    change graphCharY F.X (Real.pi*1,(F.leafRegularParameter t₀ (1,0)).2)=Real.pi
    rw [mul_one]
    exact e.2

end MarginalHorizonGraph
end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
