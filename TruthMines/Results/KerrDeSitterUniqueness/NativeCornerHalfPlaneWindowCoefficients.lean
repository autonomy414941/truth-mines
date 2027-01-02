/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerWindowLogGradient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedWindowAllOrders
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerHalfPlaneSystem
import Mathlib.Tactic

/-! # Actual fourth force moment and distance-weighted logarithmic drift
on the absolute packed corner window. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Function
open scoped ContDiff ENNReal NNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeCorner_logDensity_gradSq_eq (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ)
    {z:E₂}(hz:z∈logCornerDifferenceDomain S left north r0):
    let F:=fun w:OrbitPlane=>Real.log (logCornerR S T left north r0 w)
    let f:=F∘euclideanPlane
    gradSq f z=currentNorm (fun i=>orbD i F) (euclideanPlane z)^2:=by
  let F:=fun w:OrbitPlane=>Real.log (logCornerR S T left north r0 w)
  have hF:DifferentiableAt ℝ F (euclideanPlane z):=
    ((logCornerR_smooth S T left north r0).differentiable (by simp) _).log
      (logCornerR_pos S T left north r0 hz).ne'
  change gradSq (F∘euclideanPlane) z=currentNorm (fun i=>orbD i F) (euclideanPlane z)^2
  rw [currentNorm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
  simp only [gradSq,plane_partial hF]

/-- Absolute, rather than shifted, coordinates on a genuine unit
window. The scale of the fourth force is the physical one Q/2. -/
theorem nativeCorner_halfPlane_window_coefficients {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool):
    ∃tmin≥2,∃C≥0,∃N≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      let f:=(fun w:OrbitPlane=>Real.log (logCornerR S T left north r0 w))∘euclideanPlane
      let V:=fun z:E₂=>logCornerQ S left north r0 (euclideanPlane z)/2
      let K:=cornerPackedRect (t-1/2) (t+1/2) 0 (Real.pi/2)
      (∀z∈K,z 1∈Ioo 0 (Real.pi/2)→
        cornerAngularDistance (z 1)*Real.sqrt (gradSq f z)≤C)∧
      IntegrableOn (fun z=>|V z|^(4:ℕ)) K∧
      (∫z in K,|V z|^(4:ℕ))≤N:=by
  obtain ⟨t0,ht0,C,hC,H⟩:=nativeCornerMatchedWindow_logDensity_distance_bound
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨t1,ht1,N,hN,G⟩:=nativeCornerMatchedWindow_all_orders_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax (k:=8) (by norm_num) left north
  refine ⟨max t0 t1,ht0.trans (le_max_left _ _),C,hC,N/16,by positivity,?_⟩
  intro S T t ht hS hrx hb hM
  dsimp only
  let F:=fun w:OrbitPlane=>Real.log (logCornerR S T left north r0 w)
  let f:=F∘euclideanPlane
  let V:=fun z:E₂=>logCornerQ S left north r0 (euclideanPlane z)/2
  let K:=cornerPackedRect (t-1/2) (t+1/2) 0 (Real.pi/2)
  have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  constructor
  · intro z hz hθ
    have ht':0≤z 0:=by
      have hh:2≤t:=ht0.trans ((le_max_left _ _).trans ht)
      exact (show 0≤t-1/2 by linarith).trans hz.1.1
    have hdom:z∈logCornerDifferenceDomain S left north r0:=by
      change logCornerMap S.μ left north r0 (euclideanPlane z)∈Exterior
      exact logCornerMap_interior S.μ_pos hr hx hy left north ht' hθ
    have hs:z 0-t∈Icc (-1/2:ℝ) (1/2):=⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
    have HL:=H S T t ((le_max_left _ _).trans ht) hS hrx hb hM (z 0-t) hs (z 1) hθ
    have he:((t+(z 0-t),z 1):OrbitPlane)=euclideanPlane z:=by
      rw [euclideanPlane_apply];congr 1;ring
    dsimp only at HL
    rw [he] at HL
    change cornerAngularDistance (z 1)*Real.sqrt (gradSq f z)≤C
    rw [nativeCorner_logDensity_gradSq_eq S T left north r0 hdom,Real.sqrt_sq_eq_abs]
    rw [abs_of_nonneg (show 0≤currentNorm (fun i=>orbD i F) (euclideanPlane z) from norm_nonneg _)]
    exact HL
  · let K0:=cornerPackedRect (-1/2) (1/2) 0 (Real.pi/2)
    let A:=horizonAffineEquiv t 0 false
    have hpres:MeasurePreserving A volume volume:=horizonAffine_preserving _ _ _
    have hpre:A⁻¹' K=K0:=by
      ext z
      change (horizonAffine t 0 false z) 0∈Icc (t-1/2) (t+1/2) ∧
        (horizonAffine t 0 false z) 1∈Icc 0 (Real.pi/2)↔_
      rw [(horizonAffine_coords t 0 false z).1,(horizonAffine_coords t 0 false z).2]
      simp only [Bool.false_eq_true,ite_false,zero_add]
      constructor <;> rintro ⟨⟨hl,hu⟩,hθ⟩
        <;> exact ⟨⟨by linarith,by linarith⟩,hθ⟩
    let Q:=cornerNormalizedPull 1 t (logCornerQ S left north r0)
    have HG:=G S T t ((le_max_right _ _).trans ht) hS hrx hb hM
    have hQI:IntegrableOn (fun z=>|Q z|^(4:ℕ)) K0:=by
      simpa only [show (8:ℝ)/2=(4:ℕ) by norm_num,Real.rpow_natCast] using HG.2.2.1
    have hQM:(∫z in K0,|Q z|^(4:ℕ))≤N:=by
      simpa only [show (8:ℝ)/2=(4:ℕ) by norm_num,Real.rpow_natCast] using HG.2.2.2
    have hEq:∀z:E₂,|V (A z)|^(4:ℕ)=(1/16:ℝ)*|Q z|^(4:ℕ):=by
      intro z
      change |logCornerQ S left north r0 (cornerShiftEquiv t z)/2|^(4:ℕ)=_
      simp only [Q,cornerNormalizedPull,div_one,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),div_pow]
      ring
    have hK0:MeasurableSet K0:=(cornerPackedRect_compact _ _ _ _).measurableSet
    have hi:IntegrableOn ((fun z=>|V z|^(4:ℕ))∘A) (A⁻¹' K):=by
      rw [hpre]
      exact IntegrableOn.congr_fun (hQI.const_mul (1/16)) (fun z _=>(hEq z).symm) hK0
    have hcv:=hpres.setIntegral_preimage_emb A.measurableEmbedding (fun z=>|V z|^(4:ℕ)) K
    rw [hpre] at hcv
    refine ⟨(hpres.integrableOn_comp_preimage A.measurableEmbedding).mp hi,?_⟩
    calc
      _=∫z in K0,|V (A z)|^(4:ℕ):=hcv.symm
      _=(1/16:ℝ)*(∫z in K0,|Q z|^(4:ℕ)):=by
        rw [←integral_const_mul]
        exact setIntegral_congr_fun hK0 (fun z _=>hEq z)
      _≤N/16:=by linarith

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
