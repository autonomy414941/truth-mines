/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPotentials
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNormalizedPotentialDefectLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPotentials
import Mathlib.Tactic

/-! # Reflection and translation of the actual corner-window integrals

These are Lebesgue measure identities, not a choice of a rescaled
measure. A reflected strip integral doubles its one-sided value when
the density agrees under reflection; the common coordinate translation
to a selected window preserves the underlying measure. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Function Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem cornerThetaReflect_dot (e:ℝ){f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:DifferentiableAt ℝ f (cornerThetaReflect e z)):
    conformalDot 1 (f∘cornerThetaReflect e) (f∘cornerThetaReflect e) z=
      conformalDot 1 f f (cornerThetaReflect e z):=by
  change 1⁻¹^2*(orbD 0 (f∘cornerThetaReflect e) z*orbD 0 (f∘cornerThetaReflect e) z)+
    orbD 1 (f∘cornerThetaReflect e) z*orbD 1 (f∘cornerThetaReflect e) z=
      1⁻¹^2*(orbD 0 f (cornerThetaReflect e z)*orbD 0 f (cornerThetaReflect e z))+
        orbD 1 f (cornerThetaReflect e z)*orbD 1 f (cornerThetaReflect e z)
  rw [cornerReflect_partial e hf 0,cornerReflect_partial e hf 1]
  simp [cornerReflectSign]

def cornerThetaReflectEquiv (e:ℝ):OrbitPlane≃ᵐOrbitPlane:=
  {toEquiv:={
     toFun:=cornerThetaReflect e
     invFun:=cornerThetaReflect e
     left_inv:=by intro z; ext <;> simp [cornerThetaReflect]
     right_inv:=by intro z; ext <;> simp [cornerThetaReflect]}
   measurable_toFun:=(cornerThetaReflect_smooth e).continuous.measurable
   measurable_invFun:=(cornerThetaReflect_smooth e).continuous.measurable}

theorem cornerThetaReflect_preserving (e:ℝ):MeasurePreserving (cornerThetaReflectEquiv e) volume volume:=by
  have H:MeasurePreserving (fun y:ℝ=>2*e-y) volume volume:=by
    convert (measurePreserving_add_left volume (2*e)).comp (Measure.measurePreserving_neg volume) using 1
    funext y
    simp [sub_eq_add_neg,Function.comp_apply]
  have hId:MeasurePreserving (id:ℝ→ℝ) volume volume:=MeasurePreserving.id _
  have HP:=hId.prod H
  rw [Measure.volume_eq_prod] 
  exact HP

theorem cornerThetaReflect_preimage_rect (e a b l u:ℝ):
    cornerThetaReflectEquiv e ⁻¹' (Icc a b×ˢ Icc l u)=Icc a b×ˢ Icc (2*e-u) (2*e-l):=by
  ext z
  change (z.1∈Icc a b∧2*e-z.2∈Icc l u)↔(z.1∈Icc a b∧z.2∈Icc (2*e-u) (2*e-l))
  constructor <;> rintro ⟨hz,hl,hu⟩ <;> exact ⟨hz,by linarith,by linarith⟩

/-- Obtain the genuine integral on the reflected rectangle from the
integral on its original rectangle. The parity condition is needed
only on the original, relevant strip. -/
theorem cornerThetaReflect_rect_integral (f:OrbitPlane→ℝ)(e a b l u:ℝ)
    (hi:IntegrableOn f (Icc a b×ˢ Icc l u))
    (he:∀z∈Icc a b×ˢ Icc l u,f (cornerThetaReflect e z)=f z):
    IntegrableOn f (Icc a b×ˢ Icc (2*e-u) (2*e-l))∧
    (∫z in Icc a b×ˢ Icc (2*e-u) (2*e-l),f z)=∫z in Icc a b×ˢ Icc l u,f z:=by
  let R:=cornerThetaReflectEquiv e
  let U:=Icc a b×ˢ Icc l u
  let V:=Icc a b×ˢ Icc (2*e-u) (2*e-l)
  have hU:MeasurableSet U:=measurableSet_Icc.prod measurableSet_Icc
  have hpre:R ⁻¹' V=U:=by
    dsimp [R,V,U]
    rw [cornerThetaReflect_preimage_rect]
    congr 2 <;> ring
  have hf:IntegrableOn (f∘R) U:=hi.congr_fun (fun z hz=>(he z hz).symm) hU
  have hp:=cornerThetaReflect_preserving e
  have HE:=hp.integrableOn_comp_preimage R.measurableEmbedding (s:=V) (f:=f)
  rw [hpre] at HE
  refine ⟨HE.mp hf,?_⟩
  change (∫z in V,f z)=∫z in U,f z
  conv_lhs => rw [←hp.map_eq,setIntegral_map_equiv,hpre]
  exact setIntegral_congr_fun hU he

private theorem theta_band_split (f:OrbitPlane→ℝ){a b l c u:ℝ}
    (hlc:l≤c)(hcu:c≤u)
    (hL:IntegrableOn f (Icc a b×ˢ Icc l c))(hR:IntegrableOn f (Icc a b×ˢ Icc c u)):
    IntegrableOn f (Icc a b×ˢ Icc l u)∧
      (∫z in Icc a b×ˢ Icc l u,f z)=
        (∫z in Icc a b×ˢ Icc l c,f z)+∫z in Icc a b×ˢ Icc c u,f z:=by
  have hd:Disjoint (Icc a b×ˢ Icc l c) (Icc a b×ˢ Ioc c u):=by
    rw [Set.disjoint_left]
    intro z hz h
    exact (not_lt_of_ge hz.2.2) h.2.1
  have hR':IntegrableOn f (Icc a b×ˢ Ioc c u):=hR.mono_set
    (fun z hz=>⟨hz.1,Ioc_subset_Icc_self hz.2⟩)
  have hi:=hL.union hR'
  have H:=setIntegral_union hd (measurableSet_Icc.prod measurableSet_Ioc) hL hR'
  rw [←Set.prod_union,Icc_union_Ioc_eq_Icc hlc hcu] at hi H
  have hAE:Icc a b×ˢ Ioc c u=ᵐ[(volume:Measure OrbitPlane)]Icc a b×ˢ Icc c u:=by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq EventuallyEq.rfl Ioc_ae_eq_Icc
  rw [setIntegral_congr_set hAE] at H
  exact ⟨hi,H⟩

theorem cornerThetaReflect_symmetric_integral_right (f:OrbitPlane→ℝ){e a b u:ℝ}(heu:e≤u)
    (hi:IntegrableOn f (Icc a b×ˢ Icc e u))
    (he:∀z∈Icc a b×ˢ Icc e u,f (cornerThetaReflect e z)=f z):
    IntegrableOn f (Icc a b×ˢ Icc (2*e-u) u)∧
      (∫z in Icc a b×ˢ Icc (2*e-u) u,f z)=2*(∫z in Icc a b×ˢ Icc e u,f z):=by
  obtain ⟨hI,hE⟩:=cornerThetaReflect_rect_integral f e a b e u hi he
  rw [show 2*e-e=e by ring] at hI hE
  obtain ⟨hJ,hK⟩:=theta_band_split f (show 2*e-u≤e by linarith) heu hI hi
  refine ⟨hJ,?_⟩
  rw [hK,hE]
  ring

theorem cornerThetaReflect_symmetric_integral_left (f:OrbitPlane→ℝ){e a b l:ℝ}(hle:l≤e)
    (hi:IntegrableOn f (Icc a b×ˢ Icc l e))
    (he:∀z∈Icc a b×ˢ Icc l e,f (cornerThetaReflect e z)=f z):
    IntegrableOn f (Icc a b×ˢ Icc l (2*e-l))∧
      (∫z in Icc a b×ˢ Icc l (2*e-l),f z)=2*(∫z in Icc a b×ˢ Icc l e,f z):=by
  obtain ⟨hI,hE⟩:=cornerThetaReflect_rect_integral f e a b l e hi he
  rw [show 2*e-e=e by ring] at hI hE
  obtain ⟨hJ,hK⟩:=theta_band_split f hle (show e≤2*e-l by linarith) hi hI
  refine ⟨hJ,?_⟩
  rw [hK,hE]
  ring

/-- Coordinate translation by the selected cylinder time, with the
actual Euclidean/product volume-preserving identification. -/
def cornerShiftEquiv (t:ℝ):E₂≃ᵐOrbitPlane:=
  (horizonAffineEquiv t 0 false).trans microscopicMeasureEquiv.symm

theorem cornerShiftEquiv_apply (t:ℝ)(z:E₂):cornerShiftEquiv t z=(t+z 0,z 1):=by
  change euclideanPlane (horizonAffine t 0 false z)=_
  have H:=horizonAffine_coords t 0 false z
  simp only [Bool.false_eq_true,ite_false,zero_add] at H
  exact Prod.ext H.1 H.2

theorem cornerShiftEquiv_preserving (t:ℝ):MeasurePreserving (cornerShiftEquiv t) volume volume:=
  microscopicMeasureEquiv_preserving.symm.comp (horizonAffine_preserving t 0 false)

theorem cornerShift_integrableOn (t:ℝ)(f:OrbitPlane→ℝ)(U:Set OrbitPlane):
    IntegrableOn (f∘cornerShiftEquiv t) (cornerShiftEquiv t ⁻¹' U) volume ↔ IntegrableOn f U volume:=
  (cornerShiftEquiv_preserving t).integrableOn_comp_preimage (cornerShiftEquiv t).measurableEmbedding

theorem cornerShift_integral (t:ℝ)(f:OrbitPlane→ℝ)(U:Set OrbitPlane):
    (∫z in cornerShiftEquiv t ⁻¹' U,f (cornerShiftEquiv t z))=∫p in U,f p:=by
  conv_rhs => rw [←(cornerShiftEquiv_preserving t).map_eq,setIntegral_map_equiv]

def cornerNormalizedPull (M t:ℝ)(f:OrbitPlane→ℝ)(z:E₂):ℝ:=f (cornerShiftEquiv t z)/M

theorem cornerNormalizedPull_smoothAt (M t:ℝ){f:OrbitPlane→ℝ}{z:E₂}
    (hf:ContDiffAt ℝ ∞ f (cornerShiftEquiv t z)):
    ContDiffAt ℝ ∞ (cornerNormalizedPull M t f) z:=by
  change ContDiffAt ℝ ∞ (fun w=>f (euclideanPlane (horizonAffine t 0 false w))/M) z
  exact (hf.comp z (euclideanPlane.contDiff.comp (horizonAffine_smooth t 0 false)).contDiffAt).div_const M

private theorem cornerNormalizedPull_eq (M t:ℝ)(f:OrbitPlane→ℝ):
    cornerNormalizedPull M t f=(M⁻¹ • (ContinuousLinearMap.id ℝ ℝ))∘((f∘euclideanPlane)∘horizonAffine t 0 false):=by
  funext z
  change f (cornerShiftEquiv t z)/M=M⁻¹*f (cornerShiftEquiv t z)
  ring

theorem cornerNormalizedPull_laplacian (M t:ℝ){f:OrbitPlane→ℝ}{z:E₂}
    (hf:ContDiffAt ℝ ∞ f (cornerShiftEquiv t z)):
    Laplacian.laplacian (cornerNormalizedPull M t f) z=
      conformalLaplacian 1 f (cornerShiftEquiv t z)/M:=by
  have hf':ContDiffAt ℝ ∞ f (euclideanPlane (horizonAffine t 0 false z)):=hf
  have hs:ContDiffAt ℝ ∞ (f∘euclideanPlane) (horizonAffine t 0 false z):=
    hf'.comp _ euclideanPlane.contDiff.contDiffAt
  have h2:ContDiffAt ℝ 2 ((f∘euclideanPlane)∘horizonAffine t 0 false) z:=
    (hs.comp z (horizonAffine_smooth t 0 false).contDiffAt).of_le (by simp)
  rw [cornerNormalizedPull_eq,h2.laplacian_CLM_comp_left,
    Function.comp_apply,horizonAffine_laplacian t 0 false hs,cornerPacked_laplacian hf']
  change M⁻¹*conformalLaplacian 1 f (cornerShiftEquiv t z)=_
  ring

theorem cornerNormalizedPull_gradSq (M t:ℝ){f:OrbitPlane→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (cornerShiftEquiv t z)):
    gradSq (cornerNormalizedPull M t f) z=conformalDot 1 f f (cornerShiftEquiv t z)/M^2:=by
  have hf':DifferentiableAt ℝ f (euclideanPlane (horizonAffine t 0 false z)):=hf
  have hs:DifferentiableAt ℝ (f∘euclideanPlane) (horizonAffine t 0 false z):=
    hf'.comp _ euclideanPlane.differentiableAt
  let g: E₂→ℝ:=(f∘euclideanPlane)∘horizonAffine t 0 false
  have hd:DifferentiableAt ℝ g z:=hs.comp z ((horizonAffine_smooth t 0 false).differentiable (by simp) z)
  have hp(i:Fin 2):partialDeriv i (cornerNormalizedPull M t f) z=M⁻¹*partialDeriv i g z:=by
    unfold partialDeriv
    rw [cornerNormalizedPull_eq,
      (((M⁻¹ • ContinuousLinearMap.id ℝ ℝ):ℝ→L[ℝ]ℝ).hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    rfl
  have h1:gradSq (cornerNormalizedPull M t f) z=M⁻¹^2*gradSq g z:=by
    unfold gradSq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>by rw [hp];ring)
  rw [h1,horizonAffine_gradSq t 0 false hs]
  have h2:gradSq (f∘euclideanPlane) (horizonAffine t 0 false z)=conformalDot 1 f f (cornerShiftEquiv t z):=by
    unfold gradSq
    rw [Fin.sum_univ_two,plane_partial hf' 0,plane_partial hf' 1]
    change _=1⁻¹^2*(orbD 0 f (euclideanPlane (horizonAffine t 0 false z))*orbD 0 f (euclideanPlane (horizonAffine t 0 false z)))+
      orbD 1 f (euclideanPlane (horizonAffine t 0 false z))*orbD 1 f (euclideanPlane (horizonAffine t 0 false z))
    ring
  rw [h2,div_eq_mul_inv,mul_comm (M⁻¹^2),inv_pow]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
