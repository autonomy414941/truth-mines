/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerHalfPlaneSystem
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeSmallEnergyUniform
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDifferencePointwise
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceEquations
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedCoercivity
import Mathlib.Tactic

/-! # Actual uniform small-energy neighborhoods at all positive corner angles -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian ENNReal BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem packed_horizon_source_exact (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0){z:E₂}(hz:z∈logCornerDifferenceDomain S left north r0):
    logCornerHorizonSourcePlane S T left north r0 z=
      logCornerQ S left north r0 (euclideanPlane z)/2+
      hyperbolicEnergy (logCornerP S T left north r0∘euclideanPlane)
        (logCornerActualY S T left north r0∘euclideanPlane) z:=by
  let w:=euclideanPlane z
  let x:=logCornerMap S.μ left north r0 w
  let A:=actualTargetBackground S T
  let R2:=(logCornerRadius r0 w)^2
  have hw:x∈Exterior:=hz
  have hEq:=logCorner_horizonPotential_equation S T left north r0 hr hw
  have hs:=nativeLogCorner_halfPlane_system S T left north hr hz
  have hG:=hs.2.2.2.1
  have hZ:=hs.2.2.1
  have hP:=logCornerP_energy S T left north r0 hw
  have hW:=logCornerw_smoothAt_interior S T left north hr hw
  unfold logCornerHorizonSourcePlane hyperbolicEnergy
  rw [cornerPacked_laplacian hW,hG,hZ,hP,logCornerQ_eq S T left north r0 hr,
    logCornerTwistSource,targetTwistEnergy_eq_sum_B]
  change -conformalLaplacian 1 (logCornerw S T left north r0) w=
    R2*(2*targetPotential A x)/2+
    (R2*(∑i:Fin 2,(d S.μ i A.p x)^2)+R2*(∑i:Fin 2,(targetB S.μ A i x)^2))
  change -conformalLaplacian 1 (logCornerw S T left north r0) w=
    R2*(targetPotential A x+(∑i:Fin 2,(d S.μ i A.p x)^2)+(∑i:Fin 2,(targetB S.μ A i x)^2)) at hEq
  linarith only [hEq]

private def edgePackedInwardEquiv (upper:Bool)(t:ℝ):E₂≃ᵐ E₂:=
  (cornerBandCylinderEquiv upper).trans (horizonAffineEquiv t 0 false)

private theorem edgePackedInwardEquiv_coords (upper:Bool)(t:ℝ)(z:E₂):
    (edgePackedInwardEquiv upper t z) 0=t+z 0∧
    (edgePackedInwardEquiv upper t z) 1=cornerNormalOffset upper+cornerNormalSign upper*z 1:=by
  change (horizonAffine t 0 false (cornerBandCylinderEquiv upper z)) 0=_∧
    (horizonAffine t 0 false (cornerBandCylinderEquiv upper z)) 1=_
  rw [(horizonAffine_coords _ _ _ _).1,(horizonAffine_coords _ _ _ _).2,
    (cornerBandCylinderEquiv_coords upper z).1,(cornerBandCylinderEquiv_coords upper z).2]
  simp

private theorem edgePackedInwardEquiv_preserving (upper:Bool)(t:ℝ):
    MeasurePreserving (edgePackedInwardEquiv upper t) volume volume:=
  (horizonAffine_preserving t 0 false).comp (cornerBandCylinderEquiv_preserving upper)

private theorem edgePackedInwardEquiv_dist (upper:Bool)(t:ℝ)(z y:E₂):
    dist (edgePackedInwardEquiv upper t z) (edgePackedInwardEquiv upper t y)=dist z y:=by
  rw [dist_eq_norm,dist_eq_norm,PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  have h0: (edgePackedInwardEquiv upper t z) 0-(edgePackedInwardEquiv upper t y) 0=z 0-y 0:=by
    rw [(edgePackedInwardEquiv_coords upper t z).1,(edgePackedInwardEquiv_coords upper t y).1]
    ring
  have h1: (edgePackedInwardEquiv upper t z) 1-(edgePackedInwardEquiv upper t y) 1=
      cornerNormalSign upper*(z 1-y 1):=by
    rw [(edgePackedInwardEquiv_coords upper t z).2,(edgePackedInwardEquiv_coords upper t y).2]
    ring
  simp only [Fin.sum_univ_two,PiLp.sub_apply,Real.norm_eq_abs,sq_abs,h0,h1]
  cases upper
  · simp [cornerNormalSign]
  · simp [cornerNormalSign];congr 1;ring

private theorem edgePackedInwardEquiv_chart (upper:Bool)(t:ℝ)(z:E₂):
    euclideanPlane (edgePackedInwardEquiv upper t z)=logCornerCurrentChart upper t z:=by
  rw [euclideanPlane_apply,(edgePackedInwardEquiv_coords upper t z).1,
    (edgePackedInwardEquiv_coords upper t z).2]
  rfl

/-- Restrict actual upper half-disk energy to a genuinely interior
physical subset contained in a small translated ball near that edge. -/
private theorem edge_small_energy_transfer (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    {r0 t θ r R ε:ℝ}(hr0:0<r0)(_hθ:θ∈Ioo 0 (Real.pi/2))
    (hsmall:r+|θ-cornerNormalOffset upper|≤R){D:Set E₂}
    (hD:MeasurableSet D)(hball:D⊆ball (microscopicEuclidean (t,θ)) r)
    (hdom:D⊆logCornerDifferenceDomain S left north r0)
    (hstrip:D⊆{z|0<z 0∧0<z 1∧z 1<Real.pi/2})
    (hdata:
      let m:=nativeCornerRetainedReference S T left north r0 t
      let A:=ball (0:E₂) R∩{z|0<z 1}
      let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
      let g:=fun z:E₂=>currentNorm (fun i=>orbD i f) (logCornerCurrentChart upper t z)^2
      let V:=fun z:E₂=>logCornerTwistSource S T left north r0 (logCornerCurrentChart upper t z)
      IntegrableOn g A∧IntegrableOn V A∧(∫z in A,g z+V z)≤ε):
    let a:=logCornerA S left north r0∘euclideanPlane
    let p:=logCornerP S T left north r0∘euclideanPlane
    let Y:=logCornerActualY S T left north r0∘euclideanPlane
    let F:=if upper then hyperbolicEnergy p Y else fun z=>Frequency.gradSq a z+logCornerTwistEnergyPlane S T left north r0 z
    IntegrableOn F D∧(∫z in D,F z)≤ε:=by
  let a:=logCornerA S left north r0∘euclideanPlane
  let p:=logCornerP S T left north r0∘euclideanPlane
  let Y:=logCornerActualY S T left north r0∘euclideanPlane
  let F:=if upper then hyperbolicEnergy p Y else fun z=>Frequency.gradSq a z+logCornerTwistEnergyPlane S T left north r0 z
  let m:=nativeCornerRetainedReference S T left north r0 t
  let A:=ball (0:E₂) R∩{z|0<z 1}
  let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
  let g:=fun z:E₂=>currentNorm (fun i=>orbD i f) (logCornerCurrentChart upper t z)^2
  let V:=fun z:E₂=>logCornerTwistSource S T left north r0 (logCornerCurrentChart upper t z)
  let e:=edgePackedInwardEquiv upper t
  have hp:=edgePackedInwardEquiv_preserving upper t
  have hpre:e⁻¹' D⊆A:=by
    intro z hz
    have hdz:e z∈D:=hz
    have hd:=mem_ball.mp (hball hdz)
    have hdist:dist (microscopicEuclidean (t,θ)) (e 0)=|θ-cornerNormalOffset upper|:=by
      have he0:(e 0) 0=t:=by
        change (edgePackedInwardEquiv upper t 0) 0=t
        rw [(edgePackedInwardEquiv_coords upper t (0:E₂)).1]
        simp
      have he1:(e 0) 1=cornerNormalOffset upper:=by
        change (edgePackedInwardEquiv upper t 0) 1=_
        rw [(edgePackedInwardEquiv_coords upper t (0:E₂)).2]
        simp
      rw [dist_eq_norm,PiLp.norm_eq_of_L2]
      simp [PiLp.sub_apply,Fin.sum_univ_two,microscopicEuclidean,Real.norm_eq_abs,sq_abs,he0,he1,Real.sqrt_sq_eq_abs]
    have hnorm:dist z 0<R:=by
      rw [←edgePackedInwardEquiv_dist upper t z 0]
      have H:=dist_triangle (e z) (microscopicEuclidean (t,θ)) (e 0)
      linarith only [H,hd,hdist,hsmall]
    refine ⟨mem_ball.mpr hnorm,?_⟩
    have hpos:0<(e z) 1∧(e z) 1<Real.pi/2:=(hstrip hdz).2
    change 0<z 1
    rw [(edgePackedInwardEquiv_coords upper t z).2] at hpos
    cases upper <;> simp [cornerNormalOffset,cornerNormalSign] at hpos <;> linarith [hpos.1,hpos.2]
  have hEq:∀z∈e⁻¹' D,F (e z)=g z+V z:=by
    intro z hz
    have hs:=nativeLogCorner_halfPlane_system S T left north hr0 (hdom hz)
    let w:=logCornerCurrentChart upper t z
    have hw:euclideanPlane (e z)=w:=edgePackedInwardEquiv_chart upper t z
    let a0:=cornerRetainedOrbitA S T left north upper r0
    have hf:f=fun v=>a0 v-m/2:=by cases upper <;> rfl
    have hgrad:g z=conformalDot 1 a0 a0 w:=by
      change (currentNorm (fun i=>orbD i f) w)^2=_
      rw [currentNorm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _),hf]
      have HD(i:Fin 2):orbD i (fun v=>a0 v-m/2) w=orbD i a0 w:=by unfold orbD;rw [fderiv_sub_const]
      rw [Fin.sum_univ_two,HD 0,HD 1]
      change _=(1:ℝ)⁻¹^2*(orbD 0 a0 w*orbD 0 a0 w)+orbD 1 a0 w*orbD 1 a0 w
      ring
    have hTp:logCornerTwistEnergyPlane S T left north r0 (e z)=V z:=by
      change logCornerTwistSource S T left north r0 (euclideanPlane (e z))=_
      rw [hw]
    cases upper
    · change Frequency.gradSq a (e z)+logCornerTwistEnergyPlane S T left north r0 (e z)=g z+V z
      rw [hs.2.2.2.2.1,hw,hgrad,hTp]
      rfl
    · change hyperbolicEnergy p Y (e z)=g z+V z
      unfold hyperbolicEnergy
      rw [hs.2.2.2.1,hs.2.2.1,hw,hgrad]
      rfl
  have hsum:IntegrableOn (fun z=>g z+V z) A:=hdata.1.add hdata.2.1
  have hn:∀z:E₂,0≤g z+V z:=fun z=>add_nonneg (sq_nonneg _)
    (logCornerTwistSource_nonneg S T left north r0 _)
  have hi:IntegrableOn (F∘e) (e⁻¹' D):=
    (hsum.mono_set hpre).congr_fun (fun z hz=>(hEq z hz).symm) (e.measurable hD)
  have hcv:=hp.setIntegral_preimage_emb e.measurableEmbedding F D
  refine ⟨(hp.integrableOn_comp_preimage e.measurableEmbedding).mp hi,?_⟩
  rw [←hcv,setIntegral_congr_fun (e.measurable hD) hEq]
  exact (setIntegral_mono_set hsum (Eventually.of_forall hn) hpre.eventuallySubset).trans hdata.2.2

/-- Uniform small true energy at arbitrary positive angular centers.
All measured subsets are actual interior points; in particular the axis
case uses the regular A variable, never the singular P field. -/
theorem nativeCorner_halfPlane_small_energy_uniform {Λ r0 δ B d Mmax ε:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hε:0<ε)
    (left north:Bool):
    ∃tmin≥2,∃η∈Ioo (0:ℝ) (Real.pi/4),∃r>0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B d≤Mmax→
      ∀θ∈Ioo 0 (Real.pi/2),
      let c:=microscopicEuclidean (t,θ)
      let U:=logCornerDifferenceDomain S left north r0
      let a:=logCornerA S left north r0∘euclideanPlane
      let p:=logCornerP S T left north r0∘euclideanPlane
      let Y:=logCornerActualY S T left north r0∘euclideanPlane
      let Vtwist:=logCornerTwistEnergyPlane S T left north r0
      ∀D:Set E₂,MeasurableSet D→D⊆ball c r→D⊆U→D⊆{z|0<z 0∧0<z 1∧z 1<Real.pi/2}→
      (θ≤η→IntegrableOn (fun z=>Frequency.gradSq a z+Vtwist z) D∧
        (∫z in D,Frequency.gradSq a z+Vtwist z)≤ε)∧
      (η<θ→IntegrableOn (hyperbolicEnergy p Y) D∧(∫z in D,hyperbolicEnergy p Y z)≤ε):=by
  obtain ⟨t0,ht0,rL,hrL,H0⟩:=nativeCornerMatchedEdge_small_energy_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax hε left north false
  obtain ⟨t1,ht1,rU,hrU,H1⟩:=nativeCornerMatchedEdge_small_energy_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax hε left north true
  let η:=min rL rU/4
  have hη:0<η:=div_pos (lt_min hrL.1 hrU.1) (by norm_num)
  have hη':η<Real.pi/4:=by dsimp [η];linarith [min_le_left rL rU,hrL.2,Real.pi_pos]
  obtain ⟨t2,ht2,H2⟩:=nativeCorner_interior_source_smallBall_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax hη hη'
  obtain ⟨rI,hrI,H3⟩:=H2 ε hε
  let r:=min η rI/4
  have hr':0<r:=div_pos (lt_min hη hrI) (by norm_num)
  have hηL:2*η≤rL:=by dsimp [η];linarith [min_le_left rL rU,hrL.1]
  have hηU:2*η≤rU:=by dsimp [η];linarith [min_le_right rL rU,hrU.1]
  have hrη:r≤η:=by dsimp [r];linarith [min_le_left η rI]
  have hri:r≤rI:=by dsimp [r];linarith [min_le_right η rI]
  refine ⟨max t2 (max t0 t1),ht2.trans (le_max_left _ _),η,⟨hη,hη'⟩,r,hr',?_⟩
  intro S T t ht hS hrx hb hM θ hθ c U a p Y Vtwist D hD hball hdom hstrip
  constructor
  · intro hnear
    have hsmall:r+|θ-cornerNormalOffset false|≤rL:=by
      simp [cornerNormalOffset,abs_of_nonneg hθ.1.le]
      linarith
    exact edge_small_energy_transfer S T left north false hr hθ hsmall hD hball hdom hstrip
      (H0 S T t ((le_max_left _ _).trans ((le_max_right _ _).trans ht)) hS hrx hb hM)
  · intro hnot
    by_cases hu:Real.pi/2-θ≤η
    · have hsmall:r+|θ-cornerNormalOffset true|≤rU:=by
        simp [cornerNormalOffset,abs_of_nonpos (sub_nonpos.mpr hθ.2.le)]
        linarith
      exact edge_small_energy_transfer S T left north true hr hθ hsmall hD hball hdom hstrip
        (H1 S T t ((le_max_right _ _).trans ((le_max_right _ _).trans ht)) hS hrx hb hM)
    · let b:=microscopicEuclidean (0,θ)
      have hb':b∈cornerPackedRect (-1/2) (1/2) η (Real.pi/2-η):=by
        change (0:ℝ)∈Icc (-1/2) (1/2)∧θ∈Icc η (Real.pi/2-η)
        exact ⟨by norm_num, hnot.le, by linarith [lt_of_not_ge hu]⟩
      have hc:horizonAffine t 0 false b=c:=by
        ext i;fin_cases i
        · change (horizonAffine t 0 false b) 0=t
          rw [(horizonAffine_coords _ _ _ _).1]
          simp [b,microscopicEuclidean]
        · change (horizonAffine t 0 false b) 1=θ
          rw [(horizonAffine_coords _ _ _ _).2]
          simp [b,microscopicEuclidean]
      have H:= (H3 S T left north t ((le_max_left _ _).trans ht) hS hrx hb hM b hb').2
      rw [hc] at H
      have hsub:D⊆closedBall c rI:=hball.trans ((ball_subset_ball hri).trans ball_subset_closedBall)
      let G:=logCornerHorizonSourcePlane S T left north r0
      have hGI:IntegrableOn G D:=H.1.mono_set hsub
      have hGM:(∫z in D,G z)≤ε:=(setIntegral_mono_set H.1 H.2.1 hsub.eventuallySubset).trans H.2.2
      have hcmp:∀z∈D,hyperbolicEnergy p Y z≤G z:=by
        intro z hz
        have H':=packed_horizon_source_exact S T left north hr (hdom hz)
        change hyperbolicEnergy p Y z≤logCornerHorizonSourcePlane S T left north r0 z
        rw [H']
        have hQ:0≤logCornerQ S left north r0 (euclideanPlane z):=
          mul_nonneg (by positivity [S.Λ_pos]) (Real.exp_nonneg _)
        linarith
      have h0:∀z,0≤hyperbolicEnergy p Y z:=fun z=>add_nonneg
        (Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
      have hS':=nativeLogCorner_halfPlane_fields_smooth S T left north hr
      have hEnergy:ContinuousOn (hyperbolicEnergy p Y) U:=by
        have hpd(i:Fin 2):ContDiffOn ℝ ∞ (partialDeriv i p) U:=
          ((hS'.1.fderiv_of_isOpen (logCornerDifferenceDomain_open S left north r0) (m:=∞) (by simp)).clm_apply contDiffOn_const)
        have hYd(i:Fin 2):ContDiffOn ℝ ∞ (partialDeriv i Y) U:=
          ((hS'.2.1.fderiv_of_isOpen (logCornerDifferenceDomain_open S left north r0) (m:=∞) (by simp)).clm_apply contDiffOn_const)
        have hZ(i:Fin 2):ContinuousOn (hyperbolicZ p Y i) U:=
          (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul hS'.1.continuousOn))).mul (hYd i).continuousOn
        unfold hyperbolicEnergy Frequency.gradSq
        exact (continuousOn_finsetSum _ (fun i _=>(hpd i).continuousOn.pow 2)).add
          (continuousOn_finsetSum _ (fun i _=>(hZ i).pow 2))
      have hm:(AEStronglyMeasurable (hyperbolicEnergy p Y) (volume.restrict D)):=
        (hEnergy.mono hdom).aestronglyMeasurable hD
      have hEI:IntegrableOn (hyperbolicEnergy p Y) D:=hGI.mono' hm
        ((ae_restrict_iff' hD).2 (Eventually.of_forall fun z hz=>by rw [Real.norm_eq_abs,abs_of_nonneg (h0 z)];exact hcmp z hz))
      exact ⟨hEI,(setIntegral_mono_on hEI hGI hD hcmp).trans hGM⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
