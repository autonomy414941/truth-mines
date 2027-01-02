/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerAnnularTrace
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerNormalizedWindowUniform
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawTwistEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDifferencePointwise
import Mathlib.Tactic

/-! # Actual regular data for the matched boundary current

The current is regular across the signed angular edge on the
fixed small reflected disk. Its genuine unweighted regular
gradient square and radius-scaled twist source are restricted from
the already proved matched rectangle moments by the very same
volume-preserving signed chart. The density ceiling and density
gradient moment needed for an annular flux bound remain separate.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Literal nonvanishing denominators for the current on the
whole fixed signed disk, not just its positive half. -/
theorem matchedEdgeCurrent_regular_denominators (S:Space)(left north upper:Bool)
    {r0 t:ℝ}(hr:0<r0)(hrx:r0≤S.μ*Real.pi/2)(hry:r0≤Real.pi/2)(ht:2≤t)
    {z:E₂}(hz:z∈ball 0 (3*(Real.pi/64))):
    let p:=logCornerMap S.μ left north r0 (logCornerCurrentChart upper t z)
    S.v₀ p≠0∧1+relativeAxisSign north*Real.cos p.2≠0∧
      (if upper then S.V p else S.U p)≠0:=by
  let x:=logCornerCurrentChart upper t z
  let p:=logCornerMap S.μ left north r0 x
  let r:=logCornerRadius r0 x
  let X:=logCornerX r0 x
  let Y:=logCornerY r0 x
  have hzN:‖z‖<3*(Real.pi/64):=by simpa only [mem_ball,dist_zero_right] using hz
  have hz0:=abs_lt.mp ((microscopic_coordinate_abs_le z 0).trans_lt hzN)
  have hz1:=abs_lt.mp ((microscopic_coordinate_abs_le z 1).trans_lt hzN)
  have hx0:0≤x.1:=by change 0≤t+z 0;linarith [hz0.1,Real.pi_lt_four]
  have hrad:0<r:=logCornerRadius_pos hr x
  have hradle:r≤r0:=logCornerRadius_le hr.le hx0
  have hYa:|Y|≤Real.pi/2:=by
    calc
      |Y|=r*|Real.sin x.2|:=by unfold Y logCornerY;rw [abs_mul,abs_of_pos hrad]
      _≤r*1:=mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hrad.le
      _≤_:=by rw [mul_one];exact hradle.trans hry
  have hYcos:0≤Real.cos Y:=Real.cos_nonneg_of_mem_Icc (abs_le.mp hYa)
  have hcos:relativeAxisSign north*Real.cos p.2=Real.cos Y:=by
    cases north
    · change (-1:ℝ)*Real.cos (Real.pi+(-1)*Y)=Real.cos Y
      rw [show Real.pi+(-1)*Y=Real.pi-Y by ring,Real.cos_pi_sub]
      ring
    · change (1:ℝ)*Real.cos (0+1*Y)=Real.cos Y
      simp
  refine ⟨(vProfile_pos S p).ne',by rw [hcos];linarith,?_⟩
  cases upper
  · have hθ:x.2∈Ioo (-(Real.pi/2)) (Real.pi/2):=by
      change (0+1*z 1)∈_
      constructor <;> linarith [hz1.1,hz1.2,Real.pi_pos]
    have hX:0<X:=mul_pos hrad (Real.cos_pos_of_mem_Ioo hθ)
    have hXle:X≤r0:=by
      exact (mul_le_mul_of_nonneg_left (Real.cos_le_one x.2) hrad.le).trans (by simpa using hradle)
    have hxd:0<X/S.μ:=div_pos hX S.μ_pos
    have hxU:X/S.μ<Real.pi:=(div_lt_iff₀ S.μ_pos).2 (by
      linarith [hXle,hrx,mul_pos S.μ_pos Real.pi_pos])
    have hx':p.1∈Ioo 0 Real.pi:=by
      change logCornerSide left+logCornerSign left*X/S.μ∈_
      cases left <;> simp [logCornerSide,logCornerSign,neg_div] <;> constructor <;> linarith
    change S.U p≠0
    have H:0<S.U p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hx'.1 hx'.2) (uProfile_pos S p)
    exact H.ne'
  · have hθ:x.2∈Ioo 0 Real.pi:=by
      change (Real.pi/2+(-1)*z 1)∈_
      constructor <;> linarith [hz1.1,hz1.2,Real.pi_pos]
    have hY:0<Y:=mul_pos hrad (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    have hYle:Y≤r0:=by
      exact (mul_le_mul_of_nonneg_left (Real.sin_le_one x.2) hrad.le).trans (by simpa using hradle)
    have hy':p.2∈Ioo 0 Real.pi:=by
      change logCornerSide north+logCornerSign north*Y∈_
      cases north <;> simp [logCornerSide,logCornerSign] <;> constructor <;> linarith [hYle,hry,Real.pi_pos]
    change S.V p≠0
    have H:0<S.V p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy'.1 hy'.2) (vProfile_pos S p)
    exact H.ne'

private theorem matchedEdgeCurrent_chart_in_rectangle (upper:Bool){z:E₂}
    (hz:z∈ball 0 (2*(Real.pi/64))∩{z|0<z 1}):
    cornerBandCylinderEquiv upper z∈cornerPackedRect (-1) 1
      (cornerAnchorLower upper) (cornerAnchorLower upper+cornerAnchorWidth upper):=by
  have hzN:‖z‖<2*(Real.pi/64):=by simpa only [mem_ball,dist_zero_right] using hz.1
  have h0:=abs_lt.mp ((microscopic_coordinate_abs_le z 0).trans_lt hzN)
  have h1:=abs_lt.mp ((microscopic_coordinate_abs_le z 1).trans_lt hzN)
  have hpos:0<z 1:=hz.2
  change (cornerBandCylinderEquiv upper z) 0∈Icc (-1:ℝ) 1 ∧
    (cornerBandCylinderEquiv upper z) 1∈Icc (cornerAnchorLower upper)
      (cornerAnchorLower upper+cornerAnchorWidth upper)
  rw [(cornerBandCylinderEquiv_coords upper z).1,(cornerBandCylinderEquiv_coords upper z).2]
  refine ⟨⟨by linarith [h0.1,Real.pi_lt_four],by linarith [h0.2,Real.pi_lt_four]⟩,?_⟩
  cases upper <;> simp [cornerNormalOffset,cornerNormalSign,cornerAnchorLower,cornerAnchorWidth] <;>
    constructor <;> linarith [h1.1,h1.2,Real.pi_pos]

private theorem matchedEdgeCurrent_chart_actual_coords (upper:Bool){t:ℝ}(ht:2≤t)
    {z:E₂}(hz:z∈ball 0 (2*(Real.pi/64))∩{z|0<z 1}):
    0≤(logCornerCurrentChart upper t z).1∧
      (logCornerCurrentChart upper t z).2∈Ioo 0 (Real.pi/2):=by
  have hzN:‖z‖<2*(Real.pi/64):=by simpa only [mem_ball,dist_zero_right] using hz.1
  have h0:=abs_lt.mp ((microscopic_coordinate_abs_le z 0).trans_lt hzN)
  have h1:=abs_lt.mp ((microscopic_coordinate_abs_le z 1).trans_lt hzN)
  have hpos:0<z 1:=hz.2
  refine ⟨by change 0≤t+z 0;linarith [h0.1,Real.pi_lt_four],?_⟩
  change cornerNormalOffset upper+cornerNormalSign upper*z 1∈Ioo 0 (Real.pi/2)
  cases upper <;> simp [cornerNormalOffset,cornerNormalSign] <;>
    constructor <;> linarith [h1.1,h1.2,Real.pi_pos]

/-- The real regular moment inputs to the boundary current estimate.
Only the genuine regular gradient and twist energy, not the
density itself or its gradient, are bounded here. -/
theorem nativeCornerMatchedEdge_current_raw_data {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃tmin≥2,∃N≥0,∀(S:Space)(T:GlobalTwist S)(left north upper:Bool)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      let m:=nativeCornerRetainedReference S T left north r0 t
      let R:=Real.pi/64
      let A:=ball (0:E₂) (2*R)∩{z|0<z 1}
      let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
      let g:=fun z:E₂=>currentNorm (fun i=>orbD i f) (logCornerCurrentChart upper t z)^2
      let Traw:=fun z:E₂=>logCornerTwistSource S T left north r0 (logCornerCurrentChart upper t z)
      ContDiffOn ℝ ∞ (logCornerHalfDiskCurrent S T left north upper r0 m t) (ball 0 (3*R))∧
      (IntegrableOn g A volume ∧ (∫z in A,g z)≤N)∧
      (IntegrableOn Traw A volume ∧ (∫z in A,Traw z)≤N):=by
  obtain ⟨t0,ht0,N0,hN0,H0⟩:=nativeCorner_normalized_window_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax
  obtain ⟨t1,ht1,N1,hN1,H1⟩:=nativeCorner_raw_rectangle_twist_energy_bound hr hry hrδ hδ hδπ hB hd hMmax
    (a:=-1) (b:=1) (by norm_num)
  refine ⟨max t0 t1,ht0.trans (le_max_left _ _),max N0 N1,hN0.trans (le_max_left _ _),?_⟩
  intro S T left north upper t ht hS hrx hb hM m R A f g Traw
  let e:=cornerBandCylinderEquiv upper
  let K:=cornerPackedRect (-1) 1 (cornerAnchorLower upper) (cornerAnchorLower upper+cornerAnchorWidth upper)
  let a:=cornerRetainedOrbitA S T left north upper r0
  let a0:=cornerNormalizedPull 1 t a
  let v:=fun z=>logCornerTwistEnergyPlane S T left north r0 (horizonAffine t 0 false z)
  have ht2:2≤t:=ht0.trans ((le_max_left _ _).trans ht)
  have hx:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have hSmooth:ContDiffOn ℝ ∞ (logCornerHalfDiskCurrent S T left north upper r0 m t) (ball 0 (3*R)):=
    logCornerHalfDiskCurrent_contDiffOn_regular S T left north upper r0 m t R
      (fun z hz=>matchedEdgeCurrent_regular_denominators S left north upper hr hrx hry ht2 hz)
  have hA:MeasurableSet A:=measurableSet_ball.inter (measurableSet_lt measurable_const
    (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.measurable)
  have hpre:e ⁻¹' (e '' A)=A:=e.injective.preimage_image A
  have hsub:e '' A⊆K:=by
    rintro y ⟨z,hz,rfl⟩
    exact matchedEdgeCurrent_chart_in_rectangle upper hz
  have transfer {w:E₂→ℝ}{N:ℝ}(hn:∀z,0≤w z)(hi:IntegrableOn w K)(hB:(∫z in K,w z)≤N):
      IntegrableOn (w∘e) A volume∧(∫z in A,w (e z))≤N:=by
    let H:=cornerBandCylinderEquiv_preserving upper
    have hI:=((H.integrableOn_comp_preimage e.measurableEmbedding).mpr (hi.mono_set hsub))
    have hc:=H.setIntegral_preimage_emb e.measurableEmbedding w (e '' A)
    rw [hpre] at hI hc
    exact ⟨hI,hc.trans_le ((setIntegral_mono_set hi (Eventually.of_forall hn) hsub.eventuallySubset).trans hB)⟩
  obtain ⟨_,_,_,ha,_,_,_⟩:=H0 S T left north upper t ((le_max_left _ _).trans ht) hS hrx hb hM
  have hgrad:=transfer (fun z=>sq_nonneg ‖planarGradient a0 z‖) ha.1 ha.2
  obtain ⟨_,_,hV0,hV1⟩:=H1 S T left north t ((le_max_right _ _).trans ht) hrx hb hM
  have hV:IntegrableOn v K ∧ (∫z in K,v z)≤N1:=by
    cases upper
    · simpa [K,cornerAnchorLower,cornerAnchorWidth,v] using hV0
    · have E:Real.pi/10+(Real.pi/2-Real.pi/10)=Real.pi/2:=by ring
      simpa [K,cornerAnchorLower,cornerAnchorWidth,v,E] using hV1
  have htwi:=transfer (fun z=>logCornerTwistEnergyPlane_nonneg S T left north r0
      (horizonAffine t 0 false z)) hV.1 hV.2
  have hTEq:∀z∈A,Traw z=v (e z):=by
    intro z _
    change logCornerTwistSource S T left north r0 (logCornerCurrentChart upper t z)=
      logCornerTwistEnergyPlane S T left north r0 (horizonAffine t 0 false (e z))
    rw [logCornerCurrentChart_eq]
    rfl
  have hGEq:∀z∈A,g z=‖planarGradient a0 (e z)‖^2:=by
    intro z hz
    let p:=logCornerCurrentChart upper t z
    have hcoords:=matchedEdgeCurrent_chart_actual_coords upper ht2 hz
    have hAs:ContDiffAt ℝ ∞ a p:=by
      cases upper
      · exact logCornerA_reflected_smoothAt S T left north hr hx hy hcoords.1
          ⟨by linarith [hcoords.2.1,Real.pi_pos],hcoords.2.2⟩
      · exact logCornerP_reflected_smoothAt S T left north hr hx hy hcoords.1
          ⟨hcoords.2.1,hcoords.2.2.trans (by linarith [Real.pi_pos])⟩
    have hf:f=fun w=>a w-m/2:=by
      cases upper <;> rfl
    have dEq(i:Fin 2):orbD i f p=orbD i a p:=by
      rw [hf]
      unfold orbD
      rw [fderiv_sub_const]
    have hp:cornerShiftEquiv t (e z)=p:=(logCornerCurrentChart_eq upper t z).symm
    have hA':DifferentiableAt ℝ a (cornerShiftEquiv t (e z)):=hp ▸ hAs.differentiableAt (by simp)
    change (currentNorm (fun i=>orbD i f) p)^2=_
    rw [currentNorm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _),
      Fin.sum_univ_two,dEq 0,dEq 1,planarGradient_sq_eq_gradSq,
      cornerNormalizedPull_gradSq 1 t hA',one_pow,div_one,hp]
    change _=(1:ℝ)⁻¹^2*(orbD 0 a p*orbD 0 a p)+orbD 1 a p*orbD 1 a p
    ring
  have hgi:IntegrableOn g A volume:=hgrad.1.congr_fun
    (fun z hz=>(hGEq z hz).symm) hA
  have hgm:(∫z in A,g z)≤N0:= (setIntegral_congr_fun hA hGEq).trans_le hgrad.2
  have hTi:IntegrableOn Traw A volume:=htwi.1.congr_fun
    (fun z hz=>(hTEq z hz).symm) hA
  have hTm:(∫z in A,Traw z)≤N1:=(setIntegral_congr_fun hA hTEq).trans_le htwi.2
  exact ⟨hSmooth,⟨hgi,hgm.trans (le_max_left _ _)⟩,⟨hTi,hTm.trans (le_max_right _ _)⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
