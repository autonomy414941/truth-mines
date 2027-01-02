/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeSmallSourceUniform
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedEdgeCurrentRawData
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedCoercivity
import Mathlib.Tactic

/-! # Arbitrarily small actual regular and twist energy at matched edges -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Correct inward-to-signed change of variables, with no translation
and with the second (normal) coordinate reflected at the upper edge. -/
private def inwardSignedEquiv (upper:Bool):E₂≃ᵐ E₂:=
  (cornerBandCylinderEquiv upper).trans (horizonAffineEquiv 0 (-cornerNormalOffset upper) false)

private theorem inwardSignedEquiv_coords (upper:Bool)(z:E₂):
    (inwardSignedEquiv upper z) 0=z 0 ∧
    (inwardSignedEquiv upper z) 1=cornerNormalSign upper*z 1:=by
  change (horizonAffine 0 (-cornerNormalOffset upper) false (cornerBandCylinderEquiv upper z)) 0=z 0 ∧
    (horizonAffine 0 (-cornerNormalOffset upper) false (cornerBandCylinderEquiv upper z)) 1=_
  rw [(horizonAffine_coords _ _ _ _).1,(horizonAffine_coords _ _ _ _).2,
    (cornerBandCylinderEquiv_coords upper z).1,(cornerBandCylinderEquiv_coords upper z).2]
  simp

private theorem inwardSignedEquiv_preserving (upper:Bool):
    MeasurePreserving (inwardSignedEquiv upper) volume volume:=
  (horizonAffine_preserving 0 (-cornerNormalOffset upper) false).comp
    (cornerBandCylinderEquiv_preserving upper)

private theorem inwardSignedEquiv_norm (upper:Bool)(z:E₂):‖inwardSignedEquiv upper z‖=‖z‖:=by
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,(inwardSignedEquiv_coords upper z).1,
    (inwardSignedEquiv_coords upper z).2]
  cases upper <;> simp [cornerNormalSign]

private theorem inwardSignedEquiv_chart (upper:Bool)(t:ℝ)(z:E₂):
    cornerMatchedEdgeEquiv upper t (inwardSignedEquiv upper z)=logCornerCurrentChart upper t z:=by
  rw [cornerMatchedEdgeEquiv_apply,(inwardSignedEquiv_coords upper z).1,
    (inwardSignedEquiv_coords upper z).2]
  rfl

private theorem inward_chart_interior {r t:ℝ}(hr:r≤Real.pi/32)(ht:2≤t)
    (upper:Bool){z:E₂}(hz:z∈ball 0 r∩{z|0<z 1}):
    0≤(logCornerCurrentChart upper t z).1∧
      (logCornerCurrentChart upper t z).2∈Ioo 0 (Real.pi/2):=by
  have hzN:‖z‖<r:=by simpa only [mem_ball,dist_zero_right] using hz.1
  have h0:=abs_lt.mp ((microscopic_coordinate_abs_le z 0).trans_lt hzN)
  have h1:=abs_lt.mp ((microscopic_coordinate_abs_le z 1).trans_lt hzN)
  have hp:0<z 1:=hz.2
  refine ⟨by change 0≤t+z 0;linarith [h0.1,Real.pi_lt_four],?_⟩
  change cornerNormalOffset upper+cornerNormalSign upper*z 1∈Ioo 0 (Real.pi/2)
  cases upper <;> simp [cornerNormalOffset,cornerNormalSign] <;>
    constructor <;> linarith [h1.1,h1.2,Real.pi_pos]

/-- Pointwise true inward regular-field energy plus scaled twist energy
is dominated by the actual superharmonic source in signed coordinates. -/
private theorem matchedEdge_energy_pointwise (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    {r0 B t r m:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)(hB:0≤B)
    (hb:∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B)
    (ht:2≤t)(hr':r≤Real.pi/32){z:E₂}(hz:z∈ball 0 r∩{z|0<z 1}):
    let p:=logCornerCurrentChart upper t z
    let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
    let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
    (currentNorm (fun i=>orbD i f) p)^2+logCornerTwistSource S T left north r0 p≤
      max (10/axisSquareEta B) 1*(-Δ q (inwardSignedEquiv upper z)):=by
  let p:=logCornerCurrentChart upper t z
  let a:=cornerRetainedOrbitA S T left north upper r0
  let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
  let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
  let W:=cornerRetainedOrbitW S T left north upper r0 B
  let C:=max (10/axisSquareEta B) 1
  have hp:=inward_chart_interior hr' ht upper hz
  have hExt:=logCornerMap_interior S.μ_pos hr hrx hry left north hp.1 hp.2
  have hcoll:=logCornerMap_mem_collar S left north hr hrx hry hp.1 hp.2
  have hW:ContDiffAt ℝ ∞ W p:=by
    cases upper
    · exact logCornerW_reflected_smoothAt S T left north hr hrx hry _ hp.1
        ⟨by linarith [hp.2.1,Real.pi_pos],hp.2.2⟩
    · exact logCornerw_reflected_smoothAt S T left north hr hrx hry hp.1
        ⟨hp.2.1,hp.2.2.trans (by linarith [Real.pi_pos])⟩
  have heq:cornerMatchedEdgeEquiv upper t (inwardSignedEquiv upper z)=p:=
    inwardSignedEquiv_chart upper t z
  have hW':ContDiffAt ℝ ∞ W (cornerMatchedEdgeEquiv upper t (inwardSignedEquiv upper z)):=by
    rw [heq];exact hW
  have hWp:=cornerMatchedEdgePull_smoothAt upper t hW'
  have hL:-Δ q (inwardSignedEquiv upper z)= -conformalLaplacian 1 W p:=by
    change -Δ (cornerMatchedEdgePull upper t W-(fun _:E₂=>nativeCornerRetainedReference S T left north r0 t))
      (inwardSignedEquiv upper z)=_
    rw [(hWp.of_le (by simp)).laplacian_sub contDiffAt_const,InnerProductSpace.laplacian_const,
      Pi.zero_apply,sub_zero,cornerMatchedEdgePull_laplacian upper t hW',heq]
  have hf:f=fun w=>a w-m/2:=by cases upper <;> rfl
  have hgrad:(currentNorm (fun i=>orbD i f) p)^2=conformalDot 1 a a p:=by
    rw [currentNorm_eq,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _),hf]
    change (∑i:Fin 2,(orbD i (fun w=>a w-m/2) p)^2)=_
    have HD(i:Fin 2):orbD i (fun w=>a w-m/2) p=orbD i a p:=by
      unfold orbD
      rw [fderiv_sub_const]
    rw [Fin.sum_univ_two,HD 0,HD 1]
    change _=(1:ℝ)⁻¹^2*(orbD 0 a p*orbD 0 a p)+orbD 1 a p*orbD 1 a p
    ring
  change (currentNorm (fun i=>orbD i f) p)^2+logCornerTwistSource S T left north r0 p≤
    C*(-Δ q (inwardSignedEquiv upper z))
  rw [hgrad,hL]
  let x:=logCornerMap S.μ left north r0 p
  let A:=actualTargetBackground S T
  let R2:=(logCornerRadius r0 p)^2
  have hV:0≤R2*targetPotential A x:=mul_nonneg (sq_nonneg _)
    (mul_nonneg S.Λ_pos.le (Real.exp_pos _).le)
  have hT:0≤logCornerTwistSource S T left north r0 p:=logCornerTwistSource_nonneg S T left north r0 p
  have hG:0≤conformalDot 1 a a p:=by
    change 0≤(1:ℝ)⁻¹^2*(orbD 0 a p*orbD 0 a p)+orbD 1 a p*orbD 1 a p
    norm_num
    nlinarith [sq_nonneg (orbD 0 a p),sq_nonneg (orbD 1 a p)]
  cases upper
  · have hCo:=(logCorner_coercivity S T left north r0 hB hr hExt (hb _ hcoll)).1
    have hη:=axisSquareEta_pos B
    have HC:=mul_le_mul_of_nonneg_left hCo (show 0≤10/axisSquareEta B by positivity)
    rw [←mul_assoc,show 10/axisSquareEta B*(axisSquareEta B/10)=1 by field_simp [hη.ne'],one_mul] at HC
    have hDb:0≤R2*(∑i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) x)^2):=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
    have hbound:conformalDot 1 a a p+logCornerTwistSource S T left north r0 p≤
        (10/axisSquareEta B)*(-conformalLaplacian 1 W p):=by
      change conformalDot 1 (logCornerA S left north r0) (logCornerA S left north r0) p+
        logCornerTwistSource S T left north r0 p≤_
      rw [logCornerA_energy S left north r0 hExt,logCornerTwistSource,targetTwistEnergy_eq_sum_B]
      change R2*(2*targetPotential A x+(∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) x)^2)+
        (∑i:Fin 2,(targetB S.μ A i x)^2)+(∑i:Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) x)^2))
        ≤(10/axisSquareEta B)*(-conformalLaplacian 1 W p) at HC
      change R2*(∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) x)^2)+
        R2*(∑i:Fin 2,(targetB S.μ A i x)^2)≤_
      nlinarith only [HC,hV,hDb]
    have hn:0≤-conformalLaplacian 1 W p:=by
      by_contra H
      have hm:=mul_neg_of_pos_of_neg (show 0<10/axisSquareEta B by positivity) (lt_of_not_ge H)
      linarith only [hbound,hG,hT,hm]
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  · have hEq:=logCorner_horizonPotential_equation S T left north r0 hr hExt
    have hbound:conformalDot 1 a a p+logCornerTwistSource S T left north r0 p≤
        -conformalLaplacian 1 W p:=by
      change conformalDot 1 (logCornerP S T left north r0) (logCornerP S T left north r0) p+
        logCornerTwistSource S T left north r0 p≤_
      rw [logCornerP_energy S T left north r0 hExt,logCornerTwistSource,targetTwistEnergy_eq_sum_B]
      change -conformalLaplacian 1 W p=R2*(targetPotential A x+
        (∑i:Fin 2,(d S.μ i A.p x)^2)+(∑i:Fin 2,(targetB S.μ A i x)^2)) at hEq
      change R2*(∑i:Fin 2,(d S.μ i A.p x)^2)+R2*(∑i:Fin 2,(targetB S.μ A i x)^2)≤_
      nlinarith only [hEq,hV]
    have hn:0≤-conformalLaplacian 1 W p:=by linarith only [hbound,hG,hT]
    exact hbound.trans ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hn))

/-- Actual regular and twist energy on an inward edge half disk
is uniformly arbitrarily small in the original fixed late-time class. -/
theorem nativeCornerMatchedEdge_small_energy_uniform {Λ r0 δ B d Mmax ε:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hε:0<ε)
    (left north upper:Bool):
    ∃tmin≥2,∃r∈Ioo (0:ℝ) (Real.pi/64),
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B d≤Mmax→
      let m:=nativeCornerRetainedReference S T left north r0 t
      let A:=ball (0:E₂) r∩{z|0<z 1}
      let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
      let g:=fun z:E₂=>currentNorm (fun i=>orbD i f) (logCornerCurrentChart upper t z)^2
      let V:=fun z:E₂=>logCornerTwistSource S T left north r0 (logCornerCurrentChart upper t z)
      IntegrableOn g A∧IntegrableOn V A∧(∫z in A,g z+V z)≤ε:=by
  let R:=Real.pi/64
  let C:=max (10/axisSquareEta B) 1
  have hC:0<C:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨t0,ht0,r,hr',H0⟩:=nativeCornerMatchedEdge_small_source_mass_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax (div_pos hε hC) left north upper
  obtain ⟨t1,ht1,N,hN,H1⟩:=nativeCornerMatchedEdge_current_raw_data hΛ hr hry hrδ hδ hδπ hB hd hMmax
  refine ⟨max t0 t1,ht0.trans (le_max_left _ _),r,hr',?_⟩
  intro S T t ht hS hrx hb hM
  dsimp only
  let m:=nativeCornerRetainedReference S T left north r0 t
  let A:=ball (0:E₂) r∩{z|0<z 1}
  let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
  let g:=fun z:E₂=>currentNorm (fun i=>orbD i f) (logCornerCurrentChart upper t z)^2
  let V:=fun z:E₂=>logCornerTwistSource S T left north r0 (logCornerCurrentChart upper t z)
  let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
  let J:=fun z:E₂=>-Δ q z
  have hA:MeasurableSet A:=measurableSet_ball.inter (measurableSet_lt measurable_const
    (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.measurable)
  have hA2:A⊆ball (0:E₂) (2*R)∩{z|0<z 1}:=by
    intro z hz
    exact ⟨ball_subset_ball (by dsimp [R];linarith [hr'.2,Real.pi_pos]) hz.1,hz.2⟩
  have hD:=H1 S T left north upper t ((le_max_right _ _).trans ht) hS hrx hb hM
  have hgi:IntegrableOn g A:=hD.2.1.1.mono_set hA2
  have hVi:IntegrableOn V A:=hD.2.2.1.mono_set hA2
  have hS0:=H0 S T t ((le_max_left _ _).trans ht) hS hrx hb hM
  let e:=inwardSignedEquiv upper
  have hm:=inwardSignedEquiv_preserving upper
  have hpre:e⁻¹' (e '' A)=A:=e.injective.preimage_image A
  have hsub:e '' A⊆ball (0:E₂) r:=by
    rintro _ ⟨z,hz,rfl⟩
    have H:=hz.1
    rw [mem_ball,dist_zero_right] at H ⊢
    rw [inwardSignedEquiv_norm]
    exact H
  have hi:=((hm.integrableOn_comp_preimage e.measurableEmbedding).mpr (hS0.1.mono_set hsub))
  have hc:=hm.setIntegral_preimage_emb e.measurableEmbedding J (e '' A)
  rw [hpre] at hi hc
  have hnon:0≤ᵐ[volume.restrict (ball (0:E₂) r)] J:=
    (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hS0.2.1)
  have hJ:(∫z in A,J (e z))≤ε/C:=hc.trans_le
    ((setIntegral_mono_set hS0.1 hnon hsub.eventuallySubset).trans hS0.2.2)
  have hxb:r0<S.μ*Real.pi:=by linarith [mul_pos S.μ_pos Real.pi_pos]
  have hyb:r0<Real.pi:=by linarith [Real.pi_pos]
  have hb':∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B:=by
    intro p hp
    apply hb north p
    rcases hp with ⟨hx,hy⟩
    refine ⟨hx,?_⟩
    cases north <;> simp [relativeAxisCollarLower,relativeAxisCollarUpper] at hy ⊢ <;>
      constructor <;> linarith [hy.1,hy.2]
  have hpt:∀z∈A,g z+V z≤C * J (e z):=by
    intro z hz
    exact matchedEdge_energy_pointwise S T left north upper hr hxb hyb hB hb'
      (ht0.trans ((le_max_left _ _).trans ht)) (by linarith [hr'.2,Real.pi_pos]) hz
  refine ⟨hgi,hVi,?_⟩
  calc
    _≤∫z in A,C * J (e z):=setIntegral_mono_on (hgi.add hVi) (hi.const_mul _) hA hpt
    _=C*(∫z in A,J (e z)):=integral_const_mul _ _
    _≤C*(ε/C):=mul_le_mul_of_nonneg_left hJ hC.le
    _=ε:=by field_simp [hC.ne']

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
