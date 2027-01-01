/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSelectedWidth
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNearMassTransfer
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisAwayNarrowMass
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisExtendedMass
import Mathlib.Tactic

/-! # Exclusion of a near-maximal ordinary axis interval

A subsequence of selected widths yields one fixed physical chart
with genuine reflected narrow-axis bounds. The actual normalized
near-axis masses vanish on the corresponding compact rectangle.
The rest of the original collar has a positive angular margin and
uniform unnormalized energy. The selected fraction cannot survive.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeOpenAxis_failure_impossible {Λ J A r0 δ B:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(north:Bool)
    (hfamily:∀n,(S n).Λ=Λ∧(T n).J=J∧(S n).horizonAreaLeft≤A∧(S n).horizonAreaRight≤A)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (a b:ℕ→ℝ)
    (hvalid:∀n,r0/4≤a n∧a n≤b n∧b n≤(S n).μ*Real.pi-r0/4∧b n-a n≤1)
    (hM:Tendsto (nativeCornerSequenceNormalization S T r0 δ B (r0/4)) atTop atTop)
    (hE:∀n,nativeCornerSequenceNormalization S T r0 δ B (r0/4) n/4<
      nativePolarWindowEnergy (S n) (T n) r0 δ B (.axis north (a n) (b n))):False:=by
  obtain ⟨χ,hχ,L,hL,_,hI⟩:=nativeOpenAxis_selected_width_subsequence S a b hr hvalid
  let η:=r0/64
  have hη:0<η:=by dsimp [η];positivity
  let S₁:=S∘χ
  let T₁:∀n,GlobalTwist (S₁ n):=fun n=>T (χ n)
  let a₁:=a∘χ
  let b₁:=b∘χ
  let d:=r0/4
  have hd:0<d:=by dsimp [d];positivity
  have hM₁:Tendsto (nativeCornerSequenceNormalization S₁ T₁ r0 δ B d) atTop atTop:=hM.comp hχ.tendsto_atTop
  have hI₁:∀ᶠ n in atTop,r0/8≤a₁ n+(-η)∧a₁ n+(L+η)≤(S₁ n).μ*Real.pi-r0/8:=by
    filter_upwards [hI] with n hn
    change r0/8≤a (χ n)+(-(r0/64)) ∧ a (χ n)+(L+r0/64)≤(S (χ n)).μ*Real.pi-r0/8
    exact ⟨by linarith [hn.1],by linarith [hn.2.1]⟩
  obtain ⟨ψ,hψ,hDecay⟩:=nativeOpenAxis_fixedChart_decay (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hd
    (show r0/8≤d by dsimp [d];linarith) le_rfl
    (l:= -η) (u:=L+η) (by linarith [hL.1]) S₁ T₁ north a₁
    (fun n=>hfamily (χ n)) (fun n=>hparam (χ n)) hI₁ hM₁
  let K:=cornerPackedRect (-η/2) (L+η/2) 0 (r0/32)
  obtain ⟨hS,_,hQ⟩:=hDecay K (cornerPackedRect_compact _ _ _ _)
    (nativeOpenAxis_selected_compact_subset hr hL.1)
  let S₂:=S₁∘ψ
  let T₂:∀n,GlobalTwist (S₂ n):=fun n=>T₁ (ψ n)
  let a₂:=a₁∘ψ
  let b₂:=b₁∘ψ
  let M:=nativeCornerSequenceNormalization S₂ T₂ r0 δ B d
  have hM₂:Tendsto M atTop atTop:=hM₁.comp hψ.tendsto_atTop
  have hv₂(n:ℕ):d≤a₂ n∧a₂ n≤b₂ n∧b₂ n≤(S₂ n).μ*Real.pi-d∧b₂ n-a₂ n≤1:=hvalid (χ (ψ n))
  have hp₂(n:ℕ):r0≤(S₂ n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S₂ n) (T₂ n) north p|≤B:=hparam (χ (ψ n))
  have hw₂:∀ᶠ n in atTop,b₂ n-a₂ n≤L+η/2:=by
    exact (hψ.tendsto_atTop.eventually hI).mono fun _ hn=>hn.2.2
  have hi₂:∀ᶠ n in atTop,r0/8≤a₂ n-η/2∧a₂ n+L+η/2≤(S₂ n).μ*Real.pi-r0/8:=by
    filter_upwards [hψ.tendsto_atTop.eventually hI] with n hn
    refine ⟨?_,?_⟩
    · change r0/8≤a (χ (ψ n))-(r0/64)/2
      linarith [hn.1]
    · change a (χ (ψ n))+L+(r0/64)/2≤(S (χ (ψ n))).μ*Real.pi-r0/8
      linarith [hn.2.1]
  obtain ⟨hNearG,hNearH⟩:=nativeOpenAxis_near_window_mass_zero S₂ T₂ north hr hrδ hδπ hB hd hη hL.1 hp₂ a₂ b₂
    (fun n=>⟨(hv₂ n).1,(hv₂ n).2.1,(hv₂ n).2.2.1⟩) hw₂ hi₂ hS hQ
  obtain ⟨C,hC,HFar⟩:=fixedSpin_openAxis_awayNarrow_mass_bound (A:=A) hΛ hJ hr hrδ hδπ hB hd
  let G:=fun n z=>nativeOpenAxisGradient (S₂ n) (physicalTargetPoint (S₂ n) z)
  let H:=fun n z=>nativeOpenAxisSquareDensity (S₂ n) (T₂ n) north B (physicalTargetPoint (S₂ n) z)
  let I:=fun n=>physicalTargetPoint (S₂ n) ⁻¹' nativeOpenAxisWindow (S₂ n) north (r0/32) (a₂ n) (b₂ n)
  let J:=fun n=>physicalTargetPoint (S₂ n) ⁻¹' nativeOpenAxisAwayNarrowWindow (S₂ n) north r0 δ (a₂ n) (b₂ n)
  have hMpos(n:ℕ):0<M n:=(show (0:ℝ)<1 by norm_num).trans_le (nativePolarNormalization_pos (S₂ n) (T₂ n) r0 δ B d)
  have hbound(n:ℕ):nativePolarWindowEnergy (S₂ n) (T₂ n) r0 δ B (.axis north (a₂ n) (b₂ n))≤
      (∫p in I n,G n p)+(∫p in I n,H n p)+C:=by
    let P:=physicalTargetPoint (S₂ n) ⁻¹' nativeOpenAxisWindow (S₂ n) north δ (a₂ n) (b₂ n)
    have hP:P=I n∪J n:=by
      dsimp only [P,I,J]
      rw [←Set.preimage_union]
      congr 1
      cases north
      · simp only [nativeOpenAxisWindow,nativeOpenAxisAwayNarrowWindow,relativeAxisCollarLower,relativeAxisCollarUpper,
          Bool.false_eq_true,ite_false]
        rw [Set.union_comm,←Set.prod_union,Icc_union_Icc_eq_Icc (by linarith : Real.pi-δ≤Real.pi-r0/32) (by linarith)]
      · simp only [nativeOpenAxisWindow,nativeOpenAxisAwayNarrowWindow,relativeAxisCollarLower,relativeAxisCollarUpper,ite_true]
        rw [←Set.prod_union,Icc_union_Icc_eq_Icc (by positivity : (0:ℝ)≤r0/32) (by linarith)]
    have hV:=hv₂ n
    obtain ⟨iG,iH,nG,nH⟩:=nativeOpenAxisPhysical_integrable_nonneg (S₂ n) (T₂ n) north
      (hd.trans_le hV.1) (hV.2.2.1.trans_lt (by linarith)) hδ hδπ hB ((hp₂ n).2 north)
    have iG0:IntegrableOn (G n) P:=iG
    have iH0:IntegrableOn (H n) P:=iH
    have nG0:0≤ᵐ[volume.restrict P] G n:=nG
    have nH0:0≤ᵐ[volume.restrict P] H n:=nH
    have iGI:IntegrableOn (G n) (I n):=iG0.mono_set (by rw [hP];exact subset_union_left)
    have iGJ:IntegrableOn (G n) (J n):=iG0.mono_set (by rw [hP];exact subset_union_right)
    have iHI:IntegrableOn (H n) (I n):=iH0.mono_set (by rw [hP];exact subset_union_left)
    have iHJ:IntegrableOn (H n) (J n):=iH0.mono_set (by rw [hP];exact subset_union_right)
    have nGI:0≤ᵐ[volume.restrict (I n)] G n:=ae_restrict_of_ae_restrict_of_subset (by rw [hP];exact subset_union_left) nG0
    have nGJ:0≤ᵐ[volume.restrict (J n)] G n:=ae_restrict_of_ae_restrict_of_subset (by rw [hP];exact subset_union_right) nG0
    have nHI:0≤ᵐ[volume.restrict (I n)] H n:=ae_restrict_of_ae_restrict_of_subset (by rw [hP];exact subset_union_left) nH0
    have nHJ:0≤ᵐ[volume.restrict (J n)] H n:=ae_restrict_of_ae_restrict_of_subset (by rw [hP];exact subset_union_right) nH0
    have hIm:MeasurableSet (I n):=(measurableSet_Icc.prod measurableSet_Icc).preimage
      (physicalTargetPoint_smooth (S₂ n)).continuous.measurable
    have hJm:MeasurableSet (J n):=(measurableSet_Icc.prod measurableSet_Icc).preimage
      (physicalTargetPoint_smooth (S₂ n)).continuous.measurable
    obtain ⟨_,_,hG⟩:=physical_mass_union hIm hJm iGI iGJ nGI nGJ
    obtain ⟨_,_,hH⟩:=physical_mass_union hIm hJm iHI iHJ nHI nHJ
    have hF:=hfamily (χ (ψ n))
    obtain ⟨_,_,hFar⟩:=HFar (S₂ n) (T₂ n) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2
      north (a₂ n) (b₂ n) hV.1 hV.2.1 hV.2.2.1 hV.2.2.2 ((hp₂ n).2 north)
    change (∫p in J n,G n p)+(∫p in J n,H n p)≤C at hFar
    change (∫p in P,G n p)+(∫p in P,H n p)≤_
    rw [hP]
    linarith
  have hCL:Tendsto (fun n=>C/M n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_const_nhds (x:=C)).mul (tendsto_inv_atTop_zero.comp hM₂)
  have hUpper:Tendsto (fun n=>(∫p in I n,G n p)/M n+(∫p in I n,H n p)/M n+C/M n) atTop (𝓝 0):=by
    simpa only [add_zero] using (hNearG.add hNearH).add hCL
  have hPoint(n:ℕ):(1/4:ℝ)≤(∫p in I n,G n p)/M n+(∫p in I n,H n p)/M n+C/M n:=by
    have he:M n/4<nativePolarWindowEnergy (S₂ n) (T₂ n) r0 δ B (.axis north (a₂ n) (b₂ n)):=hE (χ (ψ n))
    have h:=div_le_div_of_nonneg_right ((le_of_lt he).trans (hbound n)) (hMpos n).le
    rw [add_div,add_div] at h
    have e:M n/4/M n=1/4:=by field_simp [ne_of_gt (hMpos n)]
    rw [e] at h
    exact h
  have hFalse:(1/4:ℝ)≤0:=le_of_tendsto_of_tendsto tendsto_const_nhds hUpper (Eventually.of_forall hPoint)
  norm_num at hFalse

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
