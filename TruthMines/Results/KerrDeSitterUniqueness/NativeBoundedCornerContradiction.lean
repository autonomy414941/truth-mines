/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBoundedCornerChart
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBoundedCornerNearWindowMass
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBoundedCornerFarMass
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerBoundedOuterMasses
import Mathlib.Tactic

/-! # Exclusion of a bounded-time near-maximal corner window

The near-axis slice has vanishing normalized mass by the true
fixed reflected chart. All three remaining pieces have a uniform
unnormalized bound from the positive angular margin. Together
these contradict near-maximality of the selected window.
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

theorem nativeBoundedCorner_failure_impossible
    {Λ J A r0 δ B d L:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/3)
    (hrδ:(5/4)*r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hdr:d≤r0/4)(hL:0≤L)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:Bool)
    (hfamily:∀n,(S n).Λ=Λ∧(T n).J=J∧(S n).horizonAreaLeft≤A∧(S n).horizonAreaRight≤A)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(ht:∀n,t n∈Icc 0 L)
    (hM:Tendsto (nativeCornerSequenceNormalization S T r0 δ B d) atTop atTop)
    (hE:∀n,nativeCornerSequenceNormalization S T r0 δ B d n/4<
      nativePolarWindowEnergy (S n) (T n) r0 δ B (.corner left north (t n))):False:=by
  have hrδ0:r0≤δ:=by linarith
  obtain ⟨ψ,hψ,hDecay⟩:=nativeBoundedCorner_chart_decay hΛ hJ hr hry hrδ hδ hδπ hB hd hdr
    (L:=L+2) (by linarith) S T left north hfamily hparam hM
  let K:=cornerPackedRect 0 (L+1) 0 (Real.pi/12)
  have hKU:K⊆nativeBoundedCornerOpen (L+2):=by
    intro z hz
    have hLog:=Real.log_pos (show (1:ℝ)<5/4 by norm_num)
    change -Real.log (5/4)<z 0 ∧ z 0<L+2 ∧ -(Real.pi/6)<z 1 ∧ z 1<Real.pi/6
    exact ⟨by linarith [hz.1.1],by linarith [hz.1.2],by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩
  obtain ⟨hSig,_,hQ⟩:=hDecay K (cornerPackedRect_compact _ _ _ _) hKU
  let S' := S∘ψ
  let T' : ∀n,GlobalTwist (S' n):=fun n=>T (ψ n)
  let t':=t∘ψ
  let M:=nativeCornerSequenceNormalization S' T' r0 δ B d
  have hM':Tendsto M atTop atTop:=hM.comp hψ.tendsto_atTop
  obtain ⟨hNearF,hNearH⟩:=nativeBoundedCorner_near_window_mass_zero S' T' left north hr
    (fun n=>(hparam (ψ n)).1) hry hrδ0 hB (fun n=>(hparam (ψ n)).2) t' (fun n=>ht (ψ n)) hSig hQ
  obtain ⟨C,hC,HF⟩:=fixedSpin_boundedCorner_far_mass_bound (A:=A) hΛ hJ hr hry hrδ0 hδ hδπ hB hd hL
  let F:=fun n p=>Real.sqrt (conformalDot 1 (logCornerSigma (S' n) left north r0)
    (logCornerSigma (S' n) left north r0) p)
  let H:=fun n p=>-conformalLaplacian 1 (logCornerW (S' n) (T' n) left north r0 (axisSquareEta B)) p
  let G:=fun n p=>-conformalLaplacian 1 (logCornerw (S' n) (T' n) left north r0) p
  let I:=fun n=>Icc (t' n) (t' n+1)×ˢ Icc 0 (Real.pi/12)
  let JF:=fun n=>Icc (t' n) (t' n+1)×ˢ Icc (Real.pi/12) (Real.pi/2)
  let JH:=fun n=>Icc (t' n) (t' n+1)×ˢ Icc (Real.pi/12) (Real.pi/3)
  have hMpos(n:ℕ):0<M n:=(show (0:ℝ)<1 by norm_num).trans_le (nativePolarNormalization_pos (S' n) (T' n) r0 δ B d)
  have hbound(n:ℕ):nativePolarWindowEnergy (S' n) (T' n) r0 δ B (.corner left north (t' n))≤
      (∫p in I n,F n p)+(∫p in I n,H n p)+C:=by
    let P:=Icc (t' n) (t' n+1)×ˢ Icc 0 (Real.pi/2)
    let Q:=Icc (t' n) (t' n+1)×ˢ Icc 0 (Real.pi/3)
    let R:=Icc (t' n) (t' n+1)×ˢ Icc (Real.pi/6) (Real.pi/2)
    have hP:P=I n∪JF n:=by
      change _=(Icc (t' n) (t' n+1)×ˢ Icc 0 (Real.pi/12))∪_
      dsimp only [P,JF]
      rw [←Set.prod_union,Icc_union_Icc_eq_Icc (by positivity : (0:ℝ)≤Real.pi/12) (by linarith [Real.pi_pos])]
    have hQ:Q=I n∪JH n:=by
      change _=(Icc (t' n) (t' n+1)×ˢ Icc 0 (Real.pi/12))∪_
      dsimp only [Q,JH]
      rw [←Set.prod_union,Icc_union_Icc_eq_Icc (by positivity : (0:ℝ)≤Real.pi/12) (by linarith [Real.pi_pos])]
    obtain ⟨⟨iF,nF,_⟩,⟨iH,nH,_⟩,_⟩:=nativeLogCorner_normalized_window_bounds
      (S' n) (T' n) left north hr (hparam (ψ n)).1 (by linarith [Real.pi_pos]) hrδ0 hδ hδπ hB hd
      (hparam (ψ n)).2 (a:=t' n) (b:=t' n+1) (ht (ψ n)).1 (by linarith)
    have iF0:IntegrableOn (F n) P:=iF
    have iH0:IntegrableOn (H n) Q:=iH
    have nF0:0≤ᵐ[volume.restrict P] F n:=nF
    have nH0:0≤ᵐ[volume.restrict Q] H n:=nH
    have iFI:IntegrableOn (F n) (I n):=iF0.mono_set (by rw [hP];exact subset_union_left)
    have iFJ:IntegrableOn (F n) (JF n):=iF0.mono_set (by rw [hP];exact subset_union_right)
    have iHI:IntegrableOn (H n) (I n):=iH0.mono_set (by rw [hQ];exact subset_union_left)
    have iHJ:IntegrableOn (H n) (JH n):=iH0.mono_set (by rw [hQ];exact subset_union_right)
    have nFI:0≤ᵐ[volume.restrict (I n)] F n:=ae_restrict_of_ae_restrict_of_subset (by rw [hP];exact subset_union_left) nF0
    have nFJ:0≤ᵐ[volume.restrict (JF n)] F n:=ae_restrict_of_ae_restrict_of_subset (by rw [hP];exact subset_union_right) nF0
    have nHI:0≤ᵐ[volume.restrict (I n)] H n:=ae_restrict_of_ae_restrict_of_subset (by rw [hQ];exact subset_union_left) nH0
    have nHJ:0≤ᵐ[volume.restrict (JH n)] H n:=ae_restrict_of_ae_restrict_of_subset (by rw [hQ];exact subset_union_right) nH0
    obtain ⟨_,_,hF⟩:=mass_union (measurableSet_Icc.prod measurableSet_Icc) (measurableSet_Icc.prod measurableSet_Icc)
      iFI iFJ nFI nFJ
    obtain ⟨_,_,hH⟩:=mass_union (measurableSet_Icc.prod measurableSet_Icc) (measurableSet_Icc.prod measurableSet_Icc)
      iHI iHJ nHI nHJ
    obtain ⟨_,_,_,_,_,_,hFar⟩:=HF (S' n) (T' n) (hfamily (ψ n)).1 (hfamily (ψ n)).2.1
      (hfamily (ψ n)).2.2.1 (hfamily (ψ n)).2.2.2 (hparam (ψ n)).1
      left north (hparam (ψ n)).2 (t' n) (ht (ψ n))
    change (∫p in JF n,F n p)+(∫p in JH n,H n p)+(∫p in R,G n p)≤C at hFar
    change (∫p in P,F n p)+(∫p in Q,H n p)+(∫p in R,G n p)≤_
    rw [hP,hQ]
    linarith
  have hCL:Tendsto (fun n=>C/M n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_const_nhds (x:=C)).mul
      (tendsto_inv_atTop_zero.comp hM')
  have hUpper:Tendsto (fun n=>(∫p in I n,F n p)/M n+(∫p in I n,H n p)/M n+C/M n) atTop (𝓝 0):=by
    simpa only [add_zero] using (hNearF.add hNearH).add hCL
  have hPoint(n:ℕ):(1/4:ℝ)≤(∫p in I n,F n p)/M n+(∫p in I n,H n p)/M n+C/M n:=by
    have hE':M n/4<nativePolarWindowEnergy (S' n) (T' n) r0 δ B (.corner left north (t' n)):=hE (ψ n)
    have h:=div_le_div_of_nonneg_right ((le_of_lt hE').trans (hbound n)) (hMpos n).le
    rw [add_div,add_div] at h
    have e:M n/4/M n=1/4:=by field_simp [ne_of_gt (hMpos n)]
    rw [e] at h
    exact h
  have hFalse:(1/4:ℝ)≤0:=le_of_tendsto_of_tendsto tendsto_const_nhds hUpper (Eventually.of_forall hPoint)
  norm_num at hFalse

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
