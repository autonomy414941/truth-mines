/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingBandGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerCompactMoments
import Mathlib.Tactic

/-! # Actual fixed-band moments in the escaping corner case

The compact-subcover estimates and the literal scaling equalities
give the raw source and gradient moments needed by the retained
centre argument. Thus its previously conditional moment input is
now supplied on each fixed interval of the actual escaping corner.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem band_actual_smooth (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    {r0 B a b h t:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    (hh:h<Real.pi/16)(ht:0≤t+a-4*h){z:E₂}(hz:z∈edgeThickBand a b h):
    ContDiffAt ℝ ∞ (cornerRetainedOrbitW S T left north upper r0 B)
      (cornerShiftEquiv t (cornerBandCylinderEquiv upper z)):=by
  have H:z 0∈Icc (a-4*h) (b+4*h)∧z 1∈Icc (-4*h) (4*h):=hz
  rw [cornerShiftEquiv_apply,(cornerBandCylinderEquiv_coords upper z).1,
    (cornerBandCylinderEquiv_coords upper z).2]
  have hT:0≤t+z 0:=by linarith [H.1.1]
  cases upper
  · simp only [cornerRetainedOrbitW,cornerNormalOffset,cornerNormalSign,Bool.false_eq_true,ite_false,one_mul,zero_add]
    exact logCornerW_reflected_smoothAt S T left north hr hrx hry _ hT
      ⟨by linarith [H.2.1,Real.pi_pos],by linarith [H.2.2,Real.pi_pos]⟩
  · simp only [cornerRetainedOrbitW,cornerNormalOffset,cornerNormalSign,ite_true]
    exact logCornerw_reflected_smoothAt S T left north hr hrx hry hT
      ⟨by linarith [H.2.2,Real.pi_pos],by linarith [H.2.1,Real.pi_pos]⟩

private theorem raw_band_moments_from_local
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north upper:Bool)
    {r0 B a b h:ℝ}(hr:0<r0)(hrx:∀n,r0<(S n).μ*Real.pi)(hry:r0<Real.pi)
    (hh:h<Real.pi/16)(M t:ℕ→ℝ)(hM:∀n,0<M n)(ht:Tendsto t atTop atTop)
    {l u:ℝ}(D:NativeCornerStripDiskCover l u)
    (sigma:ℕ→E₂→ℝ)
    (hlocal:∀j,NativeCornerLocalDiskInputs
      (fun n=>cornerNormalizedPull (M n) (t n) (cornerRetainedOrbitW (S n) (T n) left north upper r0 B))
      sigma (D.center j) (D.radius j))
    (hKD:cornerBandCylinderEquiv upper '' edgeThickBand a b h⊆nativeCornerStrip l u):
    ∃A≥0,∃P≥0,∀ᶠ n in atTop,
      let K:=edgeThickBand a b h
      let f:=cornerRetainedBandSource (S n) (T n) left north upper r0 B a b h (t n)
      let g:=cornerRetainedBandGradient (S n) (T n) left north upper r0 B a b h (t n)
      IntegrableOn f K ∧ IntegrableOn g K ∧ IntegrableOn (fun z=>g z^(3/2:ℝ)) K ∧
      (∫z in K,f z)≤A*M n ∧ (∫z in K,g z^(3/2:ℝ))≤P*(M n)^(3/2:ℝ):=by
  let K:=edgeThickBand a b h
  let e:=cornerBandCylinderEquiv upper
  let L:=e '' K
  let q:=fun n=>cornerNormalizedPull (M n) (t n) (cornerRetainedOrbitW (S n) (T n) left north upper r0 B)
  obtain ⟨A,N,P,hA,hN,hP,hMom⟩:=cornerLocalDiskInputs_compact_moments D q sigma hlocal
    (cornerBandCylinderEquiv_image_compact upper a b h) hKD
  have hpre:e ⁻¹' L=K:=e.injective.preimage_image K
  have hK:MeasurableSet K:=measurableSet_edgeThickBand a b h
  have transfer (f:E₂→ℝ)(hi:IntegrableOn f L volume):
      IntegrableOn (f∘e) K volume∧(∫z in K,f (e z))=∫z in L,f z:=by
    rw [←hpre]
    exact ⟨((cornerBandCylinderEquiv_preserving upper).integrableOn_comp_preimage
      e.measurableEmbedding).mpr hi,
      (cornerBandCylinderEquiv_preserving upper).setIntegral_preimage_emb e.measurableEmbedding f L⟩
  refine ⟨A,hA,P,hP,?_⟩
  filter_upwards [hMom,tendsto_atTop.1 ht (4*h-a)] with n hm hn
  obtain ⟨⟨hfI,hfB⟩,⟨hgI,hgB⟩,⟨hpI,hpB⟩⟩:=hm
  let f:=cornerRetainedBandSource (S n) (T n) left north upper r0 B a b h (t n)
  let g:=cornerRetainedBandGradient (S n) (T n) left north upper r0 B a b h (t n)
  let fs:=fun z=>|Laplacian.laplacian (q n) z|
  let gs:=fun z=>‖planarGradient (q n) z‖
  let ps:=fun z=>(gs z)^(3/2:ℝ)
  have eqs(z:E₂)(hz:z∈K):f z=M n*fs (e z)∧g z=M n*gs (e z):=by
    have E:=cornerBand_normalized_raw_moments upper (hM n)
      (cornerRetainedOrbitW (S n) (T n) left north upper r0 B) z
      (band_actual_smooth (S n) (T n) left north upper (t:=t n) (a:=a) (b:=b) (h:=h) hr (hrx n) hry hh (by linarith [hn]) hz)
    unfold f g cornerRetainedBandSource cornerRetainedBandGradient
    rw [indicator_of_mem hz,indicator_of_mem hz]
    exact ⟨by simpa only [cornerRetainedH,cornerRetainedW,abs_neg] using E.1,E.2⟩
  have ep(z:E₂)(hz:z∈K):g z^(3/2:ℝ)=(M n)^(3/2:ℝ)*ps (e z):=by
    rw [(eqs z hz).2,Real.mul_rpow (hM n).le (norm_nonneg _)]
  have ⟨fI,fi⟩:=transfer fs hfI
  have ⟨gI,gi⟩:=transfer gs hgI
  have ⟨pI,pback⟩:=transfer ps hpI
  have ffI:IntegrableOn f K volume:=IntegrableOn.congr_fun (fI.const_mul (M n))
    (fun z hz=>(eqs z hz).1.symm) hK
  have ggI:IntegrableOn g K volume:=IntegrableOn.congr_fun (gI.const_mul (M n))
    (fun z hz=>(eqs z hz).2.symm) hK
  have ppI:IntegrableOn (fun z=>g z^(3/2:ℝ)) K volume:=
    IntegrableOn.congr_fun (pI.const_mul ((M n)^(3/2:ℝ))) (fun z hz=>(ep z hz).symm) hK
  refine ⟨ffI,ggI,ppI,?_,?_⟩
  · calc
      (∫z in K,f z)=∫z in K,M n*fs (e z):=setIntegral_congr_fun hK fun z hz=>(eqs z hz).1
      _=M n*(∫z in L,fs z):=by rw [integral_const_mul,fi]
      _≤A*M n:=by rw [mul_comm A];exact mul_le_mul_of_nonneg_left hfB (hM n).le
  · calc
      (∫z in K,g z^(3/2:ℝ))=∫z in K,(M n)^(3/2:ℝ)*ps (e z):=
        setIntegral_congr_fun hK ep
      _=(M n)^(3/2:ℝ)*(∫z in L,ps z):=by rw [integral_const_mul,pback]
      _≤P*(M n)^(3/2:ℝ):=by rw [mul_comm P];exact mul_le_mul_of_nonneg_left hpB (Real.rpow_nonneg (hM n).le _)

theorem nativeCornerEscaping_actual_trace_inMeasure
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north upper:Bool)
    {r0 δ B d:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hd:0<d)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hM:Tendsto (nativeCornerSequenceNormalization S T r0 δ B d) atTop atTop)
    (A:NativeCornerStripDiskCover (-(5*Real.pi/12)) (5*Real.pi/12))
    (H:NativeCornerStripDiskCover (Real.pi/12) (11*Real.pi/12))
    {a b:ℝ}(hab:a≤b):
    TendstoInMeasure (volume.restrict (Icc a b))
      (fun n=>cornerRetainedNormalizedTrace (S n) (T n) left north upper r0 (t n)
        (nativeCornerSequenceNormalization S T r0 δ B d n)) atTop (fun _=>0):=by
  let M:=nativeCornerSequenceNormalization S T r0 δ B d
  let sigma:=nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t
  let h:=Real.pi/32
  have hM1(n:ℕ):1≤M n:=nativeCornerSequenceNormalization_ge_one S T r0 δ B d n
  have hMp(n:ℕ):0<M n:=by linarith [hM1 n]
  have hrx(n:ℕ):r0<(S n).μ*Real.pi:=by nlinarith [(hparam n).1,mul_pos (S n).μ_pos Real.pi_pos]
  have hry':r0<Real.pi:=by linarith [Real.pi_pos]
  have hh:0<h:=by dsimp [h];positivity
  have hsmall:h<Real.pi/16:=by dsimp [h];linarith [Real.pi_pos]
  have hb(n:ℕ):∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist (S n) (T n) north p|≤B:=by
    intro p hp
    apply (hparam n).2 north p
    cases north
    · change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-r0) Real.pi at hp
      change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-δ) Real.pi
      exact ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
    · change p∈Icc 0 Real.pi×ˢ Icc 0 r0 at hp
      change p∈Icc 0 Real.pi×ˢ Icc 0 δ
      exact ⟨hp.1,hp.2.1,hp.2.2.trans hrδ⟩
  obtain ⟨hA,hH⟩:=nativeCornerEscaping_local_disk_inputs S T left north hr hry hrδ hδ hδπ hB hd hparam t ht hM A H
  have hMoms:∃C≥0,∃P≥0,∀ᶠ n in atTop,
      let K:=edgeThickBand a b h
      let f:=cornerRetainedBandSource (S n) (T n) left north upper r0 B a b h (t n)
      let g:=cornerRetainedBandGradient (S n) (T n) left north upper r0 B a b h (t n)
      IntegrableOn f K ∧ IntegrableOn g K ∧ IntegrableOn (fun z=>g z^(3/2:ℝ)) K ∧
      (∫z in K,f z)≤C*M n ∧ (∫z in K,g z^(3/2:ℝ))≤P*(M n)^(3/2:ℝ):=by
    cases upper
    · exact raw_band_moments_from_local S T left north false hr hrx hry' hsmall M t hMp ht A sigma hA
        (cornerBandCylinderEquiv_image_subset false hsmall)
    · exact raw_band_moments_from_local S T left north true hr hrx hry' hsmall M t hMp ht H sigma hH
        (cornerBandCylinderEquiv_image_subset true hsmall)
  obtain ⟨C,hC,P,hP,hMom⟩:=hMoms
  exact actualCorner_band_moments_trace_tendstoInMeasure S T left north upper hr hrx hry'
    hB hC hP hab hb hh hsmall t M ht hM1 hM hMom

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
