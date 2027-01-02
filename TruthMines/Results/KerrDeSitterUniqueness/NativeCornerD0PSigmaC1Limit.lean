/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedSigmaInteriorHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerShiftedVirasoro
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerHolderC1StripExhaustion
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonHolder
import Mathlib.Tactic

/-! # Joint actual D0-normalized axial and conformal C¹ compactness

The true first density moment is uniformly comparable to the
reference exponential. Its logarithmic gauge differs from the
matched gauge by a bounded constant and changes no derivative.
Two applications of the actual strip exhaustion, the second on the
first subsequence, give a common subsequence for the original fields.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem nativeCorner_logD0_reference_bound {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool):
    ∃tmin≥2,∃K≥0,∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2  →
      (∀north p,p∈relativeAxisCollar north δ→ |nativeAxisNormalizedTwist S T north p|≤B)  →
      nativePolarNormalization S T r0 δ B d≤Mmax  →
      let D:=nativeCornerDensityMoment S T left north r0 t
      let m:=nativeCornerRetainedReference S T left north r0 t
      0<D∧|m-Real.log D|≤K:=by
  obtain ⟨tmin,htmin,c,hc,C,hC,_,_,H⟩:=nativeCornerDensityMoment_uniform_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  refine ⟨tmin,htmin,|Real.log c|+|Real.log C|,by positivity,?_⟩
  intro S T t ht hS hrx hb hM D m
  have h:=H S T t ht hS hrx hb hM
  have hD:0<D:=(mul_pos hc (Real.exp_pos _)).trans_le h.1
  have hCp:0<C:=by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (Real.exp_pos m).le)) (hD.trans_le h.2.1)
  have hlow:=Real.log_le_log (mul_pos hc (Real.exp_pos m)) h.1
  have hhi:=Real.log_le_log hD h.2.1
  rw [Real.log_mul hc.ne' (Real.exp_ne_zero _),Real.log_exp] at hlow
  rw [Real.log_mul hCp.ne' (Real.exp_ne_zero _),Real.log_exp] at hhi
  refine ⟨hD,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hhi,le_abs_self (Real.log C),abs_nonneg (Real.log c)]
  · linarith only [hlow,neg_abs_le (Real.log c),abs_nonneg (Real.log C)]

private def principalLocalJet (q:ℕ→E₂→ℝ):Prop:=
  ∀c∈nativeCornerStrip 0 (Real.pi/2),∃r>0,∃(M:ℝ)(H:ℝ≥0),0≤M∧
    ∀ᶠ n in atTop,ContDiffOn ℝ ∞ (q n) (ball c (2*r))∧
      (∀z∈closedBall c r,|q n z|≤M∧‖fderiv ℝ (q n) z‖≤M)∧
      HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ (q n)) (closedBall c r)

private theorem principalLocalJet_subseq {q:ℕ→E₂→ℝ}(h:principalLocalJet q)
    {ψ:ℕ→ℕ}(hψ:StrictMono ψ):principalLocalJet (q∘ψ):=by
  intro c hc
  obtain ⟨r,hr,M,H,hM,hH⟩:=h c hc
  exact ⟨r,hr,M,H,hM,hψ.tendsto_atTop.eventually hH⟩

private theorem principalLocalJet_shift {q f:ℕ→E₂→ℝ}{k:ℕ→ℝ}{K:ℝ}
    (hK:0≤K)(hk:∀ᶠn in atTop,|k n|≤K)
    (he:∀n,q n=fun z=>f n z+k n)(hf:principalLocalJet f):principalLocalJet q:=by
  intro c hc
  obtain ⟨r,hr,M,H,hM,hH⟩:=hf c hc
  refine ⟨r,hr,M+K,H,by positivity,?_⟩
  filter_upwards [hk,hH] with n hkn hn
  have hfd:fderiv ℝ (q n)=fderiv ℝ (f n):=by
    funext z
    rw [he,fderiv_add_const]
  refine ⟨?_,?_,?_⟩
  · rw [he];exact hn.1.add contDiffOn_const
  · intro z hz
    rw [hfd,he]
    exact ⟨(abs_add_le _ _).trans (add_le_add (hn.2.1 z hz).1 hkn),
      (hn.2.1 z hz).2.trans (le_add_of_nonneg_right hK)⟩
  · rw [hfd];exact hn.2.2

private theorem uniform_subseq {A:Type*}[MetricSpace A]{f:ℕ→E₂→A}{v:E₂→A}{K:Set E₂}
    (h:TendstoUniformlyOn f v atTop K){ψ:ℕ→ℕ}(hψ:StrictMono ψ):
    TendstoUniformlyOn (f∘ψ) v atTop K:=by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  exact hψ.tendsto_atTop.eventually ((Metric.tendstoUniformlyOn_iff.mp h) ε hε)

private theorem principalLocalJet_holder_limit {q:ℕ→E₂→ℝ}{g:E₂→DiskJet1}
    (hq:principalLocalJet q)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip 0 (Real.pi/2) →
      TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) g atTop K):
    ∀c∈nativeCornerStrip 0 (Real.pi/2),∃r>0,closedBall c r⊆nativeCornerStrip 0 (Real.pi/2)∧
      ∃H:ℝ≥0,HolderOnWith H (1/3:ℝ≥0) g (closedBall c r):=by
  intro c hc
  obtain ⟨r,hr,M,H,hM,hH⟩:=hq c hc
  let ρ:=min r (nativeCornerDiskRadius 0 (Real.pi/2) c)
  have hρ:0<ρ:=lt_min hr (nativeCornerDiskRadius_pos hc)
  have hρr:ρ≤r:=min_le_left _ _
  have hρm:ρ≤nativeCornerDiskRadius 0 (Real.pi/2) c:=min_le_right _ _
  have hb:=nativeCornerDiskRadius_margin hc
  have hsub:closedBall c ρ⊆nativeCornerStrip 0 (Real.pi/2):=by
    intro z hz
    have H0:‖z-c‖≤ρ:=by simpa only [mem_closedBall,dist_eq_norm] using hz
    have H1:=abs_le.mp ((microscopic_coordinate_abs_le (z-c) 1).trans H0)
    simp only [PiLp.sub_apply] at H1
    exact ⟨by linarith [H1.1,hb.1],by linarith [H1.2,hb.2]⟩
  have hU:=hlim _ (isCompact_closedBall _ _) hsub
  refine ⟨ρ,hρ,hsub,H,holderOnWith_of_real_bound ?_⟩
  intro x hx y hy
  exact le_of_tendsto ((hU.tendsto_at hx).dist (hU.tendsto_at hy))
    (hH.mono fun n hn=>hn.2.2.dist_le (closedBall_subset_closedBall hρr hx) (closedBall_subset_closedBall hρr hy))

/-- A genuine common C¹ subsequence of the two original first-moment
normalized scalar fields on the principal strip. This does not require
the density moment to vanish and asserts no limiting field equation. -/
theorem nativeCornerD0Normalized_PSigma_C1_subsequence
    {Λ r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→ |nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax):
    let U:=nativeCornerStrip 0 (Real.pi/2)
    let p:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
    let s:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃(v w:E₂→ℝ)(g j:E₂→DiskJet1),
      ContDiffOn ℝ 1 v U∧ContinuousOn g U∧(∀z∈U,HasFDerivAt v (g z) z)∧
      ContDiffOn ℝ 1 w U∧ContinuousOn j U∧(∀z∈U,HasFDerivAt w (j z) z)∧
      (∀c∈U,∃r>0,closedBall c r⊆U∧∃H:ℝ≥0,HolderOnWith H (1/3:ℝ≥0) g (closedBall c r))∧
      (∀c∈U,∃r>0,closedBall c r⊆U∧∃H:ℝ≥0,HolderOnWith H (1/3:ℝ≥0) j (closedBall c r))∧
      ∀K:Set E₂,IsCompact K→K⊆U →
        TendstoUniformlyOn (fun n=>p (ψ n)) v atTop K∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (p (ψ n))) g atTop K∧
        TendstoUniformlyOn (fun n=>s (ψ n)) w atTop K∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (s (ψ n))) j atTop K:=by
  intro U p s
  let m:=fun n=>nativeCornerRetainedReference (S n) (T n) left north r0 (t n)
  let D:=fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)
  let k:=fun n=>(m n-Real.log (D n))/2
  let raw:=fun (b:Bool) (S:Space)(T:GlobalTwist S)=>
    if b then logCornerSigma S left north r0 else logCornerP S T left north r0
  let f:=fun b n (z:E₂)=>cornerNormalizedPull 1 (t n) (raw b (S n) (T n)) z-m n/2
  have hlocal(b:Bool):principalLocalJet (f b):=by
    intro c hc
    let L:=|c 0|
    let η:=min (c 1/2) ((Real.pi/2-c 1)/2)
    have hη:0<η:=lt_min (by linarith [hc.1]) (by linarith [hc.2])
    have hη':η<Real.pi/4:=lt_of_le_of_lt (min_le_left _ _) (by linarith [hc.2])
    have hL:0≤L:=abs_nonneg _
    have hcR:c∈cornerPackedRect (-L) L η (Real.pi/2-η):=
      ⟨abs_le.mp (le_rfl:|c 0|≤L),by dsimp [η];linarith [min_le_left (c 1/2) ((Real.pi/2-c 1)/2),hc.1],
        by dsimp [η];linarith [min_le_right (c 1/2) ((Real.pi/2-c 1)/2),hc.2]⟩
    have H:∃tmin≥2,∃r>0,∃M≥0,∃H:ℝ≥0,
        ∀(S₀:Space)(T₀:GlobalTwist S₀)(t₀:ℝ),
        tmin≤t₀→ S₀.Λ=Λ→ r0≤S₀.μ*Real.pi/2 →
        (∀north p,p∈relativeAxisCollar north δ→ |nativeAxisNormalizedTwist S₀ T₀ north p|≤B) →
        nativePolarNormalization S₀ T₀ r0 δ B d≤Mmax →
        let zf:=fun z:E₂=>cornerNormalizedPull 1 t₀ (raw b S₀ T₀) z-nativeCornerRetainedReference S₀ T₀ left north r0 t₀/2
        ContDiffOn ℝ ∞ zf (ball c (4*r))∧
        (∀z∈closedBall c r,|zf z|≤M∧‖fderiv ℝ zf z‖≤M)∧
        HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ zf) (closedBall c r):=by
      cases b
      · obtain ⟨tmin,htmin,r,hr,M,hM,H,F⟩:=nativeCorner_matchedP_interior_C1_Holder_uniform
          hΛ hr hry hrδ hδ hδπ hB hd hMmax hL hη hη' left north
        exact ⟨tmin,htmin,r,hr,M,hM,H,fun S₀ T₀ t₀ h1 h2 h3 h4 h5=>F S₀ T₀ t₀ h1 h2 h3 h4 h5 c hcR⟩
      · obtain ⟨tmin,htmin,r,hr,M,hM,H,F⟩:=nativeCorner_matchedSigma_interior_C1_Holder_uniform
          hΛ hr hry hrδ hδ hδπ hB hd hMmax hL hη hη' left north
        exact ⟨tmin,htmin,r,hr,M,hM,H,fun S₀ T₀ t₀ h1 h2 h3 h4 h5=>F S₀ T₀ t₀ h1 h2 h3 h4 h5 c hcR⟩
    obtain ⟨tmin,_,r,hr',M,hM,H,F⟩:=H
    refine ⟨r,hr',M,H,hM,?_⟩
    filter_upwards [ht.eventually_ge_atTop tmin,hclass] with n hn hcl
    have G:=F (S n) (T n) (t n) hn hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2
    exact ⟨G.1.mono (ball_subset_ball (by linarith)),G.2⟩
  obtain ⟨tmin,_,K,hK,F⟩:=nativeCorner_logD0_reference_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  have hk:∀ᶠn in atTop,|k n|≤K/2:=by
    filter_upwards [ht.eventually_ge_atTop tmin,hclass] with n hn hcl
    have G:=F (S n) (T n) (t n) hn hcl.1 hcl.2.1 hcl.2.2.1 hcl.2.2.2
    dsimp [k,m,D]
    rw [abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    exact div_le_div_of_nonneg_right G.2 (by norm_num)
  have hp:principalLocalJet p:=principalLocalJet_shift (by positivity : 0≤K/2) hk
    (fun n=>by funext z;dsimp [p,f,raw,k,m,D,nativeCornerD0NormalizedP,nativeCornerShiftedRawP];ring) (hlocal false)
  have hs:principalLocalJet s:=principalLocalJet_shift (by positivity : 0≤K/2) hk
    (fun n=>by funext z;dsimp [s,f,raw,k,m,D,nativeCornerD0NormalizedSigma];ring) (hlocal true)
  obtain ⟨ψ,hψ,v,g,hv,hvg,hpl⟩:=exists_holder_C1_strip_exhaustion (by positivity:0<Real.pi/2) p hp
  obtain ⟨χ,hχ,w,j,hw,hwj,hsl⟩:=exists_holder_C1_strip_exhaustion (by positivity:0<Real.pi/2)
    (s∘ψ) (principalLocalJet_subseq hs hψ)
  let ρ:=ψ∘χ
  have hρ:StrictMono ρ:=hψ.comp hχ
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hg:ContinuousOn g U:=(hv.continuousOn_fderiv_of_isOpen hU le_rfl).congr (fun z hz=>(hvg z hz).fderiv.symm)
  have hj:ContinuousOn j U:=(hw.continuousOn_fderiv_of_isOpen hU le_rfl).congr (fun z hz=>(hwj z hz).fderiv.symm)
  have hpl':∀K:Set E₂,IsCompact K→K⊆U →
      TendstoUniformlyOn (fun n=>p (ρ n)) v atTop K∧TendstoUniformlyOn (fun n=>fderiv ℝ (p (ρ n))) g atTop K:=by
    intro K hK hKU
    exact ⟨uniform_subseq (hpl K hK hKU).1 hχ,uniform_subseq (hpl K hK hKU).2 hχ⟩
  have hsl':∀K:Set E₂,IsCompact K→K⊆U →
      TendstoUniformlyOn (fun n=>s (ρ n)) w atTop K∧TendstoUniformlyOn (fun n=>fderiv ℝ (s (ρ n))) j atTop K:=hsl
  have hpg:=principalLocalJet_holder_limit (principalLocalJet_subseq hp hρ) (fun K hK hKU=>(hpl' K hK hKU).2)
  have hsj:=principalLocalJet_holder_limit (principalLocalJet_subseq hs hρ) (fun K hK hKU=>(hsl' K hK hKU).2)
  refine ⟨ρ,hρ,v,w,g,j,hv,hg,hvg,hw,hj,hwj,hpg,hsj,?_⟩
  intro K hK hKU
  exact ⟨(hpl' K hK hKU).1,(hpl' K hK hKU).2,(hsl' K hK hKU).1,(hsl' K hK hKU).2⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
