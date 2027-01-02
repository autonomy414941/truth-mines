/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerProductTraceBridge
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingCompactSmoothSign
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingBandMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingTraceGeometry

/-! # The actual two constant traces of an escaping corner scalar limit

Use the same common-gradient subsequence and the same scalar centering
on both edges. On a fixed nested rectangle the genuine normalized
potentials have smooth representatives of their actual compact germs.
The established measure trace estimate and squared gradient defect
then identify each centered scalar trace in strong L1. The nested
interval theorem gives one constant per entire edge.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem centeredSigma_actual_gradient (sigma : E₂→ℝ) (z : E₂) :
    planarGradient (cornerCenteredSigma sigma) z=planarGradient sigma z := by
  ext i
  change partialDeriv i (fun z=>sigma z-cornerSigmaReference sigma) z=partialDeriv i sigma z
  unfold partialDeriv
  rw [fderiv_sub_const]

private theorem gradient_congr_germ {f g : E₂→ℝ} {z : E₂} (h : f=ᶠ[𝓝 z] g) :
    planarGradient f z=planarGradient g z := by
  ext i
  change partialDeriv i f z=partialDeriv i g z
  unfold partialDeriv
  rw [h.fderiv_eq]

private theorem cornerTraceChart_edge (upper : Bool) (x : ℝ) :
    cornerProductChart (if upper then Real.pi/4 else 0) (x,if upper then Real.pi/4 else 0)=
      microscopicEuclidean (x,cornerNormalOffset upper) := by
  let l := if upper then Real.pi/4 else 0
  have H := cornerProductChart_coords l (x,l)
  have hl : l+l=cornerNormalOffset upper := by
    cases upper
    · simp [l,cornerNormalOffset]
    · simp only [l,cornerNormalOffset,ite_true]
      ring
  change cornerProductChart l (x,l)=_
  rw [←hl]
  ext i
  fin_cases i
  · change (cornerProductChart l (x,l)) 0=x
    exact H.1
  · change (cornerProductChart l (x,l)) 1=l+l
    exact H.2

private theorem nativeCornerEscaping_one_trace_constant
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north upper:Bool)
    {r0 δ B d:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hd:0<d)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hM:Tendsto (nativeCornerSequenceNormalization S T r0 δ B d) atTop atTop)
    (A:NativeCornerStripDiskCover (-(5*Real.pi/12)) (5*Real.pi/12))
    (H:NativeCornerStripDiskCover (Real.pi/12) (11*Real.pi/12))
    (ψ:ℕ→ℕ)(hψ:StrictMono ψ)(g:E₂→E₂)
    (hA:∀j,CommonGradientDiskLimit (nativeCornerNormalizedAxisFamily S T left north r0 δ B d t)
      (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t) ψ g (A.center j) (A.radius j))
    (hH:∀j,CommonGradientDiskLimit (nativeCornerNormalizedHorizonFamily S T left north r0 δ B d t)
      (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t) ψ g (H.center j) (H.radius j))
    (v:E₂→ℝ)
    (hv:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip cornerExpandedLower (2*Real.pi/3)→
      IntegrableOn v K ∧ Tendsto (fun n=>∫z in K,
        |cornerCenteredSigma (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t (ψ n)) z-v z|)
        atTop (𝓝 0)) :
    ∃C:ℝ,∀a b:ℝ,Tendsto (fun n=>∫s in Icc a b,
      |cornerCenteredSigma (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t (ψ n))
        (microscopicEuclidean (s,cornerNormalOffset upper))-C|) atTop (𝓝 0) := by
  let M := nativeCornerSequenceNormalization S T r0 δ B d
  let sigma := nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t
  let q (n:ℕ) := cornerNormalizedPull (M n) (t n) (cornerRetainedOrbitW (S n) (T n) left north upper r0 B)
  let u (n:ℕ) := cornerCenteredSigma (sigma (ψ n))
  let l := if upper then Real.pi/4 else 0
  let ell := Real.pi/4
  let e := l
  let F := cornerProductChart l
  let f (n:ℕ) (s:ℝ) := u n (microscopicEuclidean (s,cornerNormalOffset upper))
  have hsigma (n:ℕ) : ContDiff ℝ ∞ (sigma n) :=
    nativeCornerNormalizedSigmaFamily_smooth S T left north hr δ B d t n
  have hu (n:ℕ) : ContDiff ℝ ∞ (u n) := cornerCenteredSigma_smooth (hsigma (ψ n))
  have hf (n:ℕ) : Continuous (f n) :=
    (hu n).continuous.comp (microscopicEuclidean_smooth.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hell : 0<ell := by dsimp [ell]; positivity
  have he : e∈Icc 0 ell := by
    cases upper
    · exact ⟨le_rfl,hell.le⟩
    · exact ⟨hell.le,le_rfl⟩
  have hE (s:ℝ) : F (s,e)=microscopicEuclidean (s,cornerNormalOffset upper) :=
    cornerTraceChart_edge upper s
  obtain ⟨hlocalA,hlocalH⟩ :=
    nativeCornerEscaping_local_disk_inputs S T left north hr hry hrδ hδ hδπ hB hd hparam t ht hM A H
  have hNested (k:ℕ) : ∃C:ℝ,Tendsto (fun n=>∫s in Icc (-(k:ℝ)-1) ((k:ℝ)+1),|f n s-C|)
      atTop (𝓝 0) := by
    let a := -(k:ℝ)-1
    let b := (k:ℝ)+1
    let K := cornerPackedRect a b l (l+ell)
    have hab : a<b := by dsimp [a,b]; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hK : IsCompact K := cornerPackedRect_compact a b l (l+ell)
    have hKD : K⊆if upper then nativeCornerStrip (Real.pi/12) (11*Real.pi/12)
        else nativeCornerStrip (-(5*Real.pi/12)) (5*Real.pi/12) := by
      intro z hz
      have h0z : l≤z 1 := hz.2.1
      have h1z : z 1≤l+ell := hz.2.2
      cases upper
      · change -(5*Real.pi/12)<z 1 ∧ z 1<5*Real.pi/12
        simp [l,ell] at h0z h1z
        constructor <;> linarith [Real.pi_pos]
      · change Real.pi/12<z 1 ∧ z 1<11*Real.pi/12
        simp [l,ell] at h0z h1z
        constructor <;> linarith [Real.pi_pos]
    have hKU : K⊆nativeCornerStrip cornerExpandedLower (2*Real.pi/3) := by
      intro z hz
      have h0z : l≤z 1 := hz.2.1
      have h1z : z 1≤l+ell := hz.2.2
      change -(Real.pi/6)<z 1 ∧ z 1<2*Real.pi/3
      cases upper <;> simp [l,ell] at h0z h1z <;> constructor <;> linarith [Real.pi_pos]
    obtain ⟨hvI,hV⟩ := hv K hK hKU
    have hG : (∀ᶠ n in atTop,IntegrableOn (fun z=>‖planarGradient (u n) z-g z‖) K) ∧
        Tendsto (fun n=>∫z in K,‖planarGradient (u n) z-g z‖) atTop (𝓝 0) := by
      simp only [u,centeredSigma_actual_gradient]
      cases upper
      · exact cornerCommonGradient_compact A _ sigma ψ g hA hK hKD
      · exact cornerCommonGradient_compact H _ sigma ψ g hH hK hKD
    obtain ⟨Q,hQ,hQE⟩ := nativeCornerEscaping_compact_globalSmoothExtension S T left north upper
      hr hry hrδ hδ hδπ hB hd hparam t ht hK hKD
    have hQEv : ∀ᶠ n in atTop,∀z∈K,Q (ψ n)=ᶠ[𝓝 z] q (ψ n) :=
      hψ.tendsto_atTop.eventually hQE
    have hD : Tendsto (fun n=>∫z in K,‖planarGradient (q n) z-planarGradient (sigma n) z‖^2)
        atTop (𝓝 0) := by
      cases upper
      · exact (cornerLocalDiskInputs_compact_defect A _ sigma hlocalA hK hKD).2.2
      · exact (cornerLocalDiskInputs_compact_defect H _ sigma hlocalH hK hKD).2.2
    have hD' : Tendsto (fun n=>∫z in K,‖planarGradient (Q (ψ n)) z-planarGradient (u n) z‖^2)
        atTop (𝓝 0) := by
      apply (hD.comp hψ.tendsto_atTop).congr'
      filter_upwards [hQEv] with n hn
      change (∫z in K,‖planarGradient (q (ψ n)) z-planarGradient (sigma (ψ n)) z‖^2)=_
      apply setIntegral_congr_fun hK.measurableSet
      intro z hz
      change ‖planarGradient (q (ψ n)) z-planarGradient (sigma (ψ n)) z‖^2 =
        ‖planarGradient (Q (ψ n)) z-planarGradient (u n) z‖^2
      rw [gradient_congr_germ (hn z hz),show planarGradient (u n) z=planarGradient (sigma (ψ n)) z from
        centeredSigma_actual_gradient _ _]
    let c (n:ℕ) := nativeCornerRetainedReference (S (ψ n)) (T (ψ n)) left north r0 (t (ψ n))/M (ψ n)
    have hT := (nativeCornerEscaping_actual_trace_inMeasure S T left north upper hr hry hrδ hδ hδπ
      hB hd hparam t ht hM A H hab.le).comp hψ.tendsto_atTop
    have hEq : ∀ᶠ n in atTop,
        (fun s=>cornerRetainedNormalizedTrace (S (ψ n)) (T (ψ n)) left north upper r0 (t (ψ n)) (M (ψ n)) s)
        =ᵐ[volume.restrict (Icc a b)] (fun s=>Q (ψ n) (F (s,e))-c n) := by
      filter_upwards [hQEv,tendsto_atTop.1 (ht.comp hψ.tendsto_atTop) (-a)] with n hn ht'
      apply (ae_restrict_iff' measurableSet_Icc).2
      filter_upwards with s hs
      have hp : F (s,e)∈K := by
        change (s,e)∈cornerProductChart l ⁻¹' cornerPackedRect a b l (l+ell)
        rw [cornerProductChart_preimage_rect]
        exact ⟨hs,he⟩
      have hrx : r0<(S (ψ n)).μ*Real.pi :=
        (hparam (ψ n)).1.trans_lt (half_lt_self (mul_pos (S (ψ n)).μ_pos Real.pi_pos))
      have hry' : r0<Real.pi := by linarith [Real.pi_pos]
      have ht'' : 0≤t (ψ n)+s := by
        change -a≤t (ψ n) at ht'
        linarith [hs.1]
      change cornerRetainedNormalizedTrace (S (ψ n)) (T (ψ n)) left north upper r0
        (t (ψ n)) (M (ψ n)) s=Q (ψ n) (F (s,e))-c n
      rw [nativeCornerRetainedNormalizedTrace_eq_pull (S (ψ n)) (T (ψ n)) left north upper (B:=B) hr hrx hry' ht'',
        ←hE s,(hn _ hp).eq_of_nhds]
    have htrace : TendstoInMeasure (volume.restrict (Icc a b))
        (fun n s=>Q (ψ n) (F (s,e))-c n) atTop (fun _=>0) :=
      hT.congr' hEq EventuallyEq.rfl
    obtain ⟨C,hC⟩ := cornerProduct_trace_constant_of_local_limits u (fun n=>Q (ψ n)) v g
      hu (fun n=>hQ (ψ n)) hab hell he c hvI hV hG.1 hG.2 hD' htrace
    refine ⟨C,?_⟩
    have E (n:ℕ) : (∫s in Icc a b,|u n (F (s,e))-C|)=∫s in Icc a b,|f n s-C|:=by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s _
      change |u n (F (s,e))-C|=|f n s-C|
      rw [hE s]
    change Tendsto (fun n=>∫s in Icc a b,|u n (F (s,e))-C|) atTop (𝓝 0) at hC
    simp_rw [E] at hC
    exact hC
  exact NativeStrip.trace_common_constant_of_exhaustion f hf hNested

/-- The actual centered scalar along the same selected subsequence has
one strong constant trace on each whole angular edge. This uses the
already verified actual local moments and conditional measure trace,
not any assertion that the entire strip limit is constant. -/
theorem nativeCornerEscaping_trace_constants
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:Bool)
    {r0 δ B d:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hd:0<d)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hM:Tendsto (nativeCornerSequenceNormalization S T r0 δ B d) atTop atTop)
    (A:NativeCornerStripDiskCover (-(5*Real.pi/12)) (5*Real.pi/12))
    (H:NativeCornerStripDiskCover (Real.pi/12) (11*Real.pi/12))
    (ψ:ℕ→ℕ)(hψ:StrictMono ψ)(g:E₂→E₂)
    (hA:∀j,CommonGradientDiskLimit (nativeCornerNormalizedAxisFamily S T left north r0 δ B d t)
      (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t) ψ g (A.center j) (A.radius j))
    (hH:∀j,CommonGradientDiskLimit (nativeCornerNormalizedHorizonFamily S T left north r0 δ B d t)
      (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t) ψ g (H.center j) (H.radius j))
    (v:E₂→ℝ)
    (hv:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip cornerExpandedLower (2*Real.pi/3)→
      IntegrableOn v K ∧ Tendsto (fun n=>∫z in K,
        |cornerCenteredSigma (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t (ψ n)) z-v z|)
        atTop (𝓝 0)) :
    let sigma := nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t
    ∃C₀ C₁:ℝ,∀a b:ℝ,
      Tendsto (fun n=>∫s in Icc a b,
        |cornerCenteredSigma (sigma (ψ n)) (microscopicEuclidean (s,0))-C₀|) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫s in Icc a b,
        |cornerCenteredSigma (sigma (ψ n)) (microscopicEuclidean (s,Real.pi/2))-C₁|) atTop (𝓝 0) := by
  obtain ⟨C₀,hC₀⟩ := nativeCornerEscaping_one_trace_constant S T left north false
    hr hry hrδ hδ hδπ hB hd hparam t ht hM A H ψ hψ g hA hH v hv
  obtain ⟨C₁,hC₁⟩ := nativeCornerEscaping_one_trace_constant S T left north true
    hr hry hrδ hδ hδπ hB hd hparam t ht hM A H ψ hψ g hA hH v hv
  exact ⟨C₀,C₁,fun a b=>⟨hC₀ a b,hC₁ a b⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
