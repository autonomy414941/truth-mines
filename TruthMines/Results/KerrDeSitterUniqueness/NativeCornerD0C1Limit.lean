/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0MixedHarmonicLimit
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonCompactTranslation
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonHolder
import Mathlib.Tactic

/-! # Actual C1 limits in the vanishing-density regime

The normalized density is globally smooth and signed across the
true two angular edges. Its actual expanded-strip fourth source
moment vanishes whenever the original density moment vanishes.
The signed Poisson estimates therefore supply the local compactness
inputs, without assuming convergence of the original densities.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual Hölder inequality on a compact set passes to its
uniform derivative limit. This is the distance-limit step of the
native Poisson Hölder limit, independent of the source of the bound. -/
theorem cornerHolderOnWith_of_eventually_uniform_limit {K:Set E₂}
    {C α:ℝ≥0}{q:ℕ→E₂→DiskJet1}{g:E₂→DiskJet1}
    (hH:∀ᶠ n in atTop,HolderOnWith C α (q n) K)
    (hlim:TendstoUniformlyOn q g atTop K):HolderOnWith C α g K:=by
  apply holderOnWith_of_real_bound
  intro x hx y hy
  exact le_of_tendsto ((hlim.tendsto_at hx).dist (hlim.tendsto_at hy))
    (hH.mono fun n hn=>hn.dist_le hx hy)

/-- Keep one true local derivative Hölder bound on each point of the
open strip, using a strictly interior compact disk. -/
theorem nativeCornerStrip_local_holder_of_uniform_limit {l u:ℝ}
    (q:ℕ→E₂→DiskJet1)(g:E₂→DiskJet1)
    (hH:∀c∈nativeCornerStrip l u,∃r>0,∃C:ℝ≥0,
      ∀ᶠ n in atTop,HolderOnWith C (1/3:ℝ≥0) (q n) (closedBall c r))
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip l u→
      TendstoUniformlyOn q g atTop K):
    ∀c∈nativeCornerStrip l u,∃r>0,closedBall c r⊆nativeCornerStrip l u∧
      ∃C:ℝ≥0,HolderOnWith C (1/3:ℝ≥0) g (closedBall c r):=by
  intro c hc
  obtain ⟨r,hr,C,hC⟩:=hH c hc
  let ρ:=min r (nativeCornerDiskRadius l u c)
  have hρ:0<ρ:=lt_min hr (nativeCornerDiskRadius_pos hc)
  have hmargin:=nativeCornerDiskRadius_margin hc
  have hρr:ρ≤r:=min_le_left _ _
  have hρm:ρ≤nativeCornerDiskRadius l u c:=min_le_right _ _
  have hsub:closedBall c ρ⊆nativeCornerStrip l u:=by
    intro z hz
    have H:‖z-c‖≤ρ:=by simpa only [mem_closedBall,dist_eq_norm] using hz
    have Hθ:=abs_le.mp ((microscopic_coordinate_abs_le (z-c) 1).trans H)
    change -ρ≤z 1-c 1∧z 1-c 1≤ρ at Hθ
    change l<z 1∧z 1<u
    exact ⟨by linarith [Hθ.1,hmargin.1],by linarith [Hθ.2,hmargin.2]⟩
  exact ⟨ρ,hρ,hsub,C,cornerHolderOnWith_of_eventually_uniform_limit
    (hC.mono fun n hn=>hn.mono (closedBall_subset_closedBall hρr))
    (hlim _ (isCompact_closedBall _ _) hsub)⟩

/-- The actual signed window values are bounded by the principal
bounds and the two genuine angular oddness identities. -/
theorem nativeCornerD0Normalized_signed_window_values_uniform
    {Λ r0 δ B d Mmax L:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hL:0≤L)(left north:Bool):
    ∃tmin≥2,∃C≥0,∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀z∈cornerPackedRect (-L) L (-(Real.pi/2)) Real.pi,
        |nativeCornerD0NormalizedDensity S T left north r0 t z|≤C:=by
  obtain ⟨tmin,htmin,c,hc,C,hC,H⟩:=nativeCornerD0NormalizedDensity_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hL left north
  refine ⟨tmin,htmin,C,hC,?_⟩
  intro S T t ht hS hrx hb hM z hz
  let q:=nativeCornerD0NormalizedDensity S T left north r0 t
  have hp(s θ:ℝ)(hs:s∈Icc (-L) L)(hθ:θ∈Icc 0 (Real.pi/2)):
      |q (microscopicEuclidean (s,θ))|≤C:=by
    have Hq:=(H S T t ht hS hrx hb hM).2 s hs θ hθ
    have hsin:0≤Real.sin (2*θ):=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    rw [abs_of_nonneg ((mul_nonneg hc.le hsin).trans Hq.1)]
    exact Hq.2.1.trans (mul_le_of_le_one_right hC (Real.sin_le_one _))
  have hs:z 0∈Icc (-L) L:=hz.1
  have hθ:z 1∈Icc (-(Real.pi/2)) Real.pi:=hz.2
  have he:z=microscopicEuclidean (z 0,z 1):=by
    symm
    exact microscopicEuclidean_leftInv z
  change |q z|≤C
  rw [he]
  rcases le_or_gt (z 1) 0 with hlo|hlo
  · have e:z 1= -(-z 1):=by ring
    conv_lhs=>rw [e]
    rw [show q (microscopicEuclidean (z 0,-(-z 1)))=
      -q (microscopicEuclidean (z 0,-z 1)) from
      nativeCornerD0NormalizedDensity_odd_axis _ _ _ _ _ _ _ _,abs_neg]
    exact hp _ _ hs ⟨by linarith,by linarith [hθ.1]⟩
  · rcases le_or_gt (z 1) (Real.pi/2) with hhi|hhi
    · exact hp _ _ hs ⟨hlo.le,hhi⟩
    · have e:z 1=Real.pi-(Real.pi-z 1):=by ring
      conv_lhs=>rw [e]
      rw [show q (microscopicEuclidean (z 0,Real.pi-(Real.pi-z 1)))=
        -q (microscopicEuclidean (z 0,Real.pi-z 1)) from
        nativeCornerD0NormalizedDensity_odd_horizon _ _ _ _ _ _ _ _,abs_neg]
      exact hp _ _ hs ⟨by linarith [hθ.2],by linarith⟩

/-- Actual local compactness of the signed first-moment-normalized
density sequence in the vanishing-scale regime. The C1 convergence
is obtained, not required as an input. -/
theorem nativeCornerD0Normalized_C1_subsequence_of_vanishing_scale
    {Λ r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 0)):
    let U:=nativeCornerStrip (-(Real.pi/2)) Real.pi
    let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃(v:E₂→ℝ)(g:E₂→DiskJet1),
      ContDiffOn ℝ 1 v U∧ContinuousOn g U∧
      (∀z∈U,HasFDerivAt v (g z) z)∧
      (∀c∈U,∃r>0,closedBall c r⊆U∧∃C:ℝ≥0,HolderOnWith C (1/3:ℝ≥0) g (closedBall c r))∧
      ∀K:Set E₂,IsCompact K→K⊆U→
        TendstoUniformlyOn (fun n=>q (ψ n)) v atTop K∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) g atTop K:=by
  intro U q
  have qs(n:ℕ):ContDiff ℝ ∞ (q n):=nativeCornerD0NormalizedDensity_smooth _ _ _ _ _ _
  have hlocal:∀c∈U,∃r>0,∃(M:ℝ)(C:ℝ≥0),0≤M∧
      ∀ᶠ n in atTop,ContDiffOn ℝ ∞ (q n) (ball c (2*r))∧
        (∀x∈closedBall c r,|q n x|≤M∧‖fderiv ℝ (q n) x‖≤M)∧
        HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ (q n)) (closedBall c r):=by
    intro c hc
    have hcθ:-(Real.pi/2)<c 1∧c 1<Real.pi:=hc
    let r:=min 1 (min (c 1+Real.pi/2) (Real.pi-c 1)/8)
    have hr':0<r:=lt_min (by norm_num) (div_pos (lt_min (by linarith [hcθ.1]) (by linarith [hcθ.2])) (by norm_num))
    have hrlo:8*r≤c 1+Real.pi/2:=by
      have H:r≤min (c 1+Real.pi/2) (Real.pi-c 1)/8:=min_le_right _ _
      linarith [min_le_left (c 1+Real.pi/2) (Real.pi-c 1)]
    have hrhi:8*r≤Real.pi-c 1:=by
      have H:r≤min (c 1+Real.pi/2) (Real.pi-c 1)/8:=min_le_right _ _
      linarith [min_le_right (c 1+Real.pi/2) (Real.pi-c 1)]
    let L:=|c 0|+4*r+1
    have hL:0≤L:=by dsimp [L];positivity
    let E:=cornerPackedRect (-L) L (-(Real.pi/2)) Real.pi
    have hcover:closedBall c (4*r)⊆E:=by
      intro x hx
      have H:‖x-c‖≤4*r:=by simpa only [mem_closedBall,dist_eq_norm] using hx
      have h0:|x 0-c 0|≤4*r:=(microscopic_coordinate_abs_le (x-c) 0).trans H
      have h1:|x 1-c 1|≤4*r:=(microscopic_coordinate_abs_le (x-c) 1).trans H
      have E0:|x 0|≤L:=by
        calc |x 0|=|(x 0-c 0)+c 0|:=by congr 1;ring
          _≤|x 0-c 0|+|c 0|:=abs_add_le _ _
          _≤L:=by dsimp [L];linarith
      exact ⟨abs_le.mp E0,⟨by linarith [(abs_le.mp h1).1],by linarith [(abs_le.mp h1).2]⟩⟩
    have hb:ball c (3*r)⊆E:=(ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hcover
    have hcl:closedBall c (3*r)⊆E:=(closedBall_subset_closedBall (by linarith)).trans hcover
    obtain ⟨tmin,_,M,hM,Hval⟩:=nativeCornerD0Normalized_signed_window_values_uniform
      hΛ hr hry hrδ hδ hδπ hB hd hMmax hL left north
    obtain ⟨hInt,hMom⟩:=nativeCornerD0NormalizedDensity_signed_source_tendsto_zero
      hΛ hr hry hrδ hδ hδπ hB hd hMmax (p:=4) (by norm_num) hL left north S T t ht hclass hD
    have hMom':∀ᶠ n in atTop,(∫z in E,|Δ (q n) z|^(4:ℝ))≤1:=
      ((tendsto_order.1 hMom).2 1 (by norm_num)).mono fun n hn=>hn.le
    obtain ⟨D,hD0,HG⟩:=bounded_poisson_fderiv_inner hr' hM (N:=1) (by norm_num)
    obtain ⟨C,HC⟩:=bounded_poisson_local_derivative_holder hr' hM (N:=1) (by norm_num)
    refine ⟨r,hr',max M D,C,hM.trans (le_max_left _ _),?_⟩
    filter_upwards [ht.eventually_ge_atTop tmin,hclass,hMom'] with n hn hcn hmn
    have Hsup:∀x∈closedBall c (3*r),|q n x|≤M:=fun x hx=>
      Hval (S n) (T n) (t n) hn hcn.1 hcn.2.1 hcn.2.2.1 hcn.2.2.2 x (hcl hx)
    have Hmom:(∫z in ball c (3*r),|Δ (q n) z|^(4:ℝ))≤1:=
      (setIntegral_mono_set (hInt n) (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall hb)).trans hmn
    have hnorm:diskFourthNorm (Δ (q n)) c (3*r)≤1:=by
      unfold diskFourthNorm
      have H:=Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball
        (fun z _=>Real.rpow_nonneg (abs_nonneg _) _)) Hmom (by norm_num:0≤(1/4:ℝ))
      simpa using H
    have hmeas:AEStronglyMeasurable (Δ (q n)) (volume.restrict (ball c (3*r))):=
      (laplacian_continuous (qs n)).aestronglyMeasurable
    have hMem:MemLp (Δ (q n)) 4 (volume.restrict (ball c (3*r))):=by
      apply (integrable_norm_rpow_iff hmeas (by norm_num) (by norm_num)).mp
      simpa only [Real.norm_eq_abs,ENNReal.toReal_ofNat,IntegrableOn] using (hInt n).mono_set hb
    have hnorm':lpNorm (Δ (q n)) 4 (volume.restrict (ball c (3*r)))≤1:=by
      rw [←diskFourthNorm_eq_lpNorm hmeas]
      exact hnorm
    refine ⟨(qs n).contDiffOn,?_ ,HC c (q n) (qs n).contDiffOn Hsup hMem hnorm'⟩
    intro x hx
    exact ⟨(Hsup x (closedBall_subset_closedBall (by linarith) hx)).trans (le_max_left _ _),
      (HG c (q n) (qs n) Hsup hnorm x (closedBall_subset_closedBall (by linarith) hx)).trans (le_max_right _ _)⟩
  obtain ⟨ψ,hψ,v,g,hv,hder,hlim⟩:=exists_holder_C1_strip_exhaustion
    (by linarith [Real.pi_pos]:-(Real.pi/2)<Real.pi) q hlocal
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hg:ContinuousOn g U:=(hv.continuousOn_fderiv_of_isOpen hU le_rfl).congr
    (fun z hz=>(hder z hz).fderiv.symm)
  have hHolder:∀c∈U,∃r>0,closedBall c r⊆U∧∃C:ℝ≥0,HolderOnWith C (1/3:ℝ≥0) g (closedBall c r):=by
    apply nativeCornerStrip_local_holder_of_uniform_limit (fun n=>fderiv ℝ (q (ψ n))) g
    · intro c hc
      obtain ⟨r,hr,M,C,hM,H⟩:=hlocal c hc
      exact ⟨r,hr,C,(hψ.tendsto_atTop.eventually H).mono fun n hn=>hn.2.2⟩
    · exact fun K hK hKU=>(hlim K hK hKU).2
  exact ⟨ψ,hψ,v,g,hv,hg,hder,hHolder,hlim⟩

/-- Actual turning sequences with vanishing density have a smooth
mixed harmonic density after a true C1 subsequence. The existence of
a turning sequence itself is not asserted. -/
theorem nativeCornerD0Normalized_mixed_subsequence_of_turning
    {Λ r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 0))
    (hturn:∀ᶠ n in atTop,|deriv (nativeCornerDensityMoment (S n) (T n) left north r0) (t n)|≤
      nativeCornerDensityMoment (S n) (T n) left north r0 (t n)):
    let U:=nativeCornerStrip (-(Real.pi/2)) Real.pi
    let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃(v:E₂→ℝ)(g:E₂→DiskJet1),
      ContDiffOn ℝ 1 v U∧ContinuousOn g U∧(∀z∈U,HasFDerivAt v (g z) z)∧
      (∀c∈U,∃r>0,closedBall c r⊆U∧∃C:ℝ≥0,HolderOnWith C (1/3:ℝ≥0) g (closedBall c r))∧
      (∀K:Set E₂,IsCompact K→K⊆U→
        TendstoUniformlyOn (fun n=>q (ψ n)) v atTop K∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (q (ψ n))) g atTop K)∧
      ∃A≥(1/4:ℝ),∃B₀≥(1/4:ℝ),A+B₀=1∧
        (∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
          v (microscopicEuclidean (s,θ))=(A*Real.exp (2*s)+B₀*Real.exp (-2*s))*Real.sin (2*θ))∧
        Tendsto (fun n=>deriv (nativeCornerDensityMoment (S (ψ n)) (T (ψ n)) left north r0) (t (ψ n))/
          nativeCornerDensityMoment (S (ψ n)) (T (ψ n)) left north r0 (t (ψ n))) atTop (𝓝 (2*(A-B₀))):=by
  intro U q
  obtain ⟨ψ,hψ,v,g,hv,hg,hder,hHolder,hlim⟩:=nativeCornerD0Normalized_C1_subsequence_of_vanishing_scale
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north S T t ht hclass hD
  have H:=nativeCornerD0Normalized_limit_mixed_harmonic hΛ hr hry hrδ hδ hδπ hB hd hMmax
    left north (fun n=>S (ψ n)) (fun n=>T (ψ n)) (fun n=>t (ψ n))
    (ht.comp hψ.tendsto_atTop) (hψ.tendsto_atTop.eventually hclass)
    (hD.comp hψ.tendsto_atTop) (hψ.tendsto_atTop.eventually hturn)
    v g hv.continuousOn hg hder hlim
  exact ⟨ψ,hψ,v,g,hv,hg,hder,hHolder,hlim,H⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
