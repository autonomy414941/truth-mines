/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0NormalizedDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPotentialDensityMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicLapse
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingTraceGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskEvenStripGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerFields
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import Mathlib.Tactic

/-! # Actual signed density equation and vanishing source

The full reflected native area equation gives the true equation
for the normalized corner density on the signed chart. The source
moments tend to zero throughout fixed expanded windows in the
vanishing first-moment regime, including both angular edges.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function Metric
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The density equation is a genuine signed identity everywhere,
including the reflected edges. No positivity or log-density
differentiation is needed here. -/
theorem logCornerR_equation_all (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(z:OrbitPlane):
    -conformalLaplacian 1 (logCornerR S T left north r0) z=
      logCornerQ S left north r0 z*logCornerR S T left north r0 z:=by
  let m:=logCornerMap S.μ left north r0
  let A:=actualTargetBackground S T
  let R:=logCornerR S T left north r0
  let Q:=logCornerQ S left north r0
  let κ:=logCornerKappa S left
  have rs:ContDiff ℝ ∞ A.ρ:=(nativeRegularFields S T).rho_smooth
  have hEq:laplacian S.μ A.ρ (m z)+2*targetPotential A (m z)*A.ρ (m z)=0:=
    actualTargetRho_equation_all S T (m z)
  have P:=logCornerPull_laplacian S.μ r0 left north (f:=A.ρ) (z:=z) rs.contDiffAt
  rw [flat_lap_eq S.μ rs.contDiffAt] at P
  have E:R=fun w=>κ⁻¹*(A.ρ∘m) w:=by
    funext w
    change A.ρ (m w)/κ=κ⁻¹*A.ρ (m w)
    ring
  change -conformalLaplacian 1 R z=Q z*R z
  rw [E,corner_lap_scale 1 κ⁻¹ (rs.comp (logCornerMap_smooth S.μ left north r0)).contDiffAt,P,
    show Q z=(logCornerRadius r0 z)^2*(2*targetPotential A (m z)) from
      logCornerQ_eq S T left north r0 hr]
  change - (κ⁻¹*((logCornerRadius r0 z)^2*laplacian S.μ A.ρ (m z)))=
    ((logCornerRadius r0 z)^2*(2*targetPotential A (m z)))*(κ⁻¹*A.ρ (m z))
  linear_combination -(κ⁻¹*(logCornerRadius r0 z)^2)*hEq

theorem nativeCornerD0NormalizedDensity_equation_all (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(t:ℝ)(z:E₂):
    let q:=nativeCornerD0NormalizedDensity S T left north r0 t
    let Q:=cornerNormalizedPull 1 t (logCornerQ S left north r0)
    Laplacian.laplacian q z= -Q z*q z:=by
  let R:=logCornerR S T left north r0
  let D:=nativeCornerDensityMoment S T left north r0 t
  change Laplacian.laplacian (cornerNormalizedPull D t R) z=_
  rw [cornerNormalizedPull_laplacian D t (logCornerR_smooth S T left north r0).contDiffAt]
  have H:=logCornerR_equation_all S T left north hr (cornerShiftEquiv t z)
  change conformalLaplacian 1 R (cornerShiftEquiv t z)/D=
    -(logCornerQ S left north r0 (cornerShiftEquiv t z)/1)*(R (cornerShiftEquiv t z)/D)
  rw [div_one]
  linear_combination -(D⁻¹)*H

private theorem cornerPotential_even (S:Space)(left north:Bool)(r0 t:ℝ)(upper:Bool)(z:E₂):
    cornerNormalizedPull 1 t (logCornerQ S left north r0) (angularReflect (cornerNormalOffset upper) z)=
      cornerNormalizedPull 1 t (logCornerQ S left north r0) z:=by
  let e:=cornerNormalOffset upper
  have he:logCornerQ S left north r0∘cornerThetaReflect e=logCornerQ S left north r0:=by
    funext p
    have H:logCornerSigma S left north r0 (cornerThetaReflect e p)=logCornerSigma S left north r0 p:=by
      cases upper
      · exact congrFun (logCornerSigma_reflect_axis S left north r0) p
      · exact congrFun (logCornerSigma_reflect_horizon S left north r0) p
    change 2*S.Λ*Real.exp (2*logCornerSigma S left north r0 (cornerThetaReflect e p))=
      2*S.Λ*Real.exp (2*logCornerSigma S left north r0 p)
    rw [H]
  exact cornerNormalizedPull_even 1 t e _ he z

/-- A continuous nonnegative reflected field on the actual expanded
window has at most three times its principal-strip mass. Both wings
are integrated by the genuine measure-preserving edge reflections. -/
theorem cornerExpandedRect_even_integral_le {L:ℝ}
    (F:E₂→ℝ)(hF:Continuous F)(hF0:∀z,0≤F z)
    (hEven:∀upper z,F (angularReflect (cornerNormalOffset upper) z)=F z):
    let K:=cornerPackedRect (-L) L 0 (Real.pi/2)
    let E:=cornerPackedRect (-L) L (-(Real.pi/2)) Real.pi
    (∫z in E,F z)≤3*(∫z in K,F z):=by
  let K:=cornerPackedRect (-L) L 0 (Real.pi/2)
  let E:=cornerPackedRect (-L) L (-(Real.pi/2)) Real.pi
  let r₀:=angularReflect 0
  let r₁:=angularReflect (Real.pi/2)
  let A:=r₀⁻¹'K
  let B:=r₁⁻¹'K
  have hK:IsCompact K:=cornerPackedRect_compact _ _ _ _
  have hE:IsCompact E:=cornerPackedRect_compact _ _ _ _
  have hiK:IntegrableOn F K:=hF.continuousOn.integrableOn_compact hK
  have hiE:IntegrableOn F E:=hF.continuousOn.integrableOn_compact hE
  have hA:(F∘r₀)=F:=funext (hEven false)
  have hB:(F∘r₁)=F:=funext (hEven true)
  have hiA:IntegrableOn F A:=by
    rw [←hA]
    exact ((angularReflect_preserving 0).integrableOn_comp_preimage r₀.measurableEmbedding).mpr hiK
  have hiB:IntegrableOn F B:=by
    rw [←hB]
    exact ((angularReflect_preserving (Real.pi/2)).integrableOn_comp_preimage r₁.measurableEmbedding).mpr hiK
  have hAI:(∫z in A,F z)=∫z in K,F z:=by
    have H:=(angularReflect_preserving 0).setIntegral_preimage_emb r₀.measurableEmbedding F K
    change (∫z in A,(F∘r₀) z)=_ at H
    rwa [hA] at H
  have hBI:(∫z in B,F z)=∫z in K,F z:=by
    have H:=(angularReflect_preserving (Real.pi/2)).setIntegral_preimage_emb r₁.measurableEmbedding F K
    change (∫z in B,(F∘r₁) z)=_ at H
    rwa [hB] at H
  have hcover:E⊆K∪A∪B:=by
    intro z hz
    by_cases h0:z 1<0
    · apply Or.inl
      apply Or.inr
      change (r₀ z) 0∈Icc (-L) L∧(r₀ z) 1∈Icc 0 (Real.pi/2)
      rw [(angularReflect_coords 0 z).1,(angularReflect_coords 0 z).2]
      exact ⟨hz.1,⟨by linarith,by linarith [hz.2.1]⟩⟩
    · by_cases h1:z 1≤Real.pi/2
      · exact Or.inl (Or.inl ⟨hz.1,⟨le_of_not_gt h0,h1⟩⟩)
      · apply Or.inr
        change (r₁ z) 0∈Icc (-L) L∧(r₁ z) 1∈Icc 0 (Real.pi/2)
        rw [(angularReflect_coords (Real.pi/2) z).1,(angularReflect_coords (Real.pi/2) z).2]
        exact ⟨hz.1,⟨by linarith [hz.2.2],by linarith [lt_of_not_ge h1]⟩⟩
  let g:=fun z=>ENNReal.ofReal (F z)
  have hle:(∫⁻ z in E,g z)≤(∫⁻ z in K,g z)+(∫⁻ z in A,g z)+(∫⁻ z in B,g z):=
    (lintegral_mono_set hcover).trans ((lintegral_union_le g _ _).trans
      (add_le_add_left (lintegral_union_le g _ _) _))
  have h0:∀ᵐ z ∂volume.restrict E,0≤F z:=Eventually.of_forall hF0
  dsimp [g] at hle
  rw [←ofReal_integral_eq_lintegral_ofReal hiE h0,
    ←ofReal_integral_eq_lintegral_ofReal hiK (Eventually.of_forall hF0),
    ←ofReal_integral_eq_lintegral_ofReal hiA (Eventually.of_forall hF0),
    ←ofReal_integral_eq_lintegral_ofReal hiB (Eventually.of_forall hF0),
    hAI,hBI] at hle
  have hFK:0≤∫z in K,F z:=integral_nonneg hF0
  rw [←ENNReal.ofReal_add hFK hFK,←ENNReal.ofReal_add (add_nonneg hFK hFK) hFK] at hle
  have H:∫z in E,F z≤(∫z in K,F z)+(∫z in K,F z)+(∫z in K,F z):=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  linarith

/-- The true normalized area equation has vanishing ordinary L^p
source mass on the entire fixed expanded angular window in the
vanishing density-scale regime. The actual class and D0 limit are
explicit hypotheses, not inferred from compactness. -/
theorem nativeCornerD0NormalizedDensity_signed_source_tendsto_zero
    {Λ r0 δ B d Mmax p L:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hp:0<p)(hL:0≤L)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 0)):
    let E:=cornerPackedRect (-L) L (-(Real.pi/2)) Real.pi
    let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
    (∀n,IntegrableOn (fun z=>|Laplacian.laplacian (q n) z|^p) E)∧
      Tendsto (fun n=>∫z in E,|Laplacian.laplacian (q n) z|^p) atTop (𝓝 0):=by
  intro E q
  let K:=cornerPackedRect (-L) L 0 (Real.pi/2)
  let Q:=fun n=>cornerNormalizedPull 1 (t n) (logCornerQ (S n) left north r0)
  have hE:IsCompact E:=cornerPackedRect_compact _ _ _ _
  have hQ(n:ℕ):ContDiff ℝ ∞ (Q n):=by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact cornerNormalizedPull_smoothAt _ _ (logCornerQ_reflected_smooth _ _ _ hr).contDiffAt
  have hq(n:ℕ):ContDiff ℝ ∞ (q n):=nativeCornerD0NormalizedDensity_smooth _ _ _ _ _ _
  have hQcont(n:ℕ):Continuous (fun z=>|Q n z|^p):=
    (hQ n).continuous.abs.rpow_const (fun _=>Or.inr hp.le)
  have hI(n:ℕ):IntegrableOn (fun z=>|Laplacian.laplacian (q n) z|^p) E:=by
    have H:Continuous (fun z=>Laplacian.laplacian (q n) z):=by
      rw [show Laplacian.laplacian (q n)=fun z=>-Q n z*q n z from
        funext (nativeCornerD0NormalizedDensity_equation_all _ _ _ _ hr (t n))]
      exact (hQ n).continuous.neg.mul (hq n).continuous
    exact (H.abs.rpow_const (fun _=>Or.inr hp.le)).continuousOn.integrableOn_compact hE
  obtain ⟨_,hQlim⟩:=nativeCorner_window_potential_moment_tendsto_zero
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hp hL left north S T t ht hclass hD
  have hQext:Tendsto (fun n=>∫z in E,|Q n z|^p) atTop (𝓝 0):=by
    have H(n:ℕ):(∫z in E,|Q n z|^p)≤3*(∫z in K,|Q n z|^p):=
      cornerExpandedRect_even_integral_le (fun z=>|Q n z|^p) (hQcont n)
        (fun _=>Real.rpow_nonneg (abs_nonneg _) _)
        (fun upper z=>by change |cornerNormalizedPull 1 (t n) (logCornerQ (S n) left north r0)
          (angularReflect (cornerNormalOffset upper) z)|^p=|Q n z|^p
        rw [cornerPotential_even (S n) left north r0 (t n) upper z];rfl)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hQlim.const_mul (3:ℝ))
      (Eventually.of_forall fun _=>integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall H)
  obtain ⟨tmin,_,c,hc,C,hC,H⟩:=nativeCornerD0NormalizedDensity_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hL left north
  have hb:∀ᶠ n in atTop,∀z∈E,|q n z|≤C:=by
    filter_upwards [ht.eventually_ge_atTop tmin,hclass] with n hn hc'
    have HH:=(H (S n) (T n) (t n) hn hc'.1 hc'.2.1 hc'.2.2.1 hc'.2.2.2).2
    have hlocal(s θ:ℝ)(hs:s∈Icc (-L) L)(hθ:θ∈Icc 0 (Real.pi/2)):
        |q n (microscopicEuclidean (s,θ))|≤C:=by
      obtain ⟨hlo,hhi,_⟩:=HH s hs θ hθ
      have hsine:0≤Real.sin (2*θ):=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
      rw [abs_of_nonneg ((mul_nonneg hc.le hsine).trans hlo)]
      exact hhi.trans (mul_le_of_le_one_right hC (Real.sin_le_one _))
    intro z hz
    rw [←microscopicEuclidean_leftInv z,euclideanPlane_apply]
    by_cases h0:z 1<0
    · have hθ:-z 1∈Icc 0 (Real.pi/2):=⟨by linarith,by linarith [hz.2.1]⟩
      have E0:=nativeCornerD0NormalizedDensity_odd_axis (S n) (T n) left north r0 (t n) (z 0) (-z 1)
      rw [neg_neg] at E0
      rw [show q n (microscopicEuclidean (z 0,z 1))= -q n (microscopicEuclidean (z 0,-z 1)) from E0,abs_neg]
      exact hlocal _ _ hz.1 hθ
    · by_cases h1:z 1≤Real.pi/2
      · exact hlocal _ _ hz.1 ⟨le_of_not_gt h0,h1⟩
      · have hθ:Real.pi-z 1∈Icc 0 (Real.pi/2):=⟨by linarith [hz.2.2],by linarith⟩
        have E1:=nativeCornerD0NormalizedDensity_odd_horizon (S n) (T n) left north r0 (t n) (z 0) (Real.pi-z 1)
        rw [show Real.pi-(Real.pi-z 1)=z 1 by ring] at E1
        rw [show q n (microscopicEuclidean (z 0,z 1))= -q n (microscopicEuclidean (z 0,Real.pi-z 1)) from E1,abs_neg]
        exact hlocal _ _ hz.1 hθ
  refine ⟨hI,?_⟩
  have hlim:Tendsto (fun n=>C^p*(∫z in E,|Q n z|^p)) atTop (𝓝 0):=by
    simpa using hQext.const_mul (C^p)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _=>integral_nonneg fun _=>Real.rpow_nonneg (abs_nonneg _) _)
  filter_upwards [hb] with n hn
  have hJ:IntegrableOn (fun z=>C^p*|Q n z|^p) E:=((hQcont n).continuousOn.integrableOn_compact hE).const_mul _
  rw [←integral_const_mul]
  apply setIntegral_mono_on (hI n) hJ hE.measurableSet
  intro z hz
  rw [nativeCornerD0NormalizedDensity_equation_all (S n) (T n) left north hr (t n) z,abs_mul,abs_neg,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hn z hz) hp.le)
    (Real.rpow_nonneg (abs_nonneg _) _)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
