/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTurningStaticLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerFiniteEnergyOrbitTransfer
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticAngularEquation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerLegendreWeakProjection
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerLegendreFiniteEnergyZero
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMixedCriticalContradiction
import Mathlib.Tactic

/-! # The actual vanishing turning sequence is impossible

All three normalized fields are extracted from the genuine sequence.
The true axial remainder has finite energy from the regular fields,
and its inhomogeneous angular equation is projected by compact tests.
The positive modes vanish, which imposes the actual angular derivative
on the static limit. The true traceless identity then contradicts the
mixed harmonic density at its interior critical point.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function Metric
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem cornerMixedAmplitude_positive {A B:ℝ}(hA:0<A)(hB:0<B)(s:ℝ):
    0<cornerMixedAmplitude A B s:=by unfold cornerMixedAmplitude;positivity

private theorem cornerMixedAmplitude_drift_bound {A B:ℝ}(hA:0<A)(hB:0<B)(s:ℝ):
    |deriv (cornerMixedAmplitude A B) s / cornerMixedAmplitude A B s|≤2:=by
  rw [(cornerMixedAmplitude_hasDerivAt A B s).deriv,abs_div,abs_of_pos (cornerMixedAmplitude_positive hA hB s)]
  apply (div_le_iff₀ (cornerMixedAmplitude_positive hA hB s)).2
  apply abs_le.mpr
  unfold cornerMixedAmplitudePrime cornerMixedAmplitude
  constructor <;> nlinarith only [mul_nonneg hA.le (Real.exp_pos (2*s)).le,
    mul_nonneg hB.le (Real.exp_pos (-2*s)).le]

/-- Under the original fixed class, the putative vanishing sequence
with logarithmic density derivative of magnitude at most one cannot
exist. No edge smoothness or unproved static-limit premise is used. -/
theorem nativeCornerD0Normalized_turning_sequence_impossible
    {Λ r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ ∧ r0≤(S n).μ*Real.pi/2 ∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 0))
    (hturn:∀ᶠ n in atTop,|deriv (nativeCornerDensityMoment (S n) (T n) left north r0) (t n)|≤
      nativeCornerDensityMoment (S n) (T n) left north r0 (t n)):False:=by
  let U:=nativeCornerStrip 0 (Real.pi/2)
  obtain ⟨ψ,hψ,v,p,σ,hv,hp,hσ,hpos,hlim,hLap,hDrift,htrace,A,hA,B₀,hB₀,hAB,hform,hratio⟩:=
    nativeCornerD0Normalized_turning_static_subsequence hΛ hr hry hrδ hδ hδπ hB hd hMmax
      left north S T t ht hclass hD hturn
  let H:=cornerMixedAmplitude A B₀
  have hHp:∀s,0<H s:=cornerMixedAmplitude_positive (by linarith [hA]) (by linarith [hB₀])
  have hHs:ContDiff ℝ ∞ H:=cornerMixedAmplitude_smooth A B₀
  have hHd:∀s:ℝ,|deriv H s/H s|≤2:=
    cornerMixedAmplitude_drift_bound (by linarith [hA]) (by linarith [hB₀])
  have hsep:∀z∈U,v z=H (z 0)*Real.sin (2*z 1):=by
    intro z hz
    have E:microscopicEuclidean (z 0,z 1)=z:=by rw [←euclideanPlane_apply z,microscopicEuclidean_leftInv]
    have hzθ:z 1∈Icc 0 (Real.pi/2):=⟨hz.1.le,hz.2.le⟩
    simpa only [H,E,cornerMixedAmplitude] using hform (z 0) (z 1) hzθ
  let g:=fun z:E₂=>p z-Real.log (Real.sin (z 1))
  have hgs:ContDiffOn ℝ ∞ g U:=by
    intro z hz
    have hpz:=hp.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hz)
    have hSin:ContDiffAt ℝ ∞ (fun x:E₂=>Real.sin (x 1)) z:=
      Real.contDiff_sin.contDiffAt.comp z ((EuclideanSpace.proj (1:Fin 2)):E₂→L[ℝ]ℝ).contDiff.contDiffAt
    have hSin0:0<Real.sin (z 1):=Real.sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2,Real.pi_pos])
    exact (hpz.sub (hSin.log hSin0.ne')).contDiffWithinAt
  obtain ⟨N,hN,Hmom⟩:=nativeCornerD0Normalized_h_finite_energy_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north (fun n=>S (ψ n)) (fun n=>T (ψ n)) (fun n=>t (ψ n))
    (ht.comp hψ.tendsto_atTop) (hψ.tendsto_atTop.eventually hclass) (A:=A) (B₀:=B₀)
    (by linarith [hA]) (by linarith [hB₀]) (by linarith [hAB]) v p
    (hv.of_le (by simp)) (hp.of_le (by simp)) hsep
    (fun K hK hKU=>by have E:=hlim K hK hKU;exact ⟨E.1,E.2.1,E.2.2.1,E.2.2.2.1⟩)
  obtain ⟨hs,h2,ht2,hθ2,hmom⟩:=cornerPacked_unit_energy_to_orbit g hgs
    (fun s=>⟨g (cornerRegularWindowAnchor s),Hmom s⟩)
  let h:=cornerStaticAngularH p
  have heq:g∘microscopicEuclidean=h:=rfl
  rw [heq] at hs h2 ht2 hθ2 hmom
  have hEq:=cornerStaticAngularH_equation hv hp hHs hHp hsep hDrift
  have hmode:∀j:ℕ,0<j→cornerLegendreMode h j=ᵐ[volume] fun _=>0:=by
    intro j hj
    exact cornerLegendreMode_zero_of_finite_energy j hj H h hHs hHp hHd hs h2 ht2 hθ2 hEq (by positivity : 0≤2*N) hmom
  have ha:=cornerLegendre_angular_derivative_zero_of_ae_modes hs
    (cornerAngularDerivative_intervalIntegrable_ae h hs hθ2) hmode
  have hpθ:∀s θ:ℝ,θ∈Ioo 0 (Real.pi/2)→partialDeriv 1 p (microscopicEuclidean (s,θ))=Real.cos θ/Real.sin θ:=by
    intro s θ hθ
    have H0:=cornerStaticAngularH_theta hp (w:=(s,θ)) ⟨mem_univ _,hθ⟩
    change orbD 1 h (s,θ)=_ at H0
    rw [ha s θ hθ] at H0
    linarith
  exact cornerMixed_static_traceless_impossible (by linarith [hA]) (by linarith [hB₀]) v p σ hv (hp.of_le (by simp))
    (fun s θ hθ=>hform s θ ⟨hθ.1.le,hθ.2.le⟩) hpθ htrace

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
