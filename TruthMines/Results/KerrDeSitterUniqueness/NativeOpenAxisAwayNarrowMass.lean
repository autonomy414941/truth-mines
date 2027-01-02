/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisOpenAxisSourceBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisSigmaFirstJet
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalizedWindows
import Mathlib.Tactic

/-! # Uniform mass of the actual open-axis strip away from its narrow core

Both angular margins are positive, and the endpoints of the physical
unit interval are separated from the two horizons. The actual
conformal-gradient bound and coercive square-source bound therefore
apply uniformly. Multiplication by the physical Jacobian cancels the
normalization of the first coordinate in the true rectangular integral.

This is only the away-narrow-strip part. No uniform estimate at the
regular axis, at a horizon, or for the total polar normalization is
inferred.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeOpenAxisAwayNarrowWindow (S:Space)(north:Bool)(r0 δ a b:ℝ):Set OrbitPlane:=
  Icc (a/S.μ) (b/S.μ) ×ˢ
    Icc (if north then r0/32 else Real.pi-δ) (if north then δ else Real.pi-r0/32)

private theorem awayNarrowWindow_subset (S:Space)(north:Bool){r0 δ a b:ℝ}
    (hr:0<r0):
    nativeOpenAxisAwayNarrowWindow S north r0 δ a b⊆nativeOpenAxisWindow S north δ a b:=by
  intro z hz
  refine ⟨hz.1,?_⟩
  cases north
  · have hy:z.2∈Icc (Real.pi-δ) (Real.pi-r0/32):=hz.2
    change z.2∈Icc (Real.pi-δ) Real.pi
    exact ⟨hy.1,by linarith [hy.2]⟩
  · have hy:z.2∈Icc (r0/32) δ:=hz.2
    change z.2∈Icc 0 δ
    exact ⟨by linarith [hy.1],hy.2⟩

private theorem awayNarrowWindow_volume (S:Space)(north:Bool){r0 δ a b:ℝ}
    (hr:0<r0)(hrδ:r0≤δ)(hab:a≤b):
    (volume:Measure OrbitPlane).real (nativeOpenAxisAwayNarrowWindow S north r0 δ a b)=
      ((b-a)/S.μ)*(δ-r0/32):=by
  have hX:0≤b/S.μ-a/S.μ:=sub_nonneg.mpr (div_le_div_of_nonneg_right hab S.μ_pos.le)
  have hY:0≤δ-r0/32:=by linarith
  unfold nativeOpenAxisAwayNarrowWindow
  rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hX]
  have he:(if north then δ else Real.pi-r0/32)-(if north then r0/32 else Real.pi-δ)=δ-r0/32:=by
    cases north <;> simp
  rw [he,ENNReal.toReal_ofReal hY,sub_div]

/-- True physical mass in an away-narrow unit strip, uniformly for all
actual solutions with fixed positive cosmological constant and
nonzero spin and the stated area and twist bounds. -/
theorem fixedSpin_openAxis_awayNarrow_mass_bound {Λ J A r0 δ B d:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hrδ:r0≤δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀ (north:Bool)(a b:ℝ),d≤a→a≤b→b≤S.μ*Real.pi-d→b-a≤1→
      (∀ z∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north z|≤B)→
      let K:=nativeOpenAxisAwayNarrowWindow S north r0 δ a b
      let P:=physicalTargetPoint S ⁻¹' K
      let G:=nativeOpenAxisGradient S
      let H:=nativeOpenAxisSquareDensity S T north B
      IntegrableOn (fun z=>G (physicalTargetPoint S z)) P volume ∧
      IntegrableOn (fun z=>H (physicalTargetPoint S z)) P volume ∧
      (∫ z in P,G (physicalTargetPoint S z))+(∫ z in P,H (physicalTargetPoint S z))≤C:=by
  let ε:=min d (min (r0/32) (Real.pi-δ))/2
  have hε:0<ε:=by dsimp [ε];positivity
  have hεd:ε≤d:=by
    dsimp [ε]
    linarith [min_le_left d (min (r0/32) (Real.pi-δ))]
  have hεr:ε≤r0/32:=by
    dsimp [ε]
    linarith [(min_le_right d (min (r0/32) (Real.pi-δ))).trans (min_le_left (r0/32) (Real.pi-δ))]
  have hεδ:ε≤Real.pi-δ:=by
    dsimp [ε]
    linarith [(min_le_right d (min (r0/32) (Real.pi-δ))).trans (min_le_right (r0/32) (Real.pi-δ))]
  have hεπ:ε<Real.pi/2:=by linarith [Real.pi_pos]
  obtain ⟨CG,hCG,HG⟩:=fixedSpin_awayAxis_physical_sigma_gradient_bounds (A:=A) hΛ hJ hε hεπ
  obtain ⟨CH,hCH,HH⟩:=fixedSpin_awayAxis_openAxis_source_bound (A:=A) hΛ hJ hε hεπ hB
  have hδ:0<δ:=hr.trans_le hrδ
  refine ⟨(CG+CH)*δ,by positivity,?_⟩
  intro S T hS hT hLe hRi north a b ha hab hb hw htwist
  let K:=nativeOpenAxisAwayNarrowWindow S north r0 δ a b
  let G:=nativeOpenAxisGradient S
  let H:=nativeOpenAxisSquareDensity S T north B
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have hsubset:K⊆nativeOpenAxisWindow S north δ a b:=awayNarrowWindow_subset S north hr
  have hIG:IntegrableOn G K volume:=(nativeOpenAxisGradient_continuous S).continuousOn.integrableOn_compact hK
  have ha0:0<a:=hd.trans_le ha
  have hb0:b<S.μ*Real.pi:=hb.trans_lt (sub_lt_self _ hd)
  have hIH:IntegrableOn H K volume:=
    ((nativeOpenAxisSquareDensity_continuousOn S T north ha0 hb0 hδ hδπ).mono hsubset).integrableOn_compact hK
  have hpt(z:OrbitPlane)(hz:z∈K):G z+H z≤CG+CH:=by
    have hx₀:0<z.1:=(div_pos ha0 S.μ_pos).trans_le hz.1.1
    have hx₁:z.1<Real.pi:=hz.1.2.trans_lt ((div_lt_iff₀ S.μ_pos).mpr (by simpa only [mul_comm] using hb0))
    have hx:z.1∈Icc 0 Real.pi:=⟨hx₀.le,hx₁.le⟩
    have hy:z.2∈Icc ε (Real.pi-ε):=by
      cases north
      · have hh:z.2∈Icc (Real.pi-δ) (Real.pi-r0/32):=hz.2
        exact ⟨hεδ.trans hh.1,by linarith [hh.2]⟩
      · have hh:z.2∈Icc (r0/32) δ:=hz.2
        exact ⟨hεr.trans hh.1,by linarith [hh.2]⟩
    have hG:= (HG S T hS hT hLe hRi z ⟨hx,hy⟩).2
    have hG':G z≤CG:=by
      unfold G
      rw [←physicalTargetPoint_ofOrbit S z,nativeOpenAxisGradient_eq_physical_fderiv]
      exact hG
    let w:=physicalPointOfOrbit S z
    have hwx:w 0∈Icc ε (S.μ*Real.pi-ε):=by
      change ε≤S.μ*z.1 ∧ S.μ*z.1≤S.μ*Real.pi-ε
      have ha':a≤z.1*S.μ:=(div_le_iff₀ S.μ_pos).mp hz.1.1
      have hb':z.1*S.μ≤b:=(le_div_iff₀ S.μ_pos).mp hz.1.2
      constructor <;> nlinarith
    have hwy:w 1∈Icc ε (Real.pi-ε):=hy
    have hzC:z∈relativeAxisCollar north δ:=⟨hx,(hsubset hz).2⟩
    have hwB:|nativeAxisNormalizedTwist S T north (physicalTargetPoint S w)|≤B:=by
      dsimp [w]
      rw [physicalTargetPoint_ofOrbit]
      exact htwist z hzC
    have hH: H z≤CH:=by
      have H':=(HH S T hS hT hLe hRi north w hwx hwy hwB).2
      dsimp [w] at H'
      rw [physicalTargetPoint_ofOrbit] at H'
      exact H'
    linarith
  have hI:IntegrableOn (fun z=>G z+H z) K volume:=hIG.add hIH
  have hIf:IntegrableOn (fun _ : OrbitPlane=>CG+CH) K volume:=
    continuous_const.continuousOn.integrableOn_compact hK
  have h:=setIntegral_mono_on hI hIf hK.measurableSet hpt
  rw [integral_add hIG hIH,integral_const,smul_eq_mul,
    show (volume.restrict K).real univ=volume.real K by simp [measureReal_def],
    awayNarrowWindow_volume S north hr hrδ hab] at h
  refine ⟨physicalTargetPoint_integrableOn S hIG,physicalTargetPoint_integrableOn S hIH,?_⟩
  rw [physicalTargetPoint_integral,physicalTargetPoint_integral,←mul_add]
  have hp:=mul_le_mul_of_nonneg_left h S.μ_pos.le
  have he:S.μ*(((b-a)/S.μ)*(δ-r0/32)*(CG+CH))=(b-a)*(δ-r0/32)*(CG+CH):=by
    field_simp [S.μ_pos.ne']
  rw [he] at hp
  calc
    _≤(b-a)*(δ-r0/32)*(CG+CH):=hp
    _≤1*(δ-r0/32)*(CG+CH):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (by linarith)) (by positivity)
    _≤(CG+CH)*δ:=by nlinarith [mul_nonneg (show 0≤CG+CH by positivity) hr.le]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
