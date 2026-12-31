/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCoupledTailIntegrals

/-!
# Exact source and cutoff-error integrals

A squared cutoff derivative or wave commutator is bounded by
the radial cutoff squared plus the actual two-annulus indicator.
The first term is the actual weighted tail mass. The second
term is dominated by the full-field boundary energy. The
same statement works for the separate undifferentiated
curvature mass, without assigning a false angular mass
bound to the transported fields.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace HorizonShell4.AngularPartition.PreparedPiece

variable {S:HorizonShell4} {p:S.AngularPartition} {Ω:ℝ} {g:MetricField} {i:Fin p.n}
    (A:p.PreparedPiece (g:=g) Ω i)

def sourceBandWeight (_A:p.PreparedPiece (g:=g) Ω i) (α β ε T:ℝ) (N:ℕ) (z:E):ℝ:=
  Real.exp (subsonicLogPhase α β ε (z 1))^2*((tailCutoff T N (z 1))^2+
    boundaryIndicator T N z)

lemma sourceBandWeight_nonneg (α β ε T:ℝ) (N:ℕ) (z:E):
    0≤A.sourceBandWeight α β ε T N z:=
  mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (boundaryIndicator_nonneg _ _ _))

lemma sourceBand_integrable {T:ℝ} {N:ℕ} {α β ε:ℝ} (hε:0<ε)
    {F:E→ℝ} (hF:ContinuousOn F (A.bandRegion T N)):
    IntegrableOn (fun z=>A.sourceBandWeight α β ε T N z*F z) (A.bandRegion T N) volume:=by
  let B:=A.bandRegion T N
  let Ephase:=fun z:E=>Real.exp (subsonicLogPhase α β ε (z 1))^2
  have hphase:Continuous Ephase:=
    (((cylLogPhase_coeff (P:=HorizonShell4.period Ω) (α:=α) (β:=β) hε).smooth.exp).pow 2).continuous
  have hcut:Continuous (fun z:E=>cutoffPhaseWeight α β ε T N (z 1)):=
    (cutoffPhaseWeight_smooth α β ε T N hε).continuous.comp (continuous_apply _)
  have h₁:IntegrableOn (fun z=>cutoffPhaseWeight α β ε T N (z 1)*F z) B volume:=
    (hcut.continuousOn.mul hF).integrableOn_compact (A.bandRegion_compact T N)
  have h₂:IntegrableOn (fun z=>boundaryIndicator T N z*(Ephase z*F z)) B volume:=
    A.boundaryIndicator_mul_integrable (hphase.continuousOn.mul hF)
  refine (h₁.add h₂).congr (ae_of_all _ fun z=>?_)
  change cutoffPhaseWeight α β ε T N (z 1)*F z+boundaryIndicator T N z*(Ephase z*F z)=_
  unfold sourceBandWeight cutoffPhaseWeight Ephase
  ring

theorem sourceBand_integral_bound {δ:ℝ} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0)
    {sgn:ℝ} (hs:sgn=1∨sgn= -1) {α β ε T:ℝ} {N:ℕ} (hε:0<ε)
    (hN:T+1≤(N:ℝ)-1) (hdom:A.bandRegion T N⊆A.P.logDomain Γ)
    {F:E→ℝ} (hF:ContinuousOn F (A.bandRegion T N))
    (hFG:∀ z∈A.bandRegion T N,F z≤A.P.logFieldEnergy Γ sgn z):
    (∫ z in A.bandRegion T N,A.sourceBandWeight α β ε T N z*F z)≤
      (∫ z in A.tailRegion T,cutoffPhaseWeight α β ε T N (z 1)*F z)+
      A.tailBoundaryEnergy Γ sgn α β ε T N:=by
  let B:=A.bandRegion T N
  let Ephase:=fun z:E=>Real.exp (subsonicLogPhase α β ε (z 1))^2
  let G:=A.P.logFieldEnergy Γ sgn
  have hphase:Continuous Ephase:=
    (((cylLogPhase_coeff (P:=HorizonShell4.period Ω) (α:=α) (β:=β) hε).smooth.exp).pow 2).continuous
  have hcut:Continuous (fun z:E=>cutoffPhaseWeight α β ε T N (z 1)):=
    (cutoffPhaseWeight_smooth α β ε T N hε).continuous.comp (continuous_apply _)
  have hG:ContinuousOn G B:=(A.logFieldEnergy_continuousOn hg hΩ hs).mono hdom
  have h₁:IntegrableOn (fun z=>cutoffPhaseWeight α β ε T N (z 1)*F z) B volume:=
    (hcut.continuousOn.mul hF).integrableOn_compact (A.bandRegion_compact T N)
  have h₂:IntegrableOn (fun z=>boundaryIndicator T N z*(Ephase z*F z)) B volume:=
    A.boundaryIndicator_mul_integrable (hphase.continuousOn.mul hF)
  have h₃:IntegrableOn (fun z=>boundaryIndicator T N z*(Ephase z*G z)) B volume:=
    A.boundaryIndicator_mul_integrable (hphase.continuousOn.mul hG)
  have hre:(fun z:E=>A.sourceBandWeight α β ε T N z*F z)=
      (fun z=>cutoffPhaseWeight α β ε T N (z 1)*F z+boundaryIndicator T N z*(Ephase z*F z)):=by
    funext z;unfold sourceBandWeight cutoffPhaseWeight Ephase;ring
  have hbnd: (∫ z in B,boundaryIndicator T N z*(Ephase z*F z))≤
      ∫ z in B,boundaryIndicator T N z*(Ephase z*G z):=by
    apply integral_mono_ae h₂ h₃
    filter_upwards [ae_restrict_mem (μ:=volume) (A.bandRegion_compact T N).measurableSet] with z hz
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hFG z hz) (sq_nonneg _))
      (boundaryIndicator_nonneg _ _ _)
  have hR:=A.boundaryIntegral_le_two_annuli hN (hphase.continuousOn.mul hG)
    (fun z _=>mul_nonneg (sq_nonneg _) (A.P.logFieldEnergy_nonneg Γ sgn z))
  rw [hre,integral_add h₁ h₂,←A.cutoff_tail_integral_band (fun t ht=>cutoffPhaseWeight_zero_upper α β ε T N ht)]
  exact add_le_add_right (hbnd.trans hR) _

end HorizonShell4.AngularPartition.PreparedPiece
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
