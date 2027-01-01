/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.MacroscopicClusterAnalyticResponse
public import TruthMines.Results.YangMills4DMassGap.RelativeSpectrumResponse
import Mathlib.Tactic

/-! # Repaired response estimates on the actual retained Wilson boxes

Both routes apply to the literal finite gauge action paths and their
true intensive response. Their source representations are independent
explicit hypotheses: a common positive transfer spectrum, or actual
macroscopic block-cluster log-partition identities with common rooted
matching and weighted analytic bounds. The derivative estimate is
on the true partition defect; the integrated estimate also includes
its ordinary interval integrability.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology Interval
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open TruthMines.Results.YangMills4DMassGap.TwoTrajectory
open TruthMines.Results.YangMills4DMassGap.TwoSeam
open TruthMines.Results.YangMills4DMassGap.CommonLocalGas
namespace TruthMines.Results.YangMills4DMassGap.InterpolatedResponse

/-- The two actual Haar action interpolations at a given retained
box index, without presuming their endpoint relation. -/
structure RetainedActionInterpolation (p:ℕ) where
  shortPath : ActionPath (configHaar 2 (retainedShortLengths p))
  doublePath : ActionPath (configHaar 2 (retainedDoubleLengths p))

namespace RetainedActionInterpolation
variable {p:ℕ}

def defect (P:RetainedActionInterpolation p)(t:ℝ):ℝ:=
  2*Real.log (P.shortPath.Z t)-Real.log (P.doublePath.Z t)

def Ds (P:RetainedActionInterpolation p)(t:ℝ):ℝ:=
  P.shortPath.intensive (shortVolume (dyadicSide p)) t

def Dd (P:RetainedActionInterpolation p)(t:ℝ):ℝ:=
  P.doublePath.intensive (doubleVolume (dyadicSide p)) t

def response (P:RetainedActionInterpolation p)(t:ℝ):ℝ:=
  16*(dyadicSide p:ℝ)^4*(P.Dd t-P.Ds t)

theorem defect_hasDerivAt (P:RetainedActionInterpolation p){t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    HasDerivAt P.defect (P.response t) t:=by
  have hz:0<(dyadicSide p:ℝ):=by exact_mod_cast dyadicSide_pos p
  have hs:0<shortVolume (dyadicSide p):=by unfold shortVolume;positivity
  have hd:0<doubleVolume (dyadicSide p):=by unfold doubleVolume;positivity
  have H:=(P.shortPath.log_hasDerivAt hs ht).const_mul (2:ℝ)
  have G:=P.doublePath.log_hasDerivAt hd ht
  convert H.sub G using 1
  · rfl
  · unfold response Ds Dd shortVolume doubleVolume
    ring

/-- Both the instantaneous and the integrated true intensive
response follow from a pairwise bound on the actual defect.
The ordinary integral is not justified by assuming smooth
infinite-volume spectral data. -/
theorem response_estimates (P:RetainedActionInterpolation p){C:ℝ}(hC:0≤C)
    (hpair:∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      |P.defect t-P.defect s|≤C*|t-s|):
    (∀t∈Icc (0:ℝ) 1,|P.response t|≤C)∧
      IntervalIntegrable (fun t=>|P.response t|) volume 0 1∧
      (∫ t in (0:ℝ)..1,|P.response t|)≤C∧
      |P.defect 1-P.defect 0|≤C:=by
  have hr(t:ℝ)(ht:t∈Icc (0:ℝ) 1):|P.response t|≤C:=
    abs_derivative_le_of_interval_difference ht (P.defect_hasDerivAt ht) hpair
  have hLip:LipschitzOnWith (Real.toNNReal C) P.defect (Icc (0:ℝ) 1):=by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simpa only [Real.dist_eq,Real.coe_toNNReal C hC] using hpair y hy x hx
  have hAC:AbsolutelyContinuousOnInterval P.defect 0 1:=
    (show LipschitzOnWith (Real.toNNReal C) P.defect (uIcc (0:ℝ) 1) by
      simpa only [uIcc_of_le zero_le_one] using hLip).absolutelyContinuousOnInterval
  have hI:IntervalIntegrable (fun t=>|deriv P.defect t|) volume 0 1:=by
    simpa only [Real.norm_eq_abs] using hAC.intervalIntegrable_deriv.norm
  have hi:IntervalIntegrable (fun t=>|P.response t|) volume 0 1:=
    hI.congr (fun t ht=>by
      have ht':t∈Icc (0:ℝ) 1:=by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht
      rw [(P.defect_hasDerivAt ht').deriv])
  refine ⟨hr,hi,?_,?_⟩
  · have H:=intervalIntegral.integral_mono_on (show (0:ℝ)≤1 by norm_num)
      hi (intervalIntegrable_const (c:=C)) hr
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using H
  · simpa only [sub_zero,abs_one,mul_one] using hpair 0 (by simp) 1 (by simp)

/-- The repaired common transfer-spectrum hypothesis at these
literal positive partition functions. -/
structure SpectrumRepresentation (P:RetainedActionInterpolation p)
    (ι:Type*) (K a b B:ℝ) where
  spectrum : RelativeSpectrum ι (dyadicSide p:ℝ) K a b B
  vacuum : ℝ→ℝ
  short_identity : ∀t∈Icc (0:ℝ) 1,
    P.shortPath.Z t=Real.exp ((dyadicSide p:ℝ)*vacuum t)*(1+spectrum.trace 1 t)
  double_identity : ∀t∈Icc (0:ℝ) 1,
    P.doublePath.Z t=Real.exp (2*(dyadicSide p:ℝ)*vacuum t)*(1+spectrum.trace 2 t)

/-- Repaired Theorem 1 on the actual two retained partitions:
instantaneous and integrated response with the exact marginal
and irrelevant response coefficients. -/
theorem spectrum_response (P:RetainedActionInterpolation p)
    {ι:Type*}{K a b B:ℝ}(hK:0≤K)(ha:0≤a)(hb:0≤b)(hB:0≤B)
    (hsmall:K*(a+b)≤Real.log (4/3:ℝ))(S:SpectrumRepresentation P ι K a b B):
    let C:=4*spectralVariationCoefficient (dyadicSide p:ℝ) K a b*B
    (∀t∈Icc (0:ℝ) 1,|P.response t|≤C)∧
      IntervalIntegrable (fun t=>|P.response t|) volume 0 1∧
      (∫ t in (0:ℝ)..1,|P.response t|)≤C∧
      |P.defect 1-P.defect 0|≤C:=by
  have hL:0<(dyadicSide p:ℝ):=by exact_mod_cast dyadicSide_pos p
  have hC:0≤4*spectralVariationCoefficient (dyadicSide p:ℝ) K a b*B:=
    mul_nonneg (mul_nonneg (by norm_num) (spectralVariationCoefficient_nonneg hK ha hb)) hB
  apply P.response_estimates hC
  intro x hx y hy
  unfold defect
  rw [S.spectrum.partition_defect_eq _ _ _ S.short_identity S.double_identity hy,
    S.spectrum.partition_defect_eq _ _ _ S.short_identity S.double_identity hx]
  exact S.spectrum.defect_difference hL hK ha hb hsmall hx hy

/-- Exact additional blocking to the actual short and doubled
periodic block-site spaces, with the full macroscopic log
partition identities and common local lifts as hypotheses. -/
structure MacroRepresentation (P:RetainedActionInterpolation p)
    (ell r:ℕ) [NeZero r] (J J':Type*) (a c₁ D:ℝ) where
  ell_pos : 0<ell
  exact_blocking : dyadicSide p=ell*r
  short : BlockClusterPath (ShortCoarseSites r) J
  double : BlockClusterPath (DoubleCoarseSites r) J'
  extensive : ℝ→ℝ
  short_identity : ∀t∈Icc (0:ℝ) 1,
    Real.log (P.shortPath.Z t)=extensive t*Fintype.card (ShortCoarseSites r)+short.total t
  double_identity : ∀t∈Icc (0:ℝ) 1,
    Real.log (P.doublePath.Z t)=extensive t*Fintype.card (DoubleCoarseSites r)+double.total t
  matching : CommonBlockMatching short double (c₁*(r:ℝ))
  short_bound : short.DifferentiatedSiteBound a D
  double_bound : double.DifferentiatedSiteBound a D

/-- Repaired Theorem 2 at the genuine block side L/ell.
The volume factor is exactly 32 (L/ell)^4, not the microscopic
volume 32 L^4. -/
theorem macro_response (P:RetainedActionInterpolation p)
    {ell r:ℕ}[NeZero r]{J J':Type*}{a c₁ D:ℝ}(ha:0≤a)(hD:0≤D)
    (Q:MacroRepresentation P ell r J J' a c₁ D):
    let z:ℝ:=(dyadicSide p:ℝ)/ell
    let C:=32*D*z^4*Real.exp (-a*c₁*z)
    (∀t∈Icc (0:ℝ) 1,|P.response t|≤C)∧
      IntervalIntegrable (fun t=>|P.response t|) volume 0 1∧
      (∫ t in (0:ℝ)..1,|P.response t|)≤C∧
      |P.defect 1-P.defect 0|≤C:=by
  have hℓ:0<(ell:ℝ):=by exact_mod_cast Q.ell_pos
  have heq:((dyadicSide p:ℝ)/ell)=(r:ℝ):=by
    have H:((dyadicSide p:ℝ))=(ell:ℝ)*(r:ℝ):=by exact_mod_cast Q.exact_blocking
    rw [H]
    field_simp [hℓ.ne']
  have hvol:Fintype.card (DoubleCoarseSites r)=2*Fintype.card (ShortCoarseSites r):=by
    rw [card_doubleCoarseSites,card_shortCoarseSites]
    omega
  have hC:0≤32*D*((dyadicSide p:ℝ)/ell)^4*Real.exp (-a*c₁*((dyadicSide p:ℝ)/ell)):=by positivity
  apply P.response_estimates hC
  intro s hs t ht
  have H:=macroscopic_cluster_partition_difference Q.short Q.double ha hD
    (c₁*(r:ℝ)) Q.short_bound Q.double_bound Q.matching hvol _ _ _
    Q.short_identity Q.double_identity hs ht
  unfold defect
  rw [heq]
  rw [card_shortCoarseSites] at H
  push_cast at H
  have hcoef:4*(8*(r:ℝ)^4)*D*Real.exp (-a*(c₁*(r:ℝ)))=
      32*D*(r:ℝ)^4*Real.exp (-a*c₁*r):=by
    rw [show -a*(c₁*(r:ℝ))= -a*c₁*(r:ℝ) by ring]
    ring
  rw [hcoef] at H
  exact H

/-- Uniform macroscopic volume-times-tail bound, independent of
the block ratio and hence of the crossover scale. -/
theorem macroscopic_uniform_coefficient {a c₁ D r:ℝ}
    (ha:0<a)(hc₁:0<c₁)(hD:0≤D)(hr:0≤r):
    32*D*r^4*Real.exp (-a*c₁*r)≤32*D*(4*Real.exp (-1)/(a*c₁))^4:=by
  let s:=a*c₁*r/4
  have hs:0≤s:=by dsimp [s];positivity
  have h:=pow_le_pow_left₀ (mul_nonneg hs (Real.exp_pos _).le)
    (Real.mul_exp_neg_le_exp_neg_one s) 4
  have h' :=mul_le_mul_of_nonneg_left h (show 0≤32*D*(4/(a*c₁))^4 by positivity)
  have he:32*D*(4/(a*c₁))^4*(s*Real.exp (-s))^4=
      32*D*r^4*Real.exp (-a*c₁*r):=by
    rw [mul_pow,←Real.exp_nat_mul]
    have H:(4:ℝ)*(-s)= -a*c₁*r:=by dsimp [s];ring
    rw [show (↑(4:ℕ):ℝ)*(-s)= -a*c₁*r by exact_mod_cast H]
    dsimp [s]
    field_simp [ha.ne',hc₁.ne']
  rw [he] at h'
  convert h' using 1; ring

/-- Direct analytic-coefficient form of the macroscopic response:
the complex-neighborhood envelopes derive (rather than assume)
the differentiated site bounds. -/
theorem analytic_macro_response (P:RetainedActionInterpolation p)
    {ell r:ℕ}[NeZero r]{J J':Type*}{a c₁ R M θ:ℝ}
    (ha:0≤a)(hR:0<R)(hM:0≤M)(hθ:0≤θ)(hθR:θ≤R/2)
    (hℓ:0<ell)(hblock:dyadicSide p=ell*r)
    (A:AnalyticBlockFamily (ShortCoarseSites r) J R a M)
    (A':AnalyticBlockFamily (DoubleCoarseSites r) J' R a M)
    (c:ℝ→ℝ)
    (hs:∀t∈Icc (0:ℝ) 1,Real.log (P.shortPath.Z t)=c t*Fintype.card (ShortCoarseSites r)+
      (A.toPath hR ha hθ hθR).total t)
    (hd:∀t∈Icc (0:ℝ) 1,Real.log (P.doublePath.Z t)=c t*Fintype.card (DoubleCoarseSites r)+
      (A'.toPath hR ha hθ hθR).total t)
    (hmatch:CommonBlockMatching (A.toPath hR ha hθ hθR) (A'.toPath hR ha hθ hθR) (c₁*(r:ℝ))):
    let z:ℝ:=(dyadicSide p:ℝ)/ell
    let C:=32*((4*M/R)*θ)*z^4*Real.exp (-a*c₁*z)
    (∀t∈Icc (0:ℝ) 1,|P.response t|≤C)∧
      IntervalIntegrable (fun t=>|P.response t|) volume 0 1∧
      (∫ t in (0:ℝ)..1,|P.response t|)≤C∧
      |P.defect 1-P.defect 0|≤C:=by
  exact P.macro_response ha (by positivity)
    ⟨hℓ,hblock,A.toPath hR ha hθ hθR,A'.toPath hR ha hθ hθR,c,hs,hd,hmatch,
      A.toPath_differentiatedSiteBound hR ha hM hθ hθR,
      A'.toPath_differentiatedSiteBound hR ha hM hθ hθR⟩

end RetainedActionInterpolation
end TruthMines.Results.YangMills4DMassGap.InterpolatedResponse
