/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisMatchedUniformTrace
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisMatchedDiskInputs
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHorizonConformalExponential

/-! # Strict ordinary-axis matched boundary threshold

The actual trace integral and matched local superharmonic and regular
Dirichlet data supply the existing strict boundary mass threshold.
The physical potential is the original (2\Lambda e^{2\sigma}):
in the ordinary chart the matching logarithm cancels between the two
matched scalar fields, without any extra density scale factor.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Exactly the original fixed-family and ordinary-axis chart hypotheses. -/
def nativeOpenAxisAdmissible (Λ J A r0 δ B Mmax:ℝ) (S:Space) (T:GlobalTwist S) (c:ℝ) : Prop :=
  S.Λ=Λ∧T.J=J∧S.horizonAreaLeft≤A∧S.horizonAreaRight≤A∧
    r0≤S.μ*Real.pi/2∧r0/4≤c∧c≤S.μ*Real.pi-r0/4∧
    (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B)∧
    nativePolarNormalization S T r0 δ B (r0/4)≤Mmax

def nativeOpenAxisReferenceLogMean (S:Space)(north:Bool)(c r0:ℝ):ℝ :=
  let D:=nativeOpenAxisReferenceDisk (r0/4)
  let f:=(fun z=>Real.log (S.U z*S.V z))∘nativeOpenAxisChart S north c
  (∫z in D,f z)/volume.real D

def nativeOpenAxisMatchedWField (S:Space)(T:GlobalTwist S)(north:Bool)(c r0 B:ℝ)(z:E₂):ℝ :=
  nativeOpenAxisReflectedW S T north c B z-nativeOpenAxisReferenceLogMean S north c r0

def nativeOpenAxisMatchedPField (S:Space)(north:Bool)(c r0:ℝ)(z:E₂):ℝ :=
  nativeAxisLogLapse S (nativeOpenAxisChart S north c z)-nativeOpenAxisReferenceLogMean S north c r0

def nativeOpenAxisPhysicalPotential (S:Space)(north:Bool)(c:ℝ)(z:E₂):ℝ :=
  2*S.Λ*Real.exp (2*nativeOpenAxisReflectedSigma S north c z)

theorem nativeOpenAxisPhysicalPotential_nonneg (S:Space)(north:Bool)(c:ℝ)(z:E₂):
    0≤nativeOpenAxisPhysicalPotential S north c z:=by
  unfold nativeOpenAxisPhysicalPotential
  exact mul_nonneg (mul_nonneg (by norm_num) S.Λ_pos.le) (Real.exp_pos _).le

theorem nativeOpenAxisPhysicalPotential_continuous (S:Space)(north:Bool)(c:ℝ):
    Continuous (nativeOpenAxisPhysicalPotential S north c) :=
  continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (nativeOpenAxisReflectedSigma_smooth S north c).continuous))

theorem nativeOpenAxis_axis_point (x:ℝ):x•stdBasis (0:Fin 2)=microscopicEuclidean (x,0):=by
  ext i
  fin_cases i <;> simp [stdBasis,microscopicEuclidean,PiLp.smul_apply]

/-- True strict higher-integrability threshold for every eventually
admissible sequence, allowing both axis choices and chart centres to
vary. No escaping time or new family premise is introduced. -/
theorem nativeOpenAxis_matched_subcritical_actual_sequence {Λ J A r0 δ B Mmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(north:ℕ→Bool)(c:ℕ→ℝ)
    (hpar:∀ᶠ n in atTop,nativeOpenAxisAdmissible Λ J A r0 δ B Mmax (S n) (T n) (c n)):
    let R:=r0/2048
    let σ:=fun n=>nativeOpenAxisReflectedSigma (S n) (north n) (c n)
    let Q:=fun n=>nativeOpenAxisPhysicalPotential (S n) (north n) (c n)
    ∃r∈Ioo (0:ℝ) R,∃s>2,∃C≥0,∀ᶠ n in atTop,
      IntegrableOn (fun z=>Real.exp (s*σ n z)) (ball 0 r)∧
      (∫z in ball 0 r,Real.exp (s*σ n z))≤C∧
      MemLp (Q n) (ENNReal.ofReal (s/2)) (volume.restrict (ball 0 r))∧
      IntegrableOn (fun z=>Q n z^(s/2)) (ball 0 r)∧
      (∫z in ball 0 r,Q n z^(s/2))≤C := by
  obtain ⟨N,hN,H0⟩:=nativeOpenAxis_matched_disk_inputs (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  obtain ⟨Ctrace,hCtrace,Htrace⟩:=nativeOpenAxis_matched_uniform_trace (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  intro R σ Q
  let q:=fun n=>nativeOpenAxisMatchedWField (S n) (T n) (north n) (c n) r0 B
  let p:=fun n=>nativeOpenAxisMatchedPField (S n) (north n) (c n) r0
  have hR:0<R:=by dsimp [R];positivity
  have h0:=hpar.mono fun n hn=>
    H0 (S n) (T n) (north n) (c n) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
      hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2
  have htrace:=hpar.mono fun n hn=>
    Htrace (S n) (T n) (north n) (c n) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
      hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2
  have hq:∀ᶠ n in atTop,ContDiffOn ℝ ∞ (q n) (ball 0 (4*R))∧
      (∀z∈ball 0 (3*R),Δ (q n) z≤0)∧
      (∫z in ball 0 (3*R),|q n z|)≤N∧
      IntegrableOn (fun x:ℝ=>Real.exp (q n (x•stdBasis 0))) (Ioo (-R) R)∧
      (∫x in Ioo (-R) R,Real.exp (q n (x•stdBasis 0)))≤Ctrace:=by
    filter_upwards [h0,htrace] with n hn ht
    obtain ⟨hqs,_,hneg,hqI,_,_,_,_,_⟩:=hn
    have ht':IntegrableOn (fun x:ℝ=>Real.exp (q n (x•stdBasis 0))) (Icc (-R) R)∧
        (∫x in Icc (-R) R,Real.exp (q n (x•stdBasis 0)))≤Ctrace:=by
      simp_rw [nativeOpenAxis_axis_point]
      exact ht
    have hsub:Ioo (-R) R⊆Icc (-R) R:=Ioo_subset_Icc_self
    exact ⟨hqs,hneg,hqI.2,ht'.1.mono_set hsub,
      (setIntegral_mono_set ht'.1 (Eventually.of_forall fun _=>Real.exp_nonneg _) hsub.eventuallySubset).trans ht'.2⟩
  have hp:∀ᶠ n in atTop,ContDiffOn ℝ ∞ (p n) (ball 0 (4*R))∧
      IntegrableOn (fun z=>|p n z|) (ball 0 (3*R))∧(∫z in ball 0 (3*R),|p n z|)≤N∧
      IntegrableOn (gradSq (p n)) (ball 0 (3*R))∧(∫z in ball 0 (3*R),gradSq (p n) z)≤N:=by
    filter_upwards [h0] with n hn
    obtain ⟨_,hps,_,_,hpI,hgI,_,_,_⟩:=hn
    exact ⟨hps,hpI.1,hpI.2,hgI.1,hgI.2⟩
  obtain ⟨r,hrr,s,hs,C,hC,H⟩:=horizon_conformal_exponential_uniform p q hR hN
    (stdBasis 0) (norm_stdBasis _) hq hp
  let Cσ:=Real.exp (s*retainedCorrectionBound B)*C
  let CQ:=(2*Λ)^(s/2)*Cσ
  have hCσ:0≤Cσ:=by positivity
  refine ⟨r,hrr,s,hs,max Cσ CQ,hCσ.trans (le_max_left _ _),?_⟩
  filter_upwards [hpar,h0,H] with n hn hn0 hC1
  obtain ⟨_,_,_,_,_,_,_,hσupper,_⟩:=hn0
  have hσC:Continuous (σ n):=(nativeOpenAxisReflectedSigma_smooth (S n) (north n) (c n)).continuous
  have hσi:IntegrableOn (fun z=>Real.exp (s*σ n z)) (ball 0 r):=
    ((Real.continuous_exp.comp (continuous_const.mul hσC)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hσb:(∫z in ball 0 r,Real.exp (s*σ n z))≤Cσ:=by
    have hI:=hC1.2.1.const_mul (Real.exp (s*retainedCorrectionBound B))
    calc
      _≤∫z in ball 0 r,Real.exp (s*retainedCorrectionBound B)*Real.exp (s*(q n z-p n z)):=by
        apply setIntegral_mono_on hσi hI measurableSet_ball
        intro z hz
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have Hσ:=hσupper z (ball_subset_ball (show r≤3*(r0/2048) by
          change r≤3*R;linarith [hrr.2]) hz)
        change σ n z≤q n z-p n z+retainedCorrectionBound B at Hσ
        nlinarith [mul_le_mul_of_nonneg_left Hσ (by linarith:0≤s)]
      _=Real.exp (s*retainedCorrectionBound B)*(∫z in ball 0 r,Real.exp (s*(q n z-p n z))):=integral_const_mul _ _
      _≤Cσ:=mul_le_mul_of_nonneg_left hC1.2.2 (Real.exp_pos _).le
  have hQeq(z:E₂):Q n z=2*Λ*Real.exp (2*σ n z):=by
    change 2*(S n).Λ*Real.exp (2*σ n z)=_
    rw [hn.1]
  have hQ0(z:E₂):0≤Q n z:=nativeOpenAxisPhysicalPotential_nonneg (S n) (north n) (c n) z
  have hQpow(z:E₂):Q n z^(s/2)=(2*Λ)^(s/2)*Real.exp (s*σ n z):=by
    rw [hQeq,Real.mul_rpow (by positivity) (Real.exp_nonneg _),←Real.exp_mul]
    congr 1
    congr 1
    ring
  have hQi:IntegrableOn (fun z=>Q n z^(s/2)) (ball 0 r):=by
    simp_rw [hQpow]
    exact hσi.const_mul _
  have hQb:(∫z in ball 0 r,Q n z^(s/2))≤CQ:=by
    simp_rw [hQpow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hσb (Real.rpow_nonneg (by positivity) _)
  have hQc:Continuous (Q n):=nativeOpenAxisPhysicalPotential_continuous (S n) (north n) (c n)
  have hQlp:MemLp (Q n) (ENNReal.ofReal (s/2)) (volume.restrict (ball 0 r)):=by
    have hs2:0<s/2:=by linarith
    apply (integrable_norm_rpow_iff (hQc.continuousOn.aestronglyMeasurable measurableSet_ball)
      (by simp [hs2]) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hs2.le,Real.norm_eq_abs,abs_of_nonneg (hQ0 _),IntegrableOn] using hQi
  exact ⟨hσi,hσb.trans (le_max_left _ _),hQlp,hQi,hQb.trans (le_max_right _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
