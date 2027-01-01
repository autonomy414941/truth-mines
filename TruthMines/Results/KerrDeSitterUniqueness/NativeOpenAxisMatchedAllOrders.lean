/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisMatchedTraceSup
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisSmallSourceExponential
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHorizonAtom

/-! # All finite ordinary-axis potential powers in the actual matched gauge

The uniform exponential trace ceiling also controls the trace of a
positive multiple of the actual superharmonic field. The strict
source mass threshold for that multiple gives arbitrarily small
actual source mass on a common smaller disk. The established
small-source exponential estimate then gives any fixed finite
conformal power. The sequential conclusion implies a genuinely
uniform family bound by a failure sequence in the original class.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The literal small-source condition for the ordinary-axis matched
superharmonic field is recovered on a common smaller disk. -/
theorem nativeOpenAxis_matched_small_source_mass_from_trace_sup {Λ J A r0 δ B Mmax a D ε:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax)
    (ha:0<a)(haR:a≤(r0/2048)/64)(_hD:0≤D)(hε:0<ε)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(north:ℕ→Bool)(c:ℕ→ℝ)
    (hpar:∀ᶠ n in atTop,nativeOpenAxisAdmissible Λ J A r0 δ B Mmax (S n) (T n) (c n))
    (hsup:∀ᶠ n in atTop,∀x∈Icc (-a) a,Real.exp
      (nativeOpenAxisMatchedWField (S n) (T n) (north n) (c n) r0 B (microscopicEuclidean (x,0)))≤D):
    ∃r∈Ioo (0:ℝ) (r0/2048),∀ᶠ n in atTop,
      let q:=nativeOpenAxisMatchedWField (S n) (T n) (north n) (c n) r0 B
      IntegrableOn (fun z=>-Δ q z) (ball 0 r)∧
      (∀z∈ball 0 r,0≤-Δ q z)∧(∫z in ball 0 r,-Δ q z)≤ε := by
  let R:=r0/2048
  have hR:0<R:=by positivity
  let ρ:=a/4
  have hρ:0<ρ:=by positivity
  have hρR:ρ<R:=by dsimp [ρ,R];linarith
  let L:=1+surfaceMass/ε
  have hL:0<L:=by dsimp [L];have H:=surfaceMass_pos;positivity
  let q:=fun n=>nativeOpenAxisMatchedWField (S n) (T n) (north n) (c n) r0 B
  let qL:=fun n z=>L*q n z
  obtain ⟨M,hM,H0⟩:=nativeOpenAxis_matched_disk_inputs (A:=A) hΛ hJ hr hry hrδ hδ hδπ hB hMmax
  have hqgood:=hpar.mono fun n hn=>
    H0 (S n) (T n) (north n) (c n) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
      hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2
  have lapScale(n:ℕ){z:E₂}(hz:z∈ball 0 (4*R))
      (hq:ContDiffOn ℝ ∞ (q n) (ball 0 (4*R))):Δ (qL n) z=L*Δ (q n) z:=by
    have H:=InnerProductSpace.laplacian_smul L ((hq.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp))
    have E:qL n=L•q n:=rfl
    rw [E]
    simpa only [smul_eq_mul] using H
  let Atrace:=volume.real (Ioo (-ρ) ρ)*D^L
  have hgood:∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (qL n) (ball 0 (4*ρ))∧
      (∀z∈ball (0:E₂) (3*ρ),Δ (qL n) z≤0)∧
      (∫z in ball (0:E₂) (3*ρ),|qL n z|)≤L*M∧
      IntegrableOn (fun x:ℝ=>Real.exp (qL n (x•stdBasis 0))) (Ioo (-ρ) ρ)∧
      (∫x in Ioo (-ρ) ρ,Real.exp (qL n (x•stdBasis 0)))≤Atrace:=by
    filter_upwards [hqgood,hsup] with n hn hsupn
    obtain ⟨hq,_,hneg0,hqI,_,_,_,_,_⟩:=hn
    change ContDiffOn ℝ ∞ (q n) (ball 0 (4*R)) at hq
    change ∀z∈ball 0 (3*R),Δ (q n) z≤0 at hneg0
    change IntegrableOn (fun z=>|q n z|) (ball 0 (3*R))∧_≤M at hqI
    have hs:ContDiffOn ℝ ∞ (qL n) (ball 0 (4*ρ)):=
      contDiffOn_const.mul (hq.mono (ball_subset_ball (by linarith)))
    have hsub:ball (0:E₂) (3*ρ)⊆ball 0 (3*R):=ball_subset_ball (by linarith)
    have hneg(z:E₂)(hz:z∈ball 0 (3*ρ)):Δ (qL n) z≤0:=by
      rw [lapScale n (ball_subset_ball (by linarith) hz) hq]
      exact mul_nonpos_of_nonneg_of_nonpos hL.le (hneg0 _ (hsub hz))
    have hLI:(∫z in ball 0 (3*ρ),|qL n z|)≤L*M:=by
      simp only [qL,abs_mul,abs_of_pos hL,integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hqI.1
        (Eventually.of_forall fun _=>abs_nonneg _) hsub.eventuallySubset).trans hqI.2) hL.le
    have hMap:MapsTo (fun x:ℝ=>x•stdBasis 0) (Icc (-ρ) ρ) (ball (0:E₂) (4*R)):=by
      intro x hx
      apply mem_ball_zero_iff.mpr
      rw [norm_smul,Real.norm_eq_abs,norm_stdBasis,mul_one]
      exact (abs_le.mpr hx).trans_lt (by linarith)
    have hC:ContinuousOn (fun x:ℝ=>Real.exp (qL n (x•stdBasis 0))) (Icc (-ρ) ρ):=
      Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul (hq.continuousOn.comp
        ((continuous_id.smul continuous_const).continuousOn) hMap)))
    have hI:IntegrableOn (fun x:ℝ=>Real.exp (qL n (x•stdBasis 0))) (Ioo (-ρ) ρ):=
      (hC.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hbound:∀x∈Ioo (-ρ) ρ,Real.exp (qL n (x•stdBasis 0))≤D^L:=by
      intro x hx
      have hxa:x∈Icc (-a) a:=⟨by dsimp [ρ] at hx;linarith [hx.1],by dsimp [ρ] at hx;linarith [hx.2]⟩
      change Real.exp (L*q n (x•stdBasis 0))≤D^L
      rw [mul_comm,Real.exp_mul,nativeOpenAxis_axis_point]
      exact Real.rpow_le_rpow (Real.exp_nonneg _) (hsupn x hxa) hL.le
    have hconst:IntegrableOn (fun _:ℝ=>D^L) (Ioo (-ρ) ρ):=
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    refine ⟨hs,hneg,hLI,hI,(setIntegral_mono_on hI hconst measurableSet_Ioo hbound).trans_eq ?_⟩
    rw [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
    rfl
  obtain ⟨b,hb,ms,hms0,hms,Hs⟩:=exists_eventually_subcritical_source_mass qL hρ (stdBasis 0) (norm_stdBasis _) hgood
  have hbr:b<R:=hb.2.trans hρR
  have hLe:L*ε=ε+surfaceMass:=by
    dsimp [L]
    field_simp [hε.ne']
  have hmsdiv:ms/L≤ε:=by
    apply (div_le_iff₀ hL).2
    nlinarith [hms,hLe]
  refine ⟨b,⟨hb.1,hbr⟩,?_⟩
  filter_upwards [Hs,hqgood] with n hsn hn
  obtain ⟨hq,_,hneg,_,_,_,hsrc,_,_⟩:=hn
  change ContDiffOn ℝ ∞ (q n) (ball 0 (4*R)) at hq
  change ∀z∈ball 0 (3*R),Δ (q n) z≤0 at hneg
  change IntegrableOn (fun z=>-Δ (q n) z) (ball 0 (3*R))∧_≤M at hsrc
  have E:(∫z in ball 0 b,-Δ (qL n) z)=L*(∫z in ball 0 b,-Δ (q n) z):=by
    calc
      _=∫z in ball (0:E₂) b,L*(-Δ (q n) z):=by
        apply setIntegral_congr_fun measurableSet_ball
        intro z hz
        change -Δ (qL n) z=L*(-Δ (q n) z)
        rw [lapScale n (ball_subset_ball (by linarith [hbr]) hz) hq,mul_neg]
      _=_:=integral_const_mul _ _
  rw [E] at hsn
  have hsmall:(∫z in ball 0 b,-Δ (q n) z)≤ε:=
    ((le_div_iff₀ hL).2 (by linarith only [hsn])).trans hmsdiv
  have hsub:ball (0:E₂) b⊆ball 0 (3*R):=ball_subset_ball (by linarith)
  exact ⟨hsrc.1.mono_set hsub,fun z hz=>neg_nonneg.mpr (hneg z (hsub hz)),hsmall⟩

/-- The actual finite-order exponential and potential moments follow
from the pointwise trace ceiling on any valid sequence. -/
theorem nativeOpenAxis_matched_all_orders_from_trace_sup {Λ J A r0 δ B Mmax a D k:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax)
    (ha:0<a)(haR:a≤(r0/2048)/64)(hD:0≤D)(hk:0<k)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(north:ℕ→Bool)(c:ℕ→ℝ)
    (hpar:∀ᶠ n in atTop,nativeOpenAxisAdmissible Λ J A r0 δ B Mmax (S n) (T n) (c n))
    (hsup:∀ᶠ n in atTop,∀x∈Icc (-a) a,Real.exp
      (nativeOpenAxisMatchedWField (S n) (T n) (north n) (c n) r0 B (microscopicEuclidean (x,0)))≤D):
    ∃r∈Ioo (0:ℝ) (r0/2048),∃C≥0,∀ᶠ n in atTop,
      let σ:=nativeOpenAxisReflectedSigma (S n) (north n) (c n)
      let Q:=nativeOpenAxisPhysicalPotential (S n) (north n) (c n)
      IntegrableOn (fun z=>Real.exp (k*σ z)) (ball 0 r)∧
      (∫z in ball 0 r,Real.exp (k*σ z))≤C∧
      IntegrableOn (fun z=>|Q z|^(k/2)) (ball 0 r)∧
      (∫z in ball 0 r,|Q z|^(k/2))≤C:=by
  let R:=r0/2048
  have hR:0<R:=by positivity
  have hε:0<surfaceMass/(2*k):=by have H:=surfaceMass_pos;positivity
  obtain ⟨b,hb,hsmall⟩:=nativeOpenAxis_matched_small_source_mass_from_trace_sup
    hΛ hJ hr hry hrδ hδ hδπ hB hMmax ha haR hD hε S T north c hpar hsup
  let q:=fun n=>nativeOpenAxisMatchedWField (S n) (T n) (north n) (c n) r0 B
  let r:=min (b/2) (R/32)
  have hr':0<r:=lt_min (by linarith [hb.1]) (by positivity)
  have hrR:r≤R/32:=min_le_right _ _
  have hrs:r<R:=hrR.trans_lt (by linarith)
  have h2rb:2*r≤b:=by have H:r≤b/2:=min_le_left _ _;linarith
  obtain ⟨C,hC,H1⟩:=nativeOpenAxis_matched_small_source_exponential (A:=A)
    hΛ hJ hr hry hrδ hδ hδπ hB hMmax hr' hrR hk
  refine ⟨r,⟨hr',hrs⟩,C,hC,?_⟩
  filter_upwards [hpar,hsmall] with n hn hm
  have hmass:(∫z in ball (0:E₂) (2*r),-Δ (q n) z)≤surfaceMass/(2*k):=by
    have hnon:0≤ᵐ[volume.restrict (ball (0:E₂) b)] (fun z=>-Δ (q n) z):=
      (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hm.2.1)
    exact (setIntegral_mono_set hm.1 hnon (Eventually.of_forall (ball_subset_ball h2rb))).trans hm.2.2
  have hz0:microscopicEuclidean (0,0)=(0:E₂):=by ext i;fin_cases i<;>rfl
  have hqeq:q n=(fun z=>nativeOpenAxisReflectedW (S n) (T n) (north n) (c n) B z-
      (∫w in nativeOpenAxisReferenceDisk (r0/4),
        ((fun p=>Real.log ((S n).U p*(S n).V p))∘nativeOpenAxisChart (S n) (north n) (c n)) w)/
          volume.real (nativeOpenAxisReferenceDisk (r0/4))):=by
    funext z
    rfl
  rw [hqeq] at hmass
  have Hout:=H1 (S n) (T n) (north n) (c n) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1
    hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.1 hn.2.2.2.2.2.2.2.2
    0 (by rw [abs_zero];positivity) (by simpa only [hz0] using hmass)
  simpa only [hz0,nativeOpenAxisPhysicalPotential] using Hout

/-- All fixed finite orders on a common smaller disk for every
eventually admissible sequence. -/
theorem nativeOpenAxis_matched_all_orders_actual_sequence {Λ J A r0 δ B Mmax k:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax)(hk:0<k)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(north:ℕ→Bool)(c:ℕ→ℝ)
    (hpar:∀ᶠ n in atTop,nativeOpenAxisAdmissible Λ J A r0 δ B Mmax (S n) (T n) (c n)):
    ∃r∈Ioo (0:ℝ) (r0/2048),∃C≥0,∀ᶠ n in atTop,
      let σ:=nativeOpenAxisReflectedSigma (S n) (north n) (c n)
      let Q:=nativeOpenAxisPhysicalPotential (S n) (north n) (c n)
      IntegrableOn (fun z=>Real.exp (k*σ z)) (ball 0 r)∧
      (∫z in ball 0 r,Real.exp (k*σ z))≤C∧
      IntegrableOn (fun z=>|Q z|^(k/2)) (ball 0 r)∧
      (∫z in ball 0 r,|Q z|^(k/2))≤C := by
  obtain ⟨a,ha,haR,D,hD,hsup⟩:=nativeOpenAxis_matched_trace_sup_actual_sequence
    hΛ hJ hr hry hrδ hδ hδπ hB hMmax S T north c hpar
  exact nativeOpenAxis_matched_all_orders_from_trace_sup
    hΛ hJ hr hry hrδ hδ hδπ hB hMmax ha haR hD hk S T north c hpar hsup

/-- Actual family-uniform finite-order estimate. A hypothetical failure
on every shrinkable radius yields a genuine sequence in the original
class with diverging thresholds, contradicting its common eventual
estimate. No additional compactness assumption is used. -/
theorem nativeOpenAxis_matched_all_orders_uniform {Λ J A r0 δ B Mmax k:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax)(hk:0<k):
    ∃r∈Ioo (0:ℝ) (r0/2048),∃C≥0,∀ (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      nativeOpenAxisAdmissible Λ J A r0 δ B Mmax S T c →
      let σ:=nativeOpenAxisReflectedSigma S north c
      let Q:=nativeOpenAxisPhysicalPotential S north c
      IntegrableOn (fun z=>Real.exp (k*σ z)) (ball 0 r)∧
      (∫z in ball 0 r,Real.exp (k*σ z))≤C∧
      IntegrableOn (fun z=>|Q z|^(k/2)) (ball 0 r)∧
      (∫z in ball 0 r,|Q z|^(k/2))≤C := by
  classical
  let R:=r0/2048
  have hR:0<R:=by positivity
  let rad:=fun n:ℕ=>R/((n:ℝ)+2)
  have hrad(n:ℕ):rad n∈Ioo (0:ℝ) R:=by
    dsimp [rad]
    refine ⟨by positivity,(div_lt_iff₀ (by positivity)).2 ?_⟩
    nlinarith [show (0:ℝ)≤n by positivity]
  let Good:=fun (r C:ℝ)(S:Space)(north:Bool)(c:ℝ)=>
    let σ:=nativeOpenAxisReflectedSigma S north c
    let Q:=nativeOpenAxisPhysicalPotential S north c
    IntegrableOn (fun z=>Real.exp (k*σ z)) (ball 0 r)∧
    (∫z in ball 0 r,Real.exp (k*σ z))≤C∧
    IntegrableOn (fun z=>|Q z|^(k/2)) (ball 0 r)∧
    (∫z in ball 0 r,|Q z|^(k/2))≤C
  change ∃r∈Ioo (0:ℝ) R,∃C≥0,∀ (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
    nativeOpenAxisAdmissible Λ J A r0 δ B Mmax S T c → Good r C S north c
  by_contra Hfail
  have bad(n:ℕ):∃ (S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),
      nativeOpenAxisAdmissible Λ J A r0 δ B Mmax S T c∧¬Good (rad n) n S north c:=by
    by_contra hbad
    push Not at hbad
    exact Hfail ⟨rad n,hrad n,n,by positivity,hbad⟩
  choose S T north c hpar hbad using bad
  obtain ⟨r,hrr,C,hC,H⟩:=nativeOpenAxis_matched_all_orders_actual_sequence
    hΛ hJ hr hry hrδ hδ hδπ hB hMmax hk S T north c (Eventually.of_forall hpar)
  obtain ⟨n₀,hn₀⟩:=exists_nat_gt (max C (R/r))
  have hTail:∀ᶠ n:ℕ in atTop,n₀≤n:=eventually_ge_atTop n₀
  have hcontra:∀ᶠ n:ℕ in atTop,False:=by
    filter_upwards [H,hTail] with n hn hn'
    have hnn:((n₀:ℝ)≤n):=by exact_mod_cast hn'
    have hCn:C≤n:=(le_max_left _ _).trans (hn₀.le.trans hnn)
    have hRn:R/r≤n:=(le_max_right _ _).trans (hn₀.le.trans hnn)
    have hrad':rad n≤r:=by
      dsimp [rad]
      apply (div_le_iff₀ (by positivity)).2
      have hmul: R≤(n:ℝ)*r:=(div_le_iff₀ hrr.1).1 hRn
      nlinarith
    have hsub:ball (0:E₂) (rad n)⊆ball 0 r:=ball_subset_ball hrad'
    obtain ⟨hI,hB,hQI,hQB⟩:=hn
    have hg:Good (rad n) n (S n) (north n) (c n):=by
      refine ⟨hI.mono_set hsub,?_,hQI.mono_set hsub,?_⟩
      · exact ((setIntegral_mono_set hI (Eventually.of_forall fun _=>Real.exp_nonneg _)
          hsub.eventuallySubset).trans hB).trans hCn
      · exact ((setIntegral_mono_set hQI (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
          hsub.eventuallySubset).trans hQB).trans hCn
    exact hbad n hg
  obtain ⟨_,hfalse⟩:=hcontra.exists
  exact hfalse

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
