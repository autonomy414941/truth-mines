/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicPConstantInputs
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSuperharmonicSequence

/-! # The common actual microscopic limit

First extract the actual constant Q limit, then extract a further
subsequence of the actual P fields using the vanishing Dirichlet
energy. The convergence of Q, and the uniform area and trace
exponential integrals, are retained on the same selected indices.
The potential and the left boundary exponential trace are the
literal quantities in (6.14)--(6.15). This file does not assert
compactness of the lapse or the subsequent contradiction. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff ENNReal NNReal Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem orientedP_measurable (S:Space)(T:GlobalTwist S)(c:ℝ):
    Measurable (orientedMicroscopicP S T c):=by
  have H:Measurable (orientedMicroscopicOrbitP S T c ∘ euclideanPlane):=
    (orientedMicroscopicOrbitP_measurable S T c).comp euclideanPlane.continuous.measurable
  simpa only [Function.comp_def,orientedMicroscopicOrbitP,microscopicEuclidean_leftInv] using H

private theorem orientedQ_measurable (S:Space)(T:GlobalTwist S)(c:ℝ):
    Measurable (orientedMicroscopicQ S T c):=by
  have H:Measurable (orientedMicroscopicOrbitQ S T c ∘ euclideanPlane):=
    (orientedMicroscopicOrbitQ_measurable S T c).comp euclideanPlane.continuous.measurable
  simpa only [Function.comp_def,orientedMicroscopicOrbitQ,microscopicEuclidean_leftInv] using H

private theorem microscopic_left_line (t:ℝ):
    t•(stdBasis (n:=2) 1)=microscopicEuclidean (0,t):=by
  ext i
  fin_cases i <;> simp [stdBasis,microscopicEuclidean]

/-- Uniform local two-dimensional and line exponential estimates,
specialized to the actual oriented second logarithmic field. -/
theorem orientedMicroscopicQ_exponential_bounds
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(c:ℕ→ℝ)
    {a b u v C:ℝ}(ha:0<a)(hab:a≤b)(hb:b<Real.pi)(hu:a<u)(hv:v<b)
    (hc:∀n,c n∈Icc u v)
    (hlim:Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0))
    (hBound:∀n,(∫p in microscopicRect (S n) (c n) a b 2,microscopicWeight p.2*
      (|microscopicP (S n) (T n) (c n) (microscopicEuclidean p)|+
        |microscopicQ (S n) (T n) (c n) (microscopicEuclidean p)|))≤C)
    (hSource:∀n,(∫p in microscopicRect (S n) (c n) a b 2,microscopicWeight p.2*
      microscopicSource (S n) (T n) (c n) (microscopicEuclidean p))≤C*((S n).μ*Real.pi)^2)
    {R s:ℝ}(hR:0<R)(hs:0≤s):
    ∃D≥0,∃ A B:ℝ,∀ᶠ n in atTop,
      (∀z∈ball (0:E₂) R,-D≤orientedMicroscopicQ (S n) (T n) (c n) z)∧
      (IntegrableOn (fun z=>Real.exp (s*|orientedMicroscopicQ (S n) (T n) (c n) z|)) (ball 0 R)∧
        (∫z in ball (0:E₂) R,Real.exp (s*|orientedMicroscopicQ (S n) (T n) (c n) z|))≤A)∧
      ∀ e:E₂,‖e‖=1→
        IntegrableOn (fun t:ℝ=>Real.exp (s*|orientedMicroscopicQ (S n) (T n) (c n) (t•e)|)) (Ioo (-R) R)∧
        (∫t in Ioo (-R) R,Real.exp (s*|orientedMicroscopicQ (S n) (T n) (c n) (t•e)|))≤B:=by
  let q:ℕ→E₂→ℝ:=fun n=>orientedMicroscopicQ (S n) (T n) (c n)
  obtain ⟨M,hM,H⟩:=orientedMicroscopicQ_disk_bounds S T c ha hab hb hu hv hc hlim hBound hSource hR
  have hU:Tendsto (fun n=>M*((S n).μ*Real.pi)^2) atTop (𝓝 0):=by
    simpa using (hlim.pow 2).const_mul M
  have hMass:Tendsto (fun n=>∫z in ball (0:E₂) (2*R),-Laplacian.laplacian (q n) z) atTop (𝓝 0):=by
    apply squeeze_zero' _ (H.mono fun _ h=>h.2.2.2) hU
    filter_upwards [H] with n hn
    exact setIntegral_nonneg measurableSet_ball (fun z hz=>neg_nonneg.mpr
      (hn.2.2.1 z (ball_subset_ball (by linarith) hz)))
  have G:=superharmonic_sequence_exponential_uniform q 0 (R:=2*R) (S:=3*R) (M:=M) (s:=s)
    (by positivity) (by linarith) hM hs (H.mono fun _ h=>h.1) (H.mono fun _ h=>h.2.1)
    (H.mono fun _ h z hz=>h.2.2.1 z (ball_subset_ball (by linarith) hz)) hMass
  simpa only [q,show 2*R/2=R by ring,show -(2*R)/2= -R by ring,zero_add] using G

/-- The exact simultaneous actual fields on one subsequence. Every
radius and positive finite potential exponent use the same index
map. The trace is the oriented left boundary, whose surface gravity
ratio is one in the lapse normalization. -/
structure OrientedMicroscopicCommonLimit
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(c:ℕ→ℝ)
    (ψ:ℕ→ℕ)(pInf qInf:ℝ) : Prop where
  subsequence : StrictMono ψ
  p_moments : ∀ R>0,∀ k:ℕ,1≤k→
    (∀ᶠ n in atTop,IntegrableOn
      (fun z=>|orientedMicroscopicP (S (ψ n)) (T (ψ n)) (c (ψ n)) z-pInf|^k) (ball 0 R))∧
      Tendsto (fun n=>∫z in ball (0:E₂) R,
        |orientedMicroscopicP (S (ψ n)) (T (ψ n)) (c (ψ n)) z-pInf|^k) atTop (𝓝 0)
  p_exponential : ∀ R>0,∀ s≥0,∃ A:ℝ,∀ᶠ n in atTop,
    IntegrableOn (fun z=>Real.exp (s*|orientedMicroscopicP (S (ψ n)) (T (ψ n)) (c (ψ n)) z|)) (ball 0 R)∧
      (∫z in ball (0:E₂) R,Real.exp (s*|orientedMicroscopicP (S (ψ n)) (T (ψ n)) (c (ψ n)) z|))≤A
  q_area : ∀ R>0,
    (∀ᶠ n in atTop,IntegrableOn
      (fun z=>|orientedMicroscopicQ (S (ψ n)) (T (ψ n)) (c (ψ n)) z-qInf|) (ball 0 R))∧
      Tendsto (fun n=>∫z in ball (0:E₂) R,
        |orientedMicroscopicQ (S (ψ n)) (T (ψ n)) (c (ψ n)) z-qInf|) atTop (𝓝 0)
  q_line : ∀ R>0,∀ e:E₂,‖e‖=1→
    (∀ᶠ n in atTop,IntegrableOn (fun y:ℝ=>
      |orientedMicroscopicQ (S (ψ n)) (T (ψ n)) (c (ψ n)) (y•e)-qInf|) (Ioo (-R) R))∧
      Tendsto (fun n=>∫y in Ioo (-R) R,
        |orientedMicroscopicQ (S (ψ n)) (T (ψ n)) (c (ψ n)) (y•e)-qInf|) atTop (𝓝 0)
  q_exponential : ∀ R>0,∀ s≥0,∃ D≥0,∃ A B:ℝ,∀ᶠ n in atTop,
      (∀z∈ball (0:E₂) R,-D≤orientedMicroscopicQ (S (ψ n)) (T (ψ n)) (c (ψ n)) z)∧
      (IntegrableOn (fun z=>Real.exp (s*|orientedMicroscopicQ (S (ψ n)) (T (ψ n)) (c (ψ n)) z|)) (ball 0 R)∧
        (∫z in ball (0:E₂) R,Real.exp (s*|orientedMicroscopicQ (S (ψ n)) (T (ψ n)) (c (ψ n)) z|))≤A)∧
      ∀ e:E₂,‖e‖=1→
        IntegrableOn (fun t:ℝ=>Real.exp (s*|orientedMicroscopicQ (S (ψ n)) (T (ψ n)) (c (ψ n)) (t•e)|)) (Ioo (-R) R)∧
        (∫t in Ioo (-R) R,Real.exp (s*|orientedMicroscopicQ (S (ψ n)) (T (ψ n)) (c (ψ n)) (t•e)|))≤B
  potential : ∀ R>0,∀ s>0,
    (∀ᶠ n in atTop,MemLp (orientedMicroscopicPotential (S (ψ n)) (T (ψ n)) (c (ψ n)))
      (ENNReal.ofReal s) (volume.restrict (ball 0 R)))∧
      Tendsto (fun n=>lpNorm (orientedMicroscopicPotential (S (ψ n)) (T (ψ n)) (c (ψ n)))
        (ENNReal.ofReal s) (volume.restrict (ball 0 R))) atTop (𝓝 0)
  left_trace : ∀ R>0,
    (∀ᶠ n in atTop,IntegrableOn (fun y=>
      |Real.exp (orientedMicroscopicOrbitQ (S (ψ n)) (T (ψ n)) (c (ψ n)) (0,y))-Real.exp qInf|) (Ioo (-R) R))∧
      Tendsto (fun n=>∫y in Ioo (-R) R,
        |Real.exp (orientedMicroscopicOrbitQ (S (ψ n)) (T (ψ n)) (c (ψ n)) (0,y))-Real.exp qInf|) atTop (𝓝 0)

/-- A common subsequence for (6.14)--(6.15) from the already
established same-centre estimates. Q is selected first, followed
by the vanishing-gradient P extraction on that sequence. -/
theorem exists_orientedMicroscopic_common_limit
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(c:ℕ→ℝ)
    {a b u v C Λ:ℝ}(ha:0<a)(hab:a≤b)(hb:b<Real.pi)(hu:a<u)(hv:v<b)
    (hc:∀n,c n∈Icc u v)(hΛ:0<Λ)(hS:∀n,(S n).Λ=Λ)
    (hlim:Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0))
    (hBound:∀n,(∫p in microscopicRect (S n) (c n) a b 2,microscopicWeight p.2*
      (|microscopicP (S n) (T n) (c n) (microscopicEuclidean p)|+
        |microscopicQ (S n) (T n) (c n) (microscopicEuclidean p)|))≤C)
    (hSource:∀n,(∫p in microscopicRect (S n) (c n) a b 2,microscopicWeight p.2*
      microscopicSource (S n) (T n) (c n) (microscopicEuclidean p))≤C*((S n).μ*Real.pi)^2)
    (hLog:∀r≥0,∃ M≥0,∀ᶠ n in atTop,microscopicLocalLog (S n) (T n) (c n) r≤M):
    ∃ψ pInf qInf,OrientedMicroscopicCommonLimit S T c ψ pInf qInf:=by
  let P:ℕ→E₂→ℝ:=fun n=>orientedMicroscopicP (S n) (T n) (c n)
  let Q:ℕ→E₂→ℝ:=fun n=>orientedMicroscopicQ (S n) (T n) (c n)
  obtain ⟨φ,hφ,qInf,HQ⟩:=orientedMicroscopicQ_constant_limit S T c ha hab hb hu hv hc hlim hBound hSource
  have hLocal(R:ℝ)(hR:0<R):∃ M≥0,∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (P (φ n)) (ball 0 (4*R))∧(∫z in ball (0:E₂) R,|P (φ n) z|)≤M:=by
    obtain ⟨M,hM,H⟩:=orientedMicroscopicP_local_bounds S T c ha hb hu hv hc hlim hLog hR
    exact ⟨M,hM,hφ.tendsto_atTop.eventually H⟩
  have hEnergy(R:ℝ)(hR:0<R):
      Tendsto (fun n=>diskDirichletEnergy (P (φ n)) 0 R) atTop (𝓝 0):=
    (orientedMicroscopicP_disk_energy_zero S T c ha hab hb hu hv hc hlim hBound hSource hR).comp
      hφ.tendsto_atTop
  obtain ⟨χ,hχ,pInf,HP⟩:=exists_vanishing_gradient_constant_limit (fun n=>P (φ n)) hLocal hEnergy
  let ψ:=φ∘χ
  have hψ:StrictMono ψ:=hφ.comp hχ
  have HE(R:ℝ)(hR:0<R)(s:ℝ)(hs:0≤s):
      ∃D≥0,∃ A B:ℝ,∀ᶠ n in atTop,
        (∀z∈ball (0:E₂) R,-D≤Q (ψ n) z)∧
        (IntegrableOn (fun z=>Real.exp (s*|Q (ψ n) z|)) (ball 0 R)∧
          (∫z in ball (0:E₂) R,Real.exp (s*|Q (ψ n) z|))≤A)∧
        ∀ e:E₂,‖e‖=1→
          IntegrableOn (fun t:ℝ=>Real.exp (s*|Q (ψ n) (t•e)|)) (Ioo (-R) R)∧
          (∫t in Ioo (-R) R,Real.exp (s*|Q (ψ n) (t•e)|))≤B:=by
    obtain ⟨D,hD,A,B,H⟩:=orientedMicroscopicQ_exponential_bounds S T c ha hab hb hu hv hc hlim hBound hSource hR hs
    exact ⟨D,hD,A,B,hψ.tendsto_atTop.eventually H⟩
  have Hline(R:ℝ)(hR:0<R)(e:E₂)(he:‖e‖=1):
      (∀ᶠ n in atTop,IntegrableOn (fun y:ℝ=>|Q (ψ n) (y•e)-qInf|) (Ioo (-R) R))∧
      Tendsto (fun n=>∫y in Ioo (-R) R,|Q (ψ n) (y•e)-qInf|) atTop (𝓝 0):=by
    obtain ⟨I,H⟩:=(HQ R hR).2.2 e he
    exact ⟨hχ.tendsto_atTop.eventually I,H.comp hχ.tendsto_atTop⟩
  refine ⟨ψ,pInf,qInf,⟨hψ,fun R hR=>(HP R hR).1,fun R hR=>(HP R hR).2,
    ?_,Hline,HE,?_,?_⟩⟩
  · intro R hR
    exact ⟨hχ.tendsto_atTop.eventually (HQ R hR).1,(HQ R hR).2.1.comp hχ.tendsto_atTop⟩
  · intro R hR s hs
    have hMP(r:ℝ)(hr:0<r):∃A:ℝ,∀ᶠ n in atTop,
        Integrable (fun z=>Real.exp (r*|P (ψ n) z|)) (volume.restrict (ball (0:E₂) R))∧
        (∫z, Real.exp (r*|P (ψ n) z|) ∂volume.restrict (ball (0:E₂) R))≤A:=
      (HP R hR).2 r hr.le
    have hMQ(r:ℝ)(hr:0<r):∃B:ℝ,∀ᶠ n in atTop,
        Integrable (fun z=>Real.exp (r*|Q (ψ n) z|)) (volume.restrict (ball (0:E₂) R))∧
        (∫z, Real.exp (r*|Q (ψ n) z|) ∂volume.restrict (ball (0:E₂) R))≤B:=by
      obtain ⟨D,hD,A,B,H⟩:=HE R hR r hr.le
      exact ⟨A,H.mono fun _ h=>h.2.1⟩
    have H:=microscopicScaledPotential_lp_zero (μ:=volume.restrict (ball (0:E₂) R))
      (fun n=>(S (ψ n)).μ*Real.pi) hΛ hs (fun n=>mul_pos (S (ψ n)).μ_pos Real.pi_pos)
      (hlim.comp hψ.tendsto_atTop) (fun n=>P (ψ n)) (fun n=>Q (ψ n))
      (fun n=>orientedP_measurable (S (ψ n)) (T (ψ n)) (c (ψ n)))
      (fun n=>orientedQ_measurable (S (ψ n)) (T (ψ n)) (c (ψ n))) hMP hMQ
    have E:microscopicScaledPotential (fun n=>(S (ψ n)).μ*Real.pi) Λ (fun n=>P (ψ n)) (fun n=>Q (ψ n))=
        fun n=>orientedMicroscopicPotential (S (ψ n)) (T (ψ n)) (c (ψ n)):=by
      funext n z
      rw [orientedMicroscopicPotential_eq,hS]
      rfl
    rwa [E] at H
  · intro R hR
    let q:ℕ→ℝ→ℝ:=fun n y=>orientedMicroscopicOrbitQ (S (ψ n)) (T (ψ n)) (c (ψ n)) (0,y)
    let μ:Measure ℝ:=volume.restrict (Ioo (-R) R)
    let _ : IsFiniteMeasure μ:=⟨by simp [μ,Real.volume_Ioo]⟩
    have hq(n:ℕ):Measurable (q n):=
      (orientedMicroscopicOrbitQ_measurable (S (ψ n)) (T (ψ n)) (c (ψ n))).comp
        (measurable_const.prodMk measurable_id)
    have eq(n:ℕ)(y:ℝ):Q (ψ n) (y•stdBasis 1)=q n y:=by rw [microscopic_left_line];rfl
    have L:=Hline R hR (stdBasis 1) (norm_stdBasis 1)
    simp only [eq] at L
    obtain ⟨D,hD,A,B,H⟩:=HE R hR 2 (by norm_num)
    have hM:∀ᶠ n in atTop,Integrable (fun y=>Real.exp (2*q n y)) μ∧
        (∫y,Real.exp (2*q n y) ∂μ)≤B:=by
      filter_upwards [H] with n hn
      have Habs:=hn.2.2 (stdBasis 1) (norm_stdBasis 1)
      simp only [eq] at Habs
      have hle(y:ℝ):Real.exp (2*q n y)≤Real.exp (2*|q n y|):=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
      have hi:Integrable (fun y=>Real.exp (2*q n y)) μ:=by
        apply Habs.1.mono' (Real.measurable_exp.comp (measurable_const.mul (hq n))).aestronglyMeasurable
        filter_upwards with y
        change ‖Real.exp (2*q n y)‖≤Real.exp (2*|q n y|)
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact hle y
      exact ⟨hi,(integral_mono hi Habs.1 hle).trans Habs.2⟩
    exact microscopicExp_trace_L1 q qInf hq L.1 L.2 hM

/-- The eventual finite left-boundary exponential integral used
by the next lapse estimate, with the closed interval recovered
by equality of the restricted Lebesgue measures. -/
theorem OrientedMicroscopicCommonLimit.left_exp_integral_bound
    {S:ℕ→Space}{T:∀n,GlobalTwist (S n)}{c:ℕ→ℝ}{ψ:ℕ→ℕ}{pInf qInf:ℝ}
    (D:OrientedMicroscopicCommonLimit S T c ψ pInf qInf) {R:ℝ}(hR:0<R):
    ∃ B:ℝ,∀ᶠ n in atTop,
      IntegrableOn (fun y=>Real.exp (orientedMicroscopicOrbitQ (S (ψ n)) (T (ψ n)) (c (ψ n)) (0,y))) (Icc (-R) R)∧
      (∫y in Icc (-R) R,Real.exp (orientedMicroscopicOrbitQ (S (ψ n)) (T (ψ n)) (c (ψ n)) (0,y)))≤B:=by
  obtain ⟨C,hC,A,B,H⟩:=D.q_exponential R hR 1 zero_le_one
  refine ⟨B,?_⟩
  filter_upwards [H] with n hn
  let q:ℝ→ℝ:=fun y=>orientedMicroscopicOrbitQ (S (ψ n)) (T (ψ n)) (c (ψ n)) (0,y)
  have hq:Measurable q:=
    (orientedMicroscopicOrbitQ_measurable (S (ψ n)) (T (ψ n)) (c (ψ n))).comp
      (measurable_const.prodMk measurable_id)
  have Habs:IntegrableOn (fun y=>Real.exp |q y|) (Ioo (-R) R)∧
      (∫y in Ioo (-R) R,Real.exp |q y|)≤B:=by
    simpa only [one_mul,microscopic_left_line,q,orientedMicroscopicOrbitQ] using
      hn.2.2 (stdBasis 1) (norm_stdBasis 1)
  have hle(y:ℝ):Real.exp (q y)≤Real.exp |q y|:=Real.exp_le_exp.mpr (le_abs_self _)
  have hi:IntegrableOn (fun y=>Real.exp (q y)) (Ioo (-R) R):=by
    apply Habs.1.mono' (Real.measurable_exp.comp hq).aestronglyMeasurable
    filter_upwards with y
    change ‖Real.exp (q y)‖≤Real.exp |q y|
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact hle y
  have hEq:volume.restrict (Ioo (-R) R)=volume.restrict (Icc (-R) R):=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hB:(∫y in Ioo (-R) R,Real.exp (q y))≤B:=(integral_mono hi Habs.1 hle).trans Habs.2
  change IntegrableOn (fun y=>Real.exp (q y)) (Icc (-R) R)∧(∫y in Icc (-R) R,Real.exp (q y))≤B
  exact ⟨by simpa only [IntegrableOn,←hEq] using hi,by simpa only [←hEq] using hB⟩

/-- The actual good-centre construction supplies every estimate
used by the common subsequence, for the fixed cosmological
constant and nonzero spin of the global sequence. -/
theorem microscopic_sequence_common_limit {Λ J a b u v:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(ha:0<a)(hab:a≤b)(hb:b<Real.pi)
    (hu:a<u)(huv:u<v)(hv:v<b)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))
    (hS:∀n,(S n).Λ=Λ)(hT:∀n,(T n).J=J)
    (hlim:Tendsto (fun n=>(S n).μ*Real.pi) atTop (𝓝 0)):
    ∃ c:ℕ→ℝ,(∀n,c n∈Icc u v)∧
      ∃ψ pInf qInf,OrientedMicroscopicCommonLimit S T c ψ pInf qInf:=by
  obtain ⟨C,hC,c,hc,hBound,hSource,hLocal⟩:=
    microscopic_sequence_centres hΛ hJ ha hab hb hu huv hv S T hS hT hlim
  refine ⟨c,hc,exists_orientedMicroscopic_common_limit S T c ha hab hb hu hv hc hΛ hS hlim hBound hSource ?_⟩
  intro r hr
  exact ⟨(1+r^2)*C,by positivity,(hLocal r hr).1⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
