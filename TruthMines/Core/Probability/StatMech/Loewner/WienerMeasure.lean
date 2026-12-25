module

public import TruthMines.Core.Probability.StatMech.Loewner.KolmogorovContinuity
public import TruthMines.Core.Probability.StatMech.Loewner.PathSpace
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Existence of Brownian motion and Wiener measure

Mathlib defines Brownian motion (`ProbabilityTheory.IsBrownianReal`). Here its existence is proved
(`exists_isBrownianReal`), and `wienerMeasure` is the law of its path as a measure on `C(ℝ≥0, ℝ)`.

1. For independent standard Gaussian variables indexed by a Hilbert basis of `L²(ℝ)`, there is a
   linear isometry `T` of `L²(ℝ)` into `L²(P)` such that `T f` is Gaussian with mean `0` and
   variance `‖f‖²` (`exists_isonormal`).
2. The process `t ↦ T 1_{[0, t]}` is Gaussian with covariance `min s t`, so it is a pre-Brownian
   motion. Since `E |B_s - B_t| ^ 4 = c |s - t| ^ 2`, Kolmogorov's criterion gives a continuous
   modification.
3. `hasLaw_wienerMeasure_iff`: a random continuous path has the law `wienerMeasure` if and only if
   it is a Brownian motion.

Another construction in Lean is in R. Degenne et al., *Brownian motion*,
<https://github.com/RemyDegenne/brownian-motion>, which uses Kolmogorov's extension theorem and a
chaining proof of the continuity criterion. The proof here is independent of it.

Reference: D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer, 1999,
Sections I.1 to I.3.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

/-! ## The isonormal Gaussian process -/

section Isonormal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The characteristic function of a square-integrable random variable is Lipschitz with respect to
the `L²` norm. -/
theorem norm_charFun_map_sub_le (f g : Lp ℝ 2 P) (u : ℝ) :
    ‖charFun (P.map f) u - charFun (P.map g) u‖ ≤ |u| * ‖f - g‖ := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hg := (Lp.stronglyMeasurable g).measurable
  have hint {h : Ω → ℝ} (hh : Measurable h) :
      Integrable (fun ω ↦ Complex.exp (u * h ω * Complex.I)) P := by
    refine Integrable.of_bound (C := 1) (by fun_prop) (Eventually.of_forall fun ω ↦ ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hfg : Integrable (fun ω ↦ f ω - g ω) P :=
    ((Lp.memLp f).integrable one_le_two).sub ((Lp.memLp g).integrable one_le_two)
  rw [charFun_apply_real, charFun_apply_real, integral_map hf.aemeasurable (by fun_prop),
    integral_map hg.aemeasurable (by fun_prop), ← integral_sub (hint hf) (hint hg)]
  calc ‖∫ ω, (Complex.exp (u * f ω * Complex.I) - Complex.exp (u * g ω * Complex.I)) ∂P‖
      ≤ ∫ ω, |u| * ‖f ω - g ω‖ ∂P := by
        refine norm_integral_le_of_norm_le (hfg.norm.const_mul _) (Eventually.of_forall fun ω ↦ ?_)
        have h1 : Complex.exp (u * f ω * Complex.I) - Complex.exp (u * g ω * Complex.I) =
            Complex.exp ((u * g ω : ℝ) * Complex.I) *
              (Complex.exp (Complex.I * (u * (f ω - g ω) : ℝ)) - 1) := by
          rw [mul_sub, ← Complex.exp_add, mul_one]
          congr 2 <;> push_cast <;> ring
        rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
        rw [norm_mul, Real.norm_eq_abs u]
    _ = |u| * (eLpNorm (fun ω ↦ f ω - g ω) 1 P).toReal := by
        rw [integral_const_mul, eLpNorm_one_eq_lintegral_enorm hfg.aestronglyMeasurable,
          integral_norm_eq_lintegral_enorm hfg.aestronglyMeasurable]
    _ ≤ |u| * ‖f - g‖ := by
        rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub f g)]
        gcongr
        · exact ((Lp.memLp f).sub (Lp.memLp g)).eLpNorm_ne_top
        · exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two

/-- **The isonormal Gaussian process**: every real Hilbert space `H` has a linear isometry into the
space `L²(P)` of a probability space such that all values are centred Gaussian variables. -/
theorem exists_isonormal (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T : H →ₗᵢ[ℝ] Lp ℝ 2 P), ∀ f, P.map (T f) = gaussianReal 0 (‖f‖₊ ^ 2) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  obtain ⟨Ω, _, P, ξ, hξm, hξ, hind, hP⟩ := exists_iid w (gaussianReal 0 1)
  have hL2 (i : w) : MemLp (ξ i) 2 P := (hξ i).hasGaussianLaw.memLp_two
  let v (i : w) : Lp ℝ 2 P := (hL2 i).toLp
  have hmean (i : w) : ∫ ω, ξ i ω ∂P = 0 := by
    rw [(hξ i).integral_eq, integral_id_gaussianReal]
  have hinner (i j : w) : ⟪v i, v j⟫ = ∫ ω, ξ i ω * ξ j ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hL2 i).coeFn_toLp, (hL2 j).coeFn_toLp] with ω h1 h2
    simp [v, h1, h2, mul_comm]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner]
    split_ifs with hij
    · subst hij
      have h1 := (hξ i).variance_eq
      rw [variance_id_gaussianReal, variance_eq_sub (hL2 i), hmean] at h1
      simpa [sq] using h1
    · have h1 := (hind.indepFun hij).integral_mul_eq_mul_integral
        (hξm i).aestronglyMeasurable (hξm j).aestronglyMeasurable
      simpa [hmean] using h1
  let T : H →ₗᵢ[ℝ] Lp ℝ 2 P :=
    hv.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  have hTb (i : w) : T (b i) = v i := by
    have h1 : T (b i) = hv.orthogonalFamily.linearIsometry (b.repr (b i)) := rfl
    rw [h1, b.repr_self]
    refine (hv.orthogonalFamily.linearIsometry_apply_single (1 : ℝ)).trans ?_
    simp
  refine ⟨Ω, _, P, hP, T, fun f ↦ Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  rw [charFun_gaussianReal]
  -- finite linear combinations of the basis
  have hfin (s : Finset w) (c : w → ℝ) :
      charFun (P.map (T (∑ i ∈ s, c i • b i))) u =
        Complex.exp (-((‖∑ i ∈ s, c i • b i‖ ^ 2 : ℝ) : ℂ) * u ^ 2 / 2) := by
    have h1 : (T (∑ i ∈ s, c i • b i) : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ i ∈ s, c i * ξ i ω := by
      rw [map_sum]
      refine (Lp.coeFn_finsetSum _ _).trans ?_
      have h2 : ∀ᵐ ω ∂P, ∀ i ∈ s, (T (c i • b i) : Ω → ℝ) ω = c i * ξ i ω := by
        refine (ae_ball_iff s.countable_toSet).2 fun i _ ↦ ?_
        rw [map_smul, hTb]
        filter_upwards [Lp.coeFn_smul (c i) (v i), (hL2 i).coeFn_toLp] with ω h3 h4
        rw [h3, Pi.smul_apply, h4, smul_eq_mul]
      filter_upwards [h2] with ω h3
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl h3
    have h2 : iIndepFun (fun i ω ↦ c i * ξ i ω) P :=
      hind.comp (fun i x ↦ c i * x) fun i ↦ by fun_prop
    rw [Measure.map_congr h1,
      (h2.restrict s).charFun_map_fun_finsetSum_eq_prod fun i _ ↦ by fun_prop]
    have h3 : ‖∑ i ∈ s, c i • b i‖ ^ 2 = ∑ i ∈ s, c i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
      simp [sq]
    rw [h3, show -((∑ i ∈ s, c i ^ 2 : ℝ) : ℂ) * u ^ 2 / 2 = ∑ i ∈ s, -((c i : ℂ) * u) ^ 2 / 2 by
      push_cast
      rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring, Complex.exp_sum]
    have h4 (i : w) : charFun (P.map fun ω ↦ c i * ξ i ω) u =
        Complex.exp (-((c i : ℂ) * u) ^ 2 / 2) := by
      rw [charFun_map_mul_comp (hξm i).aemeasurable, (hξ i).map_eq, charFun_gaussianReal]
      congr 1
      push_cast
      ring
    rw [Finset.prod_apply]
    exact Finset.prod_congr rfl fun i _ ↦ h4 i
  -- pass to the limit
  have hsum : Tendsto (fun s : Finset w ↦ ∑ i ∈ s, b.repr f i • b i) atTop (𝓝 f) := b.hasSum_repr f
  have h1 : Tendsto (fun s : Finset w ↦
      charFun (P.map (T (∑ i ∈ s, b.repr f i • b i))) u) atTop (𝓝 (charFun (P.map (T f)) u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ norm_charFun_map_sub_le _ _ u) ?_
    have := (tendsto_iff_norm_sub_tendsto_zero.1 ((T.continuous.tendsto f).comp hsum)).const_mul |u|
    simpa using this
  have h2 : Tendsto (fun s : Finset w ↦ Complex.exp
      (-((‖∑ i ∈ s, b.repr f i • b i‖ ^ 2 : ℝ) : ℂ) * u ^ 2 / 2)) atTop
      (𝓝 (Complex.exp (-((‖f‖ ^ 2 : ℝ) : ℂ) * u ^ 2 / 2))) := by
    have h3 : Continuous fun g : H ↦ Complex.exp (-((‖g‖ ^ 2 : ℝ) : ℂ) * u ^ 2 / 2) := by
      fun_prop
    exact (h3.tendsto f).comp hsum
  refine (tendsto_nhds_unique (h1.congr fun s ↦ hfin s _) h2).trans ?_
  congr 1
  push_cast
  ring

end Isonormal

/-! ## Brownian motion -/

/-- The finite-dimensional laws of Brownian motion are the laws of a process whose sample functions
are measurable. This is a pre-Brownian motion without any continuity of the paths. -/
private theorem exists_isPreBrownianReal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
      (∀ t, Measurable (X t)) ∧ IsPreBrownianReal X P := by
  classical
  obtain ⟨Ω, _, P, hP, T, hT⟩ := exists_isonormal (Lp ℝ 2 (volume : Measure ℝ))
  have hfin (t : ℝ≥0) : volume (Set.Icc 0 (t : ℝ)) ≠ ∞ := by simp
  let e (t : ℝ≥0) : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 measurableSet_Icc (hfin t) (1 : ℝ)
  have he (s t : ℝ≥0) (hst : s ≤ t) : ⟪e s, e t⟫ = s := by
    have h1 : Set.Icc 0 (s : ℝ) ∩ Set.Icc 0 (t : ℝ) = Set.Icc 0 (s : ℝ) :=
      Set.inter_eq_left.2 (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.2 hst))
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Icc measurableSet_Icc
      (hfin s) (hfin t), h1]
    simp
  have hm (f : Lp ℝ 2 (volume : Measure ℝ)) : Measurable (T f) :=
    (Lp.stronglyMeasurable _).measurable
  have hlaw (f : Lp ℝ 2 (volume : Measure ℝ)) : HasLaw (T f) (gaussianReal 0 (‖f‖₊ ^ 2)) P :=
    ⟨(hm f).aemeasurable, hT f⟩
  refine ⟨Ω, _, P, fun t ↦ T (e t), fun t ↦ hm _,
    IsGaussianProcess.isPreBrownianReal_of_covariance ⟨fun I ↦ ⟨?_, ?_⟩⟩ (fun t ↦ ?_)
      fun s t hst ↦ ?_⟩
  · exact (Measurable.of_eval fun i : I ↦ hm (e i)).aemeasurable
  · refine isGaussian_of_map_eq_gaussianReal fun L ↦
      ⟨0, ‖∑ i : I, L (Pi.single i 1) • e i‖₊ ^ 2, ?_⟩
    have h0 : Measurable fun ω ↦ I.restrict fun t ↦ T (e t) ω :=
      Measurable.of_eval fun i : I ↦ hm (e i)
    rw [← hT, Measure.map_map L.continuous.measurable h0, map_sum]
    refine Measure.map_congr ?_
    have h1 : ∀ᵐ ω ∂P, ∀ i : I, (T (L (Pi.single i 1) • e i) : Ω → ℝ) ω =
        L (Pi.single i 1) * T (e i) ω := by
      refine ae_all_iff.2 fun i ↦ ?_
      rw [map_smul]
      exact Lp.coeFn_smul _ _
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i : I ↦ T (L (Pi.single i 1) • e i), h1]
      with ω h2 h3
    rw [h2, Finset.sum_apply, Finset.sum_congr rfl fun i _ ↦ h3 i]
    simp only [Function.comp_apply]
    conv_lhs => rw [← Finset.univ_sum_single (I.restrict fun t ↦ T (e t) ω), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rfl
  · rw [(hlaw _).integral_eq, integral_id_gaussianReal]
  · have h1 (t : ℝ≥0) : ∫ ω, T (e t) ω ∂P = 0 := by
      rw [(hlaw _).integral_eq, integral_id_gaussianReal]
    rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), h1, zero_mul, sub_zero, ← he s t hst,
      ← T.inner_map_map, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [mul_comm]

/-- The increments of a pre-Brownian motion satisfy the Kolmogorov condition:
`E |B_s - B_t| ^ 4 = c |s - t| ^ 2`, where `c` is the fourth moment of a standard Gaussian. -/
private theorem exists_isKolmogorovProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (hm : ∀ t, Measurable (X t)) :
    ∃ M : ℝ≥0, IsKolmogorovProcess X P 4 2 M := by
  have hM : ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(gaussianReal 0 1) < ∞ := by
    have h1 := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).eLpNorm_lt_top
    have h2 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by simp) (by simp) h1
    simpa using h2
  refine ⟨(∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(gaussianReal 0 1)).toNNReal,
    .mk_of_secondCountableTopology hm (fun s t ↦ ?_) (by norm_num) (by norm_num)⟩
  rw [ENNReal.coe_toNNReal hM.ne]
  have h1 : ∫⁻ ω, edist (X s ω) (X t ω) ^ (4 : ℝ) ∂P =
      ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(gaussianReal 0 (nndist s t)) := by
    have h2 : P.map (X s - X t) = gaussianReal 0 (nndist s t) := (hX.hasLaw_sub s t).map_eq
    rw [← h2, lintegral_map (by fun_prop) (by fun_prop)]
    simp [edist_eq_enorm_sub]
  have h2 : gaussianReal 0 (nndist s t) = (gaussianReal 0 1).map (√(nndist s t) * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  rw [h1, h2, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [enorm_mul]
  have h3 : ‖√(nndist s t : ℝ)‖ₑ ^ (4 : ℝ) = edist s t ^ (2 : ℝ) := by
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), edist_dist, ← coe_nndist,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity)]
    norm_num
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num), h3]
  rw [lintegral_const_mul _ (by fun_prop), mul_comm]

/-- **Existence of Brownian motion**: there is a process on a probability space with measurable
values, with continuous paths, and with the finite-dimensional laws of Brownian motion. -/
theorem exists_isBrownianReal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      (∀ t, Measurable (B t)) ∧ (∀ ω, Continuous (B · ω)) ∧ IsBrownianReal B P := by
  obtain ⟨Ω, _, P, X, hXm, hX⟩ := exists_isPreBrownianReal
  obtain ⟨M, hM⟩ := exists_isKolmogorovProcess hX hXm
  obtain ⟨B, hB, hBc, hBX⟩ := exists_continuous_modification hM one_lt_two
  exact ⟨Ω, _, P, B, hB, hBc, hX.congr fun t ↦ (hBX t).symm, Eventually.of_forall hBc⟩

/-! ## Wiener measure -/

theorem exists_wienerMeasure :
    ∃ μ : Measure C(ℝ≥0, ℝ), IsBrownianReal (fun t (f : C(ℝ≥0, ℝ)) ↦ f t) μ := by
  obtain ⟨Ω, _, P, B, hBm, hBc, hB⟩ := exists_isBrownianReal
  let W (ω : Ω) : C(ℝ≥0, ℝ) := ⟨fun t ↦ B t ω, hBc ω⟩
  have hW : Measurable W := ContinuousMap.measurable_iff_eval.2 hBm
  refine ⟨P.map W, ⟨fun I ↦ ⟨(measurable_restrict_continuousMap I).aemeasurable, ?_⟩⟩,
    Eventually.of_forall fun f ↦ f.continuous⟩
  rw [Measure.map_map (measurable_restrict_continuousMap I) hW]
  exact (hB.hasLaw I).map_eq

/-- **Wiener measure**: the law of the path of a Brownian motion, as a measure on the space
`C(ℝ≥0, ℝ)` of continuous functions with its Borel `σ`-algebra. -/
noncomputable def wienerMeasure : Measure C(ℝ≥0, ℝ) := exists_wienerMeasure.choose

theorem isBrownianReal_wienerMeasure :
    IsBrownianReal (fun t (f : C(ℝ≥0, ℝ)) ↦ f t) wienerMeasure :=
  exists_wienerMeasure.choose_spec

instance : IsProbabilityMeasure wienerMeasure :=
  isBrownianReal_wienerMeasure.isGaussianProcess.isProbabilityMeasure

/-- A random continuous path has the law `wienerMeasure` if and only if it is a Brownian motion. -/
theorem hasLaw_wienerMeasure_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : Ω → C(ℝ≥0, ℝ)} (hW : AEMeasurable W P) :
    HasLaw W wienerMeasure P ↔ IsBrownianReal (fun t ω ↦ W ω t) P := by
  constructor
  · intro h
    refine ⟨⟨fun I ↦ ?_⟩, Eventually.of_forall fun ω ↦ (W ω).continuous⟩
    exact (isBrownianReal_wienerMeasure.hasLaw I).comp h
  · intro h
    refine ⟨hW, ?_⟩
    have : IsProbabilityMeasure P := h.isGaussianProcess.isProbabilityMeasure
    refine measure_continuousMap_ext fun I ↦ ?_
    rw [(isBrownianReal_wienerMeasure.hasLaw I).map_eq,
      AEMeasurable.map_map_of_aemeasurable (measurable_restrict_continuousMap I).aemeasurable hW]
    exact (h.hasLaw I).map_eq

end TruthMines.Core.Probability.StatMech
