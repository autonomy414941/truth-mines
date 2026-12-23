module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTimeSemigroup
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SpectralGap

/-!
# Intrinsic scalar OS and physical-scale Wilson gap

The positive-time Hilbert space and time semigroup are constructed from
the limiting Schwinger data. Actual reflected Wilson moments and two
shifted-moment limits give the estimates on this same intrinsic space.
No limiting classical measure, positive subspace of it, or measured
time action is an input.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open Filter MeasureTheory
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader

private theorem selfInner_pow_of_symmetric {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →L[ℂ] H} (n : ℕ)
    (hs : (T ^ n).IsSymmetric) (x : H) :
    inner ℂ ((T ^ n) x) ((T ^ n) x) = inner ℂ x ((T ^ (n + n)) x) := by
  rw [pow_add]
  exact hs x ((T ^ n) x)

/-- A sufficient check for the physical norm transport input using three
actual reflected lattice integrals. The two shifted integrals use exactly
the given integer lag and its double, not separately rounded real times. -/
theorem wilson_norm_transport_of_reflected_triple {I : Type*} {l : Filter I} {N : ℕ}
    (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (n : I → ℕ) (F G : I → futureObservables (SUN N)) (c : ℝ)
    (hDouble : Tendsto (fun i => ∫ u, star ((F i).val (reflection u)) *
      (F i).val (translate (n i + n i : ℕ) u) ∂(μ i : Measure _)) l (𝓝 (c : ℂ)))
    (hUnshifted : Tendsto (fun i => ∫ u, star ((G i).val (reflection u)) *
      (G i).val u ∂(μ i : Measure _)) l (𝓝 (c : ℂ)))
    (hMixed : Tendsto (fun i => ∫ u, star ((G i).val (reflection u)) *
      (F i).val (translate (n i) u) ∂(μ i : Measure _)) l (𝓝 (c : ℂ))) :
    Tendsto (fun i =>
      ‖((measureStep (law i)).forward.transfer ^ n i) (localQ (law i) (F i)) -
        localQ (law i) (G i)‖) l (𝓝 0) := by
  let z i := ((measureStep (law i)).forward.transfer ^ n i) (localQ (law i) (F i))
  let w i := localQ (law i) (G i)
  apply PhysicalScaleLimit.norm_defect_of_three_gram_limits z w c
  · have h (i : I) : inner ℂ (z i) (z i) =
        inner ℂ (localQ (law i) (F i))
          (((measureStep (law i)).forward.transfer ^ (n i + n i)) (localQ (law i) (F i))) := by
      exact selfInner_pow_of_symmetric (n i)
        (((measureStep (law i)).forward.isSelfAdjoint_transfer.pow (n i)).isSymmetric)
        (localQ (law i) (F i))
    simpa only [h, localQ_temporal_inner] using hDouble
  · simpa only [w, localQ_inner] using hUnshifted
  · simpa only [w, z, localQ_temporal_inner] using hMixed


end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open Filter MeasureTheory
open scoped Topology NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

/-- Reflected approximation computed in the original ordering of the
commuting Wilson samples. Simultaneous cutoff permutation symmetry is used
below to identify this with the classical reversed OS adjoint. -/
def WilsonReflectedApproximation {I L : Type*} (l : Filter I) {N : ℕ}
    (S : I → Family L) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (s : I → PositiveWord L → futureObservables (SUN N)) : Prop :=
  ∀ x y, Tendsto (fun i =>
    S i (x.degree + y.degree) (Fin.append x.labels y.labels)
      (combineTests ((rotateTest x.degree timeFlip x.test).postcompCLM
        Complex.conjCLE.toContinuousLinearMap) y.test) -
    MeasureTheory.integral (μ i : Measure _) (fun conf =>
      star ((s i x).val (reflection conf)) * (s i y).val conf)) l (𝓝 0)

private theorem sampled_schwinger_pair_tendsto
    {I L : Type*} {l : Filter I} {S : I → Family L} {F : Family L}
    (hlim : PointwiseScaleConvergence S l F) (hPerm : ScalePermutationInvariant l S)
    {N : ℕ} (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (s : I → PositiveWord L → futureObservables (SUN N))
    (hSample : WilsonReflectedApproximation l S μ s)
    (p q : TestPolynomial L) :
    Tendsto (fun i => inner ℂ (localQ (law i) (realizePolynomial (s i) p))
      (localQ (law i) (realizePolynomial (s i) q))) l (𝓝 (schwingerPair F p q)) := by
  have hK (x y : PositiveWord L) :
      Tendsto (fun i => inner ℂ (localQ (law i) (s i x)) (localQ (law i) (s i y)))
        l (𝓝 (schwingerKernel F x y)) := by
    let f := combineTests ((rotateTest x.degree timeFlip x.test).postcompCLM
      Complex.conjCLE.toContinuousLinearMap) y.test
    have hK : Tendsto (fun i => S i (x.degree + y.degree) (Fin.append x.labels y.labels) f)
        l (𝓝 (schwingerKernel F x y)) := by
      apply (schwingerKernel_tendsto hlim x y).congr'
      filter_upwards [hPerm _ (Fin.append x.labels y.labels) f (reverseFirstBlock _ _)] with i hi
      rw [schwingerKernel, reflectedLabels_eq_comp, reflectedTestPair_eq_permutation]
      exact hi.symm
    simp only [localQ_inner]
    simpa only [sub_sub_cancel, sub_zero, f] using (hK.sub (hSample x y))
  simp only [realizePolynomial_map, realizePolynomial_inner_sum, schwingerPair_eq_sum, Finsupp.sum]
  exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
    tendsto_const_nhds.mul (hK x y)


/-- Convergence of the genuine reflected Wilson Gram coefficients,
tested only against the positive-time polynomial core. -/
def WilsonReflectedGramConvergence {I L : Type*} (l : Filter I) {F : Family L}
    {N : ℕ} (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (s : I → PositiveWord L → futureObservables (SUN N)) : Prop :=
  ∀ p r : TestPolynomial L,
    Tendsto (fun i => inner ℂ (localQ (law i) (realizePolynomial (s i) p))
      (localQ (law i) (realizePolynomial (s i) r))) l (𝓝 (schwingerPair F p r))

theorem reflection_positive_of_Wilson_reflected_gram
    {I L : Type*} {l : Filter I} [l.NeBot] {F : Family L} {N : ℕ}
    (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (s : I → PositiveWord L → futureObservables (SUN N))
    (hP : WilsonReflectedGramConvergence (F := F) l β μ law s) :
    ReflectionPositiveSchwinger F := by
  let q (i : I) (f : TestPolynomial L) := localQ (law i) (realizePolynomial (s i) f)
  refine ⟨?_, ?_⟩
  · intro p r
    have hC := (continuous_star.tendsto (schwingerPair F r p)).comp (hP r p)
    change Tendsto (fun i => star (inner ℂ (q i r) (q i p))) l
      (𝓝 (star (schwingerPair F r p))) at hC
    have hE : (fun i => star (inner ℂ (q i r) (q i p))) =ᶠ[l]
        (fun i => inner ℂ (q i p) (q i r)) :=
      Eventually.of_forall fun i => inner_conj_symm (q i p) (q i r)
    exact tendsto_nhds_unique (hC.congr' hE) (hP p r)
  · intro p
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      ((Complex.continuous_re.tendsto _).comp (hP p p))
      (Eventually.of_forall fun i => inner_self_nonneg (𝕜 := ℂ) (x := q i p))

/-- Hermitian reflection positivity follows for every polynomial made of
classical flat-boundary ordered tests. The cutoff samples are actual
finite-time-window gauge-invariant observables; a noncompact test is
not silently identified with a lattice cylinder. -/
theorem wilson_reflection_positive_schwinger_limit
    {I L : Type*} {l : Filter I} [l.NeBot] {S : I → Family L} {F : Family L}
    (hlim : PointwiseScaleConvergence S l F) (hPerm : ScalePermutationInvariant l S)
    {N : ℕ} (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (s : I → PositiveWord L → futureObservables (SUN N))
    (hSample : WilsonReflectedApproximation l S μ s) :
    ReflectionPositiveSchwinger F :=
  reflection_positive_of_Wilson_reflected_gram β μ law s
    (sampled_schwinger_pair_tendsto hlim hPerm β μ law s hSample)

/-- The two moving Wilson moments required at a physical delay. The
unshifted norm moment of the advanced test is supplied by the reflected
Gram limit. The doubled lag here is twice the same integer, not a
separately rounded physical time. -/
structure WilsonAdvancingMomentLimits {I L : Type*} (l : Filter I) (F : Family L)
    {N : ℕ} (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N)) (a : I → ℝ)
    (s : I → PositiveWord L → futureObservables (SUN N)) : Prop where
  mixed : ∀ (p : TestPolynomial L) (t : ℝ≥0),
    let w := advancePolynomial t p
    Tendsto (fun i => ∫ conf, star ((realizePolynomial (s i) w).val (reflection conf)) *
      (realizePolynomial (s i) p).val (translate ⌊(t : ℝ) / a i⌋₊ conf) ∂(μ i : Measure _))
      l (𝓝 (schwingerPair F w w))
  doubled : ∀ (p : TestPolynomial L) (t : ℝ≥0),
    let w := advancePolynomial t p
    Tendsto (fun i =>
      let n := ⌊(t : ℝ) / a i⌋₊
      ∫ conf, star ((realizePolynomial (s i) p).val (reflection conf)) *
        (realizePolynomial (s i) p).val (translate (n + n : ℕ) conf) ∂(μ i : Measure _))
      l (𝓝 (schwingerPair F w w))

/-- Measured Wilson comparison on the intrinsic OS state space; the
vectors are compared by scalar coefficients and norms, not subtracted
between distinct Hilbert spaces. -/
structure WilsonReflectedComparison {I L : Type*} (l : Filter I) {F : Family L}
    (d : ReflectedOSTimeData F) {N : ℕ} (β : I → ℝ)
    (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i)) (a : I → ℝ)
    (s : I → PositiveWord L → futureObservables (SUN N)) : Prop where
  coefficients : ∀ (p r : TestPolynomial L) (t : ℝ≥0),
    let q := FormDomain.quantize (schwingerForm F d.reflected)
    let Ω := intrinsicVacuum d
    Tendsto (fun i => connectedCorrelation (μ i) ⌊(t : ℝ) / a i⌋₊
      (realizePolynomial (s i) p) (realizePolynomial (s i) r)) l
      (𝓝 (inner ℂ (q p) (intrinsicT d t (q r)) - star (inner ℂ Ω (q p)) * inner ℂ Ω (q r)))
  centered_norms : ∀ (p : TestPolynomial L),
    let q := FormDomain.quantize (schwingerForm F d.reflected) p
    let vac := intrinsicVacuum d
    Tendsto (fun i =>
      let x := localQ (law i) (realizePolynomial (s i) p)
      let Ω := localQ (law i) (vacuumObservable (SUN N))
      ‖x - inner ℂ Ω x • Ω‖) l (𝓝 ‖q - inner ℂ vac q • vac‖)

abbrev WilsonIntrinsicComparison {I L : Type*} (l : Filter I) {F : Family L}
    (h : ScalarOsterwalderSchrader F) {N : ℕ} (β : I → ℝ)
    (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i)) (a : I → ℝ)
    (s : I → PositiveWord L → futureObservables (SUN N)) : Prop :=
  WilsonReflectedComparison l h.reflectedTimeData β μ law a s

theorem wilson_reflected_comparison_of_gram
    {I L : Type*} {l : Filter I} {F : Family L}
    (d : ReflectedOSTimeData F)
    {N : ℕ} (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i)) (a : I → ℝ)
    (s : I → PositiveWord L → futureObservables (SUN N))
    (hVac : ∀ i, s i (vacuumWord L) = vacuumObservable (SUN N))
    (hP : WilsonReflectedGramConvergence (F := F) l β μ law s)
    (hMoment : WilsonAdvancingMomentLimits l F μ a s) :
    WilsonReflectedComparison l d β μ law a s := by
  let Q (i : I) (f : TestPolynomial L) := localQ (law i) (realizePolynomial (s i) f)
  let q := FormDomain.quantize (schwingerForm F d.reflected)
  let Ω : TestPolynomial L := Finsupp.single (vacuumWord L) 1
  have hG (p r : TestPolynomial L) :
      Tendsto (fun i => inner ℂ (Q i p) (Q i r)) l (𝓝 (inner ℂ (q p) (q r))) := by
    have hInner : inner ℂ (q p) (q r) = schwingerPair F p r := by
      dsimp only [q]
      rw [FormDomain.inner_quantize]
      rfl
    rw [hInner]
    exact hP p r
  have hVac' (i : I) : Q i Ω = localQ (law i) (vacuumObservable (SUN N)) := by
    simp [Q, Ω, realizePolynomial_single, hVac]
  have hTransport (f : TestPolynomial L) (t : ℝ≥0) :
      Tendsto (fun i =>
        ‖((measureStep (law i)).forward.transfer ^ ⌊(t : ℝ) / a i⌋₊) (Q i f) -
          Q i (advancePolynomial t f)‖) l (𝓝 0) := by
    let w := advancePolynomial t f
    let c := (schwingerPair F w w).re
    have hr : (c : ℂ) = schwingerPair F w w := by
      apply Complex.ext
      · exact Complex.ofReal_re _
      · rw [Complex.ofReal_im, d.reflected.real_diagonal w]
    apply wilson_norm_transport_of_reflected_triple β μ law (fun i => ⌊(t : ℝ) / a i⌋₊)
      (fun i => realizePolynomial (s i) f) (fun i => realizePolynomial (s i) w) c
    · simpa only [hr, w] using hMoment.doubled f t
    · simpa only [hr, Q, localQ_inner] using hP w w
    · simpa only [hr, w] using hMoment.mixed f t
  refine ⟨?_, ?_⟩
  · intro f g t
    let z (i : I) := ((measureStep (law i)).forward.transfer ^ ⌊(t : ℝ) / a i⌋₊) (Q i g)
    have hc := PhysicalScaleLimit.centered_shifted_gram_limit Q q hG
      (Ω := Ω) (v := f) (w := g) (y := advancePolynomial t g) (z := z) (hTransport g t)
    have hLeft : (fun i => inner ℂ (Q i f) (z i) -
        star (inner ℂ (Q i Ω) (Q i f)) * inner ℂ (Q i Ω) (Q i g)) =
        (fun i => connectedCorrelation (μ i) ⌊(t : ℝ) / a i⌋₊
          (realizePolynomial (s i) f) (realizePolynomial (s i) g)) := by
      funext i
      rw [hVac' i]
      exact localQ_connectedCoefficient (law i) (realizePolynomial (s i) f)
        (realizePolynomial (s i) g) ⌊(t : ℝ) / a i⌋₊
    have hTime : q (advancePolynomial t g) = intrinsicT d t (q g) := (intrinsicT_q d t g).symm
    rw [hLeft, hTime] at hc
    exact hc
  · intro f
    have hc := PhysicalScaleLimit.centered_gram_norm_limit Q q hG Ω f
    simpa only [hVac', Ω, q, Q, intrinsicVacuum] using hc

/-- The intrinsic limit has the same physical rate, with the genuine
strongly continuous quantum time semigroup built from the Schwinger data. -/
structure WilsonReflectedOSResult {L : Type*} {F : Family L} (d : ReflectedOSTimeData F)
    (m : ℝ) : Prop where
  strongly_continuous : ∀ x, Continuous (fun t : ℝ≥0 => intrinsicT d t x)
  physical_gap : ∀ t : ℝ≥0,
    spectrum ℝ (vacuumRestriction (intrinsicT d t) (intrinsicVacuum d)) ⊆
      Set.Icc 0 (Real.exp (-m * (t : ℝ)))
  strict_transfer_bound : ∀ t : ℝ≥0, 0 < t →
    ‖vacuumRestriction (intrinsicT d t) (intrinsicVacuum d)‖ < 1
  no_zero_eigenvalue : ∀ t, Function.Injective (intrinsicT d t)

abbrev WilsonIntrinsicOSResult {L : Type*} {F : Family L} (h : ScalarOsterwalderSchrader F)
    (m : ℝ) : Prop := WilsonReflectedOSResult h.reflectedTimeData m

/-- The same physical gap under genuine reflected Gram convergence,
the two moving Wilson moment limits, and the stated scaled decay.
No full-test convergence, limiting measured realization, or geometric
Koopman time action is needed here. The other continuum axioms and
nontriviality are not inferred from the temporal decay estimate. -/
theorem wilson_reflected_gap_of_gram
    {I L : Type*} {l : Filter I} [l.NeBot]
    {F : Family L} (d : ReflectedOSTimeData F)
    {N : ℕ} (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (a : I → ℝ) (ha : ∀ i, 0 < a i) (ha0 : Tendsto a l (𝓝 0))
    (s : I → PositiveWord L → futureObservables (SUN N))
    (hVac : ∀ i, s i (vacuumWord L) = vacuumObservable (SUN N))
    (hP : WilsonReflectedGramConvergence (F := F) l β μ law s)
    (hMoment : WilsonAdvancingMomentLimits l F μ a s)
    (m : ℝ) (hm : 0 < m)
    (hDecay : ∀ f : TestPolynomial L, ∃ C : ℝ, ∀ᶠ i in l, ∀ n,
      ‖connectedCorrelation (μ i) n (realizePolynomial (s i) f) (realizePolynomial (s i) f)‖ ≤
        C * Real.exp (-m * (a i * n))) :
    WilsonReflectedOSResult d m ∧ WilsonReflectedComparison l d β μ law a s := by
  have hCompare := wilson_reflected_comparison_of_gram d β μ law a s hVac hP hMoment
  obtain ⟨h₀, hAdd, hPos, hCont, hΩunit, hΩ⟩ := intrinsic_time_semigroup_quantization d
  have hGap (t : ℝ≥0) :
      spectrum ℝ (vacuumRestriction (intrinsicT d t) (intrinsicVacuum d)) ⊆
        Set.Icc 0 (Real.exp (-m * (t : ℝ))) :=
    PhysicalScaleLimit.physical_gap_of_uniform_samples (intrinsicT d) h₀ hAdd
      (fun t => (hPos t).1) (intrinsicVacuum d) hΩunit hΩ
      (FormDomain.quantize (schwingerForm F d.reflected))
      (FormDomain.denseRange_quantize (schwingerForm F d.reflected)) a ha ha0
      (fun i f n => connectedCorrelation (μ i) n (realizePolynomial (s i) f) (realizePolynomial (s i) f))
      m (fun f t => hCompare.coefficients f f t) hDecay t
  refine ⟨⟨hCont, hGap, ?_, PhysicalScaleLimit.positive_time_semigroup_injective
    (intrinsicT d) h₀ hAdd (fun t => (hPos t).1) hCont⟩, hCompare⟩
  intro t ht
  let Ω := intrinsicVacuum d
  have hb := (real_spectrum_subset_iff_norm_le (vacuumRestriction (intrinsicT d t) Ω)
    ((hPos t).1.orthogonalProjectionOnto_comp (vacuumOrthogonal Ω))
    (Real.exp_pos _).le).mp (hGap t)
  have hneg : -m * (t : ℝ) < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hm) ht
  exact hb.trans_lt (Real.exp_lt_one_iff.mpr hneg)

/-- The original all-order scaling API, now factored through the
reflected Gram comparison shared with the collision-flat interface. -/
theorem wilson_lattice_scaling_to_OS_and_same_physical_gap
    {I L : Type*} {l : Filter I} [l.NeBot]
    {S : I → Family L} {F : Family L} (hlim : PointwiseScaleConvergence S l F)
    (hSchwinger : ScalarSchwingerScaleEstimates l S)
    {N : ℕ} (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (a : I → ℝ) (ha : ∀ i, 0 < a i) (ha0 : Tendsto a l (𝓝 0))
    (s : I → PositiveWord L → futureObservables (SUN N))
    (hVac : ∀ i, s i (vacuumWord L) = vacuumObservable (SUN N))
    (hSample : WilsonReflectedApproximation l S μ s)
    (hMoment : WilsonAdvancingMomentLimits l F μ a s)
    (m : ℝ) (hm : 0 < m)
    (hDecay : ∀ f : TestPolynomial L, ∃ C : ℝ, ∀ᶠ i in l, ∀ n,
      ‖connectedCorrelation (μ i) n (realizePolynomial (s i) f) (realizePolynomial (s i) f)‖ ≤
        C * Real.exp (-m * (a i * n))) :
    ∃ h : ScalarOsterwalderSchrader F,
      WilsonIntrinsicOSResult h m ∧ WilsonIntrinsicComparison l h β μ law a s := by
  let h : ScalarOsterwalderSchrader F := scalar_OS_of_scale_estimates hlim hSchwinger
    (wilson_reflection_positive_schwinger_limit hlim hSchwinger.permutations β μ law s hSample)
  have hP : WilsonReflectedGramConvergence (F := F) l β μ law s :=
    sampled_schwinger_pair_tendsto hlim hSchwinger.permutations β μ law s hSample
  exact ⟨h, wilson_reflected_gap_of_gram h.reflectedTimeData β μ law a ha ha0 s hVac
    hP hMoment m hm hDecay⟩

/-- Generator form of the inherited lower bound on the intrinsic vacuum
complement, with the derivative in the full physical Hilbert norm. -/
theorem WilsonIntrinsicOSResult.energy_form_lower_bound
    {L : Type*} {F : Family L} {h : ScalarOsterwalderSchrader F} {m : ℝ}
    (hGap : WilsonIntrinsicOSResult h m)
    (x : vacuumOrthogonal (intrinsicVacuum h.reflectedTimeData)) (y : FormDomain.PhysicalHilbert (schwingerForm F h.reflectedTimeData.reflected))
    (hd : Tendsto (fun t : ℝ =>
      ((t⁻¹ : ℝ) : ℂ) • ((x : FormDomain.PhysicalHilbert (schwingerForm F h.reflectedTimeData.reflected)) -
        intrinsicT h.reflectedTimeData t.toNNReal x)) (𝓝[>] 0) (𝓝 y)) :
    m * ‖(x : FormDomain.PhysicalHilbert (schwingerForm F h.reflectedTimeData.reflected))‖ ^ 2 ≤
      (inner ℂ (x : FormDomain.PhysicalHilbert (schwingerForm F h.reflectedTimeData.reflected)) y).re :=
  PhysicalScaleLimit.energy_form_bound_of_all_time_spectrum (intrinsicT h.reflectedTimeData) (intrinsicT_isPositive h.reflectedTimeData)
    (intrinsicVacuum h.reflectedTimeData) (intrinsicT_vacuum h.reflectedTimeData) m hGap.physical_gap x y hd

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
