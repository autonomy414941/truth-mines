module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.PhysicalScaleLimit
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerScaleLimit
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SpectralGap

/-!
# Continuum OS and physical gap from scaled infinite-volume Wilson laws

Actual lattice reflected Wilson moments determine the same Schwinger
polynomial realization used to take matrix coefficients, centered norms
and the physical gap. Every hypothesis is about data or numerical
approximations of observables, not the desired spectral interval.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open Filter MeasureTheory
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

variable {I L X : Type*} [MeasurableSpace X] {l : Filter I} [l.NeBot] {N : ℕ}
variable {S : I → Family L} {F : Family L} {μc : Measure X}

theorem schwinger_kernel_of_wilson_and_limit_measure
    (hlim : PointwiseScaleConvergence S l F)
    (D : ReflectionPositiveMeasure μc) (state : PositiveWord L → D.space.positive)
    (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (s : I → PositiveWord L → futureObservables (SUN N))
    (hSample : ∀ x y, Tendsto (fun i => schwingerKernel (S i) x y -
      MeasureTheory.integral (μ i : Measure _) (fun conf =>
        star ((s i x).val (reflection conf)) * (s i y).val conf)) l (𝓝 0))
    (hGram : ∀ x y, Tendsto (fun i => MeasureTheory.integral (μ i : Measure _)
      (fun conf => star ((s i x).val (reflection conf)) * (s i y).val conf)) l
        (𝓝 (MeasureTheory.integral μc (fun conf =>
          star ((state x).val (D.reflection conf)) * (state y).val conf)))) :
    ∀ x y, schwingerKernel F x y = inner ℂ (D.space.q (state x)) (D.space.q (state y)) := by
  intro x y
  have hc := (hSample x y).add (hGram x y)
  have h' : Tendsto (fun i => schwingerKernel (S i) x y) l
      (𝓝 (MeasureTheory.integral μc (fun conf =>
        star ((state x).val (D.reflection conf)) * (state y).val conf))) := by
    simpa only [sub_add_cancel, zero_add] using hc
  exact (tendsto_nhds_unique (schwingerKernel_tendsto hlim x y) h').trans
    (D.inner_q (show D.positive from state x) (show D.positive from state y)).symm

/-- Reflection positivity passes from actual finite-window Wilson
observables to all ordered Schwinger tests. It suffices that for each
reflected pair the finite-window approximation error tends to zero; no
noncompact Schwartz test is silently treated as a cylinder observable. -/
theorem wilson_reflection_positive_schwinger_limit
    (hlim : PointwiseScaleConvergence S l F)
    (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (s : I → PositiveWord L → futureObservables (SUN N))
    (hSample : ∀ x y, Tendsto (fun i => schwingerKernel (S i) x y -
      MeasureTheory.integral (μ i : Measure _) (fun conf =>
        star ((s i x).val (reflection conf)) * (s i y).val conf)) l (𝓝 0)) :
    ReflectionPositiveSchwinger F := by
  let q (i : I) (f : TestPolynomial L) := realizePolynomial (fun x => localQ (law i) (s i x)) f
  have hK (x y : PositiveWord L) :
      Tendsto (fun i => inner ℂ (localQ (law i) (s i x)) (localQ (law i) (s i y)))
        l (𝓝 (schwingerKernel F x y)) := by
    simp only [localQ_inner]
    simpa only [sub_sub_cancel, sub_zero] using
      ((schwingerKernel_tendsto hlim x y).sub (hSample x y))
  have hP (p r : TestPolynomial L) :
      Tendsto (fun i => inner ℂ (q i p) (q i r)) l (𝓝 (schwingerPair F p r)) := by
    simp only [q, realizePolynomial_inner_sum, schwingerPair_eq_sum, Finsupp.sum]
    exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => tendsto_const_nhds.mul (hK x y)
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

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open Filter MeasureTheory
open scoped Topology NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader

/-- Joint comparison of the same vacuum-centered test states. The cutoff
vectors live in their own measured OS Hilbert spaces: convergence means
matrix-coefficient and norm convergence, not vector subtraction between
different Hilbert spaces. -/
structure WilsonPhysicalComparison {I L X : Type*} [MeasurableSpace X] (l : Filter I)
    {μc : Measure X} (D : ReflectionPositiveMeasure μc) (A : D.TimeAction)
    (v : PositiveWord L → D.space.positive) {N : ℕ} (β : I → ℝ)
    (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (a : I → ℝ) (s : I → PositiveWord L → futureObservables (SUN N)) : Prop where
  mixed_coefficients : ∀ (f g : TestPolynomial L) (t : ℝ≥0),
    let qf := D.space.q (realizePolynomial v f)
    let qg := D.space.q (realizePolynomial v g)
    let vac := D.space.q (v (vacuumWord L))
    Tendsto (fun i => connectedCorrelation (μ i) ⌊(t : ℝ) / a i⌋₊
      (realizePolynomial (s i) f) (realizePolynomial (s i) g)) l
      (𝓝 (inner ℂ qf (A.flow.timeTransfer t qg) - star (inner ℂ vac qf) * inner ℂ vac qg))
  centered_norms : ∀ (f : TestPolynomial L),
    let q := D.space.q (realizePolynomial v f)
    let vac := D.space.q (v (vacuumWord L))
    Tendsto (fun i =>
      let x := localQ (law i) (realizePolynomial (s i) f)
      let Ω := localQ (law i) (vacuumObservable (SUN N))
      ‖x - inner ℂ Ω x • Ω‖) l (𝓝 ‖q - inner ℂ vac q • vac‖)

set_option maxHeartbeats 1000000 in
/-- Gram convergence and small rounded-time transport defect suffice for
observable-independent mixed connected convergence and centered OS norms. -/
theorem wilson_physical_comparison
    {I L X : Type*} [MeasurableSpace X] {l : Filter I} [l.NeBot] {μc : Measure X}
    (D : ReflectionPositiveMeasure μc) (A : D.TimeAction) (v : PositiveWord L → D.space.positive)
    (hMove : ∀ t x, v (advanceWord t x) = (A.flow.forward t).restrictPos (v x))
    {N : ℕ} (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (a : I → ℝ) (s : I → PositiveWord L → futureObservables (SUN N))
    (hVac : ∀ i, s i (vacuumWord L) = vacuumObservable (SUN N))
    (hGram : ∀ x y, Tendsto (fun i => MeasureTheory.integral (μ i : Measure _)
      (fun conf => star ((s i x).val (reflection conf)) * (s i y).val conf)) l
        (𝓝 (MeasureTheory.integral μc (fun conf =>
          star ((v x).val (D.reflection conf)) * (v y).val conf))))
    (hShift : ∀ (f : TestPolynomial L) (t : ℝ≥0), Tendsto (fun i =>
      ‖((measureStep (law i)).forward.transfer ^ ⌊(t : ℝ) / a i⌋₊)
        (localQ (law i) (realizePolynomial (s i) f)) -
          localQ (law i) (realizePolynomial (s i) (advancePolynomial t f))‖) l (𝓝 0)) :
    WilsonPhysicalComparison l D A v β μ law a s := by
  let p (i : I) (f : TestPolynomial L) := localQ (law i) (realizePolynomial (s i) f)
  let q (f : TestPolynomial L) := D.space.q (realizePolynomial v f)
  let Ω : TestPolynomial L := Finsupp.single (vacuumWord L) 1
  have hQvac : q Ω = D.space.q (v (vacuumWord L)) := by
    simp [q, Ω, realizePolynomial_single]
  have hPvac (i : I) : p i Ω = localQ (law i) (vacuumObservable (SUN N)) := by
    simp [p, Ω, realizePolynomial_single, hVac]
  have hGramPoly (x y : TestPolynomial L) :
      Tendsto (fun i => inner ℂ (p i x) (p i y)) l (𝓝 (inner ℂ (q x) (q y))) := by
    simp only [p, q, realizePolynomial_map]
    refine realized_Gram_limit (fun i x => localQ (law i) (s i x))
      (fun x => D.space.q (v x)) (fun x y => ?_) x y
    have hQ : inner ℂ (D.space.q (v x)) (D.space.q (v y)) = _ :=
      D.inner_q (show D.positive from v x) (show D.positive from v y)
    simpa only [localQ_inner, hQ] using hGram x y
  refine ⟨?_, ?_⟩
  · intro f g t
    let z (i : I) := ((measureStep (law i)).forward.transfer ^ ⌊(t : ℝ) / a i⌋₊) (p i g)
    have hQtime : q (advancePolynomial t g) = A.flow.timeTransfer t (q g) := by
      dsimp only [q]
      rw [realizePolynomial_advance]
      refine Eq.trans ?_ ((A.flow.forward t).transfer_q (realizePolynomial v g)).symm
      apply congrArg D.space.q
      rw [realizePolynomial_map]
      exact congrArg (fun w => realizePolynomial w g) (funext (hMove t))
    have hc := PhysicalScaleLimit.centered_shifted_gram_limit p q hGramPoly
      (Ω := Ω) (v := f) (w := g) (y := advancePolynomial t g) (z := z) (hShift g t)
    have hLeft : (fun i => inner ℂ (p i f) (z i) -
        star (inner ℂ (p i Ω) (p i f)) * inner ℂ (p i Ω) (p i g)) =
        (fun i => connectedCorrelation (μ i) ⌊(t : ℝ) / a i⌋₊
          (realizePolynomial (s i) f) (realizePolynomial (s i) g)) := by
      funext i
      rw [hPvac i]
      exact localQ_connectedCoefficient (law i) (realizePolynomial (s i) f)
        (realizePolynomial (s i) g) ⌊(t : ℝ) / a i⌋₊
    rw [hLeft, hQtime, hQvac] at hc
    exact hc
  · intro f
    have h := PhysicalScaleLimit.centered_gram_norm_limit p q hGramPoly Ω f
    simpa only [hPvac, hQvac, p, q] using h

/-- The exact same physical rate holds on the full tested vacuum complement. -/
theorem schwinger_continuum_gap_same_physical_rate
    {I L X : Type*} [MeasurableSpace X] {l : Filter I} [l.NeBot] {μc : Measure X}
    (D : ReflectionPositiveMeasure μc) (A : D.TimeAction) (v : PositiveWord L → D.space.positive)
    (hDense : DenseRange (fun f : TestPolynomial L => D.space.q (realizePolynomial v f)))
    (hMove : ∀ t x, v (advanceWord t x) = (A.flow.forward t).restrictPos (v x))
    (hUnit : ‖D.space.q (v (vacuumWord L))‖ = 1)
    {N : ℕ} (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (a : I → ℝ) (ha : ∀ i, 0 < a i) (ha0 : Tendsto a l (𝓝 0))
    (s : I → PositiveWord L → futureObservables (SUN N))
    (hCompare : WilsonPhysicalComparison l D A v β μ law a s)
    (m : ℝ) (hDecay : ∀ f : TestPolynomial L, ∃ C : ℝ, ∀ᶠ i in l, ∀ n,
      ‖connectedCorrelation (μ i) n (realizePolynomial (s i) f) (realizePolynomial (s i) f)‖ ≤
        C * Real.exp (-m * (a i * n)))
    (u : ℝ≥0) :
    spectrum ℝ (vacuumRestriction (A.flow.timeTransfer u) (D.space.q (v (vacuumWord L)))) ⊆
      Set.Icc 0 (Real.exp (-m * (u : ℝ))) := by
  let q (f : TestPolynomial L) := D.space.q (realizePolynomial v f)
  let Ω := D.space.q (v (vacuumWord L))
  have hΩ (t : ℝ≥0) : A.flow.timeTransfer t Ω = Ω :=
    ((A.flow.forward t).transfer_q (v (vacuumWord L))).trans
      (congrArg D.space.q ((hMove t (vacuumWord L)).symm.trans
        (congrArg v (advanceWord_vacuum t))))
  exact PhysicalScaleLimit.physical_gap_of_uniform_samples A.flow Ω hUnit hΩ q hDense a ha ha0
    (fun i f n => connectedCorrelation (μ i) n (realizePolynomial (s i) f) (realizePolynomial (s i) f))
    m (fun f t => hCompare.mixed_coefficients f f t) hDecay u

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open Filter MeasureTheory
open scoped Topology NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader

/-- All conclusions use the same actual continuum state realization.
The Schwinger Hilbert space is the completed radical quotient of the actual
reflected test form. The gap is a physical lower bound, not equality with
the bottom of the nonvacuum spectrum. -/
structure WilsonContinuumOSResult {L X : Type*} [MeasurableSpace X] {μc : Measure X}
    (F : Family L) (D : ReflectionPositiveMeasure μc) (A : D.TimeAction)
    (v : PositiveWord L → D.space.positive) (m : ℝ) : Prop where
  axioms : ScalarOsterwalderSchrader F
  kernel : ∀ x y, schwingerKernel F x y = inner ℂ (D.space.q (v x)) (D.space.q (v y))
  completion : ∃ e : FormDomain.PhysicalHilbert
      (schwingerForm F axioms.reflected) ≃ₗᵢ[ℂ] D.space.PhysicalHilbert,
    ∀ p, e (FormDomain.quantize (schwingerForm F axioms.reflected) p) =
      D.space.q (realizePolynomial v p)
  vacuum_norm : ‖D.space.q (v (vacuumWord L))‖ = 1
  vacuum_fixed : ∀ t, A.flow.timeTransfer t (D.space.q (v (vacuumWord L))) = D.space.q (v (vacuumWord L))
  physical_rate_positive : 0 < m
  physical_gap : ∀ t : ℝ≥0,
    spectrum ℝ (vacuumRestriction (A.flow.timeTransfer t) (D.space.q (v (vacuumWord L)))) ⊆
      Set.Icc 0 (Real.exp (-m * (t : ℝ)))
  no_zero_eigenvalue : ∀ t, Function.Injective (A.flow.timeTransfer t)

set_option maxHeartbeats 1000000 in
/-- Conditional continuum bridge on the **actual** Wilson laws. It requires
genuine all-order pointwise tempered convergence, recovery of full scalar
Euclidean symmetries, regularity and clustering bounds, exact separate
reflection sampling, and compatibility with an actual geometric L² time
action. No simulation of fractional lattice time, existence of a continuum
limit, or deduction of rotational symmetry from the lattice group is made. -/
theorem wilson_lattice_scaling_to_OS_and_same_physical_gap
    {I L X : Type*} [MeasurableSpace X] {l : Filter I} [l.NeBot] {μc : Measure X}
    {S : I → Family L} {F : Family L} (hlim : PointwiseScaleConvergence S l F)
    (hSchwinger : ScalarSchwingerScaleEstimates l S)
    (D : ReflectionPositiveMeasure μc) (A : D.TimeAction)
    (v : PositiveWord L → D.space.positive)
    (hDense : DenseRange (fun f : TestPolynomial L => D.space.q (realizePolynomial v f)))
    (hMove : ∀ t x, v (advanceWord t x) = (A.flow.forward t).restrictPos (v x))
    {N : ℕ} (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (a : I → ℝ) (ha : ∀ i, 0 < a i) (ha0 : Tendsto a l (𝓝 0))
    (s : I → PositiveWord L → futureObservables (SUN N))
    (hVac : ∀ i, s i (vacuumWord L) = vacuumObservable (SUN N))
    (hSample : ∀ x y, Tendsto (fun i => schwingerKernel (S i) x y -
      MeasureTheory.integral (μ i : Measure _) (fun conf =>
        star ((s i x).val (reflection conf)) * (s i y).val conf)) l (𝓝 0))
    (hGram : ∀ x y, Tendsto (fun i => MeasureTheory.integral (μ i : Measure _)
      (fun conf => star ((s i x).val (reflection conf)) * (s i y).val conf)) l
        (𝓝 (MeasureTheory.integral μc (fun conf =>
          star ((v x).val (D.reflection conf)) * (v y).val conf))))
    (hShift : ∀ (f : TestPolynomial L) (t : ℝ≥0), Tendsto (fun i =>
      ‖((measureStep (law i)).forward.transfer ^ ⌊(t : ℝ) / a i⌋₊)
        (localQ (law i) (realizePolynomial (s i) f)) -
          localQ (law i) (realizePolynomial (s i) (advancePolynomial t f))‖) l (𝓝 0))
    (m : ℝ) (hm : 0 < m)
    (hDecay : ∀ f : TestPolynomial L, ∃ C : ℝ, ∀ᶠ i in l, ∀ n,
      ‖connectedCorrelation (μ i) n (realizePolynomial (s i) f) (realizePolynomial (s i) f)‖ ≤
        C * Real.exp (-m * (a i * n))) :
    WilsonContinuumOSResult F D A v m ∧ WilsonPhysicalComparison l D A v β μ law a s := by
  have hK : ∀ x y, schwingerKernel F x y = inner ℂ (D.space.q (v x)) (D.space.q (v y)) :=
    schwinger_kernel_of_wilson_and_limit_measure hlim D v μ s hSample hGram
  have hOS := scalar_OS_of_scale_estimates hlim hSchwinger
    (wilson_reflection_positive_schwinger_limit hlim β μ law s hSample)
  have hv := hK (vacuumWord L) (vacuumWord L)
  rw [vacuumKernel_of_normalization F hOS.normalized] at hv
  have hVsq := inner_self_eq_norm_sq (𝕜 := ℂ) (D.space.q (v (vacuumWord L)))
  have hUnit : ‖D.space.q (v (vacuumWord L))‖ = 1 := by
    change (inner ℂ (D.space.q (v (vacuumWord L))) (D.space.q (v (vacuumWord L)))).re = _ at hVsq
    rw [← hv] at hVsq
    simp only [Complex.one_re] at hVsq
    nlinarith [norm_nonneg (D.space.q (v (vacuumWord L)))]
  let q := fun x : PositiveWord L => D.space.q (v x)
  have hq (p : TestPolynomial L) :
      realizePolynomial q p = D.space.q (realizePolynomial v p) :=
    (realizePolynomial_map D.space.q v p).symm
  have hDense' : DenseRange (realizePolynomial q) := by
    convert hDense using 1
    exact funext hq
  have hCompare := wilson_physical_comparison D A v hMove β μ law a s hVac hGram hShift
  have hFixed (t : ℝ≥0) : A.flow.timeTransfer t (D.space.q (v (vacuumWord L))) =
      D.space.q (v (vacuumWord L)) :=
    ((A.flow.forward t).transfer_q (v (vacuumWord L))).trans
      (congrArg D.space.q ((hMove t (vacuumWord L)).symm.trans
        (congrArg v (advanceWord_vacuum t))))
  refine ⟨⟨hOS, hK, ?_, hUnit, hFixed, hm, ?_, fun t => PhysicalScaleLimit.timeTransfer_injective A.flow t⟩,
    hCompare⟩
  · exact ⟨schwingerCompletionEquiv hOS.reflected q hK hDense', fun p =>
      (schwingerCompletionEquiv_q hOS.reflected q hK hDense' p).trans (hq p)⟩
  · exact schwinger_continuum_gap_same_physical_rate D A v hDense hMove hUnit β μ law a ha ha0
      s hCompare m hDecay

/-- The same lower bound in generator form, on the actual vacuum complement.
The right derivative is in the full physical Hilbert norm. -/
theorem WilsonContinuumOSResult.energy_form_lower_bound
    {L X : Type*} [MeasurableSpace X] {μc : Measure X}
    {F : Family L} {D : ReflectionPositiveMeasure μc} {A : D.TimeAction}
    {v : PositiveWord L → D.space.positive} {m : ℝ}
    (h : WilsonContinuumOSResult F D A v m)
    (x : vacuumOrthogonal (D.space.q (v (vacuumWord L)))) (y : D.space.PhysicalHilbert)
    (hd : Tendsto (fun t : ℝ =>
      ((t⁻¹ : ℝ) : ℂ) • ((x : D.space.PhysicalHilbert) - A.flow.timeTransfer t.toNNReal x))
      (𝓝[>] 0) (𝓝 y)) :
    m * ‖(x : D.space.PhysicalHilbert)‖ ^ 2 ≤ (inner ℂ (x : D.space.PhysicalHilbert) y).re :=
  PhysicalScaleLimit.energy_form_bound_of_all_time_spectrum A.flow.timeTransfer A.flow.timeTransfer_isPositive
    (D.space.q (v (vacuumWord L))) h.vacuum_fixed m h.physical_gap x y hd

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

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

set_option maxHeartbeats 800000 in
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
