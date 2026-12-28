module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BoundarySchwingerFamily
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SpacetimeLaw
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.ContinuumSchwingerBridge

/-!
# Actual Wilson boundary fields provide positive-time Schwinger scaling data

For the genuine even-periodic thermodynamic Wilson limits, all cutoff
Schwartz distributions and reflected finite-window samples are constructed
explicitly. The shared Osterwalder--Schrader bridge receives the resulting
reflected approximation. The limiting fields have normalization, OS II
linear growth, translation and permutation symmetry, and site reflection
positivity, but no rotation recovery, clustering, non-vacuum or spectral gap
is inferred.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped SchwartzMap Topology ENNReal NNReal

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

noncomputable section

local notation "Tuple" n => (Fin n → Euclidean4)

local instance testVolumeTemperate (n : ℕ) :
    (volume : Measure (Tuple n)).HasTemperateGrowth :=
  testVolumeHasTemperateGrowth n

variable {G Label : Type*} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G]

private noncomputable def fullBoundarySample (A : Label → TimeZero.algebra G) (a : ℝ)
    (w : PositiveWord Label) : LinkField G → ℂ :=
  smearBoundaryWord A a w.labels w.test univ

private noncomputable def uniformSampleBound (B : ℝ) (w : PositiveWord Label) : ℝ :=
  B ^ w.degree * ∫ x, ‖w.test x‖

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem norm_smearBoundaryWord_of_uniform (A : Label → TimeZero.algebra G) (a : ℝ)
    {B : ℝ} (hB : ∀ w, ‖(A w).val‖ ≤ B) (w : PositiveWord Label) (s : Set (Tuple w.degree))
    (u : LinkField G) : ‖smearBoundaryWord A a w.labels w.test s u‖ ≤ uniformSampleBound B w :=
  (norm_smearBoundaryWord_le _ _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_right (boundaryWordBound_le_pow A hB w.labels)
      (integral_nonneg fun _ => norm_nonneg _))

private theorem norm_star_mul_sub_star_mul_le {u u' v v' : ℂ} {C D ε : ℝ}
    (hu : ‖u-u'‖ ≤ ε) (hv : ‖v-v'‖ ≤ ε) (hu' : ‖u'‖ ≤ C) (hv₀ : ‖v‖ ≤ D) :
    ‖star u * v - star u' * v'‖ ≤ (D+C) * ε := by
  have hε := (norm_nonneg _).trans hu
  rw [show star u * v - star u' * v' = star (u-u') * v + star u' * (v-v') by
    rw [star_sub]
    ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_star, norm_star]
  calc
    _ ≤ ε * D + C * ε := add_le_add (mul_le_mul hu hv₀ (norm_nonneg _) hε)
      (mul_le_mul hu' hv (norm_nonneg _) ((norm_nonneg _).trans hu'))
    _ = _ := by ring

/-- Coherent samples of all the actual Euclidean Schwartz words, in the original
finite-window domain of the infinite-volume Wilson law. The reflected
approximation is proved, not supplied as a hypothesis. -/
theorem exists_wilson_boundary_reflectedApproximation
    {I : Type*} {l : Filter I} {N : ℕ} (μ : I → ProbabilityMeasure
      (InfiniteGaugeConfig N))
    (A : I → Label → TimeZero.algebra (SUN N)) (a : I → ℝ)
    (ha : Tendsto a l (𝓝 0)) (hapos : ∀ i, 0 < a i) (B : ℝ)
    (hA : ∀ i w, ‖(A i w).val‖ ≤ B) :
    ∃ s : I → PositiveWord Label → futureObservables (SUN N),
      WilsonReflectedApproximation l
        (fun i => boundarySchwinger (μ i : Measure _) (A i) (a i)) μ s := by
  choose m hm using fun i w => exists_boundarySchwingerSample_approx (A i) (hapos i) w (hapos i)
  let s (i : I) (w : PositiveWord Label) := boundarySchwingerSample (A i) (a i) (hapos i) (m i w) w
  refine ⟨s, ?_⟩
  intro x y
  simp_rw [boundarySchwinger_reflected_exact]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hT := ha.const_mul (uniformSampleBound B y + uniformSampleBound B x)
  rw [mul_zero] at hT
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) (Eventually.of_forall fun i => ?_) hT
  let U := InfiniteGaugeConfig N
  let F (w : PositiveWord Label) : U → ℂ := fullBoundarySample (A i) (a i) w
  let g (w : PositiveWord Label) : U → ℂ := (s i w).val
  have hF (w : PositiveWord Label) : Continuous (F w) :=
    continuous_smearBoundaryWord _ _ _ _ _
  have hi : Integrable (fun u => star (F x (reflection u)) * F y u) (μ i : Measure U) :=
    (((hF x).comp continuous_reflection).star.mul (hF y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun u => star (g x (reflection u)) * g y u) (μ i : Measure U) :=
    ((((s i x).val.continuous).comp continuous_reflection).star.mul (s i y).val.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change ‖(∫ u, star (F x (reflection u)) * F y u ∂(μ i : Measure U)) -
    (∫ u, star (g x (reflection u)) * g y u ∂(μ i : Measure U))‖ ≤
      (uniformSampleBound B y + uniformSampleBound B x) * a i
  rw [← integral_sub hi hg]
  have hSampleBound (w : PositiveWord Label) (u : U) :
      ‖(boundarySchwingerSample (A i) (a i) (hapos i) (m i w) w).val u‖ ≤ uniformSampleBound B w := by
    rw [boundarySchwingerSample_apply]
    exact norm_smearBoundaryWord_of_uniform (A i) (a i) (hA i) w _ u
  have he := norm_integral_le_of_norm_le_const (μ := (μ i : Measure U))
    (ae_of_all _ fun u => norm_star_mul_sub_star_mul_le
      (hm i x (reflection u)) (hm i y u)
      (hSampleBound x (reflection u))
      (norm_smearBoundaryWord_of_uniform (A i) (a i) (hA i) y univ u))
  simpa only [Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one, F, g, s, fullBoundarySample] using he

/-- Actual Wilson site-time reconstruction data from bounded slice fields.
One proper refinement controls every degree and label; normalization, OS II
linear growth, true translation covariance, permutations, and site reflection
positivity follow. Rotations, clustering, a non-vacuum witness and a gap
are not conclusions of this compactness result. -/
theorem exists_wilson_boundarySchwinger_OS_time_limit
    {I : Type*} {l : Filter I} [l.NeBot] {N : ℕ}
    (β : I → ℝ) (μ : I → ProbabilityMeasure (InfiniteGaugeConfig N))
    (law : ∀ i, IsEvenTimePeriodicLimit N (β i) (μ i))
    (A : I → Label → TimeZero.algebra (SUN N)) (a : I → ℝ)
    (ha : Tendsto a l (𝓝 0)) (hapos : ∀ i, 0 < a i)
    (B : ℝ≥0) (hA : ∀ i w, ‖(A i w).val‖ ≤ B) :
    ∃ u : Ultrafilter I, (u : Filter I) ≤ l ∧ ∃ F : Family Label,
      PointwiseScaleConvergence (fun i => boundarySchwinger (μ i : Measure _) (A i) (a i))
        (u : Filter I) F ∧
      ScalarOSTimeData F ∧
      (∀ n w (f : Test n) (p : Equiv.Perm (Fin n)),
        F n w f = F n (w ∘ p) (permutationTest n p f)) ∧
      (∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧
        ∀ n w (f : Test n), ‖F n w f‖ ≤ c * (n.factorial : ℝ)^b * osGrowthNorm (6*n) f) ∧
      ∃ s : I → PositiveWord Label → futureObservables (SUN N),
        WilsonReflectedApproximation (u : Filter I)
          (fun i => boundarySchwinger (μ i : Measure _) (A i) (a i)) μ s := by
  let cut (i : I) := boundarySchwinger (μ i : Measure _) (A i) (a i)
  have hbd (i : I) (n : ℕ) (w : Fin n → Label) (f : Test n) :
      ‖cut i n w f‖ ≤ boundaryL1Seminorm n (B^n) f :=
    boundarySchwinger_le_L1 _ _ _ B (hA i) w f
  obtain ⟨u, hu, F, hlim, hbound⟩ :=
    exists_schwingerPointwiseScaleLimit_of_seminorm_bounds (l := l) cut
      (fun n _ => boundaryL1Seminorm n (B^n))
      (fun n _ => continuous_boundaryL1Seminorm n (B^n))
      (fun n w f => Eventually.of_forall fun i => hbd i n w f)
  let _ : (u : Filter I).NeBot := inferInstance
  have hp : ScalePermutationInvariant (u : Filter I) cut := by
    intro n w f p
    exact Eventually.of_forall fun i => boundarySchwinger_permute _ _ _ w f p
  obtain ⟨s, hs⟩ := exists_wilson_boundary_reflectedApproximation μ A a ha hapos
    (B : ℝ) hA
  have hS : WilsonReflectedApproximation (u : Filter I) cut μ s :=
    fun x y => (hs x y).mono_left hu
  have hRP := wilson_reflection_positive_schwinger_limit hlim hp β μ law s hS
  have hT : ∀ n w (f : Test n) (t : Euclidean4),
      F n w f = F n w (translationTest n t f) := by
    apply translation_recovery hlim
    intro n w f t
    have hInv : ∀ᶠ i in l, ∀ k (g : Test n),
        cut i n w (translationTest n (latticeDisplacement (a i) k) g) = cut i n w g :=
      Eventually.of_forall fun i k g =>
        boundarySchwinger_latticeInvariant _ _ _ (hapos i).ne' w g k
          (limit_preserves_latticeTranslate (law i) k)
    exact (schwingerTranslationDefect_tendsto_of_latticeInvariant cut a ha
      (Eventually.of_forall hapos) n w (boundaryL1Seminorm n (B^n))
      (continuous_boundaryL1Seminorm _ _)
      (Eventually.of_forall fun i g => hbd i n w g) hInv f t).mono_left hu
  obtain ⟨A₀,b,hA₀,hb,hG⟩ := exists_osGrowthNorm_of_exponential_L1 F B hbound
  refine ⟨u, hu, F, hlim, ⟨?_, ?_, hT, hRP⟩, manifestPermutation_passes hlim hp,
    ⟨A₀,b,hA₀,hb,hG⟩, s, hS⟩
  · exact vacuum_normalization_passes hlim fun w f =>
      Eventually.of_forall (fun i => boundarySchwinger_order_zero _ _ _ w f)
  · exact fun n w => ⟨6*n, A₀ * (n.factorial : ℝ)^b, by positivity, hG n w⟩


private theorem shiftSiteZ4_comm_forTrace (x : SiteZ4) (μ ν : Fin 4) :
    shiftSiteZ4 (shiftSiteZ4 x μ) ν = shiftSiteZ4 (shiftSiteZ4 x ν) μ := by
  by_cases h : μ = ν
  · subst h
    rfl
  · unfold shiftSiteZ4
    rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h]
    exact Function.update_comm h _ _ x

private theorem infinitePlaquetteHolonomy_gauge_forTrace {N : ℕ}
    (g : SiteZ4 → SUN N) (U : InfiniteGaugeConfig N) (x : SiteZ4) (μ ν : Fin 4) :
    infinitePlaquetteHolonomy (gaugeTransformZ4 g U) x μ ν =
      g x * infinitePlaquetteHolonomy U x μ ν * (g x)⁻¹ := by
  unfold infinitePlaquetteHolonomy gaugeTransformZ4
  dsimp only
  rw [shiftSiteZ4_comm_forTrace x ν μ]
  group

/-- The normalized real spatial plaquette trace at the origin on the existing
boundary observable algebra. No scaling or convergence assumption defines it. -/
@[no_expose] def normalizedBoundaryPlaquette (N : ℕ) : TimeZero.algebra (SUN N) := by
  refine ⟨⟨fun U => ((infinitePlaquetteReTrace 0 U / (N : ℝ) : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((continuous_infinitePlaquetteReTrace 0).div_const _)⟩, ?_, ?_⟩
  · intro g U
    change ((infinitePlaquetteReTrace 0 (gaugeTransformZ4 g U) / (N : ℝ) : ℝ) : ℂ) =
      ((infinitePlaquetteReTrace 0 U / (N : ℝ) : ℝ) : ℂ)
    unfold infinitePlaquetteReTrace
    rw [infinitePlaquetteHolonomy_gauge_forTrace]
    have h (W : SUN N) : ((g 0) * W * (g 0)⁻¹).1.trace = W.1.trace := by
      change (((g 0).1 * W.1) * ((g 0)⁻¹).1).trace = _
      rw [Matrix.trace_mul_cycle]
      have hInv : (((g 0)⁻¹ * g 0 : SUN N).1) = (1 : Matrix (Fin N) (Fin N) ℂ) := by
        rw [inv_mul_cancel]
        rfl
      change (((g 0)⁻¹ * g 0 : SUN N).1 * W.1).trace = _
      rw [hInv, Matrix.one_mul]
    rw [h]
  · intro u v huv
    have h1 := huv (0, (1 : Fin 4)) (by simp [TimeZero.spatialLinks])
    have h2 := huv (shiftSiteZ4 0 1, (2 : Fin 4)) (by simp [TimeZero.spatialLinks, shiftSiteZ4])
    have h3 := huv (shiftSiteZ4 0 2, (1 : Fin 4)) (by simp [TimeZero.spatialLinks, shiftSiteZ4])
    have h4 := huv (0, (2 : Fin 4)) (by simp [TimeZero.spatialLinks])
    change ((infinitePlaquetteReTrace 0 u / (N : ℝ) : ℝ) : ℂ) =
      ((infinitePlaquetteReTrace 0 v / (N : ℝ) : ℝ) : ℂ)
    simp only [infinitePlaquetteReTrace, infinitePlaquetteHolonomy, h1, h2, h3, h4]

/-- The boundary witness is the original normalized magnetic plaquette trace. -/
theorem normalizedBoundaryPlaquette_apply (N : ℕ) (U : InfiniteGaugeConfig N) :
    (normalizedBoundaryPlaquette N).val U =
      ((infinitePlaquetteReTrace 0 U / (N : ℝ) : ℝ) : ℂ) := by rfl

theorem norm_normalizedBoundaryPlaquette {N : ℕ} (hN : 0 < N) :
    ‖(normalizedBoundaryPlaquette N).val‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun u => ?_
  change ‖((infinitePlaquetteReTrace 0 u / (N : ℝ) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (show 0 ≤ (N : ℝ) from Nat.cast_nonneg N)]
  exact (div_le_one (Nat.cast_pos.mpr hN)).2
    (abs_re_trace_le_dim_of_mem_unitaryGroup
      (Matrix.mem_specialUnitaryGroup_iff.mp (infinitePlaquetteHolonomy u 0 1 2).2).1)

/-- An unconditional normalized Wilson plaquette instance, for arbitrary
couplings across the cutoffs; existence of the thermodynamic laws is used. -/
theorem exists_normalizedWilsonPlaquette_OS_time_limit
    {I : Type*} {l : Filter I} [l.NeBot] {N : ℕ} (hN : 0 < N)
    (β a : I → ℝ) (ha : Tendsto a l (𝓝 0)) (hapos : ∀ i, 0 < a i) :
    ∃ μ : I → ProbabilityMeasure (InfiniteGaugeConfig N),
      (∀ i, IsEvenTimePeriodicLimit N (β i) (μ i)) ∧
      ∃ u : Ultrafilter I, (u : Filter I) ≤ l ∧ ∃ F : Family PUnit,
        PointwiseScaleConvergence (fun i => boundarySchwinger (μ i : Measure _)
          (fun _ : PUnit => normalizedBoundaryPlaquette N) (a i)) (u : Filter I) F ∧
        ScalarOSTimeData F := by
  choose μ hμ using fun i => exists_evenTimePeriodicLimit N (β i)
  obtain ⟨u, hu, F, hf, hT, _⟩ :=
    exists_wilson_boundarySchwinger_OS_time_limit (l := l) β μ hμ
      (fun _ (_ : PUnit) => normalizedBoundaryPlaquette N) a ha hapos 1
      (fun _ _ => norm_normalizedBoundaryPlaquette hN)
  exact ⟨μ, hμ, u, hu, F, hf, hT⟩

end

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
