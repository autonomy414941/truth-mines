module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BoundarySchwingerSample
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Schwinger distributions of lattice boundary observables

The bounded density is the expected product in the given probability law.
The family depends on the fields, mesh, and law, not on a selected uniform
envelope. The identical uncut reflected expectation, normalization, slot
symmetry, and lattice translation equations hold on the genuine Schwartz space.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open scoped SchwartzMap Topology ENNReal NNReal

namespace TruthMines.Core.MeasureTheory.GaugeTheory

noncomputable section

local notation "Tuple" n => (Fin n → Euclidean4)

local instance boundaryFamilyVolumeTemperate (n : ℕ) :
    (volume : Measure (Tuple n)).HasTemperateGrowth :=
  testVolumeHasTemperateGrowth n

variable {G Label : Type*} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G]

/-- The actual expected product of the interpolated boundary observables. -/
def boundaryCorrelation (μ : Measure (LinkField G)) (A : Label → TimeZero.algebra G)
    (a : ℝ) {n : ℕ} (w : Fin n → Label) (x : Tuple n) : ℂ :=
  ∫ u, boundaryWordProduct A a w x u ∂μ

omit [CompactSpace G] in
private theorem measurable_boundaryCorrelation (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (A : Label → TimeZero.algebra G) (a : ℝ) {n : ℕ} (w : Fin n → Label) :
    Measurable (boundaryCorrelation μ A a w) :=
  (measurable_boundaryWordProduct A a w).stronglyMeasurable.integral_prod_right'.measurable

omit [BorelSpace G] [SecondCountableTopology G] in
private theorem norm_boundaryCorrelation (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (A : Label → TimeZero.algebra G) (a : ℝ) {n : ℕ} (w : Fin n → Label) (x : Tuple n) :
    ‖boundaryCorrelation μ A a w x‖ ≤ boundaryWordBound A w := by
  simpa [boundaryCorrelation] using
    (norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ (boundaryWordProduct_bound A a w x)))

private theorem boundaryCorrelation_memLp (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (A : Label → TimeZero.algebra G) (a : ℝ) {n : ℕ} (w : Fin n → Label) :
    MemLp (boundaryCorrelation μ A a w) ⊤ volume :=
  memLp_top_of_bound (measurable_boundaryCorrelation μ A a w).aestronglyMeasurable
    (boundaryWordBound A w)
    (ae_of_all _ (norm_boundaryCorrelation μ A a w))

/-- The distribution uses only the field and the measure, not the proof or choice of
a uniform moment envelope over the cutoffs. -/
@[no_expose] noncomputable def boundarySchwinger (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (A : Label → TimeZero.algebra G) (a : ℝ) : Family Label :=
  fun _n w =>
    letI : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
    Lp.toTemperedDistribution ((boundaryCorrelation_memLp μ A a w).toLp
      (boundaryCorrelation μ A a w))

theorem boundarySchwinger_apply (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (A : Label → TimeZero.algebra G) (a : ℝ) {n : ℕ} (w : Fin n → Label) (f : Test n) :
    boundarySchwinger μ A a n w f = ∫ x, f x * boundaryCorrelation μ A a w x := by
  let _ : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  rw [boundarySchwinger, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(boundaryCorrelation_memLp μ A a w).coeFn_toLp] with x hx
  simp [hx, smul_eq_mul]

theorem boundarySchwinger_order_zero (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (A : Label → TimeZero.algebra G) (a : ℝ) (w : Fin 0 → Label) (f : Test 0) :
    boundarySchwinger μ A a 0 w f = f 0 := by
  have hφ (x : Tuple 0) : f x = f 0 := congrArg (f : (Tuple 0) → ℂ) (Subsingleton.elim _ _)
  have hVol : (volume : Measure (Tuple 0)) Set.univ = 1 := by
    change (Measure.pi (fun _ : Fin 0 => (volume : Measure Euclidean4))) Set.univ = 1
    simp
  rw [boundarySchwinger_apply]
  simp_rw [hφ, boundaryCorrelation, boundaryWordProduct, Finset.univ_eq_empty, Finset.prod_empty,
    integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, mul_one]
  simp [hVol]

theorem boundarySchwinger_L1_bound (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (A : Label → TimeZero.algebra G) (a : ℝ) {n : ℕ} (w : Fin n → Label) (f : Test n) :
    ‖boundarySchwinger μ A a n w f‖ ≤ boundaryWordBound A w * ∫ x, ‖f x‖ := by
  rw [boundarySchwinger_apply, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (f.integrable.norm.const_mul _)
  exact ae_of_all _ fun x => by
    rw [norm_mul, mul_comm (boundaryWordBound A w)]
    exact mul_le_mul_of_nonneg_left (norm_boundaryCorrelation μ A a w x) (norm_nonneg _)

theorem boundarySchwinger_eq_smearedExpectation
    (μ : Measure (LinkField G)) [IsProbabilityMeasure μ] (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) (f : Test n) :
    boundarySchwinger μ A a n w f = ∫ u, smearBoundaryWord A a w f univ u ∂μ := by
  rw [boundarySchwinger_apply]
  simp only [boundaryCorrelation, ← integral_const_mul, smearBoundaryWord, Measure.restrict_univ]
  apply integral_integral_swap
  have hF : Measurable (fun p : (Tuple n) × LinkField G =>
      f p.1 * boundaryWordProduct A a w p.1 p.2) :=
    (f.continuous.measurable.comp measurable_fst).mul (measurable_boundaryWordProduct A a w)
  refine ((f.integrable.norm.mul_const (boundaryWordBound A w)).comp_fst (ν := μ)).mono'
    hF.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Function.uncurry, norm_mul]
  exact mul_le_mul_of_nonneg_left (boundaryWordProduct_bound A a w p.1 p.2) (norm_nonneg _)

theorem boundarySchwinger_reflected_exact (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (A : Label → TimeZero.algebra G) (a : ℝ) (x y : PositiveWord Label) :
    boundarySchwinger μ A a (x.degree + y.degree) (Fin.append x.labels y.labels)
      (combineTests ((rotateTest x.degree timeFlip x.test).postcompCLM
        Complex.conjCLE.toContinuousLinearMap) y.test) =
      ∫ u, star (smearBoundaryWord A a x.labels x.test univ (reflection u)) *
        smearBoundaryWord A a y.labels y.test univ u ∂μ := by
  rw [boundarySchwinger_eq_smearedExpectation]
  exact integral_congr_ae (ae_of_all _ fun u => smearBoundaryWord_reflected_pair A a x y u)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G] in
private theorem boundaryWordProduct_translate (A : Label → TimeZero.algebra G) (a : ℝ)
    (ha : a ≠ 0) {n : ℕ} (w : Fin n → Label) (x : Tuple n) (k : SiteZ4) (u : LinkField G) :
    boundaryWordProduct A a w (fun j => x j + latticeDisplacement a k) u =
      boundaryWordProduct A a w x (latticeTranslate k u) := by
  simp only [boundaryWordProduct, boundaryInterpolate_translate _ ha]

omit [CompactSpace G] in
private theorem boundaryCorrelation_latticeInvariant (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (A : Label → TimeZero.algebra G) (a : ℝ) (ha : a ≠ 0) {n : ℕ} (w : Fin n → Label)
    (x : Tuple n) (k : SiteZ4) (hμ : MeasurePreserving (latticeTranslate k) μ μ) :
    boundaryCorrelation μ A a w (fun j => x j + latticeDisplacement a k) = boundaryCorrelation μ A a w x := by
  simp only [boundaryCorrelation, boundaryWordProduct_translate _ _ ha]
  rw [← integral_map hμ.measurable.aemeasurable
    (continuous_boundaryWordProduct A a w x).aestronglyMeasurable, hμ.map_eq]

theorem boundarySchwinger_latticeInvariant (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (A : Label → TimeZero.algebra G) (a : ℝ) (ha : a ≠ 0) {n : ℕ} (w : Fin n → Label)
    (f : Test n) (k : SiteZ4) (hμ : MeasurePreserving (latticeTranslate k) μ μ) :
    boundarySchwinger μ A a n w (translationTest n (latticeDisplacement a k) f) =
      boundarySchwinger μ A a n w f := by
  simp only [boundarySchwinger_apply, translationTest_apply]
  let d : Tuple n := fun _ => latticeDisplacement a k
  have hC (x : Tuple n) : boundaryCorrelation μ A a w (x+d) =
      boundaryCorrelation μ A a w x := boundaryCorrelation_latticeInvariant μ A a ha w x k hμ
  calc
    _ = ∫ x, (fun z => f z * boundaryCorrelation μ A a w z) (x+d) := by
      exact integral_congr_ae (ae_of_all _ fun x => by
        change f (x+d) * boundaryCorrelation μ A a w x = f (x+d) * boundaryCorrelation μ A a w (x+d)
        rw [hC])
    _ = _ := integral_add_right_eq_self (μ := (volume : Measure (Tuple n)))
      (fun z => f z * boundaryCorrelation μ A a w z) d

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G] in
private theorem boundaryWordProduct_permute (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) (x : Tuple n) (p : Equiv.Perm (Fin n)) (u : LinkField G) :
    boundaryWordProduct A a (w ∘ p) (fun j => x (p j)) u = boundaryWordProduct A a w x u := by
  exact Equiv.prod_comp p (fun j : Fin n => (boundaryInterpolate (A (w j)) a (x j) u : ℂ))

theorem boundarySchwinger_permute (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (A : Label → TimeZero.algebra G) (a : ℝ) {n : ℕ} (w : Fin n → Label) (f : Test n)
    (p : Equiv.Perm (Fin n)) :
    boundarySchwinger μ A a n w f = boundarySchwinger μ A a n (w ∘ p) (permutationTest n p f) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Euclidean4) p.symm
  have he (x : Tuple n) (j : Fin n) : e x j = x (p j) := by
    simpa [e] using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => Euclidean4)
      p.symm x (p j))
  have hM : MeasurePreserving e := volume_measurePreserving_piCongrLeft _ _
  simp only [boundarySchwinger_apply]
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans
    (hM.integral_comp' (fun x => permutationTest n p f x * boundaryCorrelation μ A a (w ∘ p) x))
  congr 1
  · rw [permutationTest_apply]
    congr 1
    funext j
    simp [he]
  · unfold boundaryCorrelation
    congr 1
    funext u
    rw [show e x = fun j => x (p j) from funext (he x), boundaryWordProduct_permute]

theorem boundarySchwinger_le_L1 (μ : Measure (LinkField G)) [IsProbabilityMeasure μ]
    (A : Label → TimeZero.algebra G) (a : ℝ) (B : ℝ≥0) (hB : ∀ w, ‖(A w).val‖ ≤ B)
    {n : ℕ} (w : Fin n → Label) (f : Test n) :
    ‖boundarySchwinger μ A a n w f‖ ≤ boundaryL1Seminorm n (B^n) f := by
  change ‖boundarySchwinger μ A a n w f‖ ≤ (B : ℝ)^n *
    ‖f.toLp 1 (volume : Measure (Tuple n))‖
  rw [SchwartzMap.norm_toLp_one]
  exact (boundarySchwinger_L1_bound μ A a w f).trans
    (mul_le_mul_of_nonneg_right (boundaryWordBound_le_pow A hB w) (integral_nonneg (fun _ => norm_nonneg _)))

end

end TruthMines.Core.MeasureTheory.GaugeTheory
