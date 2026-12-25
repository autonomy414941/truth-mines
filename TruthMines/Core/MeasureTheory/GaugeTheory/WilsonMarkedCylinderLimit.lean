module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonMarkedBlockLaw
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonMarkedTimeSymmetry
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# The stationary marked Wilson cylinder and convergence of every finite time block
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory Topology

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum

noncomputable section

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
local notation "Cfg" => SliceSpace S N
local notation "Gg" => SliceGaugeGroup (S := S) (N := N)
local notation "μs" => sunProductHaar N (SliceLink S)
local notation "νg" => vertexHaar S N
local notation "H" => (gaugeFixed (S := S) (N := N))
local notation "A" => spatialPhysicalWilsonTransfer (S := S) (N := N)

section UniformActualDensity
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [CompactSpace X] [CompactSpace Z]

/-- Pull back the spatial endpoint kernel and multiply by the continuous
Boltzmann weight of the observed block. -/
def weightedRealKernelPull (b : C(X, ℝ)) (p : C(X, Z)) (f : C(Z, ℂ)) : C(X, ℝ) :=
  ⟨fun x => b x * (f (p x)).re, b.continuous.mul
    (Complex.continuous_re.comp (f.continuous.comp p.continuous))⟩

theorem continuous_weightedRealKernelPull (b : C(X, ℝ)) (p : C(X, Z)) :
    Continuous (weightedRealKernelPull b p) := by
  refine (show LipschitzWith ‖b‖₊ (weightedRealKernelPull b p) from ?_).continuous
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [dist_eq_norm, dist_eq_norm]
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg b) (norm_nonneg (f-g)))).2
  intro x
  change ‖b x * (f (p x)).re - b x * (g (p x)).re‖ ≤ ‖b‖ * ‖f-g‖
  rw [← mul_sub, norm_mul, ← Complex.sub_re]
  have h : ‖(f (p x) - g (p x)).re‖ ≤ ‖f-g‖ :=
    ((Real.norm_eq_abs _).trans_le (Complex.abs_re_le_norm _)).trans
      ((f-g).norm_coe_le_norm (p x))
  exact mul_le_mul (b.norm_coe_le_norm x) h (norm_nonneg _) (norm_nonneg _)

section Integrate
variable [MeasurableSpace X] [BorelSpace X]

private theorem continuousMap_integrable (μ : Measure X) [IsProbabilityMeasure μ]
    (f : C(X, ℝ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- On a compact probability reference space integration is continuous in
the uniform norm of real densities. -/
theorem continuous_integral_uniformDensity (μ : Measure X) [IsProbabilityMeasure μ] :
    Continuous (fun f : C(X, ℝ) => ∫ x, f x ∂μ) := by
  refine (show LipschitzWith 1 (fun f : C(X, ℝ) => ∫ x, f x ∂μ) from ?_).continuous
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← integral_sub (continuousMap_integrable μ f) (continuousMap_integrable μ g)]
  calc
    _ ≤ ∫ x, ‖f x - g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x, ‖f-g‖ ∂μ := integral_mono
      ((continuousMap_integrable μ f).sub (continuousMap_integrable μ g)).norm
      (integrable_const _) (fun x => (f-g).norm_coe_le_norm x)
    _ = _ := by simp

/-- Package a normalized nonnegative continuous density as the ordinary
Mathlib probability measure on the same Borel space. -/
def probabilityMeasure_of_uniformDensity (μ : Measure X) [IsProbabilityMeasure μ]
    (f : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) (hm : (∫ x, f x ∂μ) = 1) :
    ProbabilityMeasure X :=
  ⟨μ.withDensity (fun x => ENNReal.ofReal (f x)), by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (continuousMap_integrable μ f) (Eventually.of_forall hf),
      hm, ENNReal.ofReal_one]⟩

private theorem integral_probabilityMeasure_of_uniformDensity (μ : Measure X)
    [IsProbabilityMeasure μ] (f g : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) (hm : (∫ x, f x ∂μ) = 1) :
    (∫ x, g x ∂((probabilityMeasure_of_uniformDensity μ f hf hm).toMeasure)) =
      ∫ x, f x * g x ∂μ := by
  change (∫ x, g x ∂(μ.withDensity fun x => ENNReal.ofReal (f x))) = _
  have hM : AEMeasurable (fun x : X => ENNReal.ofReal (f x)) μ :=
    (ENNReal.continuous_ofReal.comp f.continuous).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hM
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hf _), smul_eq_mul]

/-- The same uniform-density limit determines the weak limit used for
the compact product path construction. -/
theorem tendsto_probabilityMeasures_of_uniformDensity (μ : Measure X) [IsProbabilityMeasure μ]
    (f : ℕ → C(X, ℝ)) (g : C(X, ℝ)) (hf : ∀ n x, 0 ≤ f n x) (hg : ∀ x, 0 ≤ g x)
    (hmf : ∀ n, (∫ x, f n x ∂μ) = 1) (hmg : (∫ x, g x ∂μ) = 1)
    (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => probabilityMeasure_of_uniformDensity μ (f n) (hf n) (hmf n))
      atTop (𝓝 (probabilityMeasure_of_uniformDensity μ g hg hmg)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro q
  let B : C(X, ℝ) := ⟨q,q.continuous⟩
  have hC : Tendsto (fun n => f n * B) atTop (𝓝 (g * B)) := h.mul tendsto_const_nhds
  have hL : Tendsto (fun n => ∫ x, f n x * B x ∂μ) atTop (𝓝 (∫ x, g x * B x ∂μ)) :=
    (continuous_integral_uniformDensity μ).continuousAt.tendsto.comp hC
  change Tendsto
    (fun n => ∫ x, B x ∂(probabilityMeasure_of_uniformDensity μ (f n) (hf n) (hmf n)).toMeasure)
    atTop (𝓝 (∫ x, B x ∂(probabilityMeasure_of_uniformDensity μ g hg hmg).toMeasure))
  simp_rw [integral_probabilityMeasure_of_uniformDensity μ _ B]
  exact hL

end Integrate
end UniformActualDensity

section DensityLimit

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private theorem real_withDensity_apply (μ : Measure X) [IsProbabilityMeasure μ]
    (f : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) {s : Set X} (hs : MeasurableSet s) :
    ((μ.withDensity fun x => ENNReal.ofReal (f x)) s).toReal = ∫ x in s, f x ∂μ := by
  have hI : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rw [withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hI.restrict (Eventually.of_forall hf),
    ENNReal.toReal_ofReal]
  exact integral_nonneg hf

/-- Uniform convergence of nonnegative continuous densities on a compact
probability reference space controls the difference on every measurable
set simultaneously, in the total-variation convention using events. -/
theorem density_uniform_tendsto_totalVariation (μ : Measure X) [IsProbabilityMeasure μ]
    (f : ℕ → C(X, ℝ)) (g : C(X, ℝ)) (hf : ∀ n x, 0 ≤ f n x) (hg : ∀ x, 0 ≤ g x)
    (h : Tendsto f atTop (𝓝 g)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : Set X, MeasurableSet s →
      |((μ.withDensity fun x => ENNReal.ofReal (f n x)) s).toReal -
        ((μ.withDensity fun x => ENNReal.ofReal (g x)) s).toReal| ≤ ε := by
  filter_upwards [h.eventually (Metric.ball_mem_nhds g hε)] with n hn s hs
  have hfn : Integrable (f n) μ :=
    (f n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgn : Integrable g μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff : ‖f n - g‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hn
  rw [real_withDensity_apply μ _ (hf n) hs, real_withDensity_apply μ _ hg hs,
    ← integral_sub hfn.restrict hgn.restrict, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x in s, ‖f n x - g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x in s, ε ∂μ := by
      refine integral_mono (hfn.restrict.sub hgn.restrict).norm (integrable_const ε) fun x => ?_
      exact ((f n - g).norm_coe_le_norm x).trans hdiff.le
    _ ≤ ε := by
      rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
      have hμ : (μ s).toReal ≤ 1 := by
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using (prob_le_one (μ := μ) (s := s)))
      nlinarith [ENNReal.toReal_nonneg (a := μ s)]

end DensityLimit
section GeneralWindowLimits
variable {X Y : Type*}

section MeasurableBlocks

variable [MeasurableSpace X] [MeasurableSpace Y]

/-- A consecutive window of spatial slice fields and the temporal links
joining them. The final spatial field is included but has no outgoing
link in this window. -/
def integerTimeBlock (a : ℤ) (k : ℕ) (x : ℤ → X × Y) :
    (Fin (k+1) → X) × (Fin k → Y) :=
  (fun i => (x (a + (i.val : ℤ))).1, fun i => (x (a + (i.val : ℤ))).2)

theorem measurable_integerTimeBlock (a : ℤ) (k : ℕ) :
    Measurable (integerTimeBlock (X := X) (Y := Y) a k) :=
  (Measurable.of_eval fun i => (measurable_pi_apply (a+(i.val : ℤ))).fst).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply (a+(i.val : ℤ))).snd)

private theorem intTimeBlock_prob_ext (μ ν : ProbabilityMeasure (ℤ → X × Y))
    (h : ∀ (a : ℤ) (k : ℕ), μ.map (integerTimeBlock a k) = ν.map (integerTimeBlock a k)) :
    μ = ν := by
  let P (J : Finset ℤ) := μ.toMeasure.map (J.restrict : (ℤ → X × Y) → (J → X × Y))
  have hP (J : Finset ℤ) : IsFiniteMeasure (P J) := by
    unfold P
    infer_instance
  have hμ : IsProjectiveLimit μ.toMeasure P := fun _ => rfl
  have hν : IsProjectiveLimit ν.toMeasure P := by
    intro J
    let m := J.sup fun j : ℤ => j.natAbs
    let k := m + m + 1
    let a : ℤ := -(m : ℤ)
    have hb (j : J) : -(m : ℤ) ≤ j.val ∧ j.val ≤ (m : ℤ) := by
      have hj : j.val.natAbs ≤ m := Finset.le_sup (f := Int.natAbs) j.property
      cases hjv : j.val with
      | ofNat l =>
          have hl : l ≤ m := by simpa [hjv] using hj
          change -(m : ℤ) ≤ (l : ℤ) ∧ (l : ℤ) ≤ (m : ℤ)
          exact ⟨(neg_nonpos.mpr (Int.natCast_nonneg m)).trans (Int.natCast_nonneg l),
            by exact_mod_cast hl⟩
      | negSucc l => simp [hjv] at hj; omega
    let i (j : J) : Fin k := ⟨(j.val + (m : ℤ)).toNat, by have := hb j; dsimp [k]; omega⟩
    have hi (j : J) : a + ((i j).val : ℤ) = j := by
      have := hb j
      dsimp [a, i]
      omega
    let recover (z : (Fin (k+1) → X) × (Fin k → Y)) (j : J) :=
      (z.1 (i j).castSucc, z.2 (i j))
    have hrec : Measurable recover := Measurable.of_eval fun j =>
      ((measurable_pi_apply _).comp measurable_fst).prodMk
        ((measurable_pi_apply _).comp measurable_snd)
    have he : recover ∘ integerTimeBlock a k = J.restrict := by
      funext x j
      change ((x (a + ((i j).val : ℤ))).1, (x (a + ((i j).val : ℤ))).2) = x j
      rw [hi]
    have hm := congrArg ProbabilityMeasure.toMeasure (h a k)
    simp only [ProbabilityMeasure.toMeasure_map] at hm
    change ν.toMeasure.map _ = μ.toMeasure.map _
    rw [← he, ← Measure.map_map hrec (measurable_integerTimeBlock a k),
      ← Measure.map_map hrec (measurable_integerTimeBlock a k), hm]
  exact Subtype.ext (hμ.unique hν)

end MeasurableBlocks

section CompactBlocks

variable [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [CompactSpace X] [CompactSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

omit [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] in
theorem continuous_integerTimeBlock (a : ℤ) (k : ℕ) :
    Continuous (integerTimeBlock (X := X) (Y := Y) a k) :=
  (continuous_pi fun i => (continuous_apply (a+(i.val : ℤ))).fst).prodMk
    (continuous_pi fun i => (continuous_apply (a+(i.val : ℤ))).snd)

/-- On compact path space the consecutive finite-time laws determine the
weak limit. This uses actual countable-product Borel measures. -/
theorem exists_pathLimit_of_timeBlock_limits (μn : ℕ → ProbabilityMeasure (ℤ → X × Y))
    (σ : (a : ℤ) → (k : ℕ) → ProbabilityMeasure ((Fin (k+1) → X) × (Fin k → Y)))
    (h : ∀ a k, Tendsto (fun n => (μn n).map (integerTimeBlock a k)) atTop (𝓝 (σ a k))) :
    ∃ μ : ProbabilityMeasure (ℤ → X × Y), Tendsto μn atTop (𝓝 μ) ∧
      ∀ a k, μ.map (integerTimeBlock a k) = σ a k := by
  have hu : IsCompact (Set.univ : Set (ProbabilityMeasure (ℤ → X × Y))) := isCompact_univ
  obtain ⟨μ,_,hμ⟩ := hu.exists_mapClusterPt (f := (atTop : Filter ℕ))
    (u := μn) (by simp)
  have hlim (ν : ProbabilityMeasure (ℤ → X × Y)) (hn : MapClusterPt ν atTop μn)
      (a : ℤ) (k : ℕ) : ν.map (integerTimeBlock a k) = σ a k := by
    have hb : ContinuousAt
        (fun ν' : ProbabilityMeasure (ℤ → X × Y) => ν'.map (integerTimeBlock a k)) ν :=
      (ProbabilityMeasure.continuous_map (continuous_integerTimeBlock a k)).continuousAt
    have hh := MapClusterPt.continuousAt_comp hb hn
    let g := 𝓝 (ν.map (integerTimeBlock a k)) ⊓
      Filter.map (fun n => (μn n).map (integerTimeBlock a k)) atTop
    have : g.NeBot := hh.clusterPt
    apply tendsto_nhds_unique (f := id) (l := g)
    · exact inf_le_left
    · exact inf_le_right.trans (h a k)
  have hAll (ν : ProbabilityMeasure (ℤ → X × Y)) (hn : MapClusterPt ν atTop μn) : ν = μ :=
    intTimeBlock_prob_ext _ _ fun a k => (hlim ν hn a k).trans (hlim μ hμ a k).symm
  exact ⟨μ, hu.tendsto_nhds_of_unique_mapClusterPt (by simp) (fun ν _ hn => hAll ν hn), hlim μ hμ⟩

end CompactBlocks
end GeneralWindowLimits


section ScaledVisibleDensities

private def visibleWilsonWeightContinuous (β : ℝ) (k : ℕ) : C(VisibleWilsonBlock S N k, ℝ) :=
  ⟨visibleWilsonBlockWeight β (k := k), continuous_visibleWilsonBlockWeight β k⟩

private def visibleWilsonEndpoints (k : ℕ) : C(VisibleWilsonBlock S N k, Cfg × Cfg) :=
  ⟨fun q => (q.1 (Fin.last k),q.1 0),
    ((continuous_apply _).comp continuous_fst).prodMk ((continuous_apply _).comp continuous_fst)⟩

private def unscaledVisibleWilsonDensity (β : ℝ) (k n : ℕ) : C(VisibleWilsonBlock S N k, ℝ) :=
  weightedRealKernelPull (visibleWilsonWeightContinuous β k) (visibleWilsonEndpoints k)
    (vacuumOperatorKernel β (A β ^ n))

private def scaledVisibleWilsonDensity (β : ℝ) (k n : ℕ) : C(VisibleWilsonBlock S N k, ℝ) :=
  weightedRealKernelPull (visibleWilsonWeightContinuous β k) (visibleWilsonEndpoints k)
    (normalizedVacuumTailKernel β n)

private def limitVisibleWilsonDensity (β : ℝ) (r : C(Cfg, ℝ)) (k : ℕ) :
    C(VisibleWilsonBlock S N k, ℝ) :=
  weightedRealKernelPull (visibleWilsonWeightContinuous β k) (visibleWilsonEndpoints k)
    (groundDensityKernel r)

private theorem realWeighted_complex_re (b t : ℝ) (z : ℂ) :
    b * ((t : ℂ) * z).re = t * (b * z.re) := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_left_comm b t z.re

set_option maxHeartbeats 450000 in
private theorem scaledVisible_eq_smul (β : ℝ) (k n : ℕ) :
    scaledVisibleWilsonDensity (S := S) (N := N) β k n =
      (‖A β‖ ^ (n+2))⁻¹ • unscaledVisibleWilsonDensity β k n := by
  apply ContinuousMap.ext
  intro q
  change visibleWilsonBlockWeight β q *
      (normalizedVacuumTailKernel β n (q.1 (Fin.last k),q.1 0)).re =
    (‖A β‖ ^ (n+2))⁻¹ * (visibleWilsonBlockWeight β q *
      (vacuumOperatorKernel β (A β ^ n) (q.1 (Fin.last k),q.1 0)).re)
  rw [normalizedVacuumTailKernel_apply]
  have hcast : (((‖A β‖ : ℂ) ^ (n+2))⁻¹) =
      ((((‖A β‖ : ℝ) ^ (n+2))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_pow]
  rw [hcast]
  exact realWeighted_complex_re _ _ _

private theorem nonneg_unscaledVisibleWilsonDensity {β : ℝ} (hβ : 0 ≤ β)
    (k n : ℕ) (q : VisibleWilsonBlock S N k) :
    0 ≤ unscaledVisibleWilsonDensity β k n q := by
  have h := congrArg Complex.re
    (integral_rawClosingTailWeight_eq_physical hβ (q.1 (Fin.last k)) (q.1 0) n)
  change 0 ≤ visibleWilsonBlockWeight β q *
    (vacuumOperatorKernel β (A β ^ n) (q.1 (Fin.last k),q.1 0)).re
  rw [← h, Complex.ofReal_re]
  exact mul_nonneg (visibleWilsonBlockWeight_nonneg β k q)
    (integral_nonneg (rawClosingTailWeight_nonneg β (q.1 (Fin.last k)) (q.1 0) n))

private theorem unscaledVisibleWilsonDensity_integral {β : ℝ} (hβ : 0 ≤ β)
    (k n : ℕ) [∀ i, NeZero ((Fin.cons (blockPeriod k n) S : Fin 4 → ℕ) i)] :
    (∫ z, unscaledVisibleWilsonDensity (S := S) (N := N) β k n z
        ∂visibleWilsonBlockHaar S N k) = partitionFunction N (Fin.cons (blockPeriod k n) S) β := by
  let L : Fin 4 → ℕ := Fin.cons (blockPeriod k n) S
  let Z := partitionFunction N L β
  let b := unscaledVisibleWilsonDensity (S := S) (N := N) β k n
  have hpos : 0 < Z := partitionFunction_pos N L β
  have hμ :
      ((visibleWilsonBlockHaar S N k).withDensity (fun q => ENNReal.ofReal (b q / Z))) Set.univ = 1 := by
    have hMap := map_periodicVisibleWilsonBlock_eq_withDensity (S := S) (N := N) hβ k n
    change (wilsonMeasure N L β).map (periodicVisibleWilsonBlock (k := k) (n := n)) =
      (visibleWilsonBlockHaar S N k).withDensity (fun q => ENNReal.ofReal (b q / Z)) at hMap
    rw [← hMap, Measure.map_apply (continuous_periodicVisibleWilsonBlock (S := S) (N := N)
        (k := k) (n := n)).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hI : Integrable (fun q => b q / Z) (visibleWilsonBlockHaar S N k) :=
    (b.continuous.div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNonneg (q : VisibleWilsonBlock S N k) : 0 ≤ b q / Z :=
    div_nonneg (nonneg_unscaledVisibleWilsonDensity hβ k n q) hpos.le
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hNonneg)] at hμ
  have hh := congrArg ENNReal.toReal hμ
  rw [ENNReal.toReal_ofReal (integral_nonneg hNonneg), ENNReal.toReal_one, integral_div Z] at hh
  exact (div_eq_iff hpos.ne').mp hh |>.trans (one_mul Z)

private theorem limitVisible_eq_smul {β : ℝ} (hβ : 0 ≤ β) (r : C(Cfg, ℝ)) (k : ℕ) :
    limitVisibleWilsonDensity β r k =
      ‖A β‖ ^ k •
        (⟨stationaryMarkedBlockDensity β ‖A β‖ r k,
          continuous_stationaryMarkedBlockDensity β ‖A β‖ r k⟩ : C(VisibleWilsonBlock S N k, ℝ)) := by
  apply ContinuousMap.ext
  intro q
  have hT : (‖A β‖ : ℝ) ≠ 0 :=
    (norm_ne_zero_iff (a := (A β : H →L[ℂ] H))).mpr (spatialPhysicalWilsonTransfer_ne_zero hβ)
  change visibleWilsonBlockWeight β q * (r (q.1 (Fin.last k)) * r (q.1 0)) = ‖A β‖ ^ k *
    (visibleWilsonBlockWeight β q * r (q.1 0) * r (q.1 (Fin.last k)) / ‖A β‖ ^ k)
  field_simp

end ScaledVisibleDensities


section FiniteMarginalLimits

private def visibleBlockProbability (β : ℝ) (k n : ℕ) : ProbabilityMeasure (VisibleWilsonBlock S N k) := by
  let _ : ∀ i, NeZero ((Fin.cons (blockPeriod k n) S : Fin 4 → ℕ) i) :=
    periodicConsLengths_positive S (blockPeriod k n)
  let L : Fin 4 → ℕ := Fin.cons (blockPeriod k n) S
  exact ProbabilityMeasure.map (⟨wilsonMeasure N L β, inferInstance⟩ :
    ProbabilityMeasure (GaugeConfig N L)) (periodicVisibleWilsonBlock (S := S) (N := N) (k := k) (n := n))

private def stationaryMarkedBlockDensityC (β top : ℝ) (r : C(Cfg, ℝ)) (k : ℕ) :
    C(VisibleWilsonBlock S N k, ℝ) :=
  ⟨stationaryMarkedBlockDensity β top r k, continuous_stationaryMarkedBlockDensity β top r k⟩

private def normalizedScaledVisibleDensity (β : ℝ) (k n : ℕ) : C(VisibleWilsonBlock S N k, ℝ) :=
  (∫ z, scaledVisibleWilsonDensity β k n z ∂visibleWilsonBlockHaar S N k)⁻¹ •
    scaledVisibleWilsonDensity β k n

private theorem normalizedScaledVisibleDensity_eq {β : ℝ} (hβ : 0 ≤ β) (k n : ℕ)
    [∀ i, NeZero ((Fin.cons (blockPeriod k n) S : Fin 4 → ℕ) i)]
    (q : VisibleWilsonBlock S N k) :
    normalizedScaledVisibleDensity β k n q =
      unscaledVisibleWilsonDensity β k n q /
        partitionFunction N (Fin.cons (blockPeriod k n) S) β := by
  let _ : ∀ i, NeZero ((Fin.cons (blockPeriod k n) S : Fin 4 → ℕ) i) :=
    periodicConsLengths_positive S (blockPeriod k n)
  let top := ‖A β‖
  let c := (top ^ (n+2))⁻¹
  let Z := partitionFunction N (Fin.cons (blockPeriod k n) S) β
  have hc : c ≠ 0 := inv_ne_zero (pow_ne_zero _
    ((norm_ne_zero_iff (a := (A β : H →L[ℂ] H))).mpr (spatialPhysicalWilsonTransfer_ne_zero hβ)))
  have hZ : Z ≠ 0 := (partitionFunction_pos N (Fin.cons (blockPeriod k n) S) β).ne'
  unfold normalizedScaledVisibleDensity
  rw [scaledVisible_eq_smul (S := S) (N := N) β k n]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
  rw [unscaledVisibleWilsonDensity_integral hβ k n]
  change (c * Z)⁻¹ * (c * unscaledVisibleWilsonDensity β k n q) =
    unscaledVisibleWilsonDensity β k n q / Z
  field_simp

private theorem visibleBlockProbability_toMeasure_eq {β : ℝ} (hβ : 0 ≤ β) (k n : ℕ) :
    (visibleBlockProbability (S := S) (N := N) β k n).toMeasure =
      (visibleWilsonBlockHaar S N k).withDensity (fun q =>
        ENNReal.ofReal (normalizedScaledVisibleDensity β k n q)) := by
  let _ : ∀ i, NeZero ((Fin.cons (blockPeriod k n) S : Fin 4 → ℕ) i) :=
    periodicConsLengths_positive S (blockPeriod k n)
  change (wilsonMeasure N (Fin.cons (blockPeriod k n) S) β).map
    (periodicVisibleWilsonBlock (k := k) (n := n)) = _
  rw [map_periodicVisibleWilsonBlock_eq_withDensity hβ k n]
  congr 1
  funext q
  exact congrArg ENNReal.ofReal (normalizedScaledVisibleDensity_eq hβ k n q).symm

private theorem normalizedScaledVisibleDensity_nonneg {β : ℝ} (hβ : 0 ≤ β) (k n : ℕ)
    (q : VisibleWilsonBlock S N k) : 0 ≤ normalizedScaledVisibleDensity β k n q := by
  let _ : ∀ i, NeZero ((Fin.cons (blockPeriod k n) S : Fin 4 → ℕ) i) :=
    periodicConsLengths_positive S (blockPeriod k n)
  rw [normalizedScaledVisibleDensity_eq hβ k n q]
  exact div_nonneg (nonneg_unscaledVisibleWilsonDensity hβ k n q) (partitionFunction_pos N (Fin.cons (blockPeriod k n) S) β).le

private theorem normalizedScaledVisibleDensity_integral {β : ℝ} (hβ : 0 ≤ β) (k n : ℕ) :
    (∫ q, normalizedScaledVisibleDensity (S := S) (N := N) β k n q
        ∂visibleWilsonBlockHaar S N k) = 1 := by
  let _ : ∀ i, NeZero ((Fin.cons (blockPeriod k n) S : Fin 4 → ℕ) i) :=
    periodicConsLengths_positive S (blockPeriod k n)
  simp_rw [normalizedScaledVisibleDensity_eq hβ k n, integral_div, unscaledVisibleWilsonDensity_integral hβ k n]
  exact div_self (partitionFunction_pos N (Fin.cons (blockPeriod k n) S) β).ne'

private theorem normalizedScaledVisibleDensity_tendsto {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U)
    (hRep : ω.1 = sliceToLp (realSlice r)) (hNorm : ‖ω‖ = 1)
    (hω : A β ω = (‖A β‖ : ℂ) • ω)
    (hPowers : Tendsto (fun n : ℕ => ((((‖A β‖ : ℂ)⁻¹) • A β) ^ n)) atTop
      (𝓝 (ℂ ∙ ω).starProjection)) (k : ℕ) :
    Tendsto (normalizedScaledVisibleDensity (S := S) (N := N) β k) atTop
      (𝓝 (stationaryMarkedBlockDensityC β ‖A β‖ r k)) := by
  let m := visibleWilsonBlockHaar S N k
  let F := scaledVisibleWilsonDensity (S := S) (N := N) β k
  let G := limitVisibleWilsonDensity β r k
  let B := stationaryMarkedBlockDensityC β ‖A β‖ r k
  let c := ‖A β‖ ^ k
  have hc : c ≠ 0 := pow_ne_zero _
    ((norm_ne_zero_iff (a := (A β : H →L[ℂ] H))).mpr (spatialPhysicalWilsonTransfer_ne_zero hβ))
  have hF : Tendsto F atTop (𝓝 G) :=
    (continuous_weightedRealKernelPull (visibleWilsonWeightContinuous β k)
      (visibleWilsonEndpoints k)).continuousAt.tendsto.comp
      (normalizedVacuumTailKernel_tendsto hβ ω r hNorm hRep hω hPowers)
  have hG : G = c • B := limitVisible_eq_smul hβ r k
  have hMass : (∫ q, G q ∂m) = c := by
    rw [hG]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
    rw [show (∫ q, B q ∂m) = 1 from
      integral_actualStationaryMarkedBlock hβ ω r hr hRep hNorm hω k, mul_one]
  have hMassLim : Tendsto (fun n => ∫ q, F n q ∂m) atTop (𝓝 c) :=
    hMass ▸ ((continuous_integral_uniformDensity m).continuousAt.tendsto.comp hF)
  have h := (hMassLim.inv₀ hc).smul hF
  change Tendsto (normalizedScaledVisibleDensity β k) atTop (𝓝 (c⁻¹ • G)) at h
  rwa [hG, inv_smul_smul₀ hc] at h

end FiniteMarginalLimits


local instance (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (N k : ℕ) :
    OpensMeasurableSpace (VisibleWilsonBlock S N k) :=
  @BorelSpace.opensMeasurable (VisibleWilsonBlock S N k) _ _
    (inferInstance : BorelSpace (VisibleWilsonBlock S N k))

local instance (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (N : ℕ) :
    BorelSpace (ℤ → SliceSpace S N × SliceGaugeGroup (S := S) (N := N)) := by
  let _ : ∀ i : ℤ, SecondCountableTopology (SliceSpace S N × SliceGaugeGroup (S := S) (N := N)) :=
    fun _ => inferInstance
  let _ : ∀ i : ℤ, BorelSpace (SliceSpace S N × SliceGaugeGroup (S := S) (N := N)) :=
    fun _ => inferInstance
  exact Pi.borelSpace

section WeakAndTVMarkedBlocks

private def stationaryMarkedBlockProbability {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U)
    (hRep : ω.1 = sliceToLp (realSlice r)) (hNorm : ‖ω‖ = 1)
    (hω : A β ω = (‖A β‖ : ℂ) • ω) (k : ℕ) : ProbabilityMeasure (VisibleWilsonBlock S N k) :=
  ⟨stationaryMarkedBlockMeasure β ‖A β‖ r k,
    actualStationaryMarkedBlock_isProbability hβ ω r hr hRep hNorm hω k⟩

private theorem visibleBlockProbability_tendsto {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U)
    (hRep : ω.1 = sliceToLp (realSlice r)) (hNorm : ‖ω‖ = 1)
    (hω : A β ω = (‖A β‖ : ℂ) • ω)
    (hPowers : Tendsto (fun n : ℕ => ((((‖A β‖ : ℂ)⁻¹) • A β) ^ n)) atTop
      (𝓝 (ℂ ∙ ω).starProjection)) (k : ℕ) :
    Tendsto (visibleBlockProbability (S := S) (N := N) β k) atTop
      (𝓝 (stationaryMarkedBlockProbability hβ ω r hr hRep hNorm hω k)) := by
  let μ := visibleWilsonBlockHaar S N k
  let F := normalizedScaledVisibleDensity (S := S) (N := N) β k
  let B := stationaryMarkedBlockDensityC β ‖A β‖ r k
  have hF (n x) : 0 ≤ F n x := normalizedScaledVisibleDensity_nonneg hβ k n x
  have hB (x) : 0 ≤ B x := nonneg_stationaryMarkedBlockDensity β ‖A β‖ (norm_nonneg (A β : H →L[ℂ] H))
    r (fun U => (hr U).le) k x
  have hmF (n) : (∫ x, F n x ∂μ) = 1 := normalizedScaledVisibleDensity_integral hβ k n
  have hmB : (∫ x, B x ∂μ) = 1 := integral_actualStationaryMarkedBlock hβ ω r hr hRep hNorm hω k
  have h := tendsto_probabilityMeasures_of_uniformDensity μ F B hF hB hmF hmB
    (normalizedScaledVisibleDensity_tendsto hβ ω r hr hRep hNorm hω hPowers k)
  have hEq (n : ℕ) : probabilityMeasure_of_uniformDensity μ (F n) (hF n) (hmF n) =
      visibleBlockProbability β k n := by
    apply Subtype.ext
    exact (visibleBlockProbability_toMeasure_eq hβ k n).symm
  have hEq' : probabilityMeasure_of_uniformDensity μ B hB hmB =
      stationaryMarkedBlockProbability hβ ω r hr hRep hNorm hω k := by
    apply Subtype.ext
    rfl
  simpa only [hEq,hEq'] using h

private theorem visibleBlockProbability_totalVariation {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U)
    (hRep : ω.1 = sliceToLp (realSlice r)) (hNorm : ‖ω‖ = 1)
    (hω : A β ω = (‖A β‖ : ℂ) • ω)
    (hPowers : Tendsto (fun n : ℕ => ((((‖A β‖ : ℂ)⁻¹) • A β) ^ n)) atTop
      (𝓝 (ℂ ∙ ω).starProjection)) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : Set (VisibleWilsonBlock S N k), MeasurableSet s →
      |((visibleBlockProbability (S := S) (N := N) β k n).toMeasure s).toReal -
        ((stationaryMarkedBlockMeasure β ‖A β‖ r k) s).toReal| ≤ ε := by
  let μ := visibleWilsonBlockHaar S N k
  let F := normalizedScaledVisibleDensity (S := S) (N := N) β k
  let B := stationaryMarkedBlockDensityC β ‖A β‖ r k
  have hF (n x) : 0 ≤ F n x := normalizedScaledVisibleDensity_nonneg hβ k n x
  have hB (x) : 0 ≤ B x := nonneg_stationaryMarkedBlockDensity β ‖A β‖ (norm_nonneg (A β : H →L[ℂ] H))
    r (fun U => (hr U).le) k x
  simpa only [visibleBlockProbability_toMeasure_eq hβ, stationaryMarkedBlockMeasure, F, B, μ, stationaryMarkedBlockDensityC, ContinuousMap.coe_mk] using
    (density_uniform_tendsto_totalVariation μ F B hF hB
      (normalizedScaledVisibleDensity_tendsto hβ ω r hr hRep hNorm hω hPowers k) ε hε)

end WeakAndTVMarkedBlocks


local instance (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (N : ℕ) :
    T2Space (ProbabilityMeasure (ℤ → SliceSpace S N × SliceGaugeGroup (S := S) (N := N))) := by
  let X := SliceSpace S N × SliceGaugeGroup (S := S) (N := N)
  let _ : ∀ i : ℤ, SecondCountableTopology X := fun _ => inferInstance
  let _ : ∀ i : ℤ, RegularSpace X := fun _ => inferInstance
  let _ : SecondCountableTopology (ℤ → X) := inferInstance
  let _ : RegularSpace (ℤ → X) := inferInstance
  let _ : TopologicalSpace.PseudoMetrizableSpace (ℤ → X) :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology (ℤ → X)
  exact ProbabilityMeasure.t2Space _

section WholeMarkedCylinder

/-- Actual periodic Wilson laws for time extents `n + 2`, lifted to all
integer times at the same fixed spatial extent and coupling. -/
@[no_expose] def periodicMarkedWilsonSequence (β : ℝ) (n : ℕ) : ProbabilityMeasure (ℤ → Cfg × Gg) := by
  let _ : ∀ i, NeZero ((Fin.cons (n+2) S : Fin 4 → ℕ) i) := periodicConsLengths_positive S (n+2)
  exact periodicWilsonTimeLaw (S := S) (N := N) β (n+2)

/-- Each term of `periodicMarkedWilsonSequence` is the genuine periodic
Wilson time-path probability law at temporal extent `n + 2`. -/
theorem periodicMarkedWilsonSequence_eq (β : ℝ) (n : ℕ)
    [hL : ∀ i, NeZero ((Fin.cons (n+2) S : Fin 4 → ℕ) i)] :
    periodicMarkedWilsonSequence (S := S) (N := N) β n =
      periodicWilsonTimeLaw (S := S) (N := N) β (n+2) := by
  unfold periodicMarkedWilsonSequence
  have hInst : periodicConsLengths_positive S (n + 2) = hL := Subsingleton.elim _ _
  subst hInst
  rfl

omit [∀ j, NeZero (S j)] in
private theorem visibleWilsonBlock_eq_timeBlock_zero {k n : ℕ}
    (U : GaugeConfig N (Fin.cons (blockPeriod k n) S)) :
    periodicVisibleWilsonBlock (k := k) (n := n) U =
      integerTimeBlock 0 k (periodicWilsonTimePath U) := by
  unfold periodicVisibleWilsonBlock integerTimeBlock periodicWilsonTimePath
  simp only [zero_add, Int.cast_natCast]

private theorem periodicWilsonTimeLaw_map_block (β : ℝ) (k n : ℕ)
    [∀ i, NeZero ((Fin.cons (blockPeriod k n) S : Fin 4 → ℕ) i)] (a : ℤ) :
    (periodicWilsonTimeLaw (S := S) (N := N) β (blockPeriod k n)).map (integerTimeBlock a k) =
      visibleBlockProbability β k n := by
  let T := blockPeriod k n
  let L : Fin 4 → ℕ := Fin.cons T S
  let _ : NeZero T := blockPeriod_neZero k n
  let e := timeShiftConfig (N := N) (L := L) ((a : ℤ) : ZMod (L 0))
  have hEq : integerTimeBlock a k ∘ (periodicWilsonTimePath (S := S) (N := N) (T := T)) =
      periodicVisibleWilsonBlock (k := k) (n := n) ∘ e := by
    funext U
    rw [Function.comp_apply, Function.comp_apply, visibleWilsonBlock_eq_timeBlock_zero,
      show periodicWilsonTimePath (e U) = markedTimeTranslation a (periodicWilsonTimePath U)
        from periodicWilsonTimePath_timeShift U a]
    apply Prod.ext <;> funext i <;> simp [integerTimeBlock, markedTimeTranslation, add_comm]
  have hLift := measurable_periodicWilsonTimePath (S := S) (N := N) (T := T)
  have hBlock := measurable_integerTimeBlock (X := Cfg) (Y := Gg) a k
  have hVis := (continuous_periodicVisibleWilsonBlock (S := S) (N := N) (k := k) (n := n)).measurable
  have hPres := measurePreserving_wilsonTimeShift (N := N) (L := L) β ((a : ℤ) : ZMod (L 0))
  apply Subtype.ext
  change Measure.map (integerTimeBlock a k) (Measure.map periodicWilsonTimePath
    (wilsonMeasure N L β)) = Measure.map periodicVisibleWilsonBlock (wilsonMeasure N L β)
  rw [Measure.map_map hBlock hLift, hEq, ← Measure.map_map hVis hPres.measurable, hPres.map_eq]

private theorem shifted_periodicMarkedWilsonSequence_map_block (β : ℝ) (k n : ℕ) (a : ℤ) :
    (periodicMarkedWilsonSequence (S := S) (N := N) β (n+k)).map (integerTimeBlock a k) =
      visibleBlockProbability β k n := by
  let _ : ∀ i, NeZero ((Fin.cons (blockPeriod k n) S : Fin 4 → ℕ) i) :=
    periodicConsLengths_positive S (blockPeriod k n)
  have hP := periodicWilsonTimeLaw_map_block (S := S) (N := N) β k n a
  unfold periodicMarkedWilsonSequence
  simpa only [blockPeriod, Nat.add_assoc, Nat.add_comm n k] using hP

private theorem periodicMarkedWilsonSequence_tendsto_block {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U) (hRep : ω.1 = sliceToLp (realSlice r))
    (hNorm : ‖ω‖ = 1) (hω : A β ω = (‖A β‖ : ℂ) • ω)
    (hPowers : Tendsto (fun n : ℕ => ((((‖A β‖ : ℂ)⁻¹) • A β) ^ n)) atTop
      (𝓝 (ℂ ∙ ω).starProjection)) (a : ℤ) (k : ℕ) :
    Tendsto (fun n => (periodicMarkedWilsonSequence (S := S) (N := N) β n).map
      (integerTimeBlock a k)) atTop (𝓝 (stationaryMarkedBlockProbability hβ ω r hr hRep hNorm hω k)) := by
  apply (tendsto_add_atTop_iff_nat k).mp
  simpa only [shifted_periodicMarkedWilsonSequence_map_block] using
    (visibleBlockProbability_tendsto hβ ω r hr hRep hNorm hω hPowers k)

private theorem periodicMarkedWilsonSequence_totalVariation {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U) (hRep : ω.1 = sliceToLp (realSlice r))
    (hNorm : ‖ω‖ = 1) (hω : A β ω = (‖A β‖ : ℂ) • ω)
    (hPowers : Tendsto (fun n : ℕ => ((((‖A β‖ : ℂ)⁻¹) • A β) ^ n)) atTop
      (𝓝 (ℂ ∙ ω).starProjection)) (a : ℤ) (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ B : Set (VisibleWilsonBlock S N k), MeasurableSet B →
      |(((periodicMarkedWilsonSequence (S := S) (N := N) β n).map (integerTimeBlock a k)).toMeasure B).toReal
        - ((stationaryMarkedBlockMeasure β ‖A β‖ r k) B).toReal| ≤ ε := by
  rw [← map_add_atTop_eq_nat k]
  simpa only [Filter.eventually_map, shifted_periodicMarkedWilsonSequence_map_block] using
    visibleBlockProbability_totalVariation hβ ω r hr hRep hNorm hω hPowers k ε hε

/-- On each fixed finite spatial torus, actual Wilson probability laws
converge as the time circumference tends to infinity to a stationary,
orientation-reversible marked Markov law. On every finite consecutive
block the convergence controls all measurable events simultaneously. -/
theorem exists_fixedSpatialWilson_marked_time_limit {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (ω : H) (r : C(Cfg, ℝ)) (η : ProbabilityMeasure (ℤ → Cfg × Gg)),
      ‖ω‖ = 1 ∧ ω.1 = sliceToLp (realSlice r) ∧ (∀ U, 0 < r U) ∧
      A β ω = (‖A β‖ : ℂ) • ω ∧
      Tendsto (periodicMarkedWilsonSequence β) atTop (𝓝 η) ∧
      (∀ a k, (η.map (integerTimeBlock a k)).toMeasure = stationaryMarkedBlockMeasure β ‖A β‖ r k) ∧
      (∀ a k,
        (((η.map (integerTimeBlock a k)).toMeasure).compProd
          ((vacuumSlabKernel β ‖A β‖ r).comap
            (fun q : VisibleWilsonBlock S N k => q.1 (Fin.last k))
            ((measurable_pi_apply (Fin.last k)).comp measurable_fst))).map
          (appendMarkedBlock Cfg Gg k) =
        (η.map (integerTimeBlock a (k + 1))).toMeasure) ∧
      (∀ a,
        ((η.map (integerTimeBlock a 1)).toMeasure).map
          (fun q : VisibleWilsonBlock S N 1 => (q.1 0, (q.1 1, q.2 0))) =
        vacuumWilsonEdgeLaw β ‖A β‖ r) ∧
      (∀ a, η.map (markedTimeTranslation a) = η) ∧ η.map markedTimeReversal = η ∧
      (∀ a k (ε : ℝ), 0 < ε →
        ∀ᶠ n in atTop, ∀ B : Set (VisibleWilsonBlock S N k), MeasurableSet B →
          |(((periodicMarkedWilsonSequence (S := S) (N := N) β n).map
                 (integerTimeBlock a k)).toMeasure B).toReal -
            ((η.map (integerTimeBlock a k)).toMeasure B).toReal| ≤ ε) := by
  obtain ⟨ω,r,hNorm,hRep,hr,hω,hPowers⟩ :=
    exists_Wilson_positive_ground_operatorNorm_limit (S := S) (N := N) hβ
  let M := periodicMarkedWilsonSequence (S := S) (N := N) β
  let Q (_ : ℤ) (k : ℕ) := stationaryMarkedBlockProbability hβ ω r hr hRep hNorm hω k
  obtain ⟨η,hη,hBlocks⟩ := exists_pathLimit_of_timeBlock_limits M Q
    (periodicMarkedWilsonSequence_tendsto_block hβ ω r hr hRep hNorm hω hPowers)
  have hB (a : ℤ) (k : ℕ) :
      (η.map (integerTimeBlock a k)).toMeasure = stationaryMarkedBlockMeasure β ‖A β‖ r k :=
    congrArg ProbabilityMeasure.toMeasure (hBlocks a k)
  have hS (a : ℤ) : η.map (markedTimeTranslation a) = η := by
    have h := (ProbabilityMeasure.continuous_map
      (continuous_markedTimeTranslation (S := S) (N := N) a)).continuousAt.tendsto.comp hη
    have h' : Tendsto (fun n => (M n).map (markedTimeTranslation a)) atTop (𝓝 η) := by
      apply hη.congr
      intro n
      let _ : ∀ i, NeZero ((Fin.cons (n+2) S : Fin 4 → ℕ) i) :=
        periodicConsLengths_positive S (n+2)
      exact (periodicWilsonTimeLaw_stationary (S := S) (N := N) β (n+2) a).symm
    exact tendsto_nhds_unique h h'
  have hR : η.map markedTimeReversal = η := by
    have h := (ProbabilityMeasure.continuous_map
      (continuous_markedTimeReversal (S := S) (N := N))).continuousAt.tendsto.comp hη
    have h' : Tendsto (fun n => (M n).map markedTimeReversal) atTop (𝓝 η) := by
      apply hη.congr
      intro n
      let _ : ∀ i, NeZero ((Fin.cons (n+2) S : Fin 4 → ℕ) i) :=
        periodicConsLengths_positive S (n+2)
      exact (periodicWilsonTimeLaw_reversible (S := S) (N := N) β (n+2)).symm
    exact tendsto_nhds_unique h h'
  have hM (a : ℤ) (k : ℕ) :
      (((η.map (integerTimeBlock a k)).toMeasure).compProd
        ((vacuumSlabKernel β ‖A β‖ r).comap
          (fun q : VisibleWilsonBlock S N k => q.1 (Fin.last k))
          ((measurable_pi_apply (Fin.last k)).comp measurable_fst))).map
        (appendMarkedBlock Cfg Gg k) =
      (η.map (integerTimeBlock a (k + 1))).toMeasure := by
    rw [hB a k, hB a (k + 1)]
    exact stationaryMarkedBlock_compProd_vacuumSlabKernel hβ ω r hr hRep hNorm hω k
  have hE (a : ℤ) :
      ((η.map (integerTimeBlock a 1)).toMeasure).map
        (fun q : VisibleWilsonBlock S N 1 => (q.1 0, (q.1 1, q.2 0))) =
      vacuumWilsonEdgeLaw β ‖A β‖ r := by
    rw [hB a 1]
    exact stationaryMarkedBlock_one_map_eq_edgeLaw hβ ω r hr hRep hω
  refine ⟨ω,r,η,hNorm,hRep,hr,hω,hη,hB,hM,hE,hS,hR,?_⟩
  intro a k ε hε
  rw [hB a k]
  exact periodicMarkedWilsonSequence_totalVariation hβ ω r hr hRep hNorm hω hPowers a k ε hε

end WholeMarkedCylinder

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum
