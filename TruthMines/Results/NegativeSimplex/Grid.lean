module

public import TruthMines.Results.NegativeSimplex.Link
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Probability.ConditionalProbability

/-!
# Finite mixtures with small within-component mean square error
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Finset
variable {μ ν : Measure E} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Mixture representation with one representative point per component. -/
structure Grid (μ : Measure E) (ι : Type*) [Fintype ι] where
  x : ι → E
  p : ι → ℝ
  part : ι → Measure E
  prob : ∀ i, IsProbabilityMeasure (part i)
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
  mix : (∑ i, ENNReal.ofReal (p i) • part i) = μ
  finite : ∀ i, Integrable (fun y => ‖y-x i‖^2) (part i)
  error : (∑ i, p i * ∫ y, ‖y-x i‖^2 ∂part i) ≤ 1

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem approximation (h : MemLp id 2 μ) :
    ∃ g : SimpleFunc E E, Integrable (fun x => ‖x-g x‖^2) μ ∧ (∫ x, ‖x-g x‖^2 ∂μ) ≤ 1 := by
  obtain ⟨g,hg,hg'⟩ := h.exists_simpleFunc_eLpNorm_sub_lt (by norm_num) one_ne_zero
  have hi := h.sub hg'
  let u := hi.toLp _
  have hn : ‖u‖ ≤ 1 := by
    rw [show ‖u‖ = _ from Lp.norm_toLp _ hi]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hg.le
  refine ⟨g, hi.norm.integrable_sq, le_trans (le_of_eq ?_) (show ‖u‖^2 ≤ 1 by
    nlinarith [norm_nonneg u])⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toLp] with x hx
  dsimp only [u]
  rw [hx, real_inner_self_eq_norm_sq]
  rfl

variable [IsProbabilityMeasure μ]

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
private theorem piece (s : Set E) (hs : MeasurableSet s) (a : E) (h : MemLp id 2 μ) :
    ∃ η : Measure E, IsProbabilityMeasure η ∧ ENNReal.ofReal (μ.real s) • η = μ.restrict s ∧
      Integrable (fun y => ‖y-a‖^2) η := by
  have hi : Integrable (fun y => ‖y-a‖^2) μ :=
    (h.sub (memLp_const a)).norm.integrable_sq
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ s)]
  by_cases hz : μ s = 0
  · exact ⟨μ, inferInstance, by rw [hz, zero_smul, Measure.restrict_eq_zero.mpr hz], hi⟩
  refine ⟨cond μ s, cond_isProbabilityMeasure hz, ?_, ?_⟩
  · ext t ht
    rw [Measure.smul_apply, smul_eq_mul, mul_comm, cond_mul_eq_inter hs, Measure.restrict_apply ht,
      inter_comm]
  · exact hi.restrict.smul_measure (ENNReal.inv_ne_top.mpr hz)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem grid_exists (h : MemLp id 2 μ) : ∃ s : Finset E, Nonempty (Grid μ s) := by
  classical
  obtain ⟨g,hi,he⟩ := approximation h
  let S := g.range
  let A (i : S) := (g : E → E) ⁻¹' {i.val}
  have hm (i : S) : MeasurableSet (A i) := g.measurableSet_fiber _
  have hu : (⋃ i, A i) = Set.univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨⟨g x,g.mem_range_self x⟩, rfl⟩
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ (hi : _ = i.val) (hj : _ = j.val) =>
      hij (Subtype.ext (hi.symm.trans hj))
  choose η hη hsum hint using fun i => piece (A i) (hm i) i.val h
  have hr : ∑ i, μ.restrict (A i) = μ := by
    rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hd hm, hu, Measure.restrict_univ]
  refine ⟨S, ⟨⟨Subtype.val, fun i => μ.real (A i), η, hη, fun _ => measureReal_nonneg,
    ?_, ?_, hint, ?_⟩⟩⟩
  · rw [← measureReal_iUnion_fintype hd hm, hu, probReal_univ]
  · simpa only [hsum] using hr
  · have hh : (∫ y, ‖y-g y‖^2 ∂μ) =
        ∑ i, (∫ y, ‖y-g y‖^2 ∂μ.restrict (A i)) := by
      rw [← integral_finsetSum_measure (fun i _ => hi.restrict), hr]
    rw [hh] at he
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) he
    rw [← ENNReal.toReal_ofReal (measureReal_nonneg (μ := μ) (s := A i)),
      ← smul_eq_mul, ← integral_smul_measure, hsum]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hm i)] with y hy
    rw [show g y = i.val from hy]
