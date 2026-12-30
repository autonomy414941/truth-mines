module

public import TruthMines.Results.MomentSlicing.Large

/-!
# Separation without a moment assumption on the coupling
-/

@[expose] public section

open TruthMines.Core.MeasureTheory.WeakMoment

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

variable {d m : ℕ} {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s q M C : ℝ} {V : Submodule ℝ (Space d)}

omit [IsProbabilityMeasure μ] in
private lemma transfer {E : Set (Space d)} (hE : IsClosed E) (hs : s < q)
    {P Q : Space d × Space d → Space d} (hP : Measurable P) (hQ : Measurable Q)
    (he : ∀ L : ℝ, 0 < L → ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧
      η.map P = μ ∧ η.map Q = ν ∧ Weak η (fun z => dist (P z) (Q z)) s (C * L^(s-q))) :
    μ.real E ≤ ν.real E := by
  have ht := tendsto_measure_thickening_of_isClosed (μ := ν)
    ⟨1,one_pos,measure_ne_top ν _⟩ hE
  refine ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top ν E)).comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have ht' : Tendsto (fun L : ℝ => ν.real (thickening t E) + C * L^(s-q) / t^s)
      atTop (𝓝 (ν.real (thickening t E))) := by
    have H := (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).const_mul C
    simpa only [neg_sub,mul_zero,zero_div,add_zero] using
      (H.div_const (t^s)).const_add (ν.real (thickening t E))
  refine ge_of_tendsto ht' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  obtain ⟨η,hη,hl,hr,h⟩ := he L hL
  have hi : P ⁻¹' E ⊆ Q ⁻¹' thickening t E ∪ {z | t ≤ dist (P z) (Q z)} := by
    intro z hz
    rcases le_or_gt t (dist (P z) (Q z)) with hu|hu
    · exact Or.inr hu
    exact Or.inl (mem_thickening_iff.mpr ⟨P z,hz,by rwa [dist_comm]⟩)
  rw [← hl,← hr,Measure.real_def,Measure.real_def,Measure.map_apply hP hE.measurableSet,
    Measure.map_apply hQ isOpen_thickening.measurableSet]
  exact (measureReal_mono hi).trans ((measureReal_union_le ..).trans
    (add_le_add le_rfl ((le_div_iff₀' (by positivity)).mpr (h t ht))))

lemma coincide (hs : s < q)
    (he : ∀ L : ℝ, 0 < L → ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧
      η.fst = μ ∧ η.snd = ν ∧ Weak η (fun z => dist z.1 z.2) s (C * L^(s-q))) :
    μ = ν := by
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed ?_ (by simp)
  · rw [BorelSpace.measurable_eq (α := Space d),borel_eq_generateFrom_isClosed]
  · intro E hE
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ E) (measure_ne_top ν E)).mp
    refine le_antisymm (transfer hE hs measurable_fst measurable_snd he)
      (transfer (C := C) hE hs measurable_snd measurable_fst ?_)
    intro L hL
    obtain ⟨η,hη,hl,hr,h⟩ := he L hL
    exact ⟨η,hη,hr,hl,by simpa only [dist_comm (Prod.snd _) (Prod.fst _)] using h⟩

theorem average_zero [NeZero d] (hm : 0 < m) (hd : m < d) (hv : Module.finrank ℝ V = m)
    (hq : 1 < q) (hμ : Tails μ q M) (hν : Tails ν q M) (hz : average μ ν V = 0) : μ = ν := by
  refine coincide (C := globalConstant ^ critical m q * lossFactor q * M)
    (critical_lt m hq) fun L hL => arbitrary_radius hm hd hv hq hμ hν hL ?_
  rw [Balanced,hz,zero_div,mul_zero]
  exact div_nonneg (Weak.nonneg hμ) (by positivity)

lemma diagonal (μ : Measure (Space d)) [IsProbabilityMeasure μ] (s : ℝ) :
    ∃ η : Measure (Space d × Space d), IsProbabilityMeasure η ∧ η.fst = μ ∧ η.snd = μ ∧
      Weak η (fun z => dist z.1 z.2) s 0 := by
  let f (x : Space d) := (x,x)
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨μ.map f,⟨by rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]⟩,?_,?_,?_⟩
  · rw [Measure.fst,Measure.map_map measurable_fst hf]; exact Measure.map_id
  · rw [Measure.snd,Measure.map_map measurable_snd hf]; exact Measure.map_id
  intro t ht
  rw [Measure.real_def,Measure.map_apply hf (measurableSet_le measurable_const (by fun_prop))]
  simp [f,ht.not_ge]

end TruthMines.MomentSlicing
