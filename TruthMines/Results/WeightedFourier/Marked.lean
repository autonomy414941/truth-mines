module

public import TruthMines.Results.WeightedFourier.Tail

/-!
# The resampling event and its weighted margins
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical

variable {d k : ℕ} [NeZero d] {p F : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {γ : Measure (Disk d × Disk d)}
  [IsProbabilityMeasure γ] {W : Profile}

def marker (k : ℕ) (p : ℝ) (z : Disk d × Disk d) :=
  (marked d).indicator (fun _ => radius k ^ p) z

lemma measurable_marked (d : ℕ) [NeZero d] : MeasurableSet (marked d) :=
  (measurableSet_eq_fun measurable_fst measurable_const).union
    (measurableSet_eq_fun measurable_snd measurable_const)

lemma Stop.marked_mass (C : Stop W F k) (hp : 0 < p) (hμ : W.Fits p μ)
    (hν : W.Fits p ν) (hl : γ.fst = trunc μ (radius k)) (hr : γ.snd = trunc ν (radius k)) :
    ∫ z, marker k p z ∂γ ≤ 2*F := by
  unfold marker
  rw [integral_indicator_const _ (measurable_marked d),smul_eq_mul,mul_comm,two_mul]
  have he : γ.real (marked d) ≤ γ.fst.real {mark d} + γ.snd.real {mark d} :=
    marginal_union (measurableSet_singleton _) (fun _ hz => hz)
  rw [hl,hr,mark_mass,mark_mass] at he
  refine (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (radius_pos' _).le _)).trans ?_
  rw [mul_add]
  exact add_le_add (C.tail_mass hp hμ) (C.tail_mass hp hν)

lemma Stop.marked_cost (C : Stop W F k) (hp : 0 < p) (z : Batch d) :
    resampled (radius k) z ^ p ≤
      (2:ℝ)^p * (marker k p z.1 + F * (W.cost p (resume (radius k) z).1 +
        W.cost p (resume (radius k) z).2)) := by
  by_cases hz : z.1 ∈ marked d
  · rw [resampled,ite_eq_left hz,marker,indicator_of_mem hz]
    exact C.dist_bound hp ..
  rw [resampled,ite_eq_right hz,Real.zero_rpow hp.ne',marker,indicator_of_notMem hz,zero_add]
  exact mul_nonneg (by positivity) (mul_nonneg C.pos.le (add_nonneg
    (W.cost_nn _ _) (W.cost_nn _ _)))

omit [NeZero d] [IsProbabilityMeasure μ] in
lemma Profile.Fits.pull {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    (hμ : W.Fits p μ) {f : X → Space d} (hf : Measurable f) (he : ρ.map f = μ) :
    Integrable (fun z => W.cost p (f z)) ρ ∧ ∫ z, W.cost p (f z) ∂ρ ≤ 1 := by
  have hc := (W.cost_meas (d := d) p).aestronglyMeasurable (μ := ρ.map f)
  rw [← he] at hμ
  exact ⟨(integrable_map_measure hc hf.aemeasurable).mp hμ.1,
    (integral_map hf.aemeasurable hc).ge.trans hμ.2⟩

end TruthMines.WeightedFourier
