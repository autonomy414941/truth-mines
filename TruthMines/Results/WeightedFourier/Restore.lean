module

public import TruthMines.Results.WeightedFourier.Marked

/-!
# Restoring the original marginals at a cost controlled by the modulus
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

theorem Stop.restore (C : Stop W F k) (hp : 0 < p) (hμ : W.Fits p μ)
    (hν : W.Fits p ν) (hl : γ.fst = trunc μ (radius k)) (hr : γ.snd = trunc ν (radius k)) :
    let η := liftPlan μ ν (radius k) γ
    Integrable (fun z => dist z.1 z.2 ^ p) η ∧
    ∫ z, dist z.1 z.2 ^ p ∂η ≤ radius k ^ p * (∫ z, dist z.1 z.2 ^ p ∂γ) +
      (2:ℝ)^p * (4*F) := by
  apply lift_from_resampling (radius_pos' _) hp
  let L := radius k
  let ρ := (revive μ L).prod (revive ν L)
  have he := lift_left μ ν L γ hl
  have he' := lift_right μ ν L γ hr
  rw [Measure.fst,liftPlan,Measure.map_map measurable_fst (measurable_resume _)] at he
  rw [Measure.snd,liftPlan,Measure.map_map measurable_snd (measurable_resume _)] at he'
  obtain ⟨hl',hx⟩ := hμ.pull (measurable_fst.comp (measurable_resume _)) he
  obtain ⟨hr',hy⟩ := hν.pull (measurable_snd.comp (measurable_resume _)) he'
  have hm : Integrable (marker k p) γ :=
    (integrable_const _).indicator (measurable_marked d)
  have hs := (hl'.add hr').const_mul F
  have hc := ((hm.comp_fst ρ).add hs).const_mul ((2:ℝ)^p)
  have hi : Integrable (fun z => resampled L z ^ p) (γ.prod ρ) := by
    refine hc.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (resampled_nn _ _) _)]
    exact C.marked_cost hp z
  refine ⟨hi,(integral_mono hi hc (C.marked_cost hp)).trans ?_⟩
  simp only [Pi.add_apply] at hs ⊢
  rw [integral_const_mul,integral_add (hm.comp_fst ρ) hs,integral_fun_fst (marker k p),
    probReal_univ,one_smul,integral_const_mul,integral_add hl' hr']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha := C.marked_mass hp hμ hν hl hr
  linarith [mul_le_mul_of_nonneg_left (add_le_add hx hy) C.pos.le]

end TruthMines.WeightedFourier
