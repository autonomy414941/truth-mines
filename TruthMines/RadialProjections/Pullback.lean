module

public import TruthMines.RadialProjections.Shrink
public import TruthMines.WeightedFourier.Upper

/-!
# Returning a coupling from a smaller spatial scale
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss exponent
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d n p : ℕ} {q D s A H t : ℝ} {μ ν : Measure (Space d)} {W : Profile}
    {f χ : Space d → ℝ} {M r L : ℝ}

def Feasible (μ ν : Measure (Space d)) (p : ℕ) (T : ℝ) :=
  ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧ γ.fst = μ ∧ γ.snd = ν ∧
    Integrable (fun z => dist z.1 z.2 ^ p) γ ∧ ∫ z, dist z.1 z.2 ^ p ∂γ ≤ T

lemma Feasible.mono (h : Feasible μ ν p A) (ha : A ≤ H) : Feasible μ ν p H := by
  obtain ⟨γ,hg,hl,hr,hi,hb⟩ := h
  exact ⟨γ,hg,hl,hr,hi,hb.trans ha⟩

lemma Feasible.pull (ht : 0 < t)
    (h : Feasible (μ.map (t • ·)) (ν.map (t • ·)) p A) : Feasible μ ν p (A / t^p) := by
  obtain ⟨γ,hg,hl,hr,hi,hb⟩ := h
  let F : Space d × Space d → Space d × Space d := fun z => (t⁻¹ • z.1,t⁻¹ • z.2)
  have hc : Continuous F := by unfold F; fun_prop
  have he (x y : Space d) : dist (t⁻¹ • x) (t⁻¹ • y) ^ p = dist x y ^ p / t^p := by
    rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
      mul_pow,inv_pow,div_eq_inv_mul]
  refine ⟨γ.map F,⟨by rw [Measure.map_apply hc.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,?_,?_,?_,?_⟩
  · rw [Measure.fst,Measure.map_map (by fun_prop) hc.measurable]
    rw [← show γ.fst.map (t⁻¹ • ·) = γ.map (Prod.fst ∘ F) by
      rw [Measure.fst,Measure.map_map (by fun_prop) (by fun_prop)]; rfl,hl,
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def,inv_smul_smul₀ ht.ne']
  · rw [Measure.snd,Measure.map_map (by fun_prop) hc.measurable]
    rw [← show γ.snd.map (t⁻¹ • ·) = γ.map (Prod.snd ∘ F) by
      rw [Measure.snd,Measure.map_map (by fun_prop) (by fun_prop)]; rfl,hr,
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def,inv_smul_smul₀ ht.ne']
  · rw [integrable_map_measure (by fun_prop) hc.measurable.aemeasurable]
    simpa only [Function.comp_def,F,he] using hi.div_const (t^p)
  · rw [integral_map hc.measurable.aemeasurable (by fun_prop)]
    simp only [F,he,integral_div]
    exact div_le_div_of_nonneg_right hb (by positivity)

end TruthMines.RadialProjections
