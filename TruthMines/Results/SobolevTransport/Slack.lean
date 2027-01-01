module

public import TruthMines.Results.SobolevTransport.Stopping

/-!
# A remote increase in the moment weight
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical
open TruthMines.WeightedFourier

variable {d : ℕ} {p : ℝ} {μ : Measure (Space d)} {W : WeightedFourier.Profile}

lemma half_cost (W : WeightedFourier.Profile) (hp : 1 ≤ p) (x : Space d) :
    W.cost p ((2:ℝ)⁻¹ • x) ≤ (2:ℝ)⁻¹ * W.cost p x := by
  rw [WeightedFourier.Profile.cost,WeightedFourier.Profile.cost,norm_smul,
    Real.norm_of_nonneg (by norm_num),Real.mul_rpow (by norm_num) (norm_nonneg _),← mul_assoc]
  apply mul_le_mul _ _ (zero_le_one.trans (W.weight_ge _)) (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_le_one (by norm_num) (by norm_num) hp) (by positivity)
  exact W.mono (max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)))

lemma reinforce_bound (W : WeightedFourier.Profile) (hp : 1 ≤ p) (F : ℝ) (n : ℕ)
    (x : Space d) :
    ‖(reinforce W F n).cost p ((2:ℝ)⁻¹ • x)‖ ≤ (1+|F⁻¹|) * ((2:ℝ)⁻¹ * W.cost p x) := by
  rw [Real.norm_of_nonneg ((reinforce W F n).cost_nn _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (half_cost W hp x) (by positivity))
  generalize (2:ℝ)⁻¹ • x = y
  rw [WeightedFourier.Profile.cost,WeightedFourier.Profile.cost,mul_left_comm (1+|F⁻¹|)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [reinforce,add_mul,one_mul]
  refine add_le_add le_rfl ?_
  split
  · exact le_mul_of_one_le_right (abs_nonneg _) (W.weight_ge _)
  exact mul_nonneg (abs_nonneg _) (zero_le_one.trans (W.weight_ge _))

lemma eventual_fits (hμ : W.Fits p μ) (hp : 1 ≤ p) (F : ℝ) :
    ∀ᶠ n in atTop, (reinforce W F n).Fits p (μ.map ((2:ℝ)⁻¹ • ·)) := by
  let f := fun n (x : Space d) => (reinforce W F n).cost p ((2:ℝ)⁻¹ • x)
  let g := fun x : Space d => W.cost p ((2:ℝ)⁻¹ • x)
  have hc : Measurable (fun x : Space d => (2:ℝ)⁻¹ • x) := by fun_prop
  have hm (n : ℕ) : AEStronglyMeasurable (f n) μ :=
    (((reinforce W F n).cost_meas _).comp hc).aestronglyMeasurable
  have hi := (hμ.1.const_mul ((2:ℝ)⁻¹)).const_mul (1+|F⁻¹|)
  have hb (n : ℕ) := ae_of_all μ (reinforce_bound W hp F n)
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    have hr : Tendsto radius atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    filter_upwards [hr.eventually (eventually_ge_atTop (max 1 ‖(2:ℝ)⁻¹ • x‖))] with i hi
    simp only [f,g,WeightedFourier.Profile.cost,reinforce,ite_eq_right (not_lt.mpr hi),add_zero]
  have hs : (∫ x, g x ∂μ) < 1 := by
    have hg : Integrable g μ := (hμ.1.const_mul ((2:ℝ)⁻¹)).mono'
      (((W.cost_meas p).comp hc).aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (W.cost_nn _ _)]
        exact half_cost W hp x)
    refine lt_of_le_of_lt (integral_mono hg (hμ.1.const_mul ((2:ℝ)⁻¹)) (half_cost W hp)) ?_
    rw [integral_const_mul]
    linarith [hμ.2]
  have ht := tendsto_integral_of_dominated_convergence _ hm hi hb hl
  filter_upwards [ht.eventually (gt_mem_nhds hs)] with n hn
  have he := ((reinforce W F n).cost_meas (d := d) p).aestronglyMeasurable
    (μ := μ.map ((2:ℝ)⁻¹ • ·))
  refine ⟨(integrable_map_measure he hc.aemeasurable).mpr (hi.mono' (hm n) (hb n)),?_⟩
  rw [integral_map hc.aemeasurable he]
  exact le_of_lt hn

end TruthMines.SobolevTransport
