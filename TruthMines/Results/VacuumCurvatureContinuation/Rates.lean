module

public import TruthMines.Results.VacuumCurvatureContinuation.Products
public import TruthMines.Results.VacuumCurvatureContinuation.Powers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Growth rates from energy estimates with an integrable coefficient -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Energy
namespace Estimates

open Time

variable {R r d C : ℝ} {W Y f g : ℝ → ℝ}

theorem transfer (h : Evolution R W Y) (hw : ∀ t, 0 ≤ W t) (hr : r ≤ R)
    (hf : Budget r f) (hg : ContinuousOn g (Time.span r)) (hn : ∀ t ∈ Time.span r, 0 ≤ g t)
    (he : ∀ᶠ t in edge, Y t ≤ f t * W t + g t) (hd : 0 ≤ d)
    (hi : ∀ s : ℝ, 0 < s → s ≤ r → Growth (Time.total s g) d) :
    Growth W d := by
  obtain ⟨s,hs,hs',hs''⟩ := choose_tail hf.positive he
  obtain ⟨B,hB,hb⟩ := h.absorb (hs'.trans hr) (hw _) (hf.cut hs hs')
    (hg.mono (Time.restrict hs')) (fun _ ht => hn _ (Time.restrict hs' ht)) hs''
  exact (((constant_growth hd).add (hi s hs hs')).scale hB).mono
    ((on_tail hs).mono (fun t ht => hb t ht))

theorem rough_rate (h : Evolution R W Y) (hw : ∀ t, 0 ≤ W t)
    (hf : Budget R f) (hc : 0 < C) (hd : 0 ≤ d)
    (he : ∀ᶠ t in edge, Y t ≤ f t * W t + C * (f t * power d t)) :
    Growth W d := by
  refine transfer h hw le_rfl hf ((hf.smooth.mul (power_cont R d)).const_mul C)
    (fun _ ht => mul_nonneg hc.le (mul_nonneg (hf.sign _ ht) (power_pos ht.2 _).le)) he hd ?_
  intro s hs hs'
  apply (((hf.cut hs hs').weighted hd).scale hc).mono
  exact Eventually.of_forall fun _ => le_of_eq (total_scale _ _ _ _)

theorem half_order_rate (h : Evolution R W Y) (hw : ∀ t, 0 ≤ W t)
    (hr : 0 < R) (hc : 0 < C) (hd : 0 < d)
    (he : ∀ᶠ t in edge, Y t ≤ C * (power (1/2) t * W t + power (d+1) t)) :
    Growth W d := by
  have hf := (root_budget hr).mul hc.le
  have hm : ∀ᶠ t in edge, Y t ≤ C * power (1/2) t * W t + C * power (d+1) t := by
    filter_upwards [he] with t ht
    exact ht.trans_eq (by ring)
  refine transfer h hw le_rfl hf ((power_cont R (d+1)).const_mul C)
    (fun _ ht => mul_nonneg hc.le (power_pos ht.2 _).le) hm hd.le ?_
  intro s hs _
  refine ⟨C*d⁻¹,by positivity,?_⟩
  filter_upwards [on_tail hs] with t ht
  rw [total_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (power_bound ht hd) hc.le

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation
