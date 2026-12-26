module
public import TruthMines.Results.WilsonAdjointEdge.Counting
public import TruthMines.Results.WilsonAdjointEdge.Trial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Sharp windows at radius proportional to the inverse square root of the energy. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


variable {L : ℕ → ℕ+} {E : ℕ → ℝ} {ρ lam M : ℝ}

def Admits (L : ℕ+) (E μ M : ℝ) : Prop :=
  ∃ (s : Finset Grid) (b : Grid → ℝ), Fits L s ∧ Outside s b ∧
    (∀ z, 0 ≤ b z) ∧ sizeSq s b = 1 ∧ free s b ≤ μ * E ∧ (s.card:ℝ) * E^2 ≤ M

theorem scaled_volume {E : ℝ} (he : 0 < E) (ρ : ℝ) :
    unitVolume * (ρ / Real.sqrt E + 4)^4 * E^2 =
      unitVolume * (ρ + 4*Real.sqrt E)^4 := by
  have hh : E^2 = (Real.sqrt E)^4 := by
    rw [show 4 = 2*2 by rfl, pow_mul,Real.sq_sqrt he.le]
  rw [hh,mul_assoc,← mul_pow,add_mul,div_mul_cancel₀ _ (by positivity)]

theorem scaled_fit {E l : ℝ} (he : 0 < E) (hl : 0 < l) (hρ : 0 < ρ)
    (he' : E < 1) (h : (2*(ρ+4))^2 < l^2 * E) :
    2*(ρ/Real.sqrt E+4) < l := by
  have ht : 2*(ρ+4) < l*Real.sqrt E := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rwa [mul_pow l,Real.sq_sqrt he.le]
  have hs : Real.sqrt E ≤ 1 := by nlinarith [Real.sq_sqrt he.le]
  rw [← mul_lt_mul_iff_left₀ (show 0 < Real.sqrt E by positivity),mul_assoc,add_mul,
    div_mul_cancel₀ _ (by positivity)]
  linarith

theorem admits_eventually (he : ∀ j, 0 < E j) (he' : Tendsto E atTop (𝓝 0))
    (hl : Tendsto (fun j => ((L j).val : ℝ) ^ 2 * E j) atTop atTop)
    (hρ : 0 < ρ) (hlam : ballEigenvalue < lam) (hm : unitVolume * ρ^4 < M) :
    ∀ᶠ j in atTop, Admits (L j) (E j) (lam/ρ^2) M := by
  have hv : Tendsto (fun j => unitVolume * (ρ + 4*Real.sqrt (E j))^4)
      atTop (𝓝 (unitVolume * ρ^4)) := by
    simpa using ((he'.sqrt.const_mul 4).const_add ρ |>.pow 4).const_mul unitVolume
  filter_upwards [hv.eventually_lt_const hm,he'.eventually_lt_const zero_lt_one,
    hl.eventually (eventually_gt_atTop ((2*(ρ+4))^2))] with j hj h1 h2
  have hej := he j
  have hr : 0 < ρ / Real.sqrt (E j) := by positivity
  obtain ⟨s,b,ht⟩ := exists_trial hlam hr
  have hL := scaled_fit hej (show (0:ℝ) < (L j).val by exact_mod_cast (L j).property)
    hρ h1 h2
  refine ⟨s,b,⟨_,hr,hL,ht.radius⟩,ht.outside,ht.positive,ht.unit,?_,?_⟩
  · apply ht.energy.trans
    rw [div_pow,Real.sq_sqrt hej.le]
    exact le_of_eq (by field_simp)
  · apply (mul_le_mul_of_nonneg_right ht.volume (sq_nonneg _)).trans
    rw [scaled_volume hej]
    exact hj.le

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
