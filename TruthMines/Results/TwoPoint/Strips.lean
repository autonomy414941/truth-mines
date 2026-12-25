module

public import TruthMines.Results.TwoPoint.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Counting both sheets in a family of thin strips -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.TwoPoint

namespace Curve

variable {C : Curve} {S : Set Plane} {p : Plane} {r : ℝ}

def strip (C : Curve) (p : Plane) (r m : ℝ) :=
  {t | |C.y t - p.2 - m * (C.x t - p.1)| ≤ r}

def hit (C : Curve) (p : Plane) (r m : ℝ) : ℝ → ℝ≥0∞ :=
  weight (C.strip p r m) (fun t => C.dy t - m * C.dx t)

theorem measurable_strip (C : Curve) (p : Plane) (r m : ℝ) : MeasurableSet (C.strip p r m) := by
  apply measurableSet_le _ measurable_const
  apply continuous_abs.measurable.comp
  fun_prop

theorem measurable_hit (C : Curve) (p : Plane) (r : ℝ) :
    Measurable (Function.uncurry (C.hit p r)) := by
  let A := {z : ℝ × ℝ | |C.y z.2 - p.2 - z.1 * (C.x z.2 - p.1)| ≤ r}
  have ha : MeasurableSet A := by
    apply measurableSet_le _ measurable_const
    apply continuous_abs.measurable.comp
    fun_prop
  suffices hh : Measurable (A.indicator (fun z =>
      ENNReal.ofReal |C.dy z.2 - z.1 * C.dx z.2|)) by
    convert hh using 1
    ext z
    simp only [Function.uncurry, hit]
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, weight, indicator_of_mem (show z.2 ∈ C.strip p r z.1 from hz)]
    · rw [indicator_of_notMem hz, weight,
        indicator_of_notMem (show z.2 ∉ C.strip p r z.1 from hz)]
  apply Measurable.indicator _ ha
  apply Measurable.ennreal_ofReal
  apply continuous_abs.measurable.comp
  fun_prop

theorem Embedded.strip_lower (h : C.Embedded S) (hs : Sparse S) (p : Plane) (r m : ℝ)
    (ht : ∀ᵐ b : ℝ, Twice C.E (fun t => C.y t - m * C.x t) b) :
    ENNReal.ofReal (4*r) ≤ ∫⁻ t in C.E, C.hit p r m t := by
  let f := fun t => C.y t - m * C.x t
  let b₀ := p.2 - m*p.1
  let I := Icc (b₀-r) (b₀+r)
  have hm : AtMostTwo C.E f := by
    simpa [f, Function.comp_def, point, proj, sub_eq_neg_add] using
      h.atMostTwo hs (-m) 1 (.inr one_ne_zero)
  have he : ∀ᵐ b, b ∈ I → Twice (C.strip p r m ∩ C.E) f b := by
    filter_upwards [ht] with b hb
    intro hi
    have hh (t : ℝ) (he : f t = b) : t ∈ C.strip p r m := by
      change |C.y t - p.2 - m * (C.x t - p.1)| ≤ r
      change b₀ - r ≤ b ∧ b ≤ b₀ + r at hi
      unfold f at he
      unfold b₀ at hi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨t,ht,u,hu,hne,h₁,h₂⟩ := hb
    exact ⟨t,⟨hh t h₁, ht⟩,u,⟨hh u h₂, hu⟩,hne,h₁,h₂⟩
  unfold hit weight
  rw [setLIntegral_indicator (C.measurable_strip p r m)]
  refine le_trans ?_ ((hm.subset inter_subset_right).area_ge
    ((C.measurable_strip p r m).inter C.mE) (by unfold f; fun_prop)
    (D := fun t => C.dy t - m * C.dx t)
    (fun t ht => (C.diffy t ht.2).sub ((C.diffx t ht.2).const_mul m)) he)
  unfold I
  rw [Real.volume_Icc, show 4*r = 2*(b₀+r-(b₀-r)) by ring,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]

theorem Embedded.hits_lower (h : C.Embedded S) (hs : Sparse S) (hf : C.Full) (p : Plane) (r : ℝ) :
    ENNReal.ofReal (7*r) ≤ ∫⁻ t in C.E, ∫⁻ m in Icc (-1 : ℝ) 1, C.hit p r m t := by
  rw [← lintegral_lintegral_swap (C.measurable_hit p r).aemeasurable]
  have hm : Measurable (fun m => ∫⁻ t in C.E, C.hit p r m t) :=
    (C.measurable_hit p r).lintegral_prod_right
  refine le_trans ?_ (mul_meas_ge_le_lintegral hm (ENNReal.ofReal (4*r)))
  rw [show 7*r = (4*r)*(7/4) by ring, ENNReal.ofReal_mul' (by norm_num : (0:ℝ) ≤ 7/4)]
  exact mul_le_mul_right (hf.trans (measure_mono (fun m ht => h.strip_lower hs p r m ht))) _

end Curve

end TruthMines.Results.TwoPoint
