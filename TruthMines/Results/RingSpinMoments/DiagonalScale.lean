module

public import TruthMines.Results.RingSpinMoments.Indicial
public import TruthMines.Results.RingSpinMoments.Cutoff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! A smooth radial scale at a simple root. Here x is the distance
in the ring coordinate from that root and the quartic is x g(x). -/
@[expose] public noncomputable section
open Filter
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


lemma positive_root {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : 0 < g 0) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ∀ᶠ x in 𝓝 0, a x ≠ 0 ∧ a x ^ 2 = g x := by
  have hp := hg.continuous.continuousAt.eventually (lt_mem_nhds hg0)
  obtain ⟨a,ha,he⟩ := extension (f := fun x => Real.sqrt (g x))
    (hp.mono fun x hx => hg.contDiffAt.sqrt (ne_of_gt hx))
  refine ⟨a,ha,?_⟩
  filter_upwards [hp,he] with x hx he
  rw [he]
  exact ⟨(Real.sqrt_pos.mpr hx).ne', Real.sq_sqrt hx.le⟩

lemma smooth_ratio {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h0 : b 0 ≠ 0) :
    ∃ z : ℝ → ℝ, ContDiff ℝ ∞ z ∧ ∀ᶠ x in 𝓝 0, z x * b x = a x := by
  have hn := hb.continuous.continuousAt.eventually_ne h0
  obtain ⟨z,hz,he⟩ := extension (f := fun x => a x / b x)
    (hn.mono fun x hx => ha.contDiffAt.div hb.contDiffAt hx)
  refine ⟨z,hz,?_⟩
  filter_upwards [hn,he] with x hx he
  rw [he,div_mul_cancel₀ _ hx]

def quartic (g : ℝ → ℝ) (x : ℝ) : ℝ := x * g x

lemma scale {g P : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hp : ContDiff ℝ ∞ P)
    (hg0 : 0 < g 0) :
    ∃ D : ℝ → ℝ, ContDiff ℝ ∞ D ∧ ∀ᶠ x in 𝓝 0,
      2 * quartic g x * deriv D x - deriv (quartic g) x * D x = -4 * P x := by
  obtain ⟨a,ha,he⟩ := positive_root hg hg0
  obtain ⟨q,hq,hf⟩ := smooth_ratio (a := fun x => -4 * P x) (b := fun x => a x ^ 3)
    (contDiff_const.mul hp) (ha.pow 3) (pow_ne_zero _ he.self_of_nhds.1)
  obtain ⟨y,hy,hs⟩ := solve_indicial hq
  refine ⟨a*y,ha.mul hy,?_⟩
  have he' : quartic g =ᶠ[𝓝 0] (fun x => x * a x ^ 2) :=
    he.mono fun x hx => congrArg (x * ·) hx.2.symm
  filter_upwards [he'.eventuallyEq_nhds,hf] with x hx hx'
  have da := (ha.differentiable (by simp) x).hasDerivAt
  have dy := (hy.differentiable (by simp) x).hasDerivAt
  rw [hx.deriv_eq,hx.self_of_nhds,(da.mul dy).deriv,Pi.mul_apply]
  erw [((hasDerivAt_id' x).mul (da.pow 2)).deriv]
  norm_num
  linear_combination (a x)^3 * hs x + hx'

end Chart

end TruthMines.Results.RingSpinMoments
