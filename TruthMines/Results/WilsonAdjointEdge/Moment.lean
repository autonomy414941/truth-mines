module
public import TruthMines.Results.WilsonAdjointEdge.Increments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative improvement by moving the larger value closer to zero. -/

open MeasureTheory Metric
open scoped ENNReal

namespace TruthMines.Results.WilsonAdjointEdge.Mirror
@[expose] public section
noncomputable section

def momentFn (f : X → ℝ) (x : X) := ‖x‖^2 * f x

def moment (f : X → ℝ) := ∫ x, momentFn f x

def gain (p : Mirror) (f : X → ℝ) (x : X) :=
  momentFn f x + momentFn f (p.flip x) -
    (momentFn (p.polar f) x + momentFn (p.polar f) (p.flip x))

variable (p : Mirror)

theorem gain_nn (f : X → ℝ) (x : X) : 0 ≤ p.gain f x := by
  have aux (z : X) (hz : 0 ≤ p.side z) : 0 ≤ p.gain f z := by
    unfold gain momentFn
    rw [p.moment_gain f hz, p.radius_change]
    exact mul_nonneg (mul_nonneg p.pos.le hz) (le_max_right _ _)
  rcases le_total 0 (p.side x) with a|a
  · exact aux _ a
  · have h := aux (p.flip x) (by simpa using a)
    unfold gain at *
    rw [flip_flip, add_comm (momentFn f (p.flip x)), add_comm (momentFn (p.polar f) (p.flip x))] at h
    exact h

theorem gain_int {f : X → ℝ} (hf : Integrable (momentFn f))
    (hp : Integrable (momentFn (p.polar f))) :
    Integrable (p.gain f) ∧ (∫ x, p.gain f x) = 2 * (moment f - moment (p.polar f)) := by
  have aux (g : X → ℝ) (hg : Integrable (momentFn g)) :
      Integrable (fun x => momentFn g x + momentFn g (p.flip x)) ∧
      (∫ x, momentFn g x + momentFn g (p.flip x)) = 2 * moment g := by
    have h' : Integrable (fun x => momentFn g (p.flip x)) :=
      p.preserves.integrable_comp_of_integrable hg
    refine ⟨hg.add h', ?_⟩
    have he : MeasurableEmbedding p.flip :=
      p.isometry.isClosedEmbedding.measurableEmbedding
    rw [integral_add hg h', p.preserves.integral_comp he, two_mul, moment]
  obtain ⟨a,b⟩ := aux _ hf
  obtain ⟨c,d⟩ := aux _ hp
  refine ⟨a.sub c, ?_⟩
  unfold gain
  rw [integral_sub a c, b, d, mul_sub]

theorem gain_lower {x : X} {f : X → ℝ} {r ε δ K ρ : ℝ}
    (hr : 0 < r) (he : 0 < ε) (hd : 0 < δ)
    (hk : 0 ≤ K) (hrho : ρ ≤ ε/4) (hsmall : K*ρ ≤ δ/4)
    (hx : ‖x‖ ≤ r) (hy : r+ε ≤ ‖p.flip x‖)
    (hf : ∀ a b, f a - f b ≤ K * dist a b)
    (h0 : f x = 0) (h1 : δ ≤ f (p.flip x)) {z : X} (hz : z ∈ ball x ρ) :
    ε^2/4 * (δ/2) ≤ p.gain f z := by
  have hdist := mem_ball.mp hz
  have ha := abs_le.mp (abs_norm_sub_norm_le z x)
  have hb := abs_le.mp (abs_norm_sub_norm_le (p.flip z) (p.flip x))
  rw [← dist_eq_norm] at ha hb
  rw [p.isometry.dist_eq] at hb
  have ht : ‖z‖ + ε/2 ≤ ‖p.flip z‖ := by linarith
  have hgap : ε^2/4 ≤ ‖p.flip z‖^2 - ‖z‖^2 := by
    nlinarith [norm_nonneg z, norm_nonneg (p.flip z)]
  have hs : 0 ≤ p.side z := by
    rw [p.radius_change] at hgap
    exact nonneg_of_mul_nonneg_right (le_trans (by positivity) hgap) p.pos
  have hv : δ/2 ≤ f (p.flip z) - f z := by
    have h2 := hf (p.flip x) (p.flip z)
    rw [p.isometry.dist_eq, dist_comm x] at h2
    linarith [hf z x, mul_le_mul_of_nonneg_left hdist.le hk]
  unfold gain momentFn
  rw [p.moment_gain f hs]
  exact mul_le_mul hgap (hv.trans (le_max_left _ _)) (by positivity)
    ((by positivity : (0 : ℝ) ≤ ε^2/4).trans hgap)

end
end
end TruthMines.Results.WilsonAdjointEdge.Mirror
