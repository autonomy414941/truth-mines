module

public import TruthMines.Results.SphericalCoupling.Superposition
public import TruthMines.Results.SphericalCoupling.StrongRecovery

/-!
# Compact line profiles and integration over an affine hyperplane
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open scoped InnerProductSpace

variable {d : ℕ} {V : Submodule ℝ (Space d)} {e : Space d}

structure Axis (V : Submodule ℝ (Space d)) (e : Space d) : Prop where
  hu : ‖e‖ = 1
  hp : Vᗮ = ℝ ∙ e

structure Band (H : ℝ → ℝ) (L : ℝ) : Prop where
  pos : 0 < L
  cont : Continuous H
  high : ∀ t, 4 < |t| → H t = 0
  lip : ∀ t u, |H t - H u| ≤ L * |t-u|

namespace Band

variable {H : ℝ → ℝ} {L : ℝ} (h : Band H L)

include h

lemma size (t : ℝ) : |H t| ≤ 10*L := by
  by_cases ht : 4 < |t|
  · rw [h.high _ ht,abs_zero]
    linarith [h.pos]
  have hl := h.lip t 5
  rw [h.high 5 (by norm_num),sub_zero] at hl
  have he := abs_sub t 5
  rw [abs_of_pos (by norm_num : (0:ℝ) < 5)] at he
  exact hl.trans (by nlinarith [h.pos])

lemma decay : Decay H (360*L) := by
  have := h.pos
  have hw (t : ℝ) (ht : |t| ≤ 5) : spanWeight t ^ 2 ≤ 36 :=
    (pow_le_pow_left₀ (weight_pos t).le (show spanWeight t ≤ 6 by unfold spanWeight; linarith)
      2).trans_eq (by norm_num)
  refine ⟨by positivity,fun t => ?_,fun t u htu => ?_⟩
  · rcases le_or_gt |t| 5 with ht|ht
    · exact (mul_le_mul (h.size t) (hw t ht) (sq_nonneg _) (by positivity)).trans_eq (by ring)
    rw [h.high t (by linarith), abs_zero,zero_mul]
    positivity
  rcases le_or_gt |t| 5 with ht|ht
  · refine (mul_le_mul (h.lip t u) (hw t ht) (sq_nonneg _) (by positivity)).trans ?_
    linarith [mul_nonneg this.le (abs_nonneg (t-u))]
  have e := weight_triangle u t
  rw [abs_sub_comm] at e
  unfold spanWeight at e
  rw [h.high t (by linarith),h.high u (by linarith),sub_zero,abs_zero,zero_mul]
  positivity

end Band

def layer (V : Submodule ℝ (Space d)) (e : Space d) (f : Test d) (k : Orth d) (t : ℝ) :=
  ∫ z : V in closedBall 0 5, f (turn k ((z:Space d)+t • e))

lemma layer_cont (V : Submodule ℝ (Space d)) (e : Space d) (f : Test d) :
    Continuous (Function.uncurry (layer V e f)) := by
  apply continuous_parametric_integral_of_continuous _ (isCompact_closedBall _ _)
  unfold Function.uncurry
  fun_prop

namespace Axis

variable (a : Axis V e)

include a

lemma mem : e ∈ Vᗮ := a.hp.symm ▸ Submodule.mem_span_singleton_self e

lemma proj (k : Orth d) (x : Space d) :
    Vᗮ.starProjection (back k x) = Chart.scalar e k x • e := by
  simp only [a.hp,Submodule.starProjection_singleton ℝ,a.hu,one_pow, map_one,div_one,Chart.scalar]
  rw [← (turn k).inner_map_map e (back k x),turn_back,real_inner_comm]

lemma norm (t : ℝ) (z : V) :
    ‖(z:Space d) + t • e‖^2 = t^2 + ‖z‖^2 := by
  have h := split_norm V (t • e) z
  rw [map_smul,Submodule.starProjection_eq_self_iff.mpr a.mem,norm_smul,a.hu,
    Real.norm_eq_abs, mul_one,sq_abs] at h
  exact h

lemma band {f : Test d} {L : ℝ} (hf : vanishes f 4) (hp : 0 < L)
    (h : ∀ x y, |f x - f y| ≤ L * dist x y) (k : Orth d) :
    Band (layer V e f k) (5^(Module.finrank ℝ V) * unitVolume V * L) := by
  have := unitVolume_pos V
  refine ⟨by positivity,?_,fun t ht => ?_,fun t u => ?_⟩
  · have hc := (layer_cont V e f).comp ((continuous_const (y := k)).prodMk (continuous_id (X := ℝ)))
    exact hc
  · apply integral_eq_zero_of_ae
    refine ae_of_all _ fun z => hf _ ?_
    rw [(turn _).norm_map]
    nlinarith [a.norm t z,norm_nonneg ((z:Space d)+t • e),sq_abs t,sq_nonneg ‖z‖]
  let G (x : ℝ) (z : V) := f (turn k ((z:Space d)+x • e))
  have hi (x : ℝ) : IntegrableOn (G x) (closedBall 0 5) volume :=
    (show Continuous (G x) by unfold G; fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  rw [layer,layer,← integral_sub (hi t) (hi u),← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (isCompact_closedBall _ _).measure_lt_top (C := L * |t-u|) ?_).trans_eq ?_
  · intro z _
    rw [Real.norm_eq_abs]
    refine (h _ _).trans_eq ?_
    rw [(turn _).dist_map,dist_add_left,dist_eq_norm,← sub_smul,norm_smul,a.hu,
      mul_one,Real.norm_eq_abs]
  rw [Measure.addHaar_real_closedBall _ _ (by norm_num), ← unitVolume]
  ring

end Axis

end TruthMines.SphericalCoupling
