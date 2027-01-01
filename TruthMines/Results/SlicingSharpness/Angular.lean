module

public import TruthMines.Results.SlicingSharpness.CapIntegral

/-!
# From the volume of a tube to a bound on Haar measure
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

open TruthMines.Core.Analysis.RadialDecay

variable {d m : ℕ} [NeZero d] (V : Submodule ℝ (Space d)) {ε : ℝ}

lemma unit_orbit {f : Space d → ℝ} (hf : Continuous f) :
    (∫ g, f (back g (e0 d)) ∂orthHaar d) = ∫ g, f (turn g (e0 d)) ∂orthHaar d := by
  let F (k g : Orth d) := f (turn k (back g (e0 d)))
  have hi : Integrable (Function.uncurry F) ((orthHaar d).prod (orthHaar d)) :=
    compact_int (by unfold F Function.uncurry; fun_prop)
  have he (k : Orth d) : (∫ g, F k g ∂orthHaar d) =
      ∫ g, f (back g (e0 d)) ∂orthHaar d := by
    simpa only [F,turn,back,orthToLinearIsometryEquiv_apply,orthApply_mul] using
      integral_mul_left_eq_self (μ := orthHaar d) (fun g => f (back g (e0 d))) k⁻¹
  have ht (g : Orth d) : (∫ k, F k g ∂orthHaar d) =
      ∫ k, f (turn k (e0 d)) ∂orthHaar d :=
    random_unit f (by simp [norm_e0]) (norm_e0 d)
  simpa only [he,ht,integral_const,probReal_univ,one_smul] using integral_integral_swap hi

omit [NeZero d] in
lemma rotate_ball (g : Orth d) {f : Space d → ℝ} (hf : Continuous f) :
    (∫ y in ball (0:Space d) 1, f (turn g y)) = ∫ y in ball (0:Space d) 1, f y := by
  let F := (ball (0:Space d) 1).indicator f
  have he : Measurable F := hf.measurable.indicator measurableSet_ball
  have h := integral_map (turn g).continuous.measurable.aemeasurable (μ := volume)
    he.aestronglyMeasurable
  rw [(turn g).measurePreserving.map_eq] at h
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball,h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [F]
  simp [Set.indicator,mem_ball]

private lemma angular_inner (m : ℕ) (he : 0 < ε) {x : Space d} (hx : ‖x‖ ≤ 1) :
    (∫ g, cap m ε (tilt V g) ∂orthHaar d) ≤
      ∫ g, cap m ε ‖V.starProjection (turn g x)‖ ∂orthHaar d := by
  let f (z : Space d) := cap m ε ‖V.starProjection z‖
  have hf : Continuous f := (cap_cont m ε).comp (by fun_prop)
  change (∫ g, f (back g (e0 d)) ∂orthHaar d) ≤ ∫ g, f (turn g x) ∂orthHaar d
  rw [unit_orbit hf,spin f x,orbit,sqrt_sq (norm_nonneg x)]
  refine integral_mono (compact_int (hf.comp (by fun_prop)))
    (compact_int (hf.comp (by fun_prop))) fun g => ?_
  dsimp only [f,TruthMines.Core.Analysis.RadialDecay.cap]
  rw [map_smul,norm_smul,norm_norm]
  exact inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (add_le_add_right
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) hx) he.le) _) _) _)

def angularCost (V : Submodule ℝ (Space d)) (m : ℕ) :=
  tubeConstant V m / unitVolume (Space d)

theorem angular (hm : 0 < m) (hv : Module.finrank ℝ V = m) (he : 0 < ε) :
    (∫ g, cap m ε (tilt V g) ∂orthHaar d) ≤ ε^m * angularCost V m := by
  let f (z : Space d) := cap m ε ‖V.starProjection z‖
  let F (g : Orth d) (y : Space d) := f (turn g y)
  have hf : Continuous f := (cap_cont m ε).comp (by fun_prop)
  have hc : Continuous (Function.uncurry F) := hf.comp (by fun_prop)
  have hi := prod_ball_int (μ := orthHaar d) (ν := volume) hc (0:Space d) 1
  rw [angularCost,← mul_div_assoc,le_div_iff₀ (unitVolume_pos _)]
  calc
    _ = ∫ _y in ball (0:Space d) 1, ∫ g, cap m ε (tilt V g) ∂orthHaar d := by
      rw [setIntegral_const,smul_eq_mul,mul_comm,unitVolume]
    _ ≤ ∫ y in ball (0:Space d) 1, ∫ g, F g y ∂orthHaar d := by
      refine setIntegral_mono_on (ball_int continuous_const ..) hi.integral_prod_right
        measurableSet_ball fun y hy => angular_inner V m he ?_
      exact le_of_lt (by simpa using hy)
    _ = ∫ g, ∫ y in ball (0:Space d) 1, F g y ∂volume ∂orthHaar d :=
      (integral_integral_swap hi).symm
    _ = ∫ y in ball (0:Space d) 1, f y := by
      simp only [F,rotate_ball _ hf,integral_const,probReal_univ,one_smul]
    _ ≤ _ := ball_tube V hm hv he

def bandCost (V : Submodule ℝ (Space d)) (m : ℕ) :=
  1 + directionalCost d m * angularCost V m

omit [NeZero d] in
lemma bandCost_pos (m : ℕ) : 0 < bandCost V m :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (directionalCost_pos ..).le
    (div_nonneg (tube_nonneg ..) (unitVolume_pos _).le))

theorem band_average (hm : 0 < m) (hv : Module.finrank ℝ V = m)
    {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    average (band d R h (2*m) true) (band d R h (2*m) false) V ≤
      bandCost V m * (h * (h/R)^m) := by
  have hc : Continuous (fun g => cap m (h/R) (tilt V g)) :=
    (cap_cont ..).comp (tilt_cont _)
  have hi := direction_int V (band_inside d R h (2*m) true).first
    (band_inside d R h (2*m) false).first
  refine (integral_mono hi (compact_int
    ((continuous_const.mul hc).mul continuous_const)) (fun g => band_direction V g hR hh m)).trans ?_
  simp only [Pi.mul_apply]
  rw [integral_mul_const,integral_const_mul,bandCost]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (angular V hm hv (div_pos hh hR))
    (directionalCost_pos ..).le) hh.le).trans ?_
  linarith [show 0 ≤ h*(h/R)^m by positivity]

end TruthMines.SlicingSharpness
