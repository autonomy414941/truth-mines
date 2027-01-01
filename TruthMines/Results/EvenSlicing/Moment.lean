module

public import TruthMines.Results.EvenSlicing.Radial
public import TruthMines.Results.EvenSlicing.Rotation

/-!
# A lower bound for the retained moment independent of the ambient dimension
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.Analysis.SlicedTransport

open TruthMines.Core.MeasureTheory.OrthogonalHaar
open scoped InnerProductSpace

variable {d : ℕ}

section
variable {A : Type*} [TopologicalSpace A] [T2Space A] [CompactSpace A]
  [MeasurableSpace A] [BorelSpace A]
  {μ : Measure A} [IsFiniteMeasure μ]
  {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [ProperSpace Y] {ν : Measure Y} [IsLocallyFiniteMeasure ν]

lemma ball_int {f : Y → ℝ} (hf : Continuous f) (y : Y) (r : ℝ) :
    IntegrableOn f (ball y r) ν :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall y r)).mono_set
    ball_subset_closedBall

lemma prod_ball_int {f : A → Y → ℝ} (hf : Continuous (Function.uncurry f))
    (y : Y) (r : ℝ) :
    Integrable (Function.uncurry f) (μ.prod (ν.restrict (ball y r))) := by
  rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_univ.prod (isCompact_closedBall y r))).mono_set
      (Set.prod_mono (Subset.refl _) ball_subset_closedBall)

end

private lemma unit_witness (V W : Submodule ℝ (Space d))
    (h : Module.finrank ℝ V < Module.finrank ℝ W) (g : Orth d) :
    ∃ w : W, ‖w‖ = 1 ∧ Vᗮ.starProjection (turn g w) = turn g w := by
  let L : W →ₗ[ℝ] V := V.orthogonalProjectionOnto.toLinearMap.comp
    ((turn g).toLinearMap.comp W.subtype)
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) h)
  let w := ‖v‖⁻¹ • v
  have hw : L w = 0 := by
    rw [show w = ‖v‖⁻¹ • v from rfl, map_smul, LinearMap.mem_ker.mp hv, smul_zero]
  change V.orthogonalProjectionOnto (turn g w) = 0 at hw
  refine ⟨w, ?_, ?_⟩
  · rw [show w = ‖v‖⁻¹ • v from rfl, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  · rw [Submodule.starProjection_orthogonal_val, V.starProjection_apply, hw]
    simp

private lemma ball_lower (V W : Submodule ℝ (Space d))
    (h : Module.finrank ℝ V < Module.finrank ℝ W) (g : Orth d) (m : ℕ) :
    (1/2:ℝ)^m * ((1/4:ℝ)^(Module.finrank ℝ W) * unitVolume W) ≤
      ∫ y in ball (0:W) 1, ‖Vᗮ.starProjection (turn g y)‖^m := by
  obtain ⟨w,hw,he⟩ := unit_witness V W h g
  let a := (3/4:ℝ) • w
  have ha : ‖a‖ = 3/4 := by norm_num [a,norm_smul,hw]
  have sub : ball a (1/4) ⊆ ball (0:W) 1 := by
    intro y hy
    rw [mem_ball, dist_zero_right]
    have := norm_le_norm_sub_add y a
    rw [mem_ball, dist_eq_norm] at hy
    linarith
  have hi : Continuous (fun y : W => ‖Vᗮ.starProjection (turn g y)‖^m) := by fun_prop
  calc
    _ = ∫ _y in ball a (1/4), (1/2:ℝ)^m := by
      rw [setIntegral_const, smul_eq_mul, ball_real W a (by norm_num : (0:ℝ) < 1/4), mul_comm]
    _ ≤ ∫ y in ball a (1/4), ‖Vᗮ.starProjection (turn g y)‖^m := by
      refine setIntegral_mono_on (ball_int continuous_const _ _) (ball_int hi _ _)
        measurableSet_ball fun y hy => pow_le_pow_left₀ (by norm_num) ?_ _
      have hdist := keep_dist V (turn g w) (turn g y)
      have hd : dist w a = 1/4 := by
        rw [dist_eq_norm, show w - a = (1/4:ℝ) • w by unfold a; module, norm_smul, hw]
        norm_num
      rw [he, (turn g).dist_map] at hdist
      have hh := norm_sub_norm_le (turn g w) (Vᗮ.starProjection (turn g y))
      rw [(turn g).norm_map, show ‖(w:Space d)‖ = 1 from hw, ← dist_eq_norm] at hh
      change _ ≤ dist w y at hdist
      rw [mem_ball, dist_comm] at hy
      linarith [dist_triangle w a y]
    _ ≤ _ := setIntegral_mono_set (ball_int hi _ _)
      (ae_of_all _ fun _ => pow_nonneg (norm_nonneg _) _) (ae_of_all _ fun _ => @sub _)

variable [NeZero d]

def moment (V : Submodule ℝ (Space d)) (m : ℕ) :=
  ∫ g, ‖Vᗮ.starProjection (turn g (e0 d))‖^m ∂orthHaar d

private lemma inner_upper (V : Submodule ℝ (Space d)) {m : ℕ} (hm : 0 < m)
    {y : Space d} (hy : ‖y‖ ≤ 1) :
    (∫ g, ‖Vᗮ.starProjection (turn g y)‖^m ∂orthHaar d) ≤ moment V m := by
  by_cases h : y = 0
  · simp only [h, map_zero, norm_zero, zero_pow hm.ne', integral_zero]
    exact integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  rw [spin (fun u => ‖Vᗮ.starProjection u‖^m) y, orbit, sqrt_sq (norm_nonneg y)]
  refine integral_mono (compact_int (by fun_prop)) (compact_int (by fun_prop)) fun g => ?_
  dsimp only
  rw [map_smul,norm_smul,norm_norm]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hy) _

/-- Average first over a ball of dimension only one more than the discarded space.
Every orientation retains some unit vector in this ball's span. -/
theorem moment_lower (V : Submodule ℝ (Space d)) {m : ℕ}
    (hm : 0 < m) (hv : Module.finrank ℝ V = m) (hd : m < d) :
    (1/2:ℝ)^m * (1/4:ℝ)^(m+1) ≤ moment V m := by
  obtain ⟨v, hv'⟩ := V.exists_of_finrank_lt (by simpa [hv,Space] using hd)
  have he : v ∉ V := by simpa using hv' 1 one_ne_zero
  let W := V ⊔ ℝ ∙ v
  have hw : Module.finrank ℝ W = m+1 := by
    rw [show W = V ⊔ ℝ ∙ v from rfl, Submodule.finrank_sup_span_singleton he, hv]
  let F (g : Orth d) (y : W) := ‖Vᗮ.starProjection (turn g y)‖^m
  have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have hi := prod_ball_int (μ := orthHaar d) (ν := volume) hc (0:W) 1
  apply le_of_mul_le_mul_right _ (unitVolume_pos W)
  calc
    _ = ∫ _g, (1/2:ℝ)^m * ((1/4:ℝ)^(Module.finrank ℝ W) * unitVolume W) ∂orthHaar d := by
      rw [hw, integral_const, probReal_univ, one_smul, mul_assoc]
    _ ≤ ∫ g, ∫ y in ball (0:W) 1, F g y ∂volume ∂orthHaar d :=
      integral_mono (integrable_const _) hi.integral_prod_left
        (fun g => ball_lower V W (by omega) g m)
    _ = ∫ y in ball (0:W) 1, ∫ g, F g y ∂orthHaar d := integral_integral_swap hi
    _ ≤ ∫ _y in ball (0:W) 1, moment V m := by
      refine setIntegral_mono_on hi.integral_prod_right (ball_int continuous_const _ _)
        measurableSet_ball fun y hy => inner_upper V hm ?_
      change ‖y‖ ≤ 1
      exact le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)
    _ = moment V m * unitVolume W := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, unitVolume]

end TruthMines.EvenSlicing
