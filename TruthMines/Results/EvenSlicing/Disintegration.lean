module

public import TruthMines.Results.EvenSlicing.Fibers

/-!
# Resolving a spherical displacement perpendicular to an integration plane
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

private lemma inverse_haar {F : Orth d → ℝ} (hF : Continuous F) :
    (∫ g, F g⁻¹ ∂orthHaar d) = ∫ g, F g ∂orthHaar d := by
  have swap := integral_integral_swap (μ := orthHaar d) (ν := orthHaar d)
    (f := fun g k => F (g⁻¹*k)) (compact_int (by unfold Function.uncurry; fun_prop))
  have e (k : Orth d) :
      (∫ g, F (g⁻¹*k) ∂orthHaar d) = ∫ g, F g⁻¹ ∂orthHaar d := by
    simpa only [mul_inv_rev, inv_inv] using
      integral_mul_left_eq_self (μ := orthHaar d) (fun g => F g⁻¹) k⁻¹
  simp_rw [e, integral_mul_left_eq_self] at swap
  simpa using swap.symm

private lemma right_haar (g : Orth d) {F : Orth d → ℝ} (hF : Continuous F) :
    (∫ k, F (k*g) ∂orthHaar d) = ∫ k, F k ∂orthHaar d := by
  rw [← inverse_haar (F := fun k => F (k*g)) (by fun_prop), ← inverse_haar hF]
  simpa only [mul_inv_rev, inv_inv] using
    integral_mul_left_eq_self (μ := orthHaar d) (fun k => F k⁻¹) g⁻¹

variable [NeZero d]

private lemma pulse_turn (g : Orth d) (f : Test d) (s : ℝ) (x : Space d) :
    pulse d s f x = ∫ k, f (x + turn g (ray s k)) ∂orthHaar d := by
  rw [pulse_apply, ← right_haar g (F := fun k => f (x + ray s k)) (by fun_prop)]
  simp only [ray, map_smul, turn, orthToLinearIsometryEquiv_apply, mul_inv_rev, orthApply_mul]

def retained (V : Submodule ℝ (Space d)) (k : Orth d) :=
  ‖Vᗮ.starProjection (turn k (e0 d))‖^2

lemma retained_mem (V : Submodule ℝ (Space d)) (k : Orth d) :
    retained V k ∈ Icc (0:ℝ) 1 := by
  have h := Submodule.norm_starProjection_apply_le Vᗮ (turn k (e0 d))
  rw [(turn k).norm_map, norm_e0] at h
  exact ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) h⟩

omit [NeZero d] in
lemma translate_plane (V : Submodule ℝ (Space d)) (u : Space d) (F : Space d → ℝ) :
    (∫ z : V, F ((z:Space d)+u)) = ∫ z : V, F ((z:Space d)+Vᗮ.starProjection u) := by
  rw [← integral_add_right_eq_self (μ := (volume : Measure V))
    (fun z : V => F ((z:Space d)+Vᗮ.starProjection u)) (V.orthogonalProjectionOnto u)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [Submodule.coe_add, ← V.starProjection_apply, Submodule.starProjection_orthogonal_val]
  congr 1
  abel

omit [NeZero d] in
lemma plane_int (V : Submodule ℝ (Space d)) {f : Test d} {B : ℝ} (hf : vanishes f B)
    (x w : Space d) : Integrable (Function.uncurry
    (fun (g : Orth d) (z : V) => f (x + turn g ((z:Space d)+w)))) (bundle V) := by
  apply Continuous.integrable_of_hasCompactSupport (by unfold Function.uncurry; fun_prop)
  refine HasCompactSupport.intro (isCompact_univ.prod
    (isCompact_closedBall (0:V) (B + ‖x‖ + ‖w‖))) fun a ha => ?_
  simp only [Set.mem_prod, mem_univ, mem_closedBall, dist_zero_right, true_and, not_le] at ha
  simp only [map_add, ← add_assoc]
  exact far_zero hf ((turn _).norm_map w).le (by rwa [LinearIsometryEquiv.norm_map])

lemma orbit_plane (V : Submodule ℝ (Space d)) {f : Test d} {B : ℝ} (hf : vanishes f B)
    (x u : Space d) :
    (∫ a : Frames V, f (x + turn a.1 ((a.2:Space d)+u)) ∂bundle V) =
      ∫ z : V, orbit (offset x f) (‖Vᗮ.starProjection u‖^2 + ‖z‖^2) := by
  have hi := plane_int V hf x
  unfold bundle
  rw [← integral_integral (μ := orthHaar d) (ν := (volume : Measure V)) (hi u)]
  have trans (g : Orth d) := translate_plane V u (fun y => f (x + turn g y))
  simp_rw [trans]
  rw [integral_integral_swap (μ := orthHaar d) (ν := (volume : Measure V)) (hi _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← split_norm V u z, ← spin]
  rfl

def traceTerm (V : Submodule ℝ (Space d)) (f : Test d) (x : Space d) (s : ℝ) (k : Orth d) :=
  ∫ z : V, orbit (offset x f) (s * retained V k + ‖z‖^2)

theorem pulse_formula (V : Submodule ℝ (Space d)) {f : Test d} {B : ℝ}
    (hf : vanishes f B) (x : Space d) {s : ℝ} (hs : 0 ≤ s) :
    fiber V (pulse d s f) x = (∫ k, traceTerm V f x s k ∂orthHaar d) ∧
    Integrable (traceTerm V f x s) (orthHaar d) := by
  let F (a : Frames V) (k : Orth d) := f (x + turn a.1 ((a.2:Space d)+ray s k))
  have hi : Integrable (Function.uncurry F) ((bundle V).prod (orthHaar d)) := by
    apply Continuous.integrable_of_hasCompactSupport (by unfold Function.uncurry F; fun_prop)
    refine HasCompactSupport.intro ((isCompact_univ.prod
      (isCompact_closedBall (0:V) (B + ‖x‖ + √s))).prod isCompact_univ) fun a ha => ?_
    simp only [Set.mem_prod, mem_univ, mem_closedBall, dist_zero_right, true_and, and_true,
      not_le] at ha
    simp only [Function.uncurry, F, map_add, ← add_assoc]
    exact far_zero hf (by rw [LinearIsometryEquiv.norm_map, ray_norm])
      (by rwa [LinearIsometryEquiv.norm_map])
  have e : traceTerm V f x s = fun k => ∫ a, F a k ∂bundle V := by
    funext k
    unfold F traceTerm
    rw [orbit_plane V hf]
    have he : ‖Vᗮ.starProjection (ray s k)‖^2 = s * retained V k := by
      rw [ray, map_smul, norm_smul, mul_pow, Real.norm_of_nonneg (sqrt_nonneg s),
        sq_sqrt hs, retained]
    simp_rw [he]
  rw [e]
  refine ⟨?_,hi.integral_prod_right⟩
  rw [← integral_integral_swap hi, fiber]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  dsimp only
  rw [pulse_turn a.1]
  simp only [F, shift, map_add, add_assoc]

end TruthMines.EvenSlicing
