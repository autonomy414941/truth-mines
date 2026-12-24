import TruthMines.BoussinesqPlaneBlowup.LabelFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The particle map of a label flow is injective

Uniform bounds on the first two derivatives give a radius on which each `X t` is injective and has
an image of definite size. Injectivity then passes from one time to the next in uniform steps,
starting from `X 0 = id`. Since the particle map preserves area, composition with it does not
increase integrals.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric

namespace TruthMines.BoussinesqPlaneBlowup

variable {S : ℝ} {X V A : ℝ → Plane → Plane} {ϑ : Plane → ℝ}

/-- A map with bounded second derivatives is close to its linearization on balls of uniform
radius. -/
theorem labelFlow_approximatesLinearOn {f : Plane → Plane} {B : ℝ} (hB : 1 ≤ B)
    (hf : ContDiff ℝ 2 f) (h2 : ∀ a, ‖fderiv ℝ (fderiv ℝ f) a‖ ≤ B) (a : Plane) :
    ApproximatesLinearOn f (fderiv ℝ f a) (closedBall a (1 / (8 * B ^ 2)))
      (1 / (8 * B)).toNNReal := by
  have hB0 : 0 < B := by linarith
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hc : ((1 / (8 * B)).toNNReal : ℝ) = 1 / (8 * B) := Real.coe_toNNReal _ (by positivity)
  intro x hx y hy
  rw [hc]
  refine (convex_closedBall a _).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun z _ => hf.differentiable two_ne_zero z) (fun z hz => ?_) hy hx
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => hd.differentiable one_ne_zero z) (fun z _ => h2 z) convex_univ (mem_univ a)
    (mem_univ z)
  rw [mem_closedBall, dist_eq_norm] at hz
  calc _ ≤ B * ‖z - a‖ := h
    _ ≤ B * (1 / (8 * B ^ 2)) := by gcongr
    _ = 1 / (8 * B) := by field_simp

/-- Lower bound for increments on balls of uniform radius. -/
theorem labelFlow_norm_sub_le {f : Plane → Plane} {B : ℝ} (hB : 1 ≤ B)
    (hf : ContDiff ℝ 2 f) (h1 : ∀ a, ‖fderiv ℝ f a‖ ≤ B)
    (h2 : ∀ a, ‖fderiv ℝ (fderiv ℝ f) a‖ ≤ B)
    (hdet : ∀ a, fderiv ℝ f a (EuclideanSpace.single 0 1) 0 *
      fderiv ℝ f a (EuclideanSpace.single 1 1) 1 - fderiv ℝ f a (EuclideanSpace.single 1 1) 0 *
      fderiv ℝ f a (EuclideanSpace.single 0 1) 1 = 1) {x y : Plane}
    (hxy : ‖x - y‖ ≤ 1 / (8 * B ^ 2)) : ‖x - y‖ ≤ 8 * B * ‖f x - f y‖ := by
  have hB0 : 0 < B := by linarith
  have hc : ((1 / (8 * B)).toNNReal : ℝ) = 1 / (8 * B) := Real.coe_toNNReal _ (by positivity)
  have h := labelFlow_approximatesLinearOn hB hf h2 y x
    (by rwa [mem_closedBall, dist_eq_norm]) y (mem_closedBall_self (by positivity))
  rw [hc] at h
  have h3 : ‖x - y‖ ≤ 4 * B * ‖fderiv ℝ f y (x - y)‖ := by
    conv_lhs => rw [← labelFlowAdj_apply (hdet y) (x - y)]
    refine (norm_labelFlowAdj_le _ _).trans ?_
    gcongr; exact h1 y
  have h4 : ‖fderiv ℝ f y (x - y)‖ ≤ ‖f x - f y‖ + 1 / (8 * B) * ‖x - y‖ := by
    have h5 : fderiv ℝ f y (x - y) = (f x - f y) - (f x - f y - fderiv ℝ f y (x - y)) := by abel
    rw [h5]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl h)
  have h6 : ‖x - y‖ ≤ 4 * B * ‖f x - f y‖ + ‖x - y‖ / 2 := by
    calc _ ≤ 4 * B * (‖f x - f y‖ + 1 / (8 * B) * ‖x - y‖) := h3.trans (by gcongr)
      _ = _ := by field_simp; ring
  linarith

/-- An injective area preserving map with bounded derivatives separates distant points. -/
theorem labelFlow_lt_norm_sub {f : Plane → Plane} {B : ℝ} (hB : 1 ≤ B)
    (hf : ContDiff ℝ 2 f) (h1 : ∀ a, ‖fderiv ℝ f a‖ ≤ B)
    (h2 : ∀ a, ‖fderiv ℝ (fderiv ℝ f) a‖ ≤ B)
    (hdet : ∀ a, fderiv ℝ f a (EuclideanSpace.single 0 1) 0 *
      fderiv ℝ f a (EuclideanSpace.single 1 1) 1 - fderiv ℝ f a (EuclideanSpace.single 1 1) 0 *
      fderiv ℝ f a (EuclideanSpace.single 0 1) 1 = 1) (hinj : Function.Injective f) {x y : Plane}
    (hxy : 1 / (8 * B ^ 2) < ‖x - y‖) : 1 / (64 * B ^ 3) < ‖f x - f y‖ := by
  have hB0 : 0 < B := by linarith
  have hc : ((1 / (8 * B)).toNNReal : ℝ) = 1 / (8 * B) := Real.coe_toNNReal _ (by positivity)
  have hn : ((4 * B).toNNReal : ℝ) = 4 * B := Real.coe_toNNReal _ (by positivity)
  let g : (fderiv ℝ f x).NonlinearRightInverse :=
    { toFun := labelFlowAdj (fderiv ℝ f x)
      nnnorm := (4 * B).toNNReal
      bound' := fun w => by
        rw [hn]
        refine (norm_labelFlowAdj_le _ _).trans ?_
        gcongr; exact h1 x
      right_inv' := labelFlow_apply_adj (hdet x) }
  have hs := (labelFlow_approximatesLinearOn hB hf h2
    x).surjOn_closedBall_of_nonlinearRightInverse g (ε := 1 / (8 * B ^ 2)) (b := x) (by positivity)
    subset_rfl
  have hr : (((g.nnnorm : ℝ))⁻¹ - ((1 / (8 * B)).toNNReal : ℝ)) * (1 / (8 * B ^ 2)) =
      1 / (64 * B ^ 3) := by
    have : (g.nnnorm : ℝ) = 4 * B := hn
    rw [this, hc]; field_simp; norm_num
  rw [hr] at hs
  by_contra hle
  obtain ⟨z, hz, hzy⟩ := hs (show f y ∈ closedBall (f x) (1 / (64 * B ^ 3)) by
    rw [mem_closedBall, dist_comm, dist_eq_norm]; exact not_lt.mp hle)
  rw [hinj hzy, mem_closedBall, dist_comm, dist_eq_norm] at hz
  linarith

namespace LabelFlow

theorem exists_bound (h : LabelFlow S X V A ϑ) : ∃ B, 1 ≤ B ∧ ∀ t ∈ Icc 0 S, ∀ a, ‖V t a‖ ≤ B ∧
    ‖fderiv ℝ (X t) a‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ (X t)) a‖ ≤ B := by
  obtain ⟨B, hB⟩ := h.bound
  exact ⟨max 1 B, le_max_left _ _, fun t ht a => ⟨(hB t ht a).1.trans (le_max_right _ _),
    (hB t ht a).2.1.trans (le_max_right _ _), (hB t ht a).2.2.trans (le_max_right _ _)⟩⟩

/-- Particles move at bounded speed. -/
theorem norm_X_sub_le (h : LabelFlow S X V A ϑ) {B : ℝ} (hB : ∀ t ∈ Icc 0 S, ∀ a, ‖V t a‖ ≤ B)
    {s t : ℝ} (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (a : Plane) :
    ‖X t a - X s a‖ ≤ B * |t - s| :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun r hr => h.deriv_X r hr a)
    (fun r hr => hB r hr a) (convex_Icc 0 S) hs ht

/-- The particle map is injective. -/
theorem injective (h : LabelFlow S X V A ϑ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    Function.Injective (X t) := by
  obtain ⟨B, hB1, hB⟩ := h.exists_bound
  have hB0 : 0 < B := by linarith
  set δ := 1 / (128 * B ^ 4) with hδ
  have hδ0 : 0 < δ := by positivity
  have key : ∀ n : ℕ, ∀ t ∈ Icc 0 S, t ≤ n * δ → Function.Injective (X t) := by
    intro n
    induction n with
    | zero =>
      intro t ht htn
      have : t = 0 := le_antisymm (by simpa using htn) ht.1
      subst this
      intro x y hxy
      simpa only [h.init] using hxy
    | succ n ih =>
      intro t ht htn
      push_cast at htn
      set s := max (t - δ) 0 with hs
      have hsI : s ∈ Icc 0 S := ⟨le_max_right _ _, max_le (by linarith [ht.2]) (ht.1.trans ht.2)⟩
      have hsn : s ≤ n * δ := max_le (by linarith) (by positivity)
      have hst : |t - s| ≤ δ := by
        rw [abs_le]
        constructor
        · have : s ≤ t := max_le (by linarith) ht.1
          linarith
        · linarith [le_max_left (t - δ) 0]
      have hinj := ih s hsI hsn
      intro x y hxy
      by_contra hne
      have hmove : ∀ a, ‖X t a - X s a‖ ≤ B * δ := fun a =>
        (h.norm_X_sub_le (fun r hr a => (hB r hr a).1) hsI ht a).trans (by gcongr)
      rcases le_or_gt ‖x - y‖ (1 / (8 * B ^ 2)) with hle | hlt
      · have h1 := labelFlow_norm_sub_le hB1 (h.contDiff_X t ht) (fun a => (hB t ht a).2.1)
          (fun a => (hB t ht a).2.2) (h.area t ht) hle
        rw [hxy, sub_self, norm_zero, mul_zero] at h1
        exact hne (sub_eq_zero.mp (norm_le_zero_iff.mp h1))
      · have h1 := labelFlow_lt_norm_sub hB1 (h.contDiff_X s hsI) (fun a => (hB s hsI a).2.1)
          (fun a => (hB s hsI a).2.2) (h.area s hsI) hinj hlt
        have h2 : X s x - X s y = (X t y - X s y) - (X t x - X s x) := by rw [hxy]; abel
        have h3 : ‖X s x - X s y‖ ≤ B * δ + B * δ := by
          rw [h2]; exact (norm_sub_le _ _).trans (add_le_add (hmove y) (hmove x))
        have h4 : B * δ + B * δ = 1 / (64 * B ^ 3) := by rw [hδ]; field_simp; norm_num
        linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (t / δ)
  exact key n t ht ((div_le_iff₀ hδ0).mp hn)

theorem hasFDerivWithinAt_X (h : LabelFlow S X V A ϑ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ∀ a ∈ (univ : Set Plane), HasFDerivWithinAt (X t) (fderiv ℝ (X t) a) univ a := fun a _ =>
  ((h.contDiff_X t ht).differentiable two_ne_zero a).hasFDerivAt.hasFDerivWithinAt

theorem det_eq_one (h : LabelFlow S X V A ϑ) {t : ℝ} (ht : t ∈ Icc 0 S) (a : Plane) :
    (fderiv ℝ (X t) a).det = 1 := by rw [labelFlow_det]; exact h.area t ht a

/-- Composition with the particle map preserves integrability. -/
theorem integrable_comp (h : LabelFlow S X V A ϑ) {t : ℝ} (ht : t ∈ Icc 0 S) {g : Plane → ℝ}
    (hg : Integrable g) : Integrable fun a => g (X t a) := by
  have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure Plane)
    MeasurableSet.univ (h.hasFDerivWithinAt_X ht) (h.injective ht).injOn g).mp hg.integrableOn
  simpa [h.det_eq_one ht] using h1

/-- Composition with the particle map does not increase integrals of nonnegative functions. -/
theorem integral_comp_le (h : LabelFlow S X V A ϑ) {t : ℝ} (ht : t ∈ Icc 0 S) {g : Plane → ℝ}
    (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x) : ∫ a, g (X t a) ≤ ∫ x, g x := by
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Plane)
    MeasurableSet.univ (h.hasFDerivWithinAt_X ht) (h.injective ht).injOn g
  simp only [h.det_eq_one ht, abs_one, one_smul, Measure.restrict_univ] at h1
  rw [← h1]
  exact setIntegral_le_integral hg (Eventually.of_forall hg0)

end LabelFlow

end TruthMines.BoussinesqPlaneBlowup
