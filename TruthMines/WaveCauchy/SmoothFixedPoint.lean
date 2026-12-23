import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Smooth dependence of fixed points, and smooth maps between spaces of bounded functions

* `contDiff_fixedPoint`: the fixed point of a uniformly contracting `C^n` family is `C^n` in the
  parameter.
* `contDiff_superpose`: for `G` smooth with compact support, `w ↦ G ∘ w` is smooth on the space of
  bounded continuous real functions.
* `contDiff_translate`: for `f` smooth with compact support on a finite-dimensional space,
  `h ↦ f (· + h)` is a smooth map into the space of bounded continuous functions.
-/

open Asymptotics Filter Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace TruthMines.WaveCauchy

section FixedPoint

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- Two fixed points of a contraction agree. -/
theorem eq_of_fixed {f : X → X} {K : ℝ≥0} (hK : K < 1) (hf : LipschitzWith K f) {a b : X}
    (ha : f a = a) (hb : f b = b) : a = b := by
  have h := hf.dist_le_mul a b
  rw [ha, hb] at h
  have hK' : (K : ℝ) < 1 := by exact_mod_cast hK
  have h0 : dist a b = 0 := by nlinarith [dist_nonneg (x := a) (y := b)]
  exact dist_eq_zero.1 h0

/-- **Smooth dependence of fixed points.** -/
theorem contDiff_fixedPoint {n : ℕ∞ω} (hn : n ≠ 0) {Ψ : P × X → X} (hΨ : ContDiff ℝ n Ψ) {K : ℝ≥0}
    (hK : K < 1) (hc : ∀ h, LipschitzWith K (fun v => Ψ (h, v))) {v : P → X}
    (hv : ∀ h, Ψ (h, v h) = v h) : ContDiff ℝ n v := by
  rw [contDiff_iff_contDiffAt]
  intro h₀
  have cdf : ContDiffAt ℝ n (fun z : P × X => z.2 - Ψ z) (h₀, v h₀) :=
    (contDiff_snd.sub hΨ).contDiffAt
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (h₀, v h₀)) (h₀, v h₀) :=
    (hΨ.differentiable hn _).hasFDerivAt
  have hB : HasFDerivAt (fun w => Ψ (h₀, w))
      (fderiv ℝ Ψ (h₀, v h₀) ∘L ContinuousLinearMap.inr ℝ P X) (v h₀) :=
    hΨd.comp (v h₀) (hasFDerivAt_prodMk_right h₀ (v h₀))
  have hBn : ‖fderiv ℝ Ψ (h₀, v h₀) ∘L ContinuousLinearMap.inr ℝ P X‖ < 1 :=
    lt_of_le_of_lt (hB.le_of_lipschitz (hc h₀)) (by exact_mod_cast hK)
  have hfd : fderiv ℝ (fun z : P × X => z.2 - Ψ z) (h₀, v h₀) =
      ContinuousLinearMap.snd ℝ P X - fderiv ℝ Ψ (h₀, v h₀) :=
    (hasFDerivAt_snd.sub hΨd).fderiv
  have hinv : (fderiv ℝ (fun z : P × X => z.2 - Ψ z) (h₀, v h₀) ∘L
      ContinuousLinearMap.inr ℝ P X).IsInvertible := by
    have h1 : fderiv ℝ (fun z : P × X => z.2 - Ψ z) (h₀, v h₀) ∘L ContinuousLinearMap.inr ℝ P X
        = 1 - fderiv ℝ Ψ (h₀, v h₀) ∘L ContinuousLinearMap.inr ℝ P X := by
      rw [hfd]
      ext w
      simp
    rw [h1]
    obtain ⟨e, he⟩ := isUnit_one_sub_of_norm_lt_one hBn
    rw [← he]
    exact ContinuousLinearMap.IsInvertible.of_inverse (g := (↑e⁻¹ : X →L[ℝ] X))
      (Units.mul_inv e) (Units.inv_mul e)
  have hz := cdf.eventually_apply_implicitFunction hn hinv
  refine (cdf.contDiffAt_implicitFunction hn hinv).congr_of_eventuallyEq ?_
  filter_upwards [hz] with h hh
  simp only [hv h₀, sub_self] at hh
  exact eq_of_fixed hK (hc h) (hv h) (sub_eq_zero.1 hh).symm

end FixedPoint

section Quadratic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A quadratic remainder bound gives a derivative. -/
theorem hasFDerivAt_of_quadratic {f : E → F} {f' : E →L[ℝ] F} {x : E} {C : ℝ}
    (h : ∀ k, ‖f (x + k) - f x - f' k‖ ≤ C * ‖k‖ ^ 2) : HasFDerivAt f f' x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun k => f (x + k) - f x - f' k) =O[𝓝 0] fun k => ‖k‖ ^ 2 :=
    IsBigO.of_bound C (Eventually.of_forall fun k => by simpa using h k)
  exact h1.trans_isLittleO (isLittleO_norm_pow_id one_lt_two)

/-- The first-order Taylor remainder of a function with Lipschitz derivative. -/
theorem norm_taylor_le {f : E → F} {f' : E → E →L[ℝ] F} (hf : ∀ y, HasFDerivAt f (f' y) y)
    {C : ℝ≥0} (hC : LipschitzWith C f') (x k : E) :
    ‖f (x + k) - f x - f' x k‖ ≤ C * ‖k‖ ^ 2 := by
  have h := (convex_closedBall x ‖k‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := f') (φ := f' x) (C := C * ‖k‖) (x := x) (y := x + k)
    (fun y _ => (hf y).hasFDerivWithinAt)
    (fun y hy => by
      have h1 := hC.dist_le_mul y x
      rw [dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.1 hy) C.2))
    (Metric.mem_closedBall_self (norm_nonneg k)) (by simp [Metric.mem_closedBall, dist_eq_norm])
  rw [add_sub_cancel_left] at h
  calc _ ≤ C * ‖k‖ * ‖k‖ := h
    _ = C * ‖k‖ ^ 2 := by ring

end Quadratic

section Superposition

variable {α : Type*} [TopologicalSpace α]

/-- A continuous function with compact support as a bounded continuous function. -/
noncomputable def bcf (f : α → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) : α →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hf _
    (hc.exists_bound_of_continuous hf).choose_spec

@[simp]
theorem bcf_apply (f : α → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (x : α) :
    bcf f hf hc x = f x := rfl

/-- The superposition map `w ↦ G ∘ w`. -/
noncomputable def superpose (G : ℝ →ᵇ ℝ) (w : α →ᵇ ℝ) : α →ᵇ ℝ := G.compContinuous w.toContinuousMap

@[simp]
theorem superpose_apply (G : ℝ →ᵇ ℝ) (w : α →ᵇ ℝ) (x : α) : superpose G w x = G (w x) := rfl

theorem lipschitzWith_superpose {G : ℝ →ᵇ ℝ} {C : ℝ≥0} (hC : LipschitzWith C G) :
    LipschitzWith C (superpose G : (α →ᵇ ℝ) → α →ᵇ ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro x
  exact (hC.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
    (BoundedContinuousFunction.dist_coe_le_dist x) C.2)

/-- Multiplication of bounded continuous functions as a bounded bilinear map. -/
noncomputable def mulB : (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun f g : α →ᵇ ℝ => f * g) (fun f g h => add_mul f g h)
      (fun c f g => smul_mul_assoc c f g) (fun f g h => mul_add f g h)
      (fun c f g => mul_smul_comm c f g))
    1 (fun f g => by simpa using norm_mul_le f g)

@[simp]
theorem mulB_apply (f g : α →ᵇ ℝ) (x : α) : mulB f g x = f x * g x := rfl

theorem contDiff_mulB {n : ℕ∞ω} : ContDiff ℝ n (mulB : (α →ᵇ ℝ) → (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ)) :=
  ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := α →ᵇ ℝ) (F := (α →ᵇ ℝ) →L[ℝ] (α →ᵇ ℝ)) mulB

/-- **The superposition map is smooth** when `G` is smooth with compact support. -/
theorem contDiff_superpose (n : ℕ) : ∀ (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G)
    (hc : HasCompactSupport G),
    ContDiff ℝ n (superpose (bcf G hG.continuous hc) : (α →ᵇ ℝ) → α →ᵇ ℝ) := by
  induction n with
  | zero =>
    intro G hG hc
    obtain ⟨C, hC⟩ := hG.lipschitzWith_of_hasCompactSupport hc (by simp)
    exact contDiff_zero.2 (lipschitzWith_superpose (G := bcf G hG.continuous hc) hC).continuous
  | succ n ih =>
    intro G hG hc
    have hG' : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.1 hG).2
    obtain ⟨C, hC⟩ := hG'.lipschitzWith_of_hasCompactSupport hc.deriv (by simp)
    have hder : ∀ s, HasDerivAt G (deriv G s) s := fun s =>
      ((contDiff_infty_iff_deriv.1 hG).1 s).hasDerivAt
    refine contDiff_succ_iff_hasFDerivAt.2
      ⟨fun w => mulB (superpose (bcf (deriv G) hG'.continuous hc.deriv) w),
        contDiff_mulB.comp (ih _ hG' hc.deriv), fun w => ?_⟩
    refine hasFDerivAt_of_quadratic (C := C) fun k => ?_
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro x
    have hlip : LipschitzWith C
        (fun s : ℝ => ContinuousLinearMap.toSpanSingleton ℝ (deriv G s)) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      have h1 : ContinuousLinearMap.toSpanSingleton ℝ (deriv G a)
          - ContinuousLinearMap.toSpanSingleton ℝ (deriv G b)
          = ContinuousLinearMap.toSpanSingleton ℝ (deriv G a - deriv G b) := by ext; simp
      rw [dist_eq_norm, h1, ContinuousLinearMap.norm_toSpanSingleton, ← dist_eq_norm]
      exact hC.dist_le_mul a b
    have h := norm_taylor_le (f := G) (fun s => (hder s).hasFDerivAt) hlip (w x) (k x)
    have hkx : ‖k x‖ ^ 2 ≤ ‖k‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (BoundedContinuousFunction.norm_coe_le_norm k x) 2
    refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left hkx C.2))
    simp [mul_comm]

end Superposition

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The translate `x ↦ f (x + h)`. -/
noncomputable def translate (f : E →ᵇ ℝ) (h : E) : E →ᵇ ℝ :=
  f.compContinuous ⟨fun x => x + h, continuous_id.add continuous_const⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
@[simp]
theorem translate_apply (f : E →ᵇ ℝ) (h x : E) : translate f h x = f (x + h) := rfl

/-- **Translation is smooth** on smooth functions with compact support. -/
theorem contDiff_translate (n : ℕ) : ∀ (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f), ContDiff ℝ n (translate (bcf f hf.continuous hc)) := by
  induction n with
  | zero =>
    intro f hf hc
    obtain ⟨C, hC⟩ := hf.lipschitzWith_of_hasCompactSupport hc (by simp)
    refine contDiff_zero.2 (LipschitzWith.continuous (K := C) (LipschitzWith.of_dist_le_mul
      fun a b => ?_))
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro x
    simpa using hC.dist_le_mul (x + a) (x + b)
  | succ n ih =>
    intro f hf hc
    have hfd : ∀ v, ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) := fun v =>
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hfc : ∀ v, HasCompactSupport (fun x => fderiv ℝ f x v) := fun v => hc.fderiv_apply ℝ v
    obtain ⟨C, hC⟩ := (hf.fderiv_right (m := ∞) (by simp)).lipschitzWith_of_hasCompactSupport
      (hc.fderiv ℝ) (by simp)
    let L : E → E →L[ℝ] (E →ᵇ ℝ) := fun h => LinearMap.toContinuousLinearMap
      { toFun := fun v => translate (bcf _ (hfd v).continuous (hfc v)) h
        map_add' := fun v w => by ext x; simp
        map_smul' := fun a v => by ext x; simp }
    have hL : ∀ h v, L h v = translate (bcf _ (hfd v).continuous (hfc v)) h := fun h v => rfl
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨L, contDiff_clm_apply_iff.2 fun v => ?_, fun h => ?_⟩
    · simp only [hL]
      exact ih _ (hfd v) (hfc v)
    · refine hasFDerivAt_of_quadratic (C := C) fun k => ?_
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro x
      have h1 := norm_taylor_le (f := f)
        (fun y => (hf.differentiable (by simp) y).hasFDerivAt) hC (x + h) k
      simpa [hL, add_assoc] using h1

end Translation

end TruthMines.WaveCauchy
