module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.InvariantForm
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.LinearAlgebra.Reflection
public import TruthMines.Results.MazurRotationFiniteRankIsometry.CornerForm

/-!
# Convex-transitive and maximal norms with a finite-rank isometry

Let `E` be a real normed space with a nontrivial finite-rank isometry. Assume that for some `δ > 0`
the closed convex hull of the orbit of every unit vector contains the ball of radius `δ`. Then some
inner product on `E` is invariant under all isometries and induces an equivalent norm
(`exists_invariant_form`). If the norm of `E` is convex-transitive, or only maximal, then `E` itself
is an inner product space. Neither completeness nor separability is needed.

Let `e` be a minimal idempotent and `β` a corner form for `e`. The pairs
`(S (e y), z ↦ β y (S⁻¹ z))`, for isometries `S` and vectors `y`, span a space `formPairs e β` of
pairs `(x, φ)` of vectors and continuous functionals. This is the graph of a symmetric form on the
span `V` of the translates `S (range e)`:

* it is symmetric (`formPairs_symm`), invariant under all isometries (`formPairs_isometry`), and
  therefore compatible with adjoint pairs (`formPairs_adjoint`);
* it is positive (`formPairs_nonneg`): every `x ∈ V` is fixed by a self-adjoint idempotent `p` of
  the adjoint algebra, built one translate of `e` at a time, along which the form is positive.

The hypothesis on the orbits turns the Cauchy–Schwarz inequality into upper and lower bounds for
`φ x` by multiples of `‖x‖ ^ 2` on `V`, and `V` is dense, so the form extends to `E`. If the norm is
maximal, then the reflections of the inner product are isometries of `E`, so the norm of `x` depends
only on the inner product of `x` with itself. Convex-transitive norms are maximal
(`IsConvexTransitiveNorm.isMaximalNorm`).
-/

@[expose] public section

open Module Metric
open TruthMines.Core.Analysis.FiniteDimensionalIsometry

namespace TruthMines.Results.MazurRotationFiniteRankIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of `E` is convex-transitive: the closed convex hull of the orbit of every unit vector
under the group of surjective linear isometries is the closed unit ball. -/
def IsConvexTransitiveNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ x : E, ‖x‖ = 1 →
    closure (convexHull ℝ {z | ∃ S : E ≃ₗᵢ[ℝ] E, S x = z}) = closedBall (0 : E) 1

/-- The closed convex hull of the orbit of every unit vector under the group of surjective linear
isometries contains the closed ball of radius `δ`. -/
def OrbitHullsContainBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ) : Prop :=
  ∀ x : E, ‖x‖ = 1 →
    closedBall (0 : E) δ ⊆ closure (convexHull ℝ {z | ∃ S : E ≃ₗᵢ[ℝ] E, S x = z})

/-- The norm of `E` is maximal: no equivalent norm has a strictly larger group of surjective linear
isometries. -/
def IsMaximalNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ N : Seminorm ℝ E, (∃ c C : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ N x ∧ N x ≤ C * ‖x‖) →
    (∀ (S : E ≃ₗᵢ[ℝ] E) (x : E), N (S x) = N x) →
    ∀ g : E ≃ₗ[ℝ] E, (∀ x, N (g x) = N x) → ∀ x, ‖g x‖ = ‖x‖

variable {e : E →L[ℝ] E} {β : E →ₗ[ℝ] E →L[ℝ] ℝ}

/-- The span of the pairs `(S (e y), β y ∘ S⁻¹)`: the graph of the form on the span of the
translates of the range of `e`. -/
def formPairs (e : E →L[ℝ] E) (β : E →ₗ[ℝ] E →L[ℝ] ℝ) : Submodule ℝ (E × (E →L[ℝ] ℝ)) :=
  Submodule.span ℝ {p | ∃ (S : E ≃ₗᵢ[ℝ] E) (y : E), p = (S (e y), (β y).comp (toOp S⁻¹))}

theorem mem_formPairs (S : E ≃ₗᵢ[ℝ] E) (y : E) :
    (S (e y), (β y).comp (toOp S⁻¹)) ∈ formPairs e β :=
  Submodule.subset_span ⟨S, y, rfl⟩

theorem formPairs_symm (hβ : IsCornerForm e β) {p q : E × (E →L[ℝ] ℝ)} (hp : p ∈ formPairs e β)
    (hq : q ∈ formPairs e β) : p.2 q.1 = q.2 p.1 := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨S, y, rfl⟩ := hp
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨T, z, rfl⟩ := hq
      change β y ((S⁻¹ * T) (e z)) = β z ((T⁻¹ * S) (e y))
      rw [← hβ.symm ((T⁻¹ * S) (e y)) z, hβ.adjoint, mul_inv_rev, inv_inv]
    | zero => simp
    | add _ _ _ _ h h' => simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply, h, h']
    | smul c _ _ h => simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply, h]
  | zero => simp
  | add _ _ _ _ h h' => simp only [Prod.fst_add, Prod.snd_add, map_add, add_apply, h, h']
  | smul c _ _ h => simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_apply, h]

theorem formPairs_isometry (S : E ≃ₗᵢ[ℝ] E) {x : E} {φ : E →L[ℝ] ℝ}
    (h : (x, φ) ∈ formPairs e β) : (S x, φ.comp (toOp S⁻¹)) ∈ formPairs e β := by
  suffices ∀ p ∈ formPairs e β, (S p.1, p.2.comp (toOp S⁻¹)) ∈ formPairs e β from this _ h
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨T, y, rfl⟩ := hp
    have h := mem_formPairs (e := e) (β := β) (S * T) y
    rw [mul_inv_rev, map_mul] at h
    exact h
  | zero => convert Submodule.zero_mem (formPairs e β) using 1; simp
  | add _ _ _ _ h h' =>
    convert Submodule.add_mem _ h h' using 1
    simp
  | smul c _ _ h =>
    convert Submodule.smul_mem _ c h using 1
    simp

theorem formPairs_adjoint {a b : E →L[ℝ] E} (hab : (a, b) ∈ adjointPairs E) {x : E}
    {φ : E →L[ℝ] ℝ} (h : (x, φ) ∈ formPairs e β) : (a x, φ.comp b) ∈ formPairs e β := by
  obtain ⟨M, -, hab⟩ := hab
  induction hab using pairsOn_induction with
  | gen g hg =>
    convert Submodule.sub_mem _ (formPairs_isometry g h) h using 1
    ext <;> simp
  | zero => convert Submodule.zero_mem (formPairs e β) using 1; simp
  | add _ _ _ _ _ _ h h' =>
    convert Submodule.add_mem _ h h' using 1
    simp
  | smul c _ _ _ h =>
    convert Submodule.smul_mem _ c h using 1
    simp

/-- Self-adjoint idempotents of the adjoint algebra along which the form is positive. -/
structure IsPositiveIdempotent (e : E →L[ℝ] E) (β : E →ₗ[ℝ] E →L[ℝ] ℝ) (p : E →L[ℝ] E) : Prop where
  selfAdjoint : (p, p) ∈ adjointPairs E
  idem : p * p = p
  nonneg : ∀ x φ, (x, φ) ∈ formPairs e β → 0 ≤ φ (p x)

/-- A positive idempotent `p` can be enlarged so as to fix a given translate of the range of `e`. -/
theorem IsPositiveIdempotent.exists_extend (he : IsMinimalIdempotent e) (hβ : IsCornerForm e β)
    {p : E →L[ℝ] E} (hp : IsPositiveIdempotent e β p) (S : E ≃ₗᵢ[ℝ] E) :
    ∃ p', IsPositiveIdempotent e β p' ∧ p' * p = p ∧ ∀ y, p' (S (e y)) = S (e y) := by
  set q := toOp S * e * toOp S⁻¹ with hqdef
  have hq : (q, q) ∈ adjointPairs E := adjointPairs_conj S he.selfAdjoint
  have hqq : q * q = q := by
    calc q * q = toOp S * e * (toOp S⁻¹ * toOp S) * e * toOp S⁻¹ := by
          simp only [hqdef, mul_assoc]
      _ = toOp S * (e * e) * toOp S⁻¹ := by rw [toOp_inv_mul, mul_one, mul_assoc (toOp S) e e]
      _ = q := by rw [he.idem]
  have hqS : ∀ y, q (S (e y)) = S (e y) := fun y => by
    change S (e (S⁻¹ (S (e y)))) = _
    have : S⁻¹ (S (e y)) = e y := by simp
    rw [this, he.apply_apply]
  -- `q (1 - p) q = c q`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, q * (1 - p) * q = c • q := by
    have h1 := adjointPairs_conj S⁻¹ hp.selfAdjoint
    rw [inv_inv] at h1
    obtain ⟨r, hr⟩ := he.scalar (e * (toOp S⁻¹ * p * toOp S) * e)
      (by simpa only [mul_assoc] using
        adjointPairs_mul (adjointPairs_mul he.selfAdjoint h1) he.selfAdjoint)
      (by rw [← mul_assoc, ← mul_assoc, he.idem, mul_assoc (e * _) e e, he.idem])
    refine ⟨1 - r, ?_⟩
    have h2 : q * p * q = r • q := by
      calc q * p * q = toOp S * (e * (toOp S⁻¹ * p * toOp S) * e) * toOp S⁻¹ := by
            simp only [hqdef, mul_assoc]
        _ = r • q := by rw [hr, mul_smul_comm, smul_mul_assoc]
    rw [mul_sub, mul_one, sub_mul, hqq, h2, sub_smul, one_smul]
  -- `a = (1 - p) q` satisfies `a* a = c q`
  have ha : ((1 - p) * q, q * (1 - p)) ∈ adjointPairs E := by
    have := Submodule.sub_mem _ hq (adjointPairs_mul hp.selfAdjoint hq)
    simpa [sub_mul, mul_sub] using this
  have hpp : (1 - p) * (1 - p) = 1 - p := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hp.idem, sub_self, sub_zero]
  have haa : q * (1 - p) * ((1 - p) * q) = c • q := by
    calc q * (1 - p) * ((1 - p) * q) = q * ((1 - p) * (1 - p)) * q := by simp only [mul_assoc]
      _ = c • q := by rw [hpp, hc]
  obtain ⟨y₀, hy₀, hy₀0⟩ := he.exists_fixed
  have hSy₀ : S y₀ ≠ 0 := fun h => hy₀0 ((map_eq_zero_iff _ S.injective).mp h)
  have hc0 := nonneg_of_apply_apply ha hSy₀ (r := c) (by
    have h1 := congrArg (fun a : E →L[ℝ] E => a (S y₀)) haa
    change (q * (1 - p)) (((1 - p) * q) (S y₀)) = c • q (S y₀) at h1
    have h2 := hqS y₀
    rw [hy₀] at h2
    rwa [h2] at h1)
  rcases hc0.1.eq_or_lt with h0 | h0
  · -- `p` already fixes the translate
    have h1 : (1 - p) * q = 0 := eq_zero_of_mul_eq_zero ha (by rw [haa, ← h0, zero_smul])
    refine ⟨p, hp, hp.idem, fun y => ?_⟩
    have h2 := congrArg (fun a : E →L[ℝ] E => a (S (e y))) h1
    change q (S (e y)) - p (q (S (e y))) = 0 at h2
    rw [hqS] at h2
    exact (sub_eq_zero.mp h2).symm
  · set f := (1 - p) * q * (1 - p) with hf
    have hpf : p * f = 0 := by
      calc p * f = (p - p * p) * q * (1 - p) := by rw [hf]; noncomm_ring
        _ = 0 := by rw [hp.idem, sub_self, zero_mul, zero_mul]
    have hfp : f * p = 0 := by
      calc f * p = (1 - p) * q * (p - p * p) := by rw [hf]; noncomm_ring
        _ = 0 := by rw [hp.idem, sub_self, mul_zero]
    have hfq : f * q = c • ((1 - p) * q) := by
      calc f * q = (1 - p) * (q * (1 - p) * q) := by simp only [hf, mul_assoc]
        _ = _ := by rw [hc, mul_smul_comm]
    have hff : f * f = c • f := by
      calc f * f = f * (1 - p) * q * (1 - p) := by rw [hf]; simp only [mul_assoc]
        _ = f * q * (1 - p) := by rw [mul_sub f, mul_one, hfp, sub_zero]
        _ = c • f := by rw [hfq, smul_mul_assoc]
    have hfa : (f, f) ∈ adjointPairs E := by
      have h2 := adjointPairs_mul ha (adjointPairs_swap ha)
      have h3 : (1 - p) * q * (q * (1 - p)) = f := by
        calc _ = (1 - p) * (q * q) * (1 - p) := by simp only [mul_assoc]
          _ = _ := by rw [hqq]
      rwa [h3] at h2
    refine ⟨p + c⁻¹ • f, ⟨Submodule.add_mem _ hp.selfAdjoint (Submodule.smul_mem _ c⁻¹ hfa),
      ?_, fun x φ h => ?_⟩, ?_, fun y => ?_⟩
    · rw [mul_add, add_mul, add_mul, hp.idem, smul_mul_assoc, hfp, smul_zero, add_zero,
        mul_smul_comm, hpf, smul_zero, zero_add, smul_mul_smul_comm, hff, smul_smul,
        mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
    · -- the new part contributes `c⁻¹ β y y` with `y = S⁻¹ (1 - p) x`
      have h1 := Submodule.sub_mem _ h (formPairs_adjoint hp.selfAdjoint h)
      set y := S⁻¹ (x - p x) with hy
      have h2 : φ (f x) = β y y := by
        have h3 := formPairs_symm hβ h1 (mem_formPairs (e := e) (β := β) S y)
        have h4 : f x = S (e y) - p (S (e y)) := rfl
        rw [h4, map_sub]
        exact h3
      change 0 ≤ φ (p x + c⁻¹ • f x)
      rw [map_add, map_smul, h2, smul_eq_mul]
      exact add_nonneg (hp.nonneg x φ h) (mul_nonneg (inv_nonneg.mpr h0.le) (hβ.nonneg y))
    · rw [add_mul, hp.idem, smul_mul_assoc, hfp, smul_zero, add_zero]
    · have h1 : (p + c⁻¹ • f) * q = q := by
        rw [add_mul, smul_mul_assoc, hfq, smul_smul, inv_mul_cancel₀ h0.ne', one_smul, sub_mul,
          one_mul, add_sub_cancel]
      have h2 := congrArg (fun a : E →L[ℝ] E => a (S (e y))) h1
      change (p + c⁻¹ • f) (q (S (e y))) = q (S (e y)) at h2
      rwa [hqS] at h2

/-- The form is positive. -/
theorem formPairs_nonneg (he : IsMinimalIdempotent e) (hβ : IsCornerForm e β) {x : E}
    {φ : E →L[ℝ] ℝ} (h : (x, φ) ∈ formPairs e β) : 0 ≤ φ x := by
  -- some positive idempotent fixes `x`
  have key : ∀ z ∈ formPairs e β, ∀ p, IsPositiveIdempotent e β p →
      ∃ p', IsPositiveIdempotent e β p' ∧ p' * p = p ∧ p' z.1 = z.1 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨S, y, rfl⟩ := hz
      intro p hp
      obtain ⟨p', h1, h2, h3⟩ := hp.exists_extend he hβ S
      exact ⟨p', h1, h2, h3 y⟩
    | zero => exact fun p hp => ⟨p, hp, hp.idem, map_zero p⟩
    | add z w _ _ hz hw =>
      intro p hp
      obtain ⟨p₁, h₁, h₂, h₃⟩ := hz p hp
      obtain ⟨p₂, k₁, k₂, k₃⟩ := hw p₁ h₁
      refine ⟨p₂, k₁, by rw [← h₂, ← mul_assoc, k₂], ?_⟩
      have h4 : p₂ z.1 = z.1 := by
        have h5 := congrArg (fun a : E →L[ℝ] E => a z.1) k₂
        change p₂ (p₁ z.1) = p₁ z.1 at h5
        rwa [h₃] at h5
      rw [Prod.fst_add, map_add, h4, k₃]
    | smul c z _ hz =>
      intro p hp
      obtain ⟨p₁, h₁, h₂, h₃⟩ := hz p hp
      exact ⟨p₁, h₁, h₂, by rw [Prod.smul_fst, map_smul, h₃]⟩
  obtain ⟨p, hp, -, hpx⟩ := key _ h 0
    ⟨Submodule.zero_mem _, mul_zero _, fun x φ _ => (map_zero φ).ge⟩
  have h1 := hp.nonneg x φ h
  rwa [hpx] at h1

/-- The Cauchy–Schwarz inequality. -/
theorem formPairs_sq_le (he : IsMinimalIdempotent e) (hβ : IsCornerForm e β) {x z : E}
    {φ ψ : E →L[ℝ] ℝ} (h : (x, φ) ∈ formPairs e β) (h' : (z, ψ) ∈ formPairs e β) :
    φ z ^ 2 ≤ φ x * ψ z := by
  let B : LinearMap.BilinForm ℝ (formPairs e β) := LinearMap.mk₂ ℝ
    (fun p q : formPairs e β => p.1.2 q.1.1)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  exact B.apply_sq_le_of_symm (fun p : formPairs e β => formPairs_nonneg he hβ p.2)
    ⟨fun p q : formPairs e β => formPairs_symm hβ p.2 q.2⟩ ⟨_, h⟩ ⟨_, h'⟩

/-- A bound for a functional on one orbit gives a bound on `E`. -/
theorem OrbitHullsContainBall.mul_abs_le {δ : ℝ} (hδ : 0 < δ) (hE : OrbitHullsContainBall E δ)
    {x : E} (hx : x ≠ 0) {ψ : E →L[ℝ] ℝ} {D : ℝ} (h : ∀ S : E ≃ₗᵢ[ℝ] E, |ψ (S x)| ≤ D) (z : E) :
    δ * ‖x‖ * |ψ z| ≤ D * ‖z‖ := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : closedBall (0 : E) δ ⊆ ψ ⁻¹' Set.Icc (-(‖x‖⁻¹ * D)) (‖x‖⁻¹ * D) := by
    refine (hE (‖x‖⁻¹ • x)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne'])).trans ?_
    refine closure_minimal (convexHull_min ?_ ?_) (isClosed_Icc.preimage ψ.continuous)
    · rintro _ ⟨S, rfl⟩
      rw [Set.mem_preimage, Set.mem_Icc, ← abs_le, map_smul, map_smul, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hx')]
      exact mul_le_mul_of_nonneg_left (h S) (inv_nonneg.mpr hx'.le)
    · exact (convex_Icc _ _).linear_preimage (ψ : E →ₗ[ℝ] ℝ)
  have h2 := h1 (show (δ * ‖z‖⁻¹) • z ∈ closedBall (0 : E) δ by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
      inv_mul_cancel₀ hz'.ne', mul_one])
  rw [Set.mem_preimage, Set.mem_Icc, ← abs_le, map_smul, smul_eq_mul, abs_mul,
    abs_of_pos (mul_pos hδ (inv_pos.mpr hz'))] at h2
  calc δ * ‖x‖ * |ψ z| = ‖x‖ * ‖z‖ * (δ * ‖z‖⁻¹ * |ψ z|) := by field_simp
    _ ≤ ‖x‖ * ‖z‖ * (‖x‖⁻¹ * D) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = D * ‖z‖ := by field_simp

/-- The values of the form at any two vectors are comparable to the squares of their norms. -/
theorem formPairs_mul_norm_sq_le {δ : ℝ} (hδ : 0 < δ) (hE : OrbitHullsContainBall E δ)
    (he : IsMinimalIdempotent e) (hβ : IsCornerForm e β) {x z : E} {φ ψ : E →L[ℝ] ℝ}
    (h : (x, φ) ∈ formPairs e β) (h' : (z, ψ) ∈ formPairs e β) :
    δ ^ 2 * (ψ z * ‖x‖ ^ 2) ≤ φ x * ‖z‖ ^ 2 := by
  have hφ := formPairs_nonneg he hβ h
  have hψ := formPairs_nonneg he hβ h'
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h1 := hE.mul_abs_le hδ hx (ψ := ψ) (D := √(ψ z * φ x)) (fun S => by
    refine Real.abs_le_sqrt ?_
    have h2 := formPairs_sq_le he hβ h' (formPairs_isometry S h)
    have h3 : (φ.comp (toOp S⁻¹)) (S x) = φ x := by
      change φ (S⁻¹ (S x)) = φ x
      simp
    rwa [h3] at h2) z
  rw [abs_of_nonneg hψ] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hψ hφ)] at h2
  rcases hψ.eq_or_lt with h3 | h3
  · rw [← h3, zero_mul, mul_zero]
    positivity
  · refine le_of_mul_le_mul_left ?_ h3
    linarith

/-- **The invariant inner product.** Let `E` be a real normed space such that the closed convex hull
of the orbit of every unit vector contains the ball of radius `δ > 0`. If `E` has a nontrivial
finite-rank isometry, then some inner product on `E` is invariant under all surjective linear
isometries and induces an equivalent norm. -/
theorem exists_invariant_form {δ : ℝ} (hδ : 0 < δ) (hE : OrbitHullsContainBall E δ)
    {T : E ≃ₗᵢ[ℝ] E} (hT : T ≠ 1) (hfin : IsFiniteRankIsometry T) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ, (∀ x y, B x y = B y x) ∧
      (∀ x, δ ^ 2 * ‖x‖ ^ 2 ≤ B x x ∧ δ ^ 2 * B x x ≤ ‖x‖ ^ 2) ∧
      ∀ (S : E ≃ₗᵢ[ℝ] E) (x y : E), B (S x) (S y) = B x y := by
  obtain ⟨e, he⟩ := exists_minimalIdempotent hT hfin
  obtain ⟨β, hβ⟩ := he.exists_isCornerForm
  obtain ⟨y₀, hy₀, hy₀0⟩ := he.exists_fixed
  have hmem : ∀ (S : E ≃ₗᵢ[ℝ] E) (r : ℝ),
      (S (r • y₀), (β (r • y₀)).comp (toOp S⁻¹)) ∈ formPairs e β := fun S r => by
    have h := mem_formPairs (e := e) (β := β) S (r • y₀)
    rwa [map_smul e, hy₀] at h
  -- the form as a linear map on the dense subspace of the vectors that carry it
  let ι : formPairs e β →ₗ[ℝ] E := LinearMap.fst ℝ E (E →L[ℝ] ℝ) ∘ₗ (formPairs e β).subtype
  let j : formPairs e β →ₗ[ℝ] E →L[ℝ] ℝ :=
    LinearMap.snd ℝ E (E →L[ℝ] ℝ) ∘ₗ (formPairs e β).subtype
  have hdense : DenseRange ι := by
    let V : Submodule ℝ E := LinearMap.range ι
    have h1 : closedBall (0 : E) δ ⊆ V.topologicalClosure := by
      refine (hE (‖y₀‖⁻¹ • y₀) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀0)])).trans ?_
      refine closure_mono (convexHull_min ?_ V.convex)
      rintro _ ⟨S, rfl⟩
      exact ⟨⟨_, hmem S _⟩, rfl⟩
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · exact V.topologicalClosure.zero_mem
    · have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have h2 := V.topologicalClosure.smul_mem (‖z‖ * δ⁻¹)
        (h1 (show (δ * ‖z‖⁻¹) • z ∈ closedBall (0 : E) δ by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
            inv_mul_cancel₀ hz', mul_one]))
      have h3 : ‖z‖ * δ⁻¹ * (δ * ‖z‖⁻¹) = 1 := by field_simp
      rwa [smul_smul, h3, one_smul] at h2
  have hbase : (y₀, β y₀) ∈ formPairs e β := by
    have h := hmem 1 1
    rw [one_smul, inv_one, map_one] at h
    exact h
  set κ := β y₀ y₀ with hκ
  have hκ0 : 0 < κ := hβ.pos y₀ (by rwa [hy₀])
  have hy₀' : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀0
  have hupper : ∀ p : formPairs e β, δ ^ 2 * (j p (ι p) * ‖y₀‖ ^ 2) ≤ κ * ‖ι p‖ ^ 2 := fun p =>
    formPairs_mul_norm_sq_le hδ hE he hβ hbase p.2
  have hlower : ∀ p : formPairs e β, δ ^ 2 * (κ * ‖ι p‖ ^ 2) ≤ j p (ι p) * ‖y₀‖ ^ 2 := fun p =>
    formPairs_mul_norm_sq_le hδ hE he hβ p.2 hbase
  -- the form is bounded
  have hbound : ∀ p, ‖j p‖ ≤ κ / (δ * ‖y₀‖) ^ 2 * ‖ι p‖ := fun p => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
    have h1 := hE.mul_abs_le hδ hy₀0 (ψ := j p) (D := √(j p (ι p) * κ)) (fun S => by
      refine Real.abs_le_sqrt ?_
      have h2 := formPairs_sq_le he hβ p.2 (formPairs_isometry S hbase)
      have h3 : ((β y₀).comp (toOp S⁻¹)) (S y₀) = κ := by
        change β y₀ (S⁻¹ (S y₀)) = κ
        simp [hκ]
      rwa [h3] at h2) z
    have h2 : √(j p (ι p) * κ) ≤ κ * ‖ι p‖ / (δ * ‖y₀‖) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (by positivity)]
      calc j p (ι p) * κ * (δ * ‖y₀‖) ^ 2 = κ * (δ ^ 2 * (j p (ι p) * ‖y₀‖ ^ 2)) := by ring
        _ ≤ κ * (κ * ‖ι p‖ ^ 2) := mul_le_mul_of_nonneg_left (hupper p) hκ0.le
        _ = _ := by ring
    have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg z))
    rw [Real.norm_eq_abs, ← mul_le_mul_iff_right₀ (show 0 < δ * ‖y₀‖ by positivity)]
    calc δ * ‖y₀‖ * |j p z| ≤ κ * ‖ι p‖ / (δ * ‖y₀‖) * ‖z‖ := h3
      _ = _ := by field_simp
  let J : E →L[ℝ] E →L[ℝ] ℝ :=
    LinearMap.extendOfNorm (E := formPairs e β) (Eₗ := E) (F := E →L[ℝ] ℝ) j ι
  have hJ : ∀ p, J (ι p) = j p := LinearMap.extendOfNorm_eq hdense ⟨_, hbound⟩
  set c := ‖y₀‖ ^ 2 / κ with hc
  have hcκ : c * κ = ‖y₀‖ ^ 2 := div_mul_cancel₀ _ hκ0.ne'
  have hc0 : 0 < c := by positivity
  have hdense₂ := hdense.prodMap hdense
  refine ⟨c • J, fun x y => ?_, fun x => ⟨?_, ?_⟩, fun S x y => ?_⟩
  · refine hdense₂.induction_on (p := fun z : E × E => (c • J) z.1 z.2 = (c • J) z.2 z.1) (x, y)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    rintro ⟨p, q⟩
    simp only [Prod.map_apply, smul_apply, hJ]
    exact congrArg (c • ·) (formPairs_symm hβ p.2 q.2)
  · refine hdense.induction_on (p := fun x => δ ^ 2 * ‖x‖ ^ 2 ≤ (c • J) x x) x
      (isClosed_le (by fun_prop) (by fun_prop)) fun p => ?_
    simp only [smul_apply, hJ, smul_eq_mul]
    refine le_of_mul_le_mul_right ?_ hκ0
    calc δ ^ 2 * ‖ι p‖ ^ 2 * κ = δ ^ 2 * (κ * ‖ι p‖ ^ 2) := by ring
      _ ≤ j p (ι p) * ‖y₀‖ ^ 2 := hlower p
      _ = _ := by rw [← hcκ]; ring
  · refine hdense.induction_on (p := fun x => δ ^ 2 * (c • J) x x ≤ ‖x‖ ^ 2) x
      (isClosed_le (by fun_prop) (by fun_prop)) fun p => ?_
    simp only [smul_apply, hJ, smul_eq_mul]
    refine le_of_mul_le_mul_right ?_ hκ0
    calc δ ^ 2 * (c * j p (ι p)) * κ = δ ^ 2 * (j p (ι p) * (c * κ)) := by ring
      _ ≤ κ * ‖ι p‖ ^ 2 := by rw [hcκ]; exact hupper p
      _ = _ := by ring
  · refine hdense₂.induction_on (p := fun z : E × E => (c • J) (S z.1) (S z.2) = (c • J) z.1 z.2)
      (x, y) (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    rintro ⟨p, q⟩
    have h1 : S (ι p) = ι ⟨_, formPairs_isometry S p.2⟩ := rfl
    have h2 : j ⟨_, formPairs_isometry S p.2⟩ (S (ι q)) = j p (ι q) := by
      change j p (S⁻¹ (S (ι q))) = _
      simp
    simp only [Prod.map_apply, smul_apply, hJ]
    rw [h1, hJ, h2]

/-- **The maximal case.** Let `E` be a real normed space with a maximal norm such that the closed
convex hull of the orbit of every unit vector contains the ball of radius `δ > 0`. If `E` has a
nontrivial finite-rank isometry, then `E` is an inner product space. -/
theorem innerProductSpaceable_of_maximalNorm {δ : ℝ} (hδ : 0 < δ) (hE : OrbitHullsContainBall E δ)
    (hmax : IsMaximalNorm E) {T : E ≃ₗᵢ[ℝ] E} (hT : T ≠ 1) (hfin : IsFiniteRankIsometry T) :
    InnerProductSpaceable E := by
  obtain ⟨B, hs, hB, hi⟩ := exists_invariant_form hδ hE hT hfin
  have h0 : ∀ x, 0 ≤ B x x := fun x => le_trans (by positivity) (hB x).1
  have hpos : ∀ x, x ≠ 0 → 0 < B x x := fun x hx =>
    lt_of_lt_of_le (by have := norm_pos_iff.mpr hx; positivity) (hB x).1
  have hcs : ∀ x y, B x y ^ 2 ≤ B x x * B y y := fun x y => by
    let B' : LinearMap.BilinForm ℝ E := LinearMap.mk₂ ℝ (fun x y => B x y)
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
    exact B'.apply_sq_le_of_symm h0 ⟨hs⟩ x y
  let N : Seminorm ℝ E := Seminorm.of (fun x => √(B x x))
    (fun x y => by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h1 : B x y ≤ √(B x x) * √(B y y) := by
        rw [← Real.sqrt_mul (h0 x)]
        exact Real.le_sqrt_of_sq_le (hcs x y)
      have h2 : B (x + y) (x + y) = B x x + 2 * B x y + B y y := by
        simp only [map_add, add_apply, hs y x]
        ring
      rw [h2, add_sq, Real.sq_sqrt (h0 x), Real.sq_sqrt (h0 y)]
      linarith)
    (fun r x => by
      have h1 : B (r • x) (r • x) = r ^ 2 * B x x := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      rw [h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs])
  have hN : ∀ x, N x = √(B x x) := fun _ => rfl
  have hequiv : ∀ x, δ * ‖x‖ ≤ N x ∧ N x ≤ δ⁻¹ * ‖x‖ := fun x => by
    rw [hN]
    refine ⟨Real.le_sqrt_of_sq_le (by rw [mul_pow]; exact (hB x).1),
      Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
    rw [mul_pow, inv_pow, le_inv_mul_iff₀ (by positivity)]
    exact (hB x).2
  -- reflections of the inner product are isometries of `E`, so the norm is a function of `B x x`
  have key : ∀ x y, B x x = B y y → ‖x‖ = ‖y‖ := fun x y hxy => by
    rcases eq_or_ne x y with rfl | hne
    · rfl
    set w := x - y with hw
    have hw0 : 0 < B w w := hpos w (sub_ne_zero.mpr hne)
    let f : Module.Dual ℝ E := (2 / B w w) • (B w : E →ₗ[ℝ] ℝ)
    have hf : ∀ v, f v = 2 / B w w * B w v := fun _ => rfl
    have hfw : f w = 2 := by rw [hf, div_mul_cancel₀ _ hw0.ne']
    have h1 : ∀ v, N (Module.reflection hfw v) = N v := fun v => by
      rw [hN, hN, Module.reflection_apply]
      congr 1
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hs v w]
      have h2 : f v * B w w = 2 * B w v := by rw [hf]; field_simp
      linear_combination f v * h2
    have h2 : Module.reflection hfw x = y := by
      have h3 : B w w = 2 * B w x := by
        have h4 : B w w = B x x - 2 * B x y + B y y := by
          simp only [hw, map_sub, sub_apply, hs y x]
          ring
        have h5 : B w x = B x x - B x y := by simp only [hw, map_sub, sub_apply, hs y x]
        rw [h4, h5, ← hxy]
        ring
      have h6 : f x = 1 := by
        rw [hf, h3]
        have : B w x ≠ 0 := by
          intro h7
          rw [h7, mul_zero] at h3
          exact hw0.ne' h3
        field_simp
      rw [Module.reflection_apply, h6, one_smul, hw, sub_sub_cancel]
    have h3 := hmax N ⟨δ, δ⁻¹, hδ, hequiv⟩ (fun S v => by rw [hN, hN, hi]) _ h1 x
    rw [h2] at h3
    exact h3.symm
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (LinearIsometryEquiv.ext fun x => (h _).trans (h _).symm)
  have hb₀ := hpos x₀ hx₀
  have hform : ∀ x, ‖x‖ * ‖x‖ = ‖x₀‖ ^ 2 / B x₀ x₀ * B x x := fun x => by
    set t := √(B x x / B x₀ x₀) with ht
    have ht2 : t ^ 2 = B x x / B x₀ x₀ := Real.sq_sqrt (div_nonneg (h0 x) hb₀.le)
    have h1 := key x (t • x₀) (by
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← sq, ht2, div_mul_cancel₀ _ hb₀.ne'])
    rw [h1, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← sq, mul_pow, ht2]
    ring
  refine ⟨fun x y => ?_⟩
  simp only [hform, map_add, map_sub, add_apply, sub_apply]
  ring

/-- A convex-transitive norm is maximal: an equivalent norm that is invariant under the isometries
of `E` is constant on the unit sphere. -/
theorem IsConvexTransitiveNorm.isMaximalNorm (h : IsConvexTransitiveNorm E) : IsMaximalNorm E := by
  rintro N ⟨c, C, hc, hN⟩ hinv g hg x
  have hcont : Continuous N := by
    refine Seminorm.continuous_of_le (q := C.toNNReal • normSeminorm ℝ E)
      (continuous_const.smul continuous_norm) fun x => ?_
    exact (hN x).2.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg x))
  have hle : ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → N y ≤ N x := fun x y hx hy => by
    have h1 : closure (convexHull ℝ {z | ∃ S : E ≃ₗᵢ[ℝ] E, S x = z}) ⊆ {z | N z ≤ N x} := by
      refine closure_minimal (convexHull_min ?_ ?_) (isClosed_le hcont continuous_const)
      · rintro _ ⟨S, rfl⟩
        exact (hinv S x).le
      · simpa using N.convexOn.convex_le (N x)
    exact h1 (h x hx ▸ by simp [hy])
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hgx : g x ≠ 0 := by simpa using hx
  have hunit : ∀ z : E, z ≠ 0 → ‖‖z‖⁻¹ • z‖ = 1 := fun z hz => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have h1 := le_antisymm (hle _ _ (hunit _ hx) (hunit _ hgx)) (hle _ _ (hunit _ hgx) (hunit _ hx))
  rw [map_smul_eq_mul, map_smul_eq_mul, hg, norm_inv, norm_inv, norm_norm, norm_norm] at h1
  have hNx : N x ≠ 0 := ((mul_pos hc (norm_pos_iff.mpr hx)).trans_le (hN x).1).ne'
  exact inv_injective (mul_right_cancel₀ hNx h1)

/-- **The convex-transitive case.** A real normed space with a convex-transitive norm and a
nontrivial finite-rank isometry is an inner product space. -/
theorem innerProductSpaceable_of_convexTransitive (hct : IsConvexTransitiveNorm E)
    {T : E ≃ₗᵢ[ℝ] E} (hT : T ≠ 1) (hfin : IsFiniteRankIsometry T) : InnerProductSpaceable E :=
  innerProductSpaceable_of_maximalNorm one_pos (fun x hx => (hct x hx).ge) hct.isMaximalNorm hT hfin

end TruthMines.Results.MazurRotationFiniteRankIsometry
