module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import TruthMines.MazurRotationFiniteRankIsometry.AdjointPairs

/-!
# Transitive norms with a finite-rank isometry

A Banach space whose isometry group acts transitively on the unit sphere and contains a nontrivial
finite-rank perturbation of the identity is a Hilbert space.

Let `e` be a minimal idempotent of the adjoint algebra `𝒜` and `y₀ = e y₀` a unit vector.
Transitivity gives `E = 𝒜 y₀`, and each `x` is `a y₀` for exactly one `a ∈ 𝒜 e`. Then
`a* a = Λ x • e` defines a positive definite quadratic form `Λ` on `E`. Every isometry `S` multiplies
`Λ` by the constant `Λ (S y₀)`; the uniform boundedness principle shows that these constants are
bounded below, and as they form a subgroup of the positive reals they are all `1`. Transitivity then
forces `Λ x = ‖x‖ ^ 2`.
-/

@[expose] public section

open Module

namespace TruthMines.MazurRotationFiniteRankIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of `E` is transitive: the group of surjective linear isometries acts transitively on
the unit sphere. -/
def IsTransitiveNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ x y : E, ‖x‖ = 1 → ‖y‖ = 1 → ∃ S : E ≃ₗᵢ[ℝ] E, S x = y

theorem IsTransitiveNorm.exists_apply_eq (ht : IsTransitiveNorm E) {x y : E} (h : ‖x‖ = ‖y‖) :
    ∃ S : E ≃ₗᵢ[ℝ] E, S x = y := by
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨1, ?_⟩
    rw [norm_zero] at h
    simp [norm_eq_zero.mp h.symm]
  · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hy' : ‖y‖ ≠ 0 := h ▸ hx'
    obtain ⟨S, hS⟩ := ht (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'])
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy'])
    refine ⟨S, ?_⟩
    rw [map_smul, h] at hS
    exact smul_right_injective E (inv_ne_zero hy') hS

omit [NormedSpace ℝ E] in
/-- A norm whose square is a quadratic form satisfies the parallelogram law. -/
theorem innerProductSpaceable_of_quadratic (Λ : E → ℝ) (hΛ : ∀ x, Λ x = ‖x‖ * ‖x‖)
    (hp : ∀ x y, Λ (x + y) + Λ (x - y) = 2 * (Λ x + Λ y)) : InnerProductSpaceable E :=
  ⟨fun x y => by simpa only [hΛ] using hp x y⟩

/-- The finite-dimensional case (Auerbach, Mazur). -/
theorem innerProductSpaceable_of_transitive_of_finiteDimensional [FiniteDimensional ℝ E]
    (ht : IsTransitiveNorm E) : InnerProductSpaceable E := by
  obtain ⟨B, -, hp, hi⟩ := exists_isometryInvariant_form E
  by_cases h : ∃ y : E, y ≠ 0
  · obtain ⟨y, hy⟩ := h
    have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hB : 0 < B y y := hp y hy
    have key : ∀ x, B x x * (‖y‖ * ‖y‖) = B y y * (‖x‖ * ‖x‖) := fun x => by
      obtain ⟨S, hS⟩ := ht.exists_apply_eq (x := (‖x‖ / ‖y‖) • y) (y := x)
        (by rw [norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ hy'])
      have h1 := hi S ((‖x‖ / ‖y‖) • y) ((‖x‖ / ‖y‖) • y)
      rw [hS] at h1
      rw [h1]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp
    refine innerProductSpaceable_of_quadratic (fun x => ‖x‖ * ‖x‖) (fun _ => rfl) fun x z => ?_
    have h1 : B (x + z) (x + z) + B (x - z) (x - z) = 2 * (B x x + B z z) := by
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
      ring
    have h2 := congrArg (· * (‖y‖ * ‖y‖)) h1
    simp only [add_mul, mul_assoc, key] at h2
    have h3 : B y y * (‖x + z‖ * ‖x + z‖ + ‖x - z‖ * ‖x - z‖) =
        B y y * (2 * (‖x‖ * ‖x‖ + ‖z‖ * ‖z‖)) := by linarith
    exact mul_left_cancel₀ hB.ne' h3
  · have h' : ∀ y : E, y = 0 := fun y => by_contra fun hy => h ⟨y, hy⟩
    exact ⟨fun x y => by simp [h' x, h' y]⟩

section Transitive

variable {e : E →L[ℝ] E}

/-- Transitivity moves any `y ≠ 0` in the range of `e` onto any `x` in the kernel of `e` by an
element of the adjoint algebra. -/
theorem exists_pair_apply_ker (he : IsMinimalIdempotent e) (ht : IsTransitiveNorm E) {x y : E}
    (hy : e y = y) (hy0 : y ≠ 0) (hx : e x = 0) :
    ∃ a b, (a, b) ∈ adjointPairs E ∧ a * e = a ∧ e * b = b ∧ a y = x := by
  set z := y + x with hz
  have hez : e z = y := by rw [hz, map_add, hy, hx, add_zero]
  have hz0 : z ≠ 0 := fun h => hy0 (by rw [← hez, h, map_zero])
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  set t := ‖y‖ / ‖z‖ with htdef
  have ht0 : t ≠ 0 := div_ne_zero (norm_ne_zero_iff.mpr hy0) hz'
  obtain ⟨S, hS⟩ := ht.exists_apply_eq (x := y) (y := t • z)
    (by rw [norm_smul, htdef, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ hz'])
  -- `w = S⁻¹ e S` is a self-adjoint idempotent, so `e w e = μ e`
  set w := toOp S⁻¹ * e * toOp S with hw
  have hww : (w, w) ∈ adjointPairs E := by
    simpa only [inv_inv] using adjointPairs_conj S⁻¹ he.selfAdjoint
  have hwi : w * w = w := by
    calc w * w = toOp S⁻¹ * e * (toOp S * toOp S⁻¹) * e * toOp S := by
          simp only [hw, mul_assoc]
      _ = toOp S⁻¹ * (e * e) * toOp S := by rw [toOp_mul_inv, mul_one, mul_assoc (toOp S⁻¹) e e]
      _ = w := by rw [he.idem]
  have hd : (e * w * e, e * w * e) ∈ adjointPairs E := by
    have := adjointPairs_mul (adjointPairs_mul he.selfAdjoint hww) he.selfAdjoint
    rwa [← mul_assoc] at this
  obtain ⟨μ, hμ⟩ := he.scalar _ hd (by
    rw [← mul_assoc, ← mul_assoc, he.idem, mul_assoc (e * w) e e, he.idem])
  have hwy : w y = t • S⁻¹ y := by
    change S⁻¹ (e (S y)) = _
    rw [hS, map_smul, hez, map_smul]
  have h1 : μ • y = t • e (S⁻¹ y) := by
    have h := congrArg (fun a : E →L[ℝ] E => a y) hμ
    change e (w (e y)) = μ • e y at h
    rw [hy, hwy, map_smul] at h
    exact h.symm
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    have h2 : w * e = 0 := by
      refine eq_zero_of_mul_eq_zero (adjointPairs_mul hww he.selfAdjoint) ?_
      calc e * w * (w * e) = e * (w * w) * e := by simp only [mul_assoc]
        _ = 0 := by rw [hwi, hμ, zero_smul]
    have h3 : t • S⁻¹ y = 0 := by
      rw [← hwy, ← hy]
      exact congrArg (fun a : E →L[ℝ] E => a y) h2
    have h4 : S⁻¹ y = 0 := (smul_eq_zero.mp h3).resolve_left ht0
    exact hy0 ((map_eq_zero_iff _ (S⁻¹).injective).mp h4)
  -- `q = S e S⁻¹` satisfies `q y = μ z`
  set q := toOp S * e * toOp S⁻¹ with hq
  have hqq : (q, q) ∈ adjointPairs E := adjointPairs_conj S he.selfAdjoint
  have hqy : q y = μ • z := by
    change S (e (S⁻¹ y)) = _
    have h2 : e (S⁻¹ y) = (t⁻¹ * μ) • y := by rw [mul_smul, h1, inv_smul_smul₀ ht0]
    rw [h2, map_smul, hS, smul_smul, mul_right_comm, inv_mul_cancel₀ ht0, one_mul]
  have ha : (μ⁻¹ • q - e, μ⁻¹ • q - e) ∈ adjointPairs E :=
    Submodule.sub_mem _ (Submodule.smul_mem _ μ⁻¹ hqq) he.selfAdjoint
  refine ⟨(μ⁻¹ • q - e) * e, e * (μ⁻¹ • q - e), adjointPairs_mul ha he.selfAdjoint,
    by rw [mul_assoc, he.idem], by rw [← mul_assoc, he.idem], ?_⟩
  change μ⁻¹ • q (e y) - e (e y) = x
  rw [hy, hqy, inv_smul_smul₀ hμ0, hy, hz, add_sub_cancel_left]

/-- `E = 𝒜 y₀` for every nonzero `y₀` in the range of `e`, provided `e` has a nontrivial kernel. -/
theorem exists_pair_apply (he : IsMinimalIdempotent e) (ht : IsTransitiveNorm E) {x₁ : E}
    (hx₁ : e x₁ = 0) (hx₁0 : x₁ ≠ 0) {y₀ : E} (hy₀ : e y₀ = y₀) (hy₀0 : y₀ ≠ 0) (x : E) :
    ∃ a b, (a, b) ∈ adjointPairs E ∧ a * e = a ∧ e * b = b ∧ a y₀ = x := by
  have hee : ∀ v, e (e v) = e v := fun v => congrArg (fun a : E →L[ℝ] E => a v) he.idem
  obtain ⟨a₂, b₂, h₂, ha₂, hb₂, hx₂⟩ := exists_pair_apply_ker he ht hy₀ hy₀0 (x := x - e x)
    (by rw [map_sub, hee, sub_self])
  suffices ∃ a b, (a, b) ∈ adjointPairs E ∧ a * e = a ∧ e * b = b ∧ a y₀ = e x by
    obtain ⟨a, b, h, ha, hb, hx⟩ := this
    refine ⟨a + a₂, b + b₂, Submodule.add_mem _ h h₂, by rw [add_mul, ha, ha₂],
      by rw [mul_add, hb, hb₂], ?_⟩
    change a y₀ + a₂ y₀ = x
    rw [hx, hx₂, add_sub_cancel]
  rcases eq_or_ne (e x) 0 with h0 | h0
  · exact ⟨0, 0, Submodule.zero_mem _, zero_mul _, mul_zero _, by rw [h0]; rfl⟩
  · obtain ⟨b₁, b₁', h₁, hb₁, hb₁', hbx⟩ := exists_pair_apply_ker he ht (hee x) h0 hx₁
    obtain ⟨a₁, a₁', h₃, ha₁, ha₁', hax⟩ := exists_pair_apply_ker he ht hy₀ hy₀0 hx₁
    obtain ⟨r, hr⟩ := he.scalar (b₁' * b₁) (adjointPairs_mul (adjointPairs_swap h₁) h₁)
      (by rw [← mul_assoc, hb₁', mul_assoc, hb₁])
    have hr0 : r ≠ 0 := by
      rintro rfl
      have h4 : b₁ = 0 := eq_zero_of_mul_eq_zero h₁ (by rw [hr, zero_smul])
      exact hx₁0 (by rw [← hbx, h4]; rfl)
    refine ⟨r⁻¹ • (b₁' * a₁), r⁻¹ • (a₁' * b₁),
      Submodule.smul_mem _ r⁻¹ (adjointPairs_mul (adjointPairs_swap h₁) h₃),
      by rw [smul_mul_assoc, mul_assoc, ha₁], by rw [mul_smul_comm, ← mul_assoc, ha₁'], ?_⟩
    change r⁻¹ • b₁' (a₁ y₀) = e x
    have h5 : b₁' (b₁ (e x)) = r • e (e x) := congrArg (fun a : E →L[ℝ] E => a (e x)) hr
    rw [hax, ← hbx, h5, hee, inv_smul_smul₀ hr0]

/-- An element of `𝒜 e` is determined by its value at `y₀`. -/
theorem eq_zero_of_apply_eq_zero (he : IsMinimalIdempotent e) {y₀ : E} (hy₀ : e y₀ = y₀)
    (hy₀0 : y₀ ≠ 0) {a b : E →L[ℝ] E} (h : (a, b) ∈ adjointPairs E) (ha : a * e = a)
    (hb : e * b = b) (h0 : a y₀ = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨r, hr⟩ := he.scalar (b * a) (adjointPairs_mul (adjointPairs_swap h) h)
    (by rw [← mul_assoc, hb, mul_assoc, ha])
  have h1 : b (a y₀) = r • e y₀ := congrArg (fun a : E →L[ℝ] E => a y₀) hr
  rw [h0, map_zero, hy₀] at h1
  have hr0 : r = 0 := (smul_eq_zero.mp h1.symm).resolve_right hy₀0
  have ha0 : a = 0 := eq_zero_of_mul_eq_zero h (by rw [hr, hr0, zero_smul])
  subst ha0
  exact ⟨rfl, eq_zero_of_zero_left h⟩

/-- The pairs `(a, a*)` with `a ∈ 𝒜 e`. -/
def columnPairs (e : E →L[ℝ] E) : Submodule ℝ ((E →L[ℝ] E) × (E →L[ℝ] E)) where
  carrier := {p | p ∈ adjointPairs E ∧ p.1 * e = p.1 ∧ e * p.2 = p.2}
  add_mem' := fun {p q} hp hq => ⟨Submodule.add_mem _ hp.1 hq.1,
    by rw [Prod.fst_add, add_mul, hp.2.1, hq.2.1], by rw [Prod.snd_add, mul_add, hp.2.2, hq.2.2]⟩
  zero_mem' := ⟨Submodule.zero_mem _, zero_mul _, mul_zero _⟩
  smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1,
    by rw [Prod.smul_fst, smul_mul_assoc, hp.2.1], by rw [Prod.smul_snd, mul_smul_comm, hp.2.2]⟩

/-- The inverse of `a ↦ a y₀` on `𝒜 e`, together with the adjoint. -/
theorem exists_section (he : IsMinimalIdempotent e) (ht : IsTransitiveNorm E) {x₁ : E}
    (hx₁ : e x₁ = 0) (hx₁0 : x₁ ≠ 0) {y₀ : E} (hy₀ : e y₀ = y₀) (hy₀0 : y₀ ≠ 0) :
    ∃ A A' : E →ₗ[ℝ] (E →L[ℝ] E), (∀ x, (A x, A' x) ∈ adjointPairs E ∧ A x * e = A x ∧
        e * A' x = A' x ∧ A x y₀ = x) ∧
      ∀ a b, (a, b) ∈ adjointPairs E → a * e = a → e * b = b → A (a y₀) = a ∧ A' (a y₀) = b := by
  let ev : columnPairs e →ₗ[ℝ] E :=
    { toFun := fun p => p.1.1 y₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, h, ha, hb⟩ h0
    obtain ⟨rfl, rfl⟩ := eq_zero_of_apply_eq_zero he hy₀ hy₀0 h ha hb h0
    rfl
  have hsurj : Function.Surjective ev := fun x => by
    obtain ⟨a, b, h, ha, hb, hx⟩ := exists_pair_apply he ht hx₁ hx₁0 hy₀ hy₀0 x
    exact ⟨⟨(a, b), h, ha, hb⟩, hx⟩
  let φ := LinearEquiv.ofBijective ev ⟨hinj, hsurj⟩
  refine ⟨LinearMap.fst ℝ _ _ ∘ₗ (columnPairs e).subtype ∘ₗ φ.symm.toLinearMap,
    LinearMap.snd ℝ _ _ ∘ₗ (columnPairs e).subtype ∘ₗ φ.symm.toLinearMap, fun x => ?_,
    fun a b h ha hb => ?_⟩
  · exact ⟨(φ.symm x).2.1, (φ.symm x).2.2.1, (φ.symm x).2.2.2, φ.apply_symm_apply x⟩
  · have h1 : φ.symm (a y₀) = ⟨(a, b), h, ha, hb⟩ := φ.symm_apply_eq.mpr rfl
    constructor
    · change ((φ.symm (a y₀)).1).1 = a
      rw [h1]
    · change ((φ.symm (a y₀)).1).2 = b
      rw [h1]

/-- **The transitive case.** A Banach space with a transitive norm and a nontrivial finite-rank
isometry is a Hilbert space. -/
theorem innerProductSpaceable_of_transitive [CompleteSpace E] (ht : IsTransitiveNorm E)
    {T : E ≃ₗᵢ[ℝ] E} (hT : T ≠ 1) (hfin : IsFiniteRankIsometry T) : InnerProductSpaceable E := by
  obtain ⟨e, he⟩ := exists_minimalIdempotent hT hfin
  have hee : ∀ v, e (e v) = e v := fun v => congrArg (fun a : E →L[ℝ] E => a v) he.idem
  have hfd := finiteDimensional_range he.selfAdjoint
  by_cases hker : ∀ x, e x = 0 → x = 0
  · -- `e = 1`, so `E` is finite-dimensional
    have he1 : ∀ x, e x = x := fun x =>
      (sub_eq_zero.mp (hker _ (by rw [map_sub, hee, sub_self]))).symm
    have : FiniteDimensional ℝ E := Module.Finite.of_surjective
      (LinearMap.range (e : E →ₗ[ℝ] E)).subtype fun x => ⟨⟨x, x, he1 x⟩, rfl⟩
    exact innerProductSpaceable_of_transitive_of_finiteDimensional ht
  push Not at hker
  obtain ⟨x₁, hx₁, hx₁0⟩ := hker
  -- a unit vector in the range of `e`
  obtain ⟨y₀, hy₀, hy₀1⟩ : ∃ y₀, e y₀ = y₀ ∧ ‖y₀‖ = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, e v ≠ 0 := by
      by_contra h
      push Not at h
      exact he.ne_zero (ContinuousLinearMap.ext h)
    refine ⟨‖e v‖⁻¹ • e v, by rw [map_smul, hee], ?_⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hy₀0 : y₀ ≠ 0 := fun h => by simp [h] at hy₀1
  obtain ⟨A, A', hA, huniq⟩ := exists_section he ht hx₁ hx₁0 hy₀ hy₀0
  obtain ⟨f, -, hf⟩ := exists_dual_vector ℝ y₀ (norm_ne_zero_iff.mpr hy₀0)
  replace hf : f y₀ = 1 := by rw [hf, hy₀1]; rfl
  -- the quadratic form
  let Λ : E → ℝ := fun x => f (A' x x)
  have hΛ : ∀ x, A' x x = Λ x • y₀ := fun x => by
    obtain ⟨h, ha, hb, hx⟩ := hA x
    obtain ⟨r, hr⟩ := he.scalar (A' x * A x) (adjointPairs_mul (adjointPairs_swap h) h)
      (by rw [← mul_assoc, hb, mul_assoc, ha])
    have h1 : A' x (A x y₀) = r • e y₀ := congrArg (fun a : E →L[ℝ] E => a y₀) hr
    rw [hx, hy₀] at h1
    change A' x x = f (A' x x) • y₀
    rw [h1, map_smul, hf, smul_eq_mul, mul_one]
  have hAy₀ : A' y₀ = e := by
    have := (huniq e e he.selfAdjoint he.idem he.idem).2
    rwa [hy₀] at this
  have hΛy₀ : Λ y₀ = 1 := by
    change f (A' y₀ y₀) = 1
    rw [hAy₀, hy₀, hf]
  have hΛnn : ∀ x, 0 ≤ Λ x ∧ (Λ x = 0 → x = 0) := fun x => by
    obtain ⟨h, -, -, hx⟩ := hA x
    have h1 := nonneg_of_apply_apply h hy₀0 (r := Λ x) (by rw [hx, hΛ])
    rwa [hx] at h1
  have hΛp : ∀ x y, Λ (x + y) + Λ (x - y) = 2 * (Λ x + Λ y) := fun x y => by
    simp only [Λ, map_add, map_sub, add_apply, sub_apply]
    ring
  have hΛs : ∀ (r : ℝ) x, Λ (r • x) = r * r * Λ x := fun r x => by
    simp only [Λ, map_smul, smul_apply, smul_eq_mul]
    ring
  -- every isometry multiplies `Λ` by a constant
  have hΛS : ∀ (S : E ≃ₗᵢ[ℝ] E) x, Λ (S x) = Λ (S y₀) * Λ x := fun S x => by
    obtain ⟨h, ha, hb, hx⟩ := hA x
    obtain ⟨h', ha', hb', hx'⟩ := hA (S y₀)
    have h1 := (huniq _ _ (adjointPairs_mul (adjointPairs_conj S h) h')
      (by rw [mul_assoc, ha']) (by rw [← mul_assoc, hb'])).2
    have h2 : (toOp S * A x * toOp S⁻¹ * A (S y₀)) y₀ = S x := by
      change S (A x (S⁻¹ (A (S y₀) y₀))) = S x
      rw [hx']
      simp [hx]
    rw [h2] at h1
    have h3 : A' (S x) (S x) = (Λ x * Λ (S y₀)) • y₀ := by
      rw [h1]
      change A' (S y₀) (S (A' x (S⁻¹ (S x)))) = _
      have h4 : S⁻¹ (S x) = x := by simp
      rw [h4, hΛ, map_smul, map_smul, hΛ, smul_smul]
    change f (A' (S x) (S x)) = _
    rw [h3, map_smul, hf, smul_eq_mul, mul_one, mul_comm]
  -- the functional `φ = Λ (y₀, ·)`
  let φ : E →ₗ[ℝ] ℝ :=
    { toFun := fun x => (f (e x) + f (A' x y₀)) / 2
      map_add' := fun x y => by simp; ring
      map_smul' := fun r x => by simp; ring }
  have hφ : ∀ x, φ x = (f (e x) + f (A' x y₀)) / 2 := fun _ => rfl
  have hφy₀ : φ y₀ = 1 := by rw [hφ, hAy₀, hy₀, hf]; norm_num
  have hφΛ : ∀ x, φ x ^ 2 ≤ Λ x := fun x => by
    have h1 := (hΛnn (x - φ x • y₀)).1
    have h2 : Λ (x - φ x • y₀) = Λ x - φ x * (f (e x) + f (A' x y₀)) + φ x * φ x := by
      simp only [Λ, map_sub, map_smul, sub_apply,
        smul_apply, smul_eq_mul, hAy₀, hy₀, hf]
      ring
    have h3 : f (e x) + f (A' x y₀) = 2 * φ x := by rw [hφ]; ring
    rw [h2, h3] at h1
    nlinarith
  have hφe : ∀ x, φ x = φ (e x) := fun x => by
    have hw : e (x - e x) = 0 := by rw [map_sub, hee, sub_self]
    obtain ⟨h, ha, hb, hx⟩ := hA (x - e x)
    have h1 := (eq_zero_of_apply_eq_zero he hy₀ hy₀0
      (adjointPairs_mul he.selfAdjoint h) (by rw [mul_assoc, ha])
      (by rw [← mul_assoc, hb]) (by change e (A (x - e x) y₀) = 0; rw [hx, hw])).2
    have h2 : A' (x - e x) y₀ = 0 := by
      have := congrArg (fun a : E →L[ℝ] E => a y₀) h1
      change A' (x - e x) (e y₀) = 0 at this
      rwa [hy₀] at this
    have h3 : φ (x - e x) = 0 := by rw [hφ, hw, h2]; simp
    rwa [map_sub, sub_eq_zero] at h3
  have hφc : Continuous φ := by
    let V := LinearMap.range (e : E →ₗ[ℝ] E)
    have h1 : Continuous (φ.domRestrict V) := LinearMap.continuous_of_finiteDimensional _
    have h2 : Continuous fun x : E => (⟨e x, x, rfl⟩ : V) := e.continuous.subtype_mk _
    exact (h1.comp h2).congr fun x => (hφe x).symm
  let Φ : E →L[ℝ] ℝ := ⟨φ, hφc⟩
  -- uniform boundedness: the multipliers are bounded below
  have hcpos : ∀ S : E ≃ₗᵢ[ℝ] E, 0 < Λ (S y₀) := fun S =>
    lt_of_le_of_ne (hΛnn _).1 fun h =>
      hy₀0 ((map_eq_zero_iff _ S.injective).mp ((hΛnn _).2 h.symm))
  obtain ⟨C, hC⟩ := banach_steinhaus
    (g := fun S : E ≃ₗᵢ[ℝ] E => (√(Λ (S y₀)))⁻¹ • Φ.comp (S : E →L[ℝ] E)) (fun x => by
      refine ⟨√(Λ x), fun S => ?_⟩
      change ‖(√(Λ (S y₀)))⁻¹ * φ (S x)‖ ≤ _
      have h1 : |φ (S x)| ≤ √(Λ (S y₀)) * √(Λ x) := by
        rw [← Real.sqrt_mul (hcpos S).le, ← hΛS]
        exact Real.abs_le_sqrt (hφΛ _)
      rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rwa [inv_mul_le_iff₀ (Real.sqrt_pos.mpr (hcpos S))])
  have hlow : ∀ S : E ≃ₗᵢ[ℝ] E, 1 ≤ C ^ 2 * Λ (S y₀) := fun S => by
    have h1 : ‖(√(Λ (S y₀)))⁻¹ * φ (S (S⁻¹ y₀))‖ ≤ C * ‖S⁻¹ y₀‖ :=
      ContinuousLinearMap.le_of_opNorm_le _ (hC S) (S⁻¹ y₀)
    have h2 : S (S⁻¹ y₀) = y₀ := by simp
    have hs := Real.sqrt_pos.mpr (hcpos S)
    rw [h2, hφy₀, mul_one, LinearIsometryEquiv.norm_map, hy₀1, mul_one, norm_inv,
      Real.norm_eq_abs, abs_of_pos hs, inv_le_iff_one_le_mul₀ hs] at h1
    calc (1 : ℝ) ≤ (C * √(Λ (S y₀))) ^ 2 := one_le_pow₀ h1
      _ = C ^ 2 * Λ (S y₀) := by rw [mul_pow, Real.sq_sqrt (hcpos S).le]
  -- the multipliers form a group, so they are all `1`
  have hge : ∀ S : E ≃ₗᵢ[ℝ] E, 1 ≤ Λ (S y₀) := fun S => by
    by_contra h
    push Not at h
    have hpow : ∀ n : ℕ, Λ ((S ^ n) y₀) = Λ (S y₀) ^ n := fun n => by
      induction n with
      | zero => simpa using hΛy₀
      | succ n ih =>
        rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, hΛS, ih, pow_succ']
    have hC2 : 0 < C ^ 2 := by
      have := hlow S
      by_contra h0
      have h3 : C ^ 2 * Λ (S y₀) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h0) (hcpos S).le
      linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hC2) h
    have h4 := hlow (S ^ n)
    rw [hpow] at h4
    have h5 : C ^ 2 * Λ (S y₀) ^ n < C ^ 2 * (C ^ 2)⁻¹ := mul_lt_mul_of_pos_left hn hC2
    rw [mul_inv_cancel₀ hC2.ne'] at h5
    linarith
  have hone : ∀ S : E ≃ₗᵢ[ℝ] E, Λ (S y₀) = 1 := fun S => by
    have h1 : Λ (S⁻¹ y₀) * Λ (S y₀) = 1 := by
      rw [← hΛS]
      simpa using hΛy₀
    nlinarith [hge S, hge S⁻¹]
  -- transitivity: `Λ` is the square of the norm
  refine innerProductSpaceable_of_quadratic Λ (fun x => ?_) hΛp
  obtain ⟨S, hS⟩ := ht.exists_apply_eq (x := ‖x‖ • y₀) (y := x)
    (by rw [norm_smul, norm_norm, hy₀1, mul_one])
  rw [← hS, hΛS, hone, one_mul, hΛs, hΛy₀, mul_one, hS]

end Transitive

end TruthMines.MazurRotationFiniteRankIsometry
