module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import TruthMines.MazurRotationFiniteRankIsometry.CornerForm

/-!
# Convex-transitive norms with a finite-rank isometry

A normed space whose norm is convex-transitive and which has a nontrivial finite-rank isometry is an
inner product space. Neither completeness nor separability is needed.

Let `e` be a minimal idempotent and `β` a corner form for `e`. The pairs
`(S (e y), z ↦ β y (S⁻¹ z))`, for isometries `S` and vectors `y`, span a space `formPairs β` of pairs
`(x, φ)` of vectors and continuous functionals. This is the graph of a symmetric form on the span `V`
of the translates `S (range e)`:

* it is symmetric (`formPairs_symm`), invariant under all isometries (`formPairs_isometry`), and
  therefore compatible with adjoint pairs (`formPairs_adjoint`);
* it is positive (`formPairs_nonneg`): every `x ∈ V` is fixed by a self-adjoint idempotent `p` of the
  adjoint algebra, built one translate of `e` at a time, along which the form is positive.

Convex transitivity turns the Cauchy–Schwarz inequality into `φ x = κ ‖x‖ ^ 2` on `V`, and `V` is
dense.
-/

@[expose] public section

open Module Metric

namespace TruthMines.MazurRotationFiniteRankIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of `E` is convex-transitive: the closed convex hull of the orbit of every unit vector
under the group of surjective linear isometries is the closed unit ball. -/
def IsConvexTransitiveNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ x : E, ‖x‖ = 1 →
    closure (convexHull ℝ {z | ∃ S : E ≃ₗᵢ[ℝ] E, S x = z}) = closedBall (0 : E) 1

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

/-- In a convex-transitive space, a bound for a functional on one orbit is a bound on `E`. -/
theorem IsConvexTransitiveNorm.norm_mul_abs_le (hct : IsConvexTransitiveNorm E) {x : E}
    (hx : x ≠ 0) {ψ : E →L[ℝ] ℝ} {D : ℝ} (h : ∀ S : E ≃ₗᵢ[ℝ] E, |ψ (S x)| ≤ D) (z : E) :
    ‖x‖ * |ψ z| ≤ D * ‖z‖ := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : closedBall (0 : E) 1 ⊆ ψ ⁻¹' Set.Icc (-(‖x‖⁻¹ * D)) (‖x‖⁻¹ * D) := by
    rw [← hct (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne'])]
    refine closure_minimal (convexHull_min ?_ ?_) (isClosed_Icc.preimage ψ.continuous)
    · rintro _ ⟨S, rfl⟩
      rw [Set.mem_preimage, Set.mem_Icc, ← abs_le, map_smul, map_smul, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hx')]
      exact mul_le_mul_of_nonneg_left (h S) (inv_nonneg.mpr hx'.le)
    · exact (convex_Icc _ _).linear_preimage (ψ : E →ₗ[ℝ] ℝ)
  have h2 := h1 (show ‖z‖⁻¹ • z ∈ closedBall (0 : E) 1 by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz'.ne'])
  rw [Set.mem_preimage, Set.mem_Icc, ← abs_le, map_smul, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hz'), inv_mul_le_iff₀ hz', ← mul_assoc, mul_comm ‖z‖, mul_assoc,
    le_inv_mul_iff₀ hx'] at h2
  linarith

/-- In a convex-transitive space the form is proportional to the square of the norm. -/
theorem formPairs_mul_norm_sq_le (hct : IsConvexTransitiveNorm E) (he : IsMinimalIdempotent e)
    (hβ : IsCornerForm e β) {x z : E} {φ ψ : E →L[ℝ] ℝ} (h : (x, φ) ∈ formPairs e β)
    (h' : (z, ψ) ∈ formPairs e β) (hx : x ≠ 0) : ψ z * ‖x‖ ^ 2 ≤ φ x * ‖z‖ ^ 2 := by
  have hφ := formPairs_nonneg he hβ h
  have hψ := formPairs_nonneg he hβ h'
  have h1 := hct.norm_mul_abs_le hx (ψ := ψ) (D := √(ψ z * φ x)) (fun S => by
    refine Real.abs_le_sqrt ?_
    have h2 := formPairs_sq_le he hβ h' (formPairs_isometry S h)
    have h3 : (φ.comp (toOp S⁻¹)) (S x) = φ x := by
      change φ (S⁻¹ (S x)) = φ x
      simp
    rwa [h3] at h2) z
  rw [abs_of_nonneg hψ] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hψ hφ)] at h2
  rcases hψ.eq_or_lt with h3 | h3
  · rw [← h3, zero_mul]
    positivity
  · refine le_of_mul_le_mul_left ?_ h3
    linarith

/-- **The real case.** A real normed space with a convex-transitive norm and a nontrivial
finite-rank isometry is an inner product space. -/
theorem innerProductSpaceable_of_convexTransitive (hct : IsConvexTransitiveNorm E)
    {T : E ≃ₗᵢ[ℝ] E} (hT : T ≠ 1) (hfin : IsFiniteRankIsometry T) : InnerProductSpaceable E := by
  obtain ⟨e, he⟩ := exists_minimalIdempotent hT hfin
  obtain ⟨β, hβ⟩ := he.exists_isCornerForm
  obtain ⟨y₀, hy₀, hy₀0⟩ := he.exists_fixed
  have hmem : ∀ (S : E ≃ₗᵢ[ℝ] E) (r : ℝ),
      (S (r • y₀), (β (r • y₀)).comp (toOp S⁻¹)) ∈ formPairs e β := fun S r => by
    have h := mem_formPairs (e := e) (β := β) S (r • y₀)
    rwa [map_smul e, hy₀] at h
  -- the vectors carrying the form are dense
  have hdense : DenseRange fun p : formPairs e β => p.1.1 := by
    let V : Submodule ℝ E := (formPairs e β).map (LinearMap.fst ℝ E (E →L[ℝ] ℝ))
    have hV : (Set.range fun p : formPairs e β => p.1.1) = V := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩; exact ⟨p.1, p.2, rfl⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩
    have h1 : closedBall (0 : E) 1 ⊆ V.topologicalClosure := by
      rw [← hct (‖y₀‖⁻¹ • y₀)
        (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀0)])]
      refine closure_mono (convexHull_min ?_ V.convex)
      rintro _ ⟨S, rfl⟩
      exact ⟨_, hmem S _, rfl⟩
    rw [DenseRange, hV]
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · exact V.topologicalClosure.zero_mem
    · have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have h2 := V.topologicalClosure.smul_mem ‖z‖ (h1 (show ‖z‖⁻¹ • z ∈ closedBall (0 : E) 1 by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz']))
      rwa [smul_inv_smul₀ hz'] at h2
  -- the form is `κ ‖x‖ ^ 2`
  have hbase : (y₀, β y₀) ∈ formPairs e β := by
    have h := hmem 1 1
    rw [one_smul, inv_one, map_one] at h
    exact h
  set κ := β y₀ y₀ with hκ
  have hκ0 : 0 < κ := hβ.pos y₀ (by rwa [hy₀])
  have hform : ∀ p : formPairs e β, p.1.2 p.1.1 * ‖y₀‖ ^ 2 = κ * ‖p.1.1‖ ^ 2 := fun p => by
    refine le_antisymm (formPairs_mul_norm_sq_le hct he hβ hbase p.2 hy₀0) ?_
    rcases eq_or_ne p.1.1 0 with h0 | h0
    · rw [h0]; simp
    · exact formPairs_mul_norm_sq_le hct he hβ p.2 hbase h0
  refine ⟨isClosed_property2 hdense ?_ fun p q => ?_⟩
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · have h1 := hform (p + q)
    have h2 := hform (p - q)
    have h3 := hform p
    have h4 := hform q
    simp only [Submodule.coe_add, Submodule.coe_sub, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, add_apply, sub_apply, map_add, map_sub] at h1 h2
    refine mul_left_cancel₀ hκ0.ne' ?_
    linear_combination -h1 - h2 + 2 * h3 + 2 * h4

end TruthMines.MazurRotationFiniteRankIsometry
