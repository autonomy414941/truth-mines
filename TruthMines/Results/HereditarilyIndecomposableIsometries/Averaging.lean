module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.PID
public import TruthMines.Results.MazurRotationFiniteRankIsometry.InvariantForm

/-!
# Averaging over isometries in finite dimensions

* `exists_fixed_mem_closure_convexHull`: the closed convex hull of a bounded subset of a
  finite-dimensional normed space contains a point fixed by every isometry preserving the subset.
* `exists_euclidean_model`: Auerbach's theorem in the form of a linear isomorphism onto Euclidean
  space that turns isometries into orthogonal maps.
* `exists_finrank_le_two_mul_finrank_range`: a semigroup of isometries without nonzero fixed vectors
  contains an isometry `g` such that the rank of `g - 1` is at least half the dimension.
-/

@[expose] public section

open Module Set TruthMines.Results.MazurRotationFiniteRankIsometry

namespace TruthMines.Results.HereditarilyIndecomposableIsometries

/-- A positive definite symmetric bilinear form on a finite-dimensional space is the square of the
Euclidean norm in suitable coordinates. -/
theorem exists_euclidean_coordinates {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ φ : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)), ∀ x, ‖φ x‖ ^ 2 = B x x := by
  let c : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => by simp [hs x y]
      re_inner_nonneg := fun x => by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · simpa using (hp x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by
        by_contra h
        exact (hp x h).ne' hx }
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℝ V
  refine ⟨b.repr.toLinearEquiv, fun x => ?_⟩
  change ‖b.repr x‖ ^ 2 = B x x
  rw [b.repr.norm_map]
  exact (real_inner_self_eq_norm_sq x).symm

/-- Auerbach's theorem as a Euclidean model: a linear isomorphism of a finite-dimensional normed
space onto Euclidean space, with constants depending only on the dimension, that turns every linear
isometry into an orthogonal map. -/
theorem exists_euclidean_model (M : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] : ∃ φ : M ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ M)),
      (∀ x, auerbachConst (finrank ℝ M) * ‖x‖ ^ 2 ≤ ‖φ x‖ ^ 2 ∧ ‖φ x‖ ^ 2 ≤ ‖x‖ ^ 2) ∧
      ∀ (g : M ≃ₗᵢ[ℝ] M) (x : M), ‖φ (g x)‖ = ‖φ x‖ := by
  obtain ⟨B, hs, hB, hi⟩ := exists_isometryInvariant_form M
  obtain ⟨φ, hφ⟩ := exists_euclidean_coordinates B hs fun x hx => lt_of_lt_of_le
    (mul_pos (auerbachConst_pos _) (pow_pos (norm_pos_iff.mpr hx) 2)) (hB x).1
  refine ⟨φ, fun x => by rw [hφ]; exact hB x, fun g x => ?_⟩
  have h1 : ‖φ (g x)‖ ^ 2 = ‖φ x‖ ^ 2 := by rw [hφ, hφ, hi]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1

/-- The closed convex hull of a bounded nonempty subset `O` of a finite-dimensional normed space
contains a point that is fixed by all isometries mapping `O` into itself. -/
theorem exists_fixed_mem_closure_convexHull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (O : Set V) (hne : O.Nonempty) (hb : Bornology.IsBounded O) :
    ∃ Z ∈ closure (convexHull ℝ O), ∀ g : V ≃ₗᵢ[ℝ] V, (∀ z ∈ O, g z ∈ O) → g Z = Z := by
  obtain ⟨φ, -, hφ⟩ := exists_euclidean_model V
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  let K : Set V := closure (convexHull ℝ O)
  have hK : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure ((isBounded_convexHull.mpr hb).closure)
  have hKc : Convex ℝ K := (convex_convexHull ℝ O).closure
  have hcont : Continuous fun z : V => ‖φ z‖ :=
    (φ.toLinearMap.continuous_of_finiteDimensional).norm
  obtain ⟨Z, hZ, hmin⟩ := hK.exists_isMinOn ((hne.convexHull).closure) hcont.continuousOn
  refine ⟨Z, hZ, fun g hg => ?_⟩
  have hgK : ∀ z ∈ K, g z ∈ K := by
    intro z hz
    have h1 : g '' convexHull ℝ O ⊆ convexHull ℝ O := by
      have h2 : g '' convexHull ℝ O = convexHull ℝ (g '' O) :=
        LinearMap.image_convexHull (g.toLinearEquiv : V →ₗ[ℝ] V) O
      rw [h2]
      exact convexHull_mono (image_subset_iff.mpr hg)
    exact closure_mono h1 (image_closure_subset_closure_image g.continuous (mem_image_of_mem g hz))
  have h2 : (1 / 2 : ℝ) • Z + (1 / 2 : ℝ) • g Z ∈ K :=
    hKc hZ (hgK Z hZ) (by norm_num) (by norm_num) (by norm_num)
  have h3 : ‖φ Z‖ ≤ ‖φ ((1 / 2 : ℝ) • Z + (1 / 2 : ℝ) • g Z)‖ := hmin h2
  rw [← smul_add, map_smul, map_add, norm_smul, Real.norm_of_nonneg (by norm_num)] at h3
  have h4 := parallelogram_law_with_norm ℝ (φ Z) (φ (g Z))
  rw [hφ g Z] at h4
  have h5 : ‖φ Z - φ (g Z)‖ = 0 := by
    have h6 : 2 * ‖φ Z‖ ≤ ‖φ Z + φ (g Z)‖ := by linarith
    have h7 := norm_nonneg (φ Z)
    have h8 := norm_nonneg (φ Z - φ (g Z))
    nlinarith [mul_self_le_mul_self (by linarith) h6]
  have h6 : φ Z = φ (g Z) := sub_eq_zero.mp (norm_eq_zero.mp h5)
  exact (φ.injective h6).symm

/-- The trace of an operator is at most the rank times a bound for the operator, measured in a
Euclidean model. -/
theorem trace_le_mul_finrank_range {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {C : ℝ} (hA : ∀ x, ‖A x‖ ≤ C * ‖x‖) :
    LinearMap.trace ℝ _ A ≤ C * finrank ℝ A.range := by
  have h1 := LinearMap.trace_restrict_eq_of_forall_mem A.range A fun x => ⟨x, rfl⟩
  rw [← h1]
  let b := stdOrthonormalBasis ℝ A.range
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc ∑ i, inner ℝ (b i) ((A.restrict fun x _ => ⟨x, rfl⟩ : A.range →ₗ[ℝ] A.range) (b i)) ≤
        ∑ _i : Fin (finrank ℝ A.range), C := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (real_inner_le_norm _ _).trans ?_
        have h2 : ‖b i‖ = 1 := b.orthonormal.1 i
        rw [h2, one_mul]
        have h3 := hA (b i : EuclideanSpace ℝ (Fin n))
        have h4 : ‖(b i : EuclideanSpace ℝ (Fin n))‖ = 1 := h2
        rw [h4, mul_one] at h3
        exact h3
    _ = C * finrank ℝ A.range := by simp [mul_comm]

/-- Left multiplication by an isometry is an isometry of the space of operators. -/
noncomputable def leftMulIsometry {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (h : M ≃ₗᵢ[ℝ] M) : (M →L[ℝ] M) ≃ₗᵢ[ℝ] (M →L[ℝ] M) where
  toFun A := (h : M →L[ℝ] M).comp A
  invFun A := (h.symm : M →L[ℝ] M).comp A
  map_add' A A' := by ext; simp
  map_smul' c A := by ext; simp
  left_inv A := by ext; simp
  right_inv A := by ext; simp
  norm_map' A := by
    change ‖(h.toLinearIsometry.toContinuousLinearMap).comp A‖ = ‖A‖
    exact LinearIsometry.norm_toContinuousLinearMap_comp h.toLinearIsometry

/-- A nonempty family of isometries of a finite-dimensional space that is closed under
multiplication and has no common nonzero fixed vector contains an isometry `g` such that the rank of
`g - 1` is at least half the dimension of the space. -/
theorem exists_finrank_le_two_mul_finrank_range {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] (𝒢 : Set (M ≃ₗᵢ[ℝ] M)) (hne : 𝒢.Nonempty)
    (hmul : ∀ g ∈ 𝒢, ∀ h ∈ 𝒢, g * h ∈ 𝒢) (hfix : ∀ x : M, (∀ g ∈ 𝒢, g x = x) → x = 0) :
    ∃ g ∈ 𝒢, finrank ℝ M ≤ 2 * finrank ℝ ((g.toLinearEquiv : M →ₗ[ℝ] M) - LinearMap.id).range := by
  let O : Set (M →L[ℝ] M) := {A | ∃ g ∈ 𝒢, A = (g : M →L[ℝ] M)}
  have hOb : Bornology.IsBounded O := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨g, -, rfl⟩
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  obtain ⟨g₀, hg₀⟩ := hne
  obtain ⟨Z, hZ, hZfix⟩ := exists_fixed_mem_closure_convexHull O ⟨_, g₀, hg₀, rfl⟩ hOb
  have hZ0 : Z = 0 := by
    ext x
    refine hfix _ fun h hh => ?_
    have h1 : leftMulIsometry h Z = Z := hZfix _ (by
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨h * g, hmul h hh g hg, by ext; rfl⟩)
    exact congrArg (fun A : M →L[ℝ] M => A x) h1
  -- the trace is a continuous linear functional vanishing at `Z = 0`
  let τ : (M →L[ℝ] M) →ₗ[ℝ] ℝ := (LinearMap.trace ℝ M).comp (ContinuousLinearMap.coeLM ℝ)
  have hτ : Continuous τ := τ.continuous_of_finiteDimensional
  obtain ⟨g, hg, hgτ⟩ : ∃ g ∈ 𝒢, τ (g : M →L[ℝ] M) < 1 / 2 := by
    by_contra hcon
    push Not at hcon
    have h1 : closure (convexHull ℝ O) ⊆ {A | 1 / 2 ≤ τ A} := by
      refine closure_minimal (convexHull_min ?_ ?_) (isClosed_le continuous_const hτ)
      · rintro _ ⟨g, hg, rfl⟩; exact hcon g hg
      · exact convex_halfSpace_ge τ.isLinear _
    have h2 : (1 / 2 : ℝ) ≤ τ Z := h1 hZ
    rw [hZ0, map_zero] at h2
    norm_num at h2
  refine ⟨g, hg, ?_⟩
  obtain ⟨φ, -, hφ⟩ := exists_euclidean_model M
  let D : M →ₗ[ℝ] M := LinearMap.id - (g.toLinearEquiv : M →ₗ[ℝ] M)
  have h1 : LinearMap.trace ℝ M D = finrank ℝ M - τ (g : M →L[ℝ] M) := by
    rw [map_sub, LinearMap.trace_id]; rfl
  have h2 : ∀ x, ‖φ.conj D x‖ ≤ 2 * ‖x‖ := by
    intro x
    obtain ⟨y, rfl⟩ := φ.surjective x
    have h3 : φ.conj D (φ y) = φ y - φ (g y) := by
      simp [LinearEquiv.conj_apply, D]
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    rw [hφ]; linarith
  have h3 := trace_le_mul_finrank_range (φ.conj D) h2
  rw [LinearMap.trace_conj', h1] at h3
  have h4 : finrank ℝ (φ.conj D).range = finrank ℝ
      ((g.toLinearEquiv : M →ₗ[ℝ] M) - LinearMap.id).range := by
    have h5 : (φ.conj D).range = D.range.map (φ : M →ₗ[ℝ] _) := by
      rw [LinearEquiv.conj_apply, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
        LinearMap.range_comp]
    have h6 : D.range = ((g.toLinearEquiv : M →ₗ[ℝ] M) - LinearMap.id).range := by
      rw [← LinearMap.range_neg, neg_sub]
    rw [h5, LinearEquiv.finrank_map_eq, h6]
  rw [h4] at h3
  have h5 : (finrank ℝ M : ℝ) <
      2 * finrank ℝ ((g.toLinearEquiv : M →ₗ[ℝ] M) - LinearMap.id).range + 1 := by linarith
  have h6 : finrank ℝ M <
      2 * finrank ℝ ((g.toLinearEquiv : M →ₗ[ℝ] M) - LinearMap.id).range + 1 := by
    exact_mod_cast h5
  omega

end TruthMines.Results.HereditarilyIndecomposableIsometries
