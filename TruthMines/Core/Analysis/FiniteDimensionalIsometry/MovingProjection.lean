module

public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The projection onto the range of `T - 1` along the fixed space

For a surjective linear isometry `T` such that `T - 1` has finite rank, the space is the direct sum
of the range of `T - 1` and the fixed space of `T`. The projection `P` onto the first summand along
the second one satisfies `‖1 - P‖ ≤ 1`, because `1 - P` is the limit of the averages of the powers
of `T`. It is an orthogonal projection for every inner product preserved by `T`.
-/

@[expose] public section

open Module

namespace TruthMines.Core.Analysis.FiniteDimensionalIsometry

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A vector fixed by an isometry `T` is no longer than its sum with a vector `T y - y`. -/
theorem norm_le_norm_add_of_fixed (T : E ≃ₗᵢ[𝕜] E) {z : E} (hz : T z = z) (y : E) :
    ‖z‖ ≤ ‖z + (T y - y)‖ := by
  have h1 : ∀ n : ℕ, ‖(n : 𝕜) • z + ((T : E → E)^[n] y - y)‖ ≤ n * ‖z + (T y - y)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : ((n + 1 : ℕ) : 𝕜) • z + ((T : E → E)^[n + 1] y - y) =
          T ((n : 𝕜) • z + ((T : E → E)^[n] y - y)) + (z + (T y - y)) := by
        rw [Function.iterate_succ_apply', map_add, map_smul, map_sub, hz]
        push_cast
        rw [add_smul, one_smul]
        abel
      rw [h2]
      refine (norm_add_le _ _).trans ?_
      rw [T.norm_map]
      push_cast
      linarith
  have h2 : ∀ n : ℕ, ‖(T : E → E)^[n] y‖ = ‖y‖ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', T.norm_map, ih]
  have h3 : ∀ n : ℕ, n * (‖z‖ - ‖z + (T y - y)‖) ≤ 2 * ‖y‖ := by
    intro n
    have h4 : (n : 𝕜) • z = ((n : 𝕜) • z + ((T : E → E)^[n] y - y)) - ((T : E → E)^[n] y - y) := by
      abel
    have h5 : ‖(n : 𝕜) • z‖ = n * ‖z‖ := by rw [norm_smul, RCLike.norm_natCast]
    have h6 : ‖(T : E → E)^[n] y - y‖ ≤ 2 * ‖y‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [h2]; linarith
    have h7 : n * ‖z‖ ≤ n * ‖z + (T y - y)‖ + 2 * ‖y‖ := by
      rw [← h5, h4]
      exact (norm_sub_le _ _).trans (add_le_add (h1 n) h6)
    linarith
  by_contra! hlt
  have hpos : 0 < ‖z‖ - ‖z + (T y - y)‖ := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖y‖ / (‖z‖ - ‖z + (T y - y)‖))
  rw [div_lt_iff₀ hpos] at hn
  exact absurd (h3 n) (not_le.mpr hn)

/-- `P` is the projection onto the range of `T - 1` along the fixed space of `T`. -/
structure IsMovingProjection (T : E ≃ₗᵢ[𝕜] E) (P : E →L[𝕜] E) : Prop where
  mem_range : ∀ x, ∃ y, P x = T y - y
  sub_fixed : ∀ x, T (x - P x) = x - P x

/-- Conjugation by an isometry, as a linear isometry of the operator space.
The underlying equivalence is Mathlib's continuous endomorphism-algebra conjugation. -/
noncomputable def conjOpIsometry (u : E ≃ₗᵢ[𝕜] E) : (E →L[𝕜] E) ≃ₗᵢ[𝕜] (E →L[𝕜] E) :=
  { u.toContinuousLinearEquiv.conjContinuousAlgEquiv.toAlgEquiv.toLinearEquiv with
    norm_map' := fun A => by
      change ‖((u : E →L[𝕜] E).comp A).comp (u.symm : E →L[𝕜] E)‖ = ‖A‖
      rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
      exact LinearIsometry.norm_toContinuousLinearMap_comp u.toLinearIsometry }

@[simp] theorem conjOpIsometry_apply (u : E ≃ₗᵢ[𝕜] E) (A : E →L[𝕜] E) (x : E) :
    conjOpIsometry u A x = u (A (u.symm x)) := rfl

namespace IsMovingProjection

variable {T : E ≃ₗᵢ[𝕜] E} {P : E →L[𝕜] E}

theorem apply_eq_zero (hP : IsMovingProjection T P) {x : E} (hx : T x = x) : P x = 0 := by
  obtain ⟨y, hy⟩ := hP.mem_range x
  have h1 : T (P x) = P x := by
    have h2 := hP.sub_fixed x
    rw [map_sub, hx] at h2
    exact sub_right_injective h2
  have h2 := norm_le_norm_add_of_fixed T h1 (-y)
  rw [map_neg, neg_sub_neg, ← neg_sub, ← hy, add_neg_cancel, norm_zero] at h2
  exact norm_le_zero_iff.mp h2

theorem apply_sub (hP : IsMovingProjection T P) (y : E) : P (T y - y) = T y - y := by
  obtain ⟨a, ha⟩ := hP.mem_range (T y - y)
  have h1 := norm_le_norm_add_of_fixed T (hP.sub_fixed (T y - y)) (a - y)
  have h2 : T y - y - P (T y - y) + (T (a - y) - (a - y)) = 0 := by
    rw [ha, map_sub]; abel
  rw [h2, norm_zero] at h1
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h1)).symm

theorem idem (hP : IsMovingProjection T P) (x : E) : P (P x) = P x := by
  obtain ⟨y, hy⟩ := hP.mem_range x
  rw [hy, hP.apply_sub]

/-- The vector `P x` is moved by `T` in the same way as `x`. -/
theorem sub_apply (hP : IsMovingProjection T P) (x : E) : T (P x) - P x = T x - x := by
  have h1 := hP.sub_fixed x
  rw [map_sub] at h1
  have h2 : T x - T (P x) - (x - P x) = 0 := sub_eq_zero.mpr h1
  have h3 : T x - x - (T (P x) - P x) = 0 := by rw [← h2]; abel
  exact (sub_eq_zero.mp h3).symm

theorem norm_sub_le (hP : IsMovingProjection T P) (x : E) : ‖x - P x‖ ≤ ‖x‖ := by
  obtain ⟨y, hy⟩ := hP.mem_range x
  have h1 := norm_le_norm_add_of_fixed T (hP.sub_fixed x) y
  rwa [← hy, sub_add_cancel] at h1

theorem norm_apply_le (hP : IsMovingProjection T P) (x : E) : ‖P x‖ ≤ 2 * ‖x‖ := by
  have h1 : P x = x - (x - P x) := by abel
  rw [h1]
  refine (_root_.norm_sub_le _ _).trans ?_
  have := hP.norm_sub_le x
  linarith

theorem conj (hP : IsMovingProjection T P) (g : E ≃ₗᵢ[𝕜] E) :
    IsMovingProjection (g * T * g⁻¹) (conjOpIsometry g P) where
  mem_range x := by
    obtain ⟨y, hy⟩ := hP.mem_range (g.symm x)
    refine ⟨g y, ?_⟩
    change g (P (g.symm x)) = g (T (g.symm (g y))) - g y
    rw [hy, map_sub, g.symm_apply_apply]
  sub_fixed x := by
    have h1 := hP.sub_fixed (g.symm x)
    change g (T (g.symm (x - g (P (g.symm x))))) = x - g (P (g.symm x))
    have h2 : g.symm (x - g (P (g.symm x))) = g.symm x - P (g.symm x) := by
      rw [map_sub, g.symm_apply_apply]
    rw [h2, h1, map_sub, g.apply_symm_apply]

end IsMovingProjection

/-- If `T - 1` takes values in a finite-dimensional subspace, then the projection onto its range
along the fixed space of `T` exists. -/
theorem exists_isMovingProjection (T : E ≃ₗᵢ[𝕜] E) (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M]
    (hM : ∀ x, T x - x ∈ M) : ∃ P : E →L[𝕜] E, IsMovingProjection T P := by
  let D : E →ₗ[𝕜] E := (T.toLinearEquiv : E →ₗ[𝕜] E) - LinearMap.id
  have hD : ∀ x, D x = T x - x := fun x => rfl
  let F : Submodule 𝕜 E := D.range
  have hFM : F ≤ M := by
    rintro _ ⟨x, rfl⟩
    exact hM x
  have : FiniteDimensional 𝕜 F := Submodule.finiteDimensional_of_le hFM
  let A : F →ₗ[𝕜] F := D.restrict fun x _ => ⟨x, rfl⟩
  have hA : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨_, y, rfl⟩ hy
    have h1 : T (D y) = D y := sub_eq_zero.mp (congrArg Subtype.val hy)
    have h2 := norm_le_norm_add_of_fixed T h1 (-y)
    rw [map_neg, neg_sub_neg, ← neg_sub, ← hD, add_neg_cancel, norm_zero] at h2
    exact Subtype.ext (norm_le_zero_iff.mp h2)
  let e : F ≃ₗ[𝕜] F := LinearEquiv.ofInjectiveEndo A hA
  let Dc : E →L[𝕜] F := ((T : E →L[𝕜] E) - 1).codRestrict F fun x => ⟨x, rfl⟩
  let P : E →L[𝕜] E :=
    F.subtypeL.comp ((LinearMap.toContinuousLinearMap (e.symm : F →ₗ[𝕜] F)).comp Dc)
  have hP : ∀ x, P x = (e.symm (Dc x) : E) := fun x => rfl
  refine ⟨P, fun x => ?_, fun x => ?_⟩
  · obtain ⟨y, hy⟩ := (e.symm (Dc x)).2
    exact ⟨y, by rw [hP, ← hy, hD]⟩
  · have h1 : D (P x) = D x := by
      have h2 : A (e.symm (Dc x)) = Dc x := e.apply_symm_apply (Dc x)
      exact congrArg Subtype.val h2
    have h2 : T (x - P x) - (x - P x) = 0 := by
      rw [← hD, map_sub, h1, sub_self]
    exact sub_eq_zero.mp h2

/-- For an isometry `u` of an inner product space, the vectors `u a - a` are orthogonal to the fixed
vectors of `u`. -/
theorem inner_sub_eq_zero_of_fixed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H ≃ₗᵢ[ℝ] H) (a : H) {z : H} (hz : u z = z) : inner ℝ (u a - a) z = 0 := by
  have h1 : inner ℝ (u a) z = inner ℝ a z := by
    conv_lhs => rw [← hz]
    exact u.inner_map_map a z
  rw [inner_sub_left, h1, sub_self]

/-- The projection onto the range of `u - 1` along the fixed space is symmetric. -/
theorem IsMovingProjection.inner_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : H ≃ₗᵢ[ℝ] H} {p : H →L[ℝ] H} (hp : IsMovingProjection u p) (x y : H) :
    inner ℝ (p x) y = inner ℝ x (p y) := by
  have h1 : ∀ x y, inner ℝ (p x) (y - p y) = 0 := by
    intro x y
    obtain ⟨a, ha⟩ := hp.mem_range x
    rw [ha]
    exact inner_sub_eq_zero_of_fixed u a (hp.sub_fixed y)
  have h2 := h1 x y
  have h3 := h1 y x
  rw [inner_sub_right, sub_eq_zero] at h2 h3
  rw [h2, real_inner_comm, ← h3, real_inner_comm]

/-- An operator commuting with `T` commutes with the projection onto the range of `T - 1` along the
fixed space of `T`. -/
theorem IsMovingProjection.commute {T : E ≃ₗᵢ[𝕜] E} {P : E →L[𝕜] E} (hP : IsMovingProjection T P)
    {Z : E →L[𝕜] E} (hZ : ∀ x, Z (T x) = T (Z x)) (x : E) : Z (P x) = P (Z x) := by
  obtain ⟨a, ha⟩ := hP.mem_range x
  have h1 : P (Z (P x)) = Z (P x) := by
    rw [ha, map_sub, hZ, hP.apply_sub]
  have h2 : P (Z (x - P x)) = 0 := by
    apply hP.apply_eq_zero
    rw [← hZ, hP.sub_fixed]
  rw [map_sub, map_sub, h1, sub_eq_zero] at h2
  exact h2.symm

end TruthMines.Core.Analysis.FiniteDimensionalIsometry
