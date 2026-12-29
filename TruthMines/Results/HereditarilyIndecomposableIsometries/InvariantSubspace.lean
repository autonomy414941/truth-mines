module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.InvariantForm
public import TruthMines.Results.HereditarilyIndecomposableIsometries.Lacunary
public import TruthMines.Results.HereditarilyIndecomposableIsometries.OrthogonalConjugates

/-!
# Finite-dimensional orbits of groups of finite-rank isometries

Let `𝒢` be a group of surjective linear isometries of a hereditarily indecomposable complex Banach
space, each a finite-rank perturbation of the identity, and let `1 ≠ T ∈ 𝒢`. Then some nonzero
vector in the range of `T - 1` has an orbit under `𝒢` spanning a finite-dimensional subspace.

Otherwise there are elements `g n` of `𝒢` such that the conjugates `Q n` by `g n` of the projection
onto the range of `T - 1` along the fixed space of `T` are pairwise almost orthogonal. The operators
`1 - Q n` are contractions. Their products separate unit vectors chosen in the ranges of the `Q n`
by contractions, which is impossible in a hereditarily indecomposable space.
-/

@[expose] public section

open Module Set
open TruthMines.Core.Analysis.FiniteDimensionalIsometry

namespace TruthMines.Results.HereditarilyIndecomposableIsometries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Scalar multiplication on a real or complex space is compatible with its restriction to the real
numbers. -/
theorem isScalarTower_restrictScalars (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    IsScalarTower ℝ 𝕜 X :=
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  ⟨fun r c x => by
    change (r • c : 𝕜) • x = algebraMap ℝ 𝕜 r • c • x
    rw [Algebra.smul_def, mul_smul]⟩

/-- A linear isometry of a real or complex space as a real linear isometry. -/
noncomputable def realIsometry {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] : (X ≃ₗᵢ[𝕜] X) →* (X ≃ₗᵢ[ℝ] X) where
  toFun S := { S.toLinearEquiv.restrictScalars ℝ with norm_map' := S.norm_map }
  map_one' := by ext; rfl
  map_mul' S T := by ext; rfl

/-- The isometry `g` is a finite-rank perturbation of the identity. -/
def IsFinitary (g : X ≃ₗᵢ[ℂ] X) : Prop :=
  ∃ M : Submodule ℂ X, FiniteDimensional ℂ M ∧ ∀ x, g x - x ∈ M

theorem IsFinitary.real {g : X ≃ₗᵢ[ℂ] X} (hg : IsFinitary g) :
    IsFiniteRankIsometry (realIsometry g) := by
  obtain ⟨M, hMfin, hM⟩ := hg
  exact ⟨M.restrictScalars ℝ, Module.Finite.trans (R := ℝ) ℂ M, hM⟩

/-- The complex form of the existence of almost orthogonal conjugates. -/
theorem exists_almost_orthogonal_conjugate_complex (𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X))
    (hfin : ∀ g ∈ 𝒢, IsFinitary g) {T : X ≃ₗᵢ[ℂ] X} (hT : T ∈ 𝒢) {P : X →L[ℂ] X}
    (hP : IsMovingProjection T P)
    (horb : ∀ x, x ≠ 0 → P x = x →
      ¬ FiniteDimensional ℂ (Submodule.span ℂ ((fun g : X ≃ₗᵢ[ℂ] X => g x) '' 𝒢)))
    (s : Finset (X ≃ₗᵢ[ℂ] X)) (hs : ∀ h ∈ s, h ∈ 𝒢) {η : ℝ} (hη : 0 < η) :
    ∃ g ∈ 𝒢, ∀ h ∈ s, ∀ x, ‖conjIsometry h P (conjIsometry g P x)‖ ≤ η * ‖x‖ ∧
      ‖conjIsometry g P (conjIsometry h P x)‖ ≤ η * ‖x‖ := by
  classical
  let PR : X →L[ℝ] X := P.restrictScalars ℝ
  have hPR : IsMovingProjection (realIsometry T) PR := ⟨hP.mem_range, hP.sub_fixed⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, h1⟩ := exists_almost_orthogonal_conjugate (𝒢.map realIsometry)
    (by rintro _ ⟨g, hg, rfl⟩; exact (hfin g hg).real) ⟨T, hT, rfl⟩ hPR
    (by
      intro x hx hPx hf
      apply horb x hx hPx
      have h2 : Submodule.span ℂ ((fun g : X ≃ₗᵢ[ℂ] X => g x) '' 𝒢) =
          Submodule.span ℂ (Submodule.span ℝ
            ((fun g : X ≃ₗᵢ[ℝ] X => g x) '' (𝒢.map realIsometry : Set _)) : Set X) := by
        rw [Submodule.span_span_of_tower]
        congr 1
        ext y
        constructor
        · rintro ⟨g, hg, rfl⟩
          exact ⟨realIsometry g, ⟨g, hg, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
          exact ⟨g, hg, rfl⟩
      rw [h2]
      obtain ⟨t, ht⟩ := (Submodule.fg_iff_finiteDimensional _).mpr hf
      rw [← ht, Submodule.span_span_of_tower]
      exact FiniteDimensional.span_finset ℂ t)
    (s.image realIsometry)
    (by
      intro h hh
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
      exact ⟨g, hs g hg, rfl⟩) hη
  refine ⟨g, hg, fun h hh x => ?_⟩
  have h2 := h1 (realIsometry h) (Finset.mem_image_of_mem _ hh)
  exact ⟨ContinuousLinearMap.le_of_opNorm_le _ h2.1 x, ContinuousLinearMap.le_of_opNorm_le _ h2.2 x⟩

/-- Products of the contractions `1 - Q k` nearly fix the vectors `x j` for `j ∉ q` and nearly
annihilate the vectors `x j` for `j ∈ q`. -/
theorem exists_contraction_of_almost_orthogonal (Q : ℕ → X →L[ℂ] X) (x : ℕ → X) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hQ : ∀ k y, ‖y - Q k y‖ ≤ ‖y‖) (hQx : ∀ k, Q k (x k) = x k)
    (hQo : ∀ k j, k ≠ j → ‖Q k (x j)‖ ≤ ε k * ε j) (q : Finset ℕ) :
    ∃ Φ : X →L[ℂ] X, (∀ y, ‖Φ y‖ ≤ ‖y‖) ∧
      (∀ j, j ∉ q → ‖Φ (x j) - x j‖ ≤ (∑ k ∈ q, ε k) * ε j) ∧
      ∀ j ∈ q, ‖Φ (x j)‖ ≤ (∑ k ∈ q, ε k) * ε j := by
  induction q using Finset.induction_on with
  | empty => exact ⟨1, fun y => by simp, fun j _ => by simp, by simp⟩
  | insert k q hk ih =>
    obtain ⟨Φ, h1, h2, h3⟩ := ih
    refine ⟨Φ.comp (1 - Q k), fun y => (h1 _).trans (hQ k y), fun j hj => ?_, fun j hj => ?_⟩
    · rw [Finset.mem_insert, not_or] at hj
      have h4 : (Φ.comp (1 - Q k)) (x j) - x j = (Φ (x j) - x j) - Φ (Q k (x j)) := by
        change Φ (x j - Q k (x j)) - x j = _
        rw [map_sub]; abel
      rw [h4, Finset.sum_insert hk, add_mul]
      refine (norm_sub_le _ _).trans ?_
      have h5 := h2 j hj.2
      have h6 := (h1 (Q k (x j))).trans (hQo k j (Ne.symm hj.1))
      linarith
    · rcases eq_or_ne j k with rfl | hjk
      · have h4 : (Φ.comp (1 - Q j)) (x j) = 0 := by
          change Φ (x j - Q j (x j)) = 0
          rw [hQx, sub_self, map_zero]
        rw [h4, norm_zero]
        exact mul_nonneg (Finset.sum_nonneg fun i _ => hε i) (hε j)
      · have hjq : j ∈ q := (Finset.mem_insert.mp hj).resolve_left hjk
        have h4 : (Φ.comp (1 - Q k)) (x j) = Φ (x j) - Φ (Q k (x j)) := by
          change Φ (x j - Q k (x j)) = _
          rw [map_sub]
        rw [h4, Finset.sum_insert hk, add_mul]
        refine (norm_sub_le _ _).trans ?_
        have h5 := h3 j hjq
        have h6 := (h1 (Q k (x j))).trans (hQo k j (Ne.symm hjk))
        linarith

/-- Let `𝒢` be a group of finite-rank isometries of a hereditarily indecomposable complex Banach
space and `1 ≠ T ∈ 𝒢`. Then some nonzero vector in the range of `T - 1` has an orbit spanning a
finite-dimensional subspace. -/
theorem IsHereditarilyIndecomposable.exists_finiteDimensional_orbit [CompleteSpace X]
    (hX : IsHereditarilyIndecomposable X) (𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X))
    (hfin : ∀ g ∈ 𝒢, IsFinitary g) {T : X ≃ₗᵢ[ℂ] X} (hT : T ∈ 𝒢) (hT1 : T ≠ 1) :
    ∃ y, T y - y ≠ 0 ∧
      FiniteDimensional ℂ (Submodule.span ℂ ((fun g : X ≃ₗᵢ[ℂ] X => g (T y - y)) '' 𝒢)) := by
  classical
  by_contra! hcon
  obtain ⟨M, hMfin, hM⟩ := hfin T hT
  obtain ⟨P, hP⟩ := exists_isMovingProjection T M hM
  have horb : ∀ x, x ≠ 0 → P x = x →
      ¬ FiniteDimensional ℂ (Submodule.span ℂ ((fun g : X ≃ₗᵢ[ℂ] X => g x) '' 𝒢)) := by
    intro x hx hPx
    obtain ⟨y, hy⟩ := hP.mem_range x
    rw [hPx] at hy
    rw [hy] at hx ⊢
    exact hcon y hx
  obtain ⟨v, hv⟩ : ∃ v, T v - v ≠ 0 := by
    by_contra! h
    exact hT1 (LinearIsometryEquiv.ext fun v => sub_eq_zero.mp (h v))
  let x₀ : X := ((‖T v - v‖⁻¹ : ℝ) : ℂ) • (T v - v)
  have hx₀ : ‖x₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have hPx₀ : P x₀ = x₀ := by
    rw [map_smul, hP.apply_sub]
  let ε : ℕ → ℝ := fun n => (1 / 4) ^ (n + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεanti : ∀ m n, m ≤ n → ε n ≤ ε m := fun m n h =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  let R : ℕ × (X ≃ₗᵢ[ℂ] X) → ℕ × (X ≃ₗᵢ[ℂ] X) → Prop := fun a b => a.1 < b.1 ∧
    ∀ x, ‖conjIsometry a.2 P (conjIsometry b.2 P x)‖ ≤ ε b.1 * ε b.1 * ‖x‖ ∧
      ‖conjIsometry b.2 P (conjIsometry a.2 P x)‖ ≤ ε b.1 * ε b.1 * ‖x‖
  obtain ⟨f, hf, hfR⟩ := exists_seq_of_forall_finset_exists (fun a => a.2 ∈ 𝒢) R (by
    intro s hs
    let n : ℕ := s.sup Prod.fst + 1
    obtain ⟨g, hg, h1⟩ := exists_almost_orthogonal_conjugate_complex 𝒢 hfin hT hP horb
      (s.image Prod.snd) (by
        intro h hh
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hh
        exact hs a ha) (mul_pos (hε n) (hε n))
    refine ⟨(n, g), hg, fun a ha => ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) ha), ?_⟩⟩
    exact h1 a.2 (Finset.mem_image_of_mem _ ha))
  have hfn : ∀ n, n ≤ (f n).1 :=
    (strictMono_nat_of_lt_succ fun n => (hfR n (n + 1) n.lt_succ_self).1).id_le
  let Q : ℕ → X →L[ℂ] X := fun n => conjIsometry (f n).2 P
  let x : ℕ → X := fun n => (f n).2 x₀
  have hx : ∀ n, ‖x n‖ = 1 := fun n => ((f n).2.norm_map x₀).trans hx₀
  have hQx : ∀ n, Q n (x n) = x n := by
    intro n
    change (f n).2 (P ((f n).2.symm ((f n).2 x₀))) = (f n).2 x₀
    rw [LinearIsometryEquiv.symm_apply_apply, hPx₀]
  have hsq : ∀ m n, m ≤ n → ε (f n).1 * ε (f n).1 ≤ ε m * ε n := fun m n h =>
    mul_le_mul (hεanti _ _ (h.trans (hfn n))) (hεanti _ _ (hfn n)) (hε _).le (hε _).le
  have hQo : ∀ k j, k ≠ j → ‖Q k (x j)‖ ≤ ε k * ε j := by
    intro k j hkj
    rw [← hQx j]
    rcases lt_or_gt_of_ne hkj with h | h
    · have h1 := ((hfR k j h).2 (x j)).1
      rw [hx j, mul_one] at h1
      exact h1.trans (hsq k j h.le)
    · have h1 := ((hfR j k h).2 (x j)).2
      rw [hx j, mul_one] at h1
      exact h1.trans ((hsq j k h.le).trans (mul_comm _ _).le)
  have hεsum : ∀ s : Finset ℕ, ∑ j ∈ s, ε j ≤ 1 / 2 := sum_quarter_pow_le
  refine hX.false_of_contractions x hx ε hεsum fun s p => ?_
  obtain ⟨Φ, h1, h2, h3⟩ := exists_contraction_of_almost_orthogonal Q x ε (fun n => (hε n).le)
    (fun k => (hP.conj (f k).2).norm_sub_le) hQx hQo (s.filter fun k => ¬ p k)
  have h4 : ∀ j, (∑ k ∈ s.filter fun k => ¬ p k, ε k) * ε j ≤ ε j := fun j => by
    have := mul_le_mul_of_nonneg_right (hεsum (s.filter fun k => ¬ p k)) (hε j).le
    have := hε j
    linarith
  refine ⟨Φ, h1, fun j hj => ⟨fun hpj => (h2 j ?_).trans (h4 j), fun hpj => (h3 j ?_).trans (h4 j)⟩⟩
  · simp [hpj]
  · simp [hj, hpj]

end TruthMines.Results.HereditarilyIndecomposableIsometries
