module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Invariant inner products on finite-dimensional spaces

Auerbach's theorem: a finite-dimensional real normed space `M` carries a positive definite
symmetric bilinear form preserved by every linear isometry of `M`.

The form is `B x y = ∫ f x * f y` over the closed unit ball of the dual of `M`, taken with respect
to the Hausdorff measure of the dual norm. Isometries of `M` act on the dual ball and preserve that
measure, so no integration over a group is needed.

The local version concerns a finite-dimensional subspace `M` of a normed space `E` and the
isometries `g` of `E` with `(g - 1) E ⊆ M`.
-/

@[expose] public section

open MeasureTheory Metric Module

open scoped MeasureTheory

namespace TruthMines.MazurRotationFiniteRankIsometry

/-- The action of an isometry of `M` on the dual of `M`. -/
noncomputable def dualIsometry {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (g : M ≃ₗᵢ[ℝ] M) : StrongDual ℝ M ≃ᵢ StrongDual ℝ M :=
  IsometryEquiv.mk' (fun f => f.comp (g : M →L[ℝ] M)) (fun f => f.comp (g.symm : M →L[ℝ] M))
    (fun f => by ext; simp)
    (Isometry.of_dist_eq fun f f' => by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.opNorm_comp_linearIsometryEquiv])

/-- **Auerbach's theorem**: the isometry group of a finite-dimensional real normed space preserves
a positive definite symmetric bilinear form. -/
theorem exists_isometryInvariant_form (M : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] :
    ∃ B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧
      ∀ g : M ≃ₗᵢ[ℝ] M, ∀ x y, B (g x) (g y) = B x y := by
  let _ : MeasurableSpace (StrongDual ℝ M) := borel _
  have _ : BorelSpace (StrongDual ℝ M) := ⟨rfl⟩
  have _ : ProperSpace (StrongDual ℝ M) := FiniteDimensional.proper ℝ _
  let H : Measure (StrongDual ℝ M) := μH[(finrank ℝ (StrongDual ℝ M) : ℝ)]
  have _ : H.IsAddHaarMeasure := isAddHaarMeasure_hausdorffMeasure
  let ν : Measure (StrongDual ℝ M) := H.restrict (closedBall 0 1)
  have hcont : ∀ u : M, Continuous fun f : StrongDual ℝ M => f u := fun u =>
    (ContinuousLinearMap.apply ℝ ℝ u).continuous
  have hint : ∀ u v : M, Integrable (fun f : StrongDual ℝ M => f u * f v) ν := fun u v =>
    ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
      ((hcont u).mul (hcont v)).continuousOn
  let B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => ∫ f, f x * f y ∂ν)
    (fun x x' y => by
      simp only [map_add, add_mul]; exact integral_add (hint _ _) (hint _ _))
    (fun c x y => by
      simp only [map_smul, smul_eq_mul, mul_assoc]; exact integral_const_mul c _)
    (fun x y y' => by
      simp only [map_add, mul_add]; exact integral_add (hint _ _) (hint _ _))
    (fun c x y => by
      simp only [map_smul, smul_eq_mul, mul_left_comm _ c]; exact integral_const_mul c _)
  have hB : ∀ x y, B x y = ∫ f, f x * f y ∂ν := fun _ _ => rfl
  refine ⟨B, fun x y => ?_, fun x hx => ?_, fun g x y => ?_⟩
  · simp only [hB, mul_comm]
  · rw [hB, integral_pos_iff_support_of_nonneg (fun f => mul_self_nonneg _) (hint _ _)]
    obtain ⟨f, hf1, hfx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    have hopen : IsOpen ((fun f : StrongDual ℝ M => f x) ⁻¹' {0}ᶜ ∩ ball 0 1) :=
      ((hcont x).isOpen_preimage _ isOpen_compl_singleton).inter isOpen_ball
    have hne : ((fun f : StrongDual ℝ M => f x) ⁻¹' {0}ᶜ ∩ ball 0 1).Nonempty := by
      refine ⟨(2⁻¹ : ℝ) • f, ?_, ?_⟩
      · change (2⁻¹ : ℝ) * f x ≠ 0
        rw [hfx]
        simpa using hx
      · rw [mem_ball_zero_iff, norm_smul, hf1]
        norm_num
    refine (hopen.measure_pos H hne).trans_le ?_
    rw [Measure.restrict_apply' isClosed_closedBall.measurableSet]
    refine measure_mono (Set.inter_subset_inter (fun f hf => ?_) ball_subset_closedBall)
    exact mul_self_ne_zero.mpr hf
  · have hball : dualIsometry g ⁻¹' closedBall 0 1 = closedBall 0 1 := by
      have h0 : (dualIsometry g).symm 0 = 0 :=
        (dualIsometry g).symm_apply_eq.mpr (ContinuousLinearMap.zero_comp _).symm
      rw [(dualIsometry g).preimage_closedBall, h0]
    have hmp : MeasurePreserving (dualIsometry g) ν ν := by
      have h := ((dualIsometry g).measurePreserving_hausdorffMeasure
        (finrank ℝ (StrongDual ℝ M) : ℝ)).restrict_preimage
        (isClosed_closedBall (x := (0 : StrongDual ℝ M)) (ε := 1)).measurableSet
      rwa [hball] at h
    rw [hB, hB, ← hmp.integral_comp (dualIsometry g).toHomeomorph.measurableEmbedding
      (fun f => f x * f y)]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The isometry of `M` induced by an isometry `g` of `E` with `(g - 1) E ⊆ M`. -/
def restrictIsometry (M : Submodule ℝ E) (g : E ≃ₗᵢ[ℝ] E) (hg : ∀ x, g x - x ∈ M) :
    M ≃ₗᵢ[ℝ] M where
  toFun x := ⟨g x, by simpa using M.add_mem (hg x) x.2⟩
  invFun x := ⟨g.symm x, by simpa using M.sub_mem x.2 (hg (g.symm x))⟩
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  norm_map' x := by simp

/-- Auerbach's theorem for a finite-dimensional subspace `M` of `E`, with the form extended to all
of `E` along a linear projection onto `M`. -/
theorem exists_form_on_subspace (M : Submodule ℝ E) [FiniteDimensional ℝ M] :
    ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧ (∀ x ∈ M, x ≠ 0 → 0 < B x x) ∧
      ∀ g : E ≃ₗᵢ[ℝ] E, (∀ x, g x - x ∈ M) → ∀ x ∈ M, ∀ y ∈ M, B (g x) (g y) = B x y := by
  obtain ⟨B, hs, hp, hi⟩ := exists_isometryInvariant_form M
  obtain ⟨π, hπ⟩ := M.subtype.exists_leftInverse_of_injective M.ker_subtype
  have hπM : ∀ x (hx : x ∈ M), π x = ⟨x, hx⟩ := fun x hx => by
    simpa using LinearMap.congr_fun hπ ⟨x, hx⟩
  refine ⟨B.compl₁₂ π π, fun x y => hs _ _, fun x hx h0 => ?_, fun g hg x hx y hy => ?_⟩
  · refine hp _ fun h => h0 ?_
    simpa [hπM x hx] using h
  · have hgM : ∀ z (hz : z ∈ M), π (g z) = restrictIsometry M g hg ⟨z, hz⟩ := fun z hz =>
      hπM _ (restrictIsometry M g hg ⟨z, hz⟩).2
    simp only [LinearMap.compl₁₂_apply, hgM x hx, hgM y hy, hπM x hx, hπM y hy, hi]

/-- A symmetric operator for a positive definite form on a nonzero finite-dimensional real vector
space has a real eigenvector. -/
theorem exists_eigenvector_of_symm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) (a : V →ₗ[ℝ] V) (ha : ∀ x y, B (a x) y = B x (a y)) :
    ∃ r : ℝ, ∃ v : V, v ≠ 0 ∧ a v = r • v := by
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
  have hsymm : a.IsSymmetric := fun x y => ha x y
  obtain ⟨v, hv⟩ := hsymm.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  exact ⟨_, v, hv.2, hv.apply_eq_smul⟩

end TruthMines.MazurRotationFiniteRankIsometry
