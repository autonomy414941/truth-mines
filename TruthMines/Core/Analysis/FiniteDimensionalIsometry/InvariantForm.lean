module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Invariant inner products on finite-dimensional spaces

Auerbach's theorem with constants: a real normed space `M` of finite dimension `d` carries a
symmetric bilinear form `B` preserved by every linear isometry of `M` and satisfying
`auerbachConst d * ‖x‖ ^ 2 ≤ B x x ≤ ‖x‖ ^ 2`. The lower constant depends only on the
dimension, as required by the downstream applications.

The form is the average of `f x * f y` over the closed unit ball of the dual of `M`, taken with
respect to the Hausdorff measure of the dual norm. Isometries of `M` act on the dual ball and
preserve that measure, so no integration over a group is needed.
-/

@[expose] public section

open MeasureTheory Metric Module

open scoped MeasureTheory

namespace TruthMines.Core.Analysis.FiniteDimensionalIsometry

/-- The lower constant in Auerbach's theorem for a space of dimension `d`. -/
noncomputable def auerbachConst (d : ℕ) : ℝ := (1 / 4) ^ 2 * (1 / 4) ^ d

theorem auerbachConst_pos (d : ℕ) : 0 < auerbachConst d := by
  unfold auerbachConst
  positivity

theorem auerbachConst_anti {d d' : ℕ} (h : d ≤ d') : auerbachConst d' ≤ auerbachConst d :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by positivity)

/-- The action of an isometry of `M` on the dual of `M`. -/
noncomputable def dualIsometry {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (g : M ≃ₗᵢ[ℝ] M) : StrongDual ℝ M ≃ᵢ StrongDual ℝ M :=
  IsometryEquiv.mk' (fun f => f.comp (g : M →L[ℝ] M)) (fun f => f.comp (g.symm : M →L[ℝ] M))
    (fun f => by ext; simp)
    (Isometry.of_dist_eq fun f f' => by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.opNorm_comp_linearIsometryEquiv])

/-- **Auerbach's theorem**: the isometry group of a finite-dimensional real normed space preserves
a positive definite symmetric bilinear form, which is comparable to the square of the norm with
constants depending only on the dimension. -/
theorem exists_isometryInvariant_form (M : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] :
    ∃ B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧
      (∀ x, auerbachConst (finrank ℝ M) * ‖x‖ ^ 2 ≤ B x x ∧ B x x ≤ ‖x‖ ^ 2) ∧
      ∀ g : M ≃ₗᵢ[ℝ] M, ∀ x y, B (g x) (g y) = B x y := by
  let _ : MeasurableSpace (StrongDual ℝ M) := borel _
  have _ : BorelSpace (StrongDual ℝ M) := ⟨rfl⟩
  have _ : ProperSpace (StrongDual ℝ M) := FiniteDimensional.proper ℝ _
  let H : Measure (StrongDual ℝ M) := μH[(finrank ℝ (StrongDual ℝ M) : ℝ)]
  have _ : H.IsAddHaarMeasure := isAddHaarMeasure_hausdorffMeasure
  let ν : Measure (StrongDual ℝ M) := H.restrict (closedBall 0 1)
  have hfin : H (closedBall 0 1) ≠ ⊤ := (isCompact_closedBall 0 1).measure_ne_top
  let m : ℝ := H.real (closedBall 0 1)
  have hm : 0 < m := ENNReal.toReal_pos
    (measure_closedBall_pos H (0 : StrongDual ℝ M) one_pos).ne' hfin
  have hcont : ∀ u : M, Continuous fun f : StrongDual ℝ M => f u := fun u =>
    (ContinuousLinearMap.apply ℝ ℝ u).continuous
  have hint : ∀ u v : M, Integrable (fun f : StrongDual ℝ M => f u * f v) ν := fun u v =>
    ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
      ((hcont u).mul (hcont v)).continuousOn
  let B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => m⁻¹ * ∫ f, f x * f y ∂ν)
    (fun x x' y => by
      simp only [map_add, add_mul]; rw [integral_add (hint _ _) (hint _ _), mul_add])
    (fun c x y => by
      simp only [map_smul, smul_eq_mul, mul_assoc]; rw [integral_const_mul, mul_left_comm])
    (fun x y y' => by
      simp only [map_add, mul_add]; rw [integral_add (hint _ _) (hint _ _), mul_add])
    (fun c x y => by
      simp only [map_smul, smul_eq_mul, mul_left_comm _ c]; rw [integral_const_mul, mul_left_comm])
  have hB : ∀ x y, B x y = m⁻¹ * ∫ f, f x * f y ∂ν := fun _ _ => rfl
  refine ⟨B, fun x y => ?_, fun x => ⟨?_, ?_⟩, fun g x y => ?_⟩
  · simp only [hB, mul_comm (_ : ℝ) (_ : ℝ)]
  · -- lower bound: integrate over a ball of radius `1 / 4` around half a norming functional
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    obtain ⟨f₀, hf₀, hfx⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
    replace hfx : f₀ x = ‖x‖ := hfx
    let A : Set (StrongDual ℝ M) := closedBall ((1 / 2 : ℝ) • f₀) (1 / 4)
    have hA : A ⊆ closedBall 0 1 := by
      refine closedBall_subset_closedBall' ?_
      rw [dist_zero_right, norm_smul, hf₀]
      norm_num
    have hAx : ∀ f ∈ A, (1 / 4) ^ 2 * ‖x‖ ^ 2 ≤ f x * f x := fun f hf => by
      have h1 : |(f - (1 / 2 : ℝ) • f₀) x| ≤ 1 / 4 * ‖x‖ :=
        ContinuousLinearMap.le_of_opNorm_le _ (mem_closedBall_iff_norm.mp hf) x
      have h2 : (f - (1 / 2 : ℝ) • f₀) x = f x - 1 / 2 * ‖x‖ := by rw [← hfx]; rfl
      rw [h2] at h1
      have h3 : 1 / 4 * ‖x‖ ≤ f x := by linarith [(abs_le.mp h1).1]
      nlinarith [norm_nonneg x]
    have hHA : H.real A = (1 / 4) ^ finrank ℝ M * m := by
      have h1 : H A = ENNReal.ofReal ((1 / 4) ^ finrank ℝ (StrongDual ℝ M)) *
          H (closedBall 0 1) := by
        have := H.addHaar_closedBall_mul_of_pos ((1 / 2 : ℝ) • f₀) (r := 1 / 4) (by norm_num) 1
        rwa [mul_one] at this
      have h2 : finrank ℝ (StrongDual ℝ M) = finrank ℝ M :=
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := M) (F' := ℝ)).finrank_eq.symm.trans
          Subspace.dual_finrank_eq
      rw [measureReal_def, h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), h2]
      rfl
    have h1 : (1 / 4) ^ 2 * ‖x‖ ^ 2 * H.real A ≤ ∫ f in A, f x * f x ∂H :=
      setIntegral_ge_of_const_le_real isClosed_closedBall.measurableSet
        (isCompact_closedBall _ _).measure_ne_top hAx
        (((hcont x).mul (hcont x)).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    have h2 : ∫ f in A, f x * f x ∂H ≤ ∫ f, f x * f x ∂ν :=
      setIntegral_mono_set (hint x x) (Filter.Eventually.of_forall fun f => mul_self_nonneg (f x))
        (Filter.Eventually.of_forall hA)
    rw [hB, auerbachConst, le_inv_mul_iff₀ hm]
    rw [hHA] at h1
    calc m * ((1 / 4) ^ 2 * (1 / 4) ^ finrank ℝ M * ‖x‖ ^ 2) =
          (1 / 4) ^ 2 * ‖x‖ ^ 2 * ((1 / 4) ^ finrank ℝ M * m) := by ring
      _ ≤ _ := h1.trans h2
  · -- upper bound: `|f x| ≤ ‖x‖` on the unit ball
    have h1 : ‖∫ f in closedBall (0 : StrongDual ℝ M) 1, f x * f x ∂H‖ ≤ ‖x‖ ^ 2 * m := by
      refine norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr hfin) fun f hf => ?_
      have h2 : ‖f x‖ ≤ 1 * ‖x‖ :=
        ContinuousLinearMap.le_of_opNorm_le _ (mem_closedBall_zero_iff.mp hf) x
      rw [norm_mul, sq]
      rw [one_mul] at h2
      exact mul_le_mul h2 h2 (norm_nonneg _) (norm_nonneg _)
    rw [hB, inv_mul_le_iff₀ hm, mul_comm m]
    exact (le_abs_self _).trans h1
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

/-- Auerbach's theorem for a norm given as a function on a finite-dimensional vector space. -/
theorem exists_form_of_norm {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (N : AddGroupNorm V) (hN : ∀ (c : ℝ) x, N (c • x) ≤ |c| * N x) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧
      ∀ g : V ≃ₗ[ℝ] V, (∀ x, N (g x) = N x) → ∀ x y, B (g x) (g y) = B x y := by
  let _ : NormedAddCommGroup V := N.toNormedAddCommGroup
  let _ : NormedSpace ℝ V := { norm_smul_le := hN }
  obtain ⟨B, hs, hB, hi⟩ := exists_isometryInvariant_form V
  refine ⟨B, hs, fun x hx => lt_of_lt_of_le ?_ (hB x).1, fun g hg x y => hi ⟨g, hg⟩ x y⟩
  have := norm_pos_iff.mpr hx
  have := auerbachConst_pos (finrank ℝ V)
  positivity

/-- A bounded group of linear automorphisms of a finite-dimensional space preserves a positive
definite symmetric bilinear form. -/
theorem exists_form_of_bounded_group {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (Γ : Set (V →ₗ[ℝ] V)) (hone : LinearMap.id ∈ Γ)
    (hmul : ∀ u ∈ Γ, ∀ v ∈ Γ, u ∘ₗ v ∈ Γ)
    (hinv : ∀ v ∈ Γ, ∃ u ∈ Γ, v ∘ₗ u = LinearMap.id ∧ u ∘ₗ v = LinearMap.id)
    {C : ℝ} (hC : ∀ v ∈ Γ, ∀ y, ‖v y‖ ≤ C * ‖y‖) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧
      ∀ v ∈ Γ, ∀ x y, B (v x) (v y) = B x y := by
  let f : V → Γ → ℝ := fun y v => ‖v.1 y‖
  have hbdd : ∀ y, BddAbove (Set.range (f y)) := fun y =>
    ⟨C * ‖y‖, by rintro _ ⟨v, rfl⟩; exact hC v v.2 y⟩
  have hne : Nonempty Γ := ⟨⟨_, hone⟩⟩
  have hle : ∀ y (v : Γ), ‖v.1 y‖ ≤ ⨆ v, f y v := fun y v => le_ciSup (hbdd y) v
  let N : AddGroupNorm V :=
    { toFun := fun y => ⨆ v, f y v
      map_zero' := by simp [f]
      add_le' := fun x y => ciSup_le fun v => by
        simp only [f, map_add]
        exact (norm_add_le _ _).trans (add_le_add (hle x v) (hle y v))
      neg' := fun x => by simp only [f, map_neg, norm_neg]
      eq_zero_of_map_eq_zero' := fun x hx => by
        have h1 : ‖x‖ ≤ ⨆ v, f x v := hle x ⟨_, hone⟩
        rw [hx] at h1
        exact norm_le_zero_iff.mp h1 }
  have hNdef : ∀ y, N y = ⨆ v, f y v := fun _ => rfl
  obtain ⟨B, hs, hp, hi⟩ := exists_form_of_norm N fun c x => by
    rw [hNdef]
    refine ciSup_le fun v => ?_
    simp only [f, map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hle x v) (abs_nonneg c)
  refine ⟨B, hs, hp, fun v hv x y => ?_⟩
  obtain ⟨u, hu, hvu, huv⟩ := hinv v hv
  have hNle : ∀ w ∈ Γ, ∀ x, N (w x) ≤ N x := fun w hw x => by
    rw [hNdef]
    exact ciSup_le fun v => hle x ⟨v.1 ∘ₗ w, hmul _ v.2 _ hw⟩
  refine hi (LinearEquiv.ofLinearMap v u hvu huv) (fun z => le_antisymm (hNle v hv z) ?_) x y
  calc N z = N (u (v z)) := by rw [← LinearMap.comp_apply, huv, LinearMap.id_apply]
    _ ≤ N (v z) := hNle u hu _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `g` is a finite-rank isometry: `g - 1` takes values in a finite-dimensional subspace. -/
def IsFiniteRankIsometry {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (g : V ≃ₗᵢ[𝕜] V) : Prop :=
  ∃ M : Submodule 𝕜 V, FiniteDimensional 𝕜 M ∧ ∀ x, g x - x ∈ M

/-- An isometry restricts to a subspace stable under both it and its inverse. -/
def restrictInvariant {𝕜 V : Type*} [Ring 𝕜] [SeminormedAddCommGroup V] [Module 𝕜 V]
    (g : V ≃ₗᵢ[𝕜] V) (M : Submodule 𝕜 V) (h : ∀ x ∈ M, g x ∈ M)
    (h' : ∀ x ∈ M, g.symm x ∈ M) : M ≃ₗᵢ[𝕜] M :=
  (LinearIsometryEquiv.submoduleMap M g).trans (LinearIsometryEquiv.ofEq _ _ (by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact h x hx
    · intro x hx
      exact ⟨g.symm x, h' x hx, g.apply_symm_apply x⟩))

/-- The isometry of `M` induced by an isometry `g` of `E` with `(g - 1) E ⊆ M`. -/
def restrictIsometry (M : Submodule ℝ E) (g : E ≃ₗᵢ[ℝ] E) (hg : ∀ x, g x - x ∈ M) :
    M ≃ₗᵢ[ℝ] M :=
  restrictInvariant g M (fun x hx => by simpa using M.add_mem (hg x) hx)
    (fun x hx => by simpa using M.sub_mem hx (hg (g.symm x)))

/-- Auerbach's theorem for a finite-dimensional subspace `M` of `E`, with the form extended to all
of `E` along a linear projection onto `M`. -/
theorem exists_form_on_subspace (M : Submodule ℝ E) [FiniteDimensional ℝ M] :
    ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ x y, B x y = B y x) ∧
      (∀ x ∈ M, auerbachConst (finrank ℝ M) * ‖x‖ ^ 2 ≤ B x x ∧ B x x ≤ ‖x‖ ^ 2) ∧
      ∀ g : E ≃ₗᵢ[ℝ] E, (∀ x, g x - x ∈ M) → ∀ x ∈ M, ∀ y ∈ M, B (g x) (g y) = B x y := by
  obtain ⟨B, hs, hp, hi⟩ := exists_isometryInvariant_form M
  obtain ⟨π, hπ⟩ := M.subtype.exists_leftInverse_of_injective M.ker_subtype
  have hπM : ∀ x (hx : x ∈ M), π x = ⟨x, hx⟩ := fun x hx => by
    simpa using LinearMap.congr_fun hπ ⟨x, hx⟩
  refine ⟨B.compl₁₂ π π, fun x y => hs _ _, fun x hx => ?_, fun g hg x hx y hy => ?_⟩
  · rw [LinearMap.compl₁₂_apply, hπM x hx]
    exact hp ⟨x, hx⟩
  · have hgM : ∀ z (hz : z ∈ M), π (g z) = restrictIsometry M g hg ⟨z, hz⟩ := fun z hz =>
      hπM _ (restrictIsometry M g hg ⟨z, hz⟩).2
    simp only [LinearMap.compl₁₂_apply, hgM x hx, hgM y hy, hπM x hx, hπM y hy, hi]

/-- The inner-product core of a positive definite symmetric real bilinear form. -/
@[instance_reducible] noncomputable def innerProductCoreOfBilinForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) : InnerProductSpace.Core ℝ V :=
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

/-- A symmetric operator for a positive definite form on a nonzero finite-dimensional real vector
space has a real eigenvector. -/
theorem exists_eigenvector_of_symm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) (a : V →ₗ[ℝ] V) (ha : ∀ x y, B (a x) y = B x (a y)) :
    ∃ r : ℝ, ∃ v : V, v ≠ 0 ∧ a v = r • v := by
  let c := innerProductCoreOfBilinForm B hs hp
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  have hsymm : a.IsSymmetric := fun x y => ha x y
  obtain ⟨v, hv⟩ := hsymm.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  exact ⟨_, v, hv.2, hv.apply_eq_smul⟩

end TruthMines.Core.Analysis.FiniteDimensionalIsometry
