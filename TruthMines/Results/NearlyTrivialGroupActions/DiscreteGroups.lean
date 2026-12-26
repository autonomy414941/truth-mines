module

public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.SignChanges
public import TruthMines.Results.NearlyTrivialGroupActions.Basic

/-!
# Discrete groups that do not act nearly trivially

A bounded group of automorphisms that is discrete in the strong operator topology is closed in this
topology. If it consists of finite-rank perturbations of the identity and acts nearly trivially,
then it is finite. Hence every space that contains `c₀` has a bounded closed group of finite-rank
perturbations of the identity that does not act nearly trivially.
-/

@[expose] public section

open Module Set
open TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

namespace TruthMines.Results.NearlyTrivialGroupActions

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {G : Subgroup (X ≃L[𝕜] X)}

/-- Finitely many vectors distinguish the elements of a bounded discrete group from each other. -/
theorem exists_finset_eq_of_norm_sub_lt (hb : IsBoundedGroup G) (hd : IsSOTDiscrete G) :
    ∃ (I : Finset X) (ε : ℝ), 0 < ε ∧
      ∀ g ∈ G, ∀ g' ∈ G, (∀ x ∈ I, ‖g x - g' x‖ < ε) → g = g' := by
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 G.one_mem)
  obtain ⟨I, ε, hε, hI⟩ := hd.exists_finset
  refine ⟨I, ε / (C + 1), by positivity, fun g hg g' hg' h => ?_⟩
  refine (inv_mul_eq_one.mp (hI (g'⁻¹ * g) (G.mul_mem (G.inv_mem hg') hg) fun x hx => ?_)).symm
  have h1 : (g'⁻¹ * g) x - x = g'⁻¹ (g x - g' x) := by
    rw [map_sub]
    congr 1
    exact (g'.symm_apply_apply x).symm
  have h2 : ‖g'⁻¹ (g x - g' x)‖ ≤ C * ‖g x - g' x‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (hC _ (G.inv_mem hg')) (g x - g' x)
  have h3 := (lt_div_iff₀ (by positivity)).mp (h x hx)
  rw [h1]
  nlinarith [norm_nonneg (g x - g' x)]

/-- A bounded group that is discrete in the strong operator topology is closed in it. -/
theorem isSOTClosed_of_isSOTDiscrete (hb : IsBoundedGroup G) (hd : IsSOTDiscrete G) :
    IsSOTClosed G := by
  classical
  intro T hT
  obtain ⟨I, ε, hε, hI⟩ := exists_finset_eq_of_norm_sub_lt hb hd
  have happ : ∀ (J : Finset X) (δ : ℝ), 0 < δ → ∃ g ∈ G, ∀ x ∈ J, ‖g x - T x‖ < δ := by
    intro J δ hδ
    let V : Set (X → X) := ⋂ x ∈ J, {f | dist (f x) (T x) < δ}
    have hV : IsOpen V := isOpen_biInter_finset fun x _ =>
      isOpen_lt ((continuous_apply x).dist continuous_const) continuous_const
    obtain ⟨_, hgV, g, hg, rfl⟩ := mem_closure_iff.mp hT V hV
      (mem_iInter₂.mpr fun x _ => (dist_self (T x)).trans_lt hδ)
    exact ⟨g, hg, fun x hx => by rw [← dist_eq_norm]; exact mem_iInter₂.mp hgV x hx⟩
  obtain ⟨g, hg, h1⟩ := happ I (ε / 2) (half_pos hε)
  have h2 : g = T := by
    ext x
    refine eq_of_forall_dist_le fun δ hδ => ?_
    obtain ⟨g', hg', h3⟩ := happ (insert x I) (min (ε / 2) δ) (lt_min (half_pos hε) hδ)
    have h4 : g' = g := hI g' hg' g hg fun z hz => by
      have h5 := (h3 z (Finset.mem_insert_of_mem hz)).trans_le (min_le_left _ _)
      have h6 := norm_sub_le (g' z - T z) (g z - T z)
      rw [sub_sub_sub_cancel_right] at h6
      linarith [h1 z hz]
    rw [← h4, dist_eq_norm]
    exact ((h3 x (Finset.mem_insert_self x I)).trans_le (min_le_right _ _)).le
  exact h2 ▸ hg

/-- If a group of finite-rank perturbations of the identity acts nearly trivially, then the ranges
of the operators `g - 1` lie in one finite-dimensional subspace. -/
theorem ActsNearlyTrivially.exists_finiteDimensional (h : ActsNearlyTrivially G)
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) :
    ∃ F : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ ∀ g ∈ G, ∀ x, g x - x ∈ F := by
  obtain ⟨F, H, hF, -, hFH, hG⟩ := h
  have hsum : ∀ x, ∃ a ∈ F, ∃ b ∈ H, a + b = x := fun x =>
    Submodule.mem_sup.mp (hFH.sup_eq_top ▸ Submodule.mem_top)
  by_cases h1 : ∀ g ∈ G, ∀ x ∈ H, g x = x
  · refine ⟨F, hF, fun g hg x => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hsum x
    rw [map_add, h1 g hg b hb, add_sub_add_right_eq_sub]
    exact F.sub_mem ((hG g hg).1 a ha) ha
  · push Not at h1
    obtain ⟨g, hg, x, hx, hgx⟩ := h1
    obtain ⟨-, c, hc⟩ := hG g hg
    have hc1 : c - 1 ≠ 0 := fun h => hgx (by rw [hc x hx, sub_eq_zero.mp h, one_smul])
    have h2 : H ≤ ((g : X →ₗ[𝕜] X) - LinearMap.id).range := fun y hy => by
      refine ⟨(c - 1)⁻¹ • y, ?_⟩
      change g ((c - 1)⁻¹ • y) - (c - 1)⁻¹ • y = y
      have h3 : c • y - y = (c - 1) • y := by rw [sub_smul, one_smul]
      rw [map_smul, hc y hy, ← smul_sub, h3, inv_smul_smul₀ hc1]
    have h3 : FiniteDimensional 𝕜 ((g : X →ₗ[𝕜] X) - LinearMap.id).range := hf g hg
    have h4 : FiniteDimensional 𝕜 H := Submodule.finiteDimensional_of_le h2
    exact ⟨F ⊔ H, inferInstance, fun g _ x => hFH.sup_eq_top ▸ Submodule.mem_top⟩

/-- A bounded discrete group of finite-rank perturbations of the identity that acts nearly trivially
is finite. -/
theorem ActsNearlyTrivially.finite (h : ActsNearlyTrivially G) (hb : IsBoundedGroup G)
    (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) (hd : IsSOTDiscrete G) :
    (G : Set (X ≃L[𝕜] X)).Finite := by
  by_contra hinf
  have : Infinite G := (Set.not_finite.mp hinf).to_subtype
  obtain ⟨F, hF, hGF⟩ := h.exists_finiteDimensional hf
  obtain ⟨I, ε, hε, hI⟩ := exists_finset_eq_of_norm_sub_lt hb hd
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 G.one_mem)
  have : ProperSpace (I → F) := FiniteDimensional.proper_rclike 𝕜 (I → F)
  let Ψ : G → I → F := fun g x => ⟨(g : X ≃L[𝕜] X) x - x, hGF g g.2 x⟩
  have hΨ : Bornology.IsBounded (range Ψ) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨(C + 1) * ∑ x ∈ I, ‖x‖, ?_⟩
    rintro _ ⟨g, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
    have h1 : ‖(g : X ≃L[𝕜] X) (x : X)‖ ≤ C * ‖(x : X)‖ :=
      ContinuousLinearMap.le_of_opNorm_le _ (hC g g.2) x
    have h2 : ‖(x : X)‖ ≤ ∑ x ∈ I, ‖x‖ :=
      Finset.single_le_sum (fun x _ => norm_nonneg x) x.2
    change ‖(g : X ≃L[𝕜] X) (x : X) - x‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    nlinarith
  obtain ⟨t, ht, htΨ⟩ := Metric.totallyBounded_iff.mp
    (hΨ.isCompact_closure.totallyBounded.subset subset_closure) (ε / 2) (half_pos hε)
  have h1 : ∀ g : G, ∃ y : t, dist (Ψ g) y < ε / 2 := fun g => by
    obtain ⟨y, hy, hgy⟩ := mem_iUnion₂.mp (htΨ ⟨g, rfl⟩)
    exact ⟨⟨y, hy⟩, hgy⟩
  choose y hy using h1
  have : Finite t := ht.to_subtype
  obtain ⟨g, g', hne, hgg'⟩ := Finite.exists_ne_map_eq_of_infinite y
  refine hne (Subtype.ext (hI g g.2 g' g'.2 fun x hx => ?_))
  have h2 := hy g'
  rw [← hgg'] at h2
  have h3 := dist_triangle_right (Ψ g) (Ψ g') (y g)
  have h4 : dist (Ψ g ⟨x, hx⟩) (Ψ g' ⟨x, hx⟩) ≤ dist (Ψ g) (Ψ g') := dist_le_pi_dist _ _ _
  have h5 : dist (Ψ g ⟨x, hx⟩) (Ψ g' ⟨x, hx⟩) =
      ‖(g : X ≃L[𝕜] X) x - (g' : X ≃L[𝕜] X) x‖ := by
    rw [Subtype.dist_eq, dist_eq_norm]
    exact congrArg _ (sub_sub_sub_cancel_right _ _ _)
  linarith [hy g]

/-- **Spaces that contain `c₀`.** Such a space has a bounded closed group of finite-rank
perturbations of the identity that does not act nearly trivially. -/
theorem exists_not_actsNearlyTrivially (h : ContainsC0 𝕜 X) :
    ∃ G : Subgroup (X ≃L[𝕜] X), IsBoundedGroup G ∧ (∀ g ∈ G, IsFiniteRankPerturbation g) ∧
      IsSOTClosed G ∧ ¬ ActsNearlyTrivially G := by
  obtain ⟨G, hb, hf, hd, hinf⟩ := h.exists_infinite_isSOTDiscrete
  exact ⟨G, hb, hf, isSOTClosed_of_isSOTDiscrete hb hd, fun h => hinf (h.finite hb hf hd)⟩

end TruthMines.Results.NearlyTrivialGroupActions
