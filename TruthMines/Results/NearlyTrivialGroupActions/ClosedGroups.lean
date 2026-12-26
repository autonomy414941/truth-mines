module

public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.InfiniteDiscreteGroups
public import TruthMines.Results.NearlyTrivialGroupActions.Basic
public import TruthMines.Results.NearlyTrivialGroupActions.InfiniteProducts

/-!
# Closed groups in spaces without `c₀`

Let `X` be a Banach space that contains no copy of `c₀`, and let `G` be a bounded group of
automorphisms of `X`, each the sum of a scalar and a finite-rank operator. If `G` is closed in the
group of all automorphisms of `X` for the strong operator topology, then it acts nearly trivially.

First let `G` consist of finite-rank perturbations of the identity. After renorming, the elements of
`G` are isometries. If the vectors `g x - x` with `g ∈ G` span an infinite-dimensional space, then
there are `s n ∈ G` such that `s n - 1` has rank larger than `n` and the finite sums of the
operators `s n - 1` are bounded. Since `X` does not contain `c₀`, the series `∑ (s n x - x)`
converge unconditionally. Hence some infinite product of the `s n` is an automorphism that is not
the sum of a scalar and a finite-rank operator. So `G` is not closed.

In general, the scalars belonging to the elements of `G` have modulus `1` if `X` is
infinite-dimensional, and after division by these scalars the first part applies.
-/

@[expose] public section

open Filter Module Set
open scoped Topology
open TruthMines.Results.MazurRotationFiniteRankIsometry TruthMines.Results.HereditarilyIndecomposableIsometries
open TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

namespace TruthMines.Results.NearlyTrivialGroupActions

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Bessaga–Pełczyński.** In a Banach space that contains no copy of `c₀`, every sequence with
bounded finite sums is summable. -/
theorem summable_of_norm_sum_le [CompleteSpace X] (hX : ¬ ContainsC0 𝕜 X) {x : ℕ → X} {C : ℝ}
    (hC : ∀ A : Finset ℕ, ‖∑ n ∈ A, x n‖ ≤ C) : Summable x := by
  classical
  rw [summable_iff_vanishing_norm]
  by_contra! h
  obtain ⟨ε, hε, h⟩ := h
  choose t ht hεt using h
  -- pairwise disjoint blocks with large sums
  let S : ℕ → Finset ℕ := Nat.rec ∅ fun _ S => S ∪ t S
  have hS : Monotone S := monotone_nat_of_le_succ fun n => Finset.subset_union_left
  have htS : ∀ {m n}, m < n → t (S m) ⊆ S n := fun h => Finset.subset_union_right.trans (hS h)
  have hdisj : ∀ m n, m ≠ n → Disjoint (t (S m)) (t (S n)) := by
    intro m n hmn
    rcases hmn.lt_or_gt with h | h
    · exact ((ht (S n)).mono_right (htS h)).symm
    · exact (ht (S m)).mono_right (htS h)
  refine hX (containsC0_of_norm_sum_le (x := fun n => ∑ i ∈ t (S n), x i) (C := C) hε
    (fun A => ?_) fun n => hεt (S n))
  rw [← Finset.sum_biUnion fun m _ n _ hmn => hdisj m n hmn]
  exact hC _

/-- The moved space of a group of isometries is finite-dimensional if the real span of the vectors
`g y - y` is finite-dimensional. -/
theorem finiteDimensional_movedSpace_of_map {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {𝒢 : Subgroup (E ≃ₗᵢ[𝕜] E)}
    (h : FiniteDimensional ℝ (movedSpace (𝒢.map realIsometry))) :
    FiniteDimensional 𝕜 (movedSpace 𝒢) := by
  obtain ⟨t, ht⟩ := (Submodule.fg_iff_finiteDimensional _).mpr h
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span 𝕜 (t : Set E)) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, hg, y, rfl⟩
  have h1 : g y - y ∈ Submodule.span ℝ (t : Set E) := by
    rw [ht]
    exact sub_mem_movedSpace (Subgroup.mem_map_of_mem realIsometry hg) y
  exact Submodule.span_le_restrictScalars ℝ 𝕜 (t : Set E) h1

/-- Let `G` be a bounded group of finite-rank perturbations of the identity in a Banach space that
contains no copy of `c₀`. Either `G` acts nearly trivially, and trivially on the second summand, or
some automorphism `T` is the pointwise limit of a sequence in `G` although `T` is not the sum of a
scalar and a finite-rank operator. -/
theorem exists_isCompl_or_exists_tendsto [CompleteSpace X] (hX : ¬ ContainsC0 𝕜 X)
    {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G) (hf : ∀ g ∈ G, IsFiniteRankPerturbation g) :
    (∃ F H : Submodule 𝕜 X, FiniteDimensional 𝕜 F ∧ IsClosed (H : Set X) ∧ IsCompl F H ∧
      ∀ g ∈ G, (∀ x ∈ F, g x ∈ F) ∧ ∀ x ∈ H, g x = x) ∨
    ∃ (g : ℕ → X ≃L[𝕜] X) (T : X ≃L[𝕜] X), (∀ n, g n ∈ G) ∧
      (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (T x))) ∧ ¬ IsScalarPlusFiniteRank T := by
  obtain ⟨E, _, _, φ, hφ⟩ := hb.exists_isometric_model
  let 𝒢 := inducedGroup φ G
  by_cases h𝒢 : FiniteDimensional 𝕜 (movedSpace 𝒢)
  · obtain ⟨F, H, hF, -, hG⟩ := exists_isCompl_of_finiteDimensional_movedSpace hf hφ
    exact Or.inl ⟨F, H, hF, hG⟩
  right
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := isScalarTower_restrictScalars 𝕜 E
  have : CompleteSpace E :=
    (completeSpace_congr (e := φ.toEquiv) φ.isUniformEmbedding).mp inferInstance
  obtain ⟨s, hs, hsfix⟩ := exists_almostFixesRanges_lt_moveRank (𝒢.map realIsometry)
    (fun _ hh => isFiniteRankIsometry_of_mem_map hf hh)
    fun h => h𝒢 (finiteDimensional_movedSpace_of_map h)
  have hsum : ∀ y, Summable fun n => s n y - y := by
    intro y
    have h1 : Summable fun n => φ.symm (s n y - y) := by
      refine summable_of_norm_sum_le hX (C := ‖(φ.symm : E →L[𝕜] X)‖ * (4 * ‖y‖)) fun A => ?_
      rw [← map_sum]
      exact ((φ.symm : E →L[𝕜] X).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hsfix.norm_sum_sub_le A y) (norm_nonneg _))
    exact (h1.map φ φ.continuous).congr fun n => φ.apply_symm_apply _
  obtain ⟨A, h, hh, hhfin⟩ :=
    exists_tendsto_not_finiteDimensional_range 𝕜 hsfix hsum fun n => (hs n).2
  have hprod : ∀ n, ∃ g ∈ G, ∀ x, partialProduct s A n (φ x) = φ (g x) := fun n => by
    obtain ⟨k, ⟨g, hg, hk⟩, hks⟩ := partialProduct_mem (fun n => (hs n).1) A n
    exact ⟨g, hg, fun x => by rw [← hks]; exact hk x⟩
  choose g hgG hg using hprod
  -- the infinite product `h` is linear over `𝕜`
  have hsmul : ∀ (c : 𝕜) y, h (c • y) = c • h y := by
    intro c y
    obtain ⟨x, rfl⟩ := φ.surjective y
    refine tendsto_nhds_unique (hh (c • φ x)) (((hh (φ x)).const_smul c).congr fun n => ?_)
    rw [← map_smul φ, hg, hg, map_smul, map_smul]
  let k : E ≃ₗᵢ[𝕜] E :=
    { toLinearEquiv := { h.toLinearEquiv with map_smul' := hsmul }
      norm_map' := h.norm_map }
  let T : X ≃L[𝕜] X := (φ.trans k.toContinuousLinearEquiv).trans φ.symm
  have hT : ∀ x, h (φ x) = φ (T x) := fun x => (φ.apply_symm_apply (h (φ x))).symm
  refine ⟨g, T, hgG, fun x => ?_, fun ⟨c, hc⟩ => hhfin c ?_⟩
  · refine ((φ.symm.continuous.tendsto _).comp (hh (φ x))).congr fun n => ?_
    change φ.symm (partialProduct s A n (φ x)) = g n x
    rw [hg, φ.symm_apply_apply]
  · let M : Submodule 𝕜 E :=
      ((T : X →ₗ[𝕜] X) - c • LinearMap.id).range.map (φ : X →ₗ[𝕜] E)
    have hM : FiniteDimensional ℝ (M.restrictScalars ℝ) := Module.Finite.trans (R := ℝ) 𝕜 M
    refine Submodule.finiteDimensional_of_le (S₂ := M.restrictScalars ℝ) ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := φ.surjective y
    refine ⟨T x - c • x, ⟨x, rfl⟩, ?_⟩
    change φ (T x - c • x) = h (φ x) - c • φ x
    rw [hT, map_sub, map_smul]

/-- The group of all automorphisms of `X` that are finite-rank perturbations of the identity. -/
def finiteRankGroup (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Subgroup (X ≃L[𝕜] X) where
  carrier := {T | IsFiniteRankPerturbation T}
  one_mem' := by
    have h : ((1 : X ≃L[𝕜] X) : X →ₗ[𝕜] X) - LinearMap.id = 0 := by
      ext x
      exact sub_self x
    change FiniteDimensional 𝕜 (((1 : X ≃L[𝕜] X) : X →ₗ[𝕜] X) - LinearMap.id).range
    rw [h, LinearMap.range_zero]
    infer_instance
  mul_mem' := by
    intro S T hS hT
    have hS' : FiniteDimensional 𝕜 ((S : X →ₗ[𝕜] X) - LinearMap.id).range := hS
    have hT' : FiniteDimensional 𝕜 ((T : X →ₗ[𝕜] X) - LinearMap.id).range := hT
    refine Submodule.finiteDimensional_of_le (S₂ := ((S : X →ₗ[𝕜] X) - LinearMap.id).range ⊔
      ((T : X →ₗ[𝕜] X) - LinearMap.id).range) ?_
    rintro _ ⟨x, rfl⟩
    have h : S (T x) - x = (S (T x) - T x) + (T x - x) := by abel
    change S (T x) - x ∈ _
    rw [h]
    exact Submodule.add_mem_sup ⟨T x, rfl⟩ ⟨x, rfl⟩
  inv_mem' := by
    intro T hT
    have hT' : FiniteDimensional 𝕜 ((T : X →ₗ[𝕜] X) - LinearMap.id).range := hT
    refine Submodule.finiteDimensional_of_le (S₂ := ((T : X →ₗ[𝕜] X) - LinearMap.id).range) ?_
    rintro _ ⟨x, rfl⟩
    have h : T.symm x - x = -(T (T.symm x) - T.symm x) := by rw [T.apply_symm_apply, neg_sub]
    change T.symm x - x ∈ _
    rw [h]
    exact Submodule.neg_mem _ ⟨T.symm x, rfl⟩

/-- The group of all multiples `c • g` of elements `g` of `G` by scalars `c` of modulus `1`. -/
def unimodularMultiples (G : Subgroup (X ≃L[𝕜] X)) : Subgroup (X ≃L[𝕜] X) where
  carrier := {T | ∃ c : 𝕜, ‖c‖ = 1 ∧ ∃ g ∈ G, ∀ x, T x = c • g x}
  one_mem' := ⟨1, norm_one, 1, G.one_mem, fun x => (one_smul 𝕜 x).symm⟩
  mul_mem' := by
    rintro S T ⟨c, hc, g, hg, hS⟩ ⟨d, hd, k, hk, hT⟩
    refine ⟨c * d, by rw [norm_mul, hc, hd, one_mul], g * k, G.mul_mem hg hk, fun x => ?_⟩
    change S (T x) = (c * d) • g (k x)
    rw [hS, hT, map_smul, smul_smul]
  inv_mem' := by
    rintro T ⟨c, hc, g, hg, hT⟩
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    refine ⟨c⁻¹, by rw [norm_inv, hc, inv_one], g⁻¹, G.inv_mem hg, fun x => ?_⟩
    change T.symm x = c⁻¹ • g.symm x
    rw [T.symm_apply_eq, hT, map_smul, g.apply_symm_apply, smul_inv_smul₀ hc0]

theorem isBoundedGroup_unimodularMultiples {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G) :
    IsBoundedGroup (unimodularMultiples G) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, ?_⟩
  rintro T ⟨c, hc, g, hg, hT⟩
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC g hg)) fun x => ?_
  change ‖T x‖ ≤ _
  rw [hT, norm_smul, hc, one_mul]
  exact ContinuousLinearMap.le_of_opNorm_le _ (hC g hg) x

/-- If an element `g` of a bounded group on an infinite-dimensional space is the sum of a scalar `c`
and a finite-rank operator, then `c` has modulus `1`. -/
theorem norm_eq_one_of_finiteDimensional_range (hXfin : ¬ FiniteDimensional 𝕜 X)
    {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G) {g : X ≃L[𝕜] X} (hg : g ∈ G) {c : 𝕜}
    (hc : FiniteDimensional 𝕜 ((g : X →ₗ[𝕜] X) - c • LinearMap.id).range) : ‖c‖ = 1 := by
  obtain ⟨E, _, _, φ, hφ⟩ := hb.exists_isometric_model
  let D : X →ₗ[𝕜] X := (g : X →ₗ[𝕜] X) - c • LinearMap.id
  obtain ⟨x, hx, hx0⟩ : ∃ x, D x = 0 ∧ x ≠ 0 := by
    by_contra! hcon
    exact hXfin (Module.Finite.of_injective D.rangeRestrict ((injective_iff_map_eq_zero _).mpr
      fun x hx => hcon x (congrArg Subtype.val hx)))
  have h1 : g x = c • x := sub_eq_zero.mp hx
  have h2 := hφ g hg x
  rw [h1, map_smul, norm_smul] at h2
  exact (mul_eq_right₀ (norm_ne_zero_iff.mpr (φ.map_ne_zero_iff.mpr hx0))).mp h2

/-- **Closed groups.** Let `G` be a bounded group of automorphisms of a Banach space that contains
no copy of `c₀`. If `G` is closed in the strong operator topology and every element of `G` is the
sum of a scalar and a finite-rank operator, then `G` acts nearly trivially. -/
theorem actsNearlyTrivially_of_not_containsC0 [CompleteSpace X] (hX : ¬ ContainsC0 𝕜 X)
    {G : Subgroup (X ≃L[𝕜] X)} (hb : IsBoundedGroup G) (hcl : IsSOTClosed G)
    (hf : ∀ g ∈ G, IsScalarPlusFiniteRank g) : ActsNearlyTrivially G := by
  by_cases hXfin : FiniteDimensional 𝕜 X
  · refine ⟨⊤, ⊥, inferInstance, isClosed_singleton, isCompl_top_bot, fun g _ =>
      ⟨fun _ _ => Submodule.mem_top, 1, fun x hx => ?_⟩⟩
    rw [(Submodule.mem_bot 𝕜).mp hx, map_zero, smul_zero]
  rcases exists_isCompl_or_exists_tendsto hX (G := unimodularMultiples G ⊓ finiteRankGroup 𝕜 X)
    (by
      obtain ⟨C, hC⟩ := isBoundedGroup_unimodularMultiples hb
      exact ⟨C, fun g hg => hC g hg.1⟩) (fun g hg => hg.2) with
    ⟨F, H, hF, hH, hFH, hG⟩ | ⟨g, T, hg, hgT, hT⟩
  · refine ⟨F, H, hF, hH, hFH, fun g hg => ?_⟩
    obtain ⟨c, hc⟩ := hf g hg
    have hc1 := norm_eq_one_of_finiteDimensional_range hXfin hb hg hc
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc1]; exact one_ne_zero)
    let T : X ≃L[𝕜] X := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc0)⁻¹ * g
    have hT : ∀ x, T x = c⁻¹ • g x := fun x => rfl
    have hgT : ∀ x, g x = c • T x := fun x => by rw [hT, smul_inv_smul₀ hc0]
    have hTG : T ∈ unimodularMultiples G ⊓ finiteRankGroup 𝕜 X := by
      refine ⟨⟨c⁻¹, by rw [norm_inv, hc1, inv_one], g, hg, hT⟩,
        Submodule.finiteDimensional_of_le
          (S₂ := ((g : X →ₗ[𝕜] X) - c • LinearMap.id).range) ?_⟩
      rintro _ ⟨x, rfl⟩
      refine ⟨c⁻¹ • x, ?_⟩
      change g (c⁻¹ • x) - c • c⁻¹ • x = T x - x
      rw [map_smul, hT, smul_inv_smul₀ hc0]
    refine ⟨fun x hx => ?_, c, fun x hx => ?_⟩
    · rw [hgT]
      exact F.smul_mem c ((hG T hTG).1 x hx)
    · rw [hgT, (hG T hTG).2 x hx]
  · exfalso
    choose c hc k hk hgk using fun n => (hg n).1
    obtain ⟨a, ha, ψ, hψ, hca⟩ :=
      (isCompact_sphere (0 : 𝕜) 1).tendsto_subseq fun n => mem_sphere_zero_iff_norm.mpr (hc n)
    have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by
      rw [mem_sphere_zero_iff_norm.mp ha]
      exact one_ne_zero)
    have hc0 : ∀ n, c n ≠ 0 := fun n => norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    let S : X ≃L[𝕜] X := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha0)⁻¹ * T
    have hS : ∀ x, S x = a⁻¹ • T x := fun x => rfl
    have hSG : S ∈ G := by
      refine hcl S (mem_closure_of_tendsto (f := fun n => (k (ψ n) : X → X)) (b := atTop)
        (tendsto_pi_nhds.mpr fun x => ?_)
        (Eventually.of_forall fun n => ⟨k (ψ n), hk (ψ n), rfl⟩))
      refine ((hca.inv₀ ha0).smul ((hgT x).comp hψ.tendsto_atTop)).congr fun n => ?_
      change (c (ψ n))⁻¹ • g (ψ n) x = k (ψ n) x
      rw [hgk, inv_smul_smul₀ (hc0 _)]
    obtain ⟨d, hd⟩ := hf S hSG
    refine hT ⟨a * d, Submodule.finiteDimensional_of_le
      (S₂ := ((S : X →ₗ[𝕜] X) - d • LinearMap.id).range) ?_⟩
    rintro _ ⟨x, rfl⟩
    refine ⟨a • x, ?_⟩
    change S (a • x) - d • a • x = T x - (a * d) • x
    rw [map_smul, hS, smul_inv_smul₀ ha0, smul_smul, mul_comm d a]

end TruthMines.Results.NearlyTrivialGroupActions
