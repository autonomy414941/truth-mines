module

public import Mathlib.Topology.Baire.LocallyCompactRegular
public import TruthMines.Results.HereditarilyIndecomposableIsometries.InvariantSubspace
public import TruthMines.Results.HereditarilyIndecomposableIsometries.SingleIsometry

/-!
# A uniform rank bound

Let `𝒢` be a group of finite-rank isometries of a hereditarily indecomposable complex Banach space
`Y` such that the vectors lying in finite-dimensional `𝒢`-invariant subspaces are dense. Then the
ranks of `g - 1`, for `g ∈ 𝒢`, are bounded.

The closure `𝒦` of `𝒢` in the topology of pointwise convergence is compact and consists of
surjective linear isometries. Each of them is a scalar plus an operator of finite rank, so `𝒦` is a
countable union of closed sets on which this rank is bounded. By the Baire category theorem one of
them has interior points, and finitely many translates of a neighbourhood of `1` cover `𝒦`.
-/

@[expose] public section

open Module Set

namespace TruthMines.Results.HereditarilyIndecomposableIsometries

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The vector `y` lies in a finite-dimensional subspace invariant under `𝒢`. -/
def HasFiniteOrbit (𝒢 : Subgroup (Y ≃ₗᵢ[ℂ] Y)) (y : Y) : Prop :=
  ∃ U : Submodule ℂ Y, FiniteDimensional ℂ U ∧ (∀ g ∈ 𝒢, ∀ u ∈ U, g u ∈ U) ∧ y ∈ U

/-- The elements of `𝒢` as functions. -/
def functionSet (𝒢 : Subgroup (Y ≃ₗᵢ[ℂ] Y)) : Set (Y → Y) :=
  (fun g : Y ≃ₗᵢ[ℂ] Y => (g : Y → Y)) '' 𝒢

theorem totallyBounded_orbit (𝒢 : Subgroup (Y ≃ₗᵢ[ℂ] Y)) (hD : Dense {y | HasFiniteOrbit 𝒢 y})
    (y : Y) : TotallyBounded ((fun g : Y ≃ₗᵢ[ℂ] Y => g y) '' 𝒢) := by
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨d, ⟨U, hUfin, hU, hdU⟩, hd⟩ := hD.exists_dist_lt y (half_pos hε)
  have : ProperSpace U := FiniteDimensional.proper ℂ U
  have h1 : IsCompact ((Subtype.val : U → Y) '' Metric.closedBall 0 ‖d‖) :=
    (isCompact_closedBall (0 : U) ‖d‖).image continuous_subtype_val
  obtain ⟨t, ht, h2⟩ := Metric.totallyBounded_iff.mp h1.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, ht, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have h3 : g d ∈ (Subtype.val : U → Y) '' Metric.closedBall 0 ‖d‖ :=
    ⟨⟨g d, hU g hg d hdU⟩, by
      rw [mem_closedBall_zero_iff]
      exact (g.norm_map d).le, rfl⟩
  obtain ⟨z, hz, hgz⟩ := mem_iUnion₂.mp (h2 h3)
  refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
  rw [Metric.mem_ball] at hgz ⊢
  calc dist (g y) z ≤ dist (g y) (g d) + dist (g d) z := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [g.dist_map]
        exact add_lt_add hd hgz
    _ = ε := add_halves ε

/-- The closure of the group in the topology of pointwise convergence is compact. -/
theorem isCompact_closure_functionSet [CompleteSpace Y] (𝒢 : Subgroup (Y ≃ₗᵢ[ℂ] Y))
    (hD : Dense {y | HasFiniteOrbit 𝒢 y}) : IsCompact (closure (functionSet 𝒢)) := by
  let O : Y → Set Y := fun y => closure ((fun g : Y ≃ₗᵢ[ℂ] Y => g y) '' 𝒢)
  have hO : ∀ y, IsCompact (O y) := fun y =>
    (totallyBounded_orbit 𝒢 hD y).closure.isCompact_of_isClosed isClosed_closure
  have h1 : IsCompact (univ.pi O) := isCompact_univ_pi hO
  refine h1.of_isClosed_subset isClosed_closure (closure_minimal ?_ h1.isClosed)
  rintro _ ⟨g, hg, rfl⟩ y -
  exact subset_closure ⟨g, hg, rfl⟩

/-- Pointwise limits of elements of the group are surjective linear isometries. -/
theorem exists_isometryEquiv_of_mem_closure [CompleteSpace Y] (𝒢 : Subgroup (Y ≃ₗᵢ[ℂ] Y))
    (hD : Dense {y | HasFiniteOrbit 𝒢 y}) {f : Y → Y} (hf : f ∈ closure (functionSet 𝒢)) :
    ∃ S : Y ≃ₗᵢ[ℂ] Y, ∀ y, S y = f y := by
  have key : ∀ C : Set (Y → Y), IsClosed C → (∀ g ∈ 𝒢, (g : Y → Y) ∈ C) → f ∈ C := by
    intro C hC h
    refine closure_minimal ?_ hC hf
    rintro _ ⟨g, hg, rfl⟩
    exact h g hg
  have hadd : ∀ x y, f (x + y) = f x + f y := fun x y =>
    key {f | f (x + y) = f x + f y} (isClosed_eq (continuous_apply _)
      ((continuous_apply x).add (continuous_apply y))) fun g _ => map_add g x y
  have hsmul : ∀ (c : ℂ) x, f (c • x) = c • f x := fun c x =>
    key {f | f (c • x) = c • f x} (isClosed_eq (continuous_apply _)
      ((continuous_apply _).const_smul c)) fun g _ => map_smul g c x
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x =>
    key {f | ‖f x‖ = ‖x‖} (isClosed_eq (continuous_apply x).norm continuous_const)
      fun g _ => g.norm_map x
  let S : Y →ₗᵢ[ℂ] Y := ⟨⟨⟨f, hadd⟩, hsmul⟩, hnorm⟩
  have hS : Function.Surjective S := by
    have h1 : IsClosed (range S) := S.isometry.isClosedEmbedding.isClosed_range
    have h2 : {y | HasFiniteOrbit 𝒢 y} ⊆ range S := by
      rintro d ⟨U, hUfin, hU, hdU⟩
      have h3 : ∀ u ∈ U, S u ∈ U := fun u hu =>
        key {f | f u ∈ U} (U.closed_of_finiteDimensional.preimage (continuous_apply u))
          fun g hg => hU g hg u hu
      let A : U →ₗ[ℂ] U := S.toLinearMap.restrict h3
      have hA : Function.Injective A := fun u v huv =>
        Subtype.ext (S.injective (congrArg Subtype.val huv))
      obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hA ⟨d, hdU⟩
      exact ⟨u, congrArg Subtype.val hu⟩
    have h3 : range S = univ := by
      rw [← h1.closure_eq]
      exact (hD.mono h2).closure_eq
    exact range_eq_univ.mp h3
  exact ⟨LinearIsometryEquiv.ofSurjective S hS, fun y => rfl⟩

/-- The functions that differ from a unimodular scalar by an operator of rank at most `R`. -/
def rankSet (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] (R : ℕ) : Set (Y → Y) :=
  {f | ∃ c : Metric.sphere (0 : ℂ) 1, ∀ v : Fin (R + 1) → Y,
    ¬ LinearIndependent ℂ fun i => f (v i) - (c : ℂ) • v i}

theorem isClosed_rankSet (R : ℕ) : IsClosed (rankSet Y R) := by
  let C : Set (Metric.sphere (0 : ℂ) 1 × (Y → Y)) :=
    {p | ∀ v : Fin (R + 1) → Y, ¬ LinearIndependent ℂ fun i => p.2 (v i) - (p.1 : ℂ) • v i}
  have hC : IsClosed C := by
    have h1 : C = ⋂ v : Fin (R + 1) → Y,
        {p | ¬ LinearIndependent ℂ fun i => p.2 (v i) - (p.1 : ℂ) • v i} := by
      ext p
      simp [C]
    rw [h1]
    refine isClosed_iInter fun v => ?_
    have h2 : Continuous fun p : Metric.sphere (0 : ℂ) 1 × (Y → Y) =>
        fun i => p.2 (v i) - (p.1 : ℂ) • v i :=
      continuous_pi fun i => ((continuous_apply (v i)).comp continuous_snd).sub
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    exact (isOpen_setOfPred_linearIndependent (𝕜 := ℂ) (E := Y)
      (ι := Fin (R + 1))).isClosed_compl.preimage h2
  have h3 : rankSet Y R = Prod.snd '' C := by
    ext f
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨(c, f), hc, rfl⟩
    · rintro ⟨⟨c, f'⟩, hc, rfl⟩
      exact ⟨c, hc⟩
  rw [h3]
  have : CompactSpace (Metric.sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  exact isClosedMap_snd_of_compactSpace C hC

omit [NormedSpace ℂ Y] in
/-- An open set in the topology of pointwise convergence contains a basic neighbourhood of each of
its points. -/
theorem exists_finset_dist_lt {V : Set (Y → Y)} (hV : IsOpen V) {f : Y → Y} (hf : f ∈ V) :
    ∃ (I : Finset Y) (ε : ℝ), 0 < ε ∧ ∀ f', (∀ y ∈ I, dist (f' y) (f y) < ε) → f' ∈ V := by
  classical
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hV f hf
  have h1 : ∀ y ∈ I, ∃ ε > 0, Metric.ball (f y) ε ⊆ u y := fun y hy =>
    Metric.isOpen_iff.mp (hu y hy).1 _ (hu y hy).2
  choose! ε hε hball using h1
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, 1, one_pos, fun f' _ => hIu (by simp)⟩
  · refine ⟨I, I.inf' hne ε, (Finset.lt_inf'_iff hne).mpr hε, fun f' h => hIu fun y hy => ?_⟩
    exact hball y hy (Metric.mem_ball.mpr ((h y hy).trans_le (Finset.inf'_le ε hy)))

/-- An operator for which no `R + 1` values are linearly independent has rank at most `R`. -/
theorem finiteDimensional_range_of_forall (A : Y →ₗ[ℂ] Y) (R : ℕ)
    (h : ∀ v : Fin (R + 1) → Y, ¬ LinearIndependent ℂ fun i => A (v i)) :
    FiniteDimensional ℂ A.range ∧ finrank ℂ A.range ≤ R := by
  have h1 : ¬ ((R + 1 : ℕ) : Cardinal) ≤ Module.rank ℂ A.range := by
    intro h2
    obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_rank h2
    choose v hv using fun i => (w i).2
    refine h v ?_
    have h3 : (fun i => A (v i)) = A.range.subtype ∘ w := funext hv
    rw [h3]
    exact hw.map' _ (Submodule.ker_subtype _)
  rw [not_le] at h1
  have h2 : FiniteDimensional ℂ A.range :=
    Module.rank_lt_aleph0_iff.mp (h1.trans (Cardinal.natCast_lt_aleph0))
  refine ⟨h2, ?_⟩
  rw [← finrank_eq_rank, Nat.cast_lt] at h1
  exact Nat.lt_succ_iff.mp h1

theorem IsFinitary.finiteDimensional_range {g : Y ≃ₗᵢ[ℂ] Y} (hg : IsFinitary g) :
    FiniteDimensional ℂ (subOne g : Y →ₗ[ℂ] Y).range := by
  obtain ⟨M, hMfin, hM⟩ := hg
  refine Submodule.finiteDimensional_of_le (S₂ := M) ?_
  rintro _ ⟨y, rfl⟩
  exact hM y

/-- If a finite-rank isometry `g` of an infinite-dimensional space differs from a scalar by an
operator of rank at most `R`, then `g - 1` has rank at most `R`. -/
theorem finrank_range_le_of_mem_rankSet (hY : ¬ FiniteDimensional ℂ Y) {g : Y ≃ₗᵢ[ℂ] Y}
    (hg : IsFinitary g) {R : ℕ} (h : (g : Y → Y) ∈ rankSet Y R) :
    finrank ℂ (subOne g : Y →ₗ[ℂ] Y).range ≤ R := by
  obtain ⟨c, hc⟩ := h
  let A : Y →ₗ[ℂ] Y := (g.toLinearEquiv : Y →ₗ[ℂ] Y) - (c : ℂ) • LinearMap.id
  have hA : ∀ y, A y = g y - (c : ℂ) • y := fun y => rfl
  obtain ⟨h1, h2⟩ := finiteDimensional_range_of_forall A R hc
  obtain ⟨M, hMfin, hM⟩ := hg
  have hc1 : (c : ℂ) = 1 := by
    by_contra hne
    apply hY
    have h3 : (⊤ : Submodule ℂ Y) ≤ A.range ⊔ M := by
      intro y _
      have h4 : (1 - (c : ℂ)) • y ∈ A.range ⊔ M := by
        have h5 : (1 - (c : ℂ)) • y = A y - (g y - y) := by
          rw [hA, sub_smul, one_smul]; abel
        rw [h5]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨y, rfl⟩) (Submodule.mem_sup_right (hM y))
      have h6 := Submodule.smul_mem _ (1 - (c : ℂ))⁻¹ h4
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)), one_smul] at h6
    have h4 : FiniteDimensional ℂ (⊤ : Submodule ℂ Y) := Submodule.finiteDimensional_of_le h3
    exact Module.finite_def.mpr ((Submodule.fg_iff_finiteDimensional _).mpr h4)
  have h3 : (subOne g : Y →ₗ[ℂ] Y) = A := by
    ext y
    change g y - y = g y - (c : ℂ) • y
    rw [hc1, one_smul]
  rw [h3]
  exact h2

/-- **Uniform rank bound.** In a hereditarily indecomposable complex Banach space, let `𝒢` be a
group of finite-rank isometries such that the vectors in finite-dimensional `𝒢`-invariant subspaces
are dense. Then the ranks of the operators `g - 1`, for `g ∈ 𝒢`, are bounded. -/
theorem IsHereditarilyIndecomposable.exists_finrank_range_le [CompleteSpace Y]
    (hY : IsHereditarilyIndecomposable Y) (𝒢 : Subgroup (Y ≃ₗᵢ[ℂ] Y))
    (hfin : ∀ g ∈ 𝒢, IsFinitary g) (hD : Dense {y | HasFiniteOrbit 𝒢 y}) :
    ∃ R : ℕ, ∀ g ∈ 𝒢, finrank ℂ (subOne g : Y →ₗ[ℂ] Y).range ≤ R := by
  classical
  let 𝒦 : Set (Y → Y) := closure (functionSet 𝒢)
  have h𝒦 : IsCompact 𝒦 := isCompact_closure_functionSet 𝒢 hD
  have h𝒢𝒦 : ∀ g ∈ 𝒢, (g : Y → Y) ∈ 𝒦 := fun g hg => subset_closure ⟨g, hg, rfl⟩
  have : CompactSpace 𝒦 := isCompact_iff_compactSpace.mp h𝒦
  have : Nonempty 𝒦 := ⟨⟨_, h𝒢𝒦 1 𝒢.one_mem⟩⟩
  have hcover : ⋃ R : ℕ, (Subtype.val ⁻¹' rankSet Y R : Set 𝒦) = univ := by
    refine eq_univ_of_forall fun f => ?_
    obtain ⟨S, hS⟩ := exists_isometryEquiv_of_mem_closure 𝒢 hD f.2
    obtain ⟨c, hc, M, hMfin, hM⟩ := hY.exists_scalar_add_finiteRank S
    refine mem_iUnion.mpr ⟨finrank ℂ M, ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩, fun v hv => ?_⟩
    have h1 : ∀ i, f.1 (v i) - c • v i ∈ M := fun i => by
      rw [← hS]
      exact hM _
    have h2 : LinearIndependent ℂ fun i => (⟨f.1 (v i) - c • v i, h1 i⟩ : M) :=
      LinearIndependent.of_comp M.subtype hv
    have h3 := h2.fintype_card_le_finrank
    rw [Fintype.card_fin] at h3
    omega
  obtain ⟨R, f₀, hf₀⟩ := nonempty_interior_of_iUnion_of_closed
    (fun R => (isClosed_rankSet R).preimage continuous_subtype_val) hcover
  obtain ⟨V', hV'sub, hV'open, hf₀V'⟩ := mem_interior.mp hf₀
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hV'open
  obtain ⟨_, hg₀V, g₀, hg₀, rfl⟩ := mem_closure_iff.mp f₀.2 V hV hf₀V'
  obtain ⟨I, ε, hε, hI⟩ := exists_finset_dist_lt hV hg₀V
  let W : (Y → Y) → Set (Y → Y) := fun f' => {f | ∀ y ∈ I, dist (f y) (f' y) < ε}
  have hWopen : ∀ f', IsOpen (W f') := by
    intro f'
    have h1 : W f' = ⋂ y ∈ I, {f : Y → Y | dist (f y) (f' y) < ε} := by
      ext f
      simp [W]
    rw [h1]
    exact isOpen_biInter_finset fun y _ =>
      isOpen_lt ((continuous_apply y).dist continuous_const) continuous_const
  obtain ⟨t, ht𝒢, htfin, ht⟩ := h𝒦.elim_finite_subcover_image (b := (𝒢 : Set (Y ≃ₗᵢ[ℂ] Y)))
    (c := fun g => W (g : Y → Y)) (fun g _ => hWopen g) (by
      intro f hf
      obtain ⟨_, hgW, g, hg, rfl⟩ := mem_closure_iff.mp hf (W f) (hWopen f)
        (fun y _ => by rw [dist_self]; exact hε)
      exact mem_iUnion₂.mpr ⟨g, hg, fun y hy => by rw [dist_comm]; exact hgW y hy⟩)
  let ρ : (Y ≃ₗᵢ[ℂ] Y) → ℕ := fun g => finrank ℂ (subOne (g * g₀⁻¹) : Y →ₗ[ℂ] Y).range
  refine ⟨∑ g ∈ htfin.toFinset, ρ g + R, fun k hk => ?_⟩
  obtain ⟨g, hgt, hgk⟩ := mem_iUnion₂.mp (ht (h𝒢𝒦 k hk))
  have hg : g ∈ 𝒢 := ht𝒢 hgt
  let a : Y ≃ₗᵢ[ℂ] Y := g₀ * g⁻¹
  have ha : a ∈ 𝒢 := 𝒢.mul_mem hg₀ (𝒢.inv_mem hg)
  have hainv : a⁻¹ = g * g₀⁻¹ := by simp [a]
  have hak : a * k ∈ 𝒢 := 𝒢.mul_mem ha hk
  have hakV : ((a * k : Y ≃ₗᵢ[ℂ] Y) : Y → Y) ∈ V := by
    refine hI _ fun y hy => ?_
    change dist (g₀ (g.symm (k y))) (g₀ y) < ε
    rw [g₀.dist_map, ← g.dist_map, g.apply_symm_apply]
    exact hgk y hy
  have hakR : ((a * k : Y ≃ₗᵢ[ℂ] Y) : Y → Y) ∈ rankSet Y R := by
    let q : 𝒦 := ⟨((a * k : Y ≃ₗᵢ[ℂ] Y) : Y → Y), h𝒢𝒦 _ hak⟩
    have hq : q ∈ (Subtype.val ⁻¹' rankSet Y R : Set 𝒦) := hV'sub hakV
    exact hq
  have h1 := finrank_range_le_of_mem_rankSet hY.infinite (hfin _ hak) hakR
  have h2 := (hfin _ hak).finiteDimensional_range
  have h3 := (hfin _ (𝒢.inv_mem ha)).finiteDimensional_range
  have h4 : (subOne k : Y →ₗ[ℂ] Y).range ≤ (subOne a⁻¹ : Y →ₗ[ℂ] Y).range ⊔
      (subOne (a * k) : Y →ₗ[ℂ] Y).range.map (a⁻¹.toLinearEquiv : Y →ₗ[ℂ] Y) := by
    rintro _ ⟨y, rfl⟩
    have h5 : k y - y = (a⁻¹ y - y) + a⁻¹ ((a * k) y - y) := by
      rw [map_sub]
      have h6 : a⁻¹ ((a * k) y) = k y := by
        change a.symm (a (k y)) = k y
        rw [a.symm_apply_apply]
      rw [h6]; abel
    change k y - y ∈ _
    rw [h5]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨y, rfl⟩)
      (Submodule.mem_sup_right ⟨_, ⟨y, rfl⟩, rfl⟩)
  calc finrank ℂ (subOne k : Y →ₗ[ℂ] Y).range ≤ _ := Submodule.finrank_mono h4
    _ ≤ finrank ℂ (subOne a⁻¹ : Y →ₗ[ℂ] Y).range + finrank ℂ
        ((subOne (a * k) : Y →ₗ[ℂ] Y).range.map (a⁻¹.toLinearEquiv : Y →ₗ[ℂ] Y)) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ ρ g + R := by
        refine add_le_add ?_ ((Submodule.finrank_map_le _ _).trans h1)
        rw [hainv]
    _ ≤ ∑ g ∈ htfin.toFinset, ρ g + R := by
        refine Nat.add_le_add_right ?_ R
        exact Finset.single_le_sum (f := ρ) (fun _ _ => Nat.zero_le _) (htfin.mem_toFinset.mpr hgt)

end TruthMines.Results.HereditarilyIndecomposableIsometries
