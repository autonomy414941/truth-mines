module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.InvariantForm
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.Finiteness.Finsupp
public import TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations.RankGrowth
public import TruthMines.Results.HereditarilyIndecomposableIsometries.MovedSpaceDimension

/-!
# Convergent sequences in groups of finite-rank isometries

Let `𝒢` be a group of isometries of a real normed space `E`, each a finite-rank perturbation of the
identity, such that the span of the vectors `g x - x` with `g ∈ 𝒢` is infinite-dimensional. Then
`𝒢` contains elements `Γ 0, Γ 1, …` such that `Γ n - 1` has rank at least `n`, and which converge,
along an ultrafilter, on every vector of the form `Γ m x - x`.

If all vectors `T x - x` with `T ∈ 𝒢` lie in finite-dimensional invariant subspaces, then elements
of large rank exist by averaging, and every sequence in `𝒢` converges on these vectors. Otherwise
some `T ∈ 𝒢` moves a vector out of the union of these subspaces. There is a finite-dimensional
invariant subspace `U` such that in `E ⧸ U` the range of the operator induced by `T - 1` contains no
nonzero vector with a finite-dimensional orbit. The theorem on the growth of the rank, applied in
`E ⧸ U`, gives the sequence `Γ n`. On the vectors `Γ m x - x` it converges to the identity modulo
`U`, and the components in `U` stay bounded.
-/

@[expose] public section

open Filter Module Set
open scoped Topology
open TruthMines.Core.Analysis.FiniteDimensionalIsometry TruthMines.Results.HereditarilyIndecomposableIsometries

namespace TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded sequence in a finite-dimensional subspace converges along every ultrafilter. -/
theorem exists_tendsto_of_norm_le (U : Submodule ℝ E) [FiniteDimensional ℝ U] (𝒰 : Ultrafilter ℕ)
    {u : ℕ → E} (hu : ∀ n, u n ∈ U) {R : ℝ} (hR : ∀ n, ‖u n‖ ≤ R) : ∃ y, Tendsto u 𝒰 (𝓝 y) := by
  have : ProperSpace U := FiniteDimensional.proper ℝ U
  let v : ℕ → U := fun n => ⟨u n, hu n⟩
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : U) R).ultrafilter_le_nhds (𝒰.map v) (by
    rw [le_principal_iff]
    exact mem_map.mpr (univ_mem' fun n => by simpa [v] using hR n))
  exact ⟨y, (continuous_subtype_val.tendsto y).comp (show Tendsto v 𝒰 (𝓝 y) from hy)⟩

/-- The union of the finite-dimensional subspaces invariant under `𝒢`. -/
def finiteDimOrbitSpace (𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E)) : Submodule ℝ E where
  carrier := {z | ∃ U : Submodule ℝ E, FiniteDimensional ℝ U ∧ (∀ g ∈ 𝒢, ∀ u ∈ U, g u ∈ U) ∧ z ∈ U}
  zero_mem' := ⟨⊥, inferInstance, fun g _ u hu => by
    rw [Submodule.mem_bot] at hu ⊢
    rw [hu, map_zero], Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨U, hUfin, hU, hx⟩ ⟨W, hWfin, hW, hy⟩
    refine ⟨U ⊔ W, inferInstance, fun g hg u hu => ?_, Submodule.add_mem_sup hx hy⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    rw [map_add]
    exact Submodule.add_mem_sup (hU g hg a ha) (hW g hg b hb)
  smul_mem' := by
    rintro c x ⟨U, hUfin, hU, hx⟩
    exact ⟨U, hUfin, hU, U.smul_mem c hx⟩

theorem mem_finiteDimOrbitSpace_of_span {𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E)} {z : E}
    (h : FiniteDimensional ℝ (Submodule.span ℝ ((fun g : E ≃ₗᵢ[ℝ] E => g z) '' 𝒢))) :
    z ∈ finiteDimOrbitSpace 𝒢 := by
  let O : Submodule ℝ E := Submodule.span ℝ ((fun g : E ≃ₗᵢ[ℝ] E => g z) '' 𝒢)
  refine ⟨O, h, fun g hg => ?_, Submodule.subset_span ⟨1, 𝒢.one_mem, rfl⟩⟩
  have h1 : O ≤ O.comap (g.toLinearEquiv : E →ₗ[ℝ] E) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g', hg', rfl⟩
    exact Submodule.subset_span ⟨g * g', 𝒢.mul_mem hg hg', rfl⟩
  exact fun u hu => h1 hu

/-- A finite-dimensional subspace of `finiteDimOrbitSpace 𝒢` lies in a finite-dimensional invariant
subspace. -/
theorem exists_invariant_of_fg {𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E)} {N : Submodule ℝ E} (hN : N.FG)
    (h : N ≤ finiteDimOrbitSpace 𝒢) :
    ∃ U : Submodule ℝ E, FiniteDimensional ℝ U ∧ (∀ g ∈ 𝒢, ∀ u ∈ U, g u ∈ U) ∧ N ≤ U := by
  induction N, hN using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨U, hUfin, hU, hx⟩ := h (Submodule.mem_span_singleton_self x)
    exact ⟨U, hUfin, hU, (Submodule.span_singleton_le_iff_mem x U).mpr hx⟩
  | sup N₁ N₂ _ _ ih₁ ih₂ =>
    obtain ⟨U, hUfin, hU, h₁⟩ := ih₁ (le_sup_left.trans h)
    obtain ⟨W, hWfin, hW, h₂⟩ := ih₂ (le_sup_right.trans h)
    refine ⟨U ⊔ W, inferInstance, fun g hg u hu => ?_, sup_le_sup h₁ h₂⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    rw [map_add]
    exact Submodule.add_mem_sup (hU g hg a ha) (hW g hg b hb)

/-- A vector with a finite-dimensional orbit modulo a finite-dimensional invariant subspace has a
finite-dimensional orbit. -/
theorem mem_finiteDimOrbitSpace_of_mkQ {𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E)} {U : Submodule ℝ E}
    [FiniteDimensional ℝ U] [IsClosed (U : Set E)] (hU : ∀ g ∈ 𝒢, ∀ u ∈ U, g u ∈ U) {x : E}
    (h : U.mkQ x ∈ finiteDimOrbitSpace (quotientGroup U 𝒢)) : x ∈ finiteDimOrbitSpace 𝒢 := by
  obtain ⟨W, hWfin, hW, hxW⟩ := h
  refine ⟨W.comap U.mkQ, ?_, fun g hg u hu => ?_, hxW⟩
  · rw [← Submodule.fg_iff_finiteDimensional]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker U.mkQ ?_ ?_
    · exact (Submodule.fg_iff_finiteDimensional _).mpr
        (Submodule.finiteDimensional_of_le (Submodule.map_comap_le U.mkQ W))
    · rw [Submodule.ker_mkQ]
      exact (Submodule.fg_iff_finiteDimensional _).mpr
        (Submodule.finiteDimensional_of_le (inf_le_right : W.comap U.mkQ ⊓ U ≤ U))
  · obtain ⟨h, hh, hhg⟩ := exists_mem_quotientGroup hU hg
    change U.mkQ (g u) ∈ W
    rw [← hhg]
    exact hW h hh _ hu

/-- A bounded sequence that tends to zero modulo a finite-dimensional subspace converges along
every nonprincipal ultrafilter on `ℕ`. -/
theorem exists_tendsto_of_tendsto_mkQ (U : Submodule ℝ E) [FiniteDimensional ℝ U]
    [IsClosed (U : Set E)] {v : ℕ → E} {R : ℝ} (hR : ∀ n, ‖v n‖ ≤ R)
    (hv : Tendsto (fun n => ‖(U.mkQ (v n) : E ⧸ U)‖) atTop (𝓝 0)) :
    ∃ y, Tendsto v (hyperfilter ℕ) (𝓝 y) := by
  have hpow : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose e he hen using fun n => Submodule.Quotient.norm_mk_lt (U.mkQ (v n))
    (ε := (1 / 2) ^ n) (by positivity)
  have he0 : Tendsto e atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hen n).le) (by simpa using hv.add hpow)
  have hu : ∀ n, v n - e n ∈ U := fun n => (Submodule.Quotient.eq U).mp (he n).symm
  obtain ⟨y, hy⟩ := exists_tendsto_of_norm_le U (hyperfilter ℕ) hu (R := R + (R + 1)) fun n => by
    have h1 : ‖(U.mkQ (v n) : E ⧸ U)‖ ≤ ‖v n‖ := Submodule.Quotient.norm_mk_le U (v n)
    have h2 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 := (hen n).le
    have h4 := hR n
    refine (norm_sub_le _ _).trans ?_
    linarith
  refine ⟨y + 0, (hy.add (he0.mono_left Nat.hyperfilter_le_atTop)).congr fun n => ?_⟩
  abel

/-- If some element of `𝒢` moves a vector by an amount that lies in no finite-dimensional invariant
subspace, then `𝒢` contains a sequence of unbounded rank that converges as required. -/
theorem exists_convergent_of_notMem (𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E))
    (hfin : ∀ g ∈ 𝒢, IsFiniteRankIsometry g) {T : E ≃ₗᵢ[ℝ] E} (hT : T ∈ 𝒢) {x₀ : E}
    (hx₀ : T x₀ - x₀ ∉ finiteDimOrbitSpace 𝒢) :
    ∃ Γ : ℕ → E ≃ₗᵢ[ℝ] E, (∀ n, Γ n ∈ 𝒢 ∧ n ≤ moveRank (Γ n)) ∧
      ∀ m x, ∃ y, Tendsto (fun n => Γ n (Γ m x - x)) (hyperfilter ℕ) (𝓝 y) := by
  have hDfin := finiteDimensional_range_displacement (hfin T hT)
  have hNfin : FiniteDimensional ℝ
      ((displacement T).range ⊓ finiteDimOrbitSpace 𝒢 : Submodule ℝ E) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨U, hUfin, hU, hNU⟩ := exists_invariant_of_fg
    ((Submodule.fg_iff_finiteDimensional _).mpr hNfin) (inf_le_right (a := (displacement T).range))
  have hUcl : IsClosed (U : Set E) := U.closed_of_finiteDimensional
  have h𝒬fin : ∀ h ∈ quotientGroup U 𝒢, IsFiniteRankIsometry h := by
    rintro h ⟨g, hg, hh⟩
    obtain ⟨N, hNfin, hN⟩ := hfin g hg
    refine ⟨N.map U.mkQ, inferInstance, fun q => ?_⟩
    obtain ⟨x, rfl⟩ := U.mkQ_surjective q
    rw [hh, ← map_sub]
    exact ⟨_, hN x, rfl⟩
  obtain ⟨S, hS, hST⟩ := exists_mem_quotientGroup hU hT
  have hS1 : S ≠ 1 := by
    rintro rfl
    have h1 : U.mkQ (T x₀ - x₀) = 0 := by
      rw [map_sub, ← hST]
      exact sub_self _
    exact hx₀ ⟨U, hUfin, hU, (Submodule.Quotient.mk_eq_zero U).mp h1⟩
  obtain ⟨g, D, hg, hgD⟩ := exists_seq_le_moveRank (quotientGroup U 𝒢) h𝒬fin hS hS1 fun q hO => by
    obtain ⟨x, rfl⟩ := U.mkQ_surjective q
    rw [hST, ← map_sub] at hO
    have h1 : T x - x ∈ finiteDimOrbitSpace 𝒢 :=
      mem_finiteDimOrbitSpace_of_mkQ hU (mem_finiteDimOrbitSpace_of_span hO)
    have h2 : U.mkQ (T x - x) = 0 :=
      (Submodule.Quotient.mk_eq_zero U).mpr (hNU ⟨⟨x, rfl⟩, h1⟩)
    rw [hST]
    rwa [map_sub, sub_eq_zero] at h2
  choose Γ hΓ𝒢 hΓ using fun n => (hg n).1
  refine ⟨Γ, fun n => ⟨hΓ𝒢 n, (hg n).2.2.trans ?_⟩, fun m x => ?_⟩
  · have h1 : (displacement (g n)).range = (displacement (Γ n)).range.map U.mkQ := by
      ext q
      constructor
      · rintro ⟨q, rfl⟩
        obtain ⟨x, rfl⟩ := U.mkQ_surjective q
        exact ⟨_, ⟨x, rfl⟩, by rw [displacement_apply, displacement_apply, map_sub, hΓ]⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨U.mkQ x, by rw [displacement_apply, displacement_apply, map_sub, hΓ]⟩
    have h2 := finiteDimensional_range_displacement (hfin _ (hΓ𝒢 n))
    change finrank ℝ (displacement (g n)).range ≤ finrank ℝ (displacement (Γ n)).range
    rw [h1]
    exact Submodule.finrank_map_le _ _
  · let z : E := Γ m x - x
    have hz : U.mkQ z ∈ D := by
      have h1 := (hg m).2.1 (U.mkQ x)
      rwa [hΓ, ← map_sub] at h1
    obtain ⟨y, hy⟩ := exists_tendsto_of_tendsto_mkQ U (v := fun n => Γ n z - z) (R := 2 * ‖z‖)
      (fun n => by
        refine (norm_sub_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map, two_mul]) (by
      refine (tendsto_iff_norm_sub_tendsto_zero.mp (hgD _ hz)).congr fun n => ?_
      rw [hΓ, ← map_sub])
    refine ⟨y + z, (hy.add_const z).congr fun n => ?_⟩
    exact sub_add_cancel _ _

/-- **Convergent sequences.** Let `𝒢` be a group of finite-rank isometries of a real normed space
such that the vectors `g x - x` with `g ∈ 𝒢` span an infinite-dimensional space. Then `𝒢` contains
elements `Γ 0, Γ 1, …` such that `Γ n - 1` has rank at least `n`, and which converge along an
ultrafilter on every vector `Γ m x - x`. -/
theorem exists_convergent_sequence (𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E))
    (hfin : ∀ g ∈ 𝒢, IsFiniteRankIsometry g) (hinf : ¬ FiniteDimensional ℝ (movedSpace 𝒢)) :
    ∃ Γ : ℕ → E ≃ₗᵢ[ℝ] E, (∀ n, Γ n ∈ 𝒢 ∧ n ≤ moveRank (Γ n)) ∧
      ∀ m x, ∃ y, Tendsto (fun n => Γ n (Γ m x - x)) (hyperfilter ℕ) (𝓝 y) := by
  by_cases h : movedSpace 𝒢 ≤ finiteDimOrbitSpace 𝒢
  · have hrank : ∀ n : ℕ, ∃ g ∈ 𝒢, 2 * n ≤ 2 * moveRank g := fun n =>
      exists_le_two_mul_finrank_range 𝒢 hfin (Cardinal.natCast_le_aleph0.trans
        (not_lt.mp fun h1 => hinf (Module.rank_lt_aleph0_iff.mp h1)))
    choose Γ hΓ𝒢 hΓ using hrank
    refine ⟨Γ, fun n => ⟨hΓ𝒢 n, by linarith [hΓ n]⟩, fun m x => ?_⟩
    obtain ⟨U, hUfin, hU, hxU⟩ := h (sub_mem_movedSpace (hΓ𝒢 m) x)
    exact exists_tendsto_of_norm_le U _ (fun n => hU _ (hΓ𝒢 n) _ hxU)
      fun n => (LinearIsometryEquiv.norm_map _ _).le
  · obtain ⟨T, hT, x₀, hx₀⟩ : ∃ T ∈ 𝒢, ∃ x, T x - x ∉ finiteDimOrbitSpace 𝒢 := by
      by_contra! hcon
      refine h (Submodule.span_le.mpr ?_)
      rintro _ ⟨g, hg, x, rfl⟩
      exact hcon g hg x
    exact exists_convergent_of_notMem 𝒢 hfin hT hx₀

end TruthMines.Results.DiscreteGroupsOfFiniteRankPerturbations
