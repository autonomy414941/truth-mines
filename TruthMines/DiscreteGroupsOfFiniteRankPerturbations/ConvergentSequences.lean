module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.Finiteness.Finsupp
public import TruthMines.HereditarilyIndecomposableIsometries.InducedActions

/-!
# Convergent sequences in groups of finite-rank isometries

Let `𝒢` be an infinite group of isometries of a real normed space `E`, each a finite-rank
perturbation of the identity. Then `𝒢` contains distinct elements `Γ 0, Γ 1, …` that converge, along
an ultrafilter, on every vector of the form `Γ m x - x`.

If all vectors `T x - x` with `T ∈ 𝒢` lie in finite-dimensional invariant subspaces, then any
sequence of distinct elements works. Otherwise some `T ∈ 𝒢` moves a vector out of the union of these
subspaces. There is a finite-dimensional invariant subspace `U` such that in `E ⧸ U` the range of
the operator induced by `T - 1` contains no nonzero vector with a finite-dimensional orbit. Hence
`T` has conjugates `Γ n` such that the projections onto the ranges of the operators induced by
`Γ n - 1` are almost orthogonal. On the vectors `Γ m x - x`, the sequence `Γ n` converges to the
identity modulo `U`, and the components in `U` stay bounded.
-/

@[expose] public section

open Filter Module Set
open scoped Topology
open TruthMines.MazurRotationFiniteRankIsometry TruthMines.HereditarilyIndecomposableIsometries

namespace TruthMines.DiscreteGroupsOfFiniteRankPerturbations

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

/-- If some element of `𝒢` moves a vector by an amount that lies in no finite-dimensional invariant
subspace, then suitable conjugates of it form a sequence as required. -/
theorem exists_convergent_of_notMem (𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E))
    (hfin : ∀ g ∈ 𝒢, IsFiniteRankIsometry g) {T : E ≃ₗᵢ[ℝ] E} (hT : T ∈ 𝒢) {x₀ : E}
    (hx₀ : T x₀ - x₀ ∉ finiteDimOrbitSpace 𝒢) :
    ∃ Γ : ℕ → E ≃ₗᵢ[ℝ] E, Function.Injective Γ ∧ (∀ n, Γ n ∈ 𝒢) ∧
      ∀ m x, ∃ y, Tendsto (fun n => Γ n (Γ m x - x)) (hyperfilter ℕ) (𝓝 y) := by
  classical
  obtain ⟨M, hMfin, hM⟩ := hfin T hT
  let D : E →ₗ[ℝ] E := (T.toLinearEquiv : E →ₗ[ℝ] E) - LinearMap.id
  have hDM : D.range ≤ M := by
    rintro _ ⟨x, rfl⟩
    exact hM x
  have hNfin : FiniteDimensional ℝ (D.range ⊓ finiteDimOrbitSpace 𝒢 : Submodule ℝ E) :=
    Submodule.finiteDimensional_of_le (inf_le_left.trans hDM)
  obtain ⟨U, hUfin, hU, hNU⟩ := exists_invariant_of_fg
    ((Submodule.fg_iff_finiteDimensional _).mpr hNfin) (inf_le_right (a := D.range))
  have hUcl : IsClosed (U : Set E) := U.closed_of_finiteDimensional
  have hx₀U : T x₀ - x₀ ∉ U := fun h => hx₀ ⟨U, hUfin, hU, h⟩
  let 𝒬 : Subgroup ((E ⧸ U) ≃ₗᵢ[ℝ] (E ⧸ U)) := quotientGroup U 𝒢
  have h𝒬fin : ∀ h ∈ 𝒬, IsFiniteRankIsometry h := by
    rintro h ⟨g, hg, hh⟩
    obtain ⟨N, hNfin, hN⟩ := hfin g hg
    refine ⟨N.map U.mkQ, inferInstance, fun q => ?_⟩
    obtain ⟨x, rfl⟩ := U.mkQ_surjective q
    rw [hh, ← map_sub]
    exact ⟨_, hN x, rfl⟩
  obtain ⟨S, hS, hST⟩ := exists_mem_quotientGroup hU hT
  obtain ⟨K, hKfin, hK⟩ := h𝒬fin S hS
  obtain ⟨P, hP⟩ := exists_isMovingProjection S K hK
  have horb : ∀ q, q ≠ 0 → P q = q → ¬ FiniteDimensional ℝ
      (Submodule.span ℝ ((fun h : (E ⧸ U) ≃ₗᵢ[ℝ] (E ⧸ U) => h q) '' 𝒬)) := by
    intro q hq hPq hO
    obtain ⟨p, hp⟩ := hP.mem_range q
    obtain ⟨x, rfl⟩ := U.mkQ_surjective p
    rw [hPq, hST, ← map_sub] at hp
    have h1 : T x - x ∈ finiteDimOrbitSpace 𝒢 := by
      refine mem_finiteDimOrbitSpace_of_mkQ hU ?_
      rw [← hp]
      exact mem_finiteDimOrbitSpace_of_span hO
    refine hq ?_
    rw [hp]
    exact (Submodule.Quotient.mk_eq_zero U).mpr (hNU ⟨⟨x, rfl⟩, h1⟩)
  let R : ℕ × ((E ⧸ U) ≃ₗᵢ[ℝ] (E ⧸ U)) → ℕ × ((E ⧸ U) ≃ₗᵢ[ℝ] (E ⧸ U)) → Prop := fun a b =>
    a.1 < b.1 ∧ ‖(conjIsometry b.2 P).comp (conjIsometry a.2 P)‖ ≤ (1 / 2) ^ (b.1 + 1)
  obtain ⟨f, hf, hfR⟩ := exists_seq_of_forall_finset_exists (fun a => a.2 ∈ 𝒬) R (by
    intro s hs
    let n : ℕ := s.sup Prod.fst + 1
    obtain ⟨h, hh, h1⟩ := exists_almost_orthogonal_conjugate 𝒬 h𝒬fin hS hP horb
      (s.image Prod.snd) (by
        intro h hh
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hh
        exact hs a ha) (η := (1 / 2) ^ (n + 1)) (by positivity)
    refine ⟨(n, h), hh, fun a ha => ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) ha), ?_⟩⟩
    exact (h1 a.2 (Finset.mem_image_of_mem _ ha)).2)
  have hfn : ∀ n, n ≤ (f n).1 :=
    (strictMono_nat_of_lt_succ fun n => (hfR n (n + 1) n.lt_succ_self).1).id_le
  let Q : ℕ → (E ⧸ U) →L[ℝ] (E ⧸ U) := fun n => conjIsometry (f n).2 P
  let S' : ℕ → (E ⧸ U) ≃ₗᵢ[ℝ] (E ⧸ U) := fun n => (f n).2 * S * (f n).2⁻¹
  have hQ : ∀ n, IsMovingProjection (S' n) (Q n) := fun n => hP.conj (f n).2
  have hQQ : ∀ m n, m < n → ∀ q, ‖Q n (Q m q)‖ ≤ (1 / 2) ^ (n + 1) * ‖q‖ := by
    intro m n hmn q
    refine ContinuousLinearMap.le_of_opNorm_le _ ((hfR m n hmn).2.trans ?_) q
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (hfn n))
  choose g hg𝒢 hgf using hf
  let Γ : ℕ → E ≃ₗᵢ[ℝ] E := fun n => g n * T * (g n)⁻¹
  have hΓ𝒢 : ∀ n, Γ n ∈ 𝒢 := fun n => 𝒢.mul_mem (𝒢.mul_mem (hg𝒢 n) hT) (𝒢.inv_mem (hg𝒢 n))
  have hΓS : ∀ n x, S' n (U.mkQ x) = U.mkQ (Γ n x) := by
    intro n x
    have h1 : (f n).2.symm (U.mkQ x) = U.mkQ ((g n).symm x) := by
      rw [LinearIsometryEquiv.symm_apply_eq, hgf, (g n).apply_symm_apply]
    change (f n).2 (S ((f n).2.symm (U.mkQ x))) = U.mkQ (g n (T ((g n).symm x)))
    rw [h1, hST, hgf]
  refine ⟨Γ, .of_lt_imp_ne fun m n hmn hΓ => ?_, hΓ𝒢, fun m x => ?_⟩
  · have h1 : S' m = S' n := by
      ext q
      obtain ⟨x, rfl⟩ := U.mkQ_surjective q
      rw [hΓS, hΓS, hΓ]
    have h2 : ∀ q, Q m q = 0 := by
      intro q
      have h3 : Q n (Q m q) = Q m q := by
        obtain ⟨p, hp⟩ := (hQ m).mem_range q
        rw [hp, h1, (hQ n).apply_sub]
      have h4 := hQQ m n hmn (Q m q)
      rw [(hQ m).idem, h3] at h4
      have h5 : ((1 : ℝ) / 2) ^ (n + 1) ≤ 1 / 2 := by
        rw [pow_succ]
        exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      have h6 := mul_le_mul_of_nonneg_right h5 (norm_nonneg (Q m q))
      exact norm_le_zero_iff.mp (by linarith)
    have h3 := h2 ((f m).2 (S (U.mkQ x₀) - U.mkQ x₀))
    change (f m).2 (P ((f m).2.symm ((f m).2 (S (U.mkQ x₀) - U.mkQ x₀)))) = 0 at h3
    rw [LinearIsometryEquiv.symm_apply_apply, hP.apply_sub, LinearIsometryEquiv.map_eq_zero_iff,
      hST, ← map_sub] at h3
    exact hx₀U ((Submodule.Quotient.mk_eq_zero U).mp h3)
  · let z : E := Γ m x - x
    have hz : Q m (U.mkQ z) = U.mkQ z := by
      change Q m (U.mkQ (Γ m x - x)) = U.mkQ (Γ m x - x)
      rw [map_sub, ← hΓS, (hQ m).apply_sub]
    have h1 : ∀ n, m < n → ‖(U.mkQ (Γ n z - z) : E ⧸ U)‖ ≤ (1 / 2) ^ n * ‖U.mkQ z‖ := by
      intro n hmn
      have h2 : U.mkQ (Γ n z - z) = S' n (Q n (U.mkQ z)) - Q n (U.mkQ z) := by
        rw [(hQ n).sub_apply, hΓS, map_sub]
      have h3 := hQQ m n hmn (U.mkQ z)
      rw [hz] at h3
      rw [h2]
      refine (norm_sub_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      calc ‖Q n (U.mkQ z)‖ + ‖Q n (U.mkQ z)‖
          ≤ (1 / 2) ^ (n + 1) * ‖U.mkQ z‖ + (1 / 2) ^ (n + 1) * ‖U.mkQ z‖ := add_le_add h3 h3
        _ = (1 / 2) ^ n * ‖U.mkQ z‖ := by rw [pow_succ]; ring
    choose e he hen using fun n => Submodule.Quotient.norm_mk_lt (U.mkQ (Γ n z - z))
      (ε := (1 / 2) ^ n) (by positivity)
    have hpow : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have he0 : Tendsto e atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n => (1 / 2) ^ n * ‖U.mkQ z‖ + (1 / 2) ^ n) ?_ ?_
      · filter_upwards [eventually_gt_atTop m] with n hn
        exact (hen n).le.trans (add_le_add_left (h1 n hn) _)
      · simpa using (hpow.mul_const ‖U.mkQ z‖).add hpow
    have hu : ∀ n, Γ n z - z - e n ∈ U := fun n => (Submodule.Quotient.eq U).mp (he n).symm
    have hΓz : ∀ n, ‖Γ n z - z‖ ≤ 2 * ‖z‖ := fun n => by
      refine (norm_sub_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map, two_mul]
    obtain ⟨y, hy⟩ := exists_tendsto_of_norm_le U (hyperfilter ℕ) hu (R := 4 * ‖z‖ + 1) fun n => by
      have h2 := (hen n).le
      have h3 := Submodule.Quotient.norm_mk_le U (Γ n z - z)
      have h4 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h5 := hΓz n
      have h6 := norm_sub_le (Γ n z - z) (e n)
      have h7 : ‖(U.mkQ (Γ n z - z) : E ⧸ U)‖ ≤ ‖Γ n z - z‖ := h3
      linarith
    refine ⟨y + 0 + z, ?_⟩
    have h2 := (hy.add (he0.mono_left Nat.hyperfilter_le_atTop)).add_const z
    refine h2.congr fun n => ?_
    abel

/-- **Convergent sequences.** An infinite group of finite-rank isometries of a real normed space
contains distinct elements `Γ 0, Γ 1, …` that converge along an ultrafilter on every vector
`Γ m x - x`. -/
theorem exists_convergent_sequence (𝒢 : Subgroup (E ≃ₗᵢ[ℝ] E))
    (hfin : ∀ g ∈ 𝒢, IsFiniteRankIsometry g) (hinf : (𝒢 : Set (E ≃ₗᵢ[ℝ] E)).Infinite) :
    ∃ Γ : ℕ → E ≃ₗᵢ[ℝ] E, Function.Injective Γ ∧ (∀ n, Γ n ∈ 𝒢) ∧
      ∀ m x, ∃ y, Tendsto (fun n => Γ n (Γ m x - x)) (hyperfilter ℕ) (𝓝 y) := by
  by_cases h : ∀ T ∈ 𝒢, ∀ x, T x - x ∈ finiteDimOrbitSpace 𝒢
  · let Γ : ℕ ↪ (𝒢 : Set (E ≃ₗᵢ[ℝ] E)) := hinf.natEmbedding
    refine ⟨fun n => Γ n, Subtype.val_injective.comp Γ.injective, fun n => (Γ n).2, fun m x => ?_⟩
    obtain ⟨U, hUfin, hU, hxU⟩ := h _ (Γ m).2 x
    exact exists_tendsto_of_norm_le U _ (fun n => hU _ (Γ n).2 _ hxU)
      fun n => (LinearIsometryEquiv.norm_map _ _).le
  · push Not at h
    obtain ⟨T, hT, x₀, hx₀⟩ := h
    exact exists_convergent_of_notMem 𝒢 hfin hT hx₀

end TruthMines.DiscreteGroupsOfFiniteRankPerturbations
