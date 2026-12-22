module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TruthMines.HereditarilyIndecomposableIsometries.InducedActions
public import TruthMines.HereditarilyIndecomposableIsometries.MovedSpace

/-!
# The moved space is finite-dimensional

Let `𝒢` be a group of finite-rank isometries of a hereditarily indecomposable complex Banach space.
The span of the vectors `g y - y`, for `g ∈ 𝒢`, is finite-dimensional.

First, the sum `V` of the finite-dimensional invariant subspaces of the moved space is
finite-dimensional. Otherwise the uniform rank bound applies to the closure of `V`, while a group
without nonzero fixed vectors contains, for each finite-dimensional invariant subspace `U`, an
element `g` such that the rank of `g - 1` is at least half the dimension of `U`. Second, if the
moved space were larger than `V`, then the induced action on `X ⧸ V` would be nontrivial and would
have a finite-dimensional orbit, which gives a finite-dimensional invariant subspace of the moved
space larger than `V`.
-/

@[expose] public section

open Module Set

namespace TruthMines.HereditarilyIndecomposableIsometries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The union of the finite-dimensional `𝒢`-invariant subspaces of the moved space of `𝒢`. -/
def finiteMovedSpace (𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X)) : Submodule ℂ X where
  carrier := {x | ∃ U : Submodule ℂ X, FiniteDimensional ℂ U ∧ (∀ g ∈ 𝒢, ∀ u ∈ U, g u ∈ U) ∧
    U ≤ movedSpace 𝒢 ∧ x ∈ U}
  zero_mem' := ⟨⊥, inferInstance, fun g _ u hu => by
    rw [Submodule.mem_bot] at hu ⊢
    rw [hu, map_zero], bot_le, Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨U, hUfin, hU, hUm, hx⟩ ⟨W, hWfin, hW, hWm, hy⟩
    refine ⟨U ⊔ W, inferInstance, fun g hg u hu => ?_, sup_le hUm hWm,
      Submodule.add_mem_sup hx hy⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    rw [map_add]
    exact Submodule.add_mem_sup (hU g hg a ha) (hW g hg b hb)
  smul_mem' := by
    rintro c x ⟨U, hUfin, hU, hUm, hx⟩
    exact ⟨U, hUfin, hU, hUm, U.smul_mem c hx⟩

theorem finiteMovedSpace_le (𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X)) : finiteMovedSpace 𝒢 ≤ movedSpace 𝒢 := by
  rintro x ⟨U, -, -, hU, hx⟩
  exact hU hx

theorem apply_mem_finiteMovedSpace {𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X)} {g : X ≃ₗᵢ[ℂ] X} (hg : g ∈ 𝒢) {x : X}
    (hx : x ∈ finiteMovedSpace 𝒢) : g x ∈ finiteMovedSpace 𝒢 := by
  obtain ⟨U, hUfin, hU, hUm, hxU⟩ := hx
  exact ⟨U, hUfin, hU, hUm, hU g hg x hxU⟩

/-- Finitely many vectors of `finiteMovedSpace 𝒢` lie in one finite-dimensional invariant
subspace. -/
theorem exists_common_subspace {𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X)} {n : ℕ} (v : Fin n → X)
    (hv : ∀ i, v i ∈ finiteMovedSpace 𝒢) :
    ∃ U : Submodule ℂ X, FiniteDimensional ℂ U ∧ (∀ g ∈ 𝒢, ∀ u ∈ U, g u ∈ U) ∧
      U ≤ movedSpace 𝒢 ∧ ∀ i, v i ∈ U := by
  choose U hUfin hU hUm hvU using hv
  refine ⟨⨆ i, U i, inferInstance, fun g hg => ?_, iSup_le hUm,
    fun i => Submodule.mem_iSup_of_mem i (hvU i)⟩
  have h1 : (⨆ i, U i) ≤ (⨆ i, U i).comap (g.toLinearEquiv : X →ₗ[ℂ] X) :=
    iSup_le fun i u hu => Submodule.mem_iSup_of_mem i (hU i g hg u hu)
  exact fun u hu => h1 hu

/-- On a finite-dimensional invariant subspace `U` without nonzero fixed vectors, some element `g`
of the group satisfies `dim U ≤ 2 * rank (g - 1)`. -/
theorem exists_finrank_le_two_mul (𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X)) (U : Submodule ℂ X)
    [FiniteDimensional ℂ U] (hU : ∀ g ∈ 𝒢, ∀ u ∈ U, g u ∈ U)
    (hfix : ∀ u ∈ U, (∀ g ∈ 𝒢, g u = u) → u = 0) :
    ∃ g ∈ 𝒢, finrank ℂ U ≤ 2 * finrank ℂ (U.map ((subOne g : X →L[ℂ] X) : X →ₗ[ℂ] X)) := by
  have hUR : FiniteDimensional ℝ U := Module.Finite.trans (R := ℝ) ℂ U
  obtain ⟨_, ⟨h, ⟨g, hg, hh⟩, rfl⟩, h1⟩ := exists_finrank_le_two_mul_finrank_range (M := U)
    (realIsometry '' (restrictGroup 𝒢 U : Set (U ≃ₗᵢ[ℂ] U))) ⟨_, 1, Subgroup.one_mem _, rfl⟩ (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a * b, Subgroup.mul_mem _ ha hb, map_mul _ _ _⟩) (by
      intro u hu
      refine Subtype.ext (hfix u u.2 fun g hg => ?_)
      obtain ⟨h, hh, hhg⟩ := exists_mem_restrictGroup hU hg
      rw [← hhg]
      exact congrArg Subtype.val (hu _ ⟨h, hh, rfl⟩))
  refine ⟨g, hg, ?_⟩
  let D : U →ₗ[ℂ] U := (h.toLinearEquiv : U →ₗ[ℂ] U) - LinearMap.id
  have h2 : (((realIsometry h).toLinearEquiv : U →ₗ[ℝ] U) - LinearMap.id).range =
      D.range.restrictScalars ℝ := rfl
  have h3 : finrank ℝ (D.range.restrictScalars ℝ) = 2 * finrank ℂ D.range :=
    finrank_real_of_complex D.range
  have h4 : finrank ℝ U = 2 * finrank ℂ U := finrank_real_of_complex U
  have h5 : D.range.map U.subtype = U.map ((subOne g : X →L[ℂ] X) : X →ₗ[ℂ] X) := by
    ext x
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨u, u.2, ?_⟩
      change g u - u = (h u : X) - u
      rw [hh]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨_, ⟨⟨u, hu⟩, rfl⟩, ?_⟩
      change (h ⟨u, hu⟩ : X) - u = g u - u
      rw [hh]
  rw [h2, h3, h4, ← Submodule.finrank_map_subtype_eq U D.range, h5] at h1
  omega

/-- The finite-dimensional invariant subspaces of the moved space span a finite-dimensional
subspace. -/
theorem IsHereditarilyIndecomposable.finiteDimensional_finiteMovedSpace [CompleteSpace X]
    (hX : IsHereditarilyIndecomposable X) (𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X))
    (hfin : ∀ g ∈ 𝒢, IsFinitary g) : FiniteDimensional ℂ (finiteMovedSpace 𝒢) := by
  by_contra hV
  let V := finiteMovedSpace 𝒢
  let Y : Submodule ℂ X := V.topologicalClosure
  have hYcl : IsClosed (Y : Set X) := V.isClosed_topologicalClosure
  have hYinf : ¬ FiniteDimensional ℂ Y := fun h =>
    hV (Submodule.finiteDimensional_of_le V.le_topologicalClosure)
  have hYHI : IsHereditarilyIndecomposable Y := hX.subspace Y hYcl hYinf
  have : CompleteSpace Y := hYcl.completeSpace_coe
  have hYinv : ∀ g ∈ 𝒢, ∀ y ∈ Y, g y ∈ Y := fun g hg y hy =>
    map_mem_closure g.continuous hy fun v hv => apply_mem_finiteMovedSpace hg hv
  have hD : Dense {y : Y | HasFiniteOrbit (restrictGroup 𝒢 Y) y} := by
    have h1 : ∀ y : Y, (y : X) ∈ V → HasFiniteOrbit (restrictGroup 𝒢 Y) y := by
      rintro y ⟨U, hUfin, hU, -, hyU⟩
      refine ⟨U.comap Y.subtype, finiteDimensional_comap_subtype Y U, ?_, hyU⟩
      rintro h ⟨g, hg, hh⟩ u hu
      change (h u : X) ∈ U
      rw [hh]
      exact hU g hg _ hu
    have h2 : Subtype.val '' {y : Y | (y : X) ∈ V} = (V : Set X) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · exact fun hx => ⟨⟨x, V.le_topologicalClosure hx⟩, hx, rfl⟩
    have h3 : Dense {y : Y | (y : X) ∈ V} := fun y => by
      rw [closure_subtype, h2]
      exact y.2
    exact h3.mono h1
  obtain ⟨R, hR⟩ := hYHI.exists_finrank_range_le (restrictGroup 𝒢 Y)
    (isFinitary_of_mem_restrictGroup hfin) hD
  have h1 : ((2 * R + 1 : ℕ) : Cardinal) ≤ Module.rank ℂ V := by
    by_contra h
    exact hV (Module.rank_lt_aleph0_iff.mp ((not_le.mp h).trans Cardinal.natCast_lt_aleph0))
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank h1
  obtain ⟨U, hUfin, hU, hUm, hvU⟩ := exists_common_subspace (fun i => (v i : X)) fun i => (v i).2
  have h2 : 2 * R + 1 ≤ finrank ℂ U := by
    have h3 : LinearIndependent ℂ fun i => (⟨v i, hvU i⟩ : U) := by
      refine LinearIndependent.of_comp U.subtype ?_
      exact hv.map' V.subtype (Submodule.ker_subtype V)
    simpa using h3.fintype_card_le_finrank
  obtain ⟨g, hg, h4⟩ := exists_finrank_le_two_mul 𝒢 U hU fun u hu h =>
    eq_zero_of_mem_movedSpace_of_fixed hfin (hUm hu) h
  have hUV : U ≤ V := fun u hu => ⟨U, hUfin, hU, hUm, hu⟩
  obtain ⟨h, hh, hhg⟩ := exists_mem_restrictGroup hYinv hg
  have h5 := hR h hh
  have h6 := (isFinitary_of_mem_restrictGroup hfin h hh).finiteDimensional_range
  have h7 : U.map ((subOne g : X →L[ℂ] X) : X →ₗ[ℂ] X) ≤
      ((subOne h : Y →L[ℂ] Y) : Y →ₗ[ℂ] Y).range.map Y.subtype := by
    rintro _ ⟨u, hu, rfl⟩
    have huY : u ∈ Y := V.le_topologicalClosure (hUV hu)
    refine ⟨_, ⟨⟨u, huY⟩, rfl⟩, ?_⟩
    change (h ⟨u, huY⟩ : X) - u = g u - u
    rw [hhg]
  have h8 := (Submodule.finrank_mono h7).trans (Submodule.finrank_map_le _ _)
  omega

/-- **The moved space is finite-dimensional.** For a group `𝒢` of finite-rank isometries of a
hereditarily indecomposable complex Banach space, the vectors `g y - y` with `g ∈ 𝒢` span a
finite-dimensional subspace. -/
theorem IsHereditarilyIndecomposable.finiteDimensional_movedSpace [CompleteSpace X]
    (hX : IsHereditarilyIndecomposable X) (𝒢 : Subgroup (X ≃ₗᵢ[ℂ] X))
    (hfin : ∀ g ∈ 𝒢, IsFinitary g) : FiniteDimensional ℂ (movedSpace 𝒢) := by
  let V := finiteMovedSpace 𝒢
  have hVfin : FiniteDimensional ℂ V := hX.finiteDimensional_finiteMovedSpace 𝒢 hfin
  have hVcl : IsClosed (V : Set X) := V.closed_of_finiteDimensional
  have hVinv : ∀ g ∈ 𝒢, ∀ v ∈ V, g v ∈ V := fun g hg v hv => apply_mem_finiteMovedSpace hg hv
  suffices h : movedSpace 𝒢 ≤ V from Submodule.finiteDimensional_of_le h
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, hg, y, rfl⟩
  by_contra hgy
  have hgy' : g y - y ∉ V := hgy
  obtain ⟨T, hT, hTg⟩ := exists_mem_quotientGroup hVinv hg
  have hT1 : T ≠ 1 := by
    intro h
    apply hgy'
    rw [← Submodule.Quotient.mk_eq_zero V]
    change V.mkQ (g y - y) = 0
    rw [map_sub, ← hTg, h, sub_eq_zero]
    rfl
  obtain ⟨q, hq, hqfin⟩ := (hX.quotient V).exists_finiteDimensional_orbit (quotientGroup V 𝒢)
    (isFinitary_of_mem_quotientGroup hfin) hT hT1
  obtain ⟨z, rfl⟩ := V.mkQ_surjective q
  let x : X := g z - z
  have hx : T (V.mkQ z) - V.mkQ z = V.mkQ x := by rw [hTg, ← map_sub]
  rw [hx] at hq hqfin
  have hxV : x ∉ V := fun h => hq ((Submodule.Quotient.mk_eq_zero V).mpr h)
  let O : Submodule ℂ X := Submodule.span ℂ ((fun g : X ≃ₗᵢ[ℂ] X => g x) '' 𝒢)
  have hOinv : ∀ g ∈ 𝒢, ∀ u ∈ O, g u ∈ O := by
    intro g hg
    have h1 : O ≤ O.comap (g.toLinearEquiv : X →ₗ[ℂ] X) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g', hg', rfl⟩
      exact Submodule.subset_span ⟨g * g', 𝒢.mul_mem hg hg', rfl⟩
    exact fun u hu => h1 hu
  have hOfin : FiniteDimensional ℂ (O ⊔ V : Submodule ℂ X) := by
    rw [← Submodule.fg_iff_finiteDimensional]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker V.mkQ ?_ ?_
    · have h1 : (O ⊔ V).map V.mkQ ≤ Submodule.span ℂ
          ((fun h : (X ⧸ V) ≃ₗᵢ[ℂ] (X ⧸ V) => h (V.mkQ x)) '' (quotientGroup V 𝒢)) := by
        rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq, Submodule.map_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨g', hg', rfl⟩, rfl⟩
        obtain ⟨h, hh, hhg⟩ := exists_mem_quotientGroup hVinv hg'
        exact ⟨h, hh, hhg x⟩
      exact (Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le h1)
    · rw [Submodule.ker_mkQ]
      exact (Submodule.fg_iff_finiteDimensional _).mpr
        (Submodule.finiteDimensional_of_le (inf_le_right : (O ⊔ V) ⊓ V ≤ V))
  refine hxV ⟨O ⊔ V, hOfin, fun g hg u hu => ?_, sup_le (Submodule.span_le.mpr ?_)
    (finiteMovedSpace_le 𝒢), Submodule.mem_sup_left (Submodule.subset_span ⟨1, 𝒢.one_mem, rfl⟩)⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
    rw [map_add]
    exact Submodule.add_mem_sup (hOinv g hg a ha) (hVinv g hg b hb)
  · rintro _ ⟨g', hg', rfl⟩
    exact apply_mem_movedSpace hg' (sub_mem_movedSpace hg z)

end TruthMines.HereditarilyIndecomposableIsometries
