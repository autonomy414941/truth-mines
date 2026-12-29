module

public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.Averaging
public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.OrthogonalConjugates
public import TruthMines.Core.Analysis.FiniteDimensionalIsometry.ScalarRestriction
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants

/-!
# The space moved by a group of finite-rank isometries

For a group `𝒢` of isometries, `movedSpace 𝒢` is the span of the vectors `g y - y` with `g ∈ 𝒢`. If
the elements of `𝒢` are finite-rank perturbations of the identity, then this space contains no
nonzero vector fixed by `𝒢`. If it is finite-dimensional, then together with the space of the fixed
vectors it spans the whole space.
-/

@[expose] public section

open Module Set

namespace TruthMines.Core.Analysis.FiniteDimensionalIsometry

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The natural linear representation of a subgroup of linear isometries. -/
def isometryRepresentation (𝒢 : Subgroup (X ≃ₗᵢ[𝕜] X)) : Representation 𝕜 𝒢 X where
  toFun g := (g.val.toLinearEquiv : X →ₗ[𝕜] X)
  map_one' := by ext x; rfl
  map_mul' g h := by ext x; rfl

/-- The kernel of the quotient to coinvariants: the space moved by the group. -/
def movedSpace (𝒢 : Subgroup (X ≃ₗᵢ[𝕜] X)) : Submodule 𝕜 X :=
  Representation.Coinvariants.ker (isometryRepresentation 𝒢)

/-- The original displacement-span description of the native coinvariant kernel. -/
theorem movedSpace_eq_span (𝒢 : Subgroup (X ≃ₗᵢ[𝕜] X)) :
    movedSpace 𝒢 = Submodule.span 𝕜 {z | ∃ g ∈ 𝒢, ∃ y, g y - y = z} := by
  rw [movedSpace, Representation.Coinvariants.ker]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨⟨g, hg⟩, y⟩, rfl⟩
    exact ⟨g, hg, y, rfl⟩
  · rintro ⟨g, hg, y, rfl⟩
    exact ⟨(⟨g, hg⟩, y), rfl⟩

theorem sub_mem_movedSpace {𝒢 : Subgroup (X ≃ₗᵢ[𝕜] X)} {g : X ≃ₗᵢ[𝕜] X} (hg : g ∈ 𝒢) (y : X) :
    g y - y ∈ movedSpace 𝒢 :=
  Representation.Coinvariants.sub_mem_ker (ρ := isometryRepresentation 𝒢) ⟨g, hg⟩ y

theorem apply_mem_movedSpace {𝒢 : Subgroup (X ≃ₗᵢ[𝕜] X)} {g : X ≃ₗᵢ[𝕜] X} (hg : g ∈ 𝒢) {x : X}
    (hx : x ∈ movedSpace 𝒢) : g x ∈ movedSpace 𝒢 := by
  have h := (movedSpace 𝒢).add_mem (sub_mem_movedSpace hg x) hx
  rwa [sub_add_cancel] at h

/-- The space moved by a group of finite-rank isometries contains no nonzero fixed vector. -/
theorem eq_zero_of_mem_movedSpace_of_fixed {𝒢 : Subgroup (X ≃ₗᵢ[𝕜] X)}
    (hfin : ∀ g ∈ 𝒢, IsFiniteRankIsometry g) {x : X}
    (hx : x ∈ movedSpace 𝒢) (hfix : ∀ g ∈ 𝒢, g x = x) : x = 0 := by
  classical
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
  rw [movedSpace_eq_span] at hx
  obtain ⟨t, ht, hxt⟩ := Submodule.mem_span_finite_of_mem_span hx
  have h1 : ∀ z : X, ∃ g : X ≃ₗᵢ[𝕜] X, z ∈ t → g ∈ 𝒢 ∧ ∃ y, g y - y = z := by
    intro z
    by_cases hz : z ∈ t
    · obtain ⟨g, hg, hy⟩ := ht hz
      exact ⟨g, fun _ => ⟨hg, hy⟩⟩
    · exact ⟨1, fun h => absurd h hz⟩
  choose g hg using h1
  obtain ⟨L, hLfin, hL⟩ := exists_finiteDimensional_moving (t.image g) (by
    intro h hh
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hh
    exact hfin _ (hg z hz).1)
  have hgL : ∀ z ∈ t, g z ∈ movingSubgroup L := fun z hz => hL _ (Finset.mem_image_of_mem g hz)
  let LR : Submodule ℝ X := L.restrictScalars ℝ
  have : FiniteDimensional ℝ LR := Module.Finite.trans (R := ℝ) 𝕜 L
  obtain ⟨φ, w, hφ, hw⟩ := exists_model_action LR
  have hxL : x ∈ L := by
    refine (Submodule.span_le.mpr ?_ : Submodule.span 𝕜 (t : Set X) ≤ L) hxt
    intro z hz
    obtain ⟨-, y, hy⟩ := hg z hz
    rw [← hy]
    exact hgL z hz y
  have key : ∀ z ∈ Submodule.span 𝕜 (t : Set X), ∀ c : 𝕜, ∃ h : c • z ∈ LR,
      inner ℝ (φ ⟨c • z, h⟩) (φ ⟨x, hxL⟩) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      intro c
      obtain ⟨hgz, y, hy⟩ := hg z hz
      obtain ⟨P, hP⟩ := exists_isMovingProjection (g z) L (hgL z hz)
      have hPL : ∀ a, P a ∈ L := by
        intro a
        obtain ⟨b, hb⟩ := hP.mem_range a
        rw [hb]
        exact hgL z hz b
      have h2 : c • z = g z (P (c • y)) - P (c • y) := by
        rw [hP.sub_apply, map_smul, ← smul_sub, hy]
      have h3 : g z (P (c • y)) ∈ L := by
        have h4 := L.add_mem (hgL z hz (P (c • y))) (hPL (c • y))
        rwa [sub_add_cancel] at h4
      have h4 : c • z ∈ LR := by
        rw [h2]
        exact L.sub_mem h3 (hPL _)
      refine ⟨h4, ?_⟩
      have hreal : realIsometry (g z) ∈ movingSubgroup LR := hgL z hz
      have h5 : φ ⟨c • z, h4⟩ = w (realIsometry (g z)) (φ ⟨P (c • y), hPL _⟩) -
          φ ⟨P (c • y), hPL _⟩ := by
        rw [hw _ hreal ⟨P (c • y), hPL _⟩ h3, ← map_sub]
        congr 1
        exact Subtype.ext h2
      rw [h5]
      refine inner_sub_eq_zero_of_fixed _ _ ?_
      have h6 : g z x = x := hfix _ hgz
      rw [hw _ hreal ⟨x, hxL⟩ (by change g z x ∈ L; rwa [h6])]
      congr 1
      exact Subtype.ext h6
    | zero =>
      intro c
      have h2 : c • (0 : X) ∈ LR := by rw [smul_zero]; exact LR.zero_mem
      refine ⟨h2, ?_⟩
      have h3 : (⟨c • (0 : X), h2⟩ : LR) = 0 := Subtype.ext (smul_zero c)
      rw [h3, map_zero, inner_zero_left]
    | add a b _ _ ha hb =>
      intro c
      obtain ⟨h2, h3⟩ := ha c
      obtain ⟨h4, h5⟩ := hb c
      have h6 : c • (a + b) ∈ LR := by rw [smul_add]; exact LR.add_mem h2 h4
      refine ⟨h6, ?_⟩
      have h7 : (⟨c • (a + b), h6⟩ : LR) = ⟨c • a, h2⟩ + ⟨c • b, h4⟩ := Subtype.ext (smul_add c a b)
      rw [h7, map_add, inner_add_left, h3, h5, add_zero]
    | smul a b _ hb =>
      intro c
      obtain ⟨h2, h3⟩ := hb (c * a)
      have h4 : c • a • b = (c * a) • b := (mul_smul c a b).symm
      have h5 : c • a • b ∈ LR := by rw [h4]; exact h2
      refine ⟨h5, ?_⟩
      have h6 : (⟨c • a • b, h5⟩ : LR) = ⟨(c * a) • b, h2⟩ := Subtype.ext h4
      rw [h6, h3]
  obtain ⟨h2, h3⟩ := key x hxt 1
  have h4 : (⟨(1 : 𝕜) • x, h2⟩ : LR) = ⟨x, hxL⟩ := Subtype.ext (one_smul 𝕜 x)
  rw [h4, inner_self_eq_zero] at h3
  exact congrArg Subtype.val (φ.map_eq_zero_iff.mp h3)

/-- The subspace of invariant vectors in the natural isometry representation. -/
noncomputable def fixedSpace (𝒢 : Subgroup (X ≃ₗᵢ[𝕜] X)) : Submodule 𝕜 X :=
  Representation.invariants (isometryRepresentation 𝒢)

theorem mem_fixedSpace_iff {𝒢 : Subgroup (X ≃ₗᵢ[𝕜] X)} {x : X} :
    x ∈ fixedSpace 𝒢 ↔ ∀ g ∈ 𝒢, g x = x :=
  ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g g.property⟩

theorem isClosed_fixedSpace (𝒢 : Subgroup (X ≃ₗᵢ[𝕜] X)) : IsClosed (fixedSpace 𝒢 : Set X) := by
  have h : (fixedSpace 𝒢 : Set X) = ⋂ g ∈ 𝒢, {x | g x = x} := by
    ext x
    simp [mem_fixedSpace_iff]
  rw [h]
  exact isClosed_biInter fun g _ => isClosed_eq g.continuous continuous_id

/-- If the moved space of a group of isometries is finite-dimensional, then every vector is the sum
of a moved vector and a fixed one: a group of isometries of a finite-dimensional affine space with a
bounded orbit has a fixed point. -/
theorem codisjoint_movedSpace_fixedSpace (𝒢 : Subgroup (X ≃ₗᵢ[𝕜] X))
    [hF : FiniteDimensional 𝕜 (movedSpace 𝒢)] : Codisjoint (movedSpace 𝒢) (fixedSpace 𝒢) := by
  rw [codisjoint_iff, eq_top_iff]
  intro x _
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := RestrictScalars.isScalarTower ℝ 𝕜 X
  let F := movedSpace 𝒢
  let L : Submodule ℝ X := (Submodule.span 𝕜 {x} ⊔ F).restrictScalars ℝ
  have hLfin : FiniteDimensional ℝ L :=
    Module.Finite.trans (R := ℝ) 𝕜 (Submodule.span 𝕜 {x} ⊔ F : Submodule 𝕜 X)
  have hxL : x ∈ L := Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)
  have hFL : ∀ z ∈ F, z ∈ L := fun z hz => Submodule.mem_sup_right hz
  have hgL : ∀ g ∈ 𝒢, ∀ y, realIsometry g y - y ∈ L := fun g hg y =>
    hFL _ (sub_mem_movedSpace hg y)
  have hxgL : ∀ g ∈ 𝒢, g x ∈ L := fun g hg => by
    have h := L.add_mem (hgL g hg x) hxL
    rwa [sub_add_cancel] at h
  let O : Set L := {z | ∃ g ∈ 𝒢, (z : X) = g x}
  have hOb : Bornology.IsBounded O := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖x‖, ?_⟩
    rintro z ⟨g, -, hz⟩
    change ‖(z : X)‖ ≤ ‖x‖
    rw [hz, g.norm_map]
  obtain ⟨Z, hZ, hZfix⟩ := exists_fixed_mem_closure_convexHull O
    ⟨⟨x, hxL⟩, 1, 𝒢.one_mem, rfl⟩ hOb
  have hZH : (Z : X) ∈ fixedSpace 𝒢 := by
    apply mem_fixedSpace_iff.mpr
    intro g hg
    have h := hZfix (restrictIsometry L (realIsometry g) (hgL g hg)) (by
      rintro z ⟨g', hg', hz⟩
      refine ⟨g * g', 𝒢.mul_mem hg hg', ?_⟩
      change g (z : X) = g (g' x)
      rw [hz])
    exact congrArg Subtype.val h
  have hZF : (Z : X) - x ∈ F := by
    let C : Set L := {z | (z : X) - x ∈ F}
    have hC : IsClosed C := F.closed_of_finiteDimensional.preimage
      (continuous_subtype_val.sub continuous_const)
    have hCc : Convex ℝ C := by
      intro a ha b hb s t _ _ hst
      have h1 : ((s • a + t • b : L) : X) - x = s • ((a : X) - x) + t • ((b : X) - x) := by
        have h2 : s • x + t • x = x := by rw [← add_smul, hst, one_smul]
        calc s • (a : X) + t • (b : X) - x
            = s • (a : X) + t • (b : X) - (s • x + t • x) := by rw [h2]
          _ = s • ((a : X) - x) + t • ((b : X) - x) := by rw [smul_sub, smul_sub]; abel
      change ((s • a + t • b : L) : X) - x ∈ F.restrictScalars ℝ
      rw [h1]
      exact Submodule.add_mem _ (Submodule.smul_mem _ s ha) (Submodule.smul_mem _ t hb)
    refine closure_minimal (convexHull_min ?_ hCc) hC hZ
    rintro z ⟨g, hg, hz⟩
    change (z : X) - x ∈ F
    rw [hz]
    exact sub_mem_movedSpace hg x
  have h1 : x = -((Z : X) - x) + Z := by abel
  rw [h1]
  exact Submodule.add_mem_sup (F.neg_mem hZF) hZH

end TruthMines.Core.Analysis.FiniteDimensionalIsometry
