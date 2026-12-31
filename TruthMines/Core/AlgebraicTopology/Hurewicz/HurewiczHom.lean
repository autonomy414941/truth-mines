/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.Abelianization.Defs
public import TruthMines.Core.AlgebraicTopology.Hurewicz.PathChains

/-!
# The Hurewicz Homomorphism

This module constructs the Hurewicz homomorphism from the fundamental group `π₁(X, x₀)` to
Mathlib's first singular homology group `H₁(X; ℤ)`, establishes its naturality with respect to
pointed continuous maps, and factors it canonically through `Abelianization (FundamentalGroup X x₀)`.

## Main definitions and results

* `pathToSimplex`, `pathToChain`, `loopToCycle`: convert paths and loops in `X` to singular
  `1`-simplices, `1`-chains, and `1`-cycles with `∂₁(pathToChain γ) = y - x`.
* `pathToChain_refl_mem_range_boundary₂`, `pathToChain_trans_sub_mem_range_boundary₂`,
  `pathToChain_sub_mem_range_boundary₂_of_homotopic`, `pathToChain_symm_add_mem_range_boundary₂`:
  explicit singular `2`-simplex boundary witnesses for constant paths, path concatenation,
  relative path homotopy, and path reversal.
* `hurewiczHom`: the Hurewicz homomorphism
  `FundamentalGroup X x₀ →* Multiplicative (singularHomology₁ X)`.
* `hurewiczHom_natural`, `hurewiczHom_natural_ofEq`: naturality with respect to pointed
  continuous maps.
* `hurewiczAbHom`, `hurewiczAbMorph`: canonical factorization through the abelianization
  `Additive (Abelianization (FundamentalGroup X x₀)) →+ singularHomology₁ X` and its
  `AddCommGrpCat` morphism.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TruthMines.Core.AlgebraicTopology.Hurewicz

open CategoryTheory _root_.AlgebraicTopology Convexity
open scoped Simplicial unitInterval

section PathSimplices

/-- Convert a path `γ : Path x y` in `X` into a singular `1`-simplex. -/
def pathToSimplex {X : TopCat.{0}} {x y : X} (γ : Path x y) : SingularSimplex X 1 :=
  (simplex1Equiv X).symm γ.toContinuousMap

/-- Convert a path `γ : Path x y` into the elementary singular `1`-chain `1 • [γ]`. -/
def pathToChain {X : TopCat.{0}} {x y : X} (γ : Path x y) : SingularChain X 1 :=
  Finsupp.single (pathToSimplex γ) 1

/-- Convert a singular `1`-simplex `s` into a path from `s(0)` to `s(1)`. -/
def simplex1ToPath {X : TopCat.{0}} (s : SingularSimplex X 1) :
    Path (simplex1Source s) (simplex1Target s) where
  toContinuousMap := simplex1Equiv X s
  source' := rfl
  target' := rfl

@[simp]
lemma simplex1ToPath_apply {X : TopCat.{0}} (s : SingularSimplex X 1) (t : I) :
    simplex1ToPath s t = simplex1Equiv X s t := rfl

@[simp]
lemma pathToSimplex_simplex1ToPath {X : TopCat.{0}} (s : SingularSimplex X 1) :
    pathToSimplex (simplex1ToPath s) = s := by
  simp [pathToSimplex, simplex1ToPath]

@[simp]
lemma pathToChain_simplex1ToPath {X : TopCat.{0}} (s : SingularSimplex X 1) :
    pathToChain (simplex1ToPath s) = Finsupp.single s 1 := by
  simp [pathToChain]

@[simp]
lemma simplex1Equiv_pathToSimplex {X : TopCat.{0}} {x y : X} (γ : Path x y) :
    simplex1Equiv X (pathToSimplex γ) = γ.toContinuousMap := by
  simp [pathToSimplex]

@[simp]
lemma simplex1Source_pathToSimplex {X : TopCat.{0}} {x y : X} (γ : Path x y) :
    simplex1Source (pathToSimplex γ) = x := by
  simp [simplex1Source, γ.source]

@[simp]
lemma simplex1Target_pathToSimplex {X : TopCat.{0}} {x y : X} (γ : Path x y) :
    simplex1Target (pathToSimplex γ) = y := by
  simp [simplex1Target, γ.target]

@[simp]
lemma boundary₁_pathToChain {X : TopCat.{0}} {x y : X} (γ : Path x y) :
    boundary₁ X (pathToChain γ) = Finsupp.single y 1 - Finsupp.single x 1 := by
  simp [pathToChain]

@[simp]
lemma map_pathToSimplex {X Y : TopCat.{0}} (f : X ⟶ Y) {x y : X} (γ : Path x y) :
    (TopCat.toSSet.map f).app (.op ⦋1⦌) (pathToSimplex γ) =
      pathToSimplex (γ.map f.hom.continuous) := by
  apply (simplex1Equiv Y).injective
  ext t
  simp [simplex1Equiv_map]

@[simp]
lemma mapChain_pathToChain {X Y : TopCat.{0}} (f : X ⟶ Y) {x y : X} (γ : Path x y) :
    mapChain f 1 (pathToChain γ) = pathToChain (γ.map f.hom.continuous) := by
  simp [pathToChain]

lemma pathToSimplex_cast {X : TopCat.{0}} {x y x' y' : X} (γ : Path x y)
    (hx : x' = x) (hy : y' = y) :
    pathToSimplex (γ.cast hx hy) = pathToSimplex γ := by
  apply (simplex1Equiv X).injective
  ext t
  simp

lemma pathToChain_cast {X : TopCat.{0}} {x y x' y' : X} (γ : Path x y)
    (hx : x' = x) (hy : y' = y) :
    pathToChain (γ.cast hx hy) = pathToChain γ := by
  simp [pathToChain, pathToSimplex_cast]

/-- Every loop `γ : Path x₀ x₀` defines a singular `1`-cycle. -/
def loopToCycle {X : TopCat.{0}} {x₀ : X} (γ : Path x₀ x₀) : cycles₁ X :=
  ⟨pathToChain γ, by
    change boundary₁ X (pathToChain γ) = 0
    simp⟩

@[simp]
lemma loopToCycle_coe {X : TopCat.{0}} {x₀ : X} (γ : Path x₀ x₀) :
    (loopToCycle γ : SingularChain X 1) = pathToChain γ := rfl

lemma mapCycles₁_loopToCycle {X Y : TopCat.{0}} (f : X ⟶ Y) {x₀ : X} (γ : Path x₀ x₀) :
    mapCycles₁ f (loopToCycle γ) = loopToCycle (γ.map f.hom.continuous) := by
  ext : 1
  simp

end PathSimplices

section BoundaryWitnesses

/-- The constant path `Path.refl x` is a singular `1`-boundary (witnessed by the constant
`2`-simplex at `x`). -/
lemma pathToChain_refl_mem_range_boundary₂ (X : TopCat.{0}) (x : X) :
    pathToChain (Path.refl x) ∈ (boundary₂ X).range := by
  let τ : SingularSimplex X 2 := (simplexEquiv X 2).symm (ContinuousMap.const _ x)
  refine ⟨Finsupp.single τ 1, ?_⟩
  have hface : ∀ i : Fin 3, (TopCat.toSSet.obj X).δ i τ = pathToSimplex (Path.refl x) := by
    intro i
    apply (simplex1Equiv X).injective
    ext t
    rw [simplex1Equiv_apply, simplexEquiv_δ, simplex1Equiv_pathToSimplex]
    simp [τ]
  rw [boundary₂_single_one, hface 0, hface 1, hface 2]
  simp [pathToChain]

/-- The affine map `Δ² → I`, `(w₀, w₁, w₂) ↦ w₁ / 2 + w₂`, used to witness concatenation
additivity via a single singular `2`-simplex. -/
private def concatParam : C(StdSimplex ℝ (Fin 3), I) where
  toFun w := ⟨w.weights 1 / 2 + w.weights 2,
    ⟨by
      have h1 : 0 ≤ w.weights 1 := StdSimplex.weights_nonneg 1
      have h2 : 0 ≤ w.weights 2 := StdSimplex.weights_nonneg 2
      linarith,
     by
      have h0 : 0 ≤ w.weights 0 := StdSimplex.weights_nonneg 0
      have h1 : 0 ≤ w.weights 1 := StdSimplex.weights_nonneg 1
      have hsum := weights_sum_fin3 w
      linarith⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- Path concatenation is additive up to a singular `1`-boundary:
`[γ₁.trans γ₂] - [γ₁] - [γ₂] ∈ im(∂₂)`. -/
lemma pathToChain_trans_sub_mem_range_boundary₂ {X : TopCat.{0}} {x y z : X}
    (γ₁ : Path x y) (γ₂ : Path y z) :
    pathToChain (γ₁.trans γ₂) - pathToChain γ₁ - pathToChain γ₂ ∈ (boundary₂ X).range := by
  let τ : SingularSimplex X 2 :=
    (simplexEquiv X 2).symm ((γ₁.trans γ₂).toContinuousMap.comp concatParam)
  have h0 : (TopCat.toSSet.obj X).δ 0 τ = pathToSimplex γ₂ := by
    apply (simplex1Equiv X).injective
    ext t
    rw [simplex1Equiv_δ_zero, simplex1Equiv_pathToSimplex]
    simp only [τ, Equiv.apply_symm_apply, ContinuousMap.comp_apply, Path.coe_toContinuousMap]
    rw [Path.trans_apply]
    have hval : (concatParam (bary2 0 (1 - (t : ℝ)) (t : ℝ) le_rfl
        (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg t) (by ring)) : ℝ) =
        (1 + (t : ℝ)) / 2 := by
      change (1 - (t : ℝ)) / 2 + (t : ℝ) = (1 + (t : ℝ)) / 2
      ring
    split_ifs with hle
    · have ht0 : (t : ℝ) = 0 := by
        have ht := unitInterval.nonneg t
        linarith
      have htI : t = 0 := Subtype.ext ht0
      subst htI
      have harg : (⟨2 * (concatParam (bary2 0 (1 - ((0 : I) : ℝ)) ((0 : I) : ℝ) le_rfl
          (sub_nonneg.mpr (unitInterval.le_one 0)) (unitInterval.nonneg 0) (by ring)) : ℝ),
          by constructor <;> linarith⟩ : I) = 1 := by
        apply Subtype.ext
        change 2 * ((1 - (0 : ℝ)) / 2 + 0) = 1
        norm_num
      rw [harg, γ₁.target, γ₂.source]
    · congr 1
      apply Subtype.ext
      change 2 * ((1 - (t : ℝ)) / 2 + (t : ℝ)) - 1 = (t : ℝ)
      ring
  have h1 : (TopCat.toSSet.obj X).δ 1 τ = pathToSimplex (γ₁.trans γ₂) := by
    apply (simplex1Equiv X).injective
    ext t
    rw [simplex1Equiv_δ_one, simplex1Equiv_pathToSimplex]
    simp only [τ, Equiv.apply_symm_apply, ContinuousMap.comp_apply, Path.coe_toContinuousMap]
    congr 1
    apply Subtype.ext
    change (0 : ℝ) / 2 + (t : ℝ) = (t : ℝ)
    ring
  have h2 : (TopCat.toSSet.obj X).δ 2 τ = pathToSimplex γ₁ := by
    apply (simplex1Equiv X).injective
    ext t
    rw [simplex1Equiv_δ_two, simplex1Equiv_pathToSimplex]
    simp only [τ, Equiv.apply_symm_apply, ContinuousMap.comp_apply, Path.coe_toContinuousMap]
    rw [Path.trans_apply]
    have hle : (concatParam (bary2 (1 - (t : ℝ)) (t : ℝ) 0
        (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg t) le_rfl (by ring)) : ℝ) ≤
        1 / 2 := by
      change (t : ℝ) / 2 + 0 ≤ 1 / 2
      linarith [unitInterval.le_one t]
    simp only [hle, ↓reduceDIte]
    congr 1
    apply Subtype.ext
    change 2 * ((t : ℝ) / 2 + 0) = (t : ℝ)
    ring
  refine ⟨-Finsupp.single τ 1, ?_⟩
  rw [map_neg, boundary₂_single_one, h0, h1, h2]
  change -(pathToChain γ₂ - pathToChain (γ₁.trans γ₂) + pathToChain γ₁) =
    pathToChain (γ₁.trans γ₂) - pathToChain γ₁ - pathToChain γ₂
  abel

/-- Lower triangle `(w₀, w₁, w₂) ↦ (w₂, w₁ + w₂)` of the square `I × I`. -/
private def lowerTri : C(StdSimplex ℝ (Fin 3), I × I) where
  toFun w :=
    (⟨w.weights 2, ⟨StdSimplex.weights_nonneg 2, by
      have h0 : 0 ≤ w.weights 0 := StdSimplex.weights_nonneg 0
      have h1 : 0 ≤ w.weights 1 := StdSimplex.weights_nonneg 1
      have hs := weights_sum_fin3 w
      linarith⟩⟩,
     ⟨w.weights 1 + w.weights 2,
      ⟨add_nonneg (StdSimplex.weights_nonneg 1) (StdSimplex.weights_nonneg 2), by
      have h0 : 0 ≤ w.weights 0 := StdSimplex.weights_nonneg 0
      have hs := weights_sum_fin3 w
      linarith⟩⟩)
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.subtype_mk (by fun_prop) _
    · exact Continuous.subtype_mk (by fun_prop) _

/-- Upper triangle `(w₀, w₁, w₂) ↦ (w₁ + w₂, w₂)` of the square `I × I`. -/
private def upperTri : C(StdSimplex ℝ (Fin 3), I × I) where
  toFun w :=
    (⟨w.weights 1 + w.weights 2,
      ⟨add_nonneg (StdSimplex.weights_nonneg 1) (StdSimplex.weights_nonneg 2), by
      have h0 : 0 ≤ w.weights 0 := StdSimplex.weights_nonneg 0
      have hs := weights_sum_fin3 w
      linarith⟩⟩,
     ⟨w.weights 2, ⟨StdSimplex.weights_nonneg 2, by
      have h0 : 0 ≤ w.weights 0 := StdSimplex.weights_nonneg 0
      have h1 : 0 ≤ w.weights 1 := StdSimplex.weights_nonneg 1
      have hs := weights_sum_fin3 w
      linarith⟩⟩)
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.subtype_mk (by fun_prop) _
    · exact Continuous.subtype_mk (by fun_prop) _

/-- Homotopic paths (relative to endpoints) differ by a singular `1`-boundary:
`γ₁.Homotopic γ₂ → [γ₁] - [γ₂] ∈ im(∂₂)`. -/
lemma pathToChain_sub_mem_range_boundary₂_of_homotopic {X : TopCat.{0}} {x y : X}
    {γ₁ γ₂ : Path x y} (h : γ₁.Homotopic γ₂) :
    pathToChain γ₁ - pathToChain γ₂ ∈ (boundary₂ X).range := by
  obtain ⟨H⟩ := h
  let τ₁ : SingularSimplex X 2 :=
    (simplexEquiv X 2).symm (H.toContinuousMap.comp lowerTri)
  let τ₂ : SingularSimplex X 2 :=
    (simplexEquiv X 2).symm (H.toContinuousMap.comp upperTri)
  let diag : SingularSimplex X 1 :=
    (simplex1Equiv X).symm (H.toContinuousMap.comp ⟨fun t : I ↦ (t, t), by fun_prop⟩)
  have h10 : (TopCat.toSSet.obj X).δ 0 τ₁ = pathToSimplex (Path.refl y) := by
    apply (simplex1Equiv X).injective
    ext t
    rw [simplex1Equiv_δ_zero, simplex1Equiv_pathToSimplex]
    simp only [τ₁, Equiv.apply_symm_apply, ContinuousMap.comp_apply, Path.coe_toContinuousMap,
      Path.refl_apply]
    have hpt : lowerTri (bary2 0 (1 - (t : ℝ)) (t : ℝ) le_rfl
        (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg t) (by ring)) = (t, 1) := by
      ext <;> simp [lowerTri]
    rw [hpt]
    exact H.target t
  have h11 : (TopCat.toSSet.obj X).δ 1 τ₁ = diag := by
    apply (simplex1Equiv X).injective
    ext t
    rw [simplex1Equiv_δ_one]
    simp only [τ₁, diag, Equiv.apply_symm_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    congr 1
    ext <;> simp [lowerTri]
  have h12 : (TopCat.toSSet.obj X).δ 2 τ₁ = pathToSimplex γ₁ := by
    apply (simplex1Equiv X).injective
    ext t
    rw [simplex1Equiv_δ_two, simplex1Equiv_pathToSimplex]
    simp only [τ₁, Equiv.apply_symm_apply, ContinuousMap.comp_apply, Path.coe_toContinuousMap]
    have hpt : lowerTri (bary2 (1 - (t : ℝ)) (t : ℝ) 0
        (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg t) le_rfl (by ring)) =
        (0, t) := by
      ext <;> simp [lowerTri]
    rw [hpt]
    exact H.apply_zero t
  have h20 : (TopCat.toSSet.obj X).δ 0 τ₂ = pathToSimplex γ₂ := by
    apply (simplex1Equiv X).injective
    ext t
    rw [simplex1Equiv_δ_zero, simplex1Equiv_pathToSimplex]
    simp only [τ₂, Equiv.apply_symm_apply, ContinuousMap.comp_apply, Path.coe_toContinuousMap]
    have hpt : upperTri (bary2 0 (1 - (t : ℝ)) (t : ℝ) le_rfl
        (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg t) (by ring)) = (1, t) := by
      ext <;> simp [upperTri]
    rw [hpt]
    exact H.apply_one t
  have h21 : (TopCat.toSSet.obj X).δ 1 τ₂ = diag := by
    apply (simplex1Equiv X).injective
    ext t
    rw [simplex1Equiv_δ_one]
    simp only [τ₂, diag, Equiv.apply_symm_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    congr 1
    ext <;> simp [upperTri]
  have h22 : (TopCat.toSSet.obj X).δ 2 τ₂ = pathToSimplex (Path.refl x) := by
    apply (simplex1Equiv X).injective
    ext t
    rw [simplex1Equiv_δ_two, simplex1Equiv_pathToSimplex]
    simp only [τ₂, Equiv.apply_symm_apply, ContinuousMap.comp_apply, Path.coe_toContinuousMap,
      Path.refl_apply]
    have hpt : upperTri (bary2 (1 - (t : ℝ)) (t : ℝ) 0
        (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg t) le_rfl (by ring)) =
        (t, 0) := by
      ext <;> simp [upperTri]
    rw [hpt]
    exact H.source t
  obtain ⟨cx, hcx⟩ := pathToChain_refl_mem_range_boundary₂ X x
  obtain ⟨cy, hcy⟩ := pathToChain_refl_mem_range_boundary₂ X y
  refine ⟨Finsupp.single τ₁ 1 - Finsupp.single τ₂ 1 - cy + cx, ?_⟩
  rw [map_add, map_sub, map_sub, boundary₂_single_one, boundary₂_single_one,
    h10, h11, h12, h20, h21, h22, hcx, hcy]
  change (pathToChain (Path.refl y) - Finsupp.single diag 1 + pathToChain γ₁) -
      (pathToChain γ₂ - Finsupp.single diag 1 + pathToChain (Path.refl x)) -
      pathToChain (Path.refl y) + pathToChain (Path.refl x) =
    pathToChain γ₁ - pathToChain γ₂
  abel

/-- Reversing a path negates its `1`-chain up to a singular `1`-boundary:
`[γ.symm] + [γ] ∈ im(∂₂)`. -/
lemma pathToChain_symm_add_mem_range_boundary₂ {X : TopCat.{0}} {x y : X} (γ : Path x y) :
    pathToChain γ.symm + pathToChain γ ∈ (boundary₂ X).range := by
  have h1 := pathToChain_trans_sub_mem_range_boundary₂ γ γ.symm
  have h2 := pathToChain_sub_mem_range_boundary₂_of_homotopic (Path.Homotopic.trans_symm γ)
  have h3 := pathToChain_refl_mem_range_boundary₂ X x
  have hsum : (-(pathToChain (γ.trans γ.symm) - pathToChain γ - pathToChain γ.symm)) +
      (pathToChain (γ.trans γ.symm) - pathToChain (Path.refl x)) +
      pathToChain (Path.refl x) ∈ (boundary₂ X).range :=
    add_mem (add_mem (neg_mem h1) h2) h3
  convert hsum using 1
  abel

end BoundaryWitnesses

section HurewiczHomomorphism

/-- The Hurewicz homomorphism `π₁(X, x₀) →* Multiplicative H₁(X; ℤ)` sending the homotopy class
of a loop `γ` to the homology class of its singular `1`-cycle `[γ]`. -/
def hurewiczHom (X : TopCat.{0}) (x₀ : X) :
    FundamentalGroup X x₀ →* Multiplicative (singularHomology₁ X) where
  toFun γ :=
    Quotient.liftOn γ.asHom
      (fun p : Path x₀ x₀ ↦ Multiplicative.ofAdd (toH₁ X (loopToCycle p)))
      (fun p₁ p₂ hp ↦ by
        apply congr_arg Multiplicative.ofAdd
        rw [toH₁_eq_iff]
        exact pathToChain_sub_mem_range_boundary₂_of_homotopic hp)
  map_one' := by
    change Multiplicative.ofAdd (toH₁ X (loopToCycle (Path.refl x₀))) = Multiplicative.ofAdd 0
    apply congr_arg Multiplicative.ofAdd
    rw [toH₁_eq_zero_iff]
    exact pathToChain_refl_mem_range_boundary₂ X x₀
  map_mul' γ₁ γ₂ := by
    obtain ⟨p₁, hp₁⟩ : ∃ p₁ : Path x₀ x₀, γ₁ = .of (.mk p₁) := by
      rcases Quotient.exists_rep γ₁.asHom with ⟨p₁, hp₁⟩
      exact ⟨p₁, by ext : 1; exact hp₁.symm⟩
    obtain ⟨p₂, hp₂⟩ : ∃ p₂ : Path x₀ x₀, γ₂ = .of (.mk p₂) := by
      rcases Quotient.exists_rep γ₂.asHom with ⟨p₂, hp₂⟩
      exact ⟨p₂, by ext : 1; exact hp₂.symm⟩
    subst hp₁; subst hp₂
    change Multiplicative.ofAdd (toH₁ X (loopToCycle (p₂.trans p₁))) =
      Multiplicative.ofAdd (toH₁ X (loopToCycle p₁) + toH₁ X (loopToCycle p₂))
    apply congr_arg Multiplicative.ofAdd
    rw [add_comm, ← map_add, toH₁_eq_iff]
    obtain ⟨c, hc⟩ := pathToChain_trans_sub_mem_range_boundary₂ p₂ p₁
    refine ⟨c, ?_⟩
    rw [hc]
    change pathToChain (p₂.trans p₁) - pathToChain p₂ - pathToChain p₁ =
      pathToChain (p₂.trans p₁) - (pathToChain p₂ + pathToChain p₁)
    abel

@[simp]
lemma hurewiczHom_apply_mk (X : TopCat.{0}) {x₀ : X} (γ : Path x₀ x₀) :
    hurewiczHom X x₀ (.of (.mk γ)) = Multiplicative.ofAdd (toH₁ X (loopToCycle γ)) :=
  rfl

/-- Naturality of `hurewiczHom` with respect to a continuous map `f : X ⟶ Y`. -/
lemma hurewiczHom_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (x₀ : X)
    (γ : FundamentalGroup X x₀) :
    singularHomology₁Map f (Multiplicative.toAdd (hurewiczHom X x₀ γ)) =
      Multiplicative.toAdd (hurewiczHom Y (f x₀) (FundamentalGroup.map f.hom x₀ γ)) := by
  obtain ⟨p, rfl⟩ : ∃ p : Path x₀ x₀, γ = .of (.mk p) := by
    rcases Quotient.exists_rep γ.asHom with ⟨p, hp⟩
    exact ⟨p, by ext : 1; exact hp.symm⟩
  change singularHomology₁Map f (toH₁ X (loopToCycle p)) =
    toH₁ Y (loopToCycle (p.map f.hom.continuous))
  rw [singularHomology₁Map_toH₁, mapCycles₁_loopToCycle]

/-- Naturality of `hurewiczHom` with respect to a pointed continuous map `f : X ⟶ Y`
with `h : f x₀ = y₀`. -/
lemma hurewiczHom_natural_ofEq {X Y : TopCat.{0}} (f : X ⟶ Y) {x₀ : X} {y₀ : Y}
    (h : f x₀ = y₀) (γ : FundamentalGroup X x₀) :
    singularHomology₁Map f (Multiplicative.toAdd (hurewiczHom X x₀ γ)) =
      Multiplicative.toAdd (hurewiczHom Y y₀ (FundamentalGroup.mapOfEq f.hom h γ)) := by
  subst h
  obtain ⟨p, rfl⟩ : ∃ p : Path x₀ x₀, γ = .of (.mk p) := by
    rcases Quotient.exists_rep γ.asHom with ⟨p, hp⟩
    exact ⟨p, by ext : 1; exact hp.symm⟩
  rw [FundamentalGroup.mapOfEq_apply]
  change singularHomology₁Map f (toH₁ X (loopToCycle p)) =
    toH₁ Y (loopToCycle ((p.map f.hom.continuous).cast rfl rfl))
  rw [singularHomology₁Map_toH₁, mapCycles₁_loopToCycle]
  rfl

/-- The abelianized Hurewicz homomorphism
`Additive (Abelianization (FundamentalGroup X x₀)) →+ H₁(X; ℤ)`. -/
def hurewiczAbHom (X : TopCat.{0}) (x₀ : X) :
    Additive (Abelianization (FundamentalGroup X x₀)) →+ singularHomology₁ X where
  toFun a := Multiplicative.toAdd (Abelianization.lift (hurewiczHom X x₀) (Additive.toMul a))
  map_zero' := by simp
  map_add' a b := by simp

/-- The abelianized Hurewicz homomorphism as a morphism in `AddCommGrpCat.{0}`. -/
def hurewiczAbMorph (X : TopCat.{0}) (x₀ : X) :
    AddCommGrpCat.of (Additive (Abelianization (FundamentalGroup X x₀))) ⟶ singularHomology₁ X :=
  AddCommGrpCat.ofHom (hurewiczAbHom X x₀)

@[simp]
lemma hurewiczAbHom_of (X : TopCat.{0}) {x₀ : X} (γ : FundamentalGroup X x₀) :
    hurewiczAbHom X x₀ (Additive.ofMul (Abelianization.of γ)) =
      Multiplicative.toAdd (hurewiczHom X x₀ γ) :=
  rfl

@[simp]
lemma hurewiczAbHom_of_mk (X : TopCat.{0}) {x₀ : X} (γ : Path x₀ x₀) :
    hurewiczAbHom X x₀ (Additive.ofMul (Abelianization.of (.of (.mk γ)))) =
      toH₁ X (loopToCycle γ) :=
  rfl

/-- Naturality of `hurewiczAbHom` with respect to a continuous map `f : X ⟶ Y`. -/
lemma hurewiczAbHom_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (x₀ : X)
    (a : Additive (Abelianization (FundamentalGroup X x₀))) :
    singularHomology₁Map f (hurewiczAbHom X x₀ a) =
      hurewiczAbHom Y (f x₀)
        (Additive.ofMul (Abelianization.map (FundamentalGroup.map f.hom x₀) (Additive.toMul a))) := by
  induction a using Additive.rec with
  | ofMul g =>
    refine QuotientGroup.induction_on g fun γ ↦ ?_
    change singularHomology₁Map f (hurewiczAbHom X x₀ (Additive.ofMul (Abelianization.of γ))) =
      hurewiczAbHom Y (f x₀)
        (Additive.ofMul (Abelianization.of (FundamentalGroup.map f.hom x₀ γ)))
    simpa [hurewiczAbHom_of] using hurewiczHom_natural f x₀ γ

/-- Naturality of `hurewiczAbHom` with respect to a pointed continuous map `f : X ⟶ Y`
with `h : f x₀ = y₀`. -/
lemma hurewiczAbHom_natural_ofEq {X Y : TopCat.{0}} (f : X ⟶ Y) {x₀ : X} {y₀ : Y}
    (h : f x₀ = y₀) (a : Additive (Abelianization (FundamentalGroup X x₀))) :
    singularHomology₁Map f (hurewiczAbHom X x₀ a) =
      hurewiczAbHom Y y₀
        (Additive.ofMul
          (Abelianization.map (FundamentalGroup.mapOfEq f.hom h) (Additive.toMul a))) := by
  induction a using Additive.rec with
  | ofMul g =>
    refine QuotientGroup.induction_on g fun γ ↦ ?_
    change singularHomology₁Map f (hurewiczAbHom X x₀ (Additive.ofMul (Abelianization.of γ))) =
      hurewiczAbHom Y y₀
        (Additive.ofMul (Abelianization.of (FundamentalGroup.mapOfEq f.hom h γ)))
    simpa [hurewiczAbHom_of] using hurewiczHom_natural_ofEq f h γ

/-- Categorical naturality square for `hurewiczAbMorph` in `AddCommGrpCat.{0}`. -/
lemma hurewiczAbMorph_natural {X Y : TopCat.{0}} (f : X ⟶ Y) {x₀ : X} {y₀ : Y}
    (h : f x₀ = y₀) :
    hurewiczAbMorph X x₀ ≫ singularHomology₁Map f =
      AddCommGrpCat.ofHom
        (Abelianization.map (FundamentalGroup.mapOfEq f.hom h)).toAdditive ≫
      hurewiczAbMorph Y y₀ := by
  apply AddCommGrpCat.hom_ext
  ext a
  exact hurewiczAbHom_natural_ofEq f h a

end HurewiczHomomorphism

end TruthMines.Core.AlgebraicTopology.Hurewicz
