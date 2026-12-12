import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Definitions for Higher-Dimensional Erdős–Szekeres Numbers and Convex Holes

This module defines strict general position (`InGeneralPosition`), convex position
(`InConvexPosition`), empty convex polytopes / convex holes (`IsConvexHole`), the existence
predicates `HasConvexPolytope` and `HasConvexHole`, and the exact `ENat` thresholds
`erdosSzekeresThreshold` and `convexHoleThreshold`, together with the witness-to-threshold
lower-bound bridges.
-/

set_option autoImplicit false

namespace TruthMines.HigherDimErdosSzekeres

/-- A finite point set `pts` in `ℝ^dim` is in strict general position if every `(dim + 1)`-element
subset of `pts` is affinely independent over `ℝ`. -/
def InGeneralPosition (dim : ℕ) (pts : Finset (Fin dim → ℝ)) : Prop :=
  ∀ sub : Finset (Fin dim → ℝ), sub ⊆ pts → sub.card = dim + 1 →
    AffineIndependent ℝ (fun pt : sub => (pt : Fin dim → ℝ))

/-- A finite point set `sub` in `ℝ^dim` is in convex position if no point of `sub` lies in the
convex hull of the remaining points of `sub`. -/
def InConvexPosition (dim : ℕ) (sub : Finset (Fin dim → ℝ)) : Prop :=
  ∀ pt ∈ sub, pt ∉ convexHull ℝ ((sub.erase pt : Finset (Fin dim → ℝ)) : Set (Fin dim → ℝ))

/-- A subset `sub` of `pts` is a convex hole (empty convex polytope) in `pts` if `sub` is in convex
position and no point of `pts \ sub` lies in `convexHull ℝ sub`. -/
def IsConvexHole (dim : ℕ) (pts sub : Finset (Fin dim → ℝ)) : Prop :=
  sub ⊆ pts ∧ InConvexPosition dim sub ∧
    ∀ pt ∈ pts, pt ∉ sub → pt ∉ convexHull ℝ (sub : Set (Fin dim → ℝ))

/-- `pts` contains a `size`-element subset in convex position (a convex `size`-polytope). -/
def HasConvexPolytope (dim size : ℕ) (pts : Finset (Fin dim → ℝ)) : Prop :=
  ∃ sub ⊆ pts, sub.card = size ∧ InConvexPosition dim sub

/-- `pts` contains a `size`-element convex hole. -/
def HasConvexHole (dim size : ℕ) (pts : Finset (Fin dim → ℝ)) : Prop :=
  ∃ sub : Finset (Fin dim → ℝ), sub.card = size ∧ IsConvexHole dim pts sub

/-- Every convex `size`-hole is in particular a convex `size`-polytope. -/
theorem hasConvexPolytope_of_hasConvexHole {dim size : ℕ} {pts : Finset (Fin dim → ℝ)}
    (hHole : HasConvexHole dim size pts) : HasConvexPolytope dim size pts := by
  rcases hHole with ⟨sub, hCard, hSub, hConv, _⟩
  exact ⟨sub, hSub, hCard, hConv⟩

/-- Absence of a convex `size`-polytope immediately implies absence of a convex `size`-hole. -/
theorem not_hasConvexHole_of_not_hasConvexPolytope {dim size : ℕ} {pts : Finset (Fin dim → ℝ)}
    (hNoPoly : ¬ HasConvexPolytope dim size pts) : ¬ HasConvexHole dim size pts :=
  fun hHole => hNoPoly (hasConvexPolytope_of_hasConvexHole hHole)

/-- Strict general position is hereditary under taking subsets. -/
theorem inGeneralPosition_subset {dim : ℕ} {sub pts : Finset (Fin dim → ℝ)}
    (hSub : sub ⊆ pts) (hGen : InGeneralPosition dim pts) : InGeneralPosition dim sub :=
  fun facet hFacet hCard => hGen facet (hFacet.trans hSub) hCard

/-- Convex position is hereditary under taking subsets. -/
theorem inConvexPosition_subset {dim : ℕ} {sub ambient : Finset (Fin dim → ℝ)}
    (hSub : sub ⊆ ambient) (hConv : InConvexPosition dim ambient) :
    InConvexPosition dim sub := by
  intro pt hPt hInHull
  refine hConv pt (hSub hPt) (convexHull_mono ?_ hInHull)
  intro elem hElem
  simp only [Finset.mem_coe, Finset.mem_erase] at hElem ⊢
  exact ⟨hElem.left, hSub hElem.right⟩

/-- Adjoining one point to a configuration without a convex `size`-polytope produces a
configuration without a convex `(size + 1)`-polytope. -/
theorem not_hasConvexPolytope_succ_of_insert {dim size : ℕ}
    {pts : Finset (Fin dim → ℝ)} (newPt : Fin dim → ℝ)
    (hNoPoly : ¬ HasConvexPolytope dim size pts) :
    ¬ HasConvexPolytope dim (size + 1) (insert newPt pts) := by
  rintro ⟨sub, hSub, hCard, hConv⟩
  have hEraseSub : sub.erase newPt ⊆ pts := by
    intro elem hElem
    rcases Finset.mem_erase.mp hElem with ⟨hNe, hInSub⟩
    rcases Finset.mem_insert.mp (hSub hInSub) with hEq | hInPts
    · exact absurd hEq hNe
    · exact hInPts
  have hSizeLe : size ≤ (sub.erase newPt).card := by
    by_cases hMem : newPt ∈ sub
    · have hEq := Finset.card_erase_of_mem hMem
      omega
    · rw [Finset.erase_eq_of_notMem hMem, hCard]
      omega
  rcases Finset.exists_subset_card_eq hSizeLe with ⟨core, hCoreErase, hCoreCard⟩
  have hCoreSub : core ⊆ sub := hCoreErase.trans (Finset.erase_subset newPt sub)
  exact hNoPoly ⟨core, hCoreErase.trans hEraseSub, hCoreCard, inConvexPosition_subset hCoreSub hConv⟩

/-- Containing a convex `size`-polytope is upward-monotone under inclusion of point sets. -/
theorem hasConvexPolytope_mono {dim size : ℕ} {sub pts : Finset (Fin dim → ℝ)}
    (hSub : sub ⊆ pts) (hPoly : HasConvexPolytope dim size sub) :
    HasConvexPolytope dim size pts := by
  rcases hPoly with ⟨facet, hFacet, hCard, hConv⟩
  exact ⟨facet, hFacet.trans hSub, hCard, hConv⟩

/-- The exact higher-dimensional Erdős–Szekeres number `g^(dim)(size)` as an `ENat`: the least
cardinality `n` such that every `n`-point finite subset of `ℝ^dim` in strict general position
contains a `size`-element subset in convex position. -/
noncomputable def erdosSzekeresThreshold (dim size : ℕ) : ENat :=
  sInf {bound : ENat |
    ∃ cardBound : ℕ, bound = (cardBound : ENat) ∧
      ∀ pts : Finset (Fin dim → ℝ), pts.card = cardBound →
        InGeneralPosition dim pts → HasConvexPolytope dim size pts}

/-- The exact higher-dimensional convex hole number `h^(dim)(size)` as an `ENat`: the least
cardinality `n` such that every `n`-point finite subset of `ℝ^dim` in strict general position
contains a `size`-element convex hole. -/
noncomputable def convexHoleThreshold (dim size : ℕ) : ENat :=
  sInf {bound : ENat |
    ∃ cardBound : ℕ, bound = (cardBound : ENat) ∧
      ∀ pts : Finset (Fin dim → ℝ), pts.card = cardBound →
        InGeneralPosition dim pts → HasConvexHole dim size pts}

/-- For all `dim` and `size`, `g^(dim)(size) ≤ h^(dim)(size)`. -/
theorem erdosSzekeresThreshold_le_convexHoleThreshold (dim size : ℕ) :
    erdosSzekeresThreshold dim size ≤ convexHoleThreshold dim size := by
  refine sInf_le_sInf fun bound hBound => ?_
  rcases hBound with ⟨cardBound, rfl, hAll⟩
  exact ⟨cardBound, rfl, fun pts hCard hGen =>
    hasConvexPolytope_of_hasConvexHole (hAll pts hCard hGen)⟩

/-- A `witnessCard`-point general-position configuration with no convex `size`-polytope forces any
universal Erdős–Szekeres threshold `targetCard` to satisfy `witnessCard + 1 ≤ targetCard`. -/
theorem card_gt_of_no_convex_polytope {dim size witnessCard targetCard : ℕ}
    (hWitness : ∃ pts : Finset (Fin dim → ℝ),
      pts.card = witnessCard ∧ InGeneralPosition dim pts ∧ ¬ HasConvexPolytope dim size pts)
    (hAll : ∀ pts : Finset (Fin dim → ℝ), pts.card = targetCard →
      InGeneralPosition dim pts → HasConvexPolytope dim size pts) :
    witnessCard + 1 ≤ targetCard := by
  rcases hWitness with ⟨pts, hCard, hGen, hNoPoly⟩
  by_contra hLt
  have hLe : targetCard ≤ pts.card := by omega
  rcases Finset.exists_subset_card_eq hLe with ⟨sub, hSub, hSubCard⟩
  exact hNoPoly (hasConvexPolytope_mono hSub (hAll sub hSubCard (inGeneralPosition_subset hSub hGen)))

/-- A `witnessCard`-point general-position counterexample with no convex `size`-polytope certifies
`witnessCard + 1 ≤ erdosSzekeresThreshold dim size`. -/
theorem erdosSzekeresThreshold_ge_of_witness {dim size witnessCard : ℕ}
    (hWitness : ∃ pts : Finset (Fin dim → ℝ),
      pts.card = witnessCard ∧ InGeneralPosition dim pts ∧ ¬ HasConvexPolytope dim size pts) :
    ((witnessCard + 1 : ℕ) : ENat) ≤ erdosSzekeresThreshold dim size := by
  refine le_sInf fun bound hBound => ?_
  rcases hBound with ⟨cardBound, rfl, hAll⟩
  exact Nat.cast_le.mpr (card_gt_of_no_convex_polytope hWitness hAll)

/-- A `witnessCard`-point general-position counterexample with no convex `size`-polytope also
certifies `witnessCard + 1 ≤ convexHoleThreshold dim size`. -/
theorem convexHoleThreshold_ge_of_no_polytope_witness {dim size witnessCard : ℕ}
    (hWitness : ∃ pts : Finset (Fin dim → ℝ),
      pts.card = witnessCard ∧ InGeneralPosition dim pts ∧ ¬ HasConvexPolytope dim size pts) :
    ((witnessCard + 1 : ℕ) : ENat) ≤ convexHoleThreshold dim size :=
  (erdosSzekeresThreshold_ge_of_witness hWitness).trans
    (erdosSzekeresThreshold_le_convexHoleThreshold dim size)

end TruthMines.HigherDimErdosSzekeres
