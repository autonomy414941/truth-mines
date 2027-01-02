module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Faithfully Flat Descent Cohomology (Amitsur Complex with Module Coefficients)

Definitions and theorem statements for [Stacks Project, Lemma 59.16.4 (tag 03OA)](https://stacks.math.columbia.edu/tag/03OA):
given a faithfully flat commutative ring homomorphism `f : R →+* A` and any `R`-module `M`, the
augmented unit-insertion cochain complex formed from iterated scalar extension and restriction is
exact in every degree, while the unaugmented complex starting at `A ⊗[R] M` has vanishing cohomology
in all positive degrees and degree-zero cohomology canonically isomorphic to `M`.
-/

@[expose] public section

open CategoryTheory Limits ModuleCat
open scoped TensorProduct ChangeOfRings

universe u v u' v'

noncomputable section

namespace TruthMines.Algebra.FlatDescentCohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section UnitComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- The terms of the augmented unit complex of an adjunction, starting with the original object at
degree zero. -/
def augmentedObj (M : C) : ℕ → C
  | 0 => M
  | n + 1 => (F ⋙ G).obj (augmentedObj M n)

/-- The adjunction unit as a morphism between successive augmented terms. -/
def augmentedUnit (M : C) (n : ℕ) :
    augmentedObj (F := F) (G := G) M n ⟶ augmentedObj (F := F) (G := G) M (n + 1) :=
  adj.unit.app _

/-- Shift a morphism one functorial position forward along `F ⋙ G`. -/
def augmentedShift (M : C) (n : ℕ)
    (m : augmentedObj (F := F) (G := G) M n ⟶ augmentedObj (F := F) (G := G) M (n + 1)) :
    augmentedObj (F := F) (G := G) M (n + 1) ⟶ augmentedObj (F := F) (G := G) M (n + 2) :=
  (F ⋙ G).map m

/-- The elementary coface maps inserting the adjunction unit at any tensor position. -/
def augmentedFace (M : C) : (n : ℕ) → Fin (n + 1) →
    (augmentedObj (F := F) (G := G) M n ⟶ augmentedObj (F := F) (G := G) M (n + 1))
  | 0, _ => augmentedUnit adj M 0
  | n + 1, i =>
    Fin.cases (augmentedUnit adj M (n + 1)) (fun j => augmentedShift M n (augmentedFace M n j)) i

/-- The alternating differential on the augmented terms, defined recursively as unit insertion at
the first position minus the `F ⋙ G`-shift of the preceding differential. -/
def augmentedDifferential (M : C) : (n : ℕ) →
    (augmentedObj (F := F) (G := G) M n ⟶ augmentedObj (F := F) (G := G) M (n + 1))
  | 0 => augmentedUnit adj M 0
  | n + 1 => augmentedUnit adj M (n + 1) -
      augmentedShift M n (augmentedDifferential M n)

/-- Native augmented cochain complex in `C` constructed from a proof that consecutive
`augmentedDifferential` morphisms compose to zero. -/
def augmentedComplex (M : C)
    (hcomp : ∀ n : ℕ, augmentedDifferential adj M n ≫ augmentedDifferential adj M (n + 1) = 0) :
    CochainComplex C ℕ :=
  CochainComplex.of (augmentedObj (F := F) (G := G) M) (augmentedDifferential adj M) hcomp

/-- The adjunction counit provides the extra contracting homotopy after applying `F`. -/
def contraction (M : C) (n : ℕ) :
    F.obj (augmentedObj (F := F) (G := G) M (n + 1)) ⟶
      F.obj (augmentedObj (F := F) (G := G) M n) :=
  adj.counit.app _

end UnitComplex

section ModuleCoefficients

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
variable (M : ModuleCat.{u} R)

/-- Degree-`n` term of the augmented module complex: `M` at `n = 0` and iterated base-changed
tensors `(A ⊗[R] ·)^n M` for `n ≥ 1`. -/
abbrev moduleTerm (n : ℕ) : ModuleCat.{u} R :=
  augmentedObj (F := extendScalars.{u,u,u} f) (G := restrictScalars.{u,u,u} f) M n

/-- Degree-`n` alternating unit-insertion differential on `moduleTerm f M`. -/
abbrev moduleDifferential (n : ℕ) : moduleTerm f M n ⟶ moduleTerm f M (n + 1) :=
  augmentedDifferential (extendRestrictScalarsAdj.{u,u,u} f) M n

/-- The `i`-th elementary coface map on `moduleTerm f M n`. -/
abbrev moduleFace (n : ℕ) (i : Fin (n + 1)) : moduleTerm f M n ⟶ moduleTerm f M (n + 1) :=
  augmentedFace (extendRestrictScalarsAdj.{u,u,u} f) M n i

/-- The augmented Amitsur cochain complex with coefficients in `M` (`M` in degree `0`), constructed
from `CochainComplex.of` on `moduleTerm f M` and `moduleDifferential f M`. -/
def moduleAugmentedAmitsur
    (hcomp : ∀ n : ℕ, moduleDifferential f M n ≫ moduleDifferential f M (n + 1) = 0) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  augmentedComplex (extendRestrictScalarsAdj.{u,u,u} f) M hcomp

/-- The unaugmented Amitsur cochain complex with coefficients in `M` (`A ⊗[R] M` in degree `0`),
constructed from `CochainComplex.of` on `fun n => moduleTerm f M (n + 1)` and
`fun n => moduleDifferential f M (n + 1)`. -/
def moduleAmitsurComplex
    (hcomp : ∀ n : ℕ, moduleDifferential f M (n + 1) ≫ moduleDifferential f M (n + 2) = 0) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun n => moduleTerm f M (n + 1))
    (fun n => moduleDifferential f M (n + 1)) hcomp

end ModuleCoefficients

/-- **Generic additive-adjunction unit complex, alternating coface sum, and counit contraction.**
For any adjunction `adj : F ⊣ G` between additive functors on preadditive categories `C` and `D`
and any object `M : C`:
1. `augmentedUnit` is natural with respect to `augmentedShift`;
2. consecutive `augmentedDifferential` morphisms compose to zero (`d_n ≫ d_{n+1} = 0`), yielding
   the native cochain complex `augmentedComplex adj M hcomp`;
3. `augmentedDifferential adj M n` equals the full alternating coface sum
   `∑ i : Fin (n + 1), (-1)^i • augmentedFace adj M n i`; and
4. after applying the left adjoint `F`, the counit `contraction adj M` satisfies the triangle,
   shift-naturality, degree-zero retraction, and all-degree contracting-homotopy identities. -/
def Claim.additive_adjunction_unit_complex : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {D : Type u'} [Category.{v'} D] [Preadditive D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Additive] [G.Additive] (M : C),
      (∀ (n : ℕ) (m : augmentedObj (F := F) (G := G) M n ⟶ augmentedObj (F := F) (G := G) M (n + 1)),
        m ≫ augmentedUnit adj M (n + 1) = augmentedUnit adj M n ≫ augmentedShift M n m) ∧
      (∃ hcomp : ∀ n : ℕ, augmentedDifferential adj M n ≫ augmentedDifferential adj M (n + 1) = 0,
        (∀ n : ℕ, (augmentedComplex adj M hcomp).X n = augmentedObj (F := F) (G := G) M n) ∧
        (∀ n : ℕ, (augmentedComplex adj M hcomp).d n (n + 1) = augmentedDifferential adj M n)) ∧
      (∀ n : ℕ,
        augmentedDifferential adj M n =
          ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) • augmentedFace adj M n i) ∧
      (∀ n : ℕ, F.map (augmentedUnit adj M n) ≫ contraction adj M n =
        𝟙 (F.obj (augmentedObj (F := F) (G := G) M n))) ∧
      (∀ (n : ℕ) (m : augmentedObj (F := F) (G := G) M n ⟶ augmentedObj (F := F) (G := G) M (n + 1)),
        F.map (augmentedShift M n m) ≫ contraction adj M (n + 1) = contraction adj M n ≫ F.map m) ∧
      (F.map (augmentedDifferential adj M 0) ≫ contraction adj M 0 = 𝟙 (F.obj M)) ∧
      (∀ n : ℕ,
        F.map (augmentedDifferential adj M (n + 1)) ≫ contraction adj M (n + 1) +
          contraction adj M n ≫ F.map (augmentedDifferential adj M n) =
            𝟙 (F.obj (augmentedObj (F := F) (G := G) M (n + 1))))

/-- **Coface and alternating-differential structure of the Amitsur module complex.**
For every commutative ring map `f : R →+* A` and `R`-module `M`:
1. the zeroth coface inserts `(1 : A)` in the leading tensor factor (`1 ⊗ₜ m`),
2. higher cofaces act recursively inside the tensor product (`a ⊗ₜ moduleFace n i m`),
3. each differential equals the full alternating sum `∑ i, (-1)^i • moduleFace n i`, and
4. consecutive differentials compose to zero (`d_n ≫ d_{n+1} = 0`). -/
def Claim.moduleDifferential_coface_structure : Prop :=
  ∀ {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) (M : ModuleCat.{u} R),
    (∀ (n : ℕ) (m : moduleTerm f M n),
      moduleFace f M n 0 m = (1 : A) ⊗ₜ[R,f] m) ∧
    (∀ (n : ℕ) (i : Fin (n + 1)) (a : A) (m : moduleTerm f M n),
      moduleFace f M (n + 1) i.succ (a ⊗ₜ[R,f] m) = a ⊗ₜ[R,f] (moduleFace f M n i m)) ∧
    (∀ n : ℕ,
      moduleDifferential f M n =
        ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) • moduleFace f M n i) ∧
    (∀ n : ℕ, moduleDifferential f M n ≫ moduleDifferential f M (n + 1) = 0)

/-- **Stacks Project, Lemma 59.16.4 (tag 03OA) — Exactness of the augmented Amitsur complex.**
For every faithfully flat commutative ring homomorphism `f : R →+* A` and every `R`-module `M`,
the augmentation `M ⟶ A ⊗[R] M` is injective, every adjacent pair `(d_n, d_{n+1})` satisfies
`Function.Exact`, and the native augmented cochain complex `moduleAugmentedAmitsur f M hcomp` is
exact in every degree `n : ℕ`. -/
def Claim.faithfullyFlat_augmented_exact : Prop :=
  ∀ {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A), f.FaithfullyFlat →
    ∀ (M : ModuleCat.{u} R),
      Function.Injective (moduleDifferential f M 0) ∧
      (∀ n : ℕ, Function.Exact (moduleDifferential f M n) (moduleDifferential f M (n + 1))) ∧
      ∃ hcomp : ∀ n : ℕ, moduleDifferential f M n ≫ moduleDifferential f M (n + 1) = 0,
        ∀ n : ℕ, (moduleAugmentedAmitsur f M hcomp).ExactAt n

/-- **Stacks Project, Lemma 59.16.4 (tag 03OA) — Cohomology of the unaugmented Amitsur complex.**
For every faithfully flat commutative ring homomorphism `f : R →+* A` and every `R`-module `M`,
the native unaugmented Amitsur cochain complex `moduleAmitsurComplex f M hcomp` (starting at
`A ⊗[R] M` in degree `0`) is exact in every positive degree, has vanishing cohomology in all
positive degrees, and has degree-zero cohomology canonically isomorphic to `M` via the augmentation
`moduleDifferential f M 0` factoring through `iCycles 0` and `homologyπ 0`. -/
def Claim.faithfullyFlat_cohomology : Prop :=
  ∀ {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A), f.FaithfullyFlat →
    ∀ (M : ModuleCat.{u} R),
      ∃ hcomp : ∀ n : ℕ, moduleDifferential f M (n + 1) ≫ moduleDifferential f M (n + 2) = 0,
        (∀ n : ℕ, (moduleAmitsurComplex f M hcomp).ExactAt (n + 1)) ∧
        (∀ n : ℕ, IsZero ((moduleAmitsurComplex f M hcomp).homology (n + 1))) ∧
        ∃ e : M ≅ (moduleAmitsurComplex f M hcomp).homology 0,
          ∃ c : M ⟶ (moduleAmitsurComplex f M hcomp).cycles 0,
            c ≫ (moduleAmitsurComplex f M hcomp).homologyπ 0 = e.hom ∧
            c ≫ (moduleAmitsurComplex f M hcomp).iCycles 0 = moduleDifferential f M 0

end TruthMines.Algebra.FlatDescentCohomology
