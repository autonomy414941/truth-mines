module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.IntrinsicAtiyahInterchange
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricZerothJet

/-! # The normalized Hochschild characteristic of an arbitrary derived coefficient

A canonical change of tensor parentheses is assembled from actual jet
sequence isomorphisms, chart sheafification counits and the exact
cotangent-tensor localization isomorphism. It converts the native bar
transgressions to powers of the original coefficient's Atiyah class. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry DerivedCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f] (M : CochainComplex X.Modules ℤ)

abbrev jetTowerSource (n : ℕ) : Q.obj (actedJetSequence f M n).X₃ ≅ Q.obj (orderedTensorValue f M n) :=
  Q.mapIso (ShortComplex.π₃.mapIso (intrinsicJetSequenceIso f M n) ≪≫ complexChartCounit _)

abbrev jetTowerTarget (n : ℕ) :
    Q.obj (actedJetSequence f M n).X₁ ≅ (intrinsicCotangentAction f).obj (Q.obj (orderedTensorValue f M n)) :=
  Q.mapIso (ShortComplex.π₁.mapIso (intrinsicJetSequenceIso f M n) ≪≫ intrinsicCotangentIso f _) ≪≫
    ((ordinaryExteriorAction f 1).mapDerivedCategoryFactors.app _).symm

theorem jetTowerBoundary (n : ℕ) :
    triangleOfSESδ (actedJetSequence_exact f M n) ≫ (jetTowerTarget f M n).hom⟦(1 : ℤ)⟧' =
    (jetTowerSource f M n).hom ≫ (derivedJetAtiyah f).app (Q.obj (orderedTensorValue f M n)) := by
  let T := orderedTensorValue f M n
  let i := intrinsicJetSequenceIso f M n
  let e := (ordinaryExteriorAction f 1).mapDerivedCategoryFactors.app T
  let c := intrinsicCotangentIso f T
  have h : (jetTowerTarget f M n).hom ≫ e.hom = Q.map i.hom.τ₁ ≫ Q.map c.hom := by
    change (Q.map (i.hom.τ₁ ≫ c.hom) ≫ e.inv) ≫ e.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Q.map_comp]
  apply (cancel_mono (e.hom⟦(1 : ℤ)⟧')).mp
  rw [Category.assoc, ← (shiftFunctor _ (1 : ℤ)).map_comp, h, CategoryTheory.Functor.map_comp,
    ← Category.assoc, intrinsicJetBoundary, Category.assoc, Category.assoc]
  have hd : (derivedJetAtiyah f).app (Q.obj T) ≫ e.hom⟦(1 : ℤ)⟧' = (cochainAtiyahWithForms f).app T :=
    derivedAtiyah_coordinates f T
  rw [hd]
  rfl

/-- These coordinates are determined solely by the tensor product and
the rows, not chosen by inverting or matching the classes. -/
def tensorWordCoordinates : (n : ℕ) → Q.obj (actedJetSequence f M n).X₃ ≅
    tensorIter (intrinsicCotangentAction f) (Q.obj M) n
  | 0 => Q.mapIso (actualJetZeroTarget f M)
  | n+1 => jetTowerTarget f M n ≪≫ (intrinsicCotangentAction f).mapIso
      ((jetTowerSource f M n).symm ≪≫ tensorWordCoordinates n)

theorem tensorWordBoundary (n : ℕ) :
    triangleOfSESδ (actedJetSequence_exact f M n) ≫ (tensorWordCoordinates f M (n+1)).hom⟦(1 : ℤ)⟧' =
    (tensorWordCoordinates f M n).hom ≫ (derivedJetAtiyah f).app (tensorIter (intrinsicCotangentAction f) (Q.obj M) n) := by
  let F := intrinsicCotangentAction f
  let a := derivedJetAtiyah f
  let g := (jetTowerSource f M n).inv ≫ (tensorWordCoordinates f M n).hom
  have hn : a.app _ ≫ (F.map g)⟦(1 : ℤ)⟧' = g ≫ a.app _ := (a.naturality g).symm
  change _ ≫ ((jetTowerTarget f M n).hom ≫ F.map g)⟦(1 : ℤ)⟧' = _
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc, jetTowerBoundary, Category.assoc, hn]
  simp only [g, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rfl

private theorem shiftedWordSquare {D : Type u} [Category.{v} D] [HasShift D ℤ]
    {A B C A' B' C' : D} {i j l : ℤ} (h : j+i=l)
    (x : ShiftedHom A B i) (x' : ShiftedHom A' B' i)
    (y : ShiftedHom B C j) (y' : ShiftedHom B' C' j)
    (s : A ⟶ A') (t : B ⟶ B') (u : C ⟶ C')
    (hx : x ≫ t⟦i⟧' = s ≫ x') (hy : y ≫ u⟦j⟧' = t ≫ y') :
    x.comp y h ≫ u⟦l⟧' = s ≫ x'.comp y' h := by
  have hc : (shiftFunctorAdd' D j i l h).inv.app C ≫ u⟦l⟧' =
      u⟦j⟧'⟦i⟧' ≫ (shiftFunctorAdd' D j i l h).inv.app C' :=
    ((shiftFunctorAdd' D j i l h).inv.naturality u).symm
  simp only [ShiftedHom.comp, Category.assoc]
  rw [hc, ← (shiftFunctor D i).map_comp_assoc, hy, CategoryTheory.Functor.map_comp, Category.assoc,
    reassoc_of% hx]

variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)]

theorem tensorWord_fullPower (n : ℕ) :
    complexOrderedJetPower f M n ≫ (tensorWordCoordinates f M n).hom⟦(n : ℤ)⟧' =
    Q.map (globalJetAugmentation f M) ≫ successiveBoundaryPower (intrinsicCotangentAction f) (derivedJetAtiyah f) (Q.obj M) n := by
  induction n with
  | zero =>
    have hz := zeroJet_is_augmentation f M
    rw [ShiftedHom.comp_mk₀] at hz
    refine hz.trans ?_
    change _ ≫ _ = _ ≫ 𝟙 _ ≫ _
    rw [Category.id_comp]
    rfl
  | succ n ih =>
    exact shiftedWordSquare (by omega) _ _ _ _ _ _ _ ih (tensorWordBoundary f M n)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
