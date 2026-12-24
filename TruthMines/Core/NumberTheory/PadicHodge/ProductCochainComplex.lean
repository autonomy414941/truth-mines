module

public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# Countable products of cochain complexes of modules

Use actual categorical products in each degree. The homology comparison
uses the established AB4* theorem for ModuleCat (exactness of products),
the native short-complex homology functor and its comparison for exact
functors. In particular the comparison has the actual coordinate
homology maps as its projections.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory Limits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [CommRing k]
variable (C : ℕ → CochainComplex (ModuleCat k) ℕ)

/-- The diagram of the terms of a family of cochain complexes in
one fixed degree. -/
def cochainDegreeDiagram (n : ℕ) : Discrete ℕ ⥤ ModuleCat k :=
  Discrete.functor (fun m => (C m).X n)

/-- The natural transformation of degree diagrams given by all
differentials of the family. -/
def cochainDifferentialDiagram (i j : ℕ) :
    cochainDegreeDiagram C i ⟶ cochainDegreeDiagram C j :=
  Discrete.natTrans fun m => (C m.as).d i j

/-- The actual termwise product cochain complex. -/
def productCochainComplex : CochainComplex (ModuleCat k) ℕ where
  X i := limit (cochainDegreeDiagram C i)
  d i j := lim.map (cochainDifferentialDiagram C i j)
  shape i j hij := by
    have h : cochainDifferentialDiagram C i j = 0 := by
      ext1
      funext m
      exact (C m.as).shape i j hij
    rw [h, Functor.map_zero]
  d_comp_d' i j l _ _ := by
    rw [← Functor.map_comp]
    have h : cochainDifferentialDiagram C i j ≫ cochainDifferentialDiagram C j l = 0 := by
      ext1
      funext m
      exact (C m.as).d_comp_d i j l
    rw [h, Functor.map_zero]

/-- The actual coordinate projection as a morphism of complexes. -/
def productCochainProjection (m : ℕ) : productCochainComplex C ⟶ C m where
  f n := limit.π (cochainDegreeDiagram C n) (Discrete.mk m)
  comm' i j _ := by
    exact (limit.map_π (cochainDifferentialDiagram C i j) (Discrete.mk m)).symm

/-- Coordinates of the termwise product, using the existing module
product comparison. -/
def productCochainCoordinate (n : ℕ) :
    ((productCochainComplex C).X n : Type) ≃ₗ[k] (∀ m, (C m).X n) :=
  (ModuleCat.piIsoPi (fun m => (C m).X n)).toLinearEquiv

@[simp] theorem productCochainCoordinate_apply (n m : ℕ)
    (x : (productCochainComplex C).X n) :
    productCochainCoordinate C n x m = (productCochainProjection C m).f n x := by
  exact congr($(ModuleCat.piIsoPi_hom_ker_subtype (fun m => (C m).X n) m) x)

theorem productCochainCoordinate_d (i j m : ℕ) (x : (productCochainComplex C).X i) :
    productCochainCoordinate C j ((productCochainComplex C).d i j x) m =
      (C m).d i j (productCochainCoordinate C i x m) := by
  rw [productCochainCoordinate_apply, productCochainCoordinate_apply]
  have h := (productCochainProjection C m).comm i j
  exact congrArg (fun f : (productCochainComplex C).X i ⟶ (C m).X j => f x) h.symm

/-- The discrete diagram of short complexes which computes homology
of the family in one fixed degree. -/
def cochainShortComplexDiagram (n : ℕ) :
    ShortComplex (Discrete ℕ ⥤ ModuleCat k) where
  X₁ := cochainDegreeDiagram C ((ComplexShape.up ℕ).prev n)
  X₂ := cochainDegreeDiagram C n
  X₃ := cochainDegreeDiagram C ((ComplexShape.up ℕ).next n)
  f := cochainDifferentialDiagram C ((ComplexShape.up ℕ).prev n) n
  g := cochainDifferentialDiagram C n ((ComplexShape.up ℕ).next n)
  zero := by
    ext1
    funext m
    exact (C m.as).d_comp_d _ _ _

/-- Evaluate the diagram's homology pointwise using the exact
evaluation functor. -/
def cochainHomologyDiagramIso (n : ℕ) :
    (cochainShortComplexDiagram C n).homology ≅
      Discrete.functor (fun m => (C m).homology n) :=
  Discrete.natIso fun m =>
    ((cochainShortComplexDiagram C n).mapHomologyIso
      ((evaluation (Discrete ℕ) (ModuleCat k)).obj m)).symm

/-- Homology of the product agrees with the categorical product
of homology, using exactness of module products. -/
def productCochainHomologyIso (n : ℕ) :
    (productCochainComplex C).homology n ≅ ∏ᶜ (fun m => (C m).homology n) :=
  ((cochainShortComplexDiagram C n).mapHomologyIso lim) ≪≫
    lim.mapIso (cochainHomologyDiagramIso C n)

theorem productCochainHomologyIso_projection (n m : ℕ) :
    (productCochainHomologyIso C n).hom ≫ Pi.π (fun m => (C m).homology n) m =
      HomologicalComplex.homologyMap (productCochainProjection C m) n := by
  let S := cochainShortComplexDiagram C n
  let E := (evaluation (Discrete ℕ) (ModuleCat k)).obj (Discrete.mk m)
  have he := (NatTrans.app_homology (lim.π (Discrete.mk m)) S)
  change limit.π S.homology (Discrete.mk m) =
    (S.mapHomologyIso lim).inv ≫
      ShortComplex.homologyMap (S.mapNatTrans (lim.π (Discrete.mk m))) ≫
      (S.mapHomologyIso E).hom at he
  change (S.mapHomologyIso lim).hom ≫
      (lim.map (cochainHomologyDiagramIso C n).hom ≫
        limit.π (Discrete.functor (fun m => (C m).homology n)) (Discrete.mk m)) =
    ShortComplex.homologyMap (S.mapNatTrans (lim.π (Discrete.mk m)))
  rw [limit.map_π, he]
  change (S.mapHomologyIso lim).hom ≫
      ((S.mapHomologyIso lim).inv ≫
        ShortComplex.homologyMap (S.mapNatTrans (lim.π (Discrete.mk m))) ≫
        (S.mapHomologyIso E).hom) ≫ (S.mapHomologyIso E).inv = _
  simp [Category.assoc]

/-- The usual product of native homology modules, with the canonical
coordinate homology maps. -/
def productCochainHomologyEquiv (n : ℕ) :
    ((productCochainComplex C).homology n : Type) ≃ₗ[k] (∀ m, (C m).homology n) :=
  ((productCochainHomologyIso C n) ≪≫
    ModuleCat.piIsoPi (fun m => (C m).homology n)).toLinearEquiv

@[simp] theorem productCochainHomologyEquiv_apply (n m : ℕ)
    (x : (productCochainComplex C).homology n) :
    productCochainHomologyEquiv C n x m =
      HomologicalComplex.homologyMap (productCochainProjection C m) n x := by
  have h := productCochainHomologyIso_projection C n m
  have h' := ModuleCat.piIsoPi_hom_ker_subtype (fun m => (C m).homology n) m
  change ((ModuleCat.piIsoPi (fun m => (C m).homology n)).hom
    ((productCochainHomologyIso C n).hom x)) m = _
  rw [show ((ModuleCat.piIsoPi (fun m => (C m).homology n)).hom
      ((productCochainHomologyIso C n).hom x)) m =
    Pi.π (fun m => (C m).homology n) m ((productCochainHomologyIso C n).hom x)
    from congr($h' ((productCochainHomologyIso C n).hom x))]
  exact congr($h x)

end TruthMines.Core.NumberTheory.PadicHodge
