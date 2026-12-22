module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Relative Hochschild homology valued in modules over the algebra

Use genuine left derived extension along the multiplication homomorphism.
Restriction of scalars gives the usual Tor over the enveloping algebra.
For a ground-flat algebra this is the standard Tor model of ordinary
relative Hochschild homology. No bar-complex comparison is assumed in
the formal statements below.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace TruthMines.Core.Geometry.Hodge.Hochschild

universe u

open scoped ChangeOfRings

/-- Extension of scalars is additive, as can be checked on the pure tensors
whose left factor is the unit of the new base. -/
scoped instance extendScalarsAdditive {S A : Type u} [CommRing S] [CommRing A]
    (f : S →+* A) : (ModuleCat.extendScalars.{u,u,u} f).Additive where
  map_add := by
    intro X Y g h
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change (ModuleCat.extendScalars f).map (g + h) ((1 : A) ⊗ₜ[S,f] x) =
      (ModuleCat.extendScalars f).map g ((1 : A) ⊗ₜ[S,f] x) +
      (ModuleCat.extendScalars f).map h ((1 : A) ⊗ₜ[S,f] x)
    simp only [ModuleCat.ExtendScalars.map_tmul]
    let _ : Module S A := Module.compHom A f
    exact TensorProduct.tmul_add (R := S) (1 : A) (g x) (h x)

section Multiplication

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The enveloping algebra of a commutative algebra. -/
abbrev Envelope := A ⊗[R] A

/-- The multiplication map of the commutative enveloping algebra. -/
abbrev multiplication : Envelope R A →+* A :=
  (Algebra.TensorProduct.lmul'' (S := A) R).toRingHom

/-- The algebra itself, made into a module along multiplication. -/
abbrev diagonal : ModuleCat.{u} (Envelope R A) :=
  (ModuleCat.restrictScalars (multiplication R A)).obj (ModuleCat.of A A)

/-- Relative Hochschild homology in the Tor model, with its algebra-module structure
built in through ordinary left derived scalar extension. -/
abbrev relative (n : ℕ) : ModuleCat.{u} A :=
  ((ModuleCat.extendScalars (multiplication R A)).leftDerived n).obj (diagonal R A)

/-- The standard Tor description, as an enveloping-algebra module. -/
abbrev relativeTor (n : ℕ) : ModuleCat.{u} (Envelope R A) :=
  (((CategoryTheory.Tor (ModuleCat.{u} (Envelope R A))) n).obj (diagonal R A)).obj (diagonal R A)

end Multiplication

section ChangeOfRings

variable {S A B : Type u} [CommRing S] [CommRing A] [CommRing B]

/-- Restricting derived scalar extension gives the actual native Tor
with the restriction of the scalar-extension ring in the left slot. -/
def restrictDerivedExtensionIsoTor (f : S →+* A) (X : ModuleCat.{u} S) (n : ℕ) :
    (ModuleCat.restrictScalars f).obj (((ModuleCat.extendScalars f).leftDerived n).obj X) ≅
      (((CategoryTheory.Tor (ModuleCat.{u} S)) n).obj
        ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A))).obj X := by
  let E := ModuleCat.extendScalars.{u,u,u} f
  let F := ModuleCat.restrictScalars.{u,u,u} f
  let P := ProjectiveResolution.of X
  let K := (E.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  refine F.mapIso (P.isoLeftDerivedObj E n) ≪≫ ?_ ≪≫
    (P.isoLeftDerivedObj ((tensoringLeft (ModuleCat.{u} S)).obj
      (F.obj (ModuleCat.of A A))) n).symm
  change F.obj (K.homology n) ≅ ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology n
  exact ((K.sc n).mapHomologyIso F).symm

/-- If the first ring map is flat, the derived composite extension can be
computed by extending the argument before deriving the second extension. -/
def flatExtensionComposition (f : S →+* A) (g : A →+* B) (hf : f.Flat)
    (X : ModuleCat.{u} S) (n : ℕ) :
    ((ModuleCat.extendScalars (g.comp f)).leftDerived n).obj X ≅
      ((ModuleCat.extendScalars g).leftDerived n).obj ((ModuleCat.extendScalars f).obj X) := by
  let P := ProjectiveResolution.of X
  let E := ModuleCat.extendScalars.{u,u,u} f
  let G := ModuleCat.extendScalars.{u,u,u} g
  let H := ModuleCat.extendScalars.{u,u,u} (g.comp f)
  letI : Limits.PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  letI : E.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj f)
  let P' := E.mapProjectiveResolution P
  let e := ModuleCat.extendScalarsComp f g
  refine P.isoLeftDerivedObj H n ≪≫ ?_ ≪≫ (P'.isoLeftDerivedObj G n).symm
  apply HomologicalComplex.homologyMapIso
  refine HomologicalComplex.Hom.isoOfComponents (fun i => e.app (P.complex.X i)) ?_
  intro i j _
  exact (e.hom.naturality (P.complex.d i j)).symm

end ChangeOfRings

section ComparisonTarget

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.Etale A B]

/-- Weibel–Geller's étale comparison in the native derived tensor model.
This is the goal of the étale base-change development, not a proved declaration. -/
def EtaleComparison (n : ℕ) : Prop :=
  Nonempty ((ModuleCat.extendScalars (algebraMap A B)).obj (relative R A n) ≅ relative R B n)

end ComparisonTarget

end TruthMines.Core.Geometry.Hodge.Hochschild
