module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleKummerFunctoriality
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricTatePrimitiveBasis

/-!
# Geometric Galois-invariant Kummer classes

The actual pullback of multiplicative-group cohomology is functorial.
Consequently, the geometric class of a class defined over the base
field is fixed under the true base-change Galois action on actual
rational Tate cohomology. The twist-one comparison identifies it as
an element of the existing arithmetic invariant module.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Pullback

variable {X Y Z : Scheme.{u}}

/-- Restriction of actual units respects the base-change composition
isomorphism. -/
theorem gmProEtaleToPush_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    gmProEtaleToPush (f ≫ g) =
      gmProEtaleToPush g ≫ (pushImage g).map (gmProEtaleToPush f) ≫
        (pushComp f g).hom.app (gmProEtaleSheaf X) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let P : Scheme.{u}ᵒᵖ ⥤ Ab.{u+1} :=
    gmCommGrpPresheaf.{u} ⋙ CommGrpCat.toAddCommGrp.{u} ⋙
      AddCommGrpCat.uliftFunctor.{u+1}
  change P.map (pullback.fst U.unop.hom (f ≫ g)).op =
    P.map (pullback.fst U.unop.hom g).op ≫
      P.map (pullback.fst (pullback.snd U.unop.hom g) f).op ≫
        P.map (((proBaseComp f g).hom.app U.unop).left).op
  rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp, Category.assoc]
  exact congrArg (fun k : pullback U.unop.hom (f ≫ g) ⟶ U.unop.left => P.map k.op)
    (proBaseComp_fst_fst f g U.unop).symm

theorem gmProEtaleToPush_id (X : Scheme.{u}) :
    gmProEtaleToPush (𝟙 X) = (pushId X).inv.app (gmProEtaleSheaf X) := by
  ext U a
  rfl

/-- Native cohomology with multiplicative-group coefficients respects
composition of scheme morphisms, in every degree. -/
theorem gmProEtaleCohomPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (x : (gmProEtaleSheaf Z).H n) :
    gmProEtaleCohomPullback (f ≫ g) n x =
      gmProEtaleCohomPullback f n (gmProEtaleCohomPullback g n x) := by
  simp only [gmProEtaleCohomPullback]
  rw [constantBack_comp, gmProEtaleToPush_comp, transpose_comp,
    ← Category.assoc (constantBack f)]
  rw [extMapEndpoints_iso (invImage (f ≫ g)) (invComp f g)]
  exact (extMapEndpoints_comp (invImage g) (invImage f) (constantBack g)
    (transpose g (gmProEtaleToPush g)) (constantBack f)
    (transpose f (gmProEtaleToPush f)) x).symm

@[simp]
theorem gmProEtaleCohomPullback_id (X : Scheme.{u}) (n : ℕ)
    (x : (gmProEtaleSheaf X).H n) :
    gmProEtaleCohomPullback (𝟙 X) n x = x := by
  rw [gmProEtaleCohomPullback, constantBack_id, gmProEtaleToPush_id]
  have h := transpose_id (X := X) (𝟙 (gmProEtaleSheaf X))
  rw [Category.id_comp] at h
  rw [h]
  exact extMapEndpoints_id (invId X) x

/-- Genuine contravariant multiplicative-group cohomology functor. -/
def gmProEtaleCohomologyFunctor (n : ℕ) : Scheme.{u}ᵒᵖ ⥤ Ab.{u+1} where
  obj X := AddCommGrpCat.of ((gmProEtaleSheaf X.unop).H n)
  map f := AddCommGrpCat.ofHom (gmProEtaleCohomPullback f.unop n)
  map_id X := by ext x; exact gmProEtaleCohomPullback_id X.unop n x
  map_comp f g := by ext x; exact gmProEtaleCohomPullback_comp g.unop f.unop n x

end Pullback

section Geometry

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable (l : ℕ) [Fact l.Prime] [NeZero (l : Ω)]
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
local notation "Yg" => geometricScheme K Ω f
local notation "p" => pullback.fst f (fieldSpecMap K Ω)

omit [IsSepClosure K Ω] [Fact l.Prime] in
/-- The geometric Kummer connecting class exists in the standard
prime-to-characteristic setting, without a global-unit assumption. -/
theorem geometricKummerUnit : IsUnit (l : Γ(Yg, ⊤)) := by
  let k : Ω →+* Γ(Yg, ⊤) := fieldSectionMap (pullback.snd f (fieldSpecMap K Ω))
  have h := (NeZero.ne (l : Ω)).isUnit.map k
  rw [map_natCast] at h
  exact h

/-- Geometric base change of the Kummer connecting class with the
actual rational Tate coefficient, in every degree. -/
def geometricRationalKummerClass (q : ℕ) :
    (gmProEtaleSheaf X).H q →+ (rationalTateSheaf Yg l).H (q+1) :=
  (rationalProEtaleKummerConnecting Yg l (Fact.out : l.Prime).pos
    (geometricKummerUnit K Ω l f) q).comp (gmProEtaleCohomPullback p q)

/-- A Kummer class defined over the base field is Galois fixed on
the actual geometric pro-étale cohomology with rational Tate coefficients. -/
theorem geometricRationalKummerClass_fixed (q : ℕ) (x : (gmProEtaleSheaf X).H q)
    (σ : Ω ≃ₐ[K] Ω) :
    rationalTateCohomPullback (geometricAutomorphism K Ω f σ) l (q+1)
        (geometricRationalKummerClass K Ω l f q x) =
      geometricRationalKummerClass K Ω l f q x := by
  let g := geometricAutomorphism K Ω f σ
  change extMapEndpoints (invImage g) (constantBack g) (transpose g (rationalTateToPush g l))
      (q+1) (rationalProEtaleKummerConnecting Yg l (Fact.out : l.Prime).pos
        (geometricKummerUnit K Ω l f) q (gmProEtaleCohomPullback p q x)) = _
  rw [rationalKummerConnecting_natural g l (Fact.out : l.Prime).pos (geometricKummerUnit K Ω l f),
    ← gmProEtaleCohomPullback_comp]
  change rationalProEtaleKummerConnecting Yg l (Fact.out : l.Prime).pos
      (kummerUnit_pullback g l (geometricKummerUnit K Ω l f)) q
      (gmProEtaleCohomPullback (geometricAutomorphism K Ω f σ ≫ p) q x) = _
  rw [geometricAutomorphism_fst]
  rfl

/-- The actual geometric rational Kummer class, canonically valued in
the existing twist-one Galois invariant module through the chosen
primitive basis. In degree one this is the cohomological first Chern
class on multiplicative-group cohomology. -/
def geometricKummerInvariantClass (q : ℕ) :
    (gmProEtaleSheaf X).H q →+ geometricTateInvariants K Ω f l (q+1) 1 where
  toFun x := ⟨Sheaf.H.map (geometricRationalTateBasis K Ω l f).inv (q+1)
    (geometricRationalKummerClass K Ω l f q x), by
      rw [geometricRationalTateBasis_invariant_iff]
      intro σ
      simp only [← Sheaf.H.map_comp_apply, Iso.inv_hom_id, Sheaf.H.map_id_apply]
      exact geometricRationalKummerClass_fixed K Ω l f q x σ⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- The comparison with the actual root-limit localization sends the
invariant-module class back to its genuine geometric Kummer class. -/
theorem geometricKummerInvariantClass_actual (q : ℕ) (x : (gmProEtaleSheaf X).H q) :
    Sheaf.H.map (geometricRationalTateBasis K Ω l f).hom (q+1)
        (geometricKummerInvariantClass K Ω l f q x).val =
      geometricRationalKummerClass K Ω l f q x := by
  change Sheaf.H.map (geometricRationalTateBasis K Ω l f).hom (q+1)
    (Sheaf.H.map (geometricRationalTateBasis K Ω l f).inv (q+1)
      (geometricRationalKummerClass K Ω l f q x)) = _
  simp only [← Sheaf.H.map_comp_apply, Iso.inv_hom_id, Sheaf.H.map_id_apply]

end Geometry
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
