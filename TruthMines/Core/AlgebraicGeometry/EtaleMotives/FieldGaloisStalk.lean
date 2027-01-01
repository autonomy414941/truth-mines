module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGaloisPoint
public import Mathlib.RepresentationTheory.Rep.Basic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteContinuousRep
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Discrete Galois modules from abelian stalks

The module is the actual abelian-group-valued fibre of the point, with
the action induced by moving the geometric point of a neighbourhood.
Every orbit map is locally constant.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite
open scoped FintypeCatDiscrete

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "G" => Ω ≃ₐ[K] Ω
local notation "C" => FiniteGaloisAction K Ω
local notation "J" => finiteGaloisTopology K Ω
local notation "Φ" => finiteGaloisPoint K Ω

/-- Discrete continuous integral representations of the Krull group.
This is the full subcategory of native representations with locally
constant orbit maps, not merely representations on finite sets. -/
abbrev DiscreteGaloisModule :=
  TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteContinuousRep G

local notation "D" => DiscreteGaloisModule K Ω
/-- Abelian sheaves on the finite Galois site, in the field universe. -/
abbrev FiniteGaloisAbSheaf := Sheaf J AddCommGrpCat.{u}

local notation "S" => FiniteGaloisAbSheaf K Ω

/-- The actual abelian-group-valued stalk. -/
abbrev finiteGaloisStalk (F : S) : AddCommGrpCat.{u} :=
  (Φ).sheafFiber.obj F

/-- The germ of a section at a point of its finite Galois neighbourhood. -/
abbrev finiteGaloisGerm (F : S) (X : C) (x : X.obj.V) :
    F.obj.obj (op X) ⟶ finiteGaloisStalk K Ω F :=
  (Φ).toPresheafFiber X x F.obj

/-- Restrictions commute with moving the geometric point by Galois. -/
theorem finiteGaloisGerm_smul_w (F : S) (g : G) {X Y : C}
    (f : X ⟶ Y) (x : X.obj.V) :
    F.obj.map f.op ≫ finiteGaloisGerm K Ω F X (g • x) =
      finiteGaloisGerm K Ω F Y (g • f.hom.hom x) := by
  change F.obj.map f.op ≫ (Φ).toPresheafFiber X (g • x) F.obj =
    (Φ).toPresheafFiber Y (g • f.hom.hom x) F.obj
  rw [(Φ).toPresheafFiber_w]
  exact congrArg (fun y : Y.obj.V ↦ (Φ).toPresheafFiber Y y F.obj)
    (finiteGaloisAction_map_smul K Ω f g x)

/-- The germwise action of a Galois automorphism on the actual stalk. -/
def finiteGaloisStalkMap (F : S) (g : G) :
    finiteGaloisStalk K Ω F ⟶ finiteGaloisStalk K Ω F :=
  (Φ).presheafFiberDesc (fun X x ↦ finiteGaloisGerm K Ω F X (g • x))
    (by intro X Y f x; exact finiteGaloisGerm_smul_w K Ω F g f x)

@[simp]
theorem finiteGaloisStalkMap_germ (F : S) (g : G) (X : C) (x : X.obj.V)
    (a : F.obj.obj (op X)) :
    finiteGaloisStalkMap K Ω F g (finiteGaloisGerm K Ω F X x a) =
      finiteGaloisGerm K Ω F X (g • x) a := by
  exact congrArg (fun f : F.obj.obj (op X) ⟶ finiteGaloisStalk K Ω F ↦ f a)
    ((Φ).toPresheafFiber_presheafFiberDesc
      (fun Y y ↦ finiteGaloisGerm K Ω F Y (g • y))
      (by intro X Y f x; exact finiteGaloisGerm_smul_w K Ω F g f x) X x)

/-- Native integral representation on the stalk. -/
abbrev finiteGaloisStalkRepresentation (F : S) : Rep.{u} ℤ G :=
  Rep.of
    { toFun := fun g ↦ (finiteGaloisStalkMap K Ω F g).hom.toIntLinearMap
      map_one' := by
        ext a
        obtain ⟨X, x, b, rfl⟩ := (Φ).toPresheafFiber_jointly_surjective (P := F.obj) a
        change finiteGaloisStalkMap K Ω F 1 (finiteGaloisGerm K Ω F X x b) =
          finiteGaloisGerm K Ω F X x b
        rw [finiteGaloisStalkMap_germ, one_smul]
      map_mul' := by
        intro g h
        ext a
        obtain ⟨X, x, b, rfl⟩ := (Φ).toPresheafFiber_jointly_surjective (P := F.obj) a
        change finiteGaloisStalkMap K Ω F (g * h) (finiteGaloisGerm K Ω F X x b) =
          finiteGaloisStalkMap K Ω F g
            (finiteGaloisStalkMap K Ω F h (finiteGaloisGerm K Ω F X x b))
        rw [finiteGaloisStalkMap_germ, finiteGaloisStalkMap_germ,
          finiteGaloisStalkMap_germ, mul_smul] }

@[simp]
theorem finiteGaloisStalkRepresentation_germ (F : S) (g : G) (X : C) (x : X.obj.V)
    (a : F.obj.obj (op X)) :
    (finiteGaloisStalkRepresentation K Ω F).ρ g (finiteGaloisGerm K Ω F X x a) =
      finiteGaloisGerm K Ω F X (g • x) a :=
  finiteGaloisStalkMap_germ K Ω F g X x a

/-- Every element of the stalk is fixed by an open stabilizer: more
precisely, its orbit map factors through the finite action on a
neighbourhood representing its germ. -/
theorem finiteGaloisStalk_locallyConstant (F : S)
    (a : finiteGaloisStalkRepresentation K Ω F) :
    IsLocallyConstant (fun g : G ↦ (finiteGaloisStalkRepresentation K Ω F).ρ g a) := by
  obtain ⟨X, x, b, rfl⟩ := (Φ).toPresheafFiber_jointly_surjective (P := F.obj) a
  change IsLocallyConstant (fun g : G ↦
    (finiteGaloisStalkRepresentation K Ω F).ρ g (finiteGaloisGerm K Ω F X x b))
  have he : (fun g : G ↦
    (finiteGaloisStalkRepresentation K Ω F).ρ g (finiteGaloisGerm K Ω F X x b)) =
      (fun g : G ↦ finiteGaloisGerm K Ω F X (g • x) b) :=
    funext (fun g ↦ finiteGaloisStalkRepresentation_germ K Ω F g X x b)
  rw [he]
  exact ((IsLocallyConstant.iff_continuous (fun g : G ↦ g • x)).2
    (continuous_id.smul continuous_const)).comp (fun y ↦ finiteGaloisGerm K Ω F X y b)

/-- The stalk with its continuous discrete Galois action. -/
abbrev finiteGaloisStalkModule (F : S) : D :=
  ⟨finiteGaloisStalkRepresentation K Ω F, finiteGaloisStalk_locallyConstant K Ω F⟩

/-- A morphism of sheaves maps a germ by applying the section morphism
in its original neighbourhood. -/
@[simp]
theorem finiteGaloisGerm_map {F F' : S} (f : F ⟶ F') (X : C) (x : X.obj.V)
    (a : F.obj.obj (op X)) :
    (Φ).sheafFiber.map f (finiteGaloisGerm K Ω F X x a) =
      finiteGaloisGerm K Ω F' X x (f.hom.app (op X) a) :=
  (Φ).toPresheafFiber_naturality_apply f.hom X x a

/-- A map of sheaves gives the native equivariant linear map of stalks. -/
def finiteGaloisStalkHom {F F' : S} (f : F ⟶ F') :
    finiteGaloisStalkModule K Ω F ⟶ finiteGaloisStalkModule K Ω F' :=
  ObjectProperty.homMk (Rep.ofHom
    { toLinearMap := ((Φ).sheafFiber.map f).hom.toIntLinearMap
      isIntertwining' := by
        intro g
        ext a
        obtain ⟨X, x, b, rfl⟩ := (Φ).toPresheafFiber_jointly_surjective (P := F.obj) a
        change (Φ).sheafFiber.map f (finiteGaloisStalkMap K Ω F g
          (finiteGaloisGerm K Ω F X x b)) = finiteGaloisStalkMap K Ω F' g
            ((Φ).sheafFiber.map f (finiteGaloisGerm K Ω F X x b))
        rw [finiteGaloisStalkMap_germ]
        rw [finiteGaloisGerm_map, finiteGaloisGerm_map, finiteGaloisStalkMap_germ] })

@[simp]
theorem finiteGaloisStalkHom_apply {F F' : S} (f : F ⟶ F')
    (a : (finiteGaloisStalkModule K Ω F).obj) :
    (finiteGaloisStalkHom K Ω f).hom.hom a = (Φ).sheafFiber.map f a := rfl

/-- The stalk functor lifted to native discrete continuous modules. -/
def finiteGaloisStalkFunctor : S ⥤ D where
  obj := finiteGaloisStalkModule K Ω
  map := finiteGaloisStalkHom K Ω
  map_id F := by
    apply ObjectProperty.hom_ext
    ext a
    exact congrArg (fun f : finiteGaloisStalk K Ω F ⟶ finiteGaloisStalk K Ω F ↦ f a)
      ((Φ).sheafFiber.map_id F)
  map_comp {F F' F''} f g := by
    apply ObjectProperty.hom_ext
    ext a
    exact congrArg (fun f' : finiteGaloisStalk K Ω F ⟶ finiteGaloisStalk K Ω F'' ↦ f' a)
      ((Φ).sheafFiber.map_comp f g)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
