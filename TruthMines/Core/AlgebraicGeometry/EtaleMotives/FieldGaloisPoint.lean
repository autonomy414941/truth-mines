module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGaloisSite
public import Mathlib.CategoryTheory.Sites.Point.Category
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.CategoryTheory.Filtered.Final

/-!
# The geometric point of the finite Galois site

The forgetful fibre of the finite Galois site is a genuine Mathlib point.
The pointed finite coset spaces of open subgroups give a small cofiltered
initial system of neighbourhoods.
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

/-- The actual underlying finite geometric fibre, regarded as a type. -/
abbrev finiteGaloisForget : C ⥤ Type u where
  obj X := X.obj.V
  map f := ↾fun a ↦ f.hom.hom a

/-- An open subgroup's finite transitive left coset action. -/
def openCoset (U : OpenSubgroup G) : C := by
  letI : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  let A : Action FintypeCat.{u} G :=
    Action.FintypeCat.ofMulAction G (FintypeCat.of (G ⧸ U.toSubgroup))
  refine ⟨A, ?_⟩
  let : DiscreteTopology ((forget₂ (Action FintypeCat.{u} G) TopCat).obj A) := ⟨rfl⟩
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro x
  exact stabilizer_isOpen G (show G ⧸ U.toSubgroup from x)

/-- The distinguished identity coset. -/
def openCosetBase (U : OpenSubgroup G) : (openCoset K Ω U).obj.V :=
  QuotientGroup.mk 1

/-- A pointed equivariant map out of a coset action, whenever the base
point of the target is fixed by the subgroup. -/
def openCosetMap (U : OpenSubgroup G) {X : C} (x : X.obj.V)
    (hx : ∀ g ∈ U, g • x = x) : openCoset K Ω U ⟶ X where
  hom :=
    { hom := FintypeCat.homMk (Quotient.lift (fun g : G ↦ g • x) (by
        intro g h e
        have he := hx (g⁻¹ * h) (QuotientGroup.leftRel_apply.mp e)
        calc
          g • x = g • ((g⁻¹ * h) • x) := by rw [he]
          _ = h • x := by rw [← mul_smul, mul_inv_cancel_left]))
      comm := by
        intro g
        ext q
        induction q using Quotient.inductionOn with
        | _ h =>
          change (g * h) • x = g • (h • x)
          exact mul_smul _ _ _ }

@[simp]
theorem openCosetMap_mk (U : OpenSubgroup G) {X : C} (x : X.obj.V)
    (hx : ∀ g ∈ U, g • x = x) (g : G) :
    (openCosetMap K Ω U x hx).hom.hom (QuotientGroup.mk g) = g • x := rfl

@[simp]
theorem openCosetMap_base (U : OpenSubgroup G) {X : C} (x : X.obj.V)
    (hx : ∀ g ∈ U, g • x = x) :
    (openCosetMap K Ω U x hx).hom.hom (openCosetBase K Ω U) = x := by
  change (1 : G) • x = x
  exact one_smul _ _

/-- Every point of a finite coset set is a translate of its
distinguished point. -/
theorem openCoset_exists_smul (U : OpenSubgroup G) (z : (openCoset K Ω U).obj.V) :
    ∃ g : G, z = g • openCosetBase K Ω U := by
  induction z using Quotient.inductionOn with
  | _ g =>
    refine ⟨g, ?_⟩
    change QuotientGroup.mk g = (QuotientGroup.mk (g * 1) : G ⧸ U.toSubgroup)
    rw [mul_one]

/-- Maps from a transitive pointed coset action are determined by their
value at its distinguished point. -/
theorem openCoset_hom_ext (U : OpenSubgroup G) {X : C}
    {f g : openCoset K Ω U ⟶ X}
    (h : f.hom.hom (openCosetBase K Ω U) =
      g.hom.hom (openCosetBase K Ω U)) : f = g := by
  ext q
  induction q using Quotient.inductionOn with
  | _ a =>
    have ha : (QuotientGroup.mk a : (openCoset K Ω U).obj.V) =
        a • openCosetBase K Ω U := by
      change QuotientGroup.mk a = QuotientGroup.mk (a * 1)
      rw [mul_one]
    change f.hom.hom (QuotientGroup.mk a) = g.hom.hom (QuotientGroup.mk a)
    calc
      _ = f.hom.hom (a • openCosetBase K Ω U) := congrArg (fun z ↦ f.hom.hom z) ha
      _ = a • f.hom.hom (openCosetBase K Ω U) := finiteGaloisAction_map_smul K Ω f _ _
      _ = a • g.hom.hom (openCosetBase K Ω U) := congrArg (a • ·) h
      _ = g.hom.hom (a • openCosetBase K Ω U) := (finiteGaloisAction_map_smul K Ω g _ _).symm
      _ = _ := congrArg (fun z ↦ g.hom.hom z) ha.symm

/-- The transition map of pointed cosets associated to inclusion. -/
def openCosetProjection {U V : OpenSubgroup G} (h : U ≤ V) :
    openCoset K Ω U ⟶ openCoset K Ω V :=
  openCosetMap K Ω U (openCosetBase K Ω V) (fun g hg ↦ by
    change QuotientGroup.mk (g * 1) = (QuotientGroup.mk 1 : G ⧸ V.toSubgroup)
    rw [mul_one]
    apply Quotient.sound
    apply QuotientGroup.leftRel_apply.mpr
    simpa using V.inv_mem (h hg))

@[simp]
theorem openCosetProjection_base {U V : OpenSubgroup G} (h : U ≤ V) :
    (openCosetProjection K Ω h).hom.hom (openCosetBase K Ω U) =
      openCosetBase K Ω V := openCosetMap_base K Ω U (openCosetBase K Ω V) _

/-- A small cofiltered system of pointed neighbourhoods. -/
def openCosetNeighbourhoods : OpenSubgroup G ⥤ (finiteGaloisForget K Ω).Elements where
  obj U := Functor.elementsMk _ (openCoset K Ω U) (openCosetBase K Ω U)
  map f := Functor.Elements.homMk (openCosetProjection K Ω (leOfHom f)) (by
    exact openCosetProjection_base K Ω (leOfHom f))
  map_id U := by
    apply Functor.Elements.Hom.ext
    change openCosetProjection K Ω (leOfHom (𝟙 U)) = 𝟙 (openCoset K Ω U)
    apply openCoset_hom_ext K Ω U
    exact openCosetProjection_base K Ω _
  map_comp {U V W} f g := by
    apply Functor.Elements.Hom.ext
    change openCosetProjection K Ω (leOfHom (f ≫ g)) =
      openCosetProjection K Ω (leOfHom f) ≫ openCosetProjection K Ω (leOfHom g)
    apply openCoset_hom_ext K Ω U
    change _ = (openCosetProjection K Ω (leOfHom g)).hom.hom
      ((openCosetProjection K Ω (leOfHom f)).hom.hom (openCosetBase K Ω U))
    rw [openCosetProjection_base, openCosetProjection_base, openCosetProjection_base]

/-- Every pointed finite Galois set admits the pointed coset of its open
stabilizer, and any maps from such a pointed coset coincide. -/
instance : (openCosetNeighbourhoods K Ω).Initial := by
  apply Functor.initial_of_exists_of_isCofiltered
  · intro e
    let x : e.obj.obj.V := e.val
    let U : OpenSubgroup G := ⟨MulAction.stabilizer G x, stabilizer_isOpen G x⟩
    have hx : ∀ g ∈ U, g • x = x := fun g hg ↦ MulAction.mem_stabilizer_iff.mp hg
    exact ⟨U, ⟨Functor.Elements.homMk (openCosetMap K Ω U x hx)
      (openCosetMap_base K Ω U x hx)⟩⟩
  · intro e U s s'
    have h : s = s' := by
      apply Functor.Elements.Hom.ext
      apply openCoset_hom_ext K Ω U
      exact s.map_val.trans s'.map_val.symm
    exact ⟨U, 𝟙 U, by rw [h]⟩

instance : IsCofiltered (finiteGaloisForget K Ω).Elements :=
  IsCofiltered.of_initial (openCosetNeighbourhoods K Ω)

instance : InitiallySmall.{u} (finiteGaloisForget K Ω).Elements :=
  initiallySmall_of_initial_of_essentiallySmall (openCosetNeighbourhoods K Ω)

/-- Covering sieves on the finite site are exactly jointly surjective
sieves on the underlying finite geometric fibres. -/
theorem finiteGaloisSieve_cover_iff {X : C} (R : Sieve X) :
    R ∈ finiteGaloisTopology K Ω X ↔
      ∀ b : X.obj.V, ∃ (Y : C) (f : Y ⟶ X), R f ∧ ∃ a : Y.obj.V, f.hom.hom a = b := by
  obtain ⟨I, Y, f, rfl⟩ := R.exists_eq_ofArrows
  rw [finiteGaloisTopology_cover_iff]
  constructor
  · intro h b
    obtain ⟨i, a, ha⟩ := h b
    exact ⟨Y i, f i, Sieve.ofArrows_mk Y f i, a, ha⟩
  · intro h b
    obtain ⟨Z, g, hg, a, ha⟩ := h b
    obtain ⟨W, p, q, ⟨i⟩, rfl⟩ := hg
    exact ⟨i, p.hom.hom a, ha⟩

/-- The fibre functor on the transported site is a genuine site point,
not merely a family of finite sets. -/
abbrev finiteGaloisPoint : (finiteGaloisTopology K Ω).Point where
  fiber := finiteGaloisForget K Ω
  jointly_surjective R h x := by
    obtain ⟨Y, f, hf, a, ha⟩ := (finiteGaloisSieve_cover_iff K Ω R).1 h x
    exact ⟨Y, f, hf, a, ha⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
