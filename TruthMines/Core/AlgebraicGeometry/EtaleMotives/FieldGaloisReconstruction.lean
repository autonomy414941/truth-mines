module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGaloisModuleSheaf

/-!
# Reconstruction of a sheaf by equivariant germs

A section is determined by its germs on all points of a finite Galois
neighbourhood. Conversely, an equivariant function from those points to
the geometric stalk is obtained from a section: locally choose a
representative, refine by transitive coset spaces, and glue uniquely.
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
local notation "S" => FiniteGaloisAbSheaf K Ω
local notation "Φ" => finiteGaloisPoint K Ω

private theorem underlyingGaloisSheaf (F : S) :
    Presieve.IsSheaf J (F.obj ⋙ forget AddCommGrpCat.{u}) :=
  (isSheaf_iff_isSheaf_of_type _ _).1
    (Presheaf.isSheaf_comp_of_isSheaf J F.obj (forget AddCommGrpCat.{u}) F.property)

@[simp]
theorem finiteGaloisGerm_pullback (F : S) {X Y : C} (f : X ⟶ Y) (x : X.obj.V)
    (a : F.obj.obj (op Y)) :
    finiteGaloisGerm K Ω F X x (F.obj.map f.op a) =
      finiteGaloisGerm K Ω F Y (f.hom.hom x) a :=
  (Φ).toPresheafFiber_w_apply f x F.obj a

/-- Sections with equal germs at every geometric point of their finite
Galois neighbourhood agree. This uses the actual sheaf condition. -/
theorem finiteGaloisGerms_injective (F : S) (X : C)
    {a b : F.obj.obj (op X)}
    (he : ∀ x : X.obj.V, finiteGaloisGerm K Ω F X x a =
      finiteGaloisGerm K Ω F X x b) : a = b := by
  let R : Sieve X :=
    { arrows := fun Y f ↦ F.obj.map f.op a = F.obj.map f.op b
      downward_closed := by
        intro Y Z f h g
        simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using
          congrArg (F.obj.map g.op) h }
  have hcov : R ∈ J X := by
    apply (finiteGaloisSieve_cover_iff K Ω R).2
    intro x
    obtain ⟨Y, f, y, hy, h⟩ := ((Φ).toPresheafFiber_eq_iff' X x a b).1 (he x)
    exact ⟨Y, f, h, y, hy⟩
  exact (underlyingGaloisSheaf K Ω F).isSeparated R hcov |>.ext
    (by intro Y f hf; exact hf)

/-- The homomorphism sending a section to its equivariant germ function. -/
def finiteGaloisSectionGerms (F : S) (X : C) :
    F.obj.obj (op X) →+
      galoisEquivariantSections K Ω (finiteGaloisStalkModule K Ω F) X where
  toFun a := ⟨fun x ↦ finiteGaloisGerm K Ω F X x a, by
    intro g x
    exact (finiteGaloisStalkRepresentation_germ K Ω F g X x a).symm⟩
  map_zero' := by
    apply Subtype.ext
    funext x
    exact map_zero _
  map_add' a b := by
    apply Subtype.ext
    funext x
    exact map_add _ _ _

@[simp]
theorem finiteGaloisSectionGerms_apply (F : S) (X : C) (a : F.obj.obj (op X)) (x : X.obj.V) :
    (finiteGaloisSectionGerms K Ω F X a).val x = finiteGaloisGerm K Ω F X x a := rfl

/-- An equivariant function to the stalk is locally represented by a
section over a transitive finite pointed coset. -/
theorem finiteGaloisSectionGerms_local (F : S) (X : C)
    (t : galoisEquivariantSections K Ω (finiteGaloisStalkModule K Ω F) X)
    (x : X.obj.V) :
    ∃ (U : OpenSubgroup G) (f : openCoset K Ω U ⟶ X)
      (a : F.obj.obj (op (openCoset K Ω U))),
      f.hom.hom (openCosetBase K Ω U) = x ∧
      ∀ z : (openCoset K Ω U).obj.V,
        finiteGaloisGerm K Ω F (openCoset K Ω U) z a = t.val (f.hom.hom z) := by
  obtain ⟨Y, y, b, hb⟩ := (Φ).toPresheafFiber_jointly_surjective (P := F.obj) (t.val x)
  let U : OpenSubgroup G := ⟨MulAction.stabilizer G x ⊓ MulAction.stabilizer G y,
    (stabilizer_isOpen G x).inter (stabilizer_isOpen G y)⟩
  let f := openCosetMap K Ω U x (fun a ha ↦ ha.1)
  let p := openCosetMap K Ω U y (fun a ha ↦ ha.2)
  refine ⟨U, f, F.obj.map p.op b, openCosetMap_base .., ?_⟩
  have hp : p.hom.hom (openCosetBase K Ω U) = y := openCosetMap_base ..
  have hf : f.hom.hom (openCosetBase K Ω U) = x := openCosetMap_base ..
  intro z
  obtain ⟨g, rfl⟩ := openCoset_exists_smul K Ω U z
  rw [finiteGaloisGerm_pullback, finiteGaloisAction_map_smul,
    finiteGaloisAction_map_smul, hp, hf]
  rw [← finiteGaloisStalkRepresentation_germ]
  change (finiteGaloisStalkRepresentation K Ω F).ρ g
    ((Φ).toPresheafFiber Y y F.obj b) = t.val (g • x)
  rw [hb]
  exact (t.property g x).symm

/-- Every equivariant function to the geometric stalk is the germ
function of a unique section of the original sheaf. -/
theorem finiteGaloisSectionGerms_bijective (F : S) (X : C) :
    Function.Bijective (finiteGaloisSectionGerms K Ω F X) := by
  constructor
  · intro a b h
    apply finiteGaloisGerms_injective K Ω F X
    intro x
    exact congrArg (fun z : galoisEquivariantSections K Ω (finiteGaloisStalkModule K Ω F) X ↦
      z.val x) h
  · intro t
    classical
    let R : Sieve X :=
      { arrows := fun Y f ↦ ∃ a : F.obj.obj (op Y),
          ∀ y : Y.obj.V, finiteGaloisGerm K Ω F Y y a = t.val (f.hom.hom y)
        downward_closed := by
          intro Y Z f h g
          obtain ⟨a, ha⟩ := h
          exact ⟨F.obj.map g.op a, fun z ↦ by
            rw [finiteGaloisGerm_pullback, ha]
            rfl⟩ }
    have hcov : R ∈ J X := by
      apply (finiteGaloisSieve_cover_iff K Ω R).2
      intro x
      obtain ⟨U, f, a, hf, ha⟩ := finiteGaloisSectionGerms_local K Ω F X t x
      exact ⟨openCoset K Ω U, f, ⟨a, ha⟩, openCosetBase K Ω U, hf⟩
    let s : Presieve.FamilyOfElements (F.obj ⋙ forget AddCommGrpCat.{u}) R.arrows :=
      fun Y f hf ↦ Classical.choose hf
    have hs {Y : C} (f : Y ⟶ X) (hf : R f) (y : Y.obj.V) :
        finiteGaloisGerm K Ω F Y y (s f hf) = t.val (f.hom.hom y) :=
      Classical.choose_spec hf y
    have hc : s.Compatible := by
      intro Y Z W p q f g hf hg hpq
      apply finiteGaloisGerms_injective K Ω F W
      intro w
      change finiteGaloisGerm K Ω F W w (F.obj.map p.op (s f hf)) =
        finiteGaloisGerm K Ω F W w (F.obj.map q.op (s g hg))
      rw [finiteGaloisGerm_pullback, finiteGaloisGerm_pullback, hs, hs]
      exact congrArg (fun h : W ⟶ X ↦ t.val (h.hom.hom w)) hpq
    obtain ⟨b, hb, _⟩ := (underlyingGaloisSheaf K Ω F R hcov) s hc
    refine ⟨b, Subtype.ext (funext fun x ↦ ?_)⟩
    obtain ⟨Y, f, hf, y, rfl⟩ := (finiteGaloisSieve_cover_iff K Ω R).1 hcov x
    have h := hb f hf
    change F.obj.map f.op b = s f hf at h
    change finiteGaloisGerm K Ω F X (f.hom.hom y) b = t.val (f.hom.hom y)
    rw [← finiteGaloisGerm_pullback, h, hs]

/-- The natural comparison on sections is an actual additive
equivalence, for every finite Galois neighbourhood. -/
def finiteGaloisSectionGermsEquiv (F : S) (X : C) :
    F.obj.obj (op X) ≃+
      galoisEquivariantSections K Ω (finiteGaloisStalkModule K Ω F) X :=
  AddEquiv.ofBijective (finiteGaloisSectionGerms K Ω F X)
    (finiteGaloisSectionGerms_bijective K Ω F X)

/-- Reconstruction of a sheaf from its stalk, by taking germs. -/
def finiteGaloisStalkUnit (F : S) :
    F ≅ galoisModuleSheaf K Ω (finiteGaloisStalkModule K Ω F) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun X ↦
    (finiteGaloisSectionGermsEquiv K Ω F X.unop).toAddCommGrpIso)
    (fun {X Y} f ↦ by
      ext a
      apply Subtype.ext
      funext y
      exact finiteGaloisGerm_pullback K Ω F f.unop y a))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
