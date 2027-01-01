module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGaloisStalk

/-!
# The sheaf of equivariant sections of a discrete Galois module

For any finite Galois set, sections are all equivariant functions to the
module, with the pointwise abelian group law. Jointly surjective covering
sieves give effective descent of these functions.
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
local notation "D" => DiscreteGaloisModule K Ω
local notation "J" => finiteGaloisTopology K Ω
local notation "S" => FiniteGaloisAbSheaf K Ω

/-- The pointwise group of equivariant functions. -/
def galoisEquivariantSections (M : D) (X : C) : AddSubgroup (X.obj.V → M.obj) where
  carrier := {s | ∀ (g : G) x, s (g • x) = M.obj.ρ g (s x)}
  zero_mem' := by intro g x; simp
  add_mem' := by
    intro a b ha hb g x
    change a (g • x) + b (g • x) = M.obj.ρ g (a x + b x)
    rw [ha g x, hb g x, map_add]
  neg_mem' := by
    intro a ha g x
    change -a (g • x) = M.obj.ρ g (-a x)
    rw [ha g x, map_neg]

omit [IsSepClosure K Ω] in
@[simp]
theorem galoisEquivariantSections_smul {M : D} {X : C}
    (a : galoisEquivariantSections K Ω M X) (g : G) (x : X.obj.V) :
    a.val (g • x) = M.obj.ρ g (a.val x) := a.property g x

/-- Restriction of equivariant functions is precomposition. -/
def galoisEquivariantPullback (M : D) {X Y : C} (f : X ⟶ Y) :
    galoisEquivariantSections K Ω M Y →+ galoisEquivariantSections K Ω M X where
  toFun a := ⟨a.val ∘ f.hom.hom, by
    intro g x
    change a.val (f.hom.hom (g • x)) = M.obj.ρ g (a.val (f.hom.hom x))
    rw [finiteGaloisAction_map_smul, galoisEquivariantSections_smul]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The presheaf of equivariant sections. -/
def galoisModulePresheaf (M : D) : Cᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (galoisEquivariantSections K Ω M X.unop)
  map f := AddCommGrpCat.ofHom (galoisEquivariantPullback K Ω M f.unop)
  map_id X := by ext a x; rfl
  map_comp f g := by ext a x; rfl

omit [IsSepClosure K Ω] in
@[simp]
theorem galoisModulePresheaf_map_apply (M : D) {X Y : C} (f : X ⟶ Y)
    (a : (galoisModulePresheaf K Ω M).obj (op Y)) (x : X.obj.V) :
    ((galoisModulePresheaf K Ω M).map f.op a).val x = a.val (f.hom.hom x) := rfl

/-- A common transitive pointed coset refines two pointed neighbourhoods.
If their points have the same image in a third object, the two
composites from the transitive refinement are equal. -/
theorem openCoset_commonRefinement {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    (x : X.obj.V) (y : Y.obj.V) (h : f.hom.hom x = g.hom.hom y) :
    ∃ (U : OpenSubgroup G) (p : openCoset K Ω U ⟶ X) (q : openCoset K Ω U ⟶ Y),
      p.hom.hom (openCosetBase K Ω U) = x ∧
      q.hom.hom (openCosetBase K Ω U) = y ∧ p ≫ f = q ≫ g := by
  let U : OpenSubgroup G := ⟨MulAction.stabilizer G x ⊓ MulAction.stabilizer G y,
    (stabilizer_isOpen G x).inter (stabilizer_isOpen G y)⟩
  let p := openCosetMap K Ω U x (fun a ha ↦ ha.1)
  let q := openCosetMap K Ω U y (fun a ha ↦ ha.2)
  have hp : p.hom.hom (openCosetBase K Ω U) = x := openCosetMap_base ..
  have hq : q.hom.hom (openCosetBase K Ω U) = y := openCosetMap_base ..
  refine ⟨U, p, q, hp, hq, openCoset_hom_ext K Ω U ?_⟩
  change f.hom.hom (p.hom.hom (openCosetBase K Ω U)) =
    g.hom.hom (q.hom.hom (openCosetBase K Ω U))
  rw [hp, hq, h]

/-- Jointly surjective covers give effective descent of equivariant sections. -/
theorem galoisModulePresheaf_isSheaf (M : D) :
    Presheaf.IsSheaf J (galoisModulePresheaf K Ω M) := by
  classical
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (forget AddCommGrpCat.{u})
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  intro X R hR s hs
  have hcov := (finiteGaloisSieve_cover_iff K Ω R).1 hR
  choose Y f hf a ha using hcov
  have hindep {Y₁ Y₂ : C} {f₁ : Y₁ ⟶ X} {f₂ : Y₂ ⟶ X}
      (hf₁ : R f₁) (hf₂ : R f₂) (a₁ : Y₁.obj.V) (a₂ : Y₂.obj.V)
      (he : f₁.hom.hom a₁ = f₂.hom.hom a₂) :
      (s f₁ hf₁).val a₁ = (s f₂ hf₂).val a₂ := by
    obtain ⟨U, p, q, hp, hq, hpq⟩ := openCoset_commonRefinement K Ω f₁ f₂ a₁ a₂ he
    have h := hs p q hf₁ hf₂ hpq
    have h' := congrArg (fun z : galoisEquivariantSections K Ω M (openCoset K Ω U) ↦
      z.val (openCosetBase K Ω U)) h
    change (s f₁ hf₁).val (p.hom.hom (openCosetBase K Ω U)) =
      (s f₂ hf₂).val (q.hom.hom (openCosetBase K Ω U)) at h'
    rwa [hp, hq] at h'
  let t : X.obj.V → M.obj := fun b ↦ (s (f b) (hf b)).val (a b)
  have ht {Y' : C} (f' : Y' ⟶ X) (hf' : R f') (a' : Y'.obj.V) :
      t (f'.hom.hom a') = (s f' hf').val a' :=
    hindep _ _ _ _ (ha (f'.hom.hom a'))
  let z : galoisEquivariantSections K Ω M X := ⟨t, by
    intro g b
    have hh : (f b).hom.hom (g • a b) = g • b := by
      rw [finiteGaloisAction_map_smul, ha]
    rw [← hh, ht (f b) (hf b) (g • a b)]
    exact (s (f b) (hf b)).property g (a b)⟩
  refine ⟨z, ?_, ?_⟩
  · intro Y' f' hf'
    apply Subtype.ext
    funext a'
    exact ht f' hf' a'
  · intro z' hz'
    apply Subtype.ext
    funext b
    have h := congrArg (fun q : galoisEquivariantSections K Ω M (Y b) ↦ q.val (a b))
      (hz' (f b) (hf b))
    change z'.val ((f b).hom.hom (a b)) = (s (f b) (hf b)).val (a b) at h
    rwa [ha] at h

/-- The sheaf of equivariant sections of a native discrete module. -/
abbrev galoisModuleSheaf (M : D) : S :=
  ⟨galoisModulePresheaf K Ω M, galoisModulePresheaf_isSheaf K Ω M⟩

/-- A module map acts on sections by postcomposition. -/
def galoisModuleSheafMap {M N : D} (f : M ⟶ N) :
    galoisModuleSheaf K Ω M ⟶ galoisModuleSheaf K Ω N where
  hom :=
    { app := fun X ↦ AddCommGrpCat.ofHom
        { toFun := fun a ↦ ⟨fun x ↦ f.hom.hom (a.val x), by
            intro g x
            change f.hom.hom (a.val (g • x)) = N.obj.ρ g (f.hom.hom (a.val x))
            rw [a.property g x]
            exact Rep.hom_comm_apply f.hom g _⟩
          map_zero' := by ext x; exact map_zero _
          map_add' a b := by ext x; exact map_add _ _ _ }
      naturality := by
        intro X Y h
        ext a
        apply Subtype.ext
        funext x
        rfl }

@[simp]
theorem galoisModuleSheafMap_apply {M N : D} (f : M ⟶ N) (X : C)
    (a : (galoisModuleSheaf K Ω M).obj.obj (op X)) (x : X.obj.V) :
    ( (galoisModuleSheafMap K Ω f).hom.app (op X) a).val x = f.hom.hom (a.val x) := rfl

/-- The equivariant-sections functor from native discrete modules
to sheaves on the actual finite Galois site. -/
def galoisModuleSheafFunctor : D ⥤ S where
  obj := galoisModuleSheaf K Ω
  map := galoisModuleSheafMap K Ω
  map_id M := by
    ext X a
    apply Subtype.ext
    funext x
    rfl
  map_comp f g := by
    ext X a
    apply Subtype.ext
    funext x
    rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
