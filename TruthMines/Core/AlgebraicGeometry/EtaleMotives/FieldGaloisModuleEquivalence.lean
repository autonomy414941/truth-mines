module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGaloisReconstruction

/-!
# The abelian Galois sheaf equivalence

Evaluation of germs of equivariant functions recovers precisely the
original module. Together with reconstruction by equivariant germs
this gives the full equivalence with the actual small etale abelian
sheaf category of a field.

Reference: Stacks Project, Theorem 59.56.3 and Lemma 59.59.1.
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
local notation "Φ" => finiteGaloisPoint K Ω

/-- The open stabilizer of a vector in a discrete continuous module. -/
def galoisModuleStabilizer (M : D) (a : M.obj) : OpenSubgroup G where
  toSubgroup :=
    { carrier := {g | M.obj.ρ g a = a}
      one_mem' := by simp
      mul_mem' := by
        intro g h hg hh
        change M.obj.ρ (g * h) a = a
        change M.obj.ρ g a = a at hg
        change M.obj.ρ h a = a at hh
        rw [map_mul]
        exact (congrArg (M.obj.ρ g) hh).trans hg
      inv_mem' := by
        intro g hg
        change M.obj.ρ g a = a at hg
        change M.obj.ρ g⁻¹ a = a
        have h := congrArg (M.obj.ρ g⁻¹) hg
        change (M.obj.ρ g⁻¹ * M.obj.ρ g) a = M.obj.ρ g⁻¹ a at h
        rw [← map_mul, inv_mul_cancel, map_one] at h
        exact h.symm }
  isOpen' := M.property a {a}

/-- The equivariant section on the finite coset of a vector's
stabilizer sending the identity coset to that vector. -/
def galoisModuleOrbitSection (M : D) (a : M.obj) :
    galoisEquivariantSections K Ω M (openCoset K Ω (galoisModuleStabilizer K Ω M a)) :=
  ⟨Quotient.lift (fun g : G ↦ M.obj.ρ g a) (by
    intro g h e
    have he : M.obj.ρ (g⁻¹ * h) a = a := QuotientGroup.leftRel_apply.mp e
    have hh := congrArg (M.obj.ρ g) he
    change (M.obj.ρ g * M.obj.ρ (g⁻¹ * h)) a = M.obj.ρ g a at hh
    rw [← map_mul, mul_inv_cancel_left] at hh
    exact hh.symm), by
      intro g z
      induction z using Quotient.inductionOn with
      | _ h =>
        change M.obj.ρ (g * h) a = M.obj.ρ g (M.obj.ρ h a)
        rw [map_mul]
        rfl⟩

@[simp]
theorem galoisModuleOrbitSection_base (M : D) (a : M.obj) :
    (galoisModuleOrbitSection K Ω M a).val
      (openCosetBase K Ω (galoisModuleStabilizer K Ω M a)) = a := by
  change M.obj.ρ 1 a = a
  simp

/-- Evaluate a section of a module sheaf at a specified point. -/
def galoisModuleSectionEval (M : D) (X : C) (x : X.obj.V) :
    (galoisModuleSheaf K Ω M).obj.obj (op X) ⟶ AddCommGrpCat.of M.obj :=
  AddCommGrpCat.ofHom
    { toFun := fun a ↦ a.val x
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- The colimit map from the actual stalk of a module sheaf to its
module, given by evaluation on germs. -/
def galoisModuleStalkEval (M : D) :
    finiteGaloisStalk K Ω (galoisModuleSheaf K Ω M) ⟶ AddCommGrpCat.of M.obj :=
  (Φ).presheafFiberDesc (fun X x ↦ galoisModuleSectionEval K Ω M X x) (by
    intro X Y f x
    ext a
    rfl)

@[simp]
theorem galoisModuleStalkEval_germ (M : D) (X : C) (x : X.obj.V)
    (a : (galoisModuleSheaf K Ω M).obj.obj (op X)) :
    galoisModuleStalkEval K Ω M (finiteGaloisGerm K Ω (galoisModuleSheaf K Ω M) X x a) =
      a.val x := by
  exact congrArg (fun f : (galoisModuleSheaf K Ω M).obj.obj (op X) ⟶
    AddCommGrpCat.of M.obj ↦ f a)
    ((Φ).toPresheafFiber_presheafFiberDesc (fun Y y ↦ galoisModuleSectionEval K Ω M Y y) _ X x)

/-- Evaluation of germs is bijective, without a finiteness assumption
on the module. Surjectivity uses the open stabilizer of each vector;
injectivity refines two germs to the transitive coset of their common
point. -/
theorem galoisModuleStalkEval_bijective (M : D) :
    Function.Bijective (galoisModuleStalkEval K Ω M) := by
  constructor
  · intro a b he
    let F := galoisModuleSheaf K Ω M
    obtain ⟨X, x, z, w, rfl, rfl⟩ := (Φ).toPresheafFiber_jointly_surjective₂ (P := F.obj) a b
    change galoisModuleStalkEval K Ω M (finiteGaloisGerm K Ω F X x z) =
      galoisModuleStalkEval K Ω M (finiteGaloisGerm K Ω F X x w) at he
    rw [galoisModuleStalkEval_germ, galoisModuleStalkEval_germ] at he
    let U : OpenSubgroup G := ⟨MulAction.stabilizer G x, stabilizer_isOpen G x⟩
    let p := openCosetMap K Ω U x (fun g hg ↦ hg)
    have h : F.obj.map p.op z = F.obj.map p.op w := by
      apply Subtype.ext
      funext q
      obtain ⟨g, rfl⟩ := openCoset_exists_smul K Ω U q
      have hp : p.hom.hom (openCosetBase K Ω U) = x := openCosetMap_base ..
      change z.val (p.hom.hom (g • openCosetBase K Ω U)) =
        w.val (p.hom.hom (g • openCosetBase K Ω U))
      rw [finiteGaloisAction_map_smul, hp, z.property g x, w.property g x, he]
    have hp : p.hom.hom (openCosetBase K Ω U) = x := openCosetMap_base ..
    change finiteGaloisGerm K Ω F X x z = finiteGaloisGerm K Ω F X x w
    rw [← hp, ← finiteGaloisGerm_pullback, ← finiteGaloisGerm_pullback, h]
  · intro a
    let U := galoisModuleStabilizer K Ω M a
    exact ⟨finiteGaloisGerm K Ω (galoisModuleSheaf K Ω M) (openCoset K Ω U)
      (openCosetBase K Ω U) (galoisModuleOrbitSection K Ω M a),
        (galoisModuleStalkEval_germ K Ω M (openCoset K Ω U) (openCosetBase K Ω U)
          (galoisModuleOrbitSection K Ω M a)).trans (galoisModuleOrbitSection_base K Ω M a)⟩

/-- The evaluation map intertwines the actual Galois action on germs
and the original representation. -/
theorem galoisModuleStalkEval_intertwines (M : D) (g : G)
    (a : (finiteGaloisStalkModule K Ω (galoisModuleSheaf K Ω M)).obj) :
    galoisModuleStalkEval K Ω M
      ((finiteGaloisStalkModule K Ω (galoisModuleSheaf K Ω M)).obj.ρ g a) =
      M.obj.ρ g (galoisModuleStalkEval K Ω M a) := by
  obtain ⟨X, x, z, rfl⟩ := (Φ).toPresheafFiber_jointly_surjective
    (P := (galoisModuleSheaf K Ω M).obj) a
  let F := galoisModuleSheaf K Ω M
  change galoisModuleStalkEval K Ω M
    ((finiteGaloisStalkRepresentation K Ω F).ρ g (finiteGaloisGerm K Ω F X x z)) =
      M.obj.ρ g (galoisModuleStalkEval K Ω M (finiteGaloisGerm K Ω F X x z))
  calc
    _ = galoisModuleStalkEval K Ω M (finiteGaloisGerm K Ω F X (g • x) z) :=
      congrArg (galoisModuleStalkEval K Ω M) (finiteGaloisStalkRepresentation_germ K Ω F g X x z)
    _ = z.val (g • x) := galoisModuleStalkEval_germ K Ω M X (g • x) z
    _ = M.obj.ρ g (z.val x) := z.property g x
    _ = _ := congrArg (M.obj.ρ g) (galoisModuleStalkEval_germ K Ω M X x z).symm

/-- The counit identifies the reconstructed stalk with the original
native discrete Galois representation. -/
def galoisModuleStalkCounit (M : D) :
    finiteGaloisStalkModule K Ω (galoisModuleSheaf K Ω M) ≅ M :=
  ObjectProperty.isoMk _ (Rep.mkIso
    { toLinearEquiv := (AddEquiv.ofBijective (galoisModuleStalkEval K Ω M).hom
        (galoisModuleStalkEval_bijective K Ω M)).toIntLinearEquiv
          (modM₂ := M.obj.hV2)
      isIntertwining' := fun g ↦ LinearMap.ext (galoisModuleStalkEval_intertwines K Ω M g) })

@[simp]
theorem galoisModuleStalkCounit_apply (M : D)
    (a : (finiteGaloisStalkModule K Ω (galoisModuleSheaf K Ω M)).obj) :
    (galoisModuleStalkCounit K Ω M).hom.hom.hom a = galoisModuleStalkEval K Ω M a := rfl

/-- Full equivalence at the finite Galois site. Its inverse is the actual
sheaf of equivariant functions and its unit and counit are the germ and
evaluation maps. -/
def finiteGaloisAbelianSheafEquivalence : S ≌ D where
  functor := finiteGaloisStalkFunctor K Ω
  inverse := galoisModuleSheafFunctor K Ω
  unitIso := NatIso.ofComponents (finiteGaloisStalkUnit K Ω) (by
    intro F F' f
    apply ObjectProperty.hom_ext
    ext X a
    apply Subtype.ext
    funext x
    change finiteGaloisGerm K Ω F' X.unop x (f.hom.app X a) =
      (Φ).sheafFiber.map f (finiteGaloisGerm K Ω F X.unop x a)
    exact (finiteGaloisGerm_map K Ω f X.unop x a).symm)
  counitIso := NatIso.ofComponents (galoisModuleStalkCounit K Ω) (by
    intro M N f
    apply ObjectProperty.hom_ext
    ext a
    obtain ⟨X, x, z, rfl⟩ := (Φ).toPresheafFiber_jointly_surjective
      (P := (galoisModuleSheaf K Ω M).obj) a
    change galoisModuleStalkEval K Ω N ((Φ).sheafFiber.map (galoisModuleSheafMap K Ω f)
      (finiteGaloisGerm K Ω (galoisModuleSheaf K Ω M) X x z)) =
      f.hom.hom (galoisModuleStalkEval K Ω M
        (finiteGaloisGerm K Ω (galoisModuleSheaf K Ω M) X x z))
    rw [finiteGaloisGerm_map, galoisModuleStalkEval_germ,
      galoisModuleStalkEval_germ]
    rfl)
  functor_unitIso_comp F := by
    apply ObjectProperty.hom_ext
    ext a
    obtain ⟨X, x, z, rfl⟩ := (Φ).toPresheafFiber_jointly_surjective (P := F.obj) a
    change galoisModuleStalkEval K Ω (finiteGaloisStalkModule K Ω F)
      ((Φ).sheafFiber.map (finiteGaloisStalkUnit K Ω F).hom
        (finiteGaloisGerm K Ω F X x z)) = finiteGaloisGerm K Ω F X x z
    rw [finiteGaloisGerm_map, galoisModuleStalkEval_germ]
    rfl

/-- Stacks 59.59.1 on the actual small étale site of the field, for
arbitrary abelian sheaves and arbitrary discrete continuous modules. -/
def fieldEtaleAbelianGaloisEquivalence :
    Sheaf (_root_.AlgebraicGeometry.Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u} ≌ D :=
  (fieldEtaleAbSheafGaloisSiteEquiv K Ω).trans (finiteGaloisAbelianSheafEquivalence K Ω)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
