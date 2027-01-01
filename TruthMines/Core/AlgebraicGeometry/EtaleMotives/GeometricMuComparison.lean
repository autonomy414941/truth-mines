module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleRoots
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Geometric constant description of the actual roots-of-unity sheaf

For a scheme over a field and primitive root of invertible order, the
constant sheaf of the base roots of unity maps canonically to the actual
small pro-étale roots-of-unity sheaf. The map is an isomorphism.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry TopologicalSpace

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The constant presheaf of actual roots in the base field. -/
abbrev geometricRootConstantPres (K : Type u) [Field K] (X : Scheme.{u}) (n : ℕ) :
    X.ProEtᵒᵖ ⥤ Ab.{u+1} :=
  (Functor.const X.ProEtᵒᵖ).obj (AddCommGrpCat.of (ULift.{u+1} (Additive (rootsOfUnity n K))))

/-- Its genuine constant sheaf. -/
abbrev geometricRootConstantSheaf (K : Type u) [Field K] (X : Scheme.{u}) (n : ℕ) :
    proAb X :=
  (constantSheaf (Scheme.ProEt.topology X) Ab.{u+1}).obj
    (AddCommGrpCat.of (ULift.{u+1} (Additive (rootsOfUnity n K))))

variable {K : Type u} [Field K] {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ)

/-- Constant scalar roots map to actual global units on each pro-étale object. -/
def geometricRootToGmRaw :
    geometricRootConstantPres K X n ⟶ (gmProEtaleSheaf X).obj where
  app U := AddCommGrpCat.ofHom
    { toFun := fun a => ULift.up (Additive.ofMul
        (fieldRootSection (U.unop.hom ≫ f) n (Additive.toMul a.down)).val)
      map_zero' := by
        apply ULift.ext
        apply Additive.toMul.injective
        change (fieldRootSection (U.unop.hom ≫ f) n 1).val = 1
        rw [map_one]
        rfl
      map_add' a b := by
        apply ULift.ext
        apply Additive.toMul.injective
        change (fieldRootSection (U.unop.hom ≫ f) n
          (Additive.toMul a.down * Additive.toMul b.down)).val = _
        rw [map_mul]
        rfl }
  naturality U V h := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro a
    apply ULift.ext
    apply Additive.toMul.injective
    have e := fieldRootSection_comp (U.unop.hom ≫ f) h.unop.left n (Additive.toMul a.down)
    rw [← Category.assoc, MorphismProperty.Over.w] at e
    exact (congrArg Subtype.val e).symm

/-- The canonical map from the constant sheaf to the true multiplicative group. -/
def geometricRootToGm : geometricRootConstantSheaf K X n ⟶ gmProEtaleSheaf X :=
  ⟨sheafifyLift (Scheme.ProEt.topology X) (geometricRootToGmRaw f n)
    (gmProEtaleSheaf X).property⟩

lemma geometricRootToGm_unit :
    toSheafify (Scheme.ProEt.topology X) (geometricRootConstantPres K X n) ≫
      (geometricRootToGm f n).hom = geometricRootToGmRaw f n :=
  toSheafify_sheafifyLift _ _ _

lemma geometricRootToGm_power_zero :
    geometricRootToGm f n ≫ gmProEtalePower X n = 0 := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ (gmProEtaleSheaf X).property
  change toSheafify (Scheme.ProEt.topology X) (geometricRootConstantPres K X n) ≫
    (geometricRootToGm f n).hom ≫ (gmProEtalePower X n).hom = _ ≫ 0
  rw [← Category.assoc, geometricRootToGm_unit, Limits.comp_zero]
  ext U a
  change (gmProEtalePower X n).hom.app U ((geometricRootToGmRaw f n).app U a) = 0
  rw [gmProEtalePower_app]
  apply ULift.ext
  apply Additive.toMul.injective
  exact (mem_rootsOfUnity n _).mp (fieldRootSection (U.unop.hom ≫ f) n
    (Additive.toMul a.down)).property

/-- The canonical sheaf morphism induced by roots in the base field. -/
def geometricRootToMu : geometricRootConstantSheaf K X n ⟶ muProEtaleSheaf X n :=
  kernel.lift _ (geometricRootToGm f n) (geometricRootToGm_power_zero f n)

/-- The underlying comparison on constant presheaf sections. -/
abbrev geometricRootRaw :
    geometricRootConstantPres K X n ⟶ (muProEtaleSheaf X n).obj :=
  toSheafify (Scheme.ProEt.topology X) (geometricRootConstantPres K X n) ≫
    (geometricRootToMu f n).hom

theorem geometricRootRaw_value (U : X.ProEtᵒᵖ)
    (a : ULift.{u+1} (Additive (rootsOfUnity n K))) :
    muProEtaleRoot X n U ((geometricRootRaw f n).app U a) =
      fieldRootSection (U.unop.hom ≫ f) n (Additive.toMul a.down) := by
  have h : geometricRootRaw f n ≫ (muProEtaleInclusion X n).hom =
      geometricRootToGmRaw f n := by
    rw [geometricRootRaw, Category.assoc]
    change _ ≫ (geometricRootToMu f n ≫ muProEtaleInclusion X n).hom = _
    rw [geometricRootToMu, muProEtaleInclusion, kernel.lift_ι, geometricRootToGm_unit]
  apply Subtype.ext
  exact congrArg (fun k : geometricRootConstantPres K X n ⟶ (gmProEtaleSheaf X).obj =>
    Additive.toMul (k.app U a).down) h

instance : Presheaf.IsLocallyInjective (Scheme.ProEt.topology X)
    (geometricRootRaw f n) where
  equalizerSieve_mem {U} a b hab := by
    by_cases hU : Nonempty U.unop.left
    · let _ : Nonempty U.unop.left := hU
      have e := congrArg (muProEtaleRoot X n U) hab
      rw [geometricRootRaw_value, geometricRootRaw_value] at e
      have hinj : Function.Injective (fieldRootSection (U.unop.hom ≫ f) n) :=
        @fieldRootSection_injective K _ U.unop.left (U.unop.hom ≫ f) n hU
      have h := hinj e
      have hab' : a = b := ULift.ext (Additive.toMul.injective h)
      subst b
      rw [Presheaf.equalizerSieve_self_eq_top]
      exact (Scheme.ProEt.topology X).top_mem _
    · let _ : IsEmpty U.unop.left := not_nonempty_iff.mp hU
      exact (Scheme.ProEt.topology X).superset_covering bot_le
        (Scheme.ProEt.bot_mem_topology U.unop)

variable [NeZero n]

/-- Local surjectivity uses the open neighborhoods of the actual section
on which it is a power of the chosen primitive base root. -/
theorem geometricRootRaw_locallySurjective (hn : (n : K) ≠ 0)
    (ζ : rootsOfUnity n K) (hζ : IsPrimitiveRoot (ζ : Kˣ) n) :
    Presheaf.IsLocallySurjective (Scheme.ProEt.topology X) (geometricRootRaw f n) where
  imageSieve_mem {U} s := by
    choose V hxV i hi hRi using fun x : U.left =>
      rootSection_locally_power (U.hom ≫ f) n hn ζ hζ (muProEtaleRoot X n (op U) s) x
    have hV : IsOpenCover V := by
      apply IsOpenCover.mk
      apply top_unique
      intro x _
      rw [Opens.mem_iSup]
      exact ⟨x, hxV x⟩
    refine (Scheme.ProEt.topology X).superset_covering ?_ (proEtOpenCover_mem U V hV)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨x⟩
    refine ⟨ULift.up (Additive.ofMul (ζ ^ i x)), ?_⟩
    apply muProEtaleRoot_injective
    rw [geometricRootRaw_value, muProEtaleRoot_restrict]
    change fieldRootSection (((V x).ι ≫ U.hom) ≫ f) n (ζ ^ i x) =
      restrictRootsOfUnity (V x).ι.appTop.hom n (muProEtaleRoot X n (op U) s)
    rw [Category.assoc]
    exact (hRi x).symm

/-- The geometric roots-of-unity sheaf is canonically the actual constant
sheaf of base roots, when the order is invertible and a primitive base
root exists. -/
def geometricRootConstantIso (hn : (n : K) ≠ 0)
    (ζ : rootsOfUnity n K) (hζ : IsPrimitiveRoot (ζ : Kˣ) n) :
    geometricRootConstantSheaf K X n ≅ muProEtaleSheaf X n := by
  letI := geometricRootRaw_locallySurjective f n hn ζ hζ
  exact proEtSheafifyIso (geometricRootRaw f n)

theorem geometricRootConstantIso_hom (hn : (n : K) ≠ 0)
    (ζ : rootsOfUnity n K) (hζ : IsPrimitiveRoot (ζ : Kˣ) n) :
    (geometricRootConstantIso f n hn ζ hζ).hom = geometricRootToMu f n := by
  let _ := geometricRootRaw_locallySurjective f n hn ζ hζ
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ (muProEtaleSheaf X n).property
  exact proEtSheafifyIso_unit (geometricRootRaw f n)

/-- Over a separably closed field the prime-to-characteristic roots-of-unity
sheaf is canonically constant: existence of a primitive root is supplied
by the native field theorem, not a choice of a compatible root tower. -/
def geometricRootSepClosedIso [IsSepClosed K] (hn : (n : K) ≠ 0) :
    geometricRootConstantSheaf K X n ≅ muProEtaleSheaf X n := by
  let _ : NeZero (n : K) := ⟨hn⟩
  let h := (HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n).choose_spec
  exact geometricRootConstantIso f n hn h.toRootsOfUnity (IsPrimitiveRoot.coe_units_iff.mp h)

theorem geometricRootSepClosedIso_hom [IsSepClosed K] (hn : (n : K) ≠ 0) :
    (geometricRootSepClosedIso f n hn).hom = geometricRootToMu f n := by
  let _ : NeZero (n : K) := ⟨hn⟩
  let h := (HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n).choose_spec
  exact geometricRootConstantIso_hom f n hn h.toRootsOfUnity (IsPrimitiveRoot.coe_units_iff.mp h)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
