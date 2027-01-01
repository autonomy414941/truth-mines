module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocalRootUniqueness
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Geometric local constancy of roots-of-unity sections

The comparison is for actual global sections of schemes over a field,
using the actual residue field at each point. A primitive root in the base
of invertible order makes every root-of-unity section locally a power of
that primitive root.
-/

@[expose] public section

open CategoryTheory Opposite _root_.AlgebraicGeometry
universe u

noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

/-- The canonical scalar ring map into the actual global sections. -/
def fieldSectionMap (f : X ⟶ Spec (CommRingCat.of K)) : K →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop).hom

theorem fieldSectionMap_comp (f : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X) :
    fieldSectionMap (g ≫ f) = g.appTop.hom.comp (fieldSectionMap f) := by
  change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (g ≫ f).appTop).hom =
    (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop) ≫ g.appTop).hom
  rw [Scheme.Hom.comp_appTop, Category.assoc]

/-- The actual roots of unity in the scalar field map to roots in the
ring of global sections. -/
abbrev fieldRootSection (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ) :
    rootsOfUnity n K →* rootsOfUnity n Γ(X, ⊤) :=
  restrictRootsOfUnity (fieldSectionMap f) n

theorem fieldRootSection_comp (f : X ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
    (n : ℕ) (r : rootsOfUnity n K) :
    restrictRootsOfUnity g.appTop.hom n (fieldRootSection f n r) =
      fieldRootSection (g ≫ f) n r := by
  apply Subtype.ext
  apply Units.ext
  change g.appTop.hom (fieldSectionMap f (r.val : K)) = fieldSectionMap (g ≫ f) (r.val : K)
  rw [fieldSectionMap_comp]
  rfl

private lemma appTop_open_eq (V : X.Opens) {a b : Γ(X, ⊤)}
    (h : (X.presheaf.map V.leTop.op).hom a = (X.presheaf.map V.leTop.op).hom b) :
    V.ι.appTop.hom a = V.ι.appTop.hom b := by
  have e : V.ι.appTop ≫ V.topIso.hom = X.presheaf.map V.leTop.op := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso]
    change X.presheaf.map _ ≫ X.presheaf.map _ = _
    rw [← Functor.map_comp]
    congr 1
  apply (ConcreteCategory.bijective_of_isIso V.topIso.hom).injective
  change (V.ι.appTop ≫ V.topIso.hom).hom a =
    (V.ι.appTop ≫ V.topIso.hom).hom b
  rw [e]
  exact h

/-- Roots from the base field remain distinct as sections on a nonempty scheme. -/
theorem fieldRootSection_injective (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ)
    [Nonempty X] : Function.Injective (fieldRootSection f n) := by
  let x : X := Classical.choice inferInstance
  let k : K →+* X.residueField x := (X.Γevaluation x).hom.comp (fieldSectionMap f)
  have hk : Function.Injective k := k.injective
  intro a b hab
  apply Subtype.ext
  apply Units.ext
  apply hk
  have e := congrArg (fun t : rootsOfUnity n Γ(X,⊤) =>
    (X.Γevaluation x).hom (t.val : Γ(X,⊤))) hab
  exact e

/-- Every actual n-th root-of-unity section becomes a power of the given
primitive root on an actual open neighborhood of every scheme point. -/
theorem rootSection_locally_power (f : X ⟶ Spec (CommRingCat.of K)) (n : ℕ)
    [NeZero n] (hn : (n : K) ≠ 0) (ζ : rootsOfUnity n K)
    (hζ : IsPrimitiveRoot (ζ : Kˣ) n) (a : rootsOfUnity n Γ(X, ⊤)) (x : X) :
    ∃ (V : X.Opens), x ∈ V ∧ ∃ i : ℕ, i < n ∧
      restrictRootsOfUnity V.ι.appTop.hom n a =
        fieldRootSection (V.ι ≫ f) n (ζ ^ i) := by
  let g := (X.presheaf.germ ⊤ x trivial).hom
  let aₓ := restrictRootsOfUnity g n a
  let ζₓ := restrictRootsOfUnity g n (fieldRootSection f n ζ)
  let r := IsLocalRing.residue (X.presheaf.stalk x)
  let k : K →+* IsLocalRing.ResidueField (X.presheaf.stalk x) :=
    r.comp (g.comp (fieldSectionMap f))
  let kU := Units.map k.toMonoidHom
  have hkU : Function.Injective kU := by
    intro u v h
    apply Units.ext
    exact k.injective (congrArg Units.val h)
  have hp : IsPrimitiveRoot ((restrictRootsOfUnity r n ζₓ :
      rootsOfUnity n (IsLocalRing.ResidueField (X.presheaf.stalk x))) : (IsLocalRing.ResidueField (X.presheaf.stalk x))ˣ) n := by
    change IsPrimitiveRoot (kU (ζ : Kˣ)) n
    exact hζ.map_of_injective hkU
  obtain ⟨i, hi, he⟩ := hp.eq_pow_of_mem_rootsOfUnity
    (restrictRootsOfUnity r n aₓ).property
  have hr : restrictRootsOfUnity r n (ζₓ ^ i) = restrictRootsOfUnity r n aₓ := by
    rw [map_pow]
    exact Subtype.ext he
  have hunit : IsUnit (n : X.presheaf.stalk x) := by
    have hu := (Ne.isUnit hn).map (g.comp (fieldSectionMap f))
    rwa [map_natCast] at hu
  have hst := local_rootsOfUnity_residue_injective n hunit hr
  have hst' : restrictRootsOfUnity g n (fieldRootSection f n (ζ ^ i)) =
      restrictRootsOfUnity g n a := by
    rw [map_pow, map_pow]
    exact hst
  have hgerm := congrArg
    (fun t : rootsOfUnity n (X.presheaf.stalk x) => (t.val : X.presheaf.stalk x)) hst'
  have hgerm' : g ((fieldRootSection f n (ζ ^ i)).val : Γ(X,⊤)) =
      g (a.val : Γ(X,⊤)) := hgerm
  obtain ⟨V, hxV, m₁, m₂, hV⟩ := X.presheaf.germ_eq x (show x ∈ ⊤ from trivial)
    (show x ∈ ⊤ from trivial) ((fieldRootSection f n (ζ ^ i)).val : Γ(X,⊤))
    (a.val : Γ(X,⊤)) hgerm'
  have hV' : (X.presheaf.map V.leTop.op).hom ((fieldRootSection f n (ζ ^ i)).val : Γ(X,⊤)) =
      (X.presheaf.map V.leTop.op).hom (a.val : Γ(X,⊤)) := hV
  refine ⟨V, hxV, i, hi, ?_⟩
  rw [← fieldRootSection_comp]
  apply Subtype.ext
  apply Units.ext
  exact (appTop_open_eq V hV').symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
