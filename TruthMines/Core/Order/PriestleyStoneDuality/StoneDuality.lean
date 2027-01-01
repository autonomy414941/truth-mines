/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Order.Category.BoolAlg
public import Mathlib.Topology.Category.Profinite.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Sets.Closeds
public import TruthMines.Core.Order.PriestleyStoneDuality.PriestleyDuality

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Order.PriestleyStoneDuality

/-!
# Stone's Representation Theorem and Categorical Stone Duality

This module derives **Stone's Representation Theorem** and **Categorical Stone Duality**
`BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}` (M. H. Stone, 1936; P. T. Johnstone, *Stone Spaces*, Ch. II
§4.4; Davey & Priestley, *Introduction to Lattices and Order*, 2nd ed., Ch. 11) directly from
Priestley Duality (`TruthMines.Core.Order.PriestleyStoneDuality.PriestleyDuality`), with zero
duplication of the compactness or finite-intersection-property arguments:

- `StoneSpec B`: the Stone spectrum `PriestleySpec B` of a Boolean algebra `B`, whose pointwise
  partial order is proved to be discrete (`stoneSpec_le_iff_eq`) and whose topology is compact,
  Hausdorff, and totally disconnected (`Profinite.of (StoneSpec B)`).
- `stoneRepIso`: **Stone's Representation Theorem** `B ≃o Clopens (StoneSpec B)`, together with
  the bundled `BoolAlg` isomorphism `stoneRepBoolAlgIso`.
- `stoneSpaceHomeo`: reconstruction homeomorphism `X ≃ₜ StoneSpec (Clopens X)` for any profinite
  (compact Hausdorff totally disconnected) space `X`.
- `stoneDuality : BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}`: full categorical Stone duality directly
  between Mathlib's `BoolAlg` and `Profinite` categories.
-/

open CategoryTheory TopologicalSpace

universe u

section StoneSpec

/-- The Stone spectrum of a Boolean algebra `B`, defined as its Priestley spectrum
`PriestleySpec B` (points are bounded lattice homomorphisms `B → Bool`, equivalently ultrafilters
or maximal/prime ideals of `B`). -/
abbrev StoneSpec (B : Type u) [BooleanAlgebra B] := PriestleySpec B

variable {B : Type u} [BooleanAlgebra B]

/-- The pointwise order on the Stone spectrum of a Boolean algebra is discrete (`p ≤ q ↔ p = q`).
-/
theorem stoneSpec_le_iff_eq {p q : StoneSpec B} : p ≤ q ↔ p = q := by
  constructor
  · intro hpq
    ext a
    have hle : p.toHom a ≤ q.toHom a := hpq a
    have hlec : p.toHom aᶜ ≤ q.toHom aᶜ := hpq aᶜ
    rw [map_compl', map_compl'] at hlec
    cases hp : p.toHom a <;> cases hq : q.toHom a
    · rfl
    · rw [hp, hq] at hlec
      exact absurd hlec (by decide)
    · rw [hp, hq] at hle
      exact absurd hle (by decide)
    · rfl
  · rintro rfl
    exact le_rfl

/-- Every subset of `StoneSpec B` is an upper set. -/
theorem isUpperSet_of_stoneSpec (s : Set (StoneSpec B)) : IsUpperSet s := by
  intro p q hpq hp
  rwa [stoneSpec_le_iff_eq.mp hpq] at hp

/-- For a Boolean algebra `B`, clopen upper sets and clopen sets of `StoneSpec B` coincide. -/
def clopenUpperEquivClopens (B : Type u) [BooleanAlgebra B] :
    ClopenUpperSet (StoneSpec B) ≃o Clopens (StoneSpec B) where
  toFun U := U.toClopens
  invFun U := ⟨U, isUpperSet_of_stoneSpec (U : Set (StoneSpec B))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **Stone's Representation Theorem**: every Boolean algebra `B` is canonically order-isomorphic
(hence Boolean-algebra-isomorphic) to the Boolean algebra of clopen subsets of its Stone space
`StoneSpec B`. -/
noncomputable def stoneRepIso (B : Type u) [BooleanAlgebra B] :
    B ≃o Clopens (StoneSpec B) :=
  (priestleyRepIso B).trans (clopenUpperEquivClopens B)

@[simp]
theorem mem_stoneRepIso (a : B) (p : StoneSpec B) :
    p ∈ stoneRepIso B a ↔ p.toHom a = true :=
  Iff.rfl

/-- Bundled `BoolAlg` isomorphism witnessing Stone's Representation Theorem. -/
noncomputable def stoneRepBoolAlgIso (B : BoolAlg.{u}) :
    B ≅ BoolAlg.of (Clopens (StoneSpec B)) :=
  BoolAlg.Iso.mk (stoneRepIso B)

end StoneSpec

section StoneSpaceReconstruction

/-- Thin wrapper equipping a type `X` with the discrete partial order (`x ≤ y ↔ x = y`), avoiding
any global orphan `PartialOrder` instance on `X`. -/
@[ext]
structure DiscreteOrder (X : Type u) where
  /-- The underlying element of `X`. -/
  val : X

namespace DiscreteOrder

instance {X : Type u} : PartialOrder (DiscreteOrder X) where
  le x y := x = y
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h, hne⟩ => hne h.symm⟩
  le_antisymm _ _ h _ := h

instance {X : Type u} [TopologicalSpace X] : TopologicalSpace (DiscreteOrder X) :=
  TopologicalSpace.induced DiscreteOrder.val inferInstance

/-- Canonical homeomorphism between `DiscreteOrder X` and `X`. -/
def homeo (X : Type u) [TopologicalSpace X] : DiscreteOrder X ≃ₜ X where
  toFun := DiscreteOrder.val
  invFun := DiscreteOrder.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance {X : Type u} [TopologicalSpace X] [CompactSpace X] :
    CompactSpace (DiscreteOrder X) :=
  (homeo X).symm.compactSpace

/-- Every compact Hausdorff totally disconnected space becomes a `PriestleySpace` under the
discrete partial order. -/
instance {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] :
    PriestleySpace (DiscreteOrder X) where
  priestley {x y} hnot := by
    have : TotallySeparatedSpace X :=
      totallyDisconnectedSpace_iff_totallySeparatedSpace.mp inferInstance
    have hne : x.val ≠ y.val := fun h => hnot (DiscreteOrder.ext h)
    obtain ⟨U, hUclopen, hxU, hyUc⟩ := exists_isClopen_of_totally_separated hne
    refine ⟨DiscreteOrder.val ⁻¹' U, hUclopen.preimage continuous_induced_dom,
      fun _ _ hab ha => hab ▸ ha, hxU, hyUc⟩

/-- Under the discrete partial order on `X`, clopen upper sets of `DiscreteOrder X` coincide with
clopen sets of `X`. -/
def clopenUpperEquivClopens (X : Type u) [TopologicalSpace X] :
    ClopenUpperSet (DiscreteOrder X) ≃o Clopens X where
  toFun U := ⟨DiscreteOrder.mk ⁻¹' (U : Set (DiscreteOrder X)),
    U.isClopen.preimage (homeo X).symm.continuous⟩
  invFun V := ⟨⟨DiscreteOrder.val ⁻¹' (V : Set X),
    V.isClopen.preimage continuous_induced_dom⟩, fun _ _ hab ha => hab ▸ ha⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h _ hx => h hx, fun h _ hx => h hx⟩

end DiscreteOrder

/-- **Stone Space Reconstruction**: every profinite (compact Hausdorff totally disconnected) space
`X` is canonically homeomorphic to `StoneSpec (Clopens X)`, derived directly from
`priestleySpaceHomeo` via `DiscreteOrder X`. -/
noncomputable def stoneSpaceHomeo (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] :
    X ≃ₜ StoneSpec (Clopens X) := by
  let φ : BoundedLatticeHom (Clopens X) (ClopenUpperSet (DiscreteOrder X)) :=
    { toFun := (DiscreteOrder.clopenUpperEquivClopens X).symm
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl
      map_top' := rfl
      map_bot' := by ext x; simp [DiscreteOrder.clopenUpperEquivClopens] }
  let ψ : BoundedLatticeHom (ClopenUpperSet (DiscreteOrder X)) (Clopens X) :=
    { toFun := DiscreteOrder.clopenUpperEquivClopens X
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl
      map_top' := rfl
      map_bot' := by ext x; simp [DiscreteOrder.clopenUpperEquivClopens] }
  let hspec : PriestleySpec (ClopenUpperSet (DiscreteOrder X)) ≃ₜ StoneSpec (Clopens X) :=
    { toFun := priestleySpecMap φ
      invFun := priestleySpecMap ψ
      left_inv := fun p => by
        ext U
        rfl
      right_inv := fun q => by
        ext U
        rfl
      continuous_toFun := (priestleySpecMap φ).continuous_toFun
      continuous_invFun := (priestleySpecMap ψ).continuous_toFun }
  exact ((DiscreteOrder.homeo X).symm.trans (priestleySpaceHomeo (DiscreteOrder X))).trans hspec

@[simp]
theorem stoneSpaceHomeo_apply_eq_true_iff {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] (x : X) (U : Clopens X) :
    (stoneSpaceHomeo X x).toHom U = true ↔ x ∈ U :=
  priestleyPointHom_eq_true_iff (DiscreteOrder X) ⟨x⟩
    ((DiscreteOrder.clopenUpperEquivClopens X).symm U)

@[simp]
theorem stoneSpaceHomeo_apply_eq_false_iff {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] (x : X) (U : Clopens X) :
    (stoneSpaceHomeo X x).toHom U = false ↔ x ∉ U := by
  rw [← Bool.not_eq_true, stoneSpaceHomeo_apply_eq_true_iff]

end StoneSpaceReconstruction

section CategoricalStoneDuality

/-- The Stone spectrum functor `BoolAlgᵒᵖ ⥤ Profinite`. -/
noncomputable def stoneSpecFunctor : BoolAlg.{u}ᵒᵖ ⥤ Profinite.{u} where
  obj B := Profinite.of (StoneSpec B.unop)
  map f := CompHausLike.ofHom _ (priestleySpecMap f.unop.hom).toContinuousMap
  map_id _ := by
    ext p
    rfl
  map_comp _ _ := by
    ext p
    rfl

/-- Preimage of clopen sets along a continuous map as a bounded lattice homomorphism. -/
def clopensComap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    BoundedLatticeHom (Clopens Y) (Clopens X) where
  toFun U := ⟨f ⁻¹' U, U.isClopen.preimage f.continuous⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp]
theorem mem_clopensComap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (U : Clopens Y) (x : X) :
    x ∈ clopensComap f U ↔ f x ∈ U :=
  Iff.rfl

/-- The clopen-sets functor `Profinite ⥤ BoolAlgᵒᵖ`. -/
def clopensFunctor : Profinite.{u} ⥤ BoolAlg.{u}ᵒᵖ where
  obj X := Opposite.op (BoolAlg.of (Clopens X))
  map f := Quiver.Hom.op (BoolAlg.ofHom (clopensComap (ConcreteCategory.hom f)))
  map_id _ := by
    apply Quiver.Hom.unop_inj
    ext U
    rfl
  map_comp _ _ := by
    apply Quiver.Hom.unop_inj
    ext U
    rfl

/-- Reconstruction isomorphism `X ≅ (clopensFunctor ⋙ stoneSpecFunctor).obj X` in `Profinite`. -/
noncomputable def stoneSpaceIso (X : Profinite.{u}) :
    X ≅ (clopensFunctor ⋙ stoneSpecFunctor).obj X :=
  CompHausLike.isoOfHomeo (X := X) (Y := (clopensFunctor ⋙ stoneSpecFunctor).obj X)
    (stoneSpaceHomeo X)

/-- **Categorical Stone Duality**: the contravariant equivalence
`BoolAlg.{u}ᵒᵖ ≌ Profinite.{u}` between Boolean algebras and profinite (Stone) spaces
(M. H. Stone, 1936; P. T. Johnstone, *Stone Spaces*, Ch. II §4.4). -/
noncomputable def stoneDuality : BoolAlg.{u}ᵒᵖ ≌ Profinite.{u} :=
  CategoryTheory.Equivalence.mk stoneSpecFunctor clopensFunctor
    (NatIso.ofComponents
      (fun B => (stoneRepBoolAlgIso B.unop).symm.op)
      (fun {B₁ B₂} f => by
        apply Quiver.Hom.unop_inj
        change (stoneRepBoolAlgIso B₂.unop).inv ≫ f.unop =
          BoolAlg.ofHom (clopensComap (priestleySpecMap f.unop.hom).toContinuousMap) ≫
            (stoneRepBoolAlgIso B₁.unop).inv
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        ext a
        exact Iff.rfl))
    (NatIso.ofComponents
      (fun X => (stoneSpaceIso X).symm)
      (fun {X Y} f => by
        have hnat :
            (stoneSpaceIso X).hom ≫ (clopensFunctor ⋙ stoneSpecFunctor).map f =
            f ≫ (stoneSpaceIso Y).hom := by
          apply ConcreteCategory.hom_ext
          intro x
          apply PriestleySpec.ext
          ext U
          let V : Clopens Y := U
          change (stoneSpaceHomeo X x).toHom
              (clopensComap (ConcreteCategory.hom (C := Profinite) f) V) =
            (stoneSpaceHomeo Y (f x)).toHom V
          by_cases h : f x ∈ V
          · rw [(stoneSpaceHomeo_apply_eq_true_iff x
                (clopensComap (ConcreteCategory.hom (C := Profinite) f) V)).mpr h,
              (stoneSpaceHomeo_apply_eq_true_iff (f x) V).mpr h]
          · rw [(stoneSpaceHomeo_apply_eq_false_iff x
                (clopensComap (ConcreteCategory.hom (C := Profinite) f) V)).mpr h,
              (stoneSpaceHomeo_apply_eq_false_iff (f x) V).mpr h]
        change (clopensFunctor ⋙ stoneSpecFunctor).map f ≫ (stoneSpaceIso Y).inv =
          (stoneSpaceIso X).inv ≫ f
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact hnat))

end CategoricalStoneDuality

end TruthMines.Core.Order.PriestleyStoneDuality
