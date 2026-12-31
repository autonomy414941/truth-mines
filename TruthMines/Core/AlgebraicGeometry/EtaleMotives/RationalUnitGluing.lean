module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleRationalDivisor
public import TruthMines.Core.RingTheory.NormalHeightOne
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-! # Regularity and invertibility of rational functions are local
On an integral scheme, representatives of one rational function
in all actual stalks glue to a genuine section. This will compare
height-one regularity to line-bundle triviality on normal schemes. -/
@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} [IsIntegral X]

/-- A function-field element regular in each actual stalk on a
nonempty open is the image of a genuine section on that open. -/
theorem section_exists_of_stalkRegular (U : X.Opens) [Nonempty U] (q : X.functionField)
    (hq : ∀ x ∈ U, ∃ a : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField a = q) :
    ∃ t : Γ(X,U), X.germToFunctionField U t = q := by
  classical
  have H (x : U) : ∃ (V : X.Opens) (h : V ≤ U) (hx : x.val ∈ V) (b : Γ(X,V)),
      letI : Nonempty V := ⟨⟨x,hx⟩⟩
      X.germToFunctionField V b = q := by
    obtain ⟨a,ha⟩ := hq x x.prop
    obtain ⟨V,hV,hx,b,hb⟩ := X.presheaf.exists_le_germ_eq a x.prop
    letI : Nonempty V := ⟨⟨x,hx⟩⟩
    refine ⟨V,hV,hx,b,?_⟩
    rw [← X.algebraMap_germ_eq_germToFunctionField hx, hb, ha]
  choose V hV hx b hb using H
  let i (x : U) : V x ⟶ U := homOfLE (hV x)
  have hc : U ≤ iSup V := fun x hxU => Opens.mem_iSup.mpr ⟨⟨x,hxU⟩, hx _⟩
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf V b := by
    intro x y
    apply TopCat.Presheaf.section_ext X.sheaf
    intro z hz
    change X.presheaf.germ _ z hz ((X.presheaf.map (Opens.infLELeft (V x) (V y)).op) (b x)) =
      X.presheaf.germ _ z hz ((X.presheaf.map (Opens.infLERight (V x) (V y)).op) (b y))
    simp only [TopCat.Presheaf.germ_res_apply]
    apply IsFractionRing.injective (X.presheaf.stalk z) X.functionField
    letI : Nonempty (V x) := ⟨⟨x,hx x⟩⟩
    letI : Nonempty (V y) := ⟨⟨y,hx y⟩⟩
    rw [X.algebraMap_germ_eq_germToFunctionField hz.1,
      X.algebraMap_germ_eq_germToFunctionField hz.2, hb x, hb y]
  obtain ⟨t,ht,_⟩ := X.sheaf.existsUnique_gluing' V U i hc b hcompat
  let x : U := ⟨genericPoint X, nonemptyPointGenericOpen U inferInstance⟩
  letI : Nonempty (V x) := ⟨⟨x,hx x⟩⟩
  change Γ(X,U) at t
  have hh : X.presheaf.map (i x).op t = b x := ht x
  refine ⟨t,?_⟩
  rw [← X.algebraMap_germ_eq_germToFunctionField x.prop,
    ← X.presheaf.germ_res_apply (i x) x (hx x) t, hh,
    X.algebraMap_germ_eq_germToFunctionField (hx x)]
  exact hb x

/-- The actual units on an open are exactly the rational units
represented in every local ring of the open. -/
theorem sectionUnit_exists_of_stalkUnit (U : X.Opens) [Nonempty U] (q : X.functionFieldˣ)
    (hq : ∀ x ∈ U, q ∈ stalkRationalUnits X x) :
    ∃ t : Γ(X,U)ˣ, sectionRationalUnit U inferInstance t = q := by
  obtain ⟨t,ht⟩ := section_exists_of_stalkRegular U q.val (by
    intro x hx
    obtain ⟨r,hr⟩ := hq x hx
    exact ⟨r.val, congrArg Units.val hr⟩)
  obtain ⟨s,hs⟩ := section_exists_of_stalkRegular U q.inv (by
    intro x hx
    obtain ⟨r,hr⟩ := hq x hx
    exact ⟨r.inv, congrArg Units.inv hr⟩)
  have hmul : t*s = 1 := by
    apply X.germToFunctionField_injective U
    rw [map_mul,ht,hs,map_one,q.val_inv]
  refine ⟨⟨t,s,hmul,mul_comm s t ▸ hmul⟩,?_⟩
  exact Units.ext ht

/-- Sections on any nonempty affine open of an integral scheme
with normal stalks are integrally closed in the actual function field. -/
theorem affineNormal_of_stalkNormal {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (hn : ∀ x ∈ U, IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsIntegrallyClosed Γ(X,U) := by
  letI := functionField_isFractionRing_of_isAffineOpen X U hU
  apply (isIntegrallyClosed_iff X.functionField).2
  intro q hq
  apply section_exists_of_stalkRegular U q
  intro x hx
  letI := hn x hx
  letI := X.presheaf.algebra_section_stalk ⟨x,hx⟩
  letI := functionField_isScalarTower X U ⟨x,hx⟩
  exact IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.tower_top (A := X.presheaf.stalk x) hq)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
