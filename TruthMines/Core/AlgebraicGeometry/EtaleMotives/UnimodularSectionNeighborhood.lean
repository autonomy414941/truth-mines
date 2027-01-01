/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SectionZeroStalkBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RestrictedVectorFrame
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.UnimodularSymmetricSection

/-! # Hyperplane equations off the intrinsic zero scheme of a section

A point outside the scheme-theoretic zero scheme has a genuine affine
neighborhood on which a single coordinate of the given section is a unit.
Over that neighborhood the corresponding homogeneous degree-one form is a
non-zero-divisor, with no reducedness or regularity assumption on the base. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSection
open Projectivization
universe u
variable {X : Scheme.{u}} {E : X.Modules} {r : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem coordinate_res {W U V : X.Opens} (e : OpenVectorFrame E W r)
    (hU : U ≤ W) (h : V ≤ U) (s : Γ(E,⊤)) (i : Fin r) :
    X.presheaf.map (homOfLE h).op ((sectionBasis e hU).repr (sectionValue s U) i) =
      (sectionBasis e (h.trans hU)).repr (sectionValue s V) i := by
  let b := sectionBasis e hU
  let c := sectionBasis e (h.trans hU)
  let f := E.val.restrictₛₗ (homOfLE h).op
  have he : ∀ j, f (b j) = c j := sectionBasis_restrict e hU h
  have hs : f (sectionValue s U) = sectionValue s V := sectionValue_res s h
  have g := congrArg f (b.sum_repr (sectionValue s U))
  rw [map_sum,hs] at g
  simp only [map_smulₛₗ,he] at g
  rw [←g]
  exact (congrFun (c.repr_sum_self (fun j ↦ (X.presheaf.map (homOfLE h).op).hom (b.repr (sectionValue s U) j))) i).symm

/-- Literal unit-coordinate affine chart, hence a regular homogeneous
linear form even over singular, nonreduced bases. -/
theorem exists_regular_linear_chart [_root_.AlgebraicGeometry.IsNoetherian X] (hE : HasLocalFrames E r)
    (v : Γ(E,⊤)) (x : X) (hx : x ∉ (zeroIdeal hE v).support) :
    ∃ A : FramedAffine E r, x ∈ A.val.val ∧
      SymmetricAlgebra.ι Γ(X,A.val.val) Γ(E,A.val.val) (sectionValue v A.val.val) ∈
        nonZeroDivisors (SymmetricAlgebra Γ(X,A.val.val) Γ(E,A.val.val)) := by
  classical
  obtain ⟨_,⟨U,rfl⟩,hu,_⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_framedAffines E r hE) (Opens.mem_top x)
  obtain ⟨W,hUW,⟨e⟩⟩ := U.property
  let b := sectionBasis e hUW
  let a := fun i ↦ b.repr (sectionValue v U.val.val) i
  have hI : (zeroIdeal hE v).ideal U.val = Ideal.span (Set.range a) :=
    (zeroIdeal_affine hE v U.val (restrictVectorFrame e hUW)).trans (evaluationIdeal_eq_span b _)
  have hv : ∃ i, x ∈ X.basicOpen (a i) := by
    by_contra! hn
    apply hx
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hu,hI,X.zeroLocus_span,X.mem_zeroLocus_iff]
    rintro _ ⟨i,rfl⟩
    exact hn i
  obtain ⟨j,hj⟩ := hv
  let V := X.basicOpen (a j)
  let hVU : V ≤ U.val.val := X.basicOpen_le _
  let A : FramedAffine E r := ⟨⟨V,U.val.property.basicOpen _⟩,W,hVU.trans hUW,⟨e⟩⟩
  have hu' := X.toRingedSpace.isUnit_res_basicOpen (a j)
  change IsUnit (X.presheaf.map (homOfLE hVU).op (b.repr (sectionValue v U.val.val) j)) at hu'
  rw [coordinate_res e hUW hVU v j] at hu'
  let : Nontrivial Γ(X,V) := (X.presheaf.germ V x hj).hom.domain_nontrivial
  exact ⟨A,hj,ι_regular_of_unit_coordinate (sectionBasis e (hVU.trans hUW)) _ j hu'⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSection
