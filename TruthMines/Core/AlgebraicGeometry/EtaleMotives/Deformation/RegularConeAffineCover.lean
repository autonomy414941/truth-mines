/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConeCoordinateMap
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.AffineIdealPullback
/-! # Frames and normal coordinates on common affine charts
A local regular sequence transports both to a polynomial presentation of the normal cone and to a frame on the same part of the centre. -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open Projectivization
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)
variable {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
abbrev ambientAffine : X.affineOpens := ⟨j.opensRange,isAffineOpen_opensRange j⟩
abbrev ambientRead := (affineChartReadIso j j.opensRange rfl).commRingCatIsoToRingEquiv
theorem affineIdeal_chart :
    affineIdeal (I.comap j) = (I.ideal (ambientAffine j)).map (ambientRead j).toRingHom := by
  have q := ideal_comap_chart j I (ambientAffine j)
    (⟨⊤,isAffineOpen_top _⟩ : (Spec R).affineOpens) (preimChart j _ rfl)
  unfold affineIdeal
  rw [q]
  change ((I.ideal _).map _).comap (Scheme.ΓSpecIso R).inv.hom = _
  let a := (j.appLE j.opensRange ⊤ (preimChart j _ rfl)).hom
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  calc
    _ = ((I.ideal (ambientAffine j)).map a).map e := Ideal.comap_symm e
    _ = _ := by change Ideal.map e.toRingHom (Ideal.map a _) = _; rw [Ideal.map_map]; rfl


/-- A regular system on any affine chart transports to the affine open viewed in X. -/
theorem regular_chart_coords (rs : List R) (h : RingTheory.Sequence.IsWeaklyRegular R rs)
    (eq : affineIdeal (I.comap j) = Ideal.ofList rs) :
    Nonempty (NormalCoordinates (I.ideal (ambientAffine j)) rs.length) := by
  let e := ambientRead j
  let ss := rs.map e.symm
  have reg : RingTheory.Sequence.IsWeaklyRegular Γ(X,j.opensRange) ss := by
    apply (e.symm.toAddEquiv.isWeaklyRegular_congr (as := rs) (bs := ss) ?_).mp h
    clear h eq
    induction rs with
    | nil => exact .nil
    | cons a l ih =>
      exact .cons (fun x ↦ e.symm.map_mul a x) ih
  have hi : I.ideal (ambientAffine j) = Ideal.ofList ss := by
    have h0 := (affineIdeal_chart I j).symm.trans eq
    have e0 := congrArg (Ideal.map e.symm.toRingHom) h0
    rw [Ideal.map_map,show e.symm.toRingHom.comp (ambientRead j).toRingHom = RingHom.id _ from RingHom.ext (fun x ↦ e.symm_apply_apply x),Ideal.map_id,Ideal.map_ofList] at e0
    exact e0
  obtain ⟨v,_⟩ := exists_ordered_regularSequence_coordinates ss reg
  rw [hi]
  simpa [ss] using (Nonempty.intro v)

theorem goodChart_at (c : ℕ) (h : LocallyRegularSequence I c) (z : I.subscheme) :
    ∃ U : X.affineOpens, z ∈ centerOpen I U ∧
      Nonempty (OpenVectorFrame (conormalModule I) (centerOpen I U) c) ∧
      Nonempty (NormalCoordinates (I.ideal U) c) := by
  obtain ⟨R,j,hj,rs,hz,rfl,hr,eq⟩ := h z
  let : IsOpenImmersion j := hj
  exact ⟨ambientAffine j,hz,frameOfAffineRegularSequence I j rs hr eq,regular_chart_coords I j rs hr eq⟩
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
