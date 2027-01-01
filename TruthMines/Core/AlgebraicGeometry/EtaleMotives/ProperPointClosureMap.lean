/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperLineBundleClass
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PointClosureCycle

/-! # Proper morphisms on reduced point closures
The morphism from a point closure to the point closure of its image is
proper and dominant. Its generic coefficient is the original residue
extension degree. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {X Y : Scheme.{u}}

private theorem pointClosureIsoAt (W : IntegralSubscheme Y) (y : Y) (h : W.inclusion (genericPoint W.carrier) = y) :
    ∃ e : W.carrier ≅ (pointClosure Y y).carrier, e.hom ≫ (pointClosure Y y).inclusion = W.inclusion := by
  subst y
  exact ⟨pointClosureIso W,pointClosureIso_over W⟩

/-- Proper maps induce a proper dominant map between the reduced closures
of each point and its image, over the same ambient map. -/
theorem exists_proper_pointClosure_map (f : X ⟶ Y) [IsProper f] (x : X) :
    ∃ g : (pointClosure X x).carrier ⟶ (pointClosure Y (f x)).carrier,
      IsDominant g ∧ IsProper g ∧ g ≫ (pointClosure Y (f x)).inclusion = (pointClosure X x).inclusion ≫ f := by
  let W := pointClosure X x
  let V := pointClosure Y (f x)
  let h := W.inclusion ≫ f
  let I := imageSubscheme h
  let t : W.carrier ⟶ I.carrier := h.toImage
  have ht : t ≫ I.inclusion = h := h.toImage_imageι
  let : IsDominant t := inferInstanceAs (IsDominant h.toImage)
  let : IsProper (t ≫ I.inclusion) := ht ▸ inferInstanceAs (IsProper h)
  let : IsProper t := IsProper.of_comp t I.inclusion
  have hi : I.inclusion (genericPoint I.carrier) = f x := by
    rw [← map_generic_of_dominant t,← Scheme.Hom.comp_apply,ht]
    change f (W.inclusion (genericPoint W.carrier)) = f x
    rw [pointClosure_generic]
  obtain ⟨e,he⟩ := pointClosureIsoAt I (f x) hi
  exact ⟨t ≫ e.hom,inferInstance,inferInstance,by rw [Category.assoc,he,ht]⟩

/-- A commutative square with closed horizontal inclusions transports the
residue degree. This includes nonseparable and transcendental extensions. -/
theorem residueDegree_pointClosure_map {f : X ⟶ Y} {x : X}
    (g : (pointClosure X x).carrier ⟶ (pointClosure Y (f x)).carrier)
    (h : g ≫ (pointClosure Y (f x)).inclusion = (pointClosure X x).inclusion ≫ f) :
    g.residueDegree (genericPoint _) = f.residueDegree x := by
  have H := congrArg (fun m ↦ Scheme.Hom.residueDegree m (genericPoint (pointClosure X x).carrier)) h
  simpa only [scheme_residueDegree_comp,residueDegree_of_surjective_stalk,one_mul,mul_one,pointClosure_generic] using H

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
