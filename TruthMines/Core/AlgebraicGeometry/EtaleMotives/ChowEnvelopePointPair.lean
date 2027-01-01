/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowEnvelope

/-! # Point lifting in the Čech square of an envelope

For every point upstairs, a rational point of the geometric square lies
over it with degree one and over the chosen split lift of its image with
the original residue degree. This includes transcendental residue
extensions, for which the integral push coefficient is zero.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {X Y : Scheme.{u}} {f : Y ⟶ X}

/-- An actual rational point above x, chosen only to construct the
homotopy on freely generated cycles. No choice descends to Chow by fiat. -/
def IsCompletelyDecomposed.chosenLift (h : IsCompletelyDecomposed f) (x : X) :
    Spec (X.residueField x) ⟶ Y :=
  ((completelyDecomposed_iff_residue_lifts _).mp h x).choose

theorem IsCompletelyDecomposed.chosenLift_fac (h : IsCompletelyDecomposed f) (x : X) :
    h.chosenLift x ≫ f = X.fromSpecResidueField x :=
  ((completelyDecomposed_iff_residue_lifts _).mp h x).choose_spec

def IsCompletelyDecomposed.splitPoint (h : IsCompletelyDecomposed f) (x : X) : Y :=
  h.chosenLift x default

theorem IsCompletelyDecomposed.splitPoint_spec (h : IsCompletelyDecomposed f) (x : X) :
    f (h.splitPoint x) = x ∧ f.residueDegree (h.splitPoint x) = 1 :=
  residue_of_fieldPointLift f x (h.chosenLift x) (h.chosenLift_fac x)

set_option backward.isDefEq.respectTransparency false in
/-- The two points can be paired over the base with the required intrinsic
residue degrees for both projections. No section of the proper map itself
is required. -/
theorem IsCompletelyDecomposed.exists_cechPoint (h : IsCompletelyDecomposed f) (y : Y) :
    ∃ z : (pullback f f : Scheme.{u}), pullback.fst f f z = y ∧
      (pullback.fst f f).residueDegree z = 1 ∧ pullback.snd f f z = h.splitPoint (f y) ∧
      (pullback.snd f f).residueDegree z = f.residueDegree y := by
  let a := Y.fromSpecResidueField y
  let b := Spec.map (f.residueFieldMap y) ≫ h.chosenLift (f y)
  have hfac : a ≫ f = b ≫ f := by
    change a ≫ f = (Spec.map (f.residueFieldMap y) ≫ h.chosenLift (f y)) ≫ f
    rw [Category.assoc,h.chosenLift_fac,f.SpecMap_residueFieldMap_fromSpecResidueField]
  let v := pullback.lift a b hfac
  let w := (default : Spec (Y.residueField y))
  let z := v w
  have h₁ := residue_of_fieldPointLift (pullback.fst f f) y v (pullback.lift_fst ..)
  have h₂ : pullback.snd f f z = h.splitPoint (f y) := by
    have e := congrArg (fun m : Spec (Y.residueField y) ⟶ Y ↦ m w) (show v ≫ pullback.snd f f = b by exact pullback.lift_snd ..)
    refine e.trans (congrArg (h.chosenLift (f y)) ?_)
    exact Subsingleton.elim _ _
  have hd := congrArg (fun m : (pullback f f : Scheme.{u}) ⟶ X ↦ m.residueDegree z)
    (pullback.condition (f := f) (g := f))
  rw [scheme_residueDegree_comp,scheme_residueDegree_comp,h₁.1,h₁.2,h₂,(h.splitPoint_spec (f y)).2,
    mul_one,one_mul] at hd
  exact ⟨z,h₁.1,h₁.2,h₂,hd.symm⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
