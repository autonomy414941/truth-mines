module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.DeRham
public import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# The rational cup pairing on the smooth de Rham quotient
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {f : M → N}


attribute [local instance] closedGroup

def drClass (k : ℕ) : ClosedForm E M k →ₗ[ℝ] DR E M k :=
  (exactForms (E := E) (M := M) k).mkQ

theorem drClass_apply {k : ℕ} (a : ClosedForm E M k) :
    drClass k a = deRhamClass a := rfl

variable [FiniteDimensional ℝ E]

theorem cup_add₁ {k l : ℕ} (a b : DR E M k) (c : DR E M l) :
    deRhamCup (a+b) c = deRhamCup a c + deRhamCup b c := by
  induction a using Submodule.Quotient.induction_on with
  | _ a =>
    induction b using Submodule.Quotient.induction_on with
    | _ b =>
      induction c using Submodule.Quotient.induction_on with
      | _ c =>
        have h : closedWedge (a+b) c = closedWedge a c + closedWedge b c := by
          apply Subtype.ext
          rw [closedWedge_val,Submodule.coe_add,Submodule.coe_add,closedWedge_val,closedWedge_val]
          exact map_add (SmoothForm.wedgeFixedRight c.val) a.val b.val
        change deRhamCup (deRhamClass (a+b)) (deRhamClass c) =
          deRhamCup (deRhamClass a) (deRhamClass c) + deRhamCup (deRhamClass b) (deRhamClass c)
        rw [deRhamCup_class,deRhamCup_class,deRhamCup_class,h,deRhamClass_add]

theorem cup_add₂ {k l : ℕ} (a : DR E M k) (b c : DR E M l) :
    deRhamCup a (b+c) = deRhamCup a b + deRhamCup a c := by
  induction a using Submodule.Quotient.induction_on with
  | _ a =>
    induction b using Submodule.Quotient.induction_on with
    | _ b =>
      induction c using Submodule.Quotient.induction_on with
      | _ c =>
        have h : closedWedge a (b+c) = closedWedge a b + closedWedge a c := by
          apply Subtype.ext
          rw [closedWedge_val,Submodule.coe_add,Submodule.coe_add,closedWedge_val,closedWedge_val]
          exact map_add (SmoothForm.wedgeFixedLeft a.val) b.val c.val
        change deRhamCup (deRhamClass a) (deRhamClass (b+c)) =
          deRhamCup (deRhamClass a) (deRhamClass b) + deRhamCup (deRhamClass a) (deRhamClass c)
        rw [deRhamCup_class,deRhamCup_class,deRhamCup_class,h,deRhamClass_add]

/-- Cup product, restricted to rational scalars. -/
def cup (k l : ℕ) : DR E M k →ₗ[ℚ] DR E M l →ₗ[ℚ] DR E M (k+l) :=
  let g (a : DR E M k) : DR E M l →ₗ[ℚ] DR E M (k+l) :=
    (AddMonoidHom.mk' (fun b : DR E M l => deRhamCup a b) (cup_add₂ a)).toRatLinearMap
  (AddMonoidHom.mk' g (fun a b => LinearMap.ext (fun z => cup_add₁ a b z))).toRatLinearMap

theorem cup_apply {k l : ℕ} (a : DR E M k) (b : DR E M l) :
    cup k l a b = deRhamCup a b := rfl

theorem pull_cup [FiniteDimensional ℝ F] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    {k l : ℕ} (a : DR F N k) (b : DR F N l) :
    drPull hf (k+l) (cup k l a b) = cup k l (drPull hf k a) (drPull hf l b) :=
  drPull_cup hf a b

end

end TruthMines.ElevenTwist
