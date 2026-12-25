/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.Group
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Actual finite tensor families of central simple algebras

An ordered finite tensor product of native central simple algebras
has the product of their actual Brauer classes and the product of
their vector-space dimensions. A finite indexed family uses an
enumeration, producing a genuine iterated tensor algebra.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace TruthMines.Core.Algebra.BrauerGroup

universe u v
variable (K : Type u) [Field K]

/-- The actual iterated tensor algebra of a list, starting at the
ground-field central simple algebra. -/
def tensorCSAList : List (CSA.{u,u} K) → CSA.{u,u} K
  | [] => fieldCSA K
  | A :: l => tensorCSA A (tensorCSAList l)

theorem tensorCSAList_class (l : List (CSA.{u,u} K)) :
    (Quotient.mk _ (tensorCSAList K l) : _root_.BrauerGroup.{u,u} K) =
      (l.map (fun A : CSA.{u,u} K => (Quotient.mk _ A : _root_.BrauerGroup.{u,u} K))).prod := by
  induction l with
  | nil => simp [tensorCSAList,brauerClass_field]
  | cons A l ih => rw [tensorCSAList,brauerClass_tensor,ih,List.map_cons,List.prod_cons]

theorem tensorCSAList_finrank (l : List (CSA.{u,u} K)) :
    Module.finrank K (tensorCSAList K l) = (l.map (fun A : CSA.{u,u} K => Module.finrank K A)).prod := by
  induction l with
  | nil => change Module.finrank K K = 1; exact Module.finrank_self K
  | cons A l ih =>
    change Module.finrank K (A ⊗[K] tensorCSAList K l) =
      Module.finrank K A * (l.map (fun A : CSA.{u,u} K => Module.finrank K A)).prod
    rw [Module.finrank_tensorProduct,ih]

/-- An actual finite tensor algebra, using a finite enumeration. -/
def tensorCSAFamily {ι : Type v} [Fintype ι] (A : ι → CSA.{u,u} K) : CSA.{u,u} K :=
  tensorCSAList K (List.ofFn (A ∘ (Fintype.equivFin ι).symm))

theorem tensorCSAFamily_class {ι : Type v} [Fintype ι] (A : ι → CSA.{u,u} K) :
    (Quotient.mk _ (tensorCSAFamily K A) : _root_.BrauerGroup.{u,u} K) =
      ∏ i, Quotient.mk _ (A i) := by
  rw [tensorCSAFamily,tensorCSAList_class,List.map_ofFn,List.prod_ofFn]
  exact Fintype.prod_equiv (Fintype.equivFin ι).symm _ _ (fun _ => rfl)

theorem tensorCSAFamily_finrank {ι : Type v} [Fintype ι] (A : ι → CSA.{u,u} K) :
    Module.finrank K (tensorCSAFamily K A) = ∏ i, Module.finrank K (A i) := by
  rw [tensorCSAFamily,tensorCSAList_finrank,List.map_ofFn,List.prod_ofFn]
  exact Fintype.prod_equiv (Fintype.equivFin ι).symm _ _ (fun _ => rfl)

end TruthMines.Core.Algebra.BrauerGroup
