module

public import TruthMines.Core.AlgebraicGeometry.Hodge.CovectorWedge
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.HodgeWeights
import Mathlib.Tactic.Ring

/-!
# Rotations of alternating covector wedges

The same fiber calculation is used for the Hodge–Riemann pairing of
invariant forms and for Chern forms on general complex manifolds.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann

open TorusHodge TorusHodge.Spectral

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

/-- The circle characters of covectors multiply under the geometric wedge. -/
theorem wedgeCovector_rotation {k l : ℕ} (a : Alt k E) (b : Alt l E) (t : ℝ) (A B : ℂ)
    (ha : ∀ w, a (rotateSlots w t)=A*a w) (hb : ∀ w, b (rotateSlots w t)=B*b w)
    (v : Fin (k+l) → E) :
    wedgeCovector a b (rotateSlots v t) = (A*B) * wedgeCovector a b v := by
  classical
  change wedgeAlt a b (rotateSlots v t) = (A*B) * wedgeAlt a b v
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, sum_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  induction q using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
      LinearMap.mul'_apply, Function.comp_apply]
    change Equiv.Perm.sign σ •
        (a (rotateSlots (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) t) *
         b (rotateSlots (fun i => v (finSumFinEquiv (σ (Sum.inr i)))) t)) =
       (A*B) * (Equiv.Perm.sign σ •
        (a (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
         b (fun i => v (finSumFinEquiv (σ (Sum.inr i))))))
    rw [ha, hb]
    simp only [Units.smul_def, zsmul_eq_mul]
    ring

end
end TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
