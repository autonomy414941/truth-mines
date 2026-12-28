module

public import TruthMines.Core.Complexity.SubexponentialSAT.DeformedCounting
public import TruthMines.Core.Complexity.SubexponentialSAT.HasseRecovery

/-! Exact recovery of the original CNF count from the low-order jets
computed solely by small support masks, bounded integer measurements,
and assignments within individual variable groups. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial Classical
open Finset Polynomial

variable {V E I α : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype α] [LinearOrder α]
variable {Q B : ℕ}
variable (F : ClauseIncidenceSystem V E I)
variable (L : IncidenceLayout F.variableOf F.clauseOf Q B α)

noncomputable local instance groupingFintypeExactCounting (R : ℕ) : Fintype (GroupMeasurements α Q B R) := by
  unfold GroupMeasurements
  infer_instance

/-- Jet data at an interpolation node, with no global assignment sum. -/
noncomputable def separatedJet (R : ℕ) (t : Fin Q) (j : ℕ) : ℚ :=
  ∑ H ∈ (univ : Finset (Finset V)).filter (fun H => H.card ≤ j),
    ∑ U ∈ H.powerset, (-1 : ℚ) ^ (H.card - U.card) *
      (∑ y : α → GroupMeasurements α Q B R,
        ∏ g : α, ∑ a ∈ univ.filter (fun a => groupMeasurements L R t g a = y g ∧
          groupAdmissible L t H g a),
          groupedClauseProduct L F R t U g a y).coeff j

theorem separatedJet_eq (R : ℕ) (t : Fin Q) (j : ℕ) :
    separatedJet F L R t j =
      (Polynomial.taylor ((t.val : ℚ) + 1) (countingPolynomial F (placedBasis L R))).coeff j := by
  rw [countingPolynomial_coeff_recover]
  unfold separatedJet
  apply Finset.sum_congr rfl
  intro H hH
  apply Finset.sum_congr rfl
  intro U hU
  rw [shiftedProduct_grouped_sum L F rfl]

def countNode (Q : ℕ) (t : Fin Q) : ℚ := (t.val : ℚ) + 1

lemma countNode_injective (Q : ℕ) : Function.Injective (countNode Q) := by
  intro s t h
  unfold countNode at h
  exact Fin.ext (by exact_mod_cast add_right_cancel h)

/-- Actual count reconstruction from the separated interpolation data. -/
noncomputable def separatedCount (R J : ℕ) : ℚ :=
  (hasseInterpolate (countNode Q) J (fun t j => separatedJet F L R t j.val)).eval 0

/-- Exact deterministic algebraic count formula for a real bounded-degree
incidence placement. All exponential enumerations in the right hand side
are confined to support-mask pairs, bounded measurements, or a single
small group of variables. -/
theorem separatedCount_eq (R J : ℕ) (hJ : 0 < J)
    (hdeg : Fintype.card I * (2 * R) < Q * J) :
    separatedCount F L R J = (countAssignments F : ℚ) := by
  unfold separatedCount
  rw [show (fun (t : Fin Q) (j : Fin J) => separatedJet F L R t j.val) =
    (fun t j => (Polynomial.taylor (countNode Q t)
      (countingPolynomial F (placedBasis L R))).coeff j.val) from by
        funext t j
        exact separatedJet_eq F L R t j.val]
  rw [hasseInterpolate_eq (countNode Q) (countNode_injective Q) hJ]
  · exact countingPolynomial_eval_zero F _ (placedBasis_eval_zero L R)
  · rw [Fintype.card_fin]
    exact (countingPolynomial_natDegree F _ _ (placedBasis_natDegree L R)).trans_lt hdeg

end TruthMines.Core.Complexity.SubexponentialSAT

