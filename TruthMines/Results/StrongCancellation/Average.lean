module

public import TruthMines.Results.StrongCancellation.Threshold
public import TruthMines.Results.StrongCancellation.Distinct

/-!
# Average over the known member
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.StrongCancellation

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory

variable {I : Type} [Fintype I] {m : I → ℕ} {C : Finset (∀ i, Fin (m i))}

theorem averaged (hm : ∀ i, 2 ≤ m i) (h : Strong C) (hc : C.Nonempty) :
    2 * log C.card - 2 * log 2 / C.card ≤ ∑ i, cost (m i) := by
  let : Nonempty ↥C := hc.to_subtype
  let P := Law.uniform ↥C
  let g (x : ↥C) (i : I) := P.info (fun y ↦ x.val i ⊔ y.val i) +
    P.info (fun y ↦ x.val i ⊓ y.val i)
  have he (x : ↥C) : 2 * log C.card - 2 * log 2 / C.card ≤ ∑ i, g x i := by
    refine (h.info x).trans ?_
    unfold g
    rw [sum_add_distrib]
    exact add_le_add (letters P (up x)) (letters P (down x))
  have hh := P.le_mean (f := fun x ↦ ∑ i, g x i) (fun x _ ↦ he x)
  rw [P.sum_mean] at hh
  exact hh.trans (sum_le_sum fun i _ ↦ for_symbol P (fun x ↦ x.val i) (hm i))

end TruthMines.Results.StrongCancellation

end
