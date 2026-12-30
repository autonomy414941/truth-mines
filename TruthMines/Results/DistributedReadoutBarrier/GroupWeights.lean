module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Ports
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fibrewise inequalities for grouped label weights. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

open Function (update)

variable {P Q : Port d} {i j : Fin b} {v : Vec b d c q}

variable {W : Network n b d c q} {J : Finset (Fin b)} {ρ : Fin b → ℝ} {B : ℝ}

private def exchange (i : Fin b) : Labels b d × Letter d ≃ Labels b d × Letter d where
  toFun p := (update p.1 i p.2,p.1 i)
  invFun p := (update p.1 i p.2,p.1 i)
  left_inv p := by simp
  right_inv p := by simp

private theorem count_updates (i : Fin b) (g : Labels b d → ℝ) :
    (∑ f, ∑ j : Letter d, g (update f i j)) = (d+1 : ℝ) * ∑ f, g f := by
  have h := (exchange (d := d) i).sum_comp (fun p => g p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa only [exchange, Equiv.coe_fn_mk, sum_const, card_univ, Letter, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sum] using h

public theorem sum_le_by_letter (i : Fin b) {g h : Labels b d → ℝ}
    (he : ∀ f : Labels b d, (∑ j : Letter d, g (update f i j)) ≤
      ∑ j : Letter d, h (update f i j)) : ∑ f, g f ≤ ∑ f, h f := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < d+1 by positivity)
  rw [← count_updates i g, ← count_updates i h]
  exact sum_le_sum fun f _ => he f

@[expose] public def Network.weight (W : Network n b d c q) (J : Finset (Fin b))
    (f : Labels b d) : ℝ := by
  classical
  exact if sameOff J f 0 then ‖W.coeff f‖^2 else 0

public theorem weight_nonneg (W : Network n b d c q) (J : Finset (Fin b)) (f : Labels b d) :
    0 ≤ W.weight J f := by
  unfold Network.weight
  split
  · exact sq_nonneg _
  · exact le_rfl

public theorem weight_step (hg : W.grouped J ρ B) (hi : i ∈ J) (f : Labels b d)
    (a : Letter d) (ha : a ≠ 0) :
    W.weight J (update f i a) = (ρ i)^2 * W.weight J (update f i 0) := by
  have eq (u : Letter d) : sameOff J (update f i u) 0 ↔ sameOff J f 0 := by
    have e (j : Fin b) (hj : j ∉ J) : update f i u j = f j :=
      Function.update_of_ne (show j ≠ i by rintro rfl; exact hj hi) _ _
    exact ⟨fun h j hj => (e j hj).symm.trans (h j hj),
      fun h j hj => (e j hj).trans (h j hj)⟩
  unfold Network.weight
  by_cases hf : sameOff J f 0
  · rw [ite_eq_left ((eq a).mpr hf), ite_eq_left ((eq 0).mpr hf),
      (hg i hi).2 _ (by rwa [Function.update_self]), Function.update_idem]
  · rw [ite_eq_right (mt (eq a).mp hf), ite_eq_right (mt (eq 0).mp hf), mul_zero]

private theorem weight_insert (hg : W.grouped (insert i J) ρ B) (hi : i ∉ J)
    (f : Labels b d) :
    (∑ a : Letter d, W.weight (insert i J) (update f i a)) ≤
      ∑ a : Letter d, (1+B) * W.weight J (update f i a) := by
  have e : sameOff (insert i J) (update f i 0) 0 ↔ sameOff J (update f i 0) 0 := by
    refine ⟨fun h j hj => ?_, fun h j hj => h j (fun he => hj (mem_insert_of_mem he))⟩
    by_cases he : j = i
    · subst j
      simp
    · exact h j (by simp [he,hj])
  have hw : W.weight (insert i J) (update f i 0) = W.weight J (update f i 0) := by
    unfold Network.weight
    by_cases h : sameOff J (update f i 0) 0
    · rw [ite_eq_left (e.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt e.mp h), ite_eq_right h]
  rw [sum_eq_single (s := univ) (f := fun a : Letter d => (1+B) * W.weight J (update f i a)) 0]
  · rw [← sum_erase_add _ _ (mem_univ (0 : Letter d))]
    have h : (∑ a ∈ univ.erase (0 : Letter d), W.weight (insert i J) (update f i a)) =
        d * ((ρ i)^2 * W.weight J (update f i 0)) := by
      calc
        _ = ∑ _a ∈ univ.erase (0 : Letter d), (ρ i)^2 * W.weight J (update f i 0) := by
          apply sum_congr rfl
          intro a ha
          rw [weight_step hg (mem_insert_self _ _) f a (mem_erase.mp ha).1, hw]
        _ = _ := by simp [Letter, card_erase_of_mem]
    rw [h, hw, ← mul_assoc, add_mul, one_mul, add_comm]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (hg i (mem_insert_self _ _)).1 (weight_nonneg W J _)) _
  · intro a _ ha
    have h : ¬sameOff J (update f i a) 0 := by
      intro h
      exact ha (by simpa using h i hi)
    rw [Network.weight, ite_eq_right h, mul_zero]
  · simp

public theorem grouped_mass (h0 : W.coeff 0 = 1) (hB : 0 ≤ B) (hg : W.grouped J ρ B) :
    ∑ f, W.weight J f ≤ (1+B)^J.card := by
  induction J using Finset.induction_on with
  | empty =>
      rw [sum_eq_single 0]
      · have he : sameOff ∅ (0 : Labels b d) 0 := fun _ _ => rfl
        rw [Network.weight, ite_eq_left he, h0]
        simp
      · intro f _ hf
        have he : ¬sameOff ∅ f 0 := fun h => hf (funext (fun j => h j (notMem_empty _)))
        rw [Network.weight, ite_eq_right he]
      · simp
  | @insert i J hi ih =>
      have hj : W.grouped J ρ B := fun j hj => hg j (mem_insert_of_mem hj)
      calc
        _ ≤ ∑ f, (1+B) * W.weight J f := sum_le_by_letter i (weight_insert hg hi)
        _ ≤ _ := by
          rw [← mul_sum, card_insert_of_notMem hi, pow_succ']
          exact mul_le_mul_of_nonneg_left (ih hj) (by positivity)

end
end TruthMines.Results.DistributedReadoutBarrier
