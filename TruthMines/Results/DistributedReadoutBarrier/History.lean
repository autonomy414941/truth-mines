module
public import TruthMines.Results.DistributedReadoutBarrier.Energy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditioning the propagation kernel

Project unseen labels to identity and undo the filter on unseen readouts.
The diagonal multiplier commutes with the check by its matrix support.
Only the relative weight of faults in the inspected groups remains.
-/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}


variable {W : Network n b d c q} {A : Instance n}
  {H : Op (Space b d c q)} {V : View b c q} {a : Bias c}

@[expose] public def Network.clean (W : Network n b d c q)
    (V : View b c q) (a : Bias c) (x : Input n) : Space b d c q → ℂ :=
  fun p => if p.1 = 0 then tilt a V.reads p.2.1 * W.branch x 0 p.2 else 0

private def rest (W : Network n b d c q)
    (V : View b c q) (a : Bias c) (x : Input n) : Space b d c q → ℂ := by
  classical
  exact fun p => if sameOff V.groups p.1 0 ∧ p.1 ≠ 0 then
    W.coeff p.1 * tilt a V.reads p.2.1 * W.branch x p.1 p.2 else 0

private def outside (V : View b c q) (a : Bias c) (p : Space b d c q) : ℂ := by
  classical
  exact if sameOff V.groups p.1 0 then (tilt a V.readsᶜ p.2.1)⁻¹ else 0

private theorem outside_eq {p r : Space b d c q}
    (hf : sameOff V.groups p.1 r.1) (hy : sameOff V.reads p.2.1 r.2.1) :
    outside V a p = outside V a r := by
  have h : sameOff V.groups p.1 0 ↔ sameOff V.groups r.1 0 :=
    ⟨fun h i hi => (hf i hi).symm.trans (h i hi), fun h i hi => (hf i hi).trans (h i hi)⟩
  have e : tilt a V.readsᶜ p.2.1 = tilt a V.readsᶜ r.2.1 := by
    apply prod_congr rfl
    intro i hi
    rw [hy i (mem_compl.mp hi)]
  unfold outside
  by_cases hp : sameOff V.groups p.1 0
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp), e]
  · rw [ite_eq_right hp, ite_eq_right (mt h.mpr hp)]

private theorem restrict_kernel (hV : V.supports H) (v : Space b d c q → ℂ)
    (hv : H *ᵥ v = 0) : H *ᵥ (fun p => outside V a p * v p) = 0 := by
  obtain ⟨M,hM⟩ := hV
  funext p
  have eq : outside V a p * (H *ᵥ v) p = 0 := by simp [hv]
  refine Eq.trans ?_ eq
  simp only [Matrix.mulVec, dotProduct, mul_sum]
  apply sum_congr rfl
  rintro ⟨g,w,u⟩ _
  rcases p with ⟨f,y,z⟩
  rw [hM]
  split
  · next h =>
      rw [outside_eq (p := (f,y,z)) (r := (g,w,u)) (V := V) h.1 h.2, mul_left_comm]
  · simp

private theorem remove_unseen (ha : ∀ i, a i ≠ 0) (y : Data c) :
    (tilt a V.readsᶜ y)⁻¹ * tilt a univ y = tilt a V.reads y := by
  have h : tilt a V.readsᶜ y ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    split
    · exact one_ne_zero
    · exact ha i
  have hs : tilt a V.reads y * tilt a V.readsᶜ y = tilt a univ y :=
    prod_mul_prod_compl _ _
  rw [← hs, mul_comm (tilt a V.reads y), inv_mul_cancel_left₀ h]

private theorem conditioned (hW : W.realizes A) (hV : V.supports H)
    (ha : ∀ i, a i ≠ 0) (x : Input n) (hx : H *ᵥ W.history a x = 0) :
    H *ᵥ (W.clean V a x + rest W V a x) = 0 := by
  have h : W.clean V a x + rest W V a x =
      fun p => outside V a p * W.history a x p := by
    funext p
    rcases p with ⟨f,y,z⟩
    by_cases h0 : f = 0
    · subst f
      have hf : sameOff V.groups (0 : Labels b d) 0 := fun _ _ => rfl
      simp only [Network.clean, rest, Pi.add_apply, outside, Network.history, hf,
        hW.2.2.1, ne_eq, not_true_eq_false, and_false, ite_false, ite_true, add_zero, one_mul]
      rw [← mul_assoc, remove_unseen (V := V) ha]
    · by_cases hf : sameOff V.groups f 0
      · simp only [Network.clean, rest, Pi.add_apply, outside, Network.history, h0, hf,
          ne_eq, not_false_eq_true, and_self, ite_false, ite_true, zero_add]
        rw [← mul_assoc, mul_left_comm _ (W.coeff f), remove_unseen (V := V) ha]
      · simp [Network.clean, rest, outside, Network.history, h0, hf]
  rw [h]
  exact restrict_kernel hV _ hx

private theorem tilt_bound (a : Bias c) (S : Finset (Fin c)) (y : Data c) :
    ‖tilt a S y‖ ^ 2 ≤ ∏ i ∈ S, max 1 (‖a i‖^2) := by
  rw [tilt, norm_prod, ← prod_pow]
  apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro i _
  split
  · simp
  · exact le_max_right _ _

private theorem rest_bound (hW : W.realizes A) (V : View b c q) (a : Bias c) (x : Input n) :
    vectorNormSq (rest W V a x) ≤
      (∏ i ∈ V.reads, max 1 (‖a i‖^2)) * W.tail V.groups := by
  classical
  unfold vectorNormSq Network.tail
  rw [Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro f _
  by_cases hf : sameOff V.groups f 0 ∧ f ≠ 0
  · simp only [rest, ite_eq_left hf]
    have he := hW.2.2.2.1 x f
    unfold vectorNormSq at he
    have hm (t : ℝ) : t = t * ∑ p, ‖W.branch x f p‖ ^ 2 := by rw [he, mul_one]
    rw [hm ((∏ i ∈ V.reads, max 1 (‖a i‖^2)) * ‖W.coeff f‖ ^ 2), mul_sum]
    apply sum_le_sum
    intro p _
    rw [norm_mul, norm_mul, mul_pow, mul_pow, mul_comm (‖W.coeff f‖^2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (tilt_bound a V.reads p.1) (sq_nonneg _)) (sq_nonneg _)
  · simp [rest, hf]

public theorem clean_upper (hW : W.realizes A) (he : effect H) (hV : V.supports H)
    (ha : ∀ i, a i ≠ 0) (x : Input n) (hx : H *ᵥ W.history a x = 0) :
    energy H (W.clean V a x) ≤ (∏ i ∈ V.reads, max 1 (‖a i‖^2)) * W.tail V.groups := by
  rw [kernel_transfer he.1 (conditioned hW hV ha x hx)]
  exact (he.2 _).2.trans (rest_bound hW V a x)

end
end TruthMines.Results.DistributedReadoutBarrier
