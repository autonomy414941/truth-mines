module
public import TruthMines.Results.DistributedReadoutBarrier.PortMass
public import TruthMines.Results.DistributedReadoutBarrier.GroupWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted fault losses and independent projections

The weight assigned to a nonzero local label is constant within that fibre.
Preserving its zero coordinate turns contraction in ordinary squared norm into
contraction in the weighted norm. This also controls a different group's loss.
-/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

open Function (update)

variable {P Q : Port d} {i j : Fin b} {v : Vec b d c q}

variable {W : Network n b d c q} {J : Finset (Fin b)} {ρ : Fin b → ℝ} {B τ : ℝ}

@[expose] public def Network.loss (W : Network n b d c q) (J : Finset (Fin b)) (i : Fin b)
    (v : Vec b d c q) : ℝ :=
  ∑ f : Labels b d, if f i = 0 then 0 else W.weight J f * massAt v f

private theorem erase_contraction (hp : P.fixedAtZero i v) (f : Labels b d) :
    ∑ a ∈ univ.erase (0 : Letter d), massAt (P.retain i v) (update f i a) ≤
      ∑ a ∈ univ.erase (0 : Letter d), massAt v (update f i a) := by
  have e : massAt (P.retain i v) (update f i 0) = massAt v (update f i 0) := by
    unfold massAt
    simp_rw [hp _ (Function.update_self _ _ _)]
  have h := P.mass_bound i f v
  rw [← sum_erase_add _ _ (mem_univ (0 : Letter d)), ← sum_erase_add _ (fun a =>
    massAt v (update f i a)) (mem_univ (0 : Letter d)), e] at h
  exact le_of_add_le_add_right h

public theorem loss_contract (hg : W.grouped J ρ B) (hi : i ∈ J)
    (hij : i ≠ j) (hp : P.fixedAtZero i v) :
    W.loss J j (P.retain i v) ≤ W.loss J j v := by
  unfold Network.loss
  apply sum_le_by_letter i
  intro f
  by_cases hj : f j = 0
  · simp [Function.update_of_ne hij.symm, hj]
  simp only [Function.update_of_ne hij.symm, hj, ite_false]
  have e : massAt (P.retain i v) (update f i 0) = massAt v (update f i 0) := by
    unfold massAt
    exact sum_congr rfl fun z _ => by rw [hp _ (Function.update_self _ _ _)]
  have hw (u : Vec b d c q) :
      ∑ a ∈ univ.erase (0 : Letter d), W.weight J (update f i a) * massAt u (update f i a) =
        ((ρ i)^2 * W.weight J (update f i 0)) *
          ∑ a ∈ univ.erase (0 : Letter d), massAt u (update f i a) := by
    rw [mul_sum]
    exact sum_congr rfl fun a ha => by rw [weight_step hg hi f a (mem_erase.mp ha).1]
  rw [← sum_erase_add _ _ (mem_univ (0 : Letter d)),
    ← sum_erase_add _ (fun a => W.weight J (update f i a) * massAt v (update f i a))
      (mem_univ (0 : Letter d)), e, hw, hw]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (erase_contraction hp f)
    (mul_nonneg (sq_nonneg _) (weight_nonneg _ _ _))) _

private theorem projected_slice (hg : W.grouped J ρ B) (hi : i ∈ J) (f : Labels b d)
    (v : Vec b d c q) :
    (∑ a : Letter d, if update f i a i = 0 then (0 : ℝ) else
      W.weight J (update f i a) * massAt v (update f i a)) ≤
    ((ρ i)^2 * W.weight J (update f i 0)) * ∑ a : Letter d, massAt v (update f i a) := by
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rw [Function.update_self]
  split
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (weight_nonneg _ _ _)) (massAt_nonneg _ _)
  · next h => rw [weight_step hg hi f a h]

public theorem loss_projected (h0 : W.coeff 0 = 1) (hd : 0 < d)
    (hB : 0 ≤ B) (ht : 0 ≤ τ) (hg : W.grouped J ρ B) (hi : i ∈ J)
    (hc : (P.kept.card : ℝ) ≤ τ * (P.k+1 : ℝ))
    (he : P.encoded i v) (hv : ∀ f, massAt v f = 1) :
    W.loss J i (P.retain i v) ≤ (2 * B * τ) * (1+B)^J.card := by
  have hsc : (ρ i)^2 * (d+1 : ℝ) ≤ 2*B := by
    have hh : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [(hg i hi).1, mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg (ρ i))]
  apply le_trans _ (mul_le_mul_of_nonneg_left (grouped_mass h0 hB hg) (by positivity))
  rw [mul_sum]
  apply sum_le_by_letter i
  intro f
  refine (projected_slice hg hi f _).trans ?_
  have h := Port.retention he f hc
  simp only [hv, sum_const, card_univ, Letter, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_one] at h
  calc
    _ ≤ ((ρ i)^2 * W.weight J (update f i 0)) * (τ * (d+1 : ℝ)) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg _) (weight_nonneg _ _ _))
    _ = ((ρ i)^2 * (d+1 : ℝ)) * τ * W.weight J (update f i 0) := by ring
    _ ≤ 2 * B * τ * W.weight J (update f i 0) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsc ht) (weight_nonneg _ _ _)
    _ ≤ _ := single_le_sum (f := fun a : Letter d => 2 * B * τ * W.weight J (update f i a))
      (fun _ _ => mul_nonneg (by positivity) (weight_nonneg _ _ _)) (mem_univ 0)

end
end TruthMines.Results.DistributedReadoutBarrier
