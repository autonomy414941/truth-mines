module

public import TruthMines.Results.IsingGap.Weights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted Fourier multiplier bounds

A pair of spins acts by two toggles on Fourier supports. To control
the product of the local factors we sum the costs of their actions on
a common input. Bounding each operator norm separately would lose the
uniformity in vertex degree. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {J : Bonds V} {W : Weight V}

theorem mass_pair (W : Weight V) (i j : V) (f : Obs V) :
    mass W (spin i * spin j * f) = ∑ S, |coeff f S| * W (S ∆ {i} ∆ {j}) := by
  let t (S : Finset V) := S ∆ {i} ∆ {j}
  have ht : Function.Involutive t := by
    intro S
    unfold t
    rw [symmDiff_right_comm (S ∆ {i}) {j} {i}, symmDiff_symmDiff_cancel_right,
      symmDiff_symmDiff_cancel_right]
  unfold mass
  rw [← Equiv.sum_comp (Function.Involutive.toPerm _ ht)
    (fun S => |coeff (spin i * spin j * f) S| * W S)]
  apply sum_congr rfl
  intro S _
  change |coeff (spin i * spin j * f) (t S)| * W (t S) = _
  rw [mul_assoc, coeff_spin, coeff_spin, show t S ∆ {i} ∆ {j} = S from ht S]

theorem Controlled.pair (h : Controlled J W) (i : V) (f : Obs V) :
    (∑ j, strength J i j * mass W (spin i * spin j * f)) ≤ 1 / 17 * mass W f := by
  simp only [mass_pair]
  simp only [mass, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro S _
  simp only [mul_left_comm (strength J i _) |coeff f S|, ← mul_sum]
  rw [mul_left_comm (1 / 17)]
  exact mul_le_mul_of_nonneg_left (h.toggle S i) (abs_nonneg _)

theorem mass_factor_product (hW : ∀ S, 0 ≤ W S) (F : V → Obs V)
    (hF : ∀ g, (∑ i, mass W (F i * g)) ≤ 1 / 17 * mass W g)
    (s : Finset V) (f : Obs V) :
    mass W (((∏ i ∈ s, (1 + F i)) - 1) * f) ≤ 1 / 16 * mass W f := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    have step {t : Finset V} (ht : t ⊂ s) (g : Obs V) :
        mass W ((∏ i ∈ t, (1 + F i)) * g) ≤ 17 / 16 * mass W g := by
      let P := ∏ i ∈ t, (1 + F i)
      have hh := mass_add hW ((P - 1) * g) g
      rw [sub_mul, one_mul, sub_add_cancel] at hh
      have hu := ih t ht g
      change mass W ((P - 1) * g) ≤ _ at hu
      rw [sub_mul, one_mul] at hu
      change mass W (P * g) ≤ _
      linarith
    have hu (t : Finset V) (ht : t ⊆ s) :
        mass W (((∏ i ∈ t, (1 + F i)) - 1) * f) ≤ 17 / 16 * ∑ i ∈ t, mass W (F i * f) := by
      induction t using Finset.induction_on with
      | empty => simp [mass, coeff]
      | @insert i t hi hit =>
        have htt := (insert_subset_iff.mp ht).2
        have hlt : t ⊂ s := ⟨htt, fun h => hi (h (ht (mem_insert_self ..)))⟩
        rw [prod_insert hi, sum_insert hi]
        let P := ∏ j ∈ t, (1 + F j)
        rw [show ((1 + F i) * P - 1) * f = P * (F i * f) + (P - 1) * f by ring, mul_add]
        exact (mass_add hW _ _).trans (add_le_add (step hlt _) (hit htt))
    refine (hu s Subset.rfl).trans ?_
    have hb := sum_le_sum_of_subset_of_nonneg (f := fun i => mass W (F i * f))
      (subset_univ s) (fun _ _ _ => mass_nonneg hW _)
    linarith [hF f]

end TruthMines.Results.IsingGap
