module

public import TruthMines.Results.MycielskiHaemers.Series
public import TruthMines.Core.Combinatorics.FractionalHaemers.FieldExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The lower bound. Neither infimum has to be attained. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers

open TruthMines.Core.Combinatorics.FractionalHaemers TruthMines.Core.Combinatorics Filter

variable {V A B D N : Type} [Fintype V] [Nonempty V]
  [Fintype A] [Fintype B] [DecidableEq A] [Fintype D] [Fintype N] [DecidableEq D]
  {G : SimpleGraph V} {K : Type*} [Field K] {r : ℕ}

private theorem subtract_cost {d n s f : ℕ} (hd : 0 < d) (hs : 0 < s) (hdn : d ≤ n)
    (hfs : f ≤ s) :
    (↑(s*n - f*d) : ℝ) / ↑(s*d) + (f : ℝ) / s = (n : ℝ) / d := by
  rw [Nat.cast_sub (Nat.mul_le_mul hfs hdn), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  field_simp
  ring

theorem lower_finite (R : Rep G K A B) (ha : 0 < Fintype.card A)
    (P : Rep (mycielski G r) K D N) (hd : 0 < Fintype.card D) :
    bound G K + 1 / series r ((Fintype.card B : ℝ) / Fintype.card A) ≤
      (Fintype.card N : ℝ) / Fintype.card D := by
  let c := width (Fintype.card A) (Fintype.card B) r
  have hs : 0 < Fintype.card (Slot c) := width_pos ha
  have hfs : c 0 ≤ Fintype.card (Slot c) := by
    rw [card_slot]
    exact single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ _)
  let f := algebraMap K (AlgebraicClosure K)
  obtain ⟨L⟩ := make_layers (R.map f) r
  obtain ⟨Q⟩ := L.compress (P.map f)
  have cut := bound_le_closure Q (by rw [Fintype.card_prod]; exact Nat.mul_pos hs hd)
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_prod] at cut
  rw [← fraction_first ha R.card_le]
  exact (add_le_add_left cut _).trans_eq (subtract_cost hd hs P.card_le hfs)

/-- Csonka's proposed expression is a lower bound for all nonempty
finite graphs and all fields. -/
theorem lower (G : SimpleGraph V) (K : Type*) [Field K] (r : ℕ) :
    bound G K + 1 / series r (bound G K) ≤ bound (mycielski G r) K := by
  refine le_csInf (costs_nonempty _ _) ?_
  rintro _ ⟨D, N, _, _, _, hd, ⟨P⟩, rfl⟩
  obtain ⟨u, hu, hc⟩ := bound_approx G K
  have hi := (increment_continuous r (one_le_bound G K)).tendsto.comp hu
  apply le_of_tendsto (tendsto_const_nhds.add hi)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨A, B, _, _, _, ha, ⟨R⟩, h⟩ := hc n
  change bound G K + 1 / series r (u n) ≤ _
  rw [h]
  exact lower_finite R ha P hd

end TruthMines.Results.MycielskiHaemers
