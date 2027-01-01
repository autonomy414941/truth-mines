module

public import TruthMines.Results.MycielskiHaemers.Statement
import TruthMines.Results.MycielskiHaemers.Schedule
import TruthMines.Results.MycielskiHaemers.Lower
import Mathlib.Tactic.FieldSimp

/-!
# Proofs for the fractional Haemers bound of a generalized Mycielskian

Proves the matching upper bound and Csonka's conjectured equality.
-/

noncomputable section

open Finset Filter
open scoped Classical

namespace TruthMines.Results.MycielskiHaemers

open TruthMines.Core.Combinatorics.FractionalHaemers TruthMines.Core.Combinatorics

section

variable {V A B : Type} [Nonempty V] [Fintype A] [Fintype B] [DecidableEq A]
  {G : SimpleGraph V} {K : Type*} [Field K]

private theorem allocation_cost {a b s f : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    (↑((s*b + a*f)*b) : ℝ) / ↑(s*a*b) = (b : ℝ) / a + (f : ℝ) / s := by
  push_cast
  field_simp

private theorem upper_finite (R : Rep G K A B) (ha : 0 < Fintype.card A) (r : ℕ) :
    bound (mycielski G r) K ≤ (Fintype.card B : ℝ) / Fintype.card A +
      1 / series r ((Fintype.card B : ℝ) / Fintype.card A) := by
  let a := Fintype.card A
  let b := Fintype.card B
  have hb : 0 < b := ha.trans_le R.card_le
  have hs : 0 < Fintype.card (Slot (width a b r)) := width_pos ha
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨P⟩ := Use.allocate R (mycielski G r) (schedule (a := a) (b := b) v₀) _
    (fun h => schedule_fits v₀ h) (schedule_total a b R.card_le v₀)
  have h := P.bound_le (by rw [Fintype.card_fin]; exact Nat.mul_pos (Nat.mul_pos hs ha) hb)
  rw [Fintype.card_fin, Fintype.card_sigma, sum_const, card_univ, smul_eq_mul] at h
  have count : Fintype.card (Batch a b r) = Fintype.card (Slot (width a b r))*b +
      a * width a b r 0 := by
    simp only [Batch, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [count, allocation_cost ha hb hs, fraction_first ha R.card_le] at h
  exact h

variable [Fintype V]

/-- Csonka's general upper bound. -/
private theorem upper (G : SimpleGraph V) (K : Type*) [Field K] (r : ℕ) :
    bound (mycielski G r) K ≤ bound G K + 1 / series r (bound G K) := by
  obtain ⟨u, hu, hc⟩ := bound_approx G K
  have hi := (increment_continuous r (one_le_bound G K)).tendsto.comp hu
  apply ge_of_tendsto (hu.add hi)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨A, B, _, _, _, ha, ⟨R⟩, h⟩ := hc n
  change _ ≤ u n + 1 / series r (u n)
  rw [h]
  exact upper_finite R ha r

end

/-- Csonka's conjecture for every nonempty finite graph, every field,
and every positive number of layers. Here the number of layers is r+1. -/
public theorem csonka.{u_1} : Claim.csonka.{u_1} := by
  intro V _ _ G K _ r
  have eq := le_antisymm (upper G K r) (lower G K r)
  rwa [series, Fin.sum_univ_eq_sum_range (fun i => (bound G K - 1)^i)] at eq

end TruthMines.Results.MycielskiHaemers
