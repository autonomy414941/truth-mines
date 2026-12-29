/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.Optimum

/-!
# The short-overlap transition and the first interior correction

Write h for the length of a word minus the maximum forbidden overlap.
The maximum cardinality divided by q^(k+h) k^k / (k+1)^(k+1)
is uniformly close to 1-q^(-h). Once h is at least four times the
number of base-q digits of k, its deficit has leading term 1/((q-1)k)
for fixed q.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder ShortOverlaps
noncomputable section

/-- Explicit uniform estimates for the true optimum at length k+h.
Here `Nat.log q k` is the integer part of the logarithm to base q. -/
theorem transition {q k : ℕ} (hq : 2 ≤ q) (hk : 1024 ≤ k) (h : ℕ) :
    |relative q k h - (1-(1/(q:ℝ))^h)| ≤ 1024*((Nat.log q k:ℝ)+1)^2/(k:ℝ) ∧
    (4*(Nat.log q k+1) ≤ h →
      |relative q k h - (1-1/(((q:ℝ)-1)*k))| ≤ 5000*((Nat.log q k:ℝ)+1)^3/(k:ℝ)^2) := by
  obtain ⟨l,_,room,hlo,hhi⟩ := lower_index hq hk
  let d := 1/(k:ℝ)
  let t := (1+d)/(q:ℝ)
  have w : Window q k l t d :=
    ⟨hq,hk,room,hlo,hhi,by unfold d; field_simp,by unfold t; field_simp⟩
  have hl : l ≤ Nat.log q k := Nat.le_log_of_pow_le hq (by omega)
  constructor
  · apply (window_bounds w h).trans
    unfold d
    rw [← mul_div_assoc, mul_one]
    gcongr
  intro hh
  have hw : width l ≤ h := by unfold width; omega
  have he := interior_bounds w hw
  unfold d correction at he
  rw [one_div_mul_one_div, div_pow, one_pow, ← mul_div_assoc, mul_one] at he
  exact he.trans (by gcongr)

end

end TruthMines.NonOverlappingCodes.OverlapTransition
