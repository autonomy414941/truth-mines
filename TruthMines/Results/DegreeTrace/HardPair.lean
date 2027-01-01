module

public import TruthMines.Results.DegreeTrace.Parameters

/-!
# Two graphs with different degree vectors and close trace laws
-/

@[expose] public section

namespace TruthMines.Results.DegreeTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

lemma hard_pair (p : Parameter) (hs : 100 ≤ s) (hl : 1 ≤ l)
    (ht : log (n:ℝ) ≤ l) (hn : 200 * factor p * s^9 * l^5 ≤ n) :
    ∃ G F : Graph n, target G ≠ target F ∧
      Close (observation p G) (observation p F) (2*exp (-(s:ℝ)/6)) := by
  let k := width s l
  let B := baseline p s l
  have hs' : 1 ≤ s := by omega
  have hk : 1 < k := width_pos hs' hl
  have hB : 0 < B := lt_of_lt_of_le (by omega : 0 < k) (baseline_ge p hs' hl)
  have he : k*(B+k) ≤ n := (vertex_budget p hs' hl).trans hn
  have hu : k ≤ n := (Nat.le_mul_of_pos_right _ (by omega : 0 < B+k)).trans he
  have hh : log (k:ℝ) ≤ l := (log_le_log (by positivity) (Nat.cast_le.mpr hu)).trans ht
  obtain ⟨S,T,hS,hT,hne,hm⟩ := moment_collision hk (enough_patterns hs' hl rfl hh)
  refine pad_pair p ((components_bound hS B).trans he) (hm.vertices hs' B)
    (components_differ hB hne) ?_
  intro f hf
  have hc := indistinguishable (chunk_smooth p hs' hl) hS hT
    (le_refl (s*chunk p s l)) (width_ge hs' hl) hm hf
  have hcard := card_le_card hS
  rw [card_range] at hcard
  exact hc.trans (mul_le_mul_of_nonneg_left (envelope_small hs' hl hcard) (by norm_num))

lemma fixed_size (p : Parameter) (hs : 100 ≤ s) (hl : 1 ≤ l)
    (ht : log (n:ℝ) ≤ l) (hn : 200 * factor p * s^9 * l^5 ≤ n) :
    ∃ G F : Graph n, target G ≠ target F ∧
      ∀ t : ℕ, (t:ℝ) ≤ exp ((s:ℝ)/12) → ∀ D : Estimator,
        1/3 < risk p G t D ∨ 1/3 < risk p F t D := by
  obtain ⟨G,F,hne,hc⟩ := hard_pair p hs hl ht hn
  exact ⟨G,F,hne,fun _ hu => risk_lower hne hc (tiny hs hu)⟩

end

end TruthMines.Results.DegreeTrace
