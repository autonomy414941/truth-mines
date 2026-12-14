import TruthMines.GraphReconstruction.Resilience

/-!
# Vertex reconstruction after random sets of free overwrites

Let M be the number of unordered nonloop pairs. The hypotheses on k use
the exact probability p that two specified locations both escape sampling.
An original odds bound q can be replaced by any effective Q satisfying
(4Q + 1)p ≥ 4q + 1. In addition to overwriting the sampled pairs arbitrarily,
the adversary can spend the resulting edit budget anywhere in the graph.
-/

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace GraphReconstruction

/-- All eligible unordered edge locations. -/
def slots (V : Type*) [Fintype V] := (⊤ : SimpleGraph V).edgeFinset

variable {V : Type*} [Fintype V] {q Q k : ℕ} {w : SimpleGraph V → ℝ}

theorem slots_card : (slots V).card = (Fintype.card V).choose 2 :=
  card_edgeFinset_top_eq_card_choose_two

theorem slots_lower (hQ : 1 ≤ Q)
    (hsize : 262144 * Q * bits (Fintype.card V) ^ 2 ≤ Fintype.card V) :
    2 ≤ (slots V).card := by
  rw [slots_card]
  have h := (Nat.le_mul_of_pos_right (262144 * Q)
    (Nat.pow_pos (bits_pos _) (n := 2))).trans hsize
  exact le_trans (by decide : 2 ≤ Nat.choose 3 2) (Nat.choose_le_choose 2 (by omega))

private theorem decay_pos (hq : 1 ≤ q) : 0 < decay q := by unfold decay; positivity

private theorem decay_le (q : ℕ) : decay q ≤ 1 := by
  unfold decay
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem absorb {p : ℝ} (hp : p ≤ 1)
    (hs : 4 * (q : ℝ) + 1 ≤ (4 * (Q : ℝ) + 1) * p) (t : ℕ) :
    (1 - (1 - decay q) * p) ^ t ≤ decay Q ^ t := by
  apply pow_le_pow_left₀
  · have h := mul_le_of_le_one_right (sub_nonneg.mpr (decay_le q)) hp
    linarith [decay_nonneg q]
  · unfold decay
    field_simp
    linarith

/-- Uniform independent draws with replacement, independent of the graph.
The adversary sees both samples and can overwrite all the drawn locations. -/
theorem reconstruction_after_draws (hw : BoundedOdds w q) (hq : 1 ≤ q) (hQ : 1 ≤ Q)
    (hsize : 262144 * Q * bits (Fintype.card V) ^ 2 ≤ Fintype.card V)
    (hs : 4 * (q : ℝ) + 1 ≤ (4 * (Q : ℝ) + 1) * (1 - 2 / (slots V).card) ^ k) :
    (2 : ℝ) ^ radius (Fintype.card V) Q *
      (∑ a : (Fin k → slots V) × SimpleGraph V with
        exposed a.2 (drawn a.1) (radius (Fintype.card V) Q), w a.2)
      ≤ (slots V).card ^ k * ∑ G, w G := by
  have he := slots_lower hQ hsize
  have hE : (2 : ℝ) ≤ (slots V).card := by exact_mod_cast he
  have hp : (1 - 2 / ((slots V).card : ℝ)) ^ k ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr (div_le_one_of_le₀ hE (by positivity)))
      (sub_le_self _ (by positivity))
  have hm := masked_resilience (Ω := Fin k → slots V) drawn hw hq hQ hsize
  refine (hm ?_).trans_eq ?_
  · intro x y hxy
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
    exact (live_draws (testEdges_disjoint hxy) (fun i _ => testEdges_card x y i) he k
      (decay_pos hq) (decay_le q)).trans
        (mul_le_mul_of_nonneg_left (absorb hp hs _) (by positivity))
  · simp only [Fintype.sum_prod_type, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]

/-- A uniform subset of k distinct locations, independent of the graph.
The adversary sees both samples and can overwrite the whole subset. -/
theorem reconstruction_after_subset (hw : BoundedOdds w q) (hq : 1 ≤ q) (hQ : 1 ≤ Q)
    (hsize : 262144 * Q * bits (Fintype.card V) ^ 2 ≤ Fintype.card V)
    (hk : k < (slots V).card)
    (hs : 4 * (q : ℝ) + 1 ≤ (4 * (Q : ℝ) + 1) * pairSurvival (slots V).card k) :
    (2 : ℝ) ^ radius (Fintype.card V) Q *
      (∑ a : ↥((slots V).powersetCard k) × SimpleGraph V with
        exposed a.2 a.1.val (radius (Fintype.card V) Q), w a.2)
      ≤ (slots V).card.choose k * ∑ G, w G := by
  have he := slots_lower hQ hsize
  have hE : (2 : ℝ) ≤ (slots V).card := by exact_mod_cast he
  have hp : pairSurvival (slots V).card k ≤ 1 := by
    have hk' : (k : ℝ) + 1 ≤ (slots V).card := by exact_mod_cast hk
    unfold pairSurvival
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith)), one_mul]
    exact mul_le_mul (sub_le_self _ (by positivity))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith) (by positivity)
  have hm := masked_resilience (Ω := ↥((slots V).powersetCard k)) Subtype.val hw hq hQ hsize
  refine (hm ?_).trans_eq ?_
  · intro x y hxy
    rw [Fintype.card_coe, sum_coe_sort ((slots V).powersetCard k)
      (fun S => decay q ^ (live (grid x y) (testEdges x y) S).card)]
    exact (live_subsets (testEdges_disjoint hxy) (fun i _ => testEdges_card x y i) he hk
      (decay_pos hq) (decay_le q)).trans
        (mul_le_mul_of_nonneg_left (absorb hp hs _) (by positivity))
  · simp only [Fintype.sum_prod_type, sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe,
      card_powersetCard]

end GraphReconstruction
