module

public import TruthMines.Results.GraphReconstruction.Concentration
public import TruthMines.Results.GraphReconstruction.Fillings
public import TruthMines.Results.GraphReconstruction.Independent

/-!
# Vertex reconstruction below the asymmetry threshold

For every starting graph, independent flips of probability 16384/n give
a reconstructible graph with failure probability at most 2^(-n), even
allowing n further arbitrary edge changes. This is a linear expected
number of flips. The proof uses the ordinary deck throughout.
-/

@[expose] public section

open SimpleGraph Finset
open scoped Classical

noncomputable section

namespace TruthMines.Results.GraphReconstruction

private theorem noise_odds_size {n : ℕ} (hn : 2 ^ 32 ≤ n) :
    2 ≤ n / 16384 ∧ n ≤ (n / 16384) ^ 2 := by
  have hq : 32768 ≤ n / 16384 := by omega
  have := Nat.mul_le_mul_right (n / 16384) hq
  rw [← pow_two] at this
  omega

private theorem code_budget {n : ℕ} (hn : 2 ^ 32 ≤ n) :
    2 ^ (3 * n + 1) * n ^ (11 * n) ≤ (n / 16384) ^ (28 * n) := by
  obtain ⟨hq, hs⟩ := noise_odds_size hn
  calc
    _ ≤ (n / 16384) ^ (3 * n + 1) * ((n / 16384) ^ 2) ^ (11 * n) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hq _) (Nat.pow_le_pow_left hs _)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)

variable {V : Type*} [Fintype V] {w : SimpleGraph V → ℝ} {p : Sym2 V → ℝ}

private theorem area_budget {U W : Finset V} (hn : 2 ^ 32 ≤ Fintype.card V)
    (hw : Wide U W) :
    4 * (Fintype.card V / 16384) *
      (28 * Fintype.card V + (3 * Fintype.card V + 1)) ≤ (rectangleEdges U W).card := by
  let n := Fintype.card V
  have h1 : 28 * n + (3 * n + 1) ≤ 32 * n := by unfold n; omega
  have h2 : 16384 * (n / 16384) ≤ n := by omega
  have h3 : n ^ 2 ≤ 128 * (rectangleEdges U W).card := hw.card_bound
  refine (Nat.mul_le_mul_left _ h1).trans ?_
  nlinarith only [Nat.mul_le_mul_right n h2, h3]

/-- At conditional odds bounded by floor(n/16384), all graphs within n
unordered edge edits are reconstructible outside an event of relative
mass at most 2^(-n). -/
theorem linear_noise_resilience_aux (hn : 2 ^ 32 ≤ Fintype.card V)
    (hw : BoundedOdds w (Fintype.card V / 16384)) :
    (2 : ℝ) ^ Fintype.card V *
      (∑ G with vulnerable G (Fintype.card V), w G) ≤ ∑ G, w G := by
  let n := Fintype.card V
  let Q (i : Finset V × Finset V) (G : SimpleGraph V) :=
    Wide i.1 i.2 ∧ predictableEdit i.1 i.2 G
  refine union_bound hw.1 _ Q ?_ (k := 2 * n) ?_ ?_
  · rintro G ⟨H, hd, hnrec⟩
    obtain ⟨U, W, hwide, hp⟩ := prediction_of_not_reconstructible (by omega) hnrec
    exact ⟨(U, W), hwide, H, hd, hp⟩
  · rw [Fintype.card_prod, Fintype.card_finset, two_mul, pow_add]
  · rintro ⟨U, W⟩
    by_cases h : Wide U W
    · have hq : 1 ≤ n / 16384 := le_trans (by decide) (noise_odds_size hn).1
      have hh := mass_of_small_sections hw hq (rectangleEdges U W)
        (fun _ _ => h.off_diag) (predictableEdit U W) (area_budget hn h)
        (fun Z => (Nat.mul_le_mul_left _ (card_predictableEdit (by omega) U W Z)).trans
          (code_budget hn))
      rw [show Fintype.card V + 2 * n = 3 * Fintype.card V by unfold n; omega]
      simpa only [Q, h, true_and] using hh
    · simpa [Q, h] using (sum_nonneg (s := univ) (fun G _ => hw.1 G))

/-- Independent, possibly nonidentical, edge probabilities. An adversary
may inspect the sample and change up to n unordered pairs anywhere. -/
theorem independent_linear_noise_aux (hn : 2 ^ 32 ≤ Fintype.card V)
    (hp : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      16384 / (Fintype.card V : ℝ) ≤ p e ∧ p e ≤ 1 - 16384 / (Fintype.card V : ℝ)) :
    (2 : ℝ) ^ Fintype.card V *
      (∑ G with vulnerable G (Fintype.card V), independentMass p G) ≤ 1 := by
  let n := Fintype.card V
  have hq : 1 / (((n / 16384 : ℕ) : ℝ) + 1) ≤ 16384 / (n : ℝ) := by
    have hn' : 0 < n := by unfold n; omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (show n ≤ 16384 * (n / 16384 + 1) by omega)
  apply le_trans _ (independentMass_sum p).le
  apply linear_noise_resilience_aux hn
  apply independentMass_odds
  intro e he
  exact ⟨hq.trans (hp e he).1, (hp e he).2.trans (sub_le_sub_left hq _)⟩

/-- Starting with an arbitrary graph H, flip each pair with probability
16384/n. The resulting graph and every graph within n further edits are
reconstructible from their respective unmarked vertex decks, except with
probability at most 2^(-n). -/
theorem linear_random_perturbation_aux (H : SimpleGraph V) (hn : 2 ^ 32 ≤ Fintype.card V) :
    (2 : ℝ) ^ Fintype.card V *
      (∑ G with vulnerable G (Fintype.card V), independentMass
        (fun e => if e ∈ H.edgeSet then 1 - 16384 / (Fintype.card V : ℝ)
          else 16384 / (Fintype.card V : ℝ)) G) ≤ 1 := by
  apply independent_linear_noise_aux hn
  intro e _
  have hn' : (32768 : ℝ) ≤ Fintype.card V :=
    by exact_mod_cast (show 32768 ≤ Fintype.card V by omega)
  have he : 16384 / (Fintype.card V : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  split <;> constructor <;> linarith

end TruthMines.Results.GraphReconstruction
