module

public import TruthMines.GraphCompleteness.Compare
public import TruthMines.GraphCompleteness.Bipartite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Incompleteness of the infinite graph space

A negative answer to Problem 7.2 of de Boer, Buys and Zuiddam,
arXiv:2404.16763. The distance is the supremum of evaluation
differences over the full infinite spectrum. Passing to equivalence
classes at distance zero does not change either metric assertion.
-/

@[expose] public noncomputable section

open TruthMines.GraphSpectrum
open scoped Classical

namespace TruthMines.GraphCompleteness

def gaps (G H : Graph) : Set ℝ :=
  {z | ∃ F, Spectral Graph.Eligible F ∧ |F G - F H| = z}

def distance (G H : Graph) : ℝ := sSup (gaps G H)

variable {G H : Graph} {m n : ℕ}

theorem gap_le (g : G.Eligible) (h : H.Eligible) {F : Graph → ℝ}
    (s : Spectral Graph.Eligible F) : |F G - F H| ≤ distance G H := by
  apply le_csSup _ (show |F G - F H| ∈ gaps G H from ⟨F, s, rfl⟩)
  refine ⟨upper frac G + upper frac H, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have a : f G ≤ upper frac G := (spectrum_maximum.2 G g).2.2 ⟨f,hf,rfl⟩
  have b : f H ≤ upper frac H := (spectrum_maximum.2 H h).2.2 ⟨f,hf,rfl⟩
  exact abs_sub_le_iff.mpr ⟨by linarith [hf.nonneg h], by linarith [hf.nonneg g]⟩

theorem tail_distance {N : ℕ} (a : N ≤ m) (b : N ≤ n) :
    distance (tail m) (tail n) ≤ err N := by
  apply csSup_le (show (gaps (tail m) (tail n)).Nonempty from
    ⟨_, localCost, local_spectral, rfl⟩)
  rintro _ ⟨F, s, rfl⟩
  rcases le_total m n with h | h
  · exact (tail_gap s h).trans (err_anti a)
  · rw [abs_sub_comm]
    exact (tail_gap s h).trans (err_anti b)

/-- A proposed limit of local cost at most two is globally two-colourable.
Every other candidate is eventually excluded by the local evaluation. -/
theorem separated (g : G.Eligible) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N, ∀ n ≥ N, ε ≤ distance (tail n) G := by
  rcases le_or_gt (localCost G) 2 with h | h
  · have u := spectrum_maximum.1
    have low := u.mono g (Graph.small_clique 2).eligible (local_two g h)
    rw [u.norm] at low
    norm_num at low
    refine ⟨1, zero_lt_one, 0, fun n _ => ?_⟩
    have t := (le_abs_self _).trans (gap_le (tail_eligible n) g u)
    rw [global_tail] at t
    linarith
  · let ε := (localCost G - 2) / 2
    have p : 0 < ε := by unfold ε; linarith
    obtain ⟨N, a⟩ := err_small p
    refine ⟨ε, p, N, fun n hn => ?_⟩
    have t := (neg_le_abs _).trans (gap_le (tail_eligible n) g local_spectral)
    unfold ε at *
    linarith [local_tail n, err_anti hn]

/-- **Problem 7.2.** A sequence of countable graphs with clique cover
at most three is Cauchy, yet converges to no eligible graph, including
graphs with uncountably many vertices. -/
theorem spectrum_incomplete :
    ∃ X : ℕ → Graph,
      (∀ n, Countable (X n).V ∧ (X n).Eligible ∧ (X n).Maps (.clique 3)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, distance (X m) (X n) < ε) ∧
      ¬∃ G : Graph, G.Eligible ∧
        ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, distance (X n) G < ε := by
  refine ⟨tail, fun n => ⟨inferInstanceAs (Countable V), tail_eligible n, tags _⟩, ?_, ?_⟩
  · intro ε p
    obtain ⟨N, e⟩ := err_small p
    exact ⟨N, fun _ a _ b => (tail_distance a b).trans_lt e⟩
  · rintro ⟨G, g, conv⟩
    obtain ⟨ε, p, M, far⟩ := separated g
    obtain ⟨N, close⟩ := conv ε p
    exact (close (max M N) (le_max_right _ _)).not_ge (far _ (le_max_left _ _))

end TruthMines.GraphCompleteness
