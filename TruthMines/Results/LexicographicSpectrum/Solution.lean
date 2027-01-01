module

public import TruthMines.Results.LexicographicSpectrum.Statement
import TruthMines.Core.Combinatorics.GraphSpectrum.Catalyst
import TruthMines.Results.LexicographicSpectrum.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proofs for failure of lexicographic multiplicativity in the graph spectrum

Answers Roberson's question (Fritz, arXiv:1901.01090, Problem 6.10).
-/

noncomputable section

open scoped Classical
open TruthMines.Core.Combinatorics.GraphSpectrum

namespace TruthMines.Results.LexicographicSpectrum

private theorem rate : 409 / 100 < (18 / 4 : ℝ) ^ exponent := by
  apply lt_of_pow_lt_pow_left₀ 16 (Real.rpow_nonneg (by norm_num) _)
  rw [← Real.rpow_mul_natCast (by norm_num), show exponent * (↑(16 : ℕ) : ℝ) =
    (↑(15 : ℕ) : ℝ) by norm_num [exponent], Real.rpow_natCast]
  norm_num

private theorem strict_growth {d s : ℕ} (hd : 512 ^ 16 ≤ d) (hs : 404 * d < 409 * s)
    (B : ℕ) : ¬∀ k : ℕ, ((Graph.clique ((100*s)^k)).prod (base.power k)).Maps
      ((Graph.clique (B*(100+1)^k)).prod ((blown d).power k)) := by
  intro maps
  have dp : 0 < d := lt_of_lt_of_le (by decide) hd
  let a := (100 * (s : ℝ)) * ((18 / 4 : ℝ) ^ exponent)
  let b := 101 * (4 * (d : ℝ))
  have bp : 0 < b := by unfold b; positivity
  have gap : b < a := by
    have e : 404 * (d : ℝ) < 409 * (s : ℝ) := by exact_mod_cast hs
    have sp : 0 < (s : ℝ) := by linarith [show 0 < (d : ℝ) by positivity]
    unfold a b
    linarith [mul_lt_mul_of_pos_left rate sp]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B : ℝ) ((one_lt_div bp).mpr gap)
  rw [div_pow, lt_div_iff₀ (pow_pos bp k)] at hk
  apply hk.not_ge
  have o := obstruction hd (maps k)
  push_cast at o
  simpa only [a, b, mul_pow, mul_assoc, show (100 : ℝ) + 1 = 101 by norm_num] using o

private theorem positive_base {f : Graph → ℝ} (hf : Spectral Graph.Small f) : 0 < f base := by
  have h : (Graph.clique 1).Maps base :=
    ⟨fun _ => (0 : Fin 18), fun a b e =>
      (e.ne (Subsingleton.elim (α := Fin 1) a b)).elim⟩
  have e := hf.mono (Graph.small_clique 1) small_base h
  rw [hf.norm] at e
  exact lt_of_lt_of_le (by norm_num) e

/-- The same explicit 18-vertex graph works for all sufficiently large
blow-ups. The point may depend on the multiplicity. -/
public theorem strict_blowup : Claim.strict_blowup := by
  intro d hd
  have dp : 0 < d := lt_of_lt_of_le (by decide) hd
  have hn : Nonempty (blown d).V := ⟨((0 : Fin 18), (⟨0, dp⟩ : Fin d))⟩
  obtain ⟨f, hf, le⟩ := FiniteGraphs.witness small_base
    (small_lex small_base (Graph.small_clique d)) hn (d-1) 100
    (strict_growth hd (by omega))
  refine ⟨f, hf, le.trans_lt ?_⟩
  rw [hf.norm, mul_comm (f base)]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast (show d-1 < d by omega)) (positive_base hf)

private theorem split_blowup (G : Graph) (a b : ℕ) :
    (lex (lex G (.clique a)) (.clique b)).Maps (lex G (.clique (a*b))) := by
  refine ⟨fun x => (x.1.1, finProdFinEquiv (x.1.2, x.2)), ?_⟩
  rintro x y ((h|⟨e,ne⟩)|⟨e,ne⟩)
  · exact .inl h
  · exact .inr ⟨e, fun h => ne (congrArg Prod.fst (finProdFinEquiv.injective h))⟩
  · exact .inr ⟨congrArg (fun p : G.V × Fin a => p.1) e, fun h =>
      ne (congrArg (fun p : Fin a × Fin b => p.2) (finProdFinEquiv.injective h))⟩

/-- A two-vertex inner clique already suffices. -/
public theorem roberson : Claim.roberson := by
  obtain ⟨f, hf, fail⟩ := strict_blowup (2^144) (by decide)
  by_contra neg
  have step (G : Graph) (h : G.Small) : f G * 2 ≤ f (lex G (.clique 2)) := by
    by_contra! e
    exact neg ⟨f, G, hf, h, by simpa [hf.norm] using e⟩
  have small (d : ℕ) : (blown d).Small := small_lex small_base (Graph.small_clique d)
  have lower (k : ℕ) : f base * 2 ^ k ≤ f (blown (2^k)) := by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, mul_one]
      exact hf.mono small_base (small 1) ⟨fun x => (x,(0 : Fin 1)), fun _ _ e => .inl e⟩
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, pow_succ]
      exact (mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 2)).trans
        ((step _ (small _)).trans (hf.mono (small_lex (small _) (Graph.small_clique 2))
          (small _) (split_blowup base _ _)))
  rw [hf.norm, Nat.cast_pow, Nat.cast_ofNat] at fail
  exact fail.not_ge (lower 144)

end TruthMines.Results.LexicographicSpectrum
