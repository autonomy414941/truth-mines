import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TruthMines.ShapleyNetworkDesignPoS.Defs

/-!
# Harmonic Number Bounds and Rosenthal Potential Preliminaries

Elementary analytic inequalities for `harmonicSum` and basic comparison bounds between
`socialCost`, `rosenthalPotential`, and `optSocialCost` for undirected Shapley network
design games.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyPoSLogLog

open Finset Real TruthMines.ShapleyNetworkDesignPoS
open ShapleyNetworkGame (harmonicSum harmonicSum_succ_sub)

lemma harmonicSum_one : harmonicSum 1 = 1 := by
  simp [harmonicSum]

lemma harmonicSum_nonneg (n : ℕ) : 0 ≤ harmonicSum n := by
  induction n with
  | zero => simp [harmonicSum]
  | succ k ih =>
    rw [harmonicSum]
    positivity

lemma harmonicSum_mono : Monotone harmonicSum := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [harmonicSum]
  have : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
  linarith

lemma one_le_harmonicSum {n : ℕ} (hn : 1 ≤ n) : 1 ≤ harmonicSum n := by
  calc (1 : ℝ) = harmonicSum 1 := harmonicSum_one.symm
    _ ≤ harmonicSum n := harmonicSum_mono hn

lemma harmonicSum_add_le (a b : ℕ) : harmonicSum (a + b) ≤ harmonicSum a + harmonicSum b := by
  induction b with
  | zero => simp [harmonicSum]
  | succ k ih =>
    rw [Nat.add_succ, harmonicSum, harmonicSum]
    have hinv : (1 : ℝ) / ((a + k + 1 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      gcongr
      omega
    linarith

/-- Lower bound `log (n + 1) ≤ H_n`. -/
lemma log_add_one_le_harmonicSum (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ harmonicSum n := by
  induction n with
  | zero => simp [harmonicSum]
  | succ k ih =>
    rw [harmonicSum]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
      have heq : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
        field_simp
        ring
      linarith
    rw [Real.log_div hk2.ne' hk1.ne'] at hlog
    push_cast
    have hrew : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [hrew]
    linarith

/-- Upper bound `H_n ≤ 1 + log n` for `n ≥ 1`. -/
lemma harmonicSum_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    harmonicSum n ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [harmonicSum]
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have ih' := ih hm1
      rw [harmonicSum]
      have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hlog : 1 / ((m : ℝ) + 2) ≤ Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
        have h := Real.log_le_sub_one_of_pos (div_pos h1 h2)
        have hneg : -Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1)) =
            Real.log (((m : ℝ) + 1) / ((m : ℝ) + 2)) := by
          rw [← Real.log_inv, inv_div]
        have heq : 1 - ((m : ℝ) + 1) / ((m : ℝ) + 2) = 1 / ((m : ℝ) + 2) := by
          field_simp
          ring
        linarith
      rw [Real.log_div h2.ne' h1.ne'] at hlog
      push_cast at ih' ⊢
      have hrew : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
      rw [hrew]
      linarith

/-- Harmonic increment bound: `H_{f + δ} - H_f ≤ log (1 + δ / f)` for `f ≥ 1`. -/
lemma harmonicSum_add_sub_le_log {f : ℕ} (hf : 1 ≤ f) (δ : ℕ) :
    harmonicSum (f + δ) - harmonicSum f ≤ Real.log (1 + (δ : ℝ) / (f : ℝ)) := by
  induction δ with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, harmonicSum]
    have hfd : (0 : ℝ) < (f : ℝ) + (d : ℝ) := by positivity
    have hfd1 : (0 : ℝ) < (f : ℝ) + (d : ℝ) + 1 := by positivity
    have hfpos : (0 : ℝ) < (f : ℝ) := by positivity
    have hstep : 1 / ((f : ℝ) + (d : ℝ) + 1) ≤
        Real.log (((f : ℝ) + (d : ℝ) + 1) / ((f : ℝ) + (d : ℝ))) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hfd hfd1)
      have hneg : -Real.log (((f : ℝ) + (d : ℝ) + 1) / ((f : ℝ) + (d : ℝ))) =
          Real.log (((f : ℝ) + (d : ℝ)) / ((f : ℝ) + (d : ℝ) + 1)) := by
        rw [← Real.log_inv, inv_div]
      have heq : 1 - ((f : ℝ) + (d : ℝ)) / ((f : ℝ) + (d : ℝ) + 1) =
          1 / ((f : ℝ) + (d : ℝ) + 1) := by
        field_simp
        ring
      linarith
    have hlog_add :
        Real.log (1 + (d : ℝ) / (f : ℝ)) +
          Real.log (((f : ℝ) + (d : ℝ) + 1) / ((f : ℝ) + (d : ℝ))) =
        Real.log (1 + ((d : ℝ) + 1) / (f : ℝ)) := by
      have hpos1 : (0 : ℝ) < 1 + (d : ℝ) / (f : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((f : ℝ) + (d : ℝ) + 1) / ((f : ℝ) + (d : ℝ)) :=
        div_pos hfd1 hfd
      rw [← Real.log_mul hpos1.ne' hpos2.ne']
      congr 1
      field_simp
      ring
    push_cast at hstep ⊢
    linarith

lemma log_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by linarith)
  linarith

/-- Concavity (Jensen) for `t ↦ log (1 + t)` on `[0, ∞)` averaged over a nonempty `Finset`. -/
lemma avg_log_one_add_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, Real.log (1 + x i)) / (s.card : ℝ) ≤
      Real.log (1 + (∑ i ∈ s, x i) / (s.card : ℝ)) := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  set μ : ℝ := (∑ i ∈ s, x i) / (s.card : ℝ)
  have hμ : 0 ≤ μ := div_nonneg (sum_nonneg hx) hcard.le
  have h1μ : 0 < 1 + μ := by linarith
  have hpt : ∀ i ∈ s, Real.log (1 + x i) - Real.log (1 + μ) ≤ (x i - μ) / (1 + μ) := by
    intro i hi
    have h1x : 0 < 1 + x i := by linarith [hx i hi]
    have h := Real.log_le_sub_one_of_pos (div_pos h1x h1μ)
    rw [Real.log_div h1x.ne' h1μ.ne'] at h
    have heq : (1 + x i) / (1 + μ) - 1 = (x i - μ) / (1 + μ) := by
      field_simp
      ring
    linarith
  have hsum := sum_le_sum hpt
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  have hrhs : ∑ i ∈ s, (x i - μ) / (1 + μ) = ((∑ i ∈ s, x i) - (s.card : ℝ) * μ) * (1 + μ)⁻¹ := by
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [hrhs] at hsum
  have hzero : (∑ i ∈ s, x i) - (s.card : ℝ) * μ = 0 := by
    simp only [μ]
    field_simp
    ring
  rw [hzero, zero_mul] at hsum
  rw [div_le_iff₀ hcard]
  linarith

/-- For any strategy profile `σ`, `socialCost σ ≤ rosenthalPotential σ`. -/
lemma socialCost_le_rosenthalPotential {V Player : Type*} [Fintype V] [DecidableEq V]
    [Fintype Player] [DecidableEq Player]
    (G : ShapleyNetworkGame V Player) (σ : G.Profile) :
    G.socialCost σ ≤ G.rosenthalPotential σ := by
  classical
  unfold ShapleyNetworkGame.socialCost ShapleyNetworkGame.rosenthalPotential
  rw [sum_filter]
  refine sum_le_sum fun e _ ↦ ?_
  split_ifs with h
  · have h1 : (1 : ℝ) ≤ harmonicSum (G.edgeLoad σ e) := one_le_harmonicSum h
    nlinarith [G.cost_nonneg e]
  · exact mul_nonneg (G.cost_nonneg e) (harmonicSum_nonneg _)

/-- For any strategy profile `σ`, `rosenthalPotential σ ≤ H_n * socialCost σ`. -/
lemma rosenthalPotential_le_harmonicSum_mul_socialCost {V Player : Type*} [Fintype V] [DecidableEq V]
    [Fintype Player] [DecidableEq Player]
    (G : ShapleyNetworkGame V Player) (σ : G.Profile) :
    G.rosenthalPotential σ ≤ harmonicSum (Fintype.card Player) * G.socialCost σ := by
  classical
  unfold ShapleyNetworkGame.rosenthalPotential ShapleyNetworkGame.socialCost
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun e _ ↦ ?_
  by_cases h : 0 < G.edgeLoad σ e
  · simp only [h, ↓reduceIte]
    have hle : G.edgeLoad σ e ≤ Fintype.card Player := by
      unfold ShapleyNetworkGame.edgeLoad
      exact (card_le_univ _).trans_eq rfl
    have hH : harmonicSum (G.edgeLoad σ e) ≤ harmonicSum (Fintype.card Player) :=
      harmonicSum_mono hle
    nlinarith [G.cost_nonneg e]
  · have h0 : G.edgeLoad σ e = 0 := Nat.eq_zero_of_not_pos h
    simp [h0, harmonicSum]

end TruthMines.ShapleyPoSLogLog
