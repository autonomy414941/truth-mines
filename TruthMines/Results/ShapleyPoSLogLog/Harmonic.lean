module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
public import TruthMines.Core.GameTheory.ShapleyNetworkDesign

/-!
# Harmonic Number Bounds and Rosenthal Potential Preliminaries

Elementary analytic inequalities for `harmonicSum` and basic comparison bounds between
`socialCost`, `rosenthalPotential`, and `optSocialCost` for undirected Shapley network
design games.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShapleyPoSLogLog

open Finset Real TruthMines.Core.GameTheory
open ShapleyNetworkGame (harmonicSum harmonicSum_succ_sub harmonicSum_eq_harmonic)

export ShapleyNetworkGame
  (harmonicSum_one harmonicSum_nonneg harmonicSum_mono one_le_harmonicSum harmonicSum_add_le)

/-- Lower bound `log (n + 1) ≤ H_n`. -/
lemma log_add_one_le_harmonicSum (n : ℕ) : Real.log ((n : ℝ) + 1) ≤ harmonicSum n := by
  rw [harmonicSum_eq_harmonic]
  simpa [Nat.cast_add] using log_add_one_le_harmonic n

/-- Upper bound `H_n ≤ 1 + log n` for `n ≥ 1`. -/
lemma harmonicSum_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    harmonicSum n ≤ 1 + Real.log (n : ℝ) := by
  -- `hn` is retained to preserve the public theorem signature on `main`.
  have _ := hn
  rw [harmonicSum_eq_harmonic]
  exact harmonic_le_one_add_log n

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
  have hrhs :
      ∑ i ∈ s, (x i - μ) / (1 + μ) = ((∑ i ∈ s, x i) - (s.card : ℝ) * μ) * (1 + μ)⁻¹ := by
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
    G.socialCost σ ≤ G.rosenthalPotential σ :=
  G.socialCost_le_rosenthalPotential σ

/-- For any strategy profile `σ`, `rosenthalPotential σ ≤ H_n * socialCost σ`. -/
lemma rosenthalPotential_le_harmonicSum_mul_socialCost {V Player : Type*}
    [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
    (G : ShapleyNetworkGame V Player) (σ : G.Profile) :
    G.rosenthalPotential σ ≤ harmonicSum (Fintype.card Player) * G.socialCost σ :=
  G.rosenthalPotential_le_harmonicSum_mul_socialCost σ

end TruthMines.Results.ShapleyPoSLogLog
