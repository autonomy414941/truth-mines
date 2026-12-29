module

public import TruthMines.Results.ZetaMultiplicity.Grid
public import TruthMines.Results.ZetaMultiplicity.MeanSquare
import Mathlib.Tactic.Linarith

/-! # The sum of squares of the weighted counts in the cells

At the same resolution as the sampling grid, a cell with many zeros
forces an above-average value of a Dirichlet polynomial. This controls
concentration of both individual multiplicities and clusters of zeros.
-/

@[expose] public noncomputable section

open Finset Real Filter
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {N : ℕ} {T : ℝ}

private lemma Resolution.log_le (h : Resolution N T) {t : ℝ} (ht : |t| ≤ T) :
    1 + log (|t| + 3) ≤ 130 * (N : ℝ) := by
  have ht' := h.three
  have he := log_le_log (show 0 < |t| + 3 by positivity)
    (show |t| + 3 ≤ 2 * T by linarith)
  rw [log_mul (by norm_num) (by linarith)] at he
  have hu := h.hi
  unfold mesh at hu
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast h.pos
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private lemma poly_mean (h : Resolution N T) {b : ℕ → ℝ} {C : ℝ}
    (hb : ∑ m ∈ cutoff N, b m ^ 2 ≤ C * (N : ℝ)^4) :
    ∑ k ∈ range (span N T), ‖poly (cutoff N) b (grid N T k)‖ ^ 2 ≤
      11 * T * mesh N * (C * (N:ℝ)^4) := by
  have ht := h.three
  have hp := mesh_pos h.pos
  have hc : exp (64 * N) ≤ T := (le_log_iff_exp_le (by linarith)).mp h.lo
  refine (mean_square b h.pos T _).trans (mul_le_mul ?_ hb (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity))
  linarith [h.span_le, mul_le_mul_of_nonneg_left hc hp.le]

private lemma square_scale {a b d n : ℝ} (ha : 0 ≤ a)
    (h : a * (n^2 / 4) ≤ d * n^2 + b) :
    a ^ 2 * n^4 ≤ 32 * d^2 * n^4 + 32 * b ^ 2 := by
  have he := pow_le_pow_left₀ (mul_nonneg ha (by positivity)) h 2
  nlinarith only [he, sq_nonneg (d*n^2 - b)]

private lemma pointwise_to_mean (h : Resolution N T) {b f : ℕ → ℝ} {C D : ℝ}
    (hb : ∑ m ∈ cutoff N, b m ^ 2 ≤ C * (N : ℝ)^4)
    (hf : ∀ k ∈ range (span N T), 0 ≤ f k ∧
      f k * ((N:ℝ)^2 / 4) ≤ D * (N:ℝ)^2 + ‖poly (cutoff N) b (grid N T k)‖) :
    ∑ k ∈ range (span N T), f k ^ 2 ≤ (96 * D^2 + 352 * C) * T * mesh N := by
  have hp : (0:ℝ) < N := by exact_mod_cast h.pos
  apply le_of_mul_le_mul_right _ (pow_pos hp 4)
  rw [sum_mul]
  have hs := sum_le_sum fun k hk => square_scale (hf k hk).1 (hf k hk).2
  apply hs.trans
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  have he := poly_mean h hb
  linarith only [he, mul_le_mul_of_nonneg_right h.span_le
    (by positivity : 0 ≤ D^2 * (N:ℝ)^4)]

variable (K : Type) [Field K] [NumberField K]

/-- Multiplicity in one grid cell. -/
def cellMass (N : ℕ) (T : ℝ) (S : Finset ℂ) (k : ℕ) : ℝ :=
  ∑ z ∈ S with cell N T z.im = k, (multiplicity K z : ℝ)

theorem cellMass_nonneg (S : Finset ℂ) (k : ℕ) :
    0 ≤ cellMass K N T S k :=
  sum_nonneg fun z _ => by exact_mod_cast multiplicity_nonneg K z

/-- A bound for the second moment in cells of length comparable to the
mean spacing. A set of zeros may be arbitrarily thinned before counting. -/
theorem cell_square (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1 / 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ T : ℝ, Resolution N T →
      ∀ S : Finset ℂ, (∀ z ∈ S, 3 < |z.im| ∧ |z.im| ≤ T ∧ multiplicity K z ≠ 0) →
      ∑ k ∈ range (span N T), cellMass K N T S k ^ 2 ≤ B * (T * log T) := by
  obtain ⟨C, hC, hcount⟩ := local_jet K line
  obtain ⟨A, hA, hs⟩ := sum_coeff_sq K
  let D := 130 * C + mass K (9 / 8)
  have hm := mass_nonneg K (show (1:ℝ) < 9/8 by norm_num)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨1 + (96 * D^2 + 352 * A), by positivity, ?_⟩
  filter_upwards [hs] with N hN
  intro T h S hS
  have ht := h.three
  have hp : (1 : ℝ) ≤ N := by exact_mod_cast h.pos
  apply le_trans (b := (96 * D^2 + 352 * A) * T * mesh N)
  · apply pointwise_to_mean h hN
    intro k hk
    refine ⟨cellMass_nonneg K S k, ?_⟩
    let U := S.filter fun z => cell N T z.im = k
    change (∑ z ∈ U, (multiplicity K z : ℝ)) * _ ≤ _
    by_cases hu : U.Nonempty
    · obtain ⟨z, hz⟩ := hu
      obtain ⟨hzs, he⟩ := mem_filter.mp hz
      have hw : 2 ≤ |grid N T k| := he ▸ h.away (hS z hzs).2.1 (hS z hzs).1
      have h₁ := hcount N h.pos (linePoint (grid N T k)) (linePoint_re _) (by simpa) U (by
        intro w hwu
        obtain ⟨hws, hew⟩ := mem_filter.mp hwu
        rw [linePoint_im, ← hew]
        exact ⟨(hS w hws).2.2, (h.near (hS w hws).2.1).1⟩)
      rw [linePoint_im] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (h.log_le (h.grid_le hk))
        (show 0 ≤ C * N by positivity)
      have h₃ := truncate K N (grid N T k)
      unfold D
      linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_left
        (show (N:ℝ) ≤ (N:ℝ)^2 by nlinarith) hm]
    · rw [not_nonempty_iff_eq_empty.mp hu, sum_empty, zero_mul]
      positivity
  rw [mul_assoc]
  exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h.lo (by linarith))
    (mul_nonneg (by linarith) (mesh_pos h.pos).le) (by positivity)

end TruthMines.ZetaMultiplicity
