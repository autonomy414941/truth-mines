module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistClusters.Cover

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re)

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Counting the two ways a cluster can be detected near its left edge -/

open Metric

variable {ι : Type*} {S : Finset ι} {g : ι → ℂ → ℂ} {t L M κ D r σ : ℝ}

def cost (M κ L σ r : ℝ) := M^2 * Real.exp (-2*κ*(σ-1/2+r)*L)

theorem Envelope.far (e : Envelope g S t L M κ D)
    (hr : 0 < r) (hr' : r ≤ 1/64) {c : ℝ} (hc : 0 < c) (h : c ≤ r*L)
    (hs : 1/2 ≤ σ) (hz : ∀ i ∈ S, Far (g i) (σ+10*r) t r) :
    (S.card : ℝ) ≤ fee κ c * cost M κ L σ r := by
  refine (e.cover hr hr' hc h (by linarith) hz).trans ?_
  unfold splitCost cost
  apply mul_le_mul_of_nonneg_left _ (fee_pos e.rate hc).le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ e.scale.le
  nlinarith [e.rate]

theorem Envelope.small (e : Envelope g S t L M κ D)
    (hr : 0 < r) (hr' : r ≤ 1/64) (hs : 1/2 ≤ σ) (hs' : σ ≤ 1)
    (hz : ∀ i ∈ S, ‖g i (line (σ+5*r) t)‖ < 1/2) :
    (S.card : ℝ) ≤ 4 * cost M κ L σ r := by
  refine (center_count (e.right (line (σ+5*r) t) (by simp;linarith) (by simp;linarith)
    (by simp)) (fun i hi => ?_)).trans ?_
  · have h := norm_sub_norm_le (1:ℂ) (g i (line (σ+5*r) t))
    rw [norm_one, norm_sub_rev] at h
    linarith [hz i hi]
  rw [line_re, mul_pow,mul_pow,← Real.exp_nat_mul]
  unfold cost
  push_cast
  rw [show (2:ℝ)^2 = 4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ e.scale.le
  nlinarith [e.rate]

theorem Envelope.big (e : Envelope g S t L M κ D)
    (hr : 0 < r) (hr' : r ≤ 1/64) (hs : 1/2 ≤ σ) (hs' : σ ≤ 1)
    {k : ℕ} (hgap : (29*D+κ)*(r*L) ≤ k * Real.log 2)
    (hz : ∀ i ∈ S, ∃ z : ℂ, dist z (line (σ+5*r) t) ≤ 12*r ∧
      Real.exp (k * Real.log 2) / 4 ≤ ‖g i z - 1‖) :
    (S.card : ℝ) ≤ 64 * cost M κ L σ r := by
  let b := -κ*(σ-1/2)*L + D*(29*r)*L
  have hh (z : ℂ) (h : z ∈ sphere (line (σ+5*r) t) (2*(12*r))) :
      size S g z ≤ M * Real.exp b := by
    obtain ⟨h₁,h₂⟩ := coords (mem_sphere.mp h).le
    rw [abs_le] at h₁
    exact e.near hs (by linarith) (by linarith) (by linarith) (by linarith : 0 ≤ 29*r)
      (by linarith)
  refine (disk_count e.diff (by positivity) (by positivity) hh hz).trans ?_
  calc
    _ = 64 * (M^2 * Real.exp (2*(b - k*Real.log 2))) := by
      rw [two_mul (b - _),Real.exp_add (b - k*Real.log 2) _,Real.exp_sub]
      ring
    _ ≤ _ := by
      unfold cost
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      unfold b
      linarith

end TruthMines.Results.TwistClusters
