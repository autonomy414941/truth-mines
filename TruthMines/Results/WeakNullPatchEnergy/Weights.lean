module

public import TruthMines.Results.WeakNullPatchEnergy.Frame
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Smooth weights for the physical volume and Gram–Schmidt screen -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {g : Optical} {p : Event} {C H : ℝ} {i j : Plane}

abbrev Entries := ℝ × ℝ × ℝ

def entries (g : Optical) (p : Event) : Entries :=
  (g.γ p ex ex, g.γ p ex ey, g.γ p ey ey)

def rangeOfCuts := closedBall ((1,0,1) : Entries) (1/1000)

lemma entries_mem (h : g.BoundedAt C H p) : entries g p ∈ rangeOfCuts := by
  rw [rangeOfCuts, mem_closedBall, dist_eq_norm, Prod.norm_def, Prod.norm_def]
  simpa [entries] using And.intro h.xx (And.intro h.xy h.yy)

lemma entries_smooth (hr : g.RegularAt p) : ContDiffAt ℝ ∞ (entries g) p :=
  (hr.gamma_smooth ex ex).prodMk ((hr.gamma_smooth ex ey).prodMk (hr.gamma_smooth ey ey))

lemma entries_deriv (hr : g.regular) (hp : p ∈ interior slab)
    (hg : g.BoundedAt C H p) (hc : 1 ≤ C) :
    ‖fderiv ℝ (entries g) p (g.L p)‖ ≤ 8 * C * (1 + g.size p) := by
  have h := hr _ (interior_subset hp)
  have he (i j : Plane) : HasFDerivAt (fun z => g.γ z i j)
      ((fderiv ℝ g.γ p).flip i |>.flip j) p := by
    have hd := (((h.gamma.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const i p)).clm_apply (hasFDerivAt_const j p))
    simpa using hd
  have hf := ((he ex ex).prodMk ((he ex ey).prodMk (he ey ey))).fderiv
  unfold entries
  rw [hf, Prod.norm_def, Prod.norm_def]
  have hx : ex ∈ ({ex,ey} : Set Plane) := by simp
  have hy : ey ∈ ({ex,ey} : Set Plane) := by simp
  exact max_le (gamma_deriv_bound hr hp hg hc hx hx)
    (max_le (gamma_deriv_bound hr hp hg hc hx hy) (gamma_deriv_bound hr hp hg hc hy hy))

lemma entries_pos {z : Entries} (hz : z ∈ rangeOfCuts) :
    0 < z.1 ∧ 0 < z.1 * z.2.2 - z.2.1 ^ 2 := by
  rw [rangeOfCuts, mem_closedBall, dist_eq_norm, Prod.norm_def, Prod.norm_def] at hz
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs, max_le_iff] at hz
  obtain ⟨hx,hm,hy⟩ := hz
  have h1 : 9/10 ≤ z.1 := by linarith [abs_le.mp hx]
  have h2 : 9/10 ≤ z.2.2 := by linarith [abs_le.mp hy]
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at h3
  exact ⟨by linarith, by linarith only [h3,mul_le_mul h1 h2 (by norm_num) (by linarith)]⟩

/-- These are the two weights multiplying Rᵘ(L,∂₁)∂₁ in the real and
imaginary volume densities respectively. -/
def weight₀ (z : Entries) := -4 * (Real.sqrt (z.1 * z.2.2 - z.2.1 ^ 2) / z.1)
def weight₁ (z : Entries) := 4 * (z.2.1 / z.1)

lemma smooth_weight₀ (z : Entries) (hz : z ∈ rangeOfCuts) :
    ContDiffAt ℝ ∞ weight₀ z := by
  have h0 : ContDiffAt ℝ ∞ (fun x : Entries => x.1 * x.2.2 - x.2.1 ^ 2) z := by fun_prop
  exact contDiffAt_const.mul ((h0.sqrt (entries_pos hz).2.ne').div
    contDiffAt_fst (entries_pos hz).1.ne')

lemma smooth_weight₁ (z : Entries) (hz : z ∈ rangeOfCuts) :
    ContDiffAt ℝ ∞ weight₁ z :=
  contDiffAt_const.mul (contDiffAt_snd.fst.div contDiffAt_fst (entries_pos hz).1.ne')

lemma weight_bounds (C : ℝ) (hc : 1 ≤ C)
    {f : Entries → ℝ} (hf : ∀ z ∈ rangeOfCuts, ContDiffAt ℝ ∞ f z) :
    ∃ M : ℝ, 0 < M ∧ ∀ (g : Optical) (p : Event) (H : ℝ), g.regular →
      p ∈ interior slab → g.BoundedAt C H p →
      |f (entries g p)| ≤ M ∧
      |fderiv ℝ (f ∘ entries g) p (g.L p)| ≤ M * (1 + g.size p) := by
  have hs : IsCompact rangeOfCuts := isCompact_closedBall _ _
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuousOn (f := f)
    (fun z hz => (hf z hz).continuousAt.continuousWithinAt)
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn (f := fderiv ℝ f)
    (fun z hz => ((hf z hz).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  have hC := zero_lt_one.trans_le hc
  refine ⟨|A| + |B| * (8*C) + 1, by positivity, ?_⟩
  intro G z HH hr hp hg
  have hm := entries_mem hg
  have h0 := size_nonneg G z
  constructor
  · refine (hA _ hm).trans ?_
    linarith [le_abs_self A, mul_nonneg (abs_nonneg B) (show 0 ≤ 8*C by positivity)]
  rw [fderiv_comp _ ((hf _ hm).differentiableAt (by simp))
    ((entries_smooth (hr _ (interior_subset hp))).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply]
  refine ((fderiv ℝ f (entries G z)).le_opNorm (fderiv ℝ (entries G) z (G.L z))).trans ?_
  calc
    _ ≤ |B| * (8*C*(1 + G.size z)) := mul_le_mul ((hB _ hm).trans (le_abs_self _))
      (entries_deriv hr hp hg hc) (norm_nonneg _) (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg A]) (by positivity)

end TruthMines.Results.WeakNullPatchEnergy
