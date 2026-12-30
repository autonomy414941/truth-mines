module

public import TruthMines.Results.Zolotarev.ApertureSum

/-!
# An affine grid of normals with a fixed first coordinate
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Plates

open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {n m : ℕ}

abbrev Labels (n m : ℕ) := Fin n → Fin m

def grid (i : Labels n m) : Space (n+1) :=
  WithLp.toLp 2 <| Fin.cons (α := fun _ => ℝ) 1 fun j => ((i j).val:ℝ) / m

lemma grid_zero (i : Labels n m) : grid i 0 = 1 := by simp [grid]

lemma grid_succ (i : Labels n m) (j : Fin n) : grid i j.succ = ((i j).val:ℝ) / m := by
  simp [grid]

lemma grid_normal (i : Labels n m) : Normal (grid i) := by
  constructor
  · rw [coord,e0,EuclideanSpace.inner_single_left,map_one,one_mul]
    exact grid_zero i
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin (n+1), (1:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      apply pow_le_one₀ (norm_nonneg _)
      cases j using Fin.cases with
      | zero => rw [grid_zero,norm_one]
      | succ j =>
        have he : ((i j).val:ℝ) < m := by exact_mod_cast (i j).isLt
        rw [grid_succ,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ he.le (by positivity)
    _ = _ := by simp

lemma scaled_grid (i : Labels n m) (j : Fin n) :
    ((m:ℝ) • grid i) j.succ = ((i j).val:ℝ) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (i j).isLt
  simp only [PiLp.smul_apply,smul_eq_mul,grid_succ,mul_div_cancel₀ _ hm.ne']

lemma grid_separated (i j : Labels n m) (hne : i ≠ j) :
    1 ≤ dist ((m:ℝ) • grid i) ((m:ℝ) • grid j) := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hne
  rw [dist_eq_norm]
  refine le_trans ?_ (PiLp.norm_apply_le _ l.succ)
  rw [PiLp.sub_apply,scaled_grid,scaled_grid,Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hl with h|h
  · have hh : ((i l).val:ℝ) + 1 ≤ (j l).val := by exact_mod_cast Nat.succ_le_of_lt h
    exact le_trans (by linarith) (neg_le_abs _)
  have hh : ((j l).val:ℝ) + 1 ≤ (i l).val := by exact_mod_cast Nat.succ_le_of_lt h
  exact le_trans (by linarith) (le_abs_self _)

lemma grid_count (n m : ℕ) : Fintype.card (Labels n m) = m^n := by
  simp [Labels]

end Plates

end TruthMines.Zolotarev
