module

public import TruthMines.Results.Zolotarev.Stencil
public import TruthMines.Results.Zolotarev.Upper

/-!
# The extremal coordinate polynomial on a diagonal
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

namespace Examples

open TruthMines.Core.Analysis.FourierTransport.Sharp TruthMines.Core.Probability.ProbabilityMixtures

variable {d n p : ℕ}

lemma diff_real (f : ℝ → ℝ) (p k : ℕ) :
    diff (fun j => f j) p k = (fwdDiff (1:ℝ))^[p] f k := by
  induction p generalizing k with
  | zero => rfl
  | succ p ih =>
    rw [diff,ih,ih,Function.iterate_succ_apply',fwdDiff,Nat.cast_succ]

lemma diff_mul (c : ℝ) (f : ℕ → ℝ) (p k : ℕ) :
    diff (fun j => c * f j) p k = c * diff f p k := by
  induction p generalizing k with
  | zero => rfl
  | succ p ih => rw [diff,ih,ih,← mul_sub]; rfl

def ones (d : ℕ) : Space d := WithLp.toLp 2 fun _ => 1

@[simp] lemma ones_norm (d : ℕ) : ‖ones d‖ = √d := by
  simp [EuclideanSpace.norm_eq,ones]

lemma row_symm (x : Space d) (p : ℕ) : Symmetric (row p x) := by
  intro v σ
  rw [row_apply,row_apply]
  exact Equiv.prod_comp σ (fun j => ⟪x,v j⟫)

def probe (d p : ℕ) : Space d → ℝ :=
  (p.factorial:ℝ)⁻¹ • diagonal (row p (ones d))

lemma probe_derivative (x : Space d) (p : ℕ) :
    iteratedFDeriv ℝ p (probe d p) x = row p (ones d) := by
  rw [probe,iteratedFDeriv_const_smul_apply ((diagonal_smooth _).of_le (by simp)).contDiffAt,
    diagonal_derivative (row_symm _ _),inv_smul_smul₀ (by positivity)]

lemma probe_coordinate (d p : ℕ) : Coordinate (probe d p) p := by
  refine ⟨(diagonal_smooth (row p (ones d))).const_smul (p.factorial:ℝ)⁻¹,fun x a => ?_⟩
  rw [probe_derivative,row_apply]
  simp [axis,EuclideanSpace.inner_single_right,ones]

lemma probe_diff (v : Space d) (p : ℕ) :
    diff (fun j => probe d p ((j:ℝ) • v)) p 0 = ⟪ones d,v⟫^p := by
  have he (j : ℕ) : probe d p ((j:ℝ) • v) =
      ((p.factorial:ℝ)⁻¹ * ⟪ones d,v⟫^p) * (j:ℝ)^p := by
    simp [probe,diagonal,row_apply,real_inner_smul_right,mul_pow]
    ring
  simp_rw [he]
  rw [diff_mul,diff_real (fun x : ℝ => x^p),fwdDiff_iter_eq_factorial]
  change _ * (p.factorial:ℝ) = _
  field_simp

end Examples

end TruthMines.Zolotarev
