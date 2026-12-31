module

public import TruthMines.Results.MixedSlicing.Distance

/-!
# Summing the two angular charges at the critical powers
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable {f g h : ℝ → ℂ} {F G : 𝓢(Space d,ℂ)} {C D : ℝ}
variable {μ ν : Measure (Space d)}
variable [NeZero d] {u v : Orth d → ℝ} {M N H : ℝ}
variable {β : ℝ} {i j J : ℕ}

def linearCharge (μ ν : Measure (Space d)) (D β r : ℝ) (i : ℕ) :=
  (scale (i+1)^(β*(r-1)))⁻¹ * ∫ g, upperPart μ ν D β i g ∂orthHaar d

def squareCharge (μ ν : Measure (Space d)) (D β r : ℝ) (i : ℕ) :=
  √(scale (i+1)^(β*(2-r)) * ∫ g, lowerPart μ ν D β i g ^ 2 ∂orthHaar d)

omit [NeZero d] in
lemma distribute {ρ : Measure (Orth d)} {f : Orth d → ℝ} {Y : ℕ → Orth d → ℝ}
    (hi : Integrable f ρ) (ht : (∫ g, f g ∂ρ) ≤ 1) (hB : 0 ≤ B)
    (hj : ∀ i, Integrable (Y i) ρ) (h : ∀ g, (∑ i ∈ range (J+1), Y i g) ≤ B*f g) :
    (∑ i ∈ range (J+1), ∫ g, Y i g ∂ρ) ≤ B := by
  rw [← integral_finsetSum _ (fun i _ => hj i)]
  refine (integral_mono (integrable_finsetSum _ (fun i _ => hj i)) (hi.const_mul B) h).trans ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right hB ht

variable (hμ : First μ) (hν : First ν) (hD : 0 < D) (hβ : 0 < β) (hr : 1 < r)
  (hm : mixed μ ν r ≤ D)
include hμ hν hD hβ hr hm

lemma linear_sum (J : ℕ) :
    (∑ i ∈ range (J+1), linearCharge μ ν D β r i) ≤ D * TruthMines.Core.Analysis.GeometricBand.total (β*(r-1)) := by
  obtain ⟨hi,ht⟩ := normalized hμ hν (by linarith : 0 < r) hD hm
  have ha := TruthMines.Core.Analysis.GeometricBand.total_pos (mul_pos hβ (sub_pos.mpr hr))
  unfold linearCharge
  simp_rw [← integral_const_mul]
  refine distribute hi ht (mul_nonneg hD.le ha.le)
    (fun i => (pieces hμ hν D β i).large.const_mul _) (fun g => ?_)
  exact (large_sum hD (disc_nn hμ hν g) hβ hr J).trans_eq (by ring)

lemma square_sum (hs : r < 2) (J : ℕ) :
    (∑ i ∈ range (J+1), squareCharge μ ν D β r i ^ 2) ≤ D^2 * TruthMines.Core.Analysis.GeometricBand.total (β*(2-r)) := by
  obtain ⟨hi,ht⟩ := normalized hμ hν (by linarith : 0 < r) hD hm
  have ha := TruthMines.Core.Analysis.GeometricBand.total_pos (mul_pos hβ (sub_pos.mpr hs))
  have he (i : ℕ) : squareCharge μ ν D β r i ^ 2 =
      ∫ g, scale (i+1)^(β*(2-r)) * (lowerPart μ ν D β i g)^2 ∂orthHaar d := by
    rw [squareCharge,integral_const_mul]
    exact Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg (scale_pos _).le _)
      (integral_nonneg (fun _ => sq_nonneg _)))
  simp_rw [he]
  refine distribute hi ht (mul_nonneg (sq_nonneg _) ha.le)
    (fun i => (pieces hμ hν D β i).small.const_mul _) (fun g => ?_)
  exact (small_sum hD (disc_nn hμ hν g) hβ hs J).trans_eq (by ring)

end TruthMines.MixedSlicing
