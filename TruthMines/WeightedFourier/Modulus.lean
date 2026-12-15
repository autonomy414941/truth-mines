module

public import TruthMines.WeightedFourier.Profile

/-!
# The recovery modulus as a supremum of finite prefix bounds
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

open Finset

namespace Profile

variable (W : Profile)

/-- Accumulated contribution of the first N annuli. Here u will be d/(2p). -/
def partialSum (u : ℝ) (N : ℕ) := ∑ i ∈ range N, W.atLevel i ^ (-u)

def score (u D : ℝ) (n : ℕ) :=
  min (1 / W.atLevel n) ((D * W.partialSum u (n+1)) ^ (1+u)⁻¹)

def modulus (u D : ℝ) := ⨆ n, W.score u D n

variable {u D : ℝ}

lemma prefix_pos (u : ℝ) (n : ℕ) : 0 < W.partialSum u (n+1) :=
  sum_pos (fun i _ => Real.rpow_pos_of_pos (W.level_pos i) _)
    ⟨0,mem_range.mpr (by omega)⟩

lemma score_pos (u : ℝ) (hD : 0 < D) (n : ℕ) : 0 < W.score u D n :=
  lt_min (div_pos one_pos (W.level_pos n))
    (Real.rpow_pos_of_pos (mul_pos hD (W.prefix_pos u n)) _)

lemma score_le (u D : ℝ) (n : ℕ) : W.score u D n ≤ 1 :=
  (min_le_left ..).trans (div_le_self zero_le_one (W.level_ge _))

lemma score_le_modulus (u D : ℝ) (n : ℕ) : W.score u D n ≤ W.modulus u D :=
  le_ciSup ⟨1,by rintro _ ⟨i,rfl⟩; exact W.score_le u D i⟩ n

lemma modulus_pos (u : ℝ) (hD : 0 < D) : 0 < W.modulus u D :=
  (W.score_pos u hD 0).trans_le (W.score_le_modulus u D 0)

lemma score_cap (u D : ℝ) (n : ℕ) : W.score u D n * W.atLevel n ≤ 1 :=
  (le_div_iff₀ (W.level_pos n)).mp (min_le_left ..)

lemma score_power (hu : 0 < u) (hD : 0 < D) (n : ℕ) :
    W.score u D n ^ (1+u) ≤ D * W.partialSum u (n+1) :=
  (Real.rpow_le_rpow (W.score_pos u hD n).le (min_le_right ..)
    (by positivity : 0 ≤ 1+u)).trans_eq (Real.rpow_inv_rpow
      (mul_pos hD (W.prefix_pos u n)).le (by positivity))

lemma prefix_cap (hu : 0 < u) (hD : 0 < D) (n : ℕ)
    (h : W.modulus u D * W.atLevel n < 1) :
    D * W.partialSum u (n+1) ≤ W.modulus u D ^ (1+u) := by
  have he := W.score_le_modulus u D n
  unfold score at he
  have hw := (lt_div_iff₀ (W.level_pos n)).mpr h
  have hh := (min_le_iff.mp he).resolve_left hw.not_ge
  have hc := Real.rpow_le_rpow (Real.rpow_nonneg
    (mul_pos hD (W.prefix_pos u n)).le _) hh (by positivity : 0 ≤ 1+u)
  rwa [Real.rpow_inv_rpow (mul_pos hD (W.prefix_pos u n)).le (by positivity)] at hc

end Profile

end TruthMines.WeightedFourier
