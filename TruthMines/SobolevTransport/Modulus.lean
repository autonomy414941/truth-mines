module

public import TruthMines.SobolevTransport.Energy

/-!
# A recovery modulus from the squares of the spatial weights
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical
open TruthMines.SlicingSharpness hiding band level
open TruthMines.WeightedFourier

open Finset

/-- Here b is the transport order minus the Fourier order.
The exponent u is the excess Sobolev order relative to the transport order. -/
def weight (W : WeightedFourier.Profile) (b u : ℝ) (i : ℕ) :=
  radius i ^ b * W.atLevel i ^ (-u)

def squares (W : WeightedFourier.Profile) (b u : ℝ) (N : ℕ) :=
  ∑ i ∈ range N, weight W b u i ^ 2

def score (W : WeightedFourier.Profile) (b u D : ℝ) (n : ℕ) :=
  min (1 / W.atLevel n) ((D^2 * squares W b u (n+1)) ^ (2*(1+u))⁻¹)

def modulus (W : WeightedFourier.Profile) (b u D : ℝ) := ⨆ n, score W b u D n

variable {W : WeightedFourier.Profile} {b u D : ℝ} {n i : ℕ}

lemma weight_pos (W : WeightedFourier.Profile) (b u : ℝ) (i : ℕ) :
    0 < weight W b u i :=
  mul_pos (Real.rpow_pos_of_pos (radius_pos' _) _) (Real.rpow_pos_of_pos (W.level_pos i) _)

lemma prefix_ge (W : WeightedFourier.Profile) (b u : ℝ) (n : ℕ) :
    1 ≤ squares W b u (n+1) := by
  have he := single_le_sum (f := fun i => weight W b u i ^ 2) (fun _ _ => sq_nonneg _)
    (mem_range.mpr (by omega : 0 < n+1))
  simpa [squares,weight,radius] using he

lemma prefix_pos (W : WeightedFourier.Profile) (b u : ℝ) (n : ℕ) :
    0 < squares W b u (n+1) := zero_lt_one.trans_le (prefix_ge W b u n)

lemma score_pos (W : WeightedFourier.Profile) (b u : ℝ) (hD : 0 < D) (n : ℕ) :
    0 < score W b u D n :=
  lt_min (div_pos one_pos (W.level_pos n))
    (Real.rpow_pos_of_pos (mul_pos (sq_pos_of_pos hD) (prefix_pos W b u n)) _)

lemma score_le (W : WeightedFourier.Profile) (b u D : ℝ) (n : ℕ) :
    score W b u D n ≤ modulus W b u D :=
  le_ciSup ⟨1,by
    rintro _ ⟨i,rfl⟩
    exact (min_le_left ..).trans (div_le_self zero_le_one (W.level_ge _))⟩ n

lemma modulus_pos (W : WeightedFourier.Profile) (b u : ℝ) (hD : 0 < D) :
    0 < modulus W b u D :=
  (score_pos W b u hD 0).trans_le (score_le W b u D 0)

lemma score_cap (W : WeightedFourier.Profile) (b u D : ℝ) (n : ℕ) :
    score W b u D n * W.atLevel n ≤ 1 :=
  (le_div_iff₀ (W.level_pos n)).mp (min_le_left ..)

lemma score_power (W : WeightedFourier.Profile) (b : ℝ) (hu : 0 < u) (hD : 0 < D) (n : ℕ) :
    score W b u D n ^ (2*(1+u)) ≤ D^2 * squares W b u (n+1) :=
  (Real.rpow_le_rpow (score_pos W b u hD n).le (min_le_right ..)
    (by positivity : 0 ≤ 2*(1+u))).trans_eq (Real.rpow_inv_rpow
      (mul_pos (sq_pos_of_pos hD) (prefix_pos W b u n)).le (by positivity))

end TruthMines.SobolevTransport
