module

public import TruthMines.FourierTail.Band
public import TruthMines.FourierTail.Admissible

/-!
# A uniform spatial contraction for the Fourier bound
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

open WeightedFourier

variable {a b k σ x : ℝ} {t : ℕ → ℝ}

lemma band_charge (T : Grid t) (hx : 0 < x) (hs : 0 < σ) (N : ℕ) :
    ∑ i ∈ range (N+1), band 1 ((t i*x)^σ) ≤ total ((2:ℝ)^σ - 1) := by
  apply WeakSlicing.Profile.geometric_total zero_lt_one
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hs))
    (fun i => (t i*x)^σ) (fun i => Real.rpow_pos_of_pos (mul_pos (T.pos _) hx) _)
  intro j
  rw [add_sub_cancel,← Real.mul_rpow (by norm_num) (mul_pos (T.pos _) hx).le,← mul_assoc]
  exact Real.rpow_le_rpow (mul_nonneg (mul_nonneg (by norm_num) (T.pos _).le) hx.le)
    (mul_le_mul_of_nonneg_right (T.drop j) hx.le) hs.le

structure Contraction (a k : ℝ) : Prop where
  pos : 0 < k
  small : k ≤ 1/64
  charge : 4 * total ((2:ℝ)^(min a 1) - 1) * k^a ≤ 1

lemma contraction (ha : 0 < a) : ∃ k, Contraction a k := by
  let R := 4 * total ((2:ℝ)^(min a 1) - 1)
  have hr : 0 < R := mul_pos (by norm_num)
    (total_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (lt_min ha zero_lt_one))))
  refine ⟨min (1/64) (R⁻¹ ^ a⁻¹),lt_min (by norm_num) (by positivity),min_le_left ..,?_⟩
  have he := Real.rpow_le_rpow (by positivity : 0 ≤ min (1/64) (R⁻¹ ^ a⁻¹))
    (min_le_right ..) ha.le
  rw [Real.rpow_inv_rpow (by positivity) ha.ne'] at he
  exact (mul_le_mul_of_nonneg_left he hr.le).trans_eq (mul_inv_cancel₀ hr.ne')

lemma Contraction.sum (K : Contraction a k) (M : Budget a b) (ha : 0 < a)
    (T : Grid t) (hx : 0 < x) (N : ℕ) :
    (∑ i ∈ range (N+1), 4 * (M.value (t i)⁻¹ *
      min 1 ((t i * (k*x))^(⌈b⌉₊+1)))) ≤ M.value x := by
  have hs := lt_min ha zero_lt_one
  have hk := K.pos
  have hM := M.pos hx
  have hu := M.pos (mul_pos hk hx)
  have hR := total_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hs))
  calc
    _ ≤ ∑ i ∈ range (N+1), 4 * (M.value (k*x) * band 1 ((t i * (k*x))^(min a 1))) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (M.localize (T.pos i)
        (mul_pos hk hx) hs (min_le_left ..) (min_le_right ..)) (by norm_num)
    _ ≤ 4 * (M.value (k*x) * total ((2:ℝ)^(min a 1) - 1)) := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (band_charge T (mul_pos hk hx) hs N) hu.le) (by norm_num)
    _ ≤ 4 * (M.value x * k^a * total ((2:ℝ)^(min a 1) - 1)) := by
      gcongr
      exact M.shrink hx hk (by linarith [K.small])
    _ = M.value x * (4 * total ((2:ℝ)^(min a 1) - 1) * k^a) := by ring
    _ ≤ _ := mul_le_of_le_one_right hM.le K.charge

end TruthMines.FourierTail
