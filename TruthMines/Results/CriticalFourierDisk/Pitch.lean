module

public import TruthMines.Results.CriticalFourierDisk.Cells

/-!
# Mesh sizes that give every cell the same transport cost
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.SlicingSharpness hiding noise
open TruthMines.WeightedFourier
open Finset

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.FourierCritical

namespace Examples

def pitch (b : ℝ) (N i : ℕ) := (radius i / radius N) ^ b⁻¹

variable {b h p : ℝ} {N i : ℕ}

lemma pitch_pos (b : ℝ) (N i : ℕ) : 0 < pitch b N i :=
  Real.rpow_pos_of_pos (div_pos (radius_pos' _) (radius_pos' _)) _

lemma pitch_le (hb : 0 < b) (hi : i < N) : pitch b N i ≤ 1 :=
  Real.rpow_le_one (div_nonneg (radius_pos' _).le (radius_pos' _).le)
    ((div_le_one (radius_pos' _)).mpr (radius_mono hi.le)) (by positivity)

lemma pitch_pow (hb : 0 < b) (N i : ℕ) : pitch b N i ^ b = radius i / radius N :=
  Real.rpow_inv_rpow (div_nonneg (radius_pos' _).le (radius_pos' _).le) hb.ne'

lemma pitch_double (hb : 0 < b) (hu : b ≤ 1) (N i : ℕ) :
    2 * pitch b N i ≤ pitch b N (i+1) := by
  apply (Real.rpow_le_rpow_iff (by have := pitch_pos b N i; positivity)
    (pitch_pos b N (i+1)).le hb).mp
  rw [Real.mul_rpow (by norm_num) (pitch_pos b N i).le,pitch_pow hb,pitch_pow hb]
  have h2 : (2:ℝ)^b ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right h2 (radius_pos' _).le).trans
    (radius_sep (by omega))) (radius_pos' _).le

lemma mesh_pattern (d N : ℕ) [NeZero d] (hp : 1 < p) (hb : 0 < b) (hu : b ≤ 1) :
    ∃ U : ℕ → Pair d, Pattern U p (pitch b N) N := by
  refine choose_pattern d hp.le (pitch_pos b N) (fun _ hi => pitch_le hb hi) (fun i => ?_)
  rw [mul_left_comm]
  exact mul_le_mul (radius_mono (by omega)) (pitch_double hb hu N i)
    (mul_nonneg (by norm_num) (pitch_pos ..).le) (radius_pos' _).le

lemma pitch_cost (b p : ℝ) (N i : ℕ) :
    mass (p/b) i * pitch b N i ^ p = share (p/b) / radius N ^ (p/b) := by
  have hr := radius_pos' i
  have hs := radius_pos' N
  rw [pitch,← Real.rpow_mul (by positivity),inv_mul_eq_div,Real.div_rpow hr.le hs.le,
    mass,residue,Real.rpow_neg hr.le]
  field_simp

lemma amplitude (d N i : ℕ) (b h : ℝ) {L : ℝ} (hL : 0 < L) :
    mass ((h+loss d)/b) i * (pitch b N i ^ loss d * (L * pitch b N i)^h) =
      share ((h+loss d)/b) / radius N ^ ((h+loss d)/b) * L^h := by
  rw [← pitch_cost b (h+loss d) N i,Real.rpow_add (pitch_pos ..),
    Real.mul_rpow hL.le (pitch_pos ..).le]
  ring

end Examples

end TruthMines.CriticalFourierDisk
