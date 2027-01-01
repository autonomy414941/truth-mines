module

public import TruthMines.Core.Analysis.TransportDual.DyadicWeights
public import TruthMines.Core.Analysis.TransportDual.PowerTailScaling
public import TruthMines.Results.SlicingSharpness.Angular

/-!
# Balancing all radii at the critical transport exponent
-/

@[expose] public section

open TruthMines.Core.Analysis.SlicedTransport
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {q : ℝ} {i j N : ℕ}

def fraction (m : ℕ) := (4*((2*m:ℕ)+1:ℝ))⁻¹

def level (m : ℕ) (q : ℝ) (N : ℕ) :=
  fraction m ^ (m+1) * radius N ^ (1-q)

def spacing (m : ℕ) (q : ℝ) (N i : ℕ) :=
  (level m q N * radius i ^ (q + m)) ^ (1/((m:ℝ)+1))

lemma fraction_pos (m : ℕ) : 0 < fraction m := by unfold fraction; positivity

lemma level_pos (m : ℕ) (q : ℝ) (N : ℕ) : 0 < level m q N :=
  mul_pos (pow_pos (fraction_pos _) _) (Real.rpow_pos_of_pos (radius_pos' _) _)

lemma spacing_pos (m : ℕ) (q : ℝ) (N i : ℕ) : 0 < spacing m q N i :=
  Real.rpow_pos_of_pos (mul_pos (level_pos ..) (Real.rpow_pos_of_pos (radius_pos' _) _)) _

lemma spacing_pow (m : ℕ) (q : ℝ) (N i : ℕ) :
    spacing m q N i ^ (m+1) = level m q N * radius i ^ (q + m) := by
  rw [spacing,← Real.rpow_natCast,← Real.rpow_mul
    (mul_pos (level_pos ..) (Real.rpow_pos_of_pos (radius_pos' _) _)).le,
    Nat.cast_succ,div_mul_cancel₀ _ (by positivity),Real.rpow_one]

lemma spacing_le (m : ℕ) (hq : 1 < q) (hi : i < N) :
    ((2*m:ℕ)+1:ℝ) * spacing m q N i ≤ radius i / 4 := by
  have hr := radius_pos' i
  have ha : spacing m q N i ≤ fraction m * radius i := by
    refine le_of_pow_le_pow_left₀ (n := m+1) (by omega) (mul_pos (fraction_pos _) hr).le ?_
    rw [spacing_pow,level,mul_pow,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos (fraction_pos _) _).le
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr
      (radius_mono hi.le) (by linarith : 1-q ≤ 0)) (by positivity : 0 ≤ radius i ^ (q+m))).trans_eq ?_
    rw [← Real.rpow_add hr,show 1-q+(q+m) = ((m+1:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
  rw [fraction,inv_mul_eq_div] at ha
  have hb := (le_div_iff₀ (by positivity)).mp ha
  linarith

lemma spacing_small (m : ℕ) (hq : 1 < q) (hi : i < N) :
    spacing m q N i ≤ radius i / 4 := by
  have hh := spacing_pos m q N i
  nlinarith [spacing_le m hq hi,Nat.cast_nonneg (α := ℝ) (2*m)]

lemma balance_slice (m : ℕ) (q : ℝ) (N i : ℕ) :
    mass q i * (spacing m q N i * (spacing m q N i / radius i)^m) =
      share q * level m q N := by
  have hr := radius_pos' i
  rw [div_pow,← mul_div_assoc,← pow_succ',spacing_pow,mass,residue,Real.rpow_neg hr.le,
    Real.rpow_add hr q,Real.rpow_natCast]
  field_simp

lemma balance_cost (m : ℕ) (hq : 1 < q) (N i : ℕ) :
    mass q i * spacing m q N i ^ critical m q =
      share q * level m q N ^ mix m q := by
  have hr := radius_pos' i
  have hq' : 0 < q := by linarith
  rw [critical_mix,← Nat.cast_succ,Real.rpow_natCast_mul (spacing_pos ..).le,spacing_pow,
    Real.mul_rpow (level_pos ..).le (by positivity),← Real.rpow_mul hr.le,
    show (q + (m:ℝ)) * mix m q = q by unfold mix; field_simp,
    mass,residue,Real.rpow_neg hr.le]
  field_simp

end TruthMines.SlicingSharpness
