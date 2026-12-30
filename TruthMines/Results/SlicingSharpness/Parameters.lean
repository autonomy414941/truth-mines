module

public import TruthMines.Results.SlicingSharpness.Statement
public import TruthMines.Results.SlicingSharpness.Angular

/-!
# Balancing all radii at the critical transport exponent
-/

@[expose] public section

open TruthMines.Core.Analysis.SlicedTransport

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {q : ℝ} {i j N : ℕ}

def residue (q : ℝ) (i : ℕ) := radius i ^ (-q)
def share (q : ℝ) := 1 - (2:ℝ)^(-q)
def mass (q : ℝ) (i : ℕ) := share q * residue q i

lemma radius_pos' (i : ℕ) : 0 < radius i := by unfold radius; positivity

lemma radius_mono (h : i ≤ j) : radius i ≤ radius j :=
  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

lemma radius_sep (h : i < j) : 2 * radius i ≤ radius j := by
  simpa only [radius,pow_succ'] using radius_mono (show i+1 ≤ j from h)

lemma residue_pos (q : ℝ) (i : ℕ) : 0 < residue q i :=
  Real.rpow_pos_of_pos (radius_pos' _) _

lemma share_pos_of_pos (hq : 0 < q) : 0 < share q := by
  unfold share
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

lemma mass_pos_of_pos (hq : 0 < q) (i : ℕ) : 0 < mass q i :=
  mul_pos (share_pos_of_pos hq) (residue_pos ..)

lemma share_pos (hq : 1 < q) : 0 < share q := share_pos_of_pos (zero_lt_one.trans hq)

lemma mass_pos (hq : 1 < q) (i : ℕ) : 0 < mass q i :=
  mass_pos_of_pos (zero_lt_one.trans hq) i

lemma mass_eq (q : ℝ) (i : ℕ) : mass q i = residue q i - residue q (i+1) := by
  rw [mass,share,residue,residue,radius,radius,pow_succ',Real.mul_rpow (by norm_num)
    (by positivity)]
  ring

lemma mass_sum (q : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, mass q i) + residue q N = 1 := by
  simp only [mass_eq,← neg_sub (residue q (_+1)),Finset.sum_neg_distrib,Finset.sum_range_sub]
  have h0 : residue q 0 = 1 := by simp [residue,radius]
  linarith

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
