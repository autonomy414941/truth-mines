module

public import TruthMines.Core.NumberTheory.MahlerMeasure.RootFilter
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Harmonic bounds for the matrix of integer dilations
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

/-- The dilation carrying index d to index n, with 0 for absent entries. -/
def ratio (n d : ℕ) : ℕ := if d ∣ n then n / d else 0

def near (R n d : ℕ) : ℝ := if ratio n d ≤ R then (ratio n d : ℝ)⁻¹ else 0
def far (R n d : ℕ) : ℝ := if R < ratio n d then (ratio n d : ℝ)⁻¹ else 0
def level (R : ℕ) := 1 + Real.log R

theorem level_one {R : ℕ} (h : 1 ≤ R) : 1 ≤ level R :=
  le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast h))

theorem near_nonneg (R n d : ℕ) : 0 ≤ near R n d := by unfold near; split <;> positivity
theorem near_far (R n d : ℕ) : near R n d + far R n d = (ratio n d : ℝ)⁻¹ := by
  unfold near far
  rcases le_or_gt (ratio n d) R with h|h
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),add_zero]
  · rw [ite_eq_right (not_le.mpr h),ite_eq_left h,zero_add]

private def Unique (f : ℕ → ℕ) := ∀ i j, 0 < f i → f i = f j → i = j

private theorem factor {n d : ℕ} (h : 0 < ratio n d) : ratio n d * d = n := by
  unfold ratio at *
  by_cases e : d ∣ n
  · rw [ite_eq_left e]; exact Nat.div_mul_cancel e
  · simp [e] at h

private theorem rows (n : ℕ) : Unique (ratio n) := by
  intro i j h e
  have v := factor (show 0 < ratio n j by rwa [← e])
  rw [← e] at v
  exact Nat.eq_of_mul_eq_mul_left h ((factor h).trans v.symm)

private theorem cols (d : ℕ) : Unique (fun n => ratio n d) := by
  intro i j h e
  dsimp only at h e
  have v := factor (show 0 < ratio j d by rwa [← e])
  rw [← e] at v
  exact (factor h).symm.trans v

private theorem first (s : Finset ℕ) (R : ℕ) {f : ℕ → ℕ} (hf : Unique f) :
    (∑ i ∈ s, if f i ≤ R then (f i : ℝ)⁻¹ else 0) ≤ level R := by
  have h : ∑ i ∈ Icc 1 R, (i : ℝ)⁻¹ ≤ level R := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,level] using
      harmonic_le_one_add_log R
  let t := s.filter (fun i => 0 < f i ∧ f i ≤ R)
  have he : (∑ i ∈ s, if f i ≤ R then (f i : ℝ)⁻¹ else 0) = ∑ i ∈ t, (f i : ℝ)⁻¹ := by
    unfold t; rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hz : 0 < f i
    · simp [hz]
    · simp [Nat.eq_zero_of_not_pos hz]
  rw [he,← sum_image (f := fun n : ℕ => (n : ℝ)⁻¹) (g := f)
    (fun i hi j _ e => hf i j (mem_filter.mp hi).2.1 e)]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) h
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact mem_Icc.mpr (mem_filter.mp hi).2

private theorem last (s : Finset ℕ) (R : ℕ) {f : ℕ → ℕ} (hf : Unique f) :
    (∑ i ∈ s, (if R < f i then (f i : ℝ)⁻¹ else (0 : ℝ)) ^ 2) ≤ 2 / ((R : ℝ)+1) := by
  let t := s.filter (fun i => R < f i)
  have he : (∑ i ∈ s, (if R < f i then (f i : ℝ)⁻¹ else (0 : ℝ)) ^ 2) =
      ∑ i ∈ t, ((f i : ℝ)^2)⁻¹ := by simp [t,sum_filter,ite_pow,inv_pow]
  rw [he,← sum_image (f := fun n : ℕ => ((n : ℝ)^2)⁻¹) (g := f)
    (fun i hi j _ e => hf i j (Nat.zero_le R |>.trans_lt (mem_filter.mp hi).2) e)]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    (sum_Ioo_inv_sq_le R (s.sup f + 1))
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact mem_Ioo.mpr ⟨(mem_filter.mp hi).2,Nat.lt_succ_of_le (le_sup (f := f) (mem_filter.mp hi).1)⟩

theorem near_row (s : Finset ℕ) (R n : ℕ) : ∑ d ∈ s, near R n d ≤ level R :=
  first s R (rows n)
theorem near_col (s : Finset ℕ) (R d : ℕ) : ∑ n ∈ s, near R n d ≤ level R :=
  first s R (cols d)
theorem far_row (s : Finset ℕ) (R n : ℕ) :
    ∑ d ∈ s, far R n d ^ 2 ≤ 2 / ((R : ℝ)+1) := last s R (rows n)
theorem far_col (s : Finset ℕ) (R d : ℕ) :
    ∑ n ∈ s, far R n d ^ 2 ≤ 2 / ((R : ℝ)+1) := last s R (cols d)

end TruthMines.Results.AngularLehmer
