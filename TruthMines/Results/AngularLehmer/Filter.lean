module

public import TruthMines.Results.AngularLehmer.Crossing

/-!
# The coefficient cost of a nearly constant contraction
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

/-- Multiplication contracts every prefix and the squared constant
coefficient is within `m` of one. -/
structure Flat (B : Series) (m : ℝ) : Prop where
  contraction : Contractive B
  constant : 1 - m ≤ ‖constantCoeff B‖ ^ 2

variable {B D U : Series} {m : ℝ} {n : ℕ}

theorem Flat.mul (h : Flat B m) (g : Flat D m) : Flat (B*D) (2*m) := by
  refine ⟨h.contraction.mul g.contraction,?_⟩
  rw [map_mul,norm_mul,mul_pow]
  have hb : ‖constantCoeff B‖^2 ≤ 1 := by
    have hu := h.contraction.coeff_le 0
    rw [coeff_zero_eq_constantCoeff] at hu
    exact pow_le_one₀ (norm_nonneg _) hu
  have hd : ‖constantCoeff D‖^2 ≤ 1 := by
    have hu := g.contraction.coeff_le 0
    rw [coeff_zero_eq_constantCoeff] at hu
    exact pow_le_one₀ (norm_nonneg _) hu
  nlinarith only [h.constant,g.constant,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd)]

theorem Flat.tail (h : Flat B m) (n : ℕ) :
    energy n (B - C (constantCoeff B)) ≤ m := by
  have ht := h.contraction.energy_le n
  unfold energy at *
  rw [sum_range_succ'] at ht ⊢
  simp only [map_sub,coeff_zero_eq_constantCoeff,ite_true,sub_self,norm_zero,
    coeff_C,Nat.succ_ne_zero,ite_false,sub_zero] at ht ⊢
  linarith only [ht,h.constant]

theorem Flat.derivative (h : Flat B m) (n : ℕ) : energy n (euler B) ≤ m * (n:ℝ)^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.tail n) (sq_nonneg _))
  unfold energy
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [coeff_euler,norm_mul,Complex.norm_natCast,mul_pow]
  by_cases e : i = 0
  · subst i; simp
  rw [map_sub,coeff_C,ite_eq_right e,sub_zero]
  gcongr
  exact Nat.le_of_lt_succ (mem_range.mp hi)

/-- The input discrepancy strictly before index n. -/
def before (U : Series) (n : ℕ) := PowerSeries.mk fun i => if i < n then coeff i U else 0

theorem before_bound (h : constantCoeff U = 0) (n : ℕ) :
    energy n (before U n) ≤ mass (Icc 1 (n-1)) (sample U) * (n:ℝ)^2 := by
  unfold energy mass
  rw [sum_mul]
  let s := (range (n+1)).filter (fun i => 0 < i ∧ i < n)
  have he : ∑ i ∈ s, ‖coeff i (before U n)‖ ^ 2 = energy n (before U n) := by
    apply sum_subset (filter_subset _ _)
    intro i hi hx
    by_cases hz : 0 < i
    · have h' : ¬ i < n := fun he => hx (mem_filter.mpr ⟨hi,hz,he⟩)
      simp [before,coeff_mk,h']
    · simp [Nat.eq_zero_of_not_pos hz,before,coeff_mk,h]
  refine le_trans (le_of_eq he.symm) ?_
  have sub : s ⊆ Icc 1 (n-1) := by
    intro i hi; obtain ⟨_,u,v⟩ := mem_filter.mp hi; exact mem_Icc.mpr ⟨u,by omega⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (f := fun i => sample U i ^ 2 * (n:ℝ)^2) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro i hi
  obtain ⟨_,u,v⟩ := mem_filter.mp hi
  have hdiv : ‖coeff i U‖ = sample U i * (i:ℝ) := by
    rw [sample,norm_div,Complex.norm_natCast,div_mul_cancel₀ _ (by positivity)]
  rw [before,coeff_mk,ite_eq_left v,hdiv,mul_pow]
  gcongr

theorem leading_term (B U : Series) (n : ℕ) :
    coeff n (B*U) = coeff n U * constantCoeff B +
      coeff n ((B - C (constantCoeff B)) * before U n) := by
  have hz : ZeroBelow n (U - before U n) := by
    intro i hi; simp [before,coeff_mk,hi]
  have ht := hz.nth B
  simp only [sub_mul,map_sub,before,coeff_mk,lt_self_iff_false,ite_false,sub_zero] at ht
  rw [sub_mul,map_sub,coeff_C_mul,before,coeff_mk,ite_eq_right (lt_irrefl n),mul_zero,sub_zero,
    mul_comm B U,mul_comm B]
  exact sub_eq_iff_eq_add.mp ht

end TruthMines.Results.AngularLehmer
