module

public import TruthMines.Results.AngularFrobenius.Statement

/-! # Polynomial dependence at one finite place -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AngularFrobenius

open Filter Topology Set Polynomial
open scoped ComplexConjugate

variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem ultra_sum {ι : Type*} (s : Finset ι) (f : ι → F) {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i ∈ s, ‖f i‖ ≤ u) : ‖∑ i ∈ s, f i‖ ≤ u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
      (h a (Finset.mem_insert_self ..)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

omit [IsUltrametricDist F] in
theorem integral_mul {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

theorem IntegralCoeffs.mul {f g : F[X]} (hf : IntegralCoeffs f) (hg : IntegralCoeffs g) :
    IntegralCoeffs (f*g) := by
  intro j
  rw [coeff_mul]
  exact ultra_sum _ _ zero_le_one fun _ _ => integral_mul (hf _) (hg _)

theorem IntegralCoeffs.pow {f : F[X]} (hf : IntegralCoeffs f) (i : ℕ) :
    IntegralCoeffs (f^i) := by
  induction i with
  | zero =>
    intro n
    rw [pow_zero, coeff_one]
    split <;> simp
  | succ i ih => simpa only [pow_succ] using ih.mul hf

theorem IntegralCoeffs.eval {f : F[X]} (hf : IntegralCoeffs f) {x : F} (hx : ‖x‖ ≤ 1) :
    ‖f.eval x‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  apply ultra_sum _ _ zero_le_one
  intro i _
  exact integral_mul (hf i) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx)

theorem IntegralCoeffs.shift {f : F[X]} (hf : IntegralCoeffs f) {x : F} (hx : ‖x‖ ≤ 1) :
    IntegralCoeffs (taylor x f) := by
  intro n
  rw [taylor_coeff]
  refine IntegralCoeffs.eval ?_ hx
  intro i
  rw [hasseDeriv_coeff]
  exact integral_mul (IsUltrametricDist.norm_natCast_le_one ..) (hf _)

theorem IntegralCoeffs.rem {f : F[X]} (hf : IntegralCoeffs f) {x : F} {u : ℝ}
    (hx : ‖x‖ ≤ u) (hu : u ≤ 1) (s : ℕ) :
    ‖f.eval x - ∑ j : Fin s, f.coeff j.val * x ^ j.val‖ ≤ u ^ s := by
  have hu0 := (norm_nonneg x).trans hx
  have ht : f.eval x = ∑ i ∈ Finset.range (s + (f.natDegree + 1)), f.coeff i * x ^ i := by
    rw [eval_eq_sum_range]
    refine Finset.sum_subset (Finset.range_mono (Nat.le_add_left ..)) fun i _ hi => ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [ht,Finset.sum_range_add, Fin.sum_univ_eq_sum_range (fun i => f.coeff i * x ^ i),
      add_sub_cancel_left]
  apply ultra_sum _ _ (pow_nonneg hu0 _)
  intro i _
  rw [norm_mul, norm_pow]
  refine (mul_le_of_le_one_left (by positivity) (hf _)).trans ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans
    (pow_le_pow_of_le_one hu0 hu (Nat.le_add_right _ _))

theorem ultra_triang {x y z : F} {u : ℝ} (h : ‖x-y‖ ≤ u) (h' : ‖y-z‖ ≤ u) :
    ‖x-z‖ ≤ u := by
  rw [← sub_add_sub_cancel x y z]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')

theorem ultra_factor {x y a b : F} {u : ℝ} (hx : ‖x‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (ha : ‖x-a‖ ≤ u) (hy : ‖y-b‖ ≤ u) : ‖x*y-a*b‖ ≤ u := by
  apply ultra_triang (y := x*b)
  · rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  · rw [← sub_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha

theorem integral_of_close {x y : F} {u : ℝ} (hy : ‖y‖ ≤ 1) (h : ‖x-y‖ ≤ u)
    (hu : u ≤ 1) : ‖x‖ ≤ 1 := by
  simpa using ultra_triang (h.trans hu) (show ‖y-0‖ ≤ 1 by simpa)

theorem ultra_power {x y : F} {u : ℝ} (hy : ‖y‖ ≤ 1) (h : ‖x-y‖ ≤ u)
    (hu : u ≤ 1) (k : ℕ) : ‖x^k-y^k‖ ≤ u := by
  induction k with
  | zero => simpa using (norm_nonneg _).trans h
  | succ k ih =>
    rw [pow_succ,pow_succ]
    refine ultra_factor ?_ hy ih h
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (integral_of_close hy h hu)

end TruthMines.Results.AngularFrobenius
