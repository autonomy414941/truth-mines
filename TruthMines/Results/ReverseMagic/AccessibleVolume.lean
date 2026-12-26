module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Weighted Hamming volume of accessible strings

A binary string is a finite subset. The mass above S is the joint
probability of seeing ones at every site of S. The input measure need
not be normalized. In the application it is summed over the Pauli orbit.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ReverseMagic.Volume

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def above (p : Finset ι → ℝ) (S : Finset ι) :=
  ∑ T : Finset ι, if S ⊆ T then p T else 0

theorem gen (p : Finset ι → ℝ) (y : ℝ) :
    ∑ S : Finset ι, y ^ S.card * above p S =
      ∑ T : Finset ι, (1+y)^T.card * p T := by
  simp only [above, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  have eq : (1+y)^T.card = ∑ S ∈ T.powerset, y^S.card := by
    simpa only [prod_const] using prod_one_add (f := fun _ : ι => y) T
  have ff : T.powerset = univ.filter (fun S => S ⊆ T) := by
    ext S
    simp
  rw [eq, ff, sum_mul, sum_filter]
  exact sum_congr rfl fun S _ => by split <;> simp_all

theorem count {p w : Finset ι → ℝ} (hp : ∀ T, 0 ≤ p T)
    {C R y : ℝ} (hC : 0 ≤ C) (hy : 0 < y) (hR : y ≤ R)
    (hw : ∀ S, w S ≤ C * R^S.card * above p S) (m : ℕ) :
    ∑ S : Finset ι with S.card ≤ m, w S ≤
      C * (R/y)^m * ∑ T : Finset ι, (1+y)^T.card * p T := by
  have hr := hy.trans_le hR
  have hratio : 1 ≤ R/y := (one_le_div hy).mpr hR
  have hmass (S : Finset ι) : 0 ≤ above p S := by
    unfold above
    exact sum_nonneg fun T _ => by split <;> simp [hp]
  rw [← gen, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun S : Finset ι => S.card ≤ m) univ) (fun S _ _ => ?_))
  · refine sum_le_sum fun S hS => (hw S).trans ?_
    have h := pow_le_pow_right₀ hratio (mem_filter.mp hS).2
    calc
      _ = C * (R/y)^S.card * (y^S.card * above p S) := by
        rw [div_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hC)
        (mul_nonneg (pow_nonneg hy.le _) (hmass S))
  · exact mul_nonneg (mul_nonneg hC (pow_nonneg (by positivity) _))
      (mul_nonneg (pow_nonneg hy.le _) (hmass S))

theorem count_exp {p w : Finset ι → ℝ} (hp : ∀ T, 0 ≤ p T)
    {C R y : ℝ} (hC : 0 ≤ C) (hy : 0 < y) (hR : y ≤ R)
    (hw : ∀ S, w S ≤ C * R^S.card * above p S) (m : ℕ) :
    ∑ S : Finset ι with S.card ≤ m, w S ≤
      C * (R/y)^m * ∑ T : Finset ι, Real.exp (y*T.card) * p T := by
  apply (count hp hC hy hR hw m).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (pow_nonneg (div_nonneg (hy.le.trans hR) hy.le) _))
  refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_right ?_ (hp T)
  rw [mul_comm y, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity)
    ((add_comm (1:ℝ) y).le.trans (Real.add_one_le_exp y)) _

end TruthMines.Results.ReverseMagic.Volume
