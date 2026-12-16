module

public import TruthMines.AdderRenyi.Score

/-!
# Changing from retained sums to marked agreements
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderRenyi

open Finset Function Real
open scoped Classical

open Sandglass

private def agree (x y d : Bool) : Bool := d && (x == y)

private theorem local_mass (v : Tilt) (x y m : Bool) :
    v.ratio (symbol x y) *
      (∑ d, if agree x y d = m then v.retain.w d else 0) =
      v.mark.w m * (if m then test (symbol y y) x else 1) := by
  have := v.pos
  cases x <;> cases y <;> cases m <;>
    norm_num [Tilt.ratio, Tilt.sumLaw, fairSum, Tilt.retain, Tilt.mark, agree, test,
      symbol] <;> field_simp <;> ring

variable {I : Type} [Fintype I] [DecidableEq I]

private def marks (x y d : I → Bool) : I → Bool := fun i ↦ agree (x i) (y i) (d i)

private theorem same_test (x y d z : Bool) :
    (if d then test (symbol x y) z else 1) =
      if agree x y d then test (symbol y y) z else 1 := by
  cases x <;> cases y <;> cases d <;> norm_num [agree, test, symbol]

private theorem same_tests (p : Law (I → Bool)) (ε : ℝ) (x y d : I → Bool) :
    score p ε univ (output x y) d = score p ε univ (output y y) (marks x y d) := by
  have he : checkBits univ (output x y) d = checkBits univ (output y y) (marks x y d) := by
    funext z
    apply prod_congr rfl
    intro i _
    exact same_test ..
  rw [score, he, score]

private theorem marked_mass (v : Tilt) (x y m : I → Bool) :
    (∏ i, v.ratio (output x y i)) *
      (∑ d, if marks x y d = m then (iid I v.retain).w d else 0) =
    (iid I v.mark).w m * checkBits univ (output y y) m x := by
  have h := prod_congr (s₁ := univ) rfl fun i _ ↦ local_mass v (x i) (y i) (m i)
  simp only [prod_mul_distrib, Fintype.prod_sum] at h
  refine Eq.trans ?_ h
  congr 1
  apply sum_congr rfl
  intro d _
  rw [prod_ite_zero]
  simp only [marks, funext_iff, mem_univ, forall_const, iid]

/-- At fixed inputs, after multiplying by the density ratio, one can average
over marks with a new product law and a test factor depending on both inputs. -/
theorem change_mask (v : Tilt) (p : Law (I → Bool)) (ε : ℝ) (x y : I → Bool) :
    (∏ i, v.ratio (output x y i)) *
      (iid I v.retain).mean (fun d ↦ (score p ε univ (output x y) d)⁻¹) =
    (iid I v.mark).mean (fun m ↦ checkBits univ (output y y) m x *
      (score p ε univ (output y y) m)⁻¹) := by
  let f m := (score p ε univ (output y y) m)⁻¹
  have he (d) : (score p ε univ (output x y) d)⁻¹ =
      ∑ m, if marks x y d = m then f m else 0 := by
    rw [same_tests]
    simp [f]
  simp only [Law.mean, he, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [← mul_assoc, ← marked_mass, mul_sum, sum_mul]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, mul_assoc, f]

end TruthMines.AdderRenyi
