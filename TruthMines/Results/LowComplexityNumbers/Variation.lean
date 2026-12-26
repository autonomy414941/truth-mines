module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Tactic.Ring

/-!
# Quadratic control of a polynomial on nearby rational points

We bound both the displacement and the remainder after subtracting
the first-order term at the rational point. This choice makes the
coefficients of the linear form rational.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LowComplexityNumbers

open scoped Classical

open MvPolynomial

variable {I : Type} [Fintype I]

def linearTerm (p : MvPolynomial I ℚ) (x : I → ℝ) (r : I → ℚ) : ℝ :=
  ∑ j, (aeval r (pderiv j p) : ℚ) * (x j - (r j:ℝ))

private def changeAt (p : MvPolynomial I ℚ) (x : I → ℝ) (r : I → ℚ) : ℝ :=
  aeval x p - (aeval r p:ℚ)

private theorem linear_add (p q : MvPolynomial I ℚ) (x : I → ℝ) (r : I → ℚ) :
    linearTerm (p+q) x r = linearTerm p x r + linearTerm q x r := by
  simp only [linearTerm,map_add,Rat.cast_add,add_mul,Finset.sum_add_distrib]

private theorem linear_mul (p : MvPolynomial I ℚ) (x : I → ℝ) (r : I → ℚ) (j : I) :
    linearTerm (p * X j) x r = linearTerm p x r * (r j:ℝ) +
      (aeval r p:ℚ) * (x j - (r j:ℝ)) := by
  simp only [linearTerm,pderiv_mul,pderiv_X,Pi.single_apply,apply_ite (aeval r),map_one,map_zero,
    map_add,map_mul,aeval_X,Rat.cast_add,Rat.cast_mul,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ h
      simp [Ne.symm h]
    · simp

private theorem step_bound {a b u v e M C L : ℝ}
    (hu : |u| ≤ M) (hv : |v| ≤ e) (ha : |a| ≤ C*L) (hb : |b| ≤ C*e) :
    |a*u + b*v| ≤ C*M*L + C*e^2 := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,mul_right_comm C M L,sq,← mul_assoc C e e]
  exact add_le_add (mul_le_mul ha hu (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hb hv (abs_nonneg _) ((abs_nonneg _).trans hb))

private theorem variation (p : MvPolynomial I ℚ) (x : I → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (r : I → ℚ) (e : ℝ), 0 ≤ e → e ≤ 1 →
      (∀ j, |x j - (r j:ℝ)| ≤ e) →
      |changeAt p x r| ≤ B*e ∧ |changeAt p x r - linearTerm p x r| ≤ B*e^2 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨1,one_pos,fun r e he _ _ => ?_⟩
    simp [changeAt,linearTerm,he]
  | add p q hp hq =>
    obtain ⟨A,hA,hp⟩ := hp
    obtain ⟨B,hB,hq⟩ := hq
    refine ⟨A+B,add_pos hA hB,fun r e he he' hr => ?_⟩
    have hu := hp r e he he' hr
    have hv := hq r e he he' hr
    have h : changeAt (p+q) x r = changeAt p x r + changeAt q x r := by
      simp only [changeAt,map_add,Rat.cast_add]
      ring
    rw [h,linear_add,add_sub_add_comm,add_mul,add_mul]
    exact ⟨(abs_add_le ..).trans (add_le_add hu.1 hv.1),
      (abs_add_le ..).trans (add_le_add hu.2 hv.2)⟩
  | mul_X p j hp =>
    obtain ⟨A,hA,hp⟩ := hp
    let M := |x j|+1
    let c := aeval x p
    have hM : 0 < M := by dsimp [M]; positivity
    refine ⟨A*M + |c| + A,by positivity,fun r e he he' hr => ?_⟩
    obtain ⟨hu,hv⟩ := hp r e he he' hr
    have hj : |(r j:ℝ)| ≤ M := by
      rw [← sub_sub_cancel (x j) (r j:ℝ)]
      exact (abs_sub _ _).trans (add_le_add le_rfl ((hr j).trans he'))
    have h : changeAt (p * X j) x r = changeAt p x r * (r j:ℝ) + c * (x j - (r j:ℝ)) := by
      simp only [changeAt,c,map_mul,aeval_X,Rat.cast_mul]
      ring
    rw [h,linear_mul]
    constructor
    · refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul,add_mul,add_mul,mul_right_comm A M e]
      exact le_add_of_le_of_nonneg
        (add_le_add (mul_le_mul hu hj (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left (hr _) (abs_nonneg _))) (by positivity)
    · rw [add_sub_add_comm,← sub_mul,← sub_mul]
      refine (step_bound hj (hr j) hv hu).trans ?_
      rw [add_mul,add_mul]
      exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

theorem on_fiber (p : MvPolynomial I ℚ) {x : I → ℝ} (hx : aeval x p = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ (r : I → ℚ) (e : ℝ), aeval r p = 0 → 0 ≤ e → e ≤ 1 →
      (∀ j, |x j - (r j:ℝ)| ≤ e) → |linearTerm p x r| ≤ B*e^2 := by
  obtain ⟨B,hB,h⟩ := variation p x
  refine ⟨B,hB,fun r e h₀ he he' hr => ?_⟩
  simpa only [changeAt,hx,h₀,Rat.cast_zero,sub_zero,zero_sub,abs_neg] using (h r e he he' hr).2

end TruthMines.LowComplexityNumbers
