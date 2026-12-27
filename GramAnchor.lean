module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-!
# A trace test at the Wilson endpoint

Use the operator bound on the planar part jointly with its cubic moment.
The remaining finite middle needs only a Hilbert-Schmidt bound.
The input numbers and transfer comparison are external.
-/

@[expose] public section
namespace GramAnchor
open Matrix Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def hs (A : Matrix V V ℝ) : ℝ := ∑ p : V × V, A p.1 p.2 ^ 2

omit [DecidableEq V] in
theorem hs_nonneg (A : Matrix V V ℝ) : 0 ≤ hs A :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq V] in
theorem trace_form (A B : Matrix V V ℝ) :
    trace (A * B) = ∑ p : V × V, A p.1 p.2 * B p.2 p.1 := by
  rw [Fintype.sum_prod_type]
  simp only [trace, diag_apply, Matrix.mul_apply]

omit [DecidableEq V] in
theorem frobenius (A B : Matrix V V ℝ) :
    trace (A * B) ^ 2 ≤ hs A * hs B := by
  rw [trace_form]
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun p : V × V => A p.1 p.2) (fun p => B p.2 p.1)
  have e : ∑ p : V × V, B p.2 p.1 ^ 2 = hs B :=
    Equiv.sum_comp (Equiv.prodComm V V) (fun p => B p.1 p.2 ^ 2)
  rw [e] at h
  exact h

omit [DecidableEq V] in
theorem hs_product (A B : Matrix V V ℝ) : hs (A * B) ≤ hs A * hs B := by
  simp only [hs, Fintype.sum_prod_type, Matrix.mul_apply]
  calc
    _ ≤ ∑ i, ∑ j, (∑ k, A i k ^ 2) * ∑ k, B k j ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ =>
          sum_mul_sq_le_sq_mul_sq univ (fun k => A i k) (fun k => B k j)
    _ = _ := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      conv_lhs => rhs; rw [Finset.sum_comm]

theorem hs_pos {A : Matrix V V ℝ} (h : A.PosSemidef) :
    hs A = trace (A ^ 2) := by
  rw [sq, trace_form]
  refine sum_congr rfl fun p _ => ?_
  have t := congrFun (congrFun h.isHermitian.eq p.1) p.2
  simp only [conjTranspose_apply, star_trivial] at t
  simp [t, sq]

theorem expand (A B : Matrix V V ℝ) :
    trace ((A+B)^3) = trace (A^3) + 3 * trace (A^2 * B)
      + 3 * trace (A * B^2) + trace (B^3) := by
  have a := trace_mul_cycle A A B
  have b := trace_mul_cycle A B A
  have c := trace_mul_cycle B B A
  have d := trace_mul_cycle B A B
  simp only [show (3 : ℕ) = 2+1 from rfl, pow_succ, pow_zero, one_mul,
    Matrix.add_mul, Matrix.mul_add, trace_add]
  rw [← Matrix.mul_assoc A B B]
  linarith only [a,b,c,d]

/-- Positive-cone form of the operator bound on the planar part. -/
def bounded (A : Matrix V V ℝ) (l : ℝ) : Prop :=
  ∀ X : Matrix V V ℝ, X.PosSemidef → trace (A * X) ≤ l * trace X

theorem endpoint {A B : Matrix V V ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hop : bounded A 0.02225) (hs3 : trace (A^3) ≤ 0.04908^3)
    (hmid : hs B ≤ 0.134^2) :
    trace ((A+B)^3) < (0.192-0.02796-0.0001)^3 := by
  have h4 : hs (A^2) ≤ 0.02225 * 0.04908^3 := by
    rw [hs_pos (ha.pow 2), ← pow_mul]
    have h := hop (A^3) (ha.pow 3)
    rw [← pow_succ'] at h
    exact h.trans (mul_le_mul_of_nonneg_left hs3 (by norm_num))
  have h1 : trace (A^2 * B) ≤ 0.134 * 0.001623 := by
    have g := (frobenius (A^2) B).trans
      (mul_le_mul h4 hmid (hs_nonneg _) (by norm_num))
    nlinarith only [g]
  have h2 : trace (A * B^2) ≤ 0.02225 * 0.134^2 := by
    apply (hop _ (hb.pow 2)).trans
    rw [← hs_pos hb]
    exact mul_le_mul_of_nonneg_left hmid (by norm_num)
  have h3 : trace (B^3) ≤ 0.134^3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ]
    have hu : hs (B^2) ≤ 0.134^2 * 0.134^2 := by
      rw [sq]
      exact (hs_product B B).trans
        (mul_le_mul hmid hmid (hs_nonneg _) (by norm_num))
    have g := (frobenius (B^2) B).trans
      (mul_le_mul hu hmid (hs_nonneg _) (by norm_num))
    nlinarith only [g]
  rw [expand]
  linarith only [hs3,h1,h2,h3]

theorem middle (h : ℝ) (hcost : h * 0.96^2 ≤ 0.01653) : h ≤ 0.134^2 := by
  linarith only [hcost]

/-- After interlacing, x bounds the sum of the excited third powers,
and d bounds the square root of the long partition from below. -/
theorem mass (x a d : ℝ) (hx : x ≤ 0.192^3) (ha : 1.16^3 ≤ a) (hd : a ≤ d) :
    (a+x)/d < 1.004535 := by
  apply (div_lt_iff₀ (by linarith : 0 < d)).2
  linarith

theorem seam (z : ℝ) (h : 1 ≤ z) (hz : z ≤ 1.004535) :
    (z^2-1)/(z^2+1) < 0.004535 := by
  apply (div_lt_iff₀ (by positivity : 0 < z^2 + 1)).2
  nlinarith

end
end GramAnchor

