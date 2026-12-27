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

namespace GramAnchor
open Matrix Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem tr_mix {A B : Matrix V V ℝ} {l m : ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hl : 0 < l) (hop : bounded A l) (hmid : hs B ≤ m) :
    trace (A * B^2) ≤ l*m ∧ trace (A^2 * B^2) ≤ l^2*m := by
  have h : trace (A * B^2) ≤ l*m := by
    apply (hop _ (hb.pow 2)).trans
    rw [← hs_pos hb]
    exact mul_le_mul_of_nonneg_left hmid hl.le
  refine ⟨h, ?_⟩
  have h₁ := hop _ ((hb.pow 2).mul_mul_conjTranspose_same A)
  rw [ha.isHermitian.eq] at h₁
  have h₀ := (ha.mul_mul_conjTranspose_same (B * (A - l • (1 : Matrix V V ℝ)))).trace_nonneg
  rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_smul, star_trivial,
      conjTranspose_one, ha.isHermitian.eq, hb.isHermitian.eq] at h₀
  have e (X : Matrix V V ℝ) : trace (B * (X * (A * (X * B)))) =
      trace (X * A * X * B^2) := by
    rw [trace_mul_comm B]
    simp only [sq, Matrix.mul_assoc]
  simp only [Matrix.mul_assoc] at h₀
  rw [e] at h₀
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul] at h₀
  rw [← Matrix.mul_assoc, trace_mul_comm _ A, trace_mul_comm (A * B^2) A] at h₁
  simp only [sq, ← Matrix.mul_assoc] at h₁ h h₀ ⊢
  apply le_of_mul_le_mul_left _ hl
  linarith only [h₀, h₁, mul_le_mul_of_nonneg_left h (sq_nonneg l)]

theorem combined {A B : Matrix V V ℝ} {l m s z : ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hl : 0 < l) (hm : 0 ≤ m) (hsn : 0 ≤ s)
    (hop : bounded A l) (hs3 : trace (A^3) ≤ s^3) (hmid : hs B ≤ m)
    (hz : 0 ≤ z) (hw : (9*l*s^3+6*l^2*m+m^2)*m ≤ z^2) :
    trace ((A+B)^3) ≤ s^3 + 3*l*m + z := by
  obtain ⟨hmix, hmix₂⟩ := tr_mix ha hb hl hop hmid
  have h₁ : trace (A^2 * A^2) ≤ l*s^3 := by
    rw [← pow_add, show (2+2 : ℕ) = 3+1 from rfl, pow_succ']
    exact (hop _ (ha.pow 3)).trans (mul_le_mul_of_nonneg_left hs3 hl.le)
  have h₂ : trace (B^2 * B^2) ≤ m^2 := by
    rw [← sq, ← hs_pos (hb.pow 2), sq, sq]
    exact (hs_product B B).trans (mul_le_mul hmid hmid (hs_nonneg _) hm)
  let X := A^2 + A^2 + A^2 + B^2
  have hx : X.PosSemidef :=
    (((ha.pow 2).add (ha.pow 2)).add (ha.pow 2)).add (hb.pow 2)
  have hx' : hs X ≤ 9*l*s^3+6*l^2*m+m^2 := by
    rw [hs_pos hx, sq]
    simp only [X, Matrix.add_mul, Matrix.mul_add, trace_add, trace_mul_comm (B^2) (A^2)]
    linarith only [hmix₂, h₁, h₂]
  have h : trace (X * B) ≤ z := by
    apply le_of_sq_le_sq _ hz
    exact (frobenius X B).trans
      ((mul_le_mul hx' hmid (hs_nonneg _) (by positivity)).trans hw)
  simp only [X, Matrix.add_mul, trace_add] at h
  rw [expand, show B^3 = B^2 * B from pow_succ B 2]
  linarith only [hs3, hmix, h]
/-- The middle cost input is still a reference Hilbert–Schmidt estimate. -/
theorem through_five {A B : Matrix V V ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hop : bounded A 0.02371) (hs3 : trace (A^3) ≤ 0.05245^3)
    (hmid : hs B * 0.96^2 ≤ 0.01078) :
    trace ((A+B)^3) < (0.1953 - 0.03075 - 0.028 - 0.00015)^3 := by
  have h := combined ha hb (by norm_num : (0:ℝ)<0.02371)
    (by norm_num : (0:ℝ)≤0.01170) (by norm_num : (0:ℝ)≤0.05245)
    hop hs3 (by linarith only [hmid]) (by norm_num : (0:ℝ)≤0.001557) (by norm_num)
  exact h.trans_lt (by norm_num)

theorem through_four {A B : Matrix V V ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hop : bounded A 0.02225) (hs3 : trace (A^3) ≤ 0.04908^3)
    (hmid : hs B * 0.96^2 ≤ 0.007) :
    trace ((A+B)^3) < (0.1670 - 0.02796 - 0.024 - 0.00010)^3 := by
  have h := combined ha hb (by norm_num : (0:ℝ)<0.02225)
    (by norm_num : (0:ℝ)≤0.00760) (by norm_num : (0:ℝ)≤0.04908)
    hop hs3 (by linarith only [hmid]) (by norm_num : (0:ℝ)≤0.000890) (by norm_num)
  exact h.trans_lt (by norm_num)

theorem wide_mass (x a d : ℝ) (hx : x ≤ 0.1953^3) (ha : 1.1628^3 ≤ a) (hd : a ≤ d) :
    (a+x)/d < 1.00474 := by
  apply (div_lt_iff₀ (by linarith : 0 < d)).2
  linarith

theorem reference_mass (x a d : ℝ) (hx : x ≤ (0.96*0.167)^3) (ha : 1.183^3 ≤ a)
    (hd : a ≤ d) : (a+x)/d < 1.00250 := by
  apply (div_lt_iff₀ (by linarith : 0 < d)).2
  linarith

end
end GramAnchor
