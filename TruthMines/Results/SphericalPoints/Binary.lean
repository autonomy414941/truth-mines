module

public import TruthMines.Results.SphericalPoints.Seed
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Binary forms from a degree-bounded polynomial

`hom n f (x,y)` homogenizes in the first variable. The change to columns
`u,v` gives the polynomial `slice n f u v` on the line `u + t v`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace SphericalPoints

variable {R : Type*} [CommRing R]

def det (u v : R × R) := u.1*v.2-u.2*v.1

def act (u v x : R × R) : R × R :=
  (x.1*u.1 + x.2*v.1, x.1*u.2 + x.2*v.2)

lemma act_assoc (u v x y z : R × R) :
    act (act u v x) (act u v y) z = act u v (act x y z) := by
  ext <;> simp only [act] <;> ring

lemma act_det (u v x y : R × R) : det (act u v x) (act u v y) = det u v * det x y := by
  simp only [act, det]
  ring

@[simp] lemma act_left (u v : R × R) : act u v (1,0) = u := by simp [act]
@[simp] lemma act_right (u v : R × R) : act u v (0,1) = v := by simp [act]

def hom (n : ℕ) (f : R[X]) (u : R × R) :=
  ∑ i ∈ range (n+1), f.coeff i * u.1^(n-i)*u.2^i

def line (a b : R) : R[X] := C a + C b * X

def slice (n : ℕ) (f : R[X]) (u v : R × R) : R[X] :=
  ∑ i ∈ range (n+1), C (f.coeff i) * line u.1 v.1^(n-i) * line u.2 v.2^i

lemma eval_line (a b t : R) : eval t (line a b) = a + t*b := by
  rw [line, eval_add, eval_C, eval_mul, eval_C, eval_X, mul_comm]

lemma derivative_line (a b : R) : derivative (line a b) = C b := by simp [line]

lemma eval_slice (n : ℕ) (f : R[X]) (u v : R × R) (t : R) :
    eval t (slice n f u v) = hom n f (act u v (1,t)) := by
  simp only [slice, eval_finsetSum, hom, eval_mul, eval_C, eval_pow, eval_line, act, one_mul]

lemma slice_zero (n : ℕ) (f : R[X]) (u v : R × R) :
    eval 0 (slice n f u v) = hom n f u := by rw [eval_slice, act_left]

lemma hom_smul (n : ℕ) (f : R[X]) (u : R × R) (t : R) :
    hom n f (t*u.1,t*u.2) = t^n * hom n f u := by
  rw [hom, hom, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : t^(n-i)*t^i = t^n := by rw [← pow_add, Nat.sub_add_cancel hi']
  rw [mul_pow, mul_pow]
  linear_combination f.coeff i * u.1^(n-i)*u.2^i * he

lemma hom_left (n : ℕ) (f : R[X]) : hom n f (1,0) = f.coeff 0 := by
  rw [hom, sum_range_succ']
  simp [pow_succ]

lemma hom_right (n : ℕ) (f : R[X]) : hom n f (0,1) = f.coeff n := by
  rw [hom, sum_range_succ]
  have he : (∑ i ∈ range n, f.coeff i * (0 : R)^(n-i)*1^i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have ht := Nat.sub_pos_of_lt (mem_range.mp hi)
    simp [zero_pow ht.ne']
  simp only [one_pow, mul_one] at he
  simp only [one_pow, mul_one, Nat.sub_self, pow_zero, he, zero_add]

variable [Nontrivial R]

lemma line_degree (a b : R) : (line a b).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))

lemma line_pow_degree (a b : R) (n : ℕ) : (line a b^n).natDegree ≤ n :=
  natDegree_pow_le.trans ((Nat.mul_le_mul_left n (line_degree a b)).trans (by simp))

lemma line_pow_coeff (a b : R) (n : ℕ) : (line a b^n).coeff n = b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, coeff_mul_add_eq_of_natDegree_le (line_pow_degree ..) (line_degree ..),
      ih, pow_succ]
    simp [line]

lemma slice_degree (n : ℕ) (f : R[X]) (u v : R × R) :
    (slice n f u v).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => natDegree_mul_le.trans ?_
  refine (Nat.add_le_add ((natDegree_C_mul_le ..).trans (line_pow_degree ..))
    (line_pow_degree ..)).trans ?_
  have := mem_range.mp hi
  omega

lemma slice_top (n : ℕ) (f : R[X]) (u v : R × R) :
    (slice n f u v).coeff n = hom n f v := by
  rw [slice, finsetSum_coeff, hom]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_assoc, coeff_C_mul]
  conv_lhs => arg 2; arg 2; rw [← Nat.sub_add_cancel hi']
  rw [coeff_mul_add_eq_of_natDegree_le (line_pow_degree ..) (line_pow_degree ..),
    line_pow_coeff, line_pow_coeff, mul_assoc]

end SphericalPoints
