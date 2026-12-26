module

public import TruthMines.Results.SphericalPoints.Chain

/-!
# Transformation formulae for the Jacobian and Hessian
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {K : Type*} [Field K]
variable {m n : ℕ} {u v : K × K} {f g : K[X]}

private lemma transformed_jac (hm : 1 ≤ m) (hn : 1 ≤ n) (h : det u v = 1) :
    line u.1 v.1 * jac m n (slice m f u v) (slice n g u v) =
    (m : K[X])*slice m f u v * slice (n-1) (derivative g) u v -
    (n : K[X])*slice n g u v * slice (m-1) (derivative f) u v := by
  unfold jac
  linear_combination (m : K[X])*slice m f u v * chain_first hn g u v h -
    (n : K[X])*slice n g u v * chain_first hm f u v h

private lemma transformed_hes (hn : 2 ≤ n) (h : det u v = 1) :
    line u.1 v.1^2 * hes n (slice n f u v) =
    (n : K[X])*slice n f u v * slice (n-2) (derivative (derivative f)) u v -
    (n-1 : K[X])*slice (n-1) (derivative f) u v ^ 2 := by
  unfold hes
  linear_combination (n : K[X])*slice n f u v * chain_second hn f u v h -
    (n-1 : K[X])*(line u.1 v.1 * derivative (slice n f u v) +
      (n : K[X])*C v.1*slice n f u v + slice (n-1) (derivative f) u v) *
      chain_first (by omega : 1 ≤ n) f u v h

lemma eval_transform (t : K) (ht : u.1+t*v.1 ≠ 0) (hf : f.natDegree ≤ n) :
    eval t (slice n f u v) =
    (u.1+t*v.1)^n * eval ((u.2+t*v.2)/(u.1+t*v.1)) f := by
  rw [eval_slice]
  simp only [act, one_mul, hom_chart hf ht]

private lemma shift_degree (t : K) (ht : u.1+t*v.1 ≠ 0) {i : ℕ} (hi : i ≤ n)
    (hf : f.natDegree ≤ n-i) :
    (u.1+t*v.1)^i * eval t (slice (n-i) f u v) =
    (u.1+t*v.1)^n * eval ((u.2+t*v.2)/(u.1+t*v.1)) f := by
  rw [eval_transform t ht hf, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]

theorem jac_transform (h : det u v = 1) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (t : K) (ht : u.1+t*v.1 ≠ 0) :
    (u.1+t*v.1)^2 * eval t (jac m n (slice m f u v) (slice n g u v)) =
    (u.1+t*v.1)^(m+n) * eval ((u.2+t*v.2)/(u.1+t*v.1)) (jac m n f g) := by
  have he := congrArg (eval t) (transformed_jac (f := f) (g := g) hm hn h)
  have he₁ := shift_degree t ht hm
    ((natDegree_derivative_le f).trans (Nat.sub_le_sub_right hf 1))
  have he₂ := shift_degree t ht hn
    ((natDegree_derivative_le g).trans (Nat.sub_le_sub_right hg 1))
  simp only [eval_sub, eval_mul, eval_natCast, eval_line, eval_transform t ht hf,
    eval_transform t ht hg] at he
  rw [pow_two, mul_assoc, he, pow_add, jac]
  simp only [eval_sub, eval_mul, eval_natCast]
  rw [pow_one] at he₁ he₂
  linear_combination (m : K)*(u.1+t*v.1)^m*eval ((u.2+t*v.2)/(u.1+t*v.1)) f*he₂ -
    (n : K)*(u.1+t*v.1)^n*eval ((u.2+t*v.2)/(u.1+t*v.1)) g*he₁

theorem hes_transform (h : det u v = 1) (hn : 2 ≤ n) (hf : f.natDegree ≤ n)
    (t : K) (ht : u.1+t*v.1 ≠ 0) :
    (u.1+t*v.1)^4 * eval t (hes n (slice n f u v)) =
    (u.1+t*v.1)^(2*n) * eval ((u.2+t*v.2)/(u.1+t*v.1)) (hes n f) := by
  have he := congrArg (eval t) (transformed_hes (f := f) hn h)
  have hd := (natDegree_derivative_le f).trans (Nat.sub_le_sub_right hf 1)
  have hd' := (natDegree_derivative_le (derivative f)).trans (Nat.sub_le_sub_right hd 1)
  rw [Nat.sub_sub] at hd'
  have he₁ := shift_degree t ht (by omega : 1 ≤ n) hd
  have he₂ := shift_degree t ht hn hd'
  simp only [eval_sub, eval_mul, eval_natCast, eval_line, eval_pow, eval_one,
    eval_transform t ht hf] at he
  rw [show 4=2+2 by rfl, pow_add, mul_assoc, he, pow_mul', hes]
  simp only [eval_sub, eval_mul, eval_natCast, eval_pow, eval_one]
  rw [pow_one] at he₁
  linear_combination (n : K)*(u.1+t*v.1)^n*eval ((u.2+t*v.2)/(u.1+t*v.1)) f*he₂ -
    (n-1 : K)*((u.1+t*v.1)*eval t (slice (n-1) (derivative f) u v) +
    (u.1+t*v.1)^n*eval ((u.2+t*v.2)/(u.1+t*v.1)) (derivative f))*he₁

end SphericalPoints
