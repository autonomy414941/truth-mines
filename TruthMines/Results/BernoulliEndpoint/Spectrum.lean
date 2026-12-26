module

public import TruthMines.Results.BernoulliEndpoint.Reduction

/-!
# Fourier estimates for general finitely supported summands
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

open scoped ComplexConjugate

variable {G K : Type} [AddCommGroup G] [AddCommGroup K] [Fintype K]

def transform (e : G → AddChar K ℂ) (q : Law G) (x : K) :=
  ∑ a ∈ q.s, (q.p a : ℂ) * e a x

/-- The expected squared phase error of a random difference, divided by four. -/
def variance (e : G → AddChar K ℂ) (q : Law G) (x : K) :=
  (1 - ‖transform e q x‖ ^ 2) / 2

omit [AddCommGroup G] in
lemma variance_eq (e : G → AddChar K ℂ) (q : Law G) (x : K) :
    (q.E fun a ↦ q.E fun b ↦ err (e b - e a) x ^ 2) = 4 * variance e q x := by
  have he (a b) : (e b - e a) x = e b x * conj (e a x) := by
    rw [AddChar.sub_apply', div_eq_mul_inv, AddChar.inv_apply_eq_conj]
  have hv : (q.E fun a ↦ q.E fun b ↦ ((e b - e a) x).re) =
      ‖transform e q x‖ ^ 2 := by
    have hh : transform e q x * conj (transform e q x) =
        ∑ a ∈ q.s, (q.p a : ℂ) * ∑ b ∈ q.s, (q.p b : ℂ) * (e b - e a) x := by
      unfold transform
      rw [map_sum, mul_sum]
      apply sum_congr rfl
      intro a _
      rw [map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
      exact sum_congr rfl fun b _ ↦ by rw [he]; ring
    rw [Complex.mul_conj', ← Complex.ofReal_pow] at hh
    simpa only [Law.E, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using (congrArg Complex.re hh.symm)
  simp only [err_square, Law.sub, Law.const, Law.mul, hv, variance]
  ring

omit [Fintype K] in
lemma transform_plus (e : G → AddChar K ℂ) (p q : Law G)
    (h : ∀ a ∈ p.s, ∀ b ∈ q.s, e (a+b) = e a + e b) (x : K) :
    transform e (p.plus q) x = transform e p x * transform e q x := by
  simp only [transform, Law.plus, Law.combine, Law.image, Law.fiber,
    Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  have hh (u) (hu : u ∈ p.s ×ˢ q.s) :
      ∑ a ∈ (p.s ×ˢ q.s).image (fun v ↦ v.1 + v.2),
        ((if u.1 + u.2 = a then p.p u.1 * q.p u.2 else 0 : ℝ) : ℂ) * e a x =
        (p.p u.1 : ℂ) * e u.1 x * ((q.p u.2 : ℂ) * e u.2 x) := by
    have ha := mem_image_of_mem (fun v : G × G ↦ v.1 + v.2) hu
    rw [sum_eq_single_of_mem (u.1+u.2) ha (fun b _ hb ↦ by simp [Ne.symm hb])]
    rw [ite_eq_left rfl, Complex.ofReal_mul, h _ (mem_product.mp hu).1 _ (mem_product.mp hu).2,
      AddChar.add_apply]
    ring
  rw [sum_congr rfl hh, sum_product]
  exact sum_congr rfl fun a _ ↦ by rw [mul_sum]

def potential (e : G → AddChar K ℂ) : List (Law G) → K → ℝ
  | [] => fun _ ↦ 0
  | q :: qs => fun x ↦ variance e q x + potential e qs x

omit [Fintype K] in
lemma transform_bound (e : G → AddChar K ℂ) (ps : List (Law G))
    (h : Compatible e ps) (x : K) :
    ‖transform e (Law.roll ps) x‖ ≤ exp (-potential e ps x) := by
  induction ps with
  | nil =>
    change e 0 = 0 at h
    simp [potential, Law.roll, transform, Law.unit, h]
  | cons p ps ih =>
    rw [Law.roll, transform_plus e p _ h.1, norm_mul, potential, neg_add, exp_add]
    refine mul_le_mul ?_ (ih h.2) (norm_nonneg _) (exp_pos _).le
    rw [← sq_le_sq₀ (norm_nonneg _) (exp_pos _).le, sq (exp _), ← exp_add]
    unfold variance
    exact le_trans (by linarith) (add_one_le_exp _)

omit [AddCommGroup G] in
lemma inverse_bound (e : G → AddChar K ℂ) (q : Law G)
    (hi : Set.InjOn e q.s) (t : G) (ht : t ∈ q.s) :
    (Fintype.card K : ℝ) * q.p t ≤ ∑ x, ‖transform e q x‖ := by
  have he : ∑ x, transform e q x * conj (e t x) =
      (Fintype.card K : ℂ) * q.p t := by
    simp only [transform, sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, orthogonal]
    rw [sum_eq_single_of_mem t ht (fun a ha hne ↦ by simp [hi.eq_iff ha ht, hne])]
    simp [mul_comm]
  have hh := norm_sum_le univ (fun x ↦ transform e q x * conj (e t x))
  rw [he] at hh
  simpa only [norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (q.nn t)] using hh

end TruthMines.Results.BernoulliEndpoint
