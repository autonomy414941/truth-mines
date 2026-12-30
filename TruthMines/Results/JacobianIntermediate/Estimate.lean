module

public import TruthMines.Results.JacobianIntermediate.Base
public import TruthMines.Results.JacobianIntermediate.Form

/-!
# The two terms of the rational parameter have different weights
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}

theorem sum_limit {ι : Type*} {r s a : ℤ}
    (S : Finset ι) (f : ι → LaurentPolyY K)
    (h : ∀ i ∈ S, Bound r s a (f i)) : Bound r s a (∑ i ∈ S, f i) := by
  induction S using Finset.cons_induction with
  | empty => rw [Finset.sum_empty];exact bound_zero _ _ _
  | cons x s hx ih =>
    rw [Finset.sum_cons]
    exact (h x (Finset.mem_cons_self _ _)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

namespace Lens

variable (L : Lens P Q) {a : ℤ}

theorem term_bound (hf : F≠0) (hg : G≠0) (i d : ℕ) (B : Polynomial K) :
    Bound L.r L.s (↑i*L.wt F+↑(d-i:ℕ)*L.wt G)
      (L.f (Polynomial.aeval P B * F^i * G^(d-i))) := by
  rw [map_mul,map_mul,map_pow,map_pow]
  simpa only [zero_add] using
    ((L.on_base B).1.mul ((L.sharp hf).lim.pow i)).mul ((L.sharp hg).lim.pow (d-i))

theorem form_bound (hf : F≠0) (hg : G≠0) (A : ℕ → Polynomial K)
    (h : ∀ i ≤ d, ↑i*L.wt F+↑(d-i:ℕ)*L.wt G ≤ a) :
    Bound L.r L.s a (L.f (form P A d F G)) := by
  rw [form,map_sum]
  apply sum_limit
  intro i hi
  exact (L.term_bound hf hg i d (A i)).weaken (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem form_pole (hf : F≠0) (hg : G≠0) (hb : B≠0)
    (he : Polynomial.aeval P B * Q * F^m * G^n = form P A (m+n) F G) :
    L.wt (form P A (m+n) F G) = L.j+↑m*L.wt F+↑n*L.wt G := by
  have hh : Sharp L.r L.s (0+L.j+↑m*L.wt F+↑n*L.wt G) (L.f (form P A (m+n) F G)) := by
    rw [← he,map_mul,map_mul,map_mul,map_pow,map_pow]
    exact (((L.base hb).mul L.second).mul ((L.sharp hf).pow m)).mul ((L.sharp hg).pow n)
  rw [L.wt_eq hh,zero_add]

theorem alternatives (hf : F≠0) (hg : G≠0) (hb : B≠0)
    (he : Polynomial.aeval P B * Q * F^m * G^n = form P A (m+n) F G) :
    L.wt G < L.wt F ∨ (0<m ∧ L.wt F < L.wt G) := by
  rcases lt_or_ge (L.wt G) (L.wt F) with hl|hl
  · exact .inl hl
  have bound : Bound L.r L.s (↑(m+n:ℕ)*L.wt G) (L.f (form P A (m+n) F G)) := by
    apply L.form_bound hf hg
    intro i hi
    rw [Nat.cast_sub hi]
    linarith only [mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg i)]
  have hn : form P A (m+n) F G≠0 := by
    rw [← he]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (L.base_ne hb) L.q_ne) (pow_ne_zero m hf))
      (pow_ne_zero n hg)
  have hx : L.wt (form P A (m+n) F G) ≤ ↑(m+n:ℕ)*L.wt G :=
    le_of_not_gt (fun ht => (L.sharp hn).top (bound.face_zero ht))
  rw [L.form_pole hf hg hb he,Nat.cast_add] at hx
  right
  constructor
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero] at hx
    linarith only [hx,L.pole]
  exact hl.lt_of_ne (fun e => by rw [e] at hx;linarith only [hx,L.pole])

end Lens

end
end TruthMines.JacobianIntermediate
