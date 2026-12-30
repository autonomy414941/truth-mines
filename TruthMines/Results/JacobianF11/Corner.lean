module

public import TruthMines.Results.JacobianF11.Filtration


/-!
# Vertices and faces with a single root

At a fixed nonzero corner a face with one root is either the vertex itself
or has a neighbouring coefficient one row down. In the latter case the
rational shear parameter must be integral.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {r s d A I : ℤ} {N J m n : ℕ} {P Q : LaurentPolyY K}

/-- The monomial at (A,N) is present. -/
def Tip (A : ℤ) (N : ℕ) (P : LaurentPolyY K) : Prop := P.coeff (A,N) ≠ 0

/-- The full polynomial lies strictly below the functional at this vertex,
apart from the vertex itself. -/
structure Corner (r s A : ℤ) (N : ℕ) (P : LaurentPolyY K) : Prop where
  tip : Tip A N P
  strict : ∀ p ∈ P.coeff.support, p ≠ (A,N) → weight r s p < r * A + s * N

theorem Corner.bound (h : Corner r s A N P) : Bound r s (r * A + s * N) P := by
  intro p hp
  by_cases he : p = (A,N)
  · subst p; exact le_rfl
  exact (h.strict p hp he).le

theorem Tip.face_ne (h : Tip A N P) (hr : r ≠ 0) (hw : r * A + s * N = d) :
    face r s d P ≠ 0 := by
  intro he
  have hc := coeff_face hr hw P
  rw [he, Polynomial.coeff_zero] at hc
  exact h hc.symm

theorem Tip.degree (h : Tip A N P) (hr : r ≠ 0) (hw : r * A + s * N = d)
    (hl : ∀ (i : ℤ) (j : ℕ), (i,j) ∈ P.coeff.support → r * i + s * j = d → j ≤ N) :
    (face r s d P).natDegree = N := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (face_degree_le hl)
  rw [coeff_face hr hw]
  exact h

theorem corner_of_face (hr : r ≠ 0) (hw : r * A + s * N = d)
    (hp : Bound r s d P) {c : K} (hc : c ≠ 0)
    (h : face r s d P = Polynomial.C c * Polynomial.X ^ N) : Corner r s A N P := by
  have hcoef := coeff_face hr hw P
  rw [h, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hcoef
  refine ⟨by unfold Tip; rwa [← hcoef], ?_⟩
  rintro ⟨i, j⟩ hj hne
  rw [hw]
  refine lt_of_le_of_ne (hp _ hj) ?_
  intro he
  have heq : j = N := by
    by_contra hnj
    have e := coeff_face hr (show r * i + s * j = d from he) P
    rw [h, Polynomial.coeff_C_mul_X_pow, ite_eq_right hnj] at e
    exact Finsupp.mem_support_iff.mp hj e.symm
  subst j
  have hh : i = A := mul_left_cancel₀ hr (add_right_cancel (he.trans hw.symm))
  exact hne (by rw [hh])

theorem Corner.part (h : Corner r s A N P) :
    homogPart r s (r * A + s * N) P = monom A N (P.coeff (A,N)) := by
  apply ext_coeff
  intro i j
  rw [coeff_homogPart, coeff_monom]
  by_cases he : (A,N) = (i,j)
  · rw [← he, ite_eq_left rfl, ite_eq_left (show weight r s (A,N) = r * A + s * N from rfl)]
  rw [ite_eq_right he]
  split
  · rename_i hw
    apply Finsupp.notMem_support_iff.mp
    intro hm
    exact (h.strict _ hm (Ne.symm he)).ne hw
  rfl

theorem Corner.face_eq (h : Corner r s A N P) :
    face r s (r * A + s * N) P = Polynomial.C (P.coeff (A,N)) * Polynomial.X ^ N := by
  rw [face, h.part, dehomX_monom, Polynomial.C_mul_X_pow_eq_monomial]

/-- The two edge polynomials are powers of the same linear factor. -/
def Single (r s d : ℤ) (J m n : ℕ) (P Q : LaurentPolyY K) : Prop :=
  ∃ t a b : K, a ≠ 0 ∧ b ≠ 0 ∧
    face r s (m * d) P = Polynomial.C a * (Polynomial.X - Polynomial.C t) ^ (m * J) ∧
    face r s (n * d) Q = Polynomial.C b * (Polynomial.X - Polynomial.C t) ^ (n * J)

theorem integral_of_root [CharZero K] {c t : K} (hc : c ≠ 0) (ht : t ≠ 0) (hn : 0 < N)
    (hw : r * A + s * N = d)
    (hf : face r s d P = Polynomial.C c * (Polynomial.X - Polynomial.C t) ^ N) :
    r ∣ s := by
  have hc₁ : (face r s d P).coeff (N - 1) ≠ 0 := by
    rw [hf, sub_eq_add_neg, ← map_neg, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow,
      Nat.choose_symm hn, Nat.choose_one_right, show N - (N - 1) = 1 by omega, pow_one]
    exact mul_ne_zero hc (mul_ne_zero (neg_ne_zero.mpr ht) (Nat.cast_ne_zero.mpr hn.ne'))
  obtain ⟨i, -, hi⟩ := point_of_face_coeff hc₁
  rw [Nat.cast_sub hn, Nat.cast_one] at hi
  exact ⟨i - A, by linear_combination hw - hi⟩

theorem Single.vertex [CharZero K] (h : Single r s (r * I + s * J) J m n P Q)
    (hr : r ≠ 0) (hd : ¬ r ∣ s) (hn : 0 < m * J)
    (hp : Bound r s (m * (r * I + s * J)) P)
    (hq : Bound r s (n * (r * I + s * J)) Q) :
    Corner r s (m * I) (m * J) P ∧ Corner r s (n * I) (n * J) Q := by
  obtain ⟨t, a, b, ha, hb, fp, fq⟩ := h
  have hw (k : ℕ) : r * (k * I) + s * (↑(k * J : ℕ) : ℤ) = k * (r * I + s * J) := by
    push_cast; ring
  have ht : t = 0 := by
    by_contra hne
    exact hd (integral_of_root ha hne hn (hw m) fp)
  rw [ht, map_zero, sub_zero] at fp fq
  exact ⟨corner_of_face hr (hw m) hp ha fp, corner_of_face hr (hw n) hq hb fq⟩

end
end TruthMines.JacobianF11
