module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.LaurentWeightedAlgebra


/-!
# Weighted bounds that include zero

A face is taken at a prescribed weight, even when it vanishes. This lets us
track terms that disappear under successive cancellations and changes of chart.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {r s d e : ℤ} {P Q : LaurentPolyY K}

/-- Upper bound on every weight in the support. -/
def Bound (r s d : ℤ) (P : LaurentPolyY K) : Prop :=
  ∀ p ∈ P.coeff.support, weight r s p ≤ d

/-- Coefficient polynomial of a prescribed face, setting the Laurent variable to one. -/
def face (r s d : ℤ) (P : LaurentPolyY K) : Polynomial K :=
  dehomX (homogPart r s d P)

theorem Bound.weaken (h : Bound r s d P) (hde : d ≤ e) : Bound r s e P :=
  fun p hp => (h p hp).trans hde

theorem Bound.miss (h : Bound r s d P) (hde : d < e) :
    homogPart r s e P = 0 :=
  homogPart_eq_zero_of_lt fun p hp => (h p hp).trans_lt hde

theorem Bound.face_zero (h : Bound r s d P) (hde : d < e) :
    face r s e P = 0 := by rw [face, h.miss hde, map_zero]

theorem Bound.lower (h : Bound r s d P) (ht : homogPart r s d P = 0) :
    Bound r s (d - 1) P := by
  intro p hp
  have hle := h p hp
  by_contra! h'
  have hw : weight r s p = d := by omega
  have hc := coeff_homogPart r s d P p
  rw [ht, coeff_zero, ite_eq_left hw] at hc
  exact Finsupp.mem_support_iff.mp hp hc.symm

theorem Bound.drop (h : Bound r s d P) (hr : r ≠ 0) (ht : face r s d P = 0) :
    Bound r s (d - 1) P := by
  apply h.lower
  apply dehomX_injective_of_isWeightedHomog hr (homogPart_isWeightedHomog r s d P)
    (isWeightedHomog_zero r s d)
  rw [map_zero]
  exact ht

theorem bound_zero (r s d : ℤ) : Bound r s d (0 : LaurentPolyY K) := by
  intro p hp
  exact False.elim (Finsupp.mem_support_iff.mp hp (coeff_zero p))

theorem bound_of_homog (h : IsWeightedHomog r s d P) : Bound r s d P :=
  fun p hp => (h p hp).le

theorem bound_monom (r s i : ℤ) (j : ℕ) (a : K) :
    Bound r s (r * i + s * j) (monom i j a) :=
  bound_of_homog (isWeightedHomog_monom r s i j a)

theorem bound_C (r s : ℤ) (a : K) : Bound r s 0 (C a) := by
  simpa only [C_eq_monom, Nat.cast_zero, mul_zero, add_zero] using bound_monom r s 0 0 a

theorem bound_one (r s : ℤ) : Bound r s 0 (1 : LaurentPolyY K) := by
  simpa only [C_one] using bound_C r s (1 : K)

theorem Bound.add (h : Bound r s d P) (k : Bound r s d Q) : Bound r s d (P + Q) := by
  intro p hp
  by_cases hP : p ∈ P.coeff.support
  · exact h p hP
  by_cases hQ : p ∈ Q.coeff.support
  · exact k p hQ
  rw [Finsupp.notMem_support_iff] at hP hQ
  exact False.elim (Finsupp.mem_support_iff.mp hp (by rw [coeff_add, hP, hQ, add_zero]))

theorem Bound.sub (h : Bound r s d P) (k : Bound r s d Q) : Bound r s d (P - Q) := by
  intro p hp
  by_cases hP : p ∈ P.coeff.support
  · exact h p hP
  by_cases hQ : p ∈ Q.coeff.support
  · exact k p hQ
  rw [Finsupp.notMem_support_iff] at hP hQ
  exact False.elim (Finsupp.mem_support_iff.mp hp (by rw [coeff_sub, hP, hQ, sub_zero]))

theorem Bound.mul (h : Bound r s d P) (k : Bound r s e Q) : Bound r s (d + e) (P * Q) := by
  intro t ht
  obtain ⟨p, hp, q, hq, rfl, -⟩ := exists_add_of_mem_support_mul ht
  rw [weight_add]
  exact add_le_add (h p hp) (k q hq)

theorem Bound.pow (h : Bound r s d P) (i : ℕ) : Bound r s (i * d) (P ^ i) := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact bound_one r s
  | succ i ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

theorem Bound.scale (h : Bound r s d P) (a : K) : Bound r s d (C a * P) := by
  simpa only [zero_add] using (bound_C r s a).mul h

theorem Bound.bracket (h : Bound r s d P) (k : Bound r s e Q) :
    Bound r s (d + e - (r + s)) (laurentBracket P Q) := by
  intro t ht
  obtain ⟨p, hp, q, hq, hj, rfl, -⟩ := exists_pair_of_mem_support_laurentBracket ht
  have w₁ := h p hp
  have w₂ := k q hq
  unfold weight at w₁ w₂ ⊢
  dsimp only
  rw [show ((p.2 + q.2 - 1 : ℕ) : ℤ) = (p.2 : ℤ) + q.2 - 1 by omega]
  linarith

theorem Bound.part_mul (h : Bound r s d P) (k : Bound r s e Q) :
    homogPart r s (d + e) (P * Q) = homogPart r s d P * homogPart r s e Q := by
  by_cases hp : homogPart r s d P = 0
  · rw [hp, zero_mul]
    exact ((h.lower hp).mul k).miss (by omega)
  by_cases hq : homogPart r s e Q = 0
  · rw [hq, mul_zero]
    exact (h.mul (k.lower hq)).miss (by omega)
  obtain ⟨-, dp, fp⟩ := vWeight_eq_of_homogPart_ne_zero h hp
  obtain ⟨-, dq, fq⟩ := vWeight_eq_of_homogPart_ne_zero k hq
  simpa only [dp, dq, fp, fq] using homogPart_mul_top r s P Q

theorem Bound.part_bracket (h : Bound r s d P) (k : Bound r s e Q) :
    homogPart r s (d + e - (r + s)) (laurentBracket P Q) =
      laurentBracket (homogPart r s d P) (homogPart r s e Q) := by
  by_cases hp : homogPart r s d P = 0
  · rw [hp, laurentBracket_zero_left]
    exact ((h.lower hp).bracket k).miss (by omega)
  by_cases hq : homogPart r s e Q = 0
  · rw [hq, laurentBracket_zero_right]
    exact (h.bracket (k.lower hq)).miss (by omega)
  obtain ⟨-, dp, fp⟩ := vWeight_eq_of_homogPart_ne_zero h hp
  obtain ⟨-, dq, fq⟩ := vWeight_eq_of_homogPart_ne_zero k hq
  simpa only [dp, dq, fp, fq] using homogPart_laurentBracket_top r s P Q

theorem face_add (r s d : ℤ) (P Q : LaurentPolyY K) :
    face r s d (P + Q) = face r s d P + face r s d Q := by
  rw [face, homogPart_add, map_add]; rfl

theorem face_sub (r s d : ℤ) (P Q : LaurentPolyY K) :
    face r s d (P - Q) = face r s d P - face r s d Q := by
  rw [face, homogPart_sub, map_sub]; rfl

theorem face_C (r s : ℤ) (a : K) : face r s 0 (C a) = Polynomial.C a := by
  have hh : IsWeightedHomog r s 0 (C a) := by
    simpa only [weight, Nat.cast_zero, mul_zero, add_zero, C_eq_monom] using
      isWeightedHomog_monom r s 0 0 a
  rw [face, homogPart_eq_self_of_isWeightedHomog hh, dehomX_C]

theorem face_monom (r s i : ℤ) (j : ℕ) (a : K) :
    face r s (r * i + s * j) (monom i j a) = Polynomial.C a * Polynomial.X ^ j := by
  have h : IsWeightedHomog r s (r * i + s * j) (monom i j a) :=
    isWeightedHomog_monom r s i j a
  rw [face, homogPart_eq_self_of_isWeightedHomog h,
    dehomX_monom, Polynomial.C_mul_X_pow_eq_monomial]

theorem Bound.face_mul (h : Bound r s d P) (k : Bound r s e Q) :
    face r s (d + e) (P * Q) = face r s d P * face r s e Q := by
  rw [face, h.part_mul k, map_mul]; rfl

theorem Bound.face_scale (h : Bound r s d P) (a : K) :
    face r s d (C a * P) = Polynomial.C a * face r s d P := by
  simpa only [zero_add, face_C] using (bound_C r s a).face_mul h

theorem Bound.face_pow (h : Bound r s d P) (i : ℕ) :
    face r s (i * d) (P ^ i) = face r s d P ^ i := by
  induction i with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, pow_zero]
    simpa using face_C r s (1 : K)
  | succ i ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul, (h.pow i).face_mul h, ih, pow_succ]

theorem Bound.face_bracket (h : Bound r s d P) (k : Bound r s e Q) :
    Polynomial.C (r : K) * face r s (d + e - (r + s)) (laurentBracket P Q) =
      Polynomial.C (d : K) * face r s d P * (face r s e Q).derivative -
      Polynomial.C (e : K) * (face r s d P).derivative * face r s e Q := by
  unfold face
  rw [h.part_bracket k]
  exact dehomX_laurentBracket_of_isWeightedHomog (homogPart_isWeightedHomog r s d P)
    (homogPart_isWeightedHomog r s e Q)

theorem coeff_face (hr : r ≠ 0) {i : ℤ} {j : ℕ} (hw : r * i + s * j = d)
    (P : LaurentPolyY K) : (face r s d P).coeff j = P.coeff (i, j) := by
  have hc : (homogPart r s d P).coeff (i, j) = P.coeff (i, j) := by
    rw [coeff_homogPart, ite_eq_left (show weight r s (i,j) = d from hw)]
  by_cases h : (i,j) ∈ (homogPart r s d P).coeff.support
  · exact (coeff_dehomX_of_isWeightedHomog hr (homogPart_isWeightedHomog r s d P) h).trans hc
  rw [Finsupp.notMem_support_iff] at h
  rw [← hc, h]
  apply coeff_dehomX_eq_zero_of_no_point (homogPart_isWeightedHomog r s d P)
  intro k hk
  have eq : k = i := mul_left_cancel₀ hr (add_right_cancel (hk.trans hw.symm))
  rwa [eq]

theorem point_of_face_coeff {j : ℕ} (h : (face r s d P).coeff j ≠ 0) :
    ∃ i : ℤ, (i, j) ∈ P.coeff.support ∧ r * i + s * j = d := by
  by_contra! hn
  apply h
  apply coeff_dehomX_eq_zero_of_no_point (homogPart_isWeightedHomog r s d P)
  intro i hi
  rw [coeff_homogPart, ite_eq_left hi]
  exact Finsupp.notMem_support_iff.mp fun hp => hn i hp hi

theorem face_degree_le {k : ℕ}
    (h : ∀ (i : ℤ) (j : ℕ), (i,j) ∈ P.coeff.support → r * i + s * j = d → j ≤ k) :
    (face r s d P).natDegree ≤ k := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  by_contra hn
  obtain ⟨i, hi, hw⟩ := point_of_face_coeff hn
  exact hj.not_ge (h i j hi hw)

end
end TruthMines.JacobianF11
