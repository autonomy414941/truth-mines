module

public import TruthMines.Results.JacobianF11.Corner
public import TruthMines.Results.JacobianConjecture.Proposition43LaurentReduction


/-!
# Control of Laurent shears

The substitution in this file is y ↦ y + a x^(-k). Its action on a face is
univariate translation when the two summands have equal weight, and the
identity when the new summand has smaller weight.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open JacobianConjecture JacobianConjecture.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {r s d k : ℤ} {P : LaurentPolyY K}

theorem part_sum {ι : Type*} (r s d : ℤ) (T : Finset ι) (F : ι → LaurentPolyY K) :
    homogPart r s d (∑ i ∈ T, F i) = ∑ i ∈ T, homogPart r s d (F i) := by
  induction T using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (bound_zero r s (d-1)).miss (by omega)
  | cons a t _ ih => rw [Finset.sum_cons, Finset.sum_cons, homogPart_add, ih]

theorem face_sum {ι : Type*} (r s d : ℤ) (T : Finset ι) (F : ι → LaurentPolyY K) :
    face r s d (∑ i ∈ T, F i) = ∑ i ∈ T, face r s d (F i) := by
  simp only [face, part_sum, map_sum]

theorem bound_Y (r s : ℤ) : Bound r s s (Y : LaurentPolyY K) := by
  simpa only [Y, Nat.cast_one, mul_zero, zero_add, mul_one] using bound_monom r s 0 1 (1 : K)

theorem face_Y (r s : ℤ) : face r s s (Y : LaurentPolyY K) = Polynomial.X := by
  simpa only [Y, Nat.cast_one, mul_zero, zero_add, mul_one, map_one, one_mul, pow_one] using
    face_monom r s 0 1 (1 : K)

theorem bound_xterm (r s i : ℤ) (c : K) : Bound r s (r * i) (monom i 0 c) := by
  simpa only [Nat.cast_zero, mul_zero, add_zero] using bound_monom r s i 0 c

theorem face_xterm (r s i : ℤ) (c : K) :
    face r s (r * i) (monom i 0 c) = Polynomial.C c := by
  simpa only [Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one] using face_monom r s i 0 c

theorem shear_support (k : ℤ) (a : K) {p : ℤ × ℕ}
    (hp : p ∈ (shearAut k a P).coeff.support) :
    ∃ q ∈ P.coeff.support, p.2 ≤ q.2 ∧ p.1 = q.1 - k * ((q.2 : ℤ) - p.2) := by
  rw [Finsupp.mem_support_iff] at hp
  conv at hp => lhs; rw [eq_sum_support P, map_sum, coeff_sum]
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have hr : p ∈ (shearAut k a (monom q.1 q.2 (P.coeff q))).coeff.support :=
    Finsupp.mem_support_iff.mpr hne
  have hh : IsWeightedHomog (-1) k (weight (-1) k q)
      (shearAut k a (monom q.1 q.2 (P.coeff q))) := by
    have hm : IsWeightedHomog (-1) k (weight (-1) k q)
        (monom q.1 q.2 (P.coeff q)) := isWeightedHomog_monom _ _ _ _ _
    have hs := homogPart_shearAut k (weight (-1) k q) a (monom q.1 q.2 (P.coeff q))
    rw [homogPart_eq_self_of_isWeightedHomog hm] at hs
    exact hs ▸ homogPart_isWeightedHomog _ _ _ _
  have hw := hh _ hr
  unfold weight at hw
  refine ⟨q, hq, ?_, by linarith⟩
  rw [shearAut_monom] at hr
  have h₁ := (bound_Y 0 1).add
    ((bound_xterm 0 1 (-k) a).weaken (by simp))
  have h₂ := ((bound_xterm 0 1 q.1 (P.coeff q)).mul (h₁.pow q.2)) _ hr
  simpa [weight] using h₂

theorem Bound.shear (h : Bound r s d P) (hs : r * (-k) ≤ s) (a : K) :
    Bound r s d (shearAut k a P) := by
  intro p hp
  obtain ⟨q, hq, hj, hi⟩ := shear_support k a hp
  have w := h q hq
  have hx := mul_le_mul_of_nonneg_right hs (show 0 ≤ (q.2 : ℤ) - p.2 by omega)
  unfold weight at w ⊢
  rw [hi]
  linarith

theorem Bound.shear_face (h : Bound r s d P) (hs : r * (-k) ≤ s) (a : K) :
    face r s d (shearAut k a P) = (face r s d P).comp
      (Polynomial.X + Polynomial.C (if r * (-k) = s then a else 0)) := by
  rw [eq_sum_support P, map_sum, face_sum, face_sum, Polynomial.sum_comp]
  apply Finset.sum_congr rfl
  intro p hp
  have hw : r * p.1 + s * p.2 ≤ d := h _ hp
  rcases hw.eq_or_lt with he | hl
  · rw [← he, face_monom, shearAut_monom]
    have hm := (bound_xterm r s (-k) a).weaken hs
    have hf : face r s s (monom (-k) 0 a) =
        Polynomial.C (if r * (-k) = s then a else 0) := by
      rcases hs.eq_or_lt with hh | hh
      · rw [ite_eq_left hh, ← hh, face_xterm]
      rw [ite_eq_right hh.ne, (bound_xterm r s (-k) a).face_zero hh, map_zero]
    have hY := (bound_Y r s).add hm
    have hx := bound_xterm r s p.1 (P.coeff p)
    rw [mul_comm s (p.2 : ℤ), hx.face_mul (hY.pow p.2), hY.face_pow,
      face_xterm, face_add, face_Y, hf, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
  have hm := bound_monom r s p.1 p.2 (P.coeff p)
  rw [(hm.shear hs a).face_zero hl, hm.face_zero hl, Polynomial.zero_comp]

theorem Bound.strict_shear (h : Bound r s d P) (hs : r * (-k) < s) (a : K) :
    face r s d (shearAut k a P) = face r s d P := by
  rw [h.shear_face hs.le, ite_eq_right hs.ne, map_zero, add_zero, Polynomial.comp_X]

theorem Single.cut {I : ℤ} {m n J : ℕ} {Q : LaurentPolyY K}
    (h : Single r s (r * I + s * J) J m n P Q)
    (hr : r ≠ 0) (hs : r * (-k) = s)
    (hp : Bound r s (m * (r * I + s * J)) P)
    (hq : Bound r s (n * (r * I + s * J)) Q) :
    ∃ t : K, Corner r s (m * I) (m * J) (shearAut k t P) ∧
      Corner r s (n * I) (n * J) (shearAut k t Q) := by
  obtain ⟨t, a, b, ha, hb, fp, fq⟩ := h
  have hw (l : ℕ) : r * (l * I) + s * (↑(l * J : ℕ) : ℤ) = l * (r * I + s * J) := by
    push_cast; ring
  refine ⟨t, corner_of_face hr (hw m) (hp.shear hs.le t) ha ?_,
    corner_of_face hr (hw n) (hq.shear hs.le t) hb ?_⟩
  · rw [hp.shear_face hs.le, ite_eq_left hs, fp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      add_sub_cancel_right]
  rw [hq.shear_face hs.le, ite_eq_left hs, fq, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    add_sub_cancel_right]

theorem Corner.shear {I : ℤ} {J : ℕ} (h : Corner r s I J P) (hr : r ≠ 0)
    (hs : r * (-k) < s) (a : K) : Corner r s I J (shearAut k a P) := by
  apply corner_of_face hr rfl (h.bound.shear hs.le a) h.tip
  rw [h.bound.strict_shear hs a, h.face_eq]

end
end TruthMines.JacobianF11
