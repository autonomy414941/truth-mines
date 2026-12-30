module

public import TruthMines.Results.JacobianF11.Entry


/-!
# The second component needs only its first degree

The bracket at weight (1,0) fixes the other coordinate of the right endpoint.
In the Laurent chart the bracket at weight (2,1) fixes the entire second face,
including the parameter of the repeated root.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianF11

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {f g : MvPolynomial (Fin 2) K} {m n : ℕ} {a t : K}

theorem column_bound {l : ℕ} (h : MvPolynomial.degreeOf 0 g ≤ l) :
    Bound 1 0 l (ofPoly g) := by
  rintro ⟨i,j⟩ hp
  have h₀ : 0 ≤ i := isPolynomialSupport_ofPoly g _ hp
  lift i to ℕ using h₀
  rw [Finsupp.mem_support_iff, coeff_ofPoly_nat, coeffXY] at hp
  have hh := MvPolynomial.degreeOf_le_iff.mp h _ (MvPolynomial.mem_support_iff.mpr hp)
  rw [xyExp_zero] at hh
  simpa [weight] using hh

theorem column_ne {l : ℕ} (hl : 0 < l) (h : MvPolynomial.degreeOf 0 g = l) :
    face 1 0 l (ofPoly g) ≠ 0 := by
  have hn : ¬ MvPolynomial.degreeOf 0 g < l := by omega
  rw [MvPolynomial.degreeOf_lt_iff hl] at hn
  push Not at hn
  obtain ⟨p, hp, hh⟩ := hn
  have hp₁ := MvPolynomial.le_degreeOf_of_mem_support 0 hp
  have e : p = xyExp l (p 1) := by
    ext z
    fin_cases z
    · change p 0 = xyExp l (p 1) 0
      rw [xyExp_zero]
      omega
    exact (xyExp_one l (p 1)).symm
  have ht : Tip (l : ℤ) (p 1) (ofPoly g) := by
    rw [Tip, coeff_ofPoly_nat, coeffXY, ← e]
    exact MvPolynomial.mem_support_iff.mp hp
  exact ht.face_ne (by decide) (by simp)

theorem Profile.endpoint (hp : Profile f m t a) (ha : a ≠ 0) :
    (face 1 0 (↑(7*m : ℕ)) (ofPoly f)).natDegree = 21 * m := by
  have ht := tip_of_initial ha hp.face_eq
  unfold Tip at ht
  rw [mul_zero, enter_coeff, ite_eq_left (by omega),
      show (3 * (↑(m*7 : ℕ) : ℤ) - 0).toNat = 21*m by omega, mul_comm m 7] at ht
  have ht' : Tip (↑(7*m : ℕ)) (21*m) (ofPoly f) := by
    rw [Tip, coeff_ofPoly_nat]; exact ht
  apply ht'.degree (by decide) (by simp)
  intro i j h he
  have hi : i = (↑(7*m : ℕ) : ℤ) := by omega
  rw [hi, Finsupp.mem_support_iff, coeff_ofPoly_nat, coeffXY] at h
  have hb := (hp.1 _ (MvPolynomial.mem_support_iff.mpr h)).2.1
  rw [xyExp_zero, xyExp_one] at hb
  exact hb rfl

variable [CharZero K]

theorem Profile.mate_endpoint (hp : Profile f m t a) (ha : a ≠ 0)
    (idx : Indices m n) (hg : MvPolynomial.degreeOf 0 g = 7*n)
    (hj : IsPlanarKellerPair f g) :
    (face 1 0 (↑(7*n : ℕ)) (ofPoly g)).natDegree = 21*n := by
  have hm := idx.lower
  have hn := idx.five
  have bp := column_bound (g := f) (l := 7*m)
    (MvPolynomial.degreeOf_le_iff.mpr (fun _ hd => (hp.1 _ hd).1))
  have bq := column_bound hg.le
  have bj : Bound 1 0 0 (laurentBracket (ofPoly f) (ofPoly g)) := by
    obtain ⟨u,hu⟩ := hj
    rw [← ofPoly_jacobianBracket, hu, ofPoly_C]
    exact bound_C 1 0 _
  have dp := hp.endpoint ha
  have h₁ := bp.commutes bq bj (by omega)
  have hdeg := (h₁.degrees (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
    (column_ne (by omega) hg)).1
  rw [dp] at hdeg
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 7*m)
  rw [hdeg]
  ring

omit [CharZero K] in
theorem enter_column (hn : 0 < n) (hg : MvPolynomial.degreeOf 0 g = 7*n)
    (hd : (face 1 0 (↑(7*n : ℕ)) (ofPoly g)).natDegree = 21*n) :
    Bound 0 1 (n*7) (enter g) ∧
    (∀ i, (i, n*7) ∈ (enter g).coeff.support → 0 ≤ i) ∧ Tip 0 (n*7) (enter g) := by
  have eq (j : ℕ) : (face 1 0 (↑(7*n : ℕ)) (ofPoly g)).coeff j = coeffXY g (n*7) j := by
    rw [coeff_face (by decide : (1 : ℤ) ≠ 0)
      (by simp : 1 * (↑(7*n : ℕ) : ℤ) + 0 * j = (↑(7*n : ℕ) : ℤ)),
      coeff_ofPoly_nat, mul_comm n 7]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i,j⟩ hi
    rw [Finsupp.mem_support_iff, enter_coeff] at hi
    split at hi
    · unfold coeffXY at hi
      have hv := MvPolynomial.le_degreeOf_of_mem_support 0 (MvPolynomial.mem_support_iff.mpr hi)
      rw [xyExp_zero] at hv
      simp only [weight, zero_mul, one_mul, zero_add]
      omega
    exact False.elim (hi rfl)
  · intro i hi
    rw [Finsupp.mem_support_iff, enter_coeff] at hi
    split at hi
    · rw [← eq] at hi
      by_contra! hn
      exact hi (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    exact False.elim (hi rfl)
  rw [Tip, enter_coeff, ite_eq_left (by omega),
    show (3 * (↑(n*7 : ℕ) : ℤ) - 0).toNat = 21*n by omega, ← eq, ← hd,
    Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr
    (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))

private theorem mate_bound (hp : Profile f m t a) (ha : a ≠ 0)
    (idx : Indices m n) (hz : Bound 0 1 (n*7) (enter g))
    (hb : Bound 2 1 2 (laurentBracket (enter f) (enter g))) :
    Bound 2 1 (n*7) (enter g) := by
  by_cases h₀ : enter g = 0
  · rw [h₀]; exact bound_zero _ _ _
  have hm := idx.lower
  have hn := idx.five
  have hp' : face 2 1 (m*7) (enter f) ≠ 0 := by
    rw [hp.face_eq]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr ha) (pow_ne_zero _ (initial_ne t))
  let w := vWeight 2 1 (enter g)
  have hw' : Bound 2 1 w (enter g) := fun _ h => weight_le_vWeight h
  apply hw'.weaken
  by_contra! hwgt
  have hh := hp.bounds.1.commutes hw' hb (by omega)
  have de := hh.degree_int (by omega) (by omega) hp'
    (face_vWeight_ne (by decide) 1 h₀)
  rw [hp.face_eq, Polynomial.natDegree_C_mul ha, Polynomial.natDegree_pow,
    initial_degree, Nat.cast_mul, Nat.cast_ofNat] at de
  have dx : (face 2 1 w (enter g)).natDegree ≤ n*7 := by
    apply face_degree_le
    intro i j h _
    have := hz _ h
    simp only [weight, zero_mul, zero_add, one_mul] at this
    omega
  have hx : (↑(face 2 1 w (enter g)).natDegree : ℤ) = w := by
    apply mul_left_cancel₀ (show (m : ℤ)*7 ≠ 0 by omega)
    linarith
  omega

theorem Profile.mate_face (hp : Profile f m t a) (ha : a ≠ 0)
    (idx : Indices m n) (hg : MvPolynomial.degreeOf 0 g = 7*n)
    (hj : IsPlanarKellerPair f g) :
    Bound 2 1 (n*7) (enter g) ∧
      ∃ b : K, b ≠ 0 ∧ face 2 1 (n*7) (enter g) =
        Polynomial.C b * initial t ^ n := by
  obtain ⟨hz, -, htip⟩ := enter_column (by have := idx.five; omega) hg
    (hp.mate_endpoint ha idx hg hj)
  have hw : 2 * (0 : ℤ) + 1 * (↑(n*7 : ℕ) : ℤ) = n * 7 := by omega
  have hne := htip.face_ne (by decide : (2 : ℤ) ≠ 0) hw
  have hm := idx.lower
  have hn := idx.five
  obtain ⟨c, -, hc⟩ := enter_jacobian hj
  have hb : Bound 2 1 2 (laurentBracket (enter f) (enter g)) := by
    rw [hc]; exact bound_xterm 2 1 1 c
  have hq := mate_bound hp ha idx hz hb
  have hh := hp.bounds.1.commutes hq hb (by omega)
  rw [hp.face_eq] at hh
  have hl := hh.unpower ha (initial_ne t) (by omega)
  have hlink : Linked (7 * 1) (7 * (n : ℤ)) (initial t) (face 2 1 (n*7) (enter g)) := by
    simpa only [mul_one, mul_comm 7 (n : ℤ)] using hl
  exact ⟨hq, Linked.integral (a := n) (hlink.cancel (by decide)) (initial_ne t) hne⟩

theorem first_chart (idx : Indices m n) (ht : t ≠ 0) (ha : a ≠ 0)
    (hp : Profile f m t a) (hq : MvPolynomial.degreeOf 0 g = 7*n)
    (hj : IsPlanarKellerPair f g) :
    ∃ (P Q : LaurentPolyY K) (b c : K), Pole m n P Q a b c t ∧
      IsPolynomialSupport P ∧ IsPolynomialSupport Q := by
  obtain ⟨c, hc, hj'⟩ := enter_jacobian hj
  obtain ⟨p₁, p₂, p₃⟩ := hp.bounds
  obtain ⟨q₂, q₃, -⟩ := enter_column (by have := idx.five; omega) hq
    (hp.mate_endpoint ha idx hq hj)
  obtain ⟨q₁, b, hb, fq⟩ := hp.mate_face ha idx hq hj
  have h : Pole m n (enter f) (enter g) a b c t :=
    ⟨⟨idx, by decide, ha, hb, initial_ne t, by rw [initial_trailing ht]; decide,
      p₁, q₁, by rw [hj']; exact bound_xterm 2 1 1 c, hp.face_eq, fq⟩,
      ht, hc, hj', p₂, q₂⟩
  obtain ⟨P, Q, H⟩ := h.clear p₃ q₃
  exact ⟨P, Q, b, c, H⟩

end
end TruthMines.JacobianF11
