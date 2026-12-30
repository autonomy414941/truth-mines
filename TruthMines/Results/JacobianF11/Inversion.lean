module

public import TruthMines.Results.JacobianF11.LinearEdge
public import TruthMines.Results.JacobianF11.Mate


/-!
# The last change of variables and its exact Jacobian

The second inversion is made only after the opposite edge has been cleared.
In the final coordinates (X,Y), Z = X³Y + LX² + MX. The constant translation
of Z is absorbed into the two lower coefficients of the quadratic.
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianF11

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {P Q : LaurentPolyY K} {A B D E L M : K} {m n : ℕ}

def zed (L M : K) : LaurentPolyY K := X ^ 3 * Y + C L * X ^ 2 + C M * X

def rhs (A B D E L M : K) : LaurentPolyY K :=
  C E + X * (C A * zed L M ^ 2 + C B * zed L M + C D)

/-- The two cutoffs and the first component's weighted triangle.
No condition on the interior coefficients is imposed. -/
structure Reduced (m : ℕ) (P Q : LaurentPolyY K) (A B D E L M : K) : Prop where
  ha : A ≠ 0
  he : E ≠ 0
  hp : IsPolynomialSupport P
  hq : IsPolynomialSupport Q
  bp : Bound 1 0 2 P
  bq : Bound 1 0 6 Q
  tri : Bound ((m : ℤ)-1) 2 (2*m) P
  tip : Tip 0 m P
  missing : P.coeff (2,0) = 0
  jac : laurentBracket P Q = rhs A B D E L M

theorem mem_inverted {i : ℤ} {j : ℕ}
    (h : (i,j) ∈ (invPowAut 3 P).coeff.support) :
    (3 * (j : ℤ) - i, j) ∈ P.coeff.support := by
  rwa [Finsupp.mem_support_iff, ← coeff_invPowAut, ← Finsupp.mem_support_iff]

theorem inverted_poly (h : Bound 1 (-3) 0 P) : IsPolynomialSupport (invPowAut 3 P) := by
  rintro ⟨i,j⟩ hi
  have ht := h _ (mem_inverted hi)
  simp only [weight] at ht
  change 0 ≤ i
  omega

theorem inverted_cap {k : ℤ} (h : Bound (-1) 3 k P) : Bound 1 0 k (invPowAut 3 P) := by
  rintro ⟨i,j⟩ hi
  have ht := h _ (mem_inverted hi)
  simp only [weight] at ht ⊢
  omega

theorem Strip.invert (h : Strip m n P Q) (hp : Bound 1 (-3) 0 P) (hq : Bound 1 (-3) 0 Q)
    (ha : A ≠ 0) (he : E ≠ 0)
    (hj : laurentBracket (invPowAut 3 P) (invPowAut 3 Q) = rhs A B D E L M) :
    Reduced m (invPowAut 3 P) (invPowAut 3 Q) A B D E L M := by
  refine ⟨ha, he, inverted_poly hp, inverted_poly hq, inverted_cap h.capP,
    inverted_cap h.capQ, ?_, ?_, ?_, hj⟩
  · rintro ⟨i,j⟩ hi
    have hw := h.bp _ (mem_inverted hi)
    rw [h.idx.reweight] at hw
    simp only [weight] at hw ⊢
    linarith
  · unfold Tip
    rw [coeff_invPowAut, sub_zero, mul_comm 3 (m : ℤ), ← Nat.cast_ofNat (n := 3),
      ← Nat.cast_mul]
    exact h.p.tip
  rw [coeff_invPowAut]
  simpa using h.missing

private theorem invY (u v w : K) :
    invPowAut 3 (shifted u v w Y) = zed w v + C u := by
  have hy : monom 3 1 (1 : K) = X ^ 3 * Y := by
    rw [X_pow_eq_monom, Y, monom_mul_monom, mul_one]; rfl
  simp only [shifted, shearAut_Y, map_add, shearAut_monom, pow_zero, mul_one, invPowAut_monom,
    invPowAut_Y, Nat.cast_zero, mul_zero, zero_sub, neg_neg, hy, monom_x, monom_x_sq,
    ← C_eq_monom]
  unfold zed
  ring

private theorem invJ (u v w : K)
    (h : laurentBracket P Q = -(C A * Y ^ 2 + C B * Y + C D + C E * X)) :
    laurentBracket (invPowAut 3 (shifted u v w P)) (invPowAut 3 (shifted u v w Q)) =
      rhs A (2 * A * u + B) (A * u ^ 2 + B * u + D) E w v := by
  have hh : laurentBracket (shifted u v w P) (shifted u v w Q) =
      -(C A * shifted u v w Y ^ 2 + C B * shifted u v w Y + C D + C E * X) := by
    simp only [shifted, laurentBracket_shearAut, h, map_neg, map_add, map_mul, map_pow,
      shearAut_C, shearAut_X]
  have hx : monom (3-2) 0 (1 : K) = X := rfl
  have hc₂ : C (2 : K) = (2 : LaurentPolyY K) :=
    map_ofNat (algebraMap K (LaurentPolyY K)) 2
  have hcu : C (u ^ 2) = C u ^ 2 := map_pow (algebraMap K (LaurentPolyY K)) _ _
  rw [laurentBracket_invPowAut, hh, hx]
  simp only [map_neg, map_add, map_mul, map_pow, invPowAut_X, invPowAut_C, invY, rhs, C_add,
    C_mul, hc₂, hcu]
  linear_combination C E * (X_mul_XInv (K := K))

theorem Chart.reduce [CharZero K] (h : Chart m n P Q A B D E) :
    ∃ (F G : LaurentPolyY K) (b d l u : K), Reduced m F G A b d E l u := by
  obtain ⟨P', Q', _, _, hc, hp, hq⟩ := h.critical
  obtain ⟨u, v, w, hs, h₁, h₂⟩ := (hc.strip hp hq).clear
  have hj := flip_bracket hc.hp hc.hq
  rw [hc.jac, flip_parabola] at hj
  exact ⟨_, _, _, _, _, _, hs.invert h₁ h₂ h.ha h.he (invJ u v w hj)⟩

/-- All changes of coordinates starting at the original two polynomials. -/
theorem Profile.reduce [CharZero K] {f g : MvPolynomial (Fin 2) K} {a t : K}
    (hp : Profile f m t a) (hq : MvPolynomial.degreeOf 0 g = 7 * n)
    (idx : Indices m n) (ht : t ≠ 0) (ha : a ≠ 0)
    (hj : IsPlanarKellerPair f g) :
    ∃ (F G : LaurentPolyY K) (A B D E L M : K), Reduced m F G A B D E L M := by
  obtain ⟨P, Q, _, _, h, hP, hQ⟩ := first_chart idx ht ha hp hq hj
  obtain ⟨F, G, b', d, l, u, hh⟩ := (h.chart hP hQ).reduce
  exact ⟨F, G, _, b', d, _, l, u, hh⟩

end
end TruthMines.JacobianF11
