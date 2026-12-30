module

public import TruthMines.Results.JacobianIntermediate.Moment

/-!
# The obstruction for two poles of arbitrary orders
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}

variable [CharZero K] [IsAlgClosed K]

/-- The moment is vertical by differentiation. Its ratio to the
denominator is vertical too, and has the weight of Q but constant
initial ratio in every detecting chart. -/
theorem two_poles (h : IsPlanarKellerPair P Q) (hf : F≠0) (hg : G≠0)
    (vf : Vertical P F) (vg : Vertical P G) (hb : B≠0)
    (hm : 0<m) (hn : 0<n) (ht : A (m+n)≠0) (ho : A 0≠0)
    (he : Polynomial.aeval P B * Q * F^m * G^n = form P A (m+n) F G) :
    False := by
  obtain ⟨L⟩ := has_lens h
  obtain ⟨c,hc⟩ := id h
  let S := form P (moment m A) (m+n) F G
  let V := Polynomial.aeval P B * F^m * G^n
  have hs : S ∣ MvPolynomial.C (c:K) * Polynomial.aeval P B * F^(m+1)*G^(n+1) := by
    rw [moment_identity hc he]
    exact dvd_mul_left _ _
  have vb := vertical_base P hb
  have vs : Vertical P S :=
    ((((vertical_C P c.ne_zero).mul vb).mul (vf.pow _)).mul (vg.pow _)).of_dvd hs
  have ns := ne_zero_of_dvd_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (MvPolynomial.C_ne_zero.mpr c.ne_zero) (L.base_ne hb))
    (pow_ne_zero _ hf)) (pow_ne_zero _ hg)) hs
  have nv : V≠0 := mul_ne_zero (mul_ne_zero (L.base_ne hb) (pow_ne_zero _ hf)) (pow_ne_zero _ hg)
  have hV : form P A (m+n) F G=Q*V := by rw [← he];unfold V;ring
  apply vertical_obstruction h ns nv vs ((vb.mul (vf.pow m)).mul (vg.pow n))
  intro X
  obtain ⟨hw,a,ha,h₁⟩ := X.moment_face hf hg hb hm hn ht ho he
  rw [hV,X.wt_mul X.q_ne nv,X.q_wt] at hw
  rw [hV,X.init_mul X.q_ne nv] at h₁
  obtain ⟨b,hb',hq⟩ := X.q_initial
  refine ⟨?_,a*b,mul_ne_zero ha hb',?_⟩
  · change X.wt V < X.wt (form P (moment m A) (m+n) F G)
    rw [hw]
    exact lt_add_of_pos_left _ X.pole
  rw [hq,← mul_assoc,← map_mul] at h₁
  exact h₁

end
end TruthMines.JacobianIntermediate
