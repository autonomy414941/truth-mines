module

public import TruthMines.Results.JacobianElliptic.Visible
public import TruthMines.Results.JacobianElliptic.Level

/-!
# The initial weight is strictly above Jacobian contact
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H Z T : MvPolynomial (Fin 2) K}
variable {r s d j w i l u v : ℤ} {z c : K} {A B : Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K}

theorem upper_strict (h : IsPlanarKellerPair P Q) (L : Pole P Q)
    (hn : 2<P.totalDegree+Q.totalDegree) :
    1+L.t<L.a*P.totalDegree+L.a*Q.totalDegree := by
  obtain ⟨c,hc,he⟩ := preserves_of_pair h L.constants L.pair
  have hp : Pair 2 3 (L.f (MvPolynomial.X 0)) (L.f (MvPolynomial.X 1)) := by
    refine ⟨L.pair.idx,c,hc,?_⟩
    rw [he]
    simp [jacobianBracket,MvPolynomial.pderiv_X]
  have hu := bracket_floor hp (L.upper (MvPolynomial.X_ne_zero _))
    (L.upper (MvPolynomial.X_ne_zero _))
  rw [MvPolynomial.totalDegree_X,MvPolynomial.totalDegree_X,Nat.cast_one,mul_one] at hu
  have hd : (2:ℤ)<↑P.totalDegree+↑Q.totalDegree := by omega
  linarith only [hu,mul_lt_mul_of_pos_left hd L.scale]

theorem below_upper [CharZero K] (h : IsPlanarKellerPair P Q) (L : Pole P Q)
    (hn : 2<P.totalDegree+Q.totalDegree)
    (hr : 0<r) (hs : s≤r*L.t) (he : r+s=vWeight r s (L.f P)+vWeight r s (L.f Q)) :
    s<r*L.t := by
  apply hs.lt_of_ne
  intro hh
  have hp : P≠0 := by simpa using fiber_ne h 0
  rw [hh,wt_sharp (scale_sharp hr (L.upper hp)),
    wt_sharp (scale_sharp hr (L.upper L.lens.q_ne))] at he
  linarith only [he,mul_lt_mul_of_pos_left (upper_strict h L hn) hr]

theorem visible_above {U : LaurentPolyY K}
    (hr : 0<r) (hu : 0<u) (hh : u*s<r*v) (hl : Sharp r s d U)
    (ht : Sharp u v j U) (hn : 0<(face r s d U).natDegree) :
    0<(face u v j U).rootMultiplicity 0 := by
  apply Polynomial.rootMultiplicity_pos'.mpr
  refine ⟨ht.top,?_⟩
  rw [Polynomial.IsRoot.def,← Polynomial.coeff_zero_eq_eval_zero]
  by_contra h
  obtain ⟨x,hx,hx'⟩ := top_point hl.top
  obtain ⟨y,hy,hy'⟩ := point_of_face_coeff h
  have hy₁ := hl.lim _ hy
  have hx₁ := ht.lim _ hx
  unfold weight at hy₁ hx₁ hx'
  simp only [Nat.cast_zero,mul_zero,add_zero] at hy₁ hy'
  linarith only [mul_le_mul_of_nonneg_left hy₁ hu.le,mul_le_mul_of_nonneg_left hx₁ hr.le,
    congrArg (u*·) hx',congrArg (r*·) hy',
    mul_lt_mul_of_pos_right hh (show (0:ℤ)<(face r s d U).natDegree by omega)]

end
end TruthMines.JacobianElliptic
