module

public import TruthMines.Results.JacobianDoubleGap.Advance

/-!
# Correcting the transverse terms of the first residual
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}
variable {t z i j l n e f : ℤ} {T Y U V : LaurentPolyY K} {x y : RatY K}

variable [CharZero K]

theorem AtPole.correct (h : AtPole m r s u v d D L i a b l I J P Q T F x) {c : K}
    (hz : Bound r s d Z) (hz' : Bound u v D Z)
    (hc : c≠0) (fz : face r s d Z=Polynomial.C c * Polynomial.X)
    (hk : 0<k) (ha : Above r s u v (m*d-k) L (diff I P Z)) :
    ∃ Y, Bound r s (d-k) Y ∧ Bound u v D Y ∧
      Band r s u v (m*d) L k (m-2) (diff I P (Z+Y)) := by
  have hm := h.hm
  let n := m-1
  have hn : n+1=m := by omega
  have hd : I.derivative.natDegree=n+1 := h.degree.trans hn.symm
  have hv : I.derivative.coeff (n+1) ≠ 0 := by
    rw [← hd,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr fun he => by rw [he,Polynomial.natDegree_zero] at hd;omega
  let e := grad I.derivative.coeff n * c^n
  have he : e≠0 := mul_ne_zero (grad_nonzero hv) (pow_ne_zero _ hc)
  have ho : Bound u v (m*D) (diff I P Z) :=
    h.hp'.sub (subAt_bound hz' h.hD.le h.degree.le)
  have wt : r*(n*i)+s*n = n*d := by linear_combination (n:ℤ)*h.vi
  have wt' : u*(n*i)+v*n = n*D := by linear_combination (n:ℤ)*h.vi'
  have hn' : (m:ℤ)=n+1 := by omega
  obtain ⟨Y,hy,hy',hyc⟩ := divide_layer ho he (n*i) n r s (m*d-k)
  rw [wt,show (m:ℤ)*d-k-n*d=d-k by rw [hn'];ring] at hy
  rw [wt',show (m:ℤ)*D-n*D=D by rw [hn'];ring] at hy'
  have h₁ : Bound r s d (Z+Y) := hz.add (hy.weaken (by omega))
  refine ⟨Y,hy,hy',h.hp.sub (subAt_bound h₁ h.hd.le h.degree.le),?_⟩
  have h₂ : diff I P (Z+Y)=diff I P Z -
      (val (n+1) I.derivative.coeff (Z+Y)-val (n+1) I.derivative.coeff Z) := by
    rw [diff,diff,subAt_val _ hd.le,subAt_val _ hd.le];ring
  have hp : Cap r s (m*d-k) (m-2) (diff I P (Z+Y)) := by
    rw [show (m:ℤ)-2=n-1 by omega]
    apply cap_replace h.hr.ne' hyc
    have ht := shift_top hz hy (by omega) h.hd n I.derivative.coeff
    rw [fz,mul_pow,← map_pow,← mul_assoc,← map_mul] at ht
    have fm := (bound_monom r s (n*i) n e).face_mul hy
    rw [face_monom,wt] at fm
    rw [show (m:ℤ)*d-k=n*d+(d-k) by rw [hn'];ring,h₂,face_sub,ht,face_sub,fm]
  rintro ⟨x,y⟩ hh hw
  rcases hw.eq_or_lt with hw|hw
  · exact .inr ⟨hw.symm,hp _ hh hw.symm⟩
  have ht := val_shift hz hy (by omega) h.hd.le (n+1) I.derivative.coeff
  change m*d-k < r*x+s*y at hw
  rw [Finsupp.mem_support_iff,h₂,coeff_sub,coeff_absent ht (by rw [hn];linarith :
    ((↑(n+1:ℕ):ℤ)-1)*d+(d-k)<r*x+s*y),sub_zero] at hh
  exact .inl (ha (x,y) (Finsupp.mem_support_iff.mpr hh) hw)

end
end TruthMines.JacobianDoubleGap
