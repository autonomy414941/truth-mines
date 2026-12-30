module

public import TruthMines.Results.JacobianDoubleGap.Remainder
public import TruthMines.Results.JacobianDoubleGap.Cubic

/-!
# Passing from simultaneous bounds on the strict face to the second stop
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}

theorem second_stop [CharZero K] {W U : RatY K} {b t c : K}
    (h : Terminal m r s u v d D L)
    (hf : Matches m u v D I J (inc P) (inc Q) U W)
    (hp : Bound r s (m*d) P) (hh : Bound r s d H) (hh' : Bound u v D H)
    (hb : b≠0) (fh : face r s d H=Polynomial.C b * Polynomial.X)
    (ht : t≠0) (fa : face r s (m*d) (diff I P H)=Polynomial.C t)
    (hw : Small u v 0 (W-inc H)) (hl : Small u v 0 (lowForm I (inc P) U (inc H)))
    (hc : laurentBracket P Q=C c) :
    Bound r s 0 (upper I J P Q H) := by
  have hm := h.hm
  have hi : I.derivative.natDegree=m := by rw [Polynomial.natDegree_derivative,hf.hi];omega
  have hj : I.derivative.derivative.natDegree=m-1 := by
    rw [Polynomial.natDegree_derivative,hi]
  have hj' : I.derivative.derivative≠0 := by rw [Polynomial.derivative_ne_zero,hi];omega
  have ha : Bound r s (m*d) (diff I P H) := hp.sub (subAt_bound hh h.hd.le hi.le)
  have ha' : Bound u v ((m*D-D)/2) (diff I P H) := by
    apply Small.down _ hf.hr
    rw [inc_diff,show (m:ℤ)*D-D=(m-1)*D by ring]
    exact (hf.residual_bound hw hl).2
  have hj'' : (I.derivative.derivative.natDegree:ℤ)*d=m*d-d := by
    rw [hj,Nat.cast_sub (by omega),Nat.cast_one];ring
  have hs : Bound r s (m*d-d) (subAt H I.derivative.derivative) := by
    rw [← hj'']
    exact subAt_bound hh h.hd.le le_rfl
  have hctrl : Control m r s u v d D L P H (upper I J P Q H)
      (3*subAt H I.derivative.derivative) (energy I J P H) := by
    refine ⟨h,hp,hh,hh',⟨_,hb,fh⟩,times_bound hs 3,?_,?_,?_⟩
    · have hx := (subAt_degree hh h.hd hb fh hj').1
      rw [hj''] at hx
      rw [num_eq,hs.face_scale,Polynomial.natDegree_C_mul (by norm_num : (3:K)≠0),hx,hj]
    · apply Small.down _ hf.hr
      simp only [map_sub,map_mul,map_ofNat,inc_upper,inc_energy,inc_subAt]
      rw [show (m:ℤ)*D-D=(m-1)*D by ring]
      exact hf.combine hw hl
    rw [← energy_bracket,hc]
    exact times_bound (bound_C _ _ _) 6
  exact hctrl.result ht ha fa ha' hf.hg rfl

end
end TruthMines.JacobianDoubleGap
