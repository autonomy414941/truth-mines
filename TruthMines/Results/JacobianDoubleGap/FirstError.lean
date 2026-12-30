module

public import TruthMines.Results.JacobianDoubleGap.Local

/-!
# Approximation of the first derivative quotient at a positive stop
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

/-- The high part of the error in the first quotient is controlled
by the square of the residual already constructed. -/
theorem AtPole.first_error (h : AtPole m r s u v d D L i a b l I J P Q T F x)
    (g : LocalJet m r s u v d D L a l (m*d+d) I J P Q T F Z) :
    Above r s u v (m*d-s) (2*L+D-v)
      (defect P Q (P*Z-subAt Z I)) := by
  have hd := h.hd
  have hm := h.hm
  have hmd : 0<(m:ℤ)*d := mul_pos (by omega) hd
  have hs : Bound r s (m*d) (upper I J P Q Z) :=
    (g.hs (by omega)).weaken (by omega)
  have hg : Bound r s (m*d-s) (subAt Z (extra I J)*pderivY Z) := by
    apply ((subAt_bound g.hz h.hd.le h.hg).mul (dy_limit g.hz)).weaken
    rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
    linarith
  have ha : Bound r s (m*d) (diff I P Z) :=
    h.hp.sub (subAt_bound g.hz h.hd.le h.degree.le)
  have hh : 2*defect P Q (P*Z-subAt Z I) =
      (pderivY (upper I J P Q Z)+subAt Z (extra I J)*pderivY Z)+
        diff I P Z*diff I P Z*pderivY Z := by rw [defect,upper_dy];ring
  intro p hp hw
  have hi : p ∈ (2*defect P Q (P*Z-subAt Z I)).coeff.support := by
    rw [num_eq,Finsupp.mem_support_iff,coeff_C_mul]
    exact mul_ne_zero (by norm_num) (Finsupp.mem_support_iff.mp hp)
  have hx : (pderivY (upper I J P Q Z)+subAt Z (extra I J)*pderivY Z).coeff p=0 :=
    coeff_absent ((dy_limit hs).add hg) (show _ < r*p.1+s*p.2 from hw)
  rw [hh,Finsupp.mem_support_iff,coeff_add,hx,zero_add,← Finsupp.mem_support_iff] at hi
  obtain ⟨y,hy,z,hz,rfl,_⟩ := exists_add_of_mem_support_mul hi
  obtain ⟨p₁,hp₁,q,hq,rfl,_⟩ := exists_add_of_mem_support_mul hy
  rw [weight_add,weight_add] at hw ⊢
  have bw := dy_limit g.hz z hz
  have bo := dy_limit g.hz' z hz
  have bp := ha _ hp₁
  have bq := ha _ hq
  have ap := g.ha _ hp₁ (by omega)
  have aq := g.ha _ hq (by omega)
  omega

theorem AtPole.second_error (h : AtPole m r s u v d D L i a b l I J P Q T F x)
    (g : LocalJet m r s u v d D L a l (m*d+d) I J P Q T F Z) :
    Above r s u v (a-m*d) (L-(m*D-D)+b) (F-Z*T) := by
  obtain ⟨c,hc,fz⟩ := g.fz
  exact h.final_delta g.hz g.hz' hc fz g.hn (by
    rw [show -d=(m:ℤ)*d-(m*d+d) by ring];exact g.ha)

end
end TruthMines.JacobianDoubleGap
