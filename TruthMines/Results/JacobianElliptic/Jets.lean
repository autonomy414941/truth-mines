module

public import TruthMines.Results.JacobianElliptic.Differentiate
public import TruthMines.Results.JacobianElliptic.Index

/-!
# Divisibility for each nonvanishing transverse derivative
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H Z T : MvPolynomial (Fin 2) K}
variable {r s d j w i l u v : ℤ} {z c : K} {A B : Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K}
variable {m n g : ℕ} {a b x y t : Plane K}
variable {D : Contact P Q} {L : Pole P Q}

namespace Contact
variable [CharZero K] (D : Contact P Q)

open Polynomial

theorem realize (n : ℕ) (hn : (derivative^[n]) (D.init P)≠0) :
    ∃ F : MvPolynomial (Fin 2) K, F≠0 ∧
      D.wt F=D.wt P+(n:ℤ)*(D.wt D.Z-(D.r+D.s)) ∧
      ∃ c : K, c≠0 ∧ D.init F=Polynomial.C c*(derivative^[n]) (D.init P) := by
  induction n with
  | zero => exact ⟨P,D.pn,by simp,1,one_ne_zero,by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hn ⊢
    obtain ⟨F,hf,hw,c,hc,hi⟩ := ih (fun e => hn (by rw [e,map_zero]))
    have h : (D.init F).derivative≠0 := by
      rw [hi,derivative_C_mul]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hn
    obtain ⟨G,hg,hg',a,ha,hh⟩ := D.differentiate hf h
    refine ⟨G,hg,?_,a*c,mul_ne_zero ha hc,?_⟩
    · rw [hg',hw,Nat.cast_succ];ring
    rw [hh,hi,derivative_C_mul,map_mul,mul_assoc]

theorem jet_dvd [IsAlgClosed K] (p : Leg D z L)
    (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (n : ℕ) (hn : ((derivative^[n]) (D.init P)).eval z≠0) :
    D.index T z ∣ ((n:ℤ)-1)*D.wt P := by
  have aux (i : ℕ) (h : ((derivative^[i]) (D.init P)).eval z≠0) :
      D.index T z ∣ D.wt P+(i:ℤ)*(D.wt D.Z-(D.r+D.s)) := by
    obtain ⟨F,hf,hw,c,hc,hi⟩ := D.realize i (fun e => h (by rw [e,eval_zero]))
    rw [← hw]
    exact p.divides_initial f hf (by rw [hi,eval_mul,eval_C];exact mul_ne_zero hc h)
  have h := aux 1 (D.regular p.root).1
  rw [Nat.cast_one,one_mul] at h
  convert dvd_sub (dvd_mul_of_dvd_right h (n:ℤ)) (aux n hn) using 1
  ring

end Contact

end
end TruthMines.JacobianElliptic
