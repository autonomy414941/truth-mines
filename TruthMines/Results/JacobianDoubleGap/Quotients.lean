module

public import TruthMines.Results.JacobianDoubleGap.Tree
public import TruthMines.Results.JacobianConsecutive.Division
public import TruthMines.Results.JacobianConsecutive.Fibers

/-!
# Two ordinary polynomial parts chosen before branching
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m b k n : ℕ} {r s u v d D i w j : ℤ}
variable {P Q H V F G R T Y Z : LaurentPolyY K}
variable {B I J : Polynomial K} {z : K}

theorem pure_cube (h : PureTop n P) : PureTop (3*n) (P^3) := by
  refine ⟨(h.reg.pow 3).weaken (by simp),(h.total.pow 3).weaken (by push_cast;omega),?_⟩
  have hn : face 1 1 n P ≠ 0 :=
    h.tip.face_ne (r:=1) (s:=1) (d:=n) (by decide) (by simp)
  have ht := Polynomial.leadingCoeff_ne_zero.mpr (pow_ne_zero 3 hn)
  rw [← Polynomial.coeff_natDegree,Polynomial.natDegree_pow,h.face,
    ← h.total.face_pow,coeff_face (i:=0) (by decide) (by push_cast;ring)] at ht
  exact ht

theorem quotients [CharZero K] (hp : PureTop (m*b) P) (hm : 0<m*b) (hq : Regular Q) :
    ∃ V H, Regular V ∧ Regular H ∧ ShortBoth m b 1 1 b P Q V H := by
  have ht : PureTop (m*b-1) (pderivY P) :=
    PureTop.deriv (by rw [Nat.sub_add_cancel hm];exact hp)
  have hv : Regular (pderivY Q) := (dy_limit hq).weaken (by decide)
  have hc : Regular (cross P Q) :=
    (regular_mul ht.reg ((dy_limit hv).weaken (by decide))).sub
      (regular_mul hv ((dy_limit ht.reg).weaken (by decide)))
  obtain ⟨V,R,he,hv',_,hr⟩ := ht.divide hv
  obtain ⟨H,S,hg,hh,_,hs⟩ := (pure_cube ht).divide hc
  have h₁ : defect P Q V=R := by rw [defect,he];ring
  have h₂ : remainder₂ P Q H=S := by rw [remainder₂,hg];ring
  rw [Nat.cast_sub hm,Nat.cast_mul,Nat.cast_one] at hr
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hm,Nat.cast_mul,Nat.cast_one] at hs
  refine ⟨V,H,hv',hh,?_,?_⟩
  · rw [h₁]
    exact short_at_start hr
  rw [h₂]
  exact short_at_start hs

theorem commute [CharZero K] (hp : PureTop (m*b) P) (hm : 0<m*b)
    (hf : Regular F) (h : Outgoing m b 1 1 b P F) :
    laurentBracket P F=0 := by
  apply hp.dependent hm
  intro c n
  obtain ⟨G,R,he,_,hr,hs⟩ := (hp.fiber hm c).divide ((hf.pow n).weaken (by rw [mul_zero]))
  refine ⟨R,⟨G,by rw [he,add_sub_cancel_right]⟩,hr,?_⟩
  rw [Nat.cast_mul] at hs ⊢
  exact h he (short_at_start hs)

end
end TruthMines.JacobianDoubleGap
