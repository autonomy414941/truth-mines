module

public import TruthMines.Results.JacobianElliptic.Above
public import TruthMines.Results.JacobianElliptic.Equality

/-!
# The transverse degrees at the first contact are proportional
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

theorem proportional [CharZero K] (hr : 0<r) (hl : s<r*i)
    (hp : Sharp r s d P) (hq : Sharp r s j Q)
    (hd : 0<d) (hj : 0<j) (he : r+s=d+j)
    (hn : 0<(face r s d P).natDegree) (hm : 0 < n)
    (h : (n:ℤ)*d=(m:ℤ)*j) (ht : vWeight 1 i (P^n)=vWeight 1 i (Q^m))
    (hk : Pair 2 3 P Q) :
    d*(face r s j Q).natDegree=j*(face r s d P).natDegree := by
  rcases top_ratio hk hp hq hn hj with hh|hh
  · exact hh
  obtain ⟨u,v,hu,hu',hv,hv'⟩ := perturb hr hl hp hq hn hh.2 hm h
  obtain ⟨x,y,w,hx,hy,_,h₁,h₂,h₃⟩ := approach_up hu hv (pow_ne_zero _ hq.ne)
    (pow_ne_zero _ hp.ne) hv' ht.le
  have hxy : x*s<r*y := by
    apply lt_of_mul_lt_mul_left _ hu.le
    linarith only [mul_lt_mul_of_pos_left hu' hx,mul_lt_mul_of_pos_left hy hr]
  have hp' := sharp_exact hx.ne' y hp.ne
  have hq' := sharp_exact hx.ne' y hq.ne
  obtain ⟨heq,heq'⟩ := power_level hk hp' hq' (higher_pos hr hx hxy.le hp hd)
    (higher_pos hr hx hxy.le hq hj) h₂ h₁ h₃.ne
  exact ((strict_above hr hxy hp hq he hn hp' hq' hm h heq).ne heq').elim

end
end TruthMines.JacobianElliptic
