module

public import TruthMines.Results.JacobianElliptic.Strict
public import TruthMines.Results.JacobianElliptic.Balanced
public import TruthMines.Results.JacobianElliptic.Top
public import TruthMines.Results.JacobianIntermediate.Crossing

/-!
# The contact face between the terminal and total-degree weights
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

/-- Positive contact weights, a distinguished root, and an upper weight
which still measures total degree. -/
structure Contact (P Q : MvPolynomial (Fin 2) K) extends Chart K where
  keller : IsPlanarKellerPair P Q
  pair : Pair 2 3 (f P) (f Q)
  first : 0<toChart.wt P
  second : 0<toChart.wt Q
  level : r+s=toChart.wt P+toChart.wt Q
  varying : 0<(toChart.init P).natDegree
  origin : (toChart.init P).IsRoot 0
  balance : toChart.wt P*(toChart.init Q).natDegree=toChart.wt Q*(toChart.init P).natDegree
  top : ℤ
  scale : ℤ
  positive : 0<scale
  cap : s≤r*top
  upper : ∀ {F : MvPolynomial (Fin 2) K}, F≠0 → Sharp 1 top (scale*F.totalDegree) (f F)
  Z : MvPolynomial (Fin 2) K
  high : 0<toChart.wt Z
  constant : (toChart.init Z).natDegree=0

namespace Contact
variable (D : Contact P Q)

include D in
theorem pn : P≠0 := by simpa using fiber_ne D.keller 0

include D in
theorem qn : Q≠0 := fun e => D.second.ne' (by simp [Chart.wt,e,vWeight])

theorem zn : D.Z≠0 := fun e => D.high.ne' (by
  change vWeight _ _ (D.f D.Z)=0
  rw [e,map_zero];simp [vWeight])

theorem regular [CharZero K] (hz : (D.init P).IsRoot z) :
    (Polynomial.derivative (D.init P)).eval z≠0 ∧ (D.init Q).eval z≠0 :=
  root_regular D.pair (D.sharp D.pn) (D.sharp D.qn) D.pos D.level hz

theorem simple [CharZero K] (hz : (D.init P).IsRoot z) :
    (D.init P).rootMultiplicity z=1 := by
  have h := derivative_order (Polynomial.rootMultiplicity_pos'.mpr ⟨D.init_ne D.pn,hz⟩)
  rw [Polynomial.rootMultiplicity_eq_zero (show ¬(D.init P).derivative.IsRoot z from
    (D.regular hz).1),zero_add] at h
  exact h.symm

end Contact

end
end TruthMines.JacobianElliptic
