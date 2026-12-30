module

public import TruthMines.Results.JacobianElliptic.Last

/-!
# Uniqueness of a root with a larger terminal index
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate TruthMines.Core.Algebra.PlanarJacobian

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H Z T : MvPolynomial (Fin 2) K}
variable {r s d j w i l u v : ℤ} {z c : K} {A B : Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K}
variable {m n g : ℕ} {a b x y t : Plane K}
variable {D : Contact P Q} {L : Pole P Q}

open Polynomial
namespace Contact

variable [CharZero K] [IsAlgClosed K] (D : Contact P Q)

theorem larger (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (hz : 0<(D.init T).rootMultiplicity z) : D.wt P<D.index T z := by
  have h := mul_le_mul_of_nonneg_left (show (1:ℤ)≤(D.init T).rootMultiplicity z by omega) D.first.le
  rw [mul_one] at h
  have := D.height_pos f
  unfold index
  omega

theorem marked (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (hz : (D.init P).IsRoot z) (ht : 0<(D.init T).rootMultiplicity z) :
    (derivative^[(D.init P).natDegree-1] (D.init P)).eval z=0 := by
  by_contra hn
  obtain ⟨L,p⟩ := D.follow hz
  have h₁ := D.jet_dvd p f _ hn
  rw [Nat.cast_sub D.varying,Nat.cast_one] at h₁
  have h₂ := dvd_sub (D.last_dvd f hz) h₁
  rw [← sub_mul,sub_sub_cancel,one_mul] at h₂
  exact (D.larger f ht).not_ge (Int.le_of_dvd D.first h₂)

theorem unique_mark (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (ht : 0<(D.init T).rootMultiplicity 0)
    (hz : (D.init P).IsRoot z) (hne : z≠0) : (D.init T).rootMultiplicity z=0 := by
  by_contra hn
  apply hne
  apply linear_zero _ (D.marked f D.origin ht) (D.marked f hz (Nat.pos_of_ne_zero hn))
  rw [iterated_degree]
  have := D.varying
  omega

theorem height_dvd (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (ha : 2≤(D.init P).natDegree) : D.height T ∣ D.wt P := by
  let U := (D.init P).derivative.derivative
  have hu : U≠0 := by
    intro e
    have h := derivative_eq_zero.mp e
    rw [natDegree_derivative] at h
    omega
  obtain ⟨z,hz⟩ := JacobianConsecutive.missing_order (F:=U) (G:=D.init P)
    (by unfold U;rw [natDegree_derivative,natDegree_derivative];omega)
  have hr := (rootMultiplicity_pos'.mp (Nat.zero_le _ |>.trans_lt hz)).2
  have en : U.eval z≠0 := by
    intro e
    rw [D.simple hr] at hz
    have h := rootMultiplicity_pos'.mpr ⟨hu,show U.IsRoot z from e⟩
    omega
  obtain ⟨L,p⟩ := D.follow hr
  have hd := D.jet_dvd p f 2 en
  norm_num at hd
  have hz' : (D.init T).rootMultiplicity z=0 := by
    by_contra hn
    exact (D.larger f (Nat.pos_of_ne_zero hn)).not_ge (Int.le_of_dvd D.first hd)
  rw [index,hz',Nat.cast_zero,mul_zero,add_zero] at hd
  exact hd

end Contact

end
end TruthMines.JacobianElliptic
