module

public import TruthMines.Results.JacobianElliptic.Level
public import TruthMines.Results.JacobianIntermediate.ChainRule

/-!
# The leading term of a tangent numerator at a linear face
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

/-- Numerator of the derivative of a Laurent quotient. -/
def numerator (P F G : LaurentPolyY K) :=
  G*laurentBracket P F-F*laurentBracket P G

theorem face_numerator (hp : Sharp r s 0 P) (hf : Sharp r s d F)
    (hg : Sharp r s j G) :
    Bound r s (d+j-(r+s)) (numerator P F G) ∧
    Polynomial.C (r:K)*face r s (d+j-(r+s)) (numerator P F G)=
      -Polynomial.C ((d-j:ℤ):K)*Polynomial.derivative (face r s 0 P)*
      face r s d F*face r s j G := by
  have h₁ := hg.lim.mul (hp.lim.bracket hf.lim)
  have h₂ := hf.lim.mul (hp.lim.bracket hg.lim)
  have e₁ := hg.lim.face_mul (hp.lim.bracket hf.lim)
  have e₂ := hf.lim.face_mul (hp.lim.bracket hg.lim)
  rw [show j+(0+d-(r+s))=d+j-(r+s) by omega] at h₁ e₁
  rw [show d+(0+j-(r+s))=d+j-(r+s) by omega] at h₂ e₂
  refine ⟨h₁.sub h₂,?_⟩
  have x := hp.lim.face_bracket hf.lim
  have y := hp.lim.face_bracket hg.lim
  simp only [Int.cast_zero,map_zero,zero_mul,zero_sub] at x y
  rw [numerator,face_sub,e₁,e₂,Int.cast_sub,map_sub]
  linear_combination face r s j G*x-face r s d F*y

theorem exact_numerator [CharZero K] (hr : 0<r) (hp : Sharp r s 0 P)
    (hl : (face r s 0 P).natDegree=1) (hf : Sharp r s d F)
    (hg : Sharp r s j G) (hd : d≠j) :
    Sharp r s (d+j-(r+s)) (numerator P F G) ∧
      (face r s (d+j-(r+s)) (numerator P F G)).natDegree=
        (face r s d F).natDegree+(face r s j G).natDegree := by
  obtain ⟨hb,he⟩ := face_numerator hp hf hg
  have h₁ : Polynomial.derivative (face r s 0 P)≠0 := by
    intro hh
    have := Polynomial.derivative_eq_zero.mp hh
    omega
  have h₂ : Polynomial.C ((d-j:ℤ):K)≠0 := Polynomial.C_ne_zero.mpr
    (by exact_mod_cast sub_ne_zero.mpr hd)
  have h₃ := mul_ne_zero (neg_ne_zero.mpr h₂) h₁
  have h₄ := mul_ne_zero h₃ hf.top
  have hn := right_ne_zero_of_mul (he.symm ▸ mul_ne_zero h₄ hg.top :
    Polynomial.C (r:K)*face r s (d+j-(r+s)) (numerator P F G)≠0)
  refine ⟨⟨hb,hn⟩,?_⟩
  have h := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_C_mul (by exact_mod_cast hr.ne'),
    Polynomial.natDegree_mul h₄ hg.top,Polynomial.natDegree_mul h₃ hf.top,
    Polynomial.natDegree_mul (neg_ne_zero.mpr h₂) h₁,Polynomial.natDegree_neg,
    Polynomial.natDegree_C,Polynomial.natDegree_derivative,hl] at h
  omega

end
end TruthMines.JacobianElliptic
