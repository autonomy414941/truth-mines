module

public import TruthMines.Results.JacobianElliptic.Change
public import TruthMines.Results.JacobianElliptic.Closed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Reduced degrees of a Keller pair with an elliptic generic fiber
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

variable {K : Type*} [Field K]

/-- Suppose K(x,y) over K(P) is presented by a nonsingular Weierstrass
cubic. After lowering the mate by a polynomial in P and removing the
gcd, the first degree is 2 or 3 and the second has a nontrivial divisor
congruent to 1 modulo the first. No shear is used if P's degree does
not divide that of Q. -/
theorem reduced_degree [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    (h : IsPlanarKellerPair P Q) {a b x y : Plane K}
    (ha : a ∈ ground P) (hb : b ∈ ground P)
    (hd : 4*a^3 + 27*b^2 ≠ 0) (he : y^2 = x^3 + a*x + b)
    (hg : IntermediateField.adjoin K ({inc P, x, y} : Set (Plane K)) = ⊤) :
    ∃ B : Polynomial K, (¬ P.totalDegree ∣ Q.totalDegree → B = 0) ∧
      (Q - Polynomial.aeval P B).totalDegree ≤ Q.totalDegree ∧
      ∃ g m n : ℕ, 0 < g ∧ P.totalDegree = g*m ∧
        (Q - Polynomial.aeval P B).totalDegree = g*n ∧
        m.Coprime n ∧ (m = 2 ∨ m = 3) ∧ ∃ k : ℕ, 0 < k ∧ 1+k*m ∣ n := by
  have ht : Presents P a b := ⟨hd,x,y,he,hg⟩
  have ha' := change_ground (AlgebraicClosure K) ha
  have hb' := change_ground (AlgebraicClosure K) hb
  have ht' := change_presents (AlgebraicClosure K) ht
  have hp := excludes_linear (change_keller (AlgebraicClosure K) h) ha' hb' ht'
  rw [change_degree] at hp
  obtain ⟨B,hB,h₁,h₂⟩ := reduced_mate h hp
  have h' := subtract_base h B
  obtain ⟨g,m,n,hg',hm,hn,hc,hm',hn'⟩ := coprime_degrees h' h₂
  refine ⟨B,hB,h₁,g,m,n,hg',hm,hn,hc,?_⟩
  exact closed_case (change_keller (AlgebraicClosure K) h') ha' hb' ht'
    ((change_degree _ _).trans hm) ((change_degree _ _).trans hn) hc hm' hn'

end TruthMines.JacobianElliptic
