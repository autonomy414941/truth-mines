module

public import TruthMines.Results.JacobianIntermediate.Detect

/-!
# Polynomials supported on finitely many fibers
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {A B : Polynomial K} {z c : K}

/-- Supported on fibers of P. When P is a Keller coordinate, evaluation
at P is injective, so every such polynomial is nonzero. -/
def Vertical (P F : MvPolynomial (Fin 2) K) : Prop :=
  ∃ B : Polynomial K, B≠0 ∧ F ∣ Polynomial.aeval P B

theorem vertical_base (P : MvPolynomial (Fin 2) K) (hb : B≠0) :
    Vertical P (Polynomial.aeval P B) := ⟨_,hb,dvd_refl _⟩

theorem Vertical.of_dvd (hv : Vertical P G) (hd : F ∣ G) : Vertical P F := by
  obtain ⟨B,hb,he⟩ := hv
  exact ⟨_,hb,hd.trans he⟩

theorem Vertical.mul (hf : Vertical P F) (hg : Vertical P G) : Vertical P (F*G) := by
  obtain ⟨A,ha,he⟩ := hf
  obtain ⟨B,hb,hd⟩ := hg
  exact ⟨_,mul_ne_zero ha hb,by rw [map_mul];exact mul_dvd_mul he hd⟩

theorem Vertical.pow (hf : Vertical P F) (n : ℕ) : Vertical P (F^n) := by
  obtain ⟨A,ha,he⟩ := hf
  exact ⟨_,pow_ne_zero n ha,by rw [map_pow];exact pow_dvd_pow_of_dvd he _⟩

theorem vertical_unit (P : MvPolynomial (Fin 2) K) (hf : IsUnit F) : Vertical P F :=
  ⟨1,one_ne_zero,hf.dvd⟩

theorem vertical_C (P : MvPolynomial (Fin 2) K) (hc : c≠0) :
    Vertical P (MvPolynomial.C c) :=
  vertical_unit P ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)

variable [IsAlgClosed K]

private theorem prime_in_fiber {B : Polynomial K} (hp : Prime E) (hb : B≠0)
    (hd : E ∣ Polynomial.aeval P B) : ∃ c : K, E ∣ P-MvPolynomial.C c := by
  by_cases h : B.natDegree=0
  · obtain ⟨a,rfl⟩ := Polynomial.natDegree_eq_zero.mp h
    rw [Polynomial.aeval_C,MvPolynomial.algebraMap_eq] at hd
    have hu := (isUnit_iff_ne_zero.mpr (Polynomial.C_ne_zero.mp hb)).map
      (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
    exact (hp.not_isUnit (isUnit_of_dvd_one (hd.trans hu.dvd))).elim
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root B
    (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)).ne'
  obtain ⟨B',he⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hn : B'≠0 := right_ne_zero_of_mul (he ▸ hb)
  rw [he,map_mul,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,MvPolynomial.algebraMap_eq] at hd
  rcases hp.dvd_or_dvd hd with ha|ha
  · exact ⟨a,ha⟩
  exact prime_in_fiber hp hn ha
termination_by B.natDegree
decreasing_by
  rw [he,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hn,
    Polynomial.natDegree_X_sub_C]
  omega

theorem Vertical.component (hv : Vertical P E) (hi : Irreducible E) :
    ∃ c : K, E ∣ P-MvPolynomial.C c := by
  obtain ⟨B,hb,hd⟩ := hv
  exact prime_in_fiber hi.prime hb hd

end
end TruthMines.JacobianIntermediate
