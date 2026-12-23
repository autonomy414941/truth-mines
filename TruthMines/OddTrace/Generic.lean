module

public import TruthMines.OddTrace.Forms
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Nonvanishing at the generic point

Use two independent coordinates over the rationals. In any formally
étale field above their polynomial ring, their Kähler differentials
form a basis. Contraction with the first coordinate of the dual basis
detects their exterior product.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

open KaehlerDifferential Module

abbrev PlaneRing := MvPolynomial (Fin 2) ℚ

section
variable (k : Type*) [Field k] [CharZero k] [Algebra PlaneRing k]
  [IsScalarTower ℚ PlaneRing k] [Algebra.FormallyEtale PlaneRing k]

def var (i : Fin 2) : k :=
  algebraMap PlaneRing k (MvPolynomial.X i)

def basis : Basis (Fin 2) k Ω[k⁄ℚ] :=
  ((mvPolynomialBasis ℚ (Fin 2)).baseChange k).map
    (tensorKaehlerEquivOfFormallyEtale ℚ PlaneRing k)

theorem basis_eq (i : Fin 2) : basis k i = D ℚ k (var k i) := by
  have hv : mvPolynomialBasis ℚ (Fin 2) i = D ℚ PlaneRing (MvPolynomial.X i) := by
    apply (mvPolynomialBasis ℚ (Fin 2)).repr.injective
    rw [Basis.repr_self,mvPolynomialBasis_repr_D_X]
  rw [basis,Basis.map_apply,Basis.baseChange_apply,hv,var]
  exact ((tensorKaehlerEquivOfFormallyEtale ℚ PlaneRing k).symm_apply_eq.mp
    (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ℚ PlaneRing k
      (MvPolynomial.X i))).symm

theorem wedge_ne : wedge (var k 0) (var k 1) ≠ 0 := by
  rw [wedge,← basis_eq,← basis_eq]
  intro e
  let l : Dual k Ω[k⁄ℚ] := (basis k).coord 0
  have h₀ : l (basis k 0) = 1 := by simp [l]
  have h₁ : l (basis k 1) = 0 := by simp [l]
  have hz := congrArg (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k Ω[k⁄ℚ])) l) e
  unfold ExteriorAlgebra.ι at hz
  rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι,h₀,h₁,
    one_smul,map_zero (algebraMap k _),mul_zero,sub_zero] at hz
  simp only [map_zero] at hz
  exact (basis k).ne_zero 1 ((ExteriorAlgebra.ι_eq_zero_iff (R := k) _).mp hz)

end

end Twist

end

end TruthMines.OddTrace
