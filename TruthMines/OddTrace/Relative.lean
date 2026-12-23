module

public import TruthMines.OddTrace.Generic

/-!
# Nonvanishing after passage to relative differentials

The period family has coefficients in the full base field. We
detect nonvanishing over this field by mapping absolute forms
to relative forms and contracting with a coordinate functional.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Relative

open KaehlerDifferential Module

variable (F : Type*) [Field F]

abbrev Plane (F : Type*) [Field F] := MvPolynomial (Fin 2) F

abbrev Rel (F k : Type*) [Field F] [Field k] [Algebra F k] :=
  ExteriorAlgebra k Ω[k⁄F]

variable {k : Type*} [Field k] [Algebra F k]

def exterior [CharZero F] [CharZero k] : Forms k →ₐ[k] Rel F k :=
  ExteriorAlgebra.map (KaehlerDifferential.map ℚ F k k)

def tangent (x s : k) : Rel F k :=
  ExteriorAlgebra.ι k (D F k x) * ExteriorAlgebra.ι k (D F k s)

theorem relative [CharZero F] [CharZero k] (x s : k) :
    exterior F (wedge x s) = tangent F x s := by
  rw [exterior,wedge,tangent,map_mul,ExteriorAlgebra.map_apply_ι,
    ExteriorAlgebra.map_apply_ι,KaehlerDifferential.map_D,KaehlerDifferential.map_D]
  rfl

section
variable (L : Type*) [Field L] [Algebra F L] [Algebra (Plane F) L]
  [IsScalarTower F (Plane F) L] [Algebra.FormallyEtale (Plane F) L]

def var (i : Fin 2) : L :=
  algebraMap (Plane F) L (MvPolynomial.X i)

def basis : Basis (Fin 2) L Ω[L⁄F] :=
  ((mvPolynomialBasis F (Fin 2)).baseChange L).map
    (tensorKaehlerEquivOfFormallyEtale F (Plane F) L)

theorem basis_eq (i : Fin 2) : basis F L i = D F L (var F L i) := by
  have hv : mvPolynomialBasis F (Fin 2) i = D F (Plane F) (MvPolynomial.X i) := by
    apply (mvPolynomialBasis F (Fin 2)).repr.injective
    rw [Basis.repr_self,mvPolynomialBasis_repr_D_X]
  rw [basis,Basis.map_apply,Basis.baseChange_apply,hv,var]
  exact ((tensorKaehlerEquivOfFormallyEtale F (Plane F) L).symm_apply_eq.mp
    (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap F (Plane F) L
      (MvPolynomial.X i))).symm

theorem tangent_ne : tangent F (var F L 0) (var F L 1) ≠ 0 := by
  rw [tangent,← basis_eq,← basis_eq]
  intro e
  let l : Dual L Ω[L⁄F] := (basis F L).coord 0
  have h₀ : l (basis F L 0) = 1 := by simp [l]
  have h₁ : l (basis F L 1) = 0 := by simp [l]
  have hz := congrArg (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm L Ω[L⁄F])) l) e
  unfold ExteriorAlgebra.ι at hz
  rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι,h₀,h₁,
    one_smul,map_zero (algebraMap L _),mul_zero,sub_zero] at hz
  simp only [map_zero] at hz
  exact (basis F L).ne_zero 1 ((ExteriorAlgebra.ι_eq_zero_iff (R := L) _).mp hz)

end

end Relative

end Twist

end

end TruthMines.OddTrace
