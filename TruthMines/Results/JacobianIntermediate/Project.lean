module

public import TruthMines.Results.JacobianIntermediate.Field
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Coefficient projection preserving a specified nonzero denominator
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {E : Type*} [Field E] [Algebra K E]
variable {P Q H F G : MvPolynomial (Fin 2) K} {x y : Plane K}
variable {U V : MvPolynomial (Fin 2) E} {u v : Plane E}

/-- Scalar extension of a polynomial. -/
abbrev extend (E : Type*) [Field E] [Algebra K E] :
    MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) E :=
  MvPolynomial.map (algebraMap K E)

/-- Coefficientwise projection. No multiplicativity of the functional
on the larger constant field is required. -/
def project (φ : E →ₗ[K] K) :
    MvPolynomial (Fin 2) E →+ MvPolynomial (Fin 2) K where
  toFun S := AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange φ (map_zero _) (AddMonoidAlgebra.coeff S))
  map_zero' := by ext m;exact map_zero φ
  map_add' S T := by
    ext m
    change φ ((S+T).coeff m)=_
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add,AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]
    rfl

theorem project_coeff (φ : E →ₗ[K] K) (S : MvPolynomial (Fin 2) E) (m : Fin 2 →₀ ℕ) :
    (project φ S).coeff m=φ (S.coeff m) := rfl

theorem project_nonzero (K : Type*) [Field K] [Algebra K E] (hn : U≠0) :
    ∃ φ : E →ₗ[K] K, project φ U≠0 := by
  let b := Module.Free.chooseBasis K E
  by_contra! h
  apply hn
  ext m
  apply b.ext_elem_iff.mpr
  intro i
  rw [← Module.Basis.coord_apply,← Module.Basis.coord_apply,← project_coeff,h]
  simp

theorem project_mul (φ : E →ₗ[K] K) (F : MvPolynomial (Fin 2) K)
    (U : MvPolynomial (Fin 2) E) :
    project φ (extend E F*U)=F*project φ U := by
  ext m
  rw [project_coeff,MvPolynomial.coeff_mul,MvPolynomial.coeff_mul,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [extend,MvPolynomial.coeff_map,project_coeff,← Algebra.smul_def,map_smul,smul_eq_mul]

theorem project_C (φ : E →ₗ[K] K) (a : E) :
    project φ (MvPolynomial.C a)=MvPolynomial.C (φ a) := by
  ext m
  rw [project_coeff,MvPolynomial.coeff_C,MvPolynomial.coeff_C]
  split <;> simp

theorem project_scale (φ : E →ₗ[K] K) (a : E) (U : MvPolynomial (Fin 2) E) :
    project φ (MvPolynomial.C a*U)=project (φ.comp (LinearMap.mul K E a)) U := by
  ext m
  rw [project_coeff,MvPolynomial.coeff_C_mul,project_coeff]
  rfl

end
end TruthMines.JacobianIntermediate
