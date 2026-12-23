module

public import TruthMines.OddTrace.Pull
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Trace.Basic

/-!
# Transfer of rational differential forms by trace

Along a finite separable extension, Kähler differentials and their
exterior algebra commute with extension of scalars. Apply the field
trace to the scalar factor and leave the exterior algebra unchanged.
The resulting linear map sends a multiple of a pulled-back two-form
to the trace of the multiple times the original form.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Transfer

open KaehlerDifferential
open scoped TensorProduct

variable (F L : Type*) [Field F] [Field L] [CharZero F] [CharZero L] [Algebra F L]
  [Algebra.FormallyEtale F L]

def expand : Forms L →ₐ[L] L ⊗[F] Forms F :=
  (ExteriorAlgebra.baseChangeEquiv F Ω[F⁄ℚ] L).symm.toAlgHom.comp
    (ExteriorAlgebra.map (tensorKaehlerEquivOfFormallyEtale ℚ F L).symm.toLinearMap)

theorem expand_d (x : F) :
    expand F L (ExteriorAlgebra.ι L (D ℚ L (algebraMap F L x))) =
      1 ⊗ₜ[F] ExteriorAlgebra.ι F (D ℚ F x) := by
  rw [expand,AlgHom.comp_apply,ExteriorAlgebra.map_apply_ι,LinearEquiv.coe_coe,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  exact ExteriorAlgebra.baseChangeEquiv_symm_apply _ _ _ _ _

theorem expand_wedge (x y : F) :
    expand F L (pull F L (wedge x y)) = 1 ⊗ₜ[F] wedge x y := by
  rw [pull_wedge,wedge,map_mul,expand_d,expand_d,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,wedge]

theorem expand_volume {g j : F} (a : Surface g j) (s : F) :
    expand F L (pull F L (twoForm s a)) = 1 ⊗ₜ[F] twoForm s a := by
  rw [twoForm,map_smul,← IsScalarTower.algebraMap_smul L,map_smul,expand_wedge,
    TensorProduct.smul_tmul',smul_eq_mul,mul_one,TensorProduct.tmul_smul,
    TensorProduct.smul_tmul',Algebra.smul_def,mul_one]

def traceForm : Forms L →ₗ[F] Forms F :=
  (TensorProduct.lid F (Forms F)).toLinearMap.comp
    ((TensorProduct.map (Algebra.trace F L) (LinearMap.id : Forms F →ₗ[F] Forms F)).comp
      ((expand F L).toLinearMap.restrictScalars F))

theorem trace_volume {g j : F} (a : Surface g j) (s : F) (c : L) :
    traceForm F L (c • pull F L (twoForm s a)) =
      Algebra.trace F L c • twoForm s a := by
  change TensorProduct.lid F (Forms F)
    (TensorProduct.map (Algebra.trace F L) LinearMap.id
      (expand F L (c • pull F L (twoForm s a)))) = _
  rw [map_smul,expand_volume,TensorProduct.smul_tmul',smul_eq_mul,mul_one,
    TensorProduct.map_tmul,LinearMap.id_apply,TensorProduct.lid_tmul]

omit [Algebra.FormallyEtale F L] [CharZero L] in
theorem etale_of_degree (h : Module.finrank F L = 2) : Algebra.FormallyEtale F L := by
  have : Module.Finite F L := Module.finite_of_finrank_pos (by rw [h];decide)
  exact Algebra.FormallyEtale.of_isSeparable F L

end Transfer

end Twist

end

end TruthMines.OddTrace
