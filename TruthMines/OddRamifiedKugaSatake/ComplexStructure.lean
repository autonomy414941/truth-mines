module

public import TruthMines.OddRamifiedKugaSatake.BaseChange
public import TruthMines.OddRamifiedKugaSatake.HodgeHom

/-!
# The Hodge complex structure on the scalar extension

Transport left multiplication to the scalar extension of the rational
even algebra. Every descended morphism intertwines these operators
after ordinary extension of scalars.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W} {P : Frame (realForm q)} {T : Frame (realForm r)}

/-- Complex structure directly on the scalar extension of the rational space. -/
def complexStructure (P : Frame (realForm q)) : Module.End ℝ (ℝ ⊗[ℚ] even q) :=
  (scalarEquiv q).symm.toLinearMap.comp (P.J.comp (scalarEquiv q).toLinearMap)

@[simp] theorem scalarEquiv_complex (P : Frame (realForm q)) (v : ℝ ⊗[ℚ] even q) :
    scalarEquiv q (complexStructure P v) = P.J (scalarEquiv q v) :=
  (scalarEquiv q).apply_symm_apply _

theorem complexStructure_square (P : Frame (realForm q)) (v : ℝ ⊗[ℚ] even q) :
    complexStructure P (complexStructure P v) = -v := by
  apply (scalarEquiv q).injective
  rw [scalarEquiv_complex, scalarEquiv_complex, P.J_square, map_neg]

theorem HodgeHom.compatible (f : HodgeHom P T) (v : ℝ ⊗[ℚ] even q) :
    scalarEquiv r (f.rational.baseChange ℝ v) = f.realMap (scalarEquiv q v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul]
    change scalarMap r (a ⊗ₜ[ℚ] f.rational x) = f.realMap (scalarMap q (a ⊗ₜ[ℚ] x))
    rw [scalarMap_tmul, scalarMap_tmul, map_smul, f.agrees]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

/-- The rational linear map itself satisfies the Hodge morphism condition. -/
theorem HodgeHom.commutes_complex (f : HodgeHom P T) (v : ℝ ⊗[ℚ] even q) :
    f.rational.baseChange ℝ (complexStructure P v) =
      complexStructure T (f.rational.baseChange ℝ v) := by
  apply (scalarEquiv r).injective
  rw [f.compatible, scalarEquiv_complex, f.intertwines, scalarEquiv_complex, f.compatible]

end KS

end TruthMines.OddRamifiedKugaSatake
