module

public import TruthMines.Core.RingTheory.LocalHomological.MinimalResolution
public import TruthMines.Core.RingTheory.LocalHomological.TensorSingle
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

@[expose] public noncomputable section

universe u

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory IsLocalRing
open scoped TensorProduct Pointwise

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- A homomorphism has image in the maximal-ideal multiple of its
target, the basis-free expression of the minimal-resolution condition. -/
def MaximalImage {M N : ModuleCat.{u} R} (f : M ⟶ N) : Prop :=
  ∀ x : M, f.hom x ∈ maximalIdeal R • (⊤ : Submodule R N)

theorem maximalImage_of_residueZero {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (hf : (TruthMines.Core.RingTheory.LocalHomological.FiniteMod.residueTensor (R := R)).map f = 0) :
    MaximalImage f := by
  intro x
  have hz := congrArg (fun g => g.hom ((1 : ResidueField R) ⊗ₜ[R] x)) hf
  change (1 : ResidueField R) ⊗ₜ[R] f.hom x = 0 at hz
  have hz' : (1 : R ⧸ maximalIdeal R) ⊗ₜ[R] f.hom x = 0 := hz
  apply (Submodule.Quotient.mk_eq_zero (maximalIdeal R • (⊤ : Submodule R N))).mp
  calc
    _ = TensorProduct.quotTensorEquivQuotSMul N (maximalIdeal R)
          ((1 : R ⧸ maximalIdeal R) ⊗ₜ[R] f.hom x) :=
      (TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul (maximalIdeal R) (f.hom x)).symm
    _ = 0 := by rw [hz', map_zero]

theorem maximalImage_zero (M N : ModuleCat.{u} R) : MaximalImage (0 : M ⟶ N) := by
  intro x
  exact (maximalIdeal R • (⊤ : Submodule R N)).zero_mem

theorem maximalImage_comp {M N P : ModuleCat.{u} R} {f : M ⟶ N}
    (hf : MaximalImage f) (g : N ⟶ P) : MaximalImage (f ≫ g) := by
  intro x
  change g.hom (f.hom x) ∈ maximalIdeal R • (⊤ : Submodule R P)
  refine Submodule.smul_induction_on (hf x) ?_ ?_
  · intro r hr y _
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

theorem maximalImage_precomp {M N P : ModuleCat.{u} R}
    (f : M ⟶ N) {g : N ⟶ P} (hg : MaximalImage g) : MaximalImage (f ≫ g) :=
  fun x => hg (f.hom x)

/-- A map with maximal-ideal image is killed on tensoring with a
module annihilated by the maximal ideal. -/
theorem whiskerLeft_zero_of_annihilated (H : ModuleCat.{u} R)
    {M N : ModuleCat.{u} R} (f : M ⟶ N) (hf : MaximalImage f)
    (hH : ∀ r ∈ maximalIdeal R, ∀ y : H, r • y = 0) :
    H ◁ f = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  change a ⊗ₜ[R] f.hom b = 0
  refine Submodule.smul_induction_on (hf b) ?_ ?_
  · intro r hr z _
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', hH r hr a,
      TensorProduct.zero_tmul]
  · intro y z hy hz
    rw [TensorProduct.tmul_add, hy, hz, add_zero]

/-- The residue test on the right follows from the native tensor symmetry. -/
theorem maximalImage_of_whiskerRight_residueZero {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (hf : f ▷ ModuleCat.of R (ResidueField R) = 0) : MaximalImage f := by
  apply maximalImage_of_residueZero
  change ModuleCat.of R (ResidueField R) ◁ f = 0
  exact ComplexTensor.whiskerLeft_zero_of_right f hf

end TruthMines.Core.RingTheory.LocalHomological
