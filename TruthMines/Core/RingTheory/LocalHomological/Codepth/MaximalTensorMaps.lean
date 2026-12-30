module

public import TruthMines.Core.RingTheory.LocalHomological.MaximalImage
public import TruthMines.Core.RingTheory.LocalHomological.Codepth.TensorComponents

@[expose] public noncomputable section

universe u

namespace TruthMines.Core.RingTheory.LocalHomological.Codepth

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor
open scoped TensorProduct Pointwise

variable {R : Type u} [CommRing R] [IsLocalRing R]

theorem maximalImage_whiskerLeft (H : ModuleCat.{u} R)
    {M N : ModuleCat.{u} R} {f : M ⟶ N} (hf : MaximalImage f) :
    MaximalImage (H ◁ f) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change a ⊗ₜ[R] f.hom b ∈ maximalIdeal R • (⊤ : Submodule R (H ⊗ N))
    refine Submodule.smul_induction_on (hf b) ?_ ?_
    · intro r hr y _
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro y z hy hz
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hy hz
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem maximalImage_whiskerRight (H : ModuleCat.{u} R)
    {M N : ModuleCat.{u} R} {f : M ⟶ N} (hf : MaximalImage f) :
    MaximalImage (f ▷ H) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change f.hom a ⊗ₜ[R] b ∈ maximalIdeal R • (⊤ : Submodule R (N ⊗ H))
    refine Submodule.smul_induction_on (hf a) ?_ ?_
    · intro r hr y _
      rw [← TensorProduct.smul_tmul']
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro y z hy hz
      rw [TensorProduct.add_tmul]
      exact Submodule.add_mem _ hy hz
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

end TruthMines.Core.RingTheory.LocalHomological.Codepth
