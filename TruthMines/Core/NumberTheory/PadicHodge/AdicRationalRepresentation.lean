module

public import Mathlib.RepresentationTheory.Continuous.TopRep
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Extension of adic scalars on genuine representations

For any integral adic representation use its actual rational tensor
module with Mathlib's canonical module topology. The representation
action is the actual base change of the integral action. The integral
Tate module is a specialization of this construction.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open scoped Padic TensorProduct
open CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] (ℓ : ℕ) [Fact ℓ.Prime] (T : TopRep ℤ_[ℓ] G)

/-- The actual rationalization of an arbitrary adic representation,
with its canonical module topology. -/
abbrev adicRationalSpace := ℚ_[ℓ] ⊗[ℤ_[ℓ]] (T : Type)

instance adicRationalSpace_topology : TopologicalSpace (adicRationalSpace ℓ T) :=
  moduleTopology ℚ_[ℓ] _

instance adicRationalSpace_moduleTopology : IsModuleTopology ℚ_[ℓ] (adicRationalSpace ℓ T) :=
  ⟨rfl⟩

instance adicRationalSpace_topologicalAdd : IsTopologicalAddGroup (adicRationalSpace ℓ T) :=
  IsModuleTopology.isTopologicalAddGroup ℚ_[ℓ] _

instance adicRationalSpace_continuousScalar : ContinuousSMul ℚ_[ℓ] (adicRationalSpace ℓ T) :=
  IsModuleTopology.toContinuousSMul (R := ℚ_[ℓ]) (A := adicRationalSpace ℓ T)

/-- The rational group action is the actual tensor extension of the
integral continuous representation. -/
def adicRationalRep : TopRep ℚ_[ℓ] G :=
  TopRep.of (X := adicRationalSpace ℓ T) ⟨{
    toFun := fun g => ⟨((T).ρ g).toLinearMap.baseChange ℚ_[ℓ],
      IsModuleTopology.continuous_of_linearMap _⟩
    map_one' := by
      apply ContinuousLinearMap.ext
      intro x
      change ((T).ρ 1).toLinearMap.baseChange ℚ_[ℓ] x = x
      rw [map_one]
      exact congrArg (fun f : (adicRationalSpace ℓ T) →ₗ[ℚ_[ℓ]] _ => f x)
        (LinearMap.baseChange_id (R := ℤ_[ℓ]) (A := ℚ_[ℓ]) (M := (T : Type)))
    map_mul' := fun g h => by
      apply ContinuousLinearMap.ext
      intro x
      change ((T).ρ (g*h)).toLinearMap.baseChange ℚ_[ℓ] x =
        (((T).ρ g).toLinearMap.baseChange ℚ_[ℓ] *
          ((T).ρ h).toLinearMap.baseChange ℚ_[ℓ]) x
      rw [map_mul]
      exact congrArg (fun f : Module.End ℚ_[ℓ] (adicRationalSpace ℓ T) => f x)
        (LinearMap.baseChange_mul _ _ ) }⟩

@[simp] theorem adicRationalRep_tmul (g : G) (a : ℚ_[ℓ]) (x : T) :
    (adicRationalRep ℓ T).ρ g (a ⊗ₜ x) = a ⊗ₜ ((T).ρ g x) :=
  rfl

/-- The canonical lattice map is the tensor map x ↦ 1 ⊗ x. -/
def adicRationalInclusion : (T : Type) →ₗ[ℤ_[ℓ]]
    adicRationalSpace ℓ T := TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] _ 1

@[simp] theorem adicRationalInclusion_apply (x : T) :
    adicRationalInclusion ℓ T x = 1 ⊗ₜ x := rfl

theorem adicRationalInclusion_equivariant (g : G) (x : T) :
    adicRationalInclusion ℓ T ((T).ρ g x) =
      (adicRationalRep ℓ T).ρ g (adicRationalInclusion ℓ T x) := rfl

end TruthMines.Core.NumberTheory.PadicHodge
