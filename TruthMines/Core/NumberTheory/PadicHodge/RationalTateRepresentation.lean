module

public import TruthMines.Core.NumberTheory.PadicHodge.TatePrimitiveTower
public import TruthMines.Core.Geometry.EtaleMotives.AbsoluteCyclotomicCharacter
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The genuine rational Tate representation

The rational Tate space is the tensor product of the actual compatible
root tower by the adic field, with the canonical module topology.
The group action is exactly extension of scalars of the integral action.
For a separable closure it is multiplication by the established
cyclotomic character, so the joint action is continuous.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open scoped Padic TensorProduct
open CategoryTheory
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (K L : Type) [Field K] [Field L] [Algebra K L] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The actual rationalization of the integral Tate module, without
choosing a generator. -/
abbrev rationalTateSpace := ℚ_[ℓ] ⊗[ℤ_[ℓ]] (integralTateAdicRep K L ℓ : Type)

instance rationalTateSpace_topology : TopologicalSpace (rationalTateSpace K L ℓ) :=
  moduleTopology ℚ_[ℓ] _

instance rationalTateSpace_moduleTopology : IsModuleTopology ℚ_[ℓ] (rationalTateSpace K L ℓ) :=
  ⟨rfl⟩

instance rationalTateSpace_topologicalAdd : IsTopologicalAddGroup (rationalTateSpace K L ℓ) :=
  IsModuleTopology.isTopologicalAddGroup ℚ_[ℓ] _

instance rationalTateSpace_continuousScalar : ContinuousSMul ℚ_[ℓ] (rationalTateSpace K L ℓ) :=
  IsModuleTopology.toContinuousSMul (R := ℚ_[ℓ]) (A := rationalTateSpace K L ℓ)

/-- The rational group action is the actual tensor extension of the
integral continuous representation. -/
def rationalTateRep : TopRep ℚ_[ℓ] (Gal(L/K)) :=
  TopRep.of (X := rationalTateSpace K L ℓ) ⟨{
    toFun := fun g => ⟨((integralTateAdicRep K L ℓ).ρ g).toLinearMap.baseChange ℚ_[ℓ],
      IsModuleTopology.continuous_of_linearMap _⟩
    map_one' := by
      apply ContinuousLinearMap.ext
      intro x
      change ((integralTateAdicRep K L ℓ).ρ 1).toLinearMap.baseChange ℚ_[ℓ] x = x
      rw [map_one]
      exact congrArg (fun f : (rationalTateSpace K L ℓ) →ₗ[ℚ_[ℓ]] _ => f x)
        (LinearMap.baseChange_id (R := ℤ_[ℓ]) (A := ℚ_[ℓ]) (M := (integralTateAdicRep K L ℓ : Type)))
    map_mul' := fun g h => by
      apply ContinuousLinearMap.ext
      intro x
      change ((integralTateAdicRep K L ℓ).ρ (g*h)).toLinearMap.baseChange ℚ_[ℓ] x =
        (((integralTateAdicRep K L ℓ).ρ g).toLinearMap.baseChange ℚ_[ℓ] *
          ((integralTateAdicRep K L ℓ).ρ h).toLinearMap.baseChange ℚ_[ℓ]) x
      rw [map_mul]
      exact congrArg (fun f : Module.End ℚ_[ℓ] (rationalTateSpace K L ℓ) => f x)
        (LinearMap.baseChange_mul _ _ ) }⟩

@[simp] theorem rationalTateRep_tmul (g : Gal(L/K)) (a : ℚ_[ℓ]) (x : integralTateAdicRep K L ℓ) :
    (rationalTateRep K L ℓ).ρ g (a ⊗ₜ x) = a ⊗ₜ ((integralTateAdicRep K L ℓ).ρ g x) :=
  rfl

/-- The canonical lattice map is the tensor map x ↦ 1 ⊗ x. -/
def rationalTateInclusion : (integralTateAdicRep K L ℓ : Type) →ₗ[ℤ_[ℓ]]
    rationalTateSpace K L ℓ := TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] _ 1

@[simp] theorem rationalTateInclusion_apply (x : integralTateAdicRep K L ℓ) :
    rationalTateInclusion K L ℓ x = 1 ⊗ₜ x := rfl

theorem rationalTateInclusion_equivariant (g : Gal(L/K)) (x : integralTateAdicRep K L ℓ) :
    rationalTateInclusion K L ℓ ((integralTateAdicRep K L ℓ).ρ g x) =
      (rationalTateRep K L ℓ).ρ g (rationalTateInclusion K L ℓ x) := rfl

/-- Any integral linear coordinate extends to a rational linear and
topological coordinate for the canonical module topology. -/
def rationalTateCoordinate (e : (integralTateAdicRep K L ℓ : Type) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ]) :
    rationalTateSpace K L ℓ ≃L[ℚ_[ℓ]] ℚ_[ℓ] := by
  let q : rationalTateSpace K L ℓ ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
    (e.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _).trans (TensorProduct.AlgebraTensorModule.rid ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ])
  exact {q with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap q.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap q.symm.toLinearMap}

theorem rationalTateCoordinate_inclusion
    (e : (integralTateAdicRep K L ℓ : Type) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ])
    (x : integralTateAdicRep K L ℓ) :
    rationalTateCoordinate K L ℓ e (rationalTateInclusion K L ℓ x) = (e x : ℚ_[ℓ]) := by
  change e x • (1 : ℚ_[ℓ]) = _
  simp [Algebra.smul_def]

section Cyclotomic

variable [IsSepClosure K L] [NeZero (ℓ : L)]

/-- Every actual integral root tower transforms by the native
cyclotomic character of the separable closure. -/
theorem integralTateAdicRep_cyclotomic (g : Gal(L/K)) (x : integralTateAdicRep K L ℓ) :
    (integralTateAdicRep K L ℓ).ρ g x = (geometricCyclotomicCharacter K L ℓ g).val • x := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  change g • tateStageUnit K L ℓ n (x.val n) =
    tateStageUnit K L ℓ n (((geometricCyclotomicCharacter K L ℓ g).val • x).val n)
  rw [tateStageUnit_smul]
  apply Units.ext
  change g (tateStageUnit K L ℓ n (x.val n) : L) = _
  rw [Units.val_pow_eq_pow_val]
  exact geometricCyclotomicCharacter_spec K L ℓ g _ (by
    rw [← Units.val_pow_eq_pow_val]
    exact congrArg Units.val (show rootsOfUnity (ℓ^n) L from x.val n).prop)

theorem rationalTateRep_cyclotomic (g : Gal(L/K)) (x : rationalTateRep K L ℓ) :
    (rationalTateRep K L ℓ).ρ g x = (algebraMap ℤ_[ℓ] ℚ_[ℓ]
      (geometricCyclotomicCharacter K L ℓ g).val) • x := by
  refine TensorProduct.inductionOn (motive := fun v =>
    (rationalTateRep K L ℓ).ρ g v = (algebraMap ℤ_[ℓ] ℚ_[ℓ]
      (geometricCyclotomicCharacter K L ℓ g).val) • v) x ?_ ?_
  · intro a y
    rw [rationalTateRep_tmul, integralTateAdicRep_cyclotomic, TensorProduct.tmul_smul]
    rfl
  · intro u v hu hv
    rw [map_add, smul_add, hu, hv]

/-- Joint continuity of the rational Galois action. -/
theorem rationalTateRep_action_continuous :
    Continuous (fun z : Gal(L/K) × rationalTateRep K L ℓ => (rationalTateRep K L ℓ).ρ z.1 z.2) := by
  have hχ : Continuous (fun g : Gal(L/K) =>
      (algebraMap ℤ_[ℓ] ℚ_[ℓ] (geometricCyclotomicCharacter K L ℓ g).val)) :=
    continuous_subtype_val.comp (Units.continuous_val.comp
      (geometricCyclotomicCharacter_continuous K L ℓ))
  rw [show (fun z : Gal(L/K) × rationalTateRep K L ℓ => (rationalTateRep K L ℓ).ρ z.1 z.2) =
    (fun z => (algebraMap ℤ_[ℓ] ℚ_[ℓ] (geometricCyclotomicCharacter K L ℓ z.1).val) • z.2)
    from funext fun z => rationalTateRep_cyclotomic K L ℓ z.1 z.2]
  exact (hχ.comp continuous_fst).smul continuous_snd

end Cyclotomic

end TruthMines.Core.NumberTheory.PadicHodge
