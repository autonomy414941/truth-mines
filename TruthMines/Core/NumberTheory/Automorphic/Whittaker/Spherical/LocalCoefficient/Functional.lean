module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.LongestSplit
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.Support

/-!
# Comparison of actual Whittaker functionals via the simple root integral
-/

@[expose] public section

open Matrix MeasureTheory MeasureTheory.Measure Topology Representation
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Genericity
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.HaarIntegral
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Witness

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) (α : Fin n → ℂˣ) {i j : Fin n}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "Nint" => inversionUnipotentIntegers v L
local notation "Vπ" => UnramifiedPrincipalSeriesSpace v α
local notation "s" => Equiv.swap i j
local notation "r" => ((α i : ℂ)/(α j : ℂ))

theorem whittakerFunctional_seed_eq_one (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv))
    (hψ : IsConductorZero v ψ) :
    whittakerFunctional v α ψ hψ.smoothGeneric (seedVector v α ψ hopen).val = 1 := by
  have hs : (seedNeighborhood v ψ : Set Nv) = Nint := by
    ext u
    refine ⟨fun m => m.1,fun m => ⟨m, hψ.trivial_integral u m⟩⟩
  rw [whittakerFunctional_openCell,seedVector_integral,hs,Measure.real_def,
    inversionUnipotentHaar_integers]
  simp

private theorem fullSimpleMap_sphericalVector (h : IsSimpleRoot i j) (hr : ‖r‖ < 1) :
    fullSimpleIntertwiningMap v α h hr (normalizedSphericalVector v α).val =
      gindikinKarpelevichFactor v r • (normalizedSphericalVector v (weylTwist s α)).val := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact (simpleIntertwiningKernel_integral_at v α h hr g).2

theorem simpleFunctional_comparison (h : IsSimpleRoot i j) (hr : ‖r‖<1)
    (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv)) (hψ : IsConductorZero v ψ) :
    gindikinKarpelevichFactor v r *
      sphericalWhittaker v (weylTwist s α) ψ hψ.smoothGeneric 1 =
    whittakerFunctional v (weylTwist s α) ψ hψ.smoothGeneric
      (fullSimpleIntertwiningMap v α h hr (seedVector v α ψ hopen).val) *
      sphericalWhittaker v α ψ hψ.smoothGeneric 1 := by
  let M := fullSimpleIntertwiningMap v α h hr
  let ℓ := whittakerFunctional v α ψ hψ.smoothGeneric
  let ℓ' := whittakerFunctional v (weylTwist s α) ψ hψ.smoothGeneric
  let ψM : Vπ →ₗ[ℂ] ℂ := ℓ'.comp M.toLinearMap
  have hCov (u : Nv) (f : Vπ) :
      ψM (unramifiedPrincipalSeries v α u.val f) = (ψ u : ℂ)*ψM f := by
    change ℓ' (M (unramifiedPrincipalSeries v α u.val f)) = (ψ u : ℂ)*ℓ' (M f)
    have hM : M (unramifiedPrincipalSeries v α u.val f) =
        unramifiedPrincipalSeries v (weylTwist s α) u.val (M f) := by
      exact congrArg (fun A : Vπ →ₗ[ℂ] UnramifiedPrincipalSeriesSpace v (weylTwist s α) => A f)
        (M.isIntertwining' u.val)
    rw [hM]
    exact whittakerFunctional_covariant v (weylTwist s α) ψ hψ.smoothGeneric u _
  obtain ⟨c,hc,_⟩ := whittakerFunctional_unique v α ψ hψ.smoothGeneric ψM hCov
  have c_eq : ℓ' (M (seedVector v α ψ hopen).val) = c := by
    let f : Vπ := (seedVector v α ψ hopen).val
    have hval := congrArg (fun A : Vπ →ₗ[ℂ] ℂ => A f) hc
    change ℓ' (M f) = c*ℓ f at hval
    rw [show ℓ f = 1 from whittakerFunctional_seed_eq_one v α ψ hopen hψ,mul_one] at hval
    exact hval
  have hW (b : Fin n → ℂˣ) : sphericalWhittaker v b ψ hψ.smoothGeneric 1 =
      whittakerFunctional v b ψ hψ.smoothGeneric (normalizedSphericalVector v b).val := by
    unfold sphericalWhittaker
    rw [map_one]
    rfl
  have hval := congrArg (fun A : Vπ →ₗ[ℂ] ℂ => A (normalizedSphericalVector v α).val) hc
  change ℓ' (M (normalizedSphericalVector v α).val) =
    c * ℓ (normalizedSphericalVector v α).val at hval
  have hM := fullSimpleMap_sphericalVector v α h hr
  change M (normalizedSphericalVector v α).val = _ at hM
  rw [hM, map_smul, smul_eq_mul] at hval
  rw [hW,hW]
  change _ = ℓ' (M (seedVector v α ψ hopen).val) * ℓ (normalizedSphericalVector v α).val
  rw [c_eq]
  exact hval

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
