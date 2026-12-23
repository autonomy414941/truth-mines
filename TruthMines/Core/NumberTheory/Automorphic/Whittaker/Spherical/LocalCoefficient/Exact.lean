module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.SeedIntegral
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.RadialCalibration
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.Functional
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.StableJacquet

/-!
# The exact adjacent Weyl relation for the Haar-normalized Whittaker functional
-/

@[expose] public section

open Matrix Set Topology Filter MeasureTheory Representation
open scoped Classical

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open LinearAlgebra.GeneralLinear Arith Intertwining Intertwining.Smooth Whittaker.Genericity
open Whittaker.Witness

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) (α : Fin n → ℂˣ) {i j : Fin n}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "L" => (Fin.revPerm (n := n))
local notation "Nv" => inversionUnipotent Fv L
local notation "q" => (v.asIdeal.absNorm : ℂ)
local notation "r" => ((α i : ℂ)/(α j : ℂ))
local notation "s" => Equiv.swap i j

private theorem lowerChar_continuous (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv))
    (h : IsSimpleRoot i j) : Continuous (charVal v (lowerRootCharacter v ψ h)) := by
  have ch : Continuous ψ := by
    apply continuous_of_continuousAt_one ψ
    have hv : ∀ᶠ u : Nv in 𝓝 1, ψ u = ψ 1 := by
      filter_upwards [hopen.mem_nhds ψ.ker.one_mem] with t ht
      exact ht.trans (map_one ψ).symm
    exact (tendsto_congr' hv).mpr tendsto_const_nhds
  have hn : Continuous (fun t : Fv => upperUnipotentRoot (rev_simple_root h).lt t) := by
    apply continuous_induced_rng.mpr
    exact transvection_continuous (rev_simple_root h).lt.ne
  change Continuous (fun t : Fv => (ψ (upperUnipotentRoot (rev_simple_root h).lt t) : ℂ))
  exact Units.continuous_val.comp (ch.comp hn)

theorem simpleSeed_exact_partialIntegral (h : IsSimpleRoot i j) (hr : ‖r‖<1)
    (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv)) (hψ : Spherical.IsConductorZero v ψ)
    (m : ℕ) (hm : 1 ≤ m) :
    TruthMines.Core.NumberTheory.Automorphic.Whittaker.StableJacquet.partialIntegral v (weylTwist s α) ψ hopen m
      (fullSimpleIntertwiningMap v α h hr (seedVector v α ψ hopen).val) =
      (1-q⁻¹*r⁻¹)/(1-r) := by
  let χ := lowerRootCharacter v ψ h
  have hc : Continuous (charVal v χ) := lowerChar_continuous v ψ hopen h
  have hO (t : Fv) (ht : ‖t‖≤1) : χ (Multiplicative.ofAdd t) = 1 :=
    hψ.trivial_integral _ ((upperUnipotentRoot_mem_integral_iff v (rev_simple_root h).lt t).mpr ht)
  obtain ⟨a,ha,hχ⟩ := hψ.simple_witness _ _ (rev_simple_root h)
  have hw := simpleSeed_cutoff_integral v α h hr ψ hopen hψ m hc
  calc
    _ = _ := hw
    _ = _ := (integral_invCutoff_eq_radial v r χ m).trans
      ((integral_radial_cutoff v α h hr χ hc hO ha hχ m).trans (ite_eq_right (by omega)))

theorem simpleSeed_exact_whittakerFunctional (h : IsSimpleRoot i j) (hr : ‖r‖<1)
    (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv)) (hψ : Spherical.IsConductorZero v ψ) :
    whittakerFunctional v (weylTwist s α) ψ hψ.smoothGeneric
      (fullSimpleIntertwiningMap v α h hr (seedVector v α ψ hopen).val) =
      (1-q⁻¹*r⁻¹)/(1-r) := by
  let f := fullSimpleIntertwiningMap v α h hr (seedVector v α ψ hopen).val
  have hstable := TruthMines.Core.NumberTheory.Automorphic.Whittaker.StableJacquet.whittakerFunctional_eventually_partialIntegral
    v (weylTwist s α) ψ hopen hψ.smoothGeneric f
  obtain ⟨m,hm,hmge⟩ := (hstable.and (eventually_ge_atTop 1)).exists
  exact hm.symm.trans (simpleSeed_exact_partialIntegral v α h hr ψ hopen hψ m hmge)

/-- The Casselman–Shalika adjacent-root identity on the actual Jacquet-normalized
spherical Whittaker values in the convergence chamber. -/
theorem simpleWeyl_exact_functional_relation (h : IsSimpleRoot i j) (hr : ‖r‖<1)
    (ψ : Nv →* ℂˣ) (hopen : IsOpen (ψ.ker : Set Nv)) (hψ : Spherical.IsConductorZero v ψ) :
    (1-q⁻¹*r) * Spherical.sphericalWhittaker v (weylTwist s α) ψ hψ.smoothGeneric 1 =
      (1-q⁻¹*r⁻¹) * Spherical.sphericalWhittaker v α ψ hψ.smoothGeneric 1 := by
  have he := Spherical.simpleFunctional_comparison v α h hr ψ hopen hψ
  rw [simpleSeed_exact_whittakerFunctional v α h hr ψ hopen hψ] at he
  let A := Spherical.sphericalWhittaker v (weylTwist s α) ψ hψ.smoothGeneric 1
  let B := Spherical.sphericalWhittaker v α ψ hψ.smoothGeneric 1
  have hne : r ≠ 1 := fun hh => by rw [hh,norm_one] at hr; exact (lt_irrefl _ hr).elim
  have hden : 1-r ≠ 0 := sub_ne_zero.mpr hne.symm
  let C := gindikinKarpelevichFactor v r
  let D := (1-q⁻¹*r⁻¹)/(1-r)
  change C * A = D * B at he
  have hC : C*(1-r)=1-q⁻¹*r := div_mul_cancel₀ _ hden
  have hD : D*(1-r)=1-q⁻¹*r⁻¹ := div_mul_cancel₀ _ hden
  change (1-q⁻¹*r)*A = (1-q⁻¹*r⁻¹)*B
  calc
    _ = (C*A)*(1-r) := by rw [← hC]; ring
    _ = (D*B)*(1-r) := by rw [he]
    _ = _ := by rw [← hD]; ring

end Spherical
