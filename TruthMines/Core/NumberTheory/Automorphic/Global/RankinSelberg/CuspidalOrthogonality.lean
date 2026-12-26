/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.StrongMultiplicityOne
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.EulerProductAndSchur

/-! # Orthogonality of distinct genuine cuspidal constituents -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open scoped Classical ENNReal InnerProductSpace
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
private theorem commonSatake_of_unitaryEquiv
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {ρ₁ : AdelicGL (n+1) K→*(E₁→L[ℂ]E₁)}
    {ρ₂ : AdelicGL (n+1) K→*(E₂→L[ℂ]E₂)}
    (U : E₁≃ₗᵢ[ℂ] E₂) (hU : ∀ g x,U (ρ₁ g x)=ρ₂ g (U x))
    (F : Finset (FinPlace K)) (a : FinPlace K→SatakeParameter (n+1))
    (ha : ∀ v∉F,IsAdelicSatakeParameter ρ₁ v (a v)) :
    ∀ᶠ v : FinPlace K in cofinite,∃ c : SatakeParameter (n+1),
      IsAdelicSatakeParameter ρ₁ v c∧IsAdelicSatakeParameter ρ₂ v c := by
  filter_upwards [F.eventually_cofinite_notMem] with v hv
  exact ⟨a v,ha v hv,(adelicSatake_iff_of_unitaryEquiv U hU v (a v)).mp (ha v hv)⟩

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ : Multiplicative ℝ→*Circle)
variable (S R : ClosedSubmodule ℂ (cuspHilbert μ))
local notation "ρ" => cuspHilbertAction μ (Nat.succ_pos n) χ
variable (hS : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) S)
variable (hR : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ) R)
local notation "π" => cuspidalSummandAction μ χ S hS
local notation "τ" => cuspidalSummandAction μ χ R hR
include hR

set_option maxHeartbeats 800000 in
private theorem commonSatake_of_cuspidalEquiv
    (U : S≃ₗᵢ[ℂ]R) (hU : ∀ g x,U (π g x)=τ g (U x))
    (F : Finset (FinPlace K)) (a : FinPlace K→SatakeParameter (n+1))
    (ha : ∀ v∉F,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S) π v (a v)) :
    ∀ᶠ v : FinPlace K in cofinite,∃ c : SatakeParameter (n+1),
      IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S) π v c ∧
      IsAdelicSatakeParameter (K:=K) (n:=n) (E:=R) τ v c := by
  exact @commonSatake_of_unitaryEquiv K _ _ n S R
    (inferInstance : NormedAddCommGroup S) (inferInstance : InnerProductSpace ℂ S)
    (inferInstance : CompleteSpace S)
    (inferInstance : NormedAddCommGroup R) (inferInstance : InnerProductSpace ℂ R)
    (inferInstance : CompleteSpace R) π τ U hU F a ha

/-- The canonical Hilbert Schur dichotomy and intrinsic Satake
transport, together with genuine strong multiplicity one, identify
distinct irreducible cuspidal constituents as orthogonal. -/
theorem distinctCuspidalConstituents_orthogonal
    (hχ : Continuous fun t : ℝ=>χ (Multiplicative.ofAdd t))
    (hminS : ∀ T : ClosedSubmodule ℂ (cuspHilbert μ),IsClosedInvariant ρ T→
      T≤S→T≠⊥→T=S)
    (hminR : ∀ T : ClosedSubmodule ℂ (cuspHilbert μ),IsClosedInvariant ρ T→
      T≤R→T≠⊥→T=R)
    (hS₀ : S≠⊥) (hR₀ : R≠⊥) (hne : S≠R)
    (F : Finset (FinPlace K)) (a : FinPlace K→SatakeParameter (n+1))
    (ha : ∀ v∉F,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S) π v (a v)) :
    ∀ x ∈ S,∀ y ∈ R,⟪x,y⟫_ℂ=0 := by
  letI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr
    (fun he=>hS₀ (ClosedSubmodule.toSubmodule_injective he))
  letI : Nontrivial R := Submodule.nontrivial_iff_ne_bot.mpr
    (fun he=>hR₀ (ClosedSubmodule.toSubmodule_injective he))
  rcases cuspidalSummand_unitaryEquiv_or_orthogonal μ χ S R hS hR
    (cuspConstituent_cyclic μ (Nat.succ_pos n) χ S hS hminS)
    (cuspConstituent_cyclic μ (Nat.succ_pos n) χ R hR hminR) with ⟨U,hU⟩|horth
  · have hs := commonSatake_of_cuspidalEquiv μ χ S R hS hR U hU F a ha
    exact (hne (strongMultiplicityOne_cuspidalConstituents μ χ χ S R hS hR hχ hχ
      hminS hminR hS₀ hR₀ hs).2).elim
  · exact horth

end TruthMines.Core.NumberTheory.Automorphic.Global
end
