-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.YunOrbitalIntegral4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticArchRescale4

/-! # Actual local determinant-shell orbital factors -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial MeasureTheory MeasureTheory.Measure Set
open scoped Classical Matrix Polynomial ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Results.GL4BeyondEndoscopy

variable (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)

local notation "G" => FinitePlaceGL 4 v
local notation "C₀" => localCentralizerGL4 v γ
local notation "a₀" => embedFinitePlaceGL4 v γ

theorem orbitalDeterminant4 (x : G) :
    Matrix.GeneralLinearGroup.det (x⁻¹*a₀*x)=Matrix.GeneralLinearGroup.det a₀ := by
  simp only [map_mul,map_inv]
  rw [mul_comm (_⁻¹),mul_assoc,inv_mul_cancel,mul_one]

theorem padicOrbitalIntegral4_mul (z : ℂ) (f : G→ℂ) :
    padicOrbitalIntegral4 v γ (fun g => z*f g) = z*padicOrbitalIntegral4 v γ f := by
  unfold padicOrbitalIntegral4
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  obtain ⟨g,rfl⟩ := inverseCoset_surj C₀ q
  simp only [descend_inverseCoset]

/-- The actual determinant valuation is constant on the conjugacy class. -/
theorem padicOrbitalIntegral4_detShell (r : ℕ) :
    padicOrbitalIntegral4 v γ (detShellMatrixIndicator4 v r) =
      if v.ord (Matrix.GeneralLinearGroup.det a₀)=(r:ℤ) then
        padicOrbitalIntegral4 v γ (fun g => if g∈GodementJacquet.integralMatrixTest v then 1 else 0)
      else 0 := by
  by_cases h : v.ord (Matrix.GeneralLinearGroup.det a₀)=(r:ℤ)
  · rw [ite_eq_left h]
    unfold padicOrbitalIntegral4
    apply integral_congr_ae
    filter_upwards with q
    obtain ⟨g,rfl⟩ := inverseCoset_surj C₀ q
    rw [descend_inverseCoset,descend_inverseCoset,detShellMatrixIndicator4,orbitalDeterminant4 v γ g]
    simp [h]
  · rw [ite_eq_right h]
    unfold padicOrbitalIntegral4
    rw [show (0:ℂ) = ∫ _ : G ⧸ C₀, (0:ℂ) ∂localOrbitalQuotientMeasure4 v γ by simp]
    apply integral_congr_ae
    filter_upwards with q
    obtain ⟨g,rfl⟩ := inverseCoset_surj C₀ q
    rw [descend_inverseCoset,detShellMatrixIndicator4,orbitalDeterminant4 v γ g]
    simp [h]

theorem beLocalOrbitalFactor4 (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
    [NumberField (monogenicRationalAlgebra4 P)] (hP : P.Monic)
    (hγ : γ.val.charpoly=P.map (algebraMap ℤ ℚ)) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v) =
      if v=ratPlaceOfPrime p hp then
        if v.ord (Matrix.GeneralLinearGroup.det a₀)=(k:ℤ) then
          ((((residueCardSqrt v)⁻¹ : ℂˣ) ^ (3*k) : ℂ))*(localOrderEulerNumerator4 P v hP).eval 1
        else 0
      else if v.ord (Matrix.GeneralLinearGroup.det a₀)=0 then
        (localOrderEulerNumerator4 P v hP).eval 1 else 0 := by
  by_cases h : v=ratPlaceOfPrime p hp
  · rw [ite_eq_left h]
    have he : beLocalTestFunction4 p hp k v = fun g =>
        ((((residueCardSqrt v)⁻¹ : ℂˣ) ^ (3*k) : ℂ))*detShellMatrixIndicator4 v k g := by
      funext g
      rw [beLocalTestFunction4,ite_eq_left h]
    rw [he,padicOrbitalIntegral4_mul,padicOrbitalIntegral4_detShell,yunOrbitalIntegral4 P v hP γ hγ]
    split_ifs <;> simp
  · rw [ite_eq_right h]
    have he : beLocalTestFunction4 p hp k v=detShellMatrixIndicator4 v 0 := by
      funext g
      rw [beLocalTestFunction4,ite_eq_right h]
    rw [he,padicOrbitalIntegral4_detShell,yunOrbitalIntegral4 P v hP γ hγ,Nat.cast_zero]

/-- Nonzero local orbital mass forces an actual integral conjugate
and the specified determinant order, independent of polynomial integrality
at any other place. -/
theorem nonzero_beLocalOrbital4_exists (p : ℕ) (hp : p.Prime) (k : ℕ)
    (h : padicOrbitalIntegral4 v γ (beLocalTestFunction4 p hp k v)≠0) :
    ∃ g : G, g⁻¹*a₀*g∈GodementJacquet.integralMatrixTest v ∧
      v.ord (Matrix.GeneralLinearGroup.det a₀)=(if v=ratPlaceOfPrime p hp then (k:ℤ) else 0) := by
  by_contra! hne
  apply h
  unfold padicOrbitalIntegral4
  rw [show (0:ℂ) = ∫ _ : G ⧸ C₀, (0:ℂ) ∂localOrbitalQuotientMeasure4 v γ by simp]
  apply integral_congr_ae
  filter_upwards with q
  obtain ⟨g,rfl⟩ := inverseCoset_surj C₀ q
  rw [descend_inverseCoset,beLocalTestFunction4]
  by_cases hv : v=ratPlaceOfPrime p hp
  · rw [ite_eq_left hv,detShellMatrixIndicator4,orbitalDeterminant4 v γ g,ite_eq_right (fun hh => (hne g hh.1) (by simpa only [hv,ite_true] using hh.2)),mul_zero]
  · rw [ite_eq_right hv,detShellMatrixIndicator4,orbitalDeterminant4 v γ g,ite_eq_right (fun hh => (hne g hh.1) (by simpa only [hv,ite_false,Nat.cast_zero] using hh.2))]

end TruthMines.Results.GL4BeyondEndoscopy
