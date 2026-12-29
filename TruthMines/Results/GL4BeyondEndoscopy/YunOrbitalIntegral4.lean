-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.OrbitalStabilizerMass4
public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderEulerNumerator4

/-! # Yun's exact nonarchimedean normalized orbital integral -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial MeasureTheory MeasureTheory.Measure Set
open scoped Classical Matrix Polynomial BigOperators ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.IntegralLattice
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local
variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)
variable (hP : P.Monic)
variable (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
variable (hγ : γ.val.charpoly=P.map (algebraMap ℤ ℚ))
local notation "B" => monogenicLocalProduct4 P v
local notation "Z" => monogenicLocalProductIntegers4 P v
local notation "N" => NormalizedLocalOrderLattice4 P v hP
local notation "G" => FinitePlaceGL 4 v
local notation "K" => Hyperspecial 4 v
local notation "C" => localCentralizerGL4 v γ
local notation "D" => DoubleCoset.Quotient (C : Set G) K
local notation "a₀" => embedFinitePlaceGL4 v γ
local notation "η" => localCentralizerHaar4 v γ
local notation "f₀" => normalizedOrbitalDoubleCoset4 P v hP γ hγ

include hγ

/-- Weighted double-coset mass is the number of all genuine normalized
lattices, with no restriction to good reduction or maximal orders. -/
theorem orbitalDoubleCosetMassSum4 :
    ∑' i : D, (η (compactStabilizer C K i.out))⁻¹ *
      (if i.out⁻¹*a₀*i.out∈GodementJacquet.integralMatrixTest v then (1:ℝ≥0∞) else 0) =
        (Nat.card N : ℝ≥0∞) := by
  let : Finite N := normalizedLocalOrderLattice4_finite P v hP
  let : Fintype N := Fintype.ofFinite N
  let : IsHaarMeasure η := localCentralizerHaar4_isHaar v γ
  let : IsMulRightInvariant η := localCentralizerHaar4_rightInvariant v γ
    (localOrbitalIrreducible4 P γ hγ)
  have hterm (i : D) :
      (η (compactStabilizer C K i.out))⁻¹ *
        (if i.out⁻¹*a₀*i.out∈GodementJacquet.integralMatrixTest v then (1:ℝ≥0∞) else 0) =
        ((f₀ ⁻¹' {i}).ncard : ℝ≥0∞) := by
    by_cases hi : i.out⁻¹*a₀*i.out∈GodementJacquet.integralMatrixTest v
    · obtain ⟨M,hM⟩ : i∈Set.range f₀ := by
        rw [normalizedOrbitalDoubleCoset4_range P v hP γ hγ]
        exact hi
      have hs : f₀ ⁻¹' {i}=MulAction.orbit Zˣ M := by
        ext J
        change f₀ J=i ↔ _
        rw [←hM,eq_comm,normalizedOrbitalDoubleCoset4_eq_iff,MulAction.mem_orbit_iff]
      have hEq : DoubleCoset.mk C K (normalizedOrbitalMatrix4 P v hP γ hγ M)=
          DoubleCoset.mk C K i.out := hM.trans (DoubleCoset.out_eq' i).symm
      rw [ite_eq_left hi,mul_one,←compactStabilizer_mass_eq η _ _ hEq,
        orbitalStabilizerMass4 P v hP γ hγ M,hs]
    · have he : f₀ ⁻¹' {i}=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro M hm
        have him : i∈Set.range f₀ := ⟨M,hm⟩
        rw [normalizedOrbitalDoubleCoset4_range P v hP γ hγ] at him
        exact hi him
      rw [ite_eq_right hi,mul_zero,he,Set.ncard_empty,Nat.cast_zero]
  simp_rw [hterm]
  have he := ENNReal.tsum_fiberwise (fun _ : N => (1:ℝ≥0∞)) f₀
  have hfiber (i : D) : (∑' (_ : f₀ ⁻¹' {i}), (1:ℝ≥0∞))=
      ((f₀ ⁻¹' {i}).ncard : ℝ≥0∞) := by
    let : Fintype (f₀ ⁻¹' {i}) := Fintype.ofFinite _
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_one,
      ←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  simp_rw [hfiber] at he
  rw [he,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_one,Nat.card_eq_fintype_card]

/-- Yun's normalized orbital integral of the integral matrix cutoff
equals the exact order numerator at one. The quotient here is the
frozen actual Haar quotient, not a combinatorial replacement. -/
theorem yunOrbitalIntegral4 :
    padicOrbitalIntegral4 v γ (fun g => if g∈GodementJacquet.integralMatrixTest v then 1 else 0) =
      (localOrderEulerNumerator4 P v hP).eval 1 := by
  let μ := finitePlaceSphericalHaar 4 v
  let ν := localOrbitalQuotientMeasure4 v γ
  let : SecondCountableTopology G := generalLinearGroup_secondCountable 4
  let f : G→ℝ≥0∞ := fun g => if g⁻¹*a₀*g∈GodementJacquet.integralMatrixTest v then 1 else 0
  have hf : Measurable f := measurable_const.indicator
    (GodementJacquet.integralMatrixTest_measurable v |>.preimage (by fun_prop))
  have hC (c : C) (g : G) : f (c.val*g)=f g := by
    have he : DoubleCoset.mk C K g=DoubleCoset.mk C K (c.val*g) :=
      DoubleCoset.eq.mpr ⟨c.val,c.property,1,(K).one_mem,by simp⟩
    exact if_congr (orbitalDoubleCoset4_integral_iff P v γ hγ g _ he).symm rfl rfl
  have hK (k : K) (g : G) : f (g*k.val)=f g := by
    have he : DoubleCoset.mk C K g=DoubleCoset.mk C K (g*k.val) :=
      DoubleCoset.eq.mpr ⟨1,(C).one_mem,k.val,k.property,by simp⟩
    exact if_congr (orbitalDoubleCoset4_integral_iff P v γ hγ g _ he).symm rfl rfl
  let qf := descend C f hC
  have hqf : Measurable qf := measurable_descend C hf hC
  let S := qf ⁻¹' {(1:ℝ≥0∞)}
  have hS : MeasurableSet S := hqf (measurableSet_singleton _)
  have hq : qf=S.indicator (fun _ => (1:ℝ≥0∞)) := by
    funext q
    obtain ⟨g,rfl⟩ := inverseCoset_surj C q
    have he : qf (inverseCoset C g)=f g := descend_inverseCoset C f hC g
    by_cases hg : g⁻¹*a₀*g∈GodementJacquet.integralMatrixTest v
    · have hm : inverseCoset C g∈S := by change qf (inverseCoset C g)=1; rw [he]; exact ite_eq_left hg
      rw [Set.indicator_of_mem hm,he]
      exact ite_eq_left hg
    · have hm : inverseCoset C g∉S := by change qf (inverseCoset C g)≠1; rw [he]; simp [f,hg]
      rw [Set.indicator_of_notMem hm,he]
      exact ite_eq_right hg
  have hl := lintegral_descend_eq_tsum μ η (finitePlaceIntegralSubgroup_isOpen 4 v) hf hC hK
  change (∫⁻ q, qf q ∂ν) =
    ∑' i : D, (η (compactStabilizer C K i.out))⁻¹*f i.out*μ K at hl
  rw [hq,lintegral_indicator_const hS,one_mul,finitePlaceSphericalHaar_unitMass,
    show (fun i : D => (η (compactStabilizer C K i.out))⁻¹*f i.out*1)=
      (fun i => (η (compactStabilizer C K i.out))⁻¹*f i.out) from funext fun i => mul_one _] at hl
  have hm : ν S=(Nat.card N : ℝ≥0∞) := hl.trans (orbitalDoubleCosetMassSum4 P v hP γ hγ)
  let fc : G→ℂ := fun g => if g⁻¹*a₀*g∈GodementJacquet.integralMatrixTest v then 1 else 0
  have hc (c : C) (g : G) : fc (c.val*g)=fc g :=
    orbitalTest_leftInvariant4 v γ (fun g => if g∈GodementJacquet.integralMatrixTest v then 1 else 0) c g
  change (∫ q, descend C fc hc q ∂ν)=_
  have he : descend C fc hc=S.indicator (fun _ => (1:ℂ)) := by
    funext q
    obtain ⟨g,rfl⟩ := inverseCoset_surj C q
    rw [descend_inverseCoset]
    have hf' : qf (inverseCoset C g)=f g := descend_inverseCoset C f hC g
    by_cases hg : g⁻¹*a₀*g∈GodementJacquet.integralMatrixTest v
    · have hs : inverseCoset C g∈S := by change qf (inverseCoset C g)=1; rw [hf']; exact ite_eq_left hg
      rw [Set.indicator_of_mem hs]
      exact ite_eq_left hg
    · have hs : inverseCoset C g∉S := by change qf (inverseCoset C g)≠1; rw [hf']; simp [f,hg]
      rw [Set.indicator_of_notMem hs]
      exact ite_eq_right hg
  rw [he,integral_indicator hS,setIntegral_const,Measure.real_def,hm,ENNReal.toReal_natCast,
    localOrderEulerNumerator4_eval_one]
  simp

end Local
end TruthMines.Results.GL4BeyondEndoscopy
