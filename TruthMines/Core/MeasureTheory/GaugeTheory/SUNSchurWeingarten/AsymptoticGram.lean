/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.WeingartenFunction
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Scaled unitary permutation Gram inverse in the large-rank limit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Topology BigOperators Matrix
open Filter Matrix Finset Equiv
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

theorem cycleCount_one (k : ℕ) : cycleCount (1 : Equiv.Perm (Fin k))=k := by
  classical
  let s := Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin k))
  let q : Fin k→Quotient s := Quotient.mk s
  have hinj : Function.Injective q := by
    intro a b h
    have h' := Quotient.exact h
    change (1 : Equiv.Perm (Fin k)).SameCycle a b at h'
    obtain ⟨n,hn⟩ := h'
    simpa using hn
  have hsurj : Function.Surjective q := Quotient.mk_surjective
  rw [cycleCount,← Nat.card_congr (Equiv.ofBijective q ⟨hinj,hsurj⟩),Nat.card_fin]

theorem cycleCount_lt_of_ne_one {k : ℕ} (σ : Equiv.Perm (Fin k)) (hs : σ≠1) :
    cycleCount σ<k := by
  classical
  let s := Equiv.Perm.SameCycle.setoid σ
  let q : Fin k→Quotient s := Quotient.mk s
  letI : Fintype (Quotient s) := Fintype.ofFinite _
  have hsurj : Function.Surjective q := Quotient.mk_surjective
  have hn : ¬Function.Injective q := by
    intro hi
    apply hs
    apply Equiv.ext
    intro i
    change σ i=i
    apply hi
    exact Quotient.sound ⟨-1,by simp⟩
  rw [cycleCount,Nat.card_eq_fintype_card]
  simpa [s] using Fintype.card_lt_of_surjective_not_injective q hsurj hn

theorem cycleCount_le {k : ℕ} (σ : Equiv.Perm (Fin k)) : cycleCount σ≤k := by
  by_cases h : σ=1
  · rw [h,cycleCount_one]
  · exact (cycleCount_lt_of_ne_one σ h).le

def scaledGram (N k : ℕ) : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ :=
  ((N:ℂ)^k)⁻¹ • gram N k

theorem scaledGram_entry (N k : ℕ) (hN : N≠0) (σ τ : Equiv.Perm (Fin k)) :
    scaledGram N k σ τ=((N:ℂ)⁻¹)^(k-cycleCount (σ⁻¹*τ)) := by
  unfold scaledGram
  rw [Matrix.smul_apply,smul_eq_mul,gram_entry,inv_pow]
  have hc := cycleCount_le (σ⁻¹*τ)
  have hz : (N:ℂ)≠0 := by exact_mod_cast hN
  rw [pow_sub₀ (N:ℂ) hz hc]
  simp [mul_comm]

theorem scaledGram_tendsto (k : ℕ) :
    Tendsto (fun N : ℕ => scaledGram N k) atTop (𝓝 1) := by
  apply tendsto_pi_nhds.2
  intro σ
  apply tendsto_pi_nhds.2
  intro τ
  change Tendsto (fun N : ℕ => scaledGram N k σ τ) atTop
    (𝓝 ((1 : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ) σ τ))
  by_cases h : σ=τ
  · rw [h,Matrix.one_apply_eq]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    rw [scaledGram_entry N k (by omega),inv_mul_cancel,cycleCount_one,Nat.sub_self,pow_zero]
  · rw [Matrix.one_apply_ne h]
    have hC : Tendsto (fun N : ℕ => (N:ℂ)⁻¹) atTop (𝓝 0) := by
      have ht : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def,Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto 0).comp ht
    have hp : 0<k-cycleCount (σ⁻¹*τ) := Nat.sub_pos_of_lt (cycleCount_lt_of_ne_one _ (by
      intro he; exact h (inv_mul_eq_one.mp he)))
    have hh := hC.pow (k-cycleCount (σ⁻¹*τ))
    rw [zero_pow hp.ne'] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    exact (scaledGram_entry N k (by omega) σ τ).symm

theorem scaledWeingarten_tendsto (k : ℕ) :
    Tendsto (fun N : ℕ => ((N:ℂ)^k) • weingartenMatrix N k) atTop
      (𝓝 (1 : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ)) := by
  have hc : ContinuousAt Inv.inv (1 : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ) := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (show (1:ℂ)≠0 by norm_num)
  have hh := hc.tendsto.comp (scaledGram_tendsto k)
  rw [inv_one] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (max 1 k)] with N hN
  have hN0 : (N:ℂ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have hk : k≤N := (le_max_right 1 k).trans hN
  rw [weingartenMatrix_eq_inverse hk]
  change (((N:ℂ)^k)⁻¹ • gram N k)⁻¹=((N:ℂ)^k) • (gram N k)⁻¹
  letI : Invertible (((N:ℂ)^k)⁻¹) := invertibleOfNonzero (inv_ne_zero (pow_ne_zero _ hN0))
  rw [Matrix.inv_smul (A:=gram N k) _ (gram_unit_det_of_le hk),invOf_eq_inv,inv_inv]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
