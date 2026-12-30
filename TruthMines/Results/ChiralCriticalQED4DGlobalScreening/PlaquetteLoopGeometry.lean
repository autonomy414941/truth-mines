/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MaxwellCompleteSquare
import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.Staples

/-! # The physical zero-divergence, zero-mean plaquette loop direction -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

def singleRealLink (x : Site4D L) (μ : Fin 4) : NoncompactGaugeConfig L :=
  fun p ↦ if p=(x,μ) then 1 else 0

omit [∀ μ, NeZero (L μ)] in
theorem singleRealLink_divergence (x : Site4D L) (μ : Fin 4) (y : Site4D L) :
    gaugeDivergence (singleRealLink x μ) y =
      (if y=x then 1 else 0)-(if y=shiftSite x μ then 1 else 0) := by
  classical
  unfold gaugeDivergence bwdDiff
  have h (ν : Fin 4) : singleRealLink x μ (y,ν)-singleRealLink x μ (unshiftSite y ν,ν)=
      if ν=μ then (if y=x then 1 else 0)-(if y=shiftSite x μ then 1 else 0) else 0 := by
    by_cases hν : ν=μ
    · subst ν
      have he : unshiftSite y μ=x ↔ y=shiftSite x μ := by
        constructor
        · intro h
          rw [← h,shift_unshiftSite]
        · intro h
          rw [h,unshift_shiftSite]
      simp [singleRealLink,he]
    · simp [singleRealLink,hν]
  simp_rw [h]
  simp

theorem singleRealLink_mean (x : Site4D L) (μ ν : Fin 4) :
    harmonicMean L (singleRealLink x μ) ν =
      (if ν=μ then 1 else 0)/(Fintype.card (Site4D L):ℝ) := by
  classical
  change (∑ y : Site4D L, singleRealLink x μ (y,ν))/_=_
  by_cases hν : ν=μ
  · subst ν
    simp [singleRealLink]
  · simp [singleRealLink,hν]

theorem singleRealLink_sq_sum (x : Site4D L) (μ : Fin 4) :
    ∑ p : Link4D L,(singleRealLink x μ p)^2=1 := by
  classical
  simp [singleRealLink]

/-- The oriented boundary chain of the actual elementary plaquette. -/
def plaquetteLoop (x : Site4D L) (μ ν : Fin 4) : NoncompactGaugeConfig L :=
  singleRealLink x μ+singleRealLink (shiftSite x μ) ν-
    singleRealLink (shiftSite x ν) μ-singleRealLink x ν

theorem plaquetteLoop_mean (x : Site4D L) (μ ν : Fin 4) :
    harmonicMean L (plaquetteLoop x μ ν)=0 := by
  funext i
  unfold plaquetteLoop
  simp only [map_sub,map_add,Pi.sub_apply,Pi.add_apply,singleRealLink_mean,Pi.zero_apply]
  ring

theorem plaquetteLoop_divergence (x : Site4D L) (μ ν : Fin 4) :
    gaugeDivergence (plaquetteLoop x μ ν)=0 := by
  funext y
  change gaugeDivergenceLinear L (plaquetteLoop x μ ν) y=0
  unfold plaquetteLoop
  simp only [map_sub,map_add,Pi.sub_apply,Pi.add_apply]
  change gaugeDivergence (singleRealLink x μ) y + gaugeDivergence (singleRealLink (shiftSite x μ) ν) y -
    gaugeDivergence (singleRealLink (shiftSite x ν) μ) y-gaugeDivergence (singleRealLink x ν) y=0
  simp only [singleRealLink_divergence,shiftSite_comm x ν μ]
  ring

theorem plaquetteLoop_fieldStrength (hL : ∀ i, 2≤L i) (x : Site4D L) (μ ν : Fin 4)
    (hμν : μ≠ν) : fieldStrength (plaquetteLoop x μ ν) μ ν x=4 := by
  have hμ : shiftSite x μ≠x := shiftSite_ne_self_of_ge2 hL x μ
  have hν : shiftSite x ν≠x := shiftSite_ne_self_of_ge2 hL x ν
  unfold fieldStrength fwdDiff plaquetteLoop
  norm_num [singleRealLink,Pi.add_apply,Pi.sub_apply,hμν,hμν.symm,hμ,hμ.symm,hν,hν.symm]

omit [∀ μ, NeZero (L μ)] in
theorem plaquetteLoop_integer (x : Site4D L) (μ ν : Fin 4) (p : Link4D L) :
    ∃ k : ℤ, plaquetteLoop x μ ν p=(k:ℝ) := by
  let k (y : Site4D L) (i : Fin 4) : ℤ := if p=(y,i) then 1 else 0
  refine ⟨k x μ+k (shiftSite x μ) ν-k (shiftSite x ν) μ-k x ν,?_⟩
  simp [k,plaquetteLoop,singleRealLink,Pi.add_apply,Pi.sub_apply]

def plaquetteUnitLoop (x : Site4D L) (μ ν : Fin 4) : NoncompactGaugeConfig L :=
  (1/4:ℝ)•plaquetteLoop x μ ν

theorem plaquetteUnitLoop_fieldStrength (hL : ∀ i, 2≤L i) (x : Site4D L) (μ ν : Fin 4)
    (hμν : μ≠ν) : fieldStrength (plaquetteUnitLoop x μ ν) μ ν x=1 := by
  rw [plaquetteUnitLoop,fieldStrength_smul,plaquetteLoop_fieldStrength hL x μ ν hμν]
  norm_num

theorem plaquetteUnitLoop_mean (x : Site4D L) (μ ν : Fin 4) :
    harmonicMean L (plaquetteUnitLoop x μ ν)=0 := by
  rw [plaquetteUnitLoop,map_smul,plaquetteLoop_mean,smul_zero]

theorem plaquetteUnitLoop_divergence (x : Site4D L) (μ ν : Fin 4) :
    gaugeDivergence (plaquetteUnitLoop x μ ν)=0 := by
  change gaugeDivergenceLinear L (plaquetteUnitLoop x μ ν)=0
  rw [plaquetteUnitLoop,map_smul]
  rw [show gaugeDivergenceLinear L (plaquetteLoop x μ ν)=0 from plaquetteLoop_divergence x μ ν,smul_zero]

theorem plaquetteUnitLoop_sq_sum_le (x : Site4D L) (μ ν : Fin 4) :
    ∑ p : Link4D L,(plaquetteUnitLoop x μ ν p)^2≤1 := by
  have h (p : Link4D L) : (plaquetteUnitLoop x μ ν p)^2≤
      (1/4:ℝ)*((singleRealLink x μ p)^2+(singleRealLink (shiftSite x μ) ν p)^2+
        (singleRealLink (shiftSite x ν) μ p)^2+(singleRealLink x ν p)^2) := by
    unfold plaquetteUnitLoop plaquetteLoop
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    nlinarith [sq_nonneg (singleRealLink x μ p-singleRealLink (shiftSite x μ) ν p),
      sq_nonneg (singleRealLink x μ p+singleRealLink (shiftSite x ν) μ p),
      sq_nonneg (singleRealLink x μ p+singleRealLink x ν p),
      sq_nonneg (singleRealLink (shiftSite x μ) ν p+singleRealLink (shiftSite x ν) μ p),
      sq_nonneg (singleRealLink (shiftSite x μ) ν p+singleRealLink x ν p),
      sq_nonneg (singleRealLink (shiftSite x ν) μ p-singleRealLink x ν p)]
  refine (Finset.sum_le_sum fun p _ ↦ h p).trans ?_
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib,singleRealLink_sq_sum]
  norm_num

theorem maxwellAction_linkEnergy_le (A : NoncompactGaugeConfig L) :
    maxwellAction A≤16*∑ p : Link4D L,(A p)^2 := by
  have hb (x : Site4D L) (μ ν : Fin 4) :
      (fieldStrength A μ ν x)^2≤4*((A (shiftSite x μ,ν))^2+(A (x,ν))^2+
        (A (shiftSite x ν,μ))^2+(A (x,μ))^2) := by
    unfold fieldStrength fwdDiff
    nlinarith [sq_nonneg (A (shiftSite x μ,ν)+A (x,ν)),
      sq_nonneg (A (shiftSite x μ,ν)+A (shiftSite x ν,μ)),
      sq_nonneg (A (shiftSite x μ,ν)-A (x,μ)),
      sq_nonneg (A (x,ν)-A (shiftSite x ν,μ)),
      sq_nonneg (A (x,ν)+A (x,μ)),
      sq_nonneg (A (shiftSite x ν,μ)+A (x,μ))]
  unfold maxwellAction
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ hb x μ ν)
    (by norm_num)).trans ?_
  simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  rw [← mul_assoc,show (1/4:ℝ)*4=1 by norm_num,one_mul]
  have h₁ : (∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,(A (shiftSite x μ,ν))^2)=
      4*(∑ p : Link4D L,(A p)^2) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _μ : Fin 4,∑ x : Site4D L,∑ ν : Fin 4,(A (x,ν))^2 :=
        Finset.sum_congr rfl (fun μ _ ↦ sum_shiftSite_real μ (fun x ↦ ∑ ν : Fin 4,(A (x,ν))^2))
      _ = _ := by rw [Fintype.sum_prod_type]; simp [Finset.sum_const,nsmul_eq_mul]
  have h₂ : (∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,(A (x,ν))^2)=
      4*(∑ p : Link4D L,(A p)^2) := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  have h₃ : (∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,(A (shiftSite x ν,μ))^2)=
      4*(∑ p : Link4D L,(A p)^2) := by
    calc
      _ = ∑ x : Site4D L,∑ ν : Fin 4,∑ μ : Fin 4,(A (shiftSite x ν,μ))^2 :=
        Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
      _ = _ := h₁
  have h₄ : (∑ x : Site4D L,∑ μ : Fin 4,∑ ν : Fin 4,(A (x,μ))^2)=
      4*(∑ p : Link4D L,(A p)^2) := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  rw [h₁,h₂,h₃,h₄]
  linarith

theorem plaquetteUnitLoop_maxwell_le (x : Site4D L) (μ ν : Fin 4) :
    maxwellAction (plaquetteUnitLoop x μ ν)≤16 :=
  (maxwellAction_linkEnergy_le _).trans (by
    simpa using mul_le_mul_of_nonneg_left (plaquetteUnitLoop_sq_sum_le x μ ν) (by norm_num : (0:ℝ)≤16))

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
