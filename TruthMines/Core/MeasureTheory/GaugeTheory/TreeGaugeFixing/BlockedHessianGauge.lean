/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Actual gauge-invariant Hessian and the zero-momentum fiber

The longitudinal normalization is never divided by a vanishing
momentum. At zero coarse momentum the four harmonic link directions
are controlled by the stabilizing block term itself. This is why the
bare periodic Wilson Hessian cannot be substituted here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

def gaugeVariation (z : FourierLink) (u : Vertex→ℂ) : FourierCell :=
  fun l i=>aliasGradient z l i*u l

theorem gaugeVariation_smul (z : FourierLink) (u : Vertex→ℂ) (l : Vertex) :
    gaugeVariation z u l=u l • aliasGradient z l := by
  funext i
  simp [gaugeVariation,mul_comm]

theorem gaugeVariation_curl (z : FourierLink) (x : FourierCell) (u : Vertex→ℂ) :
    cellCurl z (x+gaugeVariation z u)=cellCurl z x := by
  unfold cellCurl
  apply Finset.sum_congr rfl
  intro l _
  unfold fourierCurlEnergy
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  simp only [Pi.add_apply,gaugeVariation]
  ring

theorem alias_block_gradient {z : FourierLink} (hz : ∀ i,‖z i‖=1) (l : Vertex) :
    blockedSymbol (aliasPhase z l) (aliasGradient z l)=coarseGradient z := by
  unfold aliasGradient
  rw [blockedSymbol_gradient (aliasPhase_unit hz l)]
  funext i
  simp [coarseGradient,aliasPhase_square]

theorem gaugeVariation_block {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (x : FourierCell) (u : Vertex→ℂ) (hu : ∑ l,u l=0) :
    cellBlock z (x+gaugeVariation z u)=cellBlock z x := by
  unfold cellBlock
  simp_rw [Pi.add_apply,blockedSymbol_add,Finset.sum_add_distrib,gaugeVariation_smul,
    blockedSymbol_smul,alias_block_gradient hz]
  have h : (∑ l,u l • coarseGradient z)=0 := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Finset.sum_mul,hu]
  rw [h,add_zero]

theorem stabilizedHessian_gauge {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (k : ℝ) (x : FourierCell) (u : Vertex→ℂ) (hu : ∑ l,u l=0) :
    stabilizedHessian k z (x+gaugeVariation z u)=stabilizedHessian k z x := by
  simp [stabilizedHessian,gaugeVariation_curl,gaugeVariation_block hz x u hu]

theorem coarseDelta_zero_phase {z : FourierLink} (hRe : ∀ i,0≤(z i).re)
    (hK : coarseDelta z=0) : z=1 := by
  have h : coarseGradient z=0 := fourierEnergy_eq_zero.mp hK
  funext i
  have hi := congrFun h i
  change z i^2-1=0 at hi
  have hprod : (z i-1)*(z i+1)=0 := by linear_combination hi
  rcases mul_eq_zero.mp hprod with hh|hh
  · exact sub_eq_zero.mp hh
  · have hn : z i=-1 := eq_neg_of_add_eq_zero_left hh
    have hre := hRe i
    rw [hn] at hre
    norm_num at hre

theorem aliasGradient_zero_momentum (z : FourierLink) (hz : z=1) :
    aliasGradient z 0=0 := by
  subst z
  funext i
  simp [aliasGradient,aliasPhase_zero,fineGradient]

private theorem halfS_unit_one : halfS (1:FourierLink)=0 := by
  funext i
  simp [halfS]

theorem aliasDelta_zero_high {z : FourierLink} (hz : z=1) {l : Vertex} (hl : l∈highAlias) :
    4≤aliasDelta z l := by
  subst z
  have hunit (i : Axis) : ‖(1:FourierLink) i‖=1 := by simp
  rw [aliasDelta_eq hunit,halfS_unit_one]
  have h := aliasSigma_lower_flipCount (0:Axis→ℝ) (fun _=>by simp) l
  have h1 : (1:ℝ)≤flipCount l := by exact_mod_cast flipCount_high hl
  norm_num at h
  linarith

private theorem coarseGradient_one : coarseGradient (1:FourierLink)=0 := by
  funext i
  simp [coarseGradient]

theorem blockedSymbol_zero_low {z : FourierLink} (hz : z=1) (v : FourierLink) :
    blockedSymbol (aliasPhase z 0) v=(2:ℂ) • v := by
  subst z
  rw [aliasPhase_zero]
  funext i
  have h : halfC (1:FourierLink)=1 := by
    funext j
    norm_num [halfC,Complex.normSq_apply]
  norm_num [blockedSymbol,h,coarseGradient_one]

theorem blockedSymbol_zero_high {z : FourierLink} (hz : z=1) {l : Vertex}
    (hl : l∈highAlias) (v : FourierLink) : blockedSymbol (aliasPhase z l) v=0 := by
  subst z
  have hbit : ∃ i : Axis,vertexBit l i=true := by
    contrapose! hl
    revert l
    decide
  obtain ⟨i,hi⟩ := hbit
  have hC : halfC (aliasPhase (1:FourierLink) l) i=0 := by
    simp [aliasPhase,halfC,hi]
  have hprod : (∏ j,halfC (aliasPhase (1:FourierLink) l) j)=0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hC
  have hK : coarseGradient (aliasPhase (1:FourierLink) l)=0 := by
    funext j
    simp [coarseGradient,aliasPhase_square]
  funext j
  simp [blockedSymbol,hprod,hK]

theorem actualHessian_zero_floor {z : FourierLink} (hRe : ∀ i,0≤(z i).re)
    (hK : coarseDelta z=0) (v : FourierCell) (hv : longitudinalMatched z v)
    {k : ℝ} (hk : 1≤k) : 4*cellEnergy v≤stabilizedHessian k z v := by
  have hz := coarseDelta_zero_phase hRe hK
  have h0 := aliasGradient_zero_momentum z hz
  have hI (l : Vertex) : fourierInner (aliasGradient z l) (v l)=0 := by
    rw [hv l,h0]
    simp [fourierInner]
  have hB : cellBlock z v=(2:ℂ) • v 0 := by
    unfold cellBlock
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0:Vertex))]
    change (∑ l∈highAlias,blockedSymbol (aliasPhase z l) (v l))+
      blockedSymbol (aliasPhase z 0) (v 0)=_
    rw [Finset.sum_eq_zero (fun l hl=>blockedSymbol_zero_high hz hl (v l)),
      zero_add,blockedSymbol_zero_low hz]
  have hcurl : cellCurl z v=∑ l,aliasDelta z l*fourierEnergy (v l) := by
    unfold cellCurl
    simp_rw [fourierCurlEnergy_eq,hI,Complex.normSq_zero,sub_zero]
    rfl
  have hD0 : aliasDelta z 0=0 := by rw [aliasDelta,h0]; simp [fourierEnergy]
  have hsum : (4:ℝ)*(∑ l∈highAlias,fourierEnergy (v l))≤
      ∑ l∈highAlias,aliasDelta z l*fourierEnergy (v l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl=>mul_le_mul_of_nonneg_right (aliasDelta_zero_high hz hl)
      (fourierEnergy_nonneg _)
  unfold stabilizedHessian cellEnergy
  rw [hcurl,hB,fourierEnergy_smul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0:Vertex)),
    ← Finset.sum_erase_add Finset.univ (fun l=>aliasDelta z l*fourierEnergy (v l)) (Finset.mem_univ (0:Vertex))]
  rw [hD0,zero_mul,add_zero]
  have h2 : Complex.normSq (2:ℂ)=4 := by norm_num [Complex.normSq_apply]
  rw [h2]
  change 4*((∑ l∈highAlias,fourierEnergy (v l))+fourierEnergy (v 0))≤
    (∑ l∈highAlias,aliasDelta z l*fourierEnergy (v l))+k*(4*fourierEnergy (v 0))
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (fourierEnergy_nonneg (v 0))]

theorem actualHessian_stiff8 {z : FourierLink} (hz : ∀ i,‖z i‖=1) (hRe : ∀ i,0≤(z i).re)
    (v : FourierCell) (hv : longitudinalMatched z v) :
    cellEnergy v≤stabilizedHessian 1 z v := by
  by_cases hK : 0<coarseDelta z
  · exact actualHessian_nonzero_floor hz hRe hK v hv
  · have h0 : coarseDelta z=0 := le_antisymm (le_of_not_gt hK) (fourierEnergy_nonneg _)
    have h := actualHessian_zero_floor hRe h0 v hv (k:=1) (by norm_num)
    have he : 0≤cellEnergy v := Finset.sum_nonneg fun l _=>fourierEnergy_nonneg (v l)
    linarith

theorem actualHessian_stiff16 {z : FourierLink} (hz : ∀ i,‖z i‖=1) (hRe : ∀ i,0≤(z i).re)
    (v : FourierCell) (hv : longitudinalMatched z v) :
    (16/15:ℝ)*cellEnergy v≤stabilizedHessian 2 z v := by
  by_cases hK : 0<coarseDelta z
  · exact actualHessian_nonzero_stiff16 hz hRe hK v hv
  · have h0 : coarseDelta z=0 := le_antisymm (le_of_not_gt hK) (fourierEnergy_nonneg _)
    have h := actualHessian_zero_floor hRe h0 v hv (k:=2) (by norm_num)
    have he : 0≤cellEnergy v := Finset.sum_nonneg fun l _=>fourierEnergy_nonneg (v l)
    linarith

theorem inner_sub_gauge (z : FourierLink) (x : FourierCell) (u : Vertex→ℂ) (l : Vertex) :
    fourierInner (aliasGradient z l) ((x-gaugeVariation z u) l)=
      fourierInner (aliasGradient z l) (x l)-u l*(aliasDelta z l:ℂ) := by
  rw [Pi.sub_apply,gaugeVariation_smul]
  have he : x l-u l • aliasGradient z l=x l+(-u l) • aliasGradient z l := by
    funext i
    simp
    ring
  rw [he,fourierInner_add_right,fourierInner_smul_right,fourierInner_self]
  unfold aliasDelta
  ring

/-- Every actual cell vector has a representative in the stated gauge
complement, with precisely a zero-sum gradient removed. -/
theorem exists_longitudinalMatched {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hRe : ∀ i,0≤(z i).re) (x : FourierCell) :
    ∃ u : Vertex→ℂ, (∑ l,u l)=0 ∧ longitudinalMatched z (x-gaugeVariation z u) := by
  by_cases hK : 0<coarseDelta z
  · have hd := aliasDelta_pos hz hRe hK
    have hdn (l : Vertex) : (aliasDelta z l:ℂ)≠0 := by exact_mod_cast (hd l).ne'
    let S := ∑ l,1/aliasDelta z l
    have hS : 0<S := Finset.sum_pos (fun l _=>one_div_pos.mpr (hd l)) Finset.univ_nonempty
    have hSn : (S:ℂ)≠0 := by exact_mod_cast hS.ne'
    let γ (l : Vertex) := fourierInner (aliasGradient z l) (x l)/(aliasDelta z l:ℂ)
    let C := (∑ l,γ l)/(S:ℂ)
    let u (l : Vertex) := γ l-C/(aliasDelta z l:ℂ)
    have hu : (∑ l,u l)=0 := by
      unfold u
      rw [Finset.sum_sub_distrib]
      have he : (∑ l,C/(aliasDelta z l:ℂ))=C*(S:ℂ) := by
        simp [S,Complex.ofReal_sum,div_eq_mul_inv,Finset.mul_sum]
      rw [he]
      unfold C
      field_simp
      ring
    refine ⟨u,hu,?_⟩
    have hi (l : Vertex) : fourierInner (aliasGradient z l) ((x-gaugeVariation z u) l)=C := by
      rw [inner_sub_gauge]
      unfold u γ
      field_simp [hdn l]
      ring
    intro l
    rw [hi,hi]
  · have h0 : coarseDelta z=0 := le_antisymm (le_of_not_gt hK) (fourierEnergy_nonneg _)
    have hz1 := coarseDelta_zero_phase hRe h0
    have hf := aliasGradient_zero_momentum z hz1
    let γ (l : Vertex) := fourierInner (aliasGradient z l) (x l)/(aliasDelta z l:ℂ)
    let u (l : Vertex) := if l=0 then -(∑ j∈highAlias,γ j) else γ l
    have hu : (∑ l,u l)=0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0:Vertex))]
      change (∑ l∈highAlias,u l)+u 0=0
      have he : (∑ l∈highAlias,u l)=∑ l∈highAlias,γ l := by
        apply Finset.sum_congr rfl
        intro l hl
        have hn : l≠0 := (Finset.mem_erase.mp hl).1
        simp [u,hn]
      rw [he]
      simp [u]
    refine ⟨u,hu,?_⟩
    have hi (l : Vertex) : fourierInner (aliasGradient z l) ((x-gaugeVariation z u) l)=0 := by
      by_cases h : l=0
      · subst l
        rw [hf]
        simp [fourierInner]
      · have hl : l∈highAlias := Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
        have hd : (aliasDelta z l:ℂ)≠0 := by exact_mod_cast (show aliasDelta z l≠0 by linarith [aliasDelta_zero_high hz1 hl])
        rw [inner_sub_gauge]
        simp [u,h,γ,hd]
    intro l
    rw [hi,hi]

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
