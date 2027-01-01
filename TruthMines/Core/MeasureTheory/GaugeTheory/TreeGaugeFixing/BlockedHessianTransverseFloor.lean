/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianTransverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform transverse floor from the exact Bernstein polynomial -/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

theorem linkVec_add (v w : FourierLink) : linkVec (v+w)=linkVec v+linkVec w := by
  ext i
  rfl

theorem linkVec_finset_sum {I : Type*} (s : Finset I) (v : I→FourierLink) :
    linkVec (∑ i∈s,v i)=∑ i∈s,linkVec (v i) := by
  ext i
  simp [linkVec,Finset.sum_apply]

def transverseBlockEnergy (z : FourierLink) (v : FourierCell) : ℝ :=
  (∑ l,aliasDelta z l*fourierEnergy (v l))+
    fourierEnergy (∑ l,transverseSymbol z l (v l))

theorem woodbury_ratio_exact {σ : ℝ} (hs : 0≤σ) (hs' : σ≤15/32) :
    (1-σ)*(2-3*σ)*(2-σ)/(1+32*σ^2/(17-32*σ)+9*σ^4/68)
      =woodburyNumerator σ/woodburyDen σ := by
  have h17 : 0<17-32*σ := by linarith
  have hd := woodburyDen_pos hs hs'
  have hD : 0<1+32*σ^2/(17-32*σ)+9*σ^4/68 := by positivity
  have hcancel : 68*(17-32*σ)*(32*σ^2/(17-32*σ))=68*32*σ^2 := by
    field_simp
  have hden : woodburyDen σ=68*(17-32*σ)*(1+32*σ^2/(17-32*σ)+9*σ^4/68) := by
    rw [mul_add,mul_add,hcancel,mul_one]
    unfold woodburyDen
    ring
  apply (div_eq_div_iff hD.ne' hd.ne').2
  rw [hden]
  unfold woodburyNumerator
  ring

/-- Actual claim 8 transverse block. The use of 11 Bernstein coefficients
is through the exact scalar ratio and the proved high-fiber denominator. -/
theorem transverseBlock_floor {z : FourierLink} (hz : ∀ i,‖z i‖=1) (hRe : ∀ i,0≤(z i).re)
    (hK : 0<coarseDelta z) (v : FourierCell)
    (hv : ∀ l,fourierInner (aliasGradient z l) (v l)=0) :
    (15/8:ℝ)*(∑ l,fourierEnergy (v l))≤transverseBlockEnergy z v := by
  let s := halfS z
  let σ := ∑ i,s i
  have hs := halfS_nonneg z
  have hs' := halfS_le_half hz hRe
  have hσ : 0≤σ := Finset.sum_nonneg fun i _=>hs i
  by_cases hx : 15/32≤σ
  · have hd (l : Vertex) : (15/8:ℝ)≤aliasDelta z l := by
      rw [aliasDelta_eq hz]
      have h := aliasSigma_ge_base s hs' l
      linarith
    unfold transverseBlockEnergy
    rw [Finset.mul_sum]
    have h := Finset.sum_le_sum (fun l (_ : l∈Finset.univ) =>
      mul_le_mul_of_nonneg_right (hd l) (fourierEnergy_nonneg (v l)))
    linarith [fourierEnergy_nonneg (∑ l,transverseSymbol z l (v l))]
  · have hσ' : σ≤15/32 := le_of_not_ge hx
    let W (l : Vertex) := transverseSymbol z l (v l)
    let d (l : Vertex) := aliasDelta z l-15/8
    let a (l : Vertex) := 2*aliasAv s l
    let E (l : Vertex) := fourierEnergy (v l)
    let M := ∑ l∈highAlias,a l^2/d l
    let Mmax := 32*σ^2/(17-32*σ)+9*σ^4/68
    let p := (1-σ)*(2-3*σ)*(2-σ)
    have hMmax : 0≤Mmax := by
      dsimp [Mmax]
      have h17 : 0<17-32*σ := by linarith
      positivity
    have hd (l : Vertex) (hl : l∈highAlias) : 0<d l := by
      have h := aliasSigma_high_half s hs hs' hl
      dsimp [d]
      rw [aliasDelta_eq hz]
      linarith
    have ha (l : Vertex) : 0≤a l := mul_nonneg (by norm_num)
      (aliasAv_nonneg hs (fun i=>(hs' i).trans (by norm_num)) l)
    have hE (l : Vertex) : 0≤E l := fourierEnergy_nonneg _
    have hW (l : Vertex) : ‖linkVec (W l)‖^2≤a l^2*E l := by
      rw [linkVec_normSq]
      have h := transverseSymbol_upper hz hRe hK l (v l)
      dsimp [W,a,E]
      convert h using 1; ring
    have hM : 0≤M := Finset.sum_nonneg fun l hl=>div_nonneg (sq_nonneg _) (hd l hl).le
    have hMle : M≤Mmax := by
      have h := woodbury_high_sum s hs hs' hσ'
      unfold M a d Mmax
      simp_rw [aliasDelta_eq hz]
      convert h using 1
      apply Finset.sum_congr rfl
      intro l _
      ring
    have hwb := weighted_block_sum_lower highAlias (linkVec (W 0))
      (fun l=>linkVec (W l)) a d E hd (fun l _=>hE l) (fun l _=>hW l)
    have hsum : linkVec (W 0)+(∑ l∈highAlias,linkVec (W l))=linkVec (∑ l,W l) := by
      rw [← linkVec_finset_sum,← linkVec_add,add_comm]
      unfold highAlias
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ (0:Vertex))]
    rw [hsum,linkVec_normSq,linkVec_normSq] at hwb
    change fourierEnergy (W 0)/(1+M)≤fourierEnergy (∑ l,W l)+∑ l∈highAlias,d l*E l at hwb
    have hp : 0≤p := by
      unfold p
      have h1 : 0≤1-σ := by linarith
      have h2 : 0≤2-3*σ := by linarith
      have h3 : 0≤2-σ := by linarith
      positivity
    have hlow : p*E 0≤fourierEnergy (W 0) := transverseSymbol_zero_lower hz hRe hK (hv 0) hσ'
    have hratio : woodburyNumerator σ/woodburyDen σ*E 0≤fourierEnergy (W 0)/(1+M) := by
      rw [← woodbury_ratio_exact hσ hσ']
      have hden : (1+32*σ^2/(17-32*σ)+9*σ^4/68)=1+Mmax := by dsimp [Mmax]; ring
      rw [hden]
      change p/(1+Mmax)*E 0≤_
      calc
        _=p*E 0/(1+Mmax) := by ring
        _≤p*E 0/(1+M) := div_le_div_of_nonneg_left (mul_nonneg hp (hE 0))
          (by positivity) (by linarith)
        _≤_ := div_le_div_of_nonneg_right hlow (by positivity)
    have hbase : aliasDelta z 0=4*σ := by rw [aliasDelta_eq hz,aliasSigma_zero]
    have hsep : (∑ l,aliasDelta z l*E l) =
        (15/8:ℝ)*(∑ l,E l)+(4*σ-15/8)*E 0+∑ l∈highAlias,d l*E l := by
      have h : (∑ l,aliasDelta z l*E l)=(∑ l,d l*E l)+(15/8:ℝ)*(∑ l,E l) := by
        rw [Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        unfold d
        ring
      rw [h,← Finset.sum_erase_add Finset.univ (fun l=>d l*E l) (Finset.mem_univ (0:Vertex))]
      change (∑ l∈highAlias,d l*E l)+d 0*E 0+_ =_
      unfold d
      rw [hbase]
      ring
    have hbern := mul_le_mul_of_nonneg_right (woodburyScalar_floor hσ hσ').le (hE 0)
    change (15/8:ℝ)*(∑ l,E l)≤(∑ l,aliasDelta z l*E l)+fourierEnergy (∑ l,W l)
    rw [hsep]
    linarith [hratio.trans hwb]

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
