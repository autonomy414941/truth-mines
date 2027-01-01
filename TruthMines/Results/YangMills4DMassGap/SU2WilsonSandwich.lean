/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SU2PlaquetteTilt
public import TruthMines.Results.YangMills4DMassGap.FiniteProductTilt

/-!
# The true SU(2) Wilson free-energy sandwich

Upper: exact triangular plaquette elimination.
Lower: Jensen's inequality under the independently tilted free-link law,
using the actual plaquette first moments and six-incidence estimate.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Finset Set
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.Core.Probability.VonMisesFisher
open TruthMines.Results.YangMills4DMassGap.AxialSweep

namespace TruthMines.Results.YangMills4DMassGap.BesselEnergy

variable (L : Fin 4 → ℕ) [∀ i,NeZero (L i)]
local notation "T" => maximalAxialCombTree L
local notation "X" => (ChordLinkSub T → SUN 2)

theorem partition_upper (hL : ∀ i,2≤L i) {b : ℝ} (hb : 0<b) :
    partitionFunction 2 L b ≤ I b^(3*Fintype.card (Site4D L)-3) := by
  unfold partitionFunction
  simp_rw [boltzmannWeight_eq_prod_wilsonPlaquetteKernel]
  have hw : Continuous (wilsonPlaquetteKernel b) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_halfTrace))
  have hw0 (U : SUN 2) : 0 ≤ wilsonPlaquetteKernel b U := (Real.exp_pos _).le
  have hw1 (U : SUN 2) : wilsonPlaquetteKernel b U ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have h := re_trace_le_dim_of_mem_unitaryGroup (Matrix.mem_specialUnitaryGroup_iff.mp U.property).1
    unfold halfTrace
    norm_num at h
    nlinarith
  rw [I_eq]
  exact integral_plaquette_product_le L hL (wilsonPlaquetteKernel b) hw hw0 hw1

private theorem one_sub_pow_le (r : ℝ) (hr : 0≤r) (hr1 : r≤1) (n : ℕ) :
    1-r^n ≤ (n:ℝ)*(1-r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := n) hr hr1) (sub_nonneg.mpr hr1)
    linarith

private theorem integral_linkHalfTrace (s : ℝ) (hs : 0<s) (e : ChordLinkSub T) :
    (∫ U : X,halfTrace (U e) ∂chordTilt L s) = resultant 4 s := by
  have hm := measurePreserving_eval (μ := fun _ : ChordLinkSub T => linkTilt s) e
  have hmap : (chordTilt L s).map (fun U => U e) = linkTilt s := hm.map_eq
  have h := integral_map (μ := chordTilt L s) (f := halfTrace)
    (φ := fun U : X => U e) (measurable_pi_apply e).aemeasurable
    continuous_halfTrace.aestronglyMeasurable
  rw [hmap,integral_halfTrace_linkTilt hs] at h
  exact h.symm

private theorem chordTilt_eq_tilted (s : ℝ) :
    chordTilt L s = (chordHaar 2 T).tilted (fun U => ∑ e,s*halfTrace (U e)) := by
  unfold chordTilt linkTilt su2VmfMeasure chordHaar
  simp only [inv_one,mul_one]
  apply pi_tilted_eq
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_halfTrace)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_exp_link (s : ℝ) :
    (∫ U : SUN 2,Real.exp (s*halfTrace U) ∂sunHaar 2) = Real.exp s*I s := by
  rw [I_eq,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun U => by
    change Real.exp (s*halfTrace U) = Real.exp s*Real.exp (-s*(1-halfTrace U))
    rw [← Real.exp_add]
    congr 1
    ring

/-- The lower free energy bound uses all the actual Wilson plaquettes. -/
theorem partition_lower (hL : ∀ i,2≤L i) {b : ℝ} (hb : 0<b) :
    I (6*b)^(3*Fintype.card (Site4D L)+1) ≤ partitionFunction 2 L b := by
  let s := 6*b
  have hs : 0<s := by positivity
  let ν := chordTilt L s
  let μ := chordHaar 2 T
  let N := Fintype.card (ChordLinkSub T)
  have hN : N=3*Fintype.card (Site4D L)+1 := card_chordLinks L
  let W (U : X) := pinnedConfig L U
  let F (U : X) := ∑ e,s*halfTrace (U e)
  let G (U : X) := -wilsonAction b (W U)+∑ e,s*(1-halfTrace (U e))
  have hF : Continuous F := continuous_finsetSum _ fun e _ =>
    continuous_const.mul (continuous_halfTrace.comp (continuous_apply e))
  have hG : Continuous G := (continuous_wilsonAction b).comp (continuous_pinnedConfig L) |>.neg.add
    (continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_const.sub
      (continuous_halfTrace.comp (continuous_apply e))))
  have hν : ν=μ.tilted F := chordTilt_eq_tilted L s
  let r := resultant 4 s
  have hr : 0≤r ∧ r≤1 := resultant_four_mem_unit hs
  have hhalf (p : Plaquette4D L) : (∫ U,halfTrace (plaquetteHolonomy (W U) p) ∂ν) =
      r^(activeSlots L p).card := integral_plaquette_halfTrace L hL hs p
  have hcontP (p : Plaquette4D L) : Continuous (fun U : X => halfTrace (plaquetteHolonomy (W U) p)) :=
    continuous_halfTrace.comp ((continuous_plaquetteHolonomy L p).comp (continuous_pinnedConfig L))
  have hIntP (p : Plaquette4D L) :
      Integrable (fun U : X => 1-halfTrace (plaquetteHolonomy (W U) p)) ν :=
    (continuous_const.sub (hcontP p)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntL (e : ChordLinkSub T) :
      Integrable (fun U : X => s*(1-halfTrace (U e))) ν := by
    have hc : Continuous (fun U : X => s*(1-halfTrace (U e))) :=
      continuous_const.mul (continuous_const.sub (continuous_halfTrace.comp (continuous_apply e)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hplaq :
      (∫ U : X,wilsonAction b (W U) ∂ν) ≤ b*6*(N:ℝ)*(1-r) := by
    have he (U : X) : wilsonAction b (W U)=b*∑ p : Plaquette4D L,
        (1-halfTrace (plaquetteHolonomy (W U) p)) := by rfl
    simp_rw [he,integral_const_mul,integral_finsetSum _ fun p _ => hIntP p]
    have hp (p : Plaquette4D L) :
        (∫ U : X,1-halfTrace (plaquetteHolonomy (W U) p) ∂ν) =
        1-r^(activeSlots L p).card := by
      rw [integral_sub (integrable_const _) ((hcontP p).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),hhalf]
      simp [ν]
    simp_rw [hp]
    have hsum : (∑ p : Plaquette4D L,(1-r^(activeSlots L p).card)) ≤ 6*(N:ℝ)*(1-r) := by
      calc
        _ ≤ ∑ p : Plaquette4D L,((activeSlots L p).card:ℝ)*(1-r) :=
          sum_le_sum fun p _ => one_sub_pow_le r hr.1 hr.2 _
        _ = (∑ p : Plaquette4D L,((activeSlots L p).card:ℝ))*(1-r) := by rw [sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          have h := sum_activeSlots_card_le L
          rw [← hN] at h
          exact_mod_cast h) (sub_nonneg.mpr hr.2)
    exact (mul_le_mul_of_nonneg_left hsum hb.le).trans_eq (by ring)
  have hlinks : (∫ U : X,∑ e,s*(1-halfTrace (U e)) ∂ν) = s*(N:ℝ)*(1-r) := by
    rw [integral_finsetSum _ fun e _ => hIntL e]
    have he (e : ChordLinkSub T) :
        (∫ U : X,s*(1-halfTrace (U e)) ∂ν) = s*(1-r) := by
      have hc : Continuous (fun U : X => halfTrace (U e)) :=
        continuous_halfTrace.comp (continuous_apply e)
      have hi : Integrable (fun U : X => halfTrace (U e)) ν :=
        hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_const_mul,integral_sub (integrable_const _) hi,integral_linkHalfTrace L s hs]
      simp [ν,r]
    simp_rw [he,sum_const,card_univ,nsmul_eq_mul]
    unfold N
    ring
  have hGnonneg : 0≤∫ U,G U ∂ν := by
    have hact : Integrable (fun U : X => -wilsonAction b (W U)) ν :=
      ((continuous_wilsonAction b).comp (continuous_pinnedConfig L)).neg.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold G
    rw [integral_add hact (integrable_finsetSum _ fun e _ => hIntL e),integral_neg,hlinks]
    unfold s
    linarith
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all ν fun _ => mem_univ _) (hG.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((Real.continuous_exp.comp hG).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have h1 : (1:ℝ) ≤ ∫ U,Real.exp (G U) ∂ν :=
    (Real.one_le_exp hGnonneg).trans hjensen
  rw [hν,integral_exp_tilted] at h1
  have hsumFG (U : X) : (F+G) U = s*(N:ℝ)-wilsonAction b (W U) := by
    simp only [Pi.add_apply,F,G]
    rw [← add_assoc,add_comm (∑ e,s*halfTrace (U e)) _,add_assoc,← sum_add_distrib]
    have he : (∑ e : ChordLinkSub T,(s*halfTrace (U e)+s*(1-halfTrace (U e)))) =
        (N:ℝ)*s := by
      simp_rw [show ∀ e : ChordLinkSub T,s*halfTrace (U e)+s*(1-halfTrace (U e))=s from fun _ => by ring,
        sum_const,card_univ,nsmul_eq_mul]
      rfl
    rw [he]; ring
  have hnum : (∫ U,Real.exp ((F+G) U) ∂μ) = Real.exp (s*(N:ℝ))*partitionFunction 2 L b := by
    simp_rw [hsumFG,sub_eq_add_neg,Real.exp_add]
    rw [integral_const_mul,partitionFunction_eq_chordHaar_integral 2 L (isRankedForest_maximalAxialCombTree L) b]
    rfl
  have hden : (∫ U,Real.exp (F U) ∂μ) = (Real.exp s*I s)^N := by
    unfold F μ chordHaar
    rw [integral_exp_sum (ι := ChordLinkSub T) (sunHaar 2) (fun u => s*halfTrace u),integral_exp_link]
  rw [hnum,hden,one_le_div (pow_pos (mul_pos (Real.exp_pos s) (I_pos hs)) N),mul_pow,← Real.exp_nat_mul] at h1
  have hpos : 0<Real.exp (s*(N:ℝ)) := Real.exp_pos _
  rw [mul_comm (N:ℝ) s] at h1
  rw [← hN]
  exact (le_of_mul_le_mul_left h1 hpos)

/-- The stated sandwich, where the partition function is already normalized
by the zero-action value (equivalently the raw trace partition times
`exp(-6 V b)`). -/
theorem su2_freeEnergy_sandwich (hL : ∀ i,2≤L i) {b : ℝ} (hb : 0<b) :
    I (6*b)^(3*Fintype.card (Site4D L)+1) ≤ partitionFunction 2 L b ∧
      partitionFunction 2 L b ≤ I b^(3*Fintype.card (Site4D L)-3) :=
  ⟨partition_lower L hL hb,partition_upper L hL hb⟩

end TruthMines.Results.YangMills4DMassGap.BesselEnergy
