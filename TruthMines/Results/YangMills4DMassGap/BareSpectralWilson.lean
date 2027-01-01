/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.BareSpectralExcess
import Mathlib.Tactic

/-! # Actual Wilson spectral excess and positive-density limits

Pad actual eigenbasis labels by zero on a common label type. The
padding preserves both trace sums exactly; no assumed identity
between a proxy spectrum and the actual Wilson transfer is used.
An ordering/matching of the excited weights is supplied by the
comparison data, as is the one-sided excess budget.
-/

@[expose] public noncomputable section
open Set Filter Finset MeasureTheory
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open TruthMines.Results.YangMills4DMassGap.TwoTrajectory
open TruthMines.Results.YangMills4DMassGap.TwoSeam
namespace TruthMines.Results.YangMills4DMassGap.SpectralExcess

variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

/-- One genuinely attained positive top mode is omitted. -/
noncomputable def thermalExcited (T:ThermalTransfer H) (p:ℕ)(i:T.Index)(j:T.Index):ℝ:=by
  classical
  exact if j=i then 0 else (T.value j/T.value i)^p

theorem thermalExcited_hasSum (T:ThermalTransfer H){i:T.Index}(hi:0<T.value i)
    {p:ℕ}(hp:0<p):HasSum (thermalExcited T p i) (T.excess p i):=by
  classical
  have he:=hasSum_ite_sub_hasSum ((T.powers p hp).div_const (T.value i^p)) i
  have H:HasSum (fun j:T.Index=>if j=i then 0 else T.value j^p/T.value i^p) (T.excess p i):=by
    simpa only [ThermalTransfer.excess,div_self (pow_pos hi p).ne'] using he
  convert H using 1
  funext j
  by_cases hj:j=i <;> simp [thermalExcited,hj,div_pow]

theorem thermalExcited_sq_hasSum (T:ThermalTransfer H){i:T.Index}(hi:0<T.value i)
    {p:ℕ}(hp:0<p):HasSum (fun j=>(thermalExcited T p i j)^2) (T.excess (2*p) i):=by
  classical
  convert thermalExcited_hasSum T hi (show 0<2*p by omega) using 1
  funext j
  by_cases hj:j=i
  · simp [thermalExcited,hj]
  · simp only [thermalExcited,ite_false,hj]
    rw [←pow_mul,Nat.mul_comm]

variable {ι:Type*}

def paddedThermal (T:ThermalTransfer H)(p:ℕ)(i:T.Index)(e:T.Index↪ι):ι→ℝ:=
  Function.extend e (thermalExcited T p i) (fun _=>0)

theorem paddedThermal_on (T:ThermalTransfer H)(p:ℕ)(i:T.Index)(e:T.Index↪ι)(j:T.Index):
    paddedThermal T p i e (e j)=thermalExcited T p i j:=
  e.injective.extend_apply _ _ _

theorem paddedThermal_off (T:ThermalTransfer H)(p:ℕ)(i:T.Index)(e:T.Index↪ι)
    {j:ι}(hj:j∉Set.range e):paddedThermal T p i e j=0:=by
  unfold paddedThermal
  exact Function.extend_apply' _ _ _ hj

theorem paddedThermal_hasSum (T:ThermalTransfer H){p:ℕ}(hp:0<p){i:T.Index}(hi:0<T.value i)
    (e:T.Index↪ι):HasSum (paddedThermal T p i e) (T.excess p i):=by
  rw [←e.injective.hasSum_iff (fun j hj=>paddedThermal_off T p i e hj)]
  convert thermalExcited_hasSum T hi hp using 1
  funext j
  exact paddedThermal_on T p i e j

theorem paddedThermal_sq_hasSum (T:ThermalTransfer H){p:ℕ}(hp:0<p){i:T.Index}(hi:0<T.value i)
    (e:T.Index↪ι):HasSum (fun j=>(paddedThermal T p i e j)^2) (T.excess (2*p) i):=by
  rw [←e.injective.hasSum_iff (fun j hj=>by rw [paddedThermal_off T p i e hj];norm_num)]
  convert thermalExcited_sq_hasSum T hi hp using 1
  funext j
  simp only [Function.comp_apply,paddedThermal_on]

/-- Actual normalized excited weights, padded by zero only. -/
def thermalWeights (T:ThermalTransfer H){p:ℕ}(hp:0<p){i:T.Index}(hi:0<T.value i)
    (htop:∀ j,T.value j≤T.value i)(e:T.Index↪ι):Weights ι where
  weight:=paddedThermal T p i e
  summable:=(paddedThermal_hasSum T hp hi e).summable
  nonneg:=by
    intro j
    by_cases hj:j∈Set.range e
    · obtain ⟨k,rfl⟩:=hj
      rw [paddedThermal_on]
      classical
      by_cases hk:k=i
      · simp [thermalExcited,hk]
      · simp only [thermalExcited,ite_eq_right hk]
        exact pow_nonneg (div_nonneg (T.nonneg k) hi.le) _
    · rw [paddedThermal_off T p i e hj]
  le_one:=by
    intro j
    by_cases hj:j∈Set.range e
    · obtain ⟨k,rfl⟩:=hj
      rw [paddedThermal_on]
      classical
      by_cases hk:k=i
      · simp [thermalExcited,hk]
      · simp only [thermalExcited,ite_false,hk]
        exact pow_le_one₀ (div_nonneg (T.nonneg k) hi.le) ((div_le_one hi).mpr (htop k))
    · rw [paddedThermal_off T p i e hj];norm_num

theorem thermalWeights_x (T:ThermalTransfer H){p:ℕ}(hp:0<p){i:T.Index}(hi:0<T.value i)
    (htop:∀ j,T.value j≤T.value i)(e:T.Index↪ι):
    (thermalWeights T hp hi htop e).x=T.excess p i:=(paddedThermal_hasSum T hp hi e).tsum_eq

theorem thermalWeights_y (T:ThermalTransfer H){p:ℕ}(hp:0<p){i:T.Index}(hi:0<T.value i)
    (htop:∀ j,T.value j≤T.value i)(e:T.Index↪ι):
    (thermalWeights T hp hi htop e).y=T.excess (2*p) i:=(paddedThermal_sq_hasSum T hp hi e).tsum_eq

/-- Exact equation (8.1) from the genuine thermal trace powers. -/
theorem thermalWeights_defect (T:ThermalTransfer H){p:ℕ}(hp:0<p){i:T.Index}(hi:0<T.value i)
    (htop:∀ j,T.value j≤T.value i)(e:T.Index↪ι):
    (thermalWeights T hp hi htop e).defect=thermalBoxAlpha T p:=by
  unfold Weights.defect Weights.S Weights.P
  rw [thermalWeights_x,thermalWeights_y]
  have hs(r:ℕ):1+T.excess r i=T.Z r/T.value i^r:=by unfold ThermalTransfer.excess;ring
  rw [hs p,hs (2*p),Real.log_div (T.pos p hp).ne' (pow_pos hi _).ne',
    Real.log_div (T.pos _ (by omega)).ne' (pow_pos hi _).ne']
  unfold thermalBoxAlpha
  rw [Real.log_div (pow_ne_zero _ (T.pos p hp).ne') (T.pos _ (by omega)).ne',Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  ring

/-- Every strictly positive excited normalized eigenvalue is the
literal Boltzmann factor of the rescaled bare energy; a zero
eigenvalue has zero weight for every positive temperature period. -/
theorem rescaled_weight_eq_exp {r:ℝ}(hr:0<r)(N L:ℕ):
    r^(2^N*L)=Real.exp (-(L:ℝ)*(-(2:ℝ)^N*Real.log r)):=by
  have h:=Real.exp_nat_mul (Real.log r) (2^N*L)
  rw [Real.exp_log hr] at h
  rw [←h]
  push_cast
  congr 1
  ring

def wilsonWeights (p:ℕ)[NeZero p]{beta:ℝ}(hb:0≤beta)
    (e:(transfer 2 (twoBoxStage p 0) hb).Index↪ι):Weights ι:=
  thermalWeights (transfer 2 (twoBoxStage p 0) hb) (NeZero.pos p)
    (wilsonTop_pos 2 (twoBoxStage p 0) hb) (wilsonTop_max 2 (twoBoxStage p 0) hb) e

theorem wilsonWeights_defect (p:ℕ)[NeZero p]{beta:ℝ}(hb:0≤beta)
    (e:(transfer 2 (twoBoxStage p 0) hb).Index↪ι):
    (wilsonWeights p hb e).defect=wilsonTwoBoxAlpha 2 p hb:=by
  exact thermalWeights_defect _ _ _ _ _

variable {beta:ℕ→ℝ}{hbeta:∀ n,0≤beta n}

def actualBareWeights (n p:ℕ)
    (e:(transfer 2 (twoBoxStage (dyadicSide (n+p)) 0) (hbeta n)).Index↪ι):Weights ι:=
  wilsonWeights (dyadicSide (n+p)) (hbeta n) e

theorem actualBareWeights_defect (W:RetainedWilsonTrajectory beta hbeta)(n p:ℕ)
    (e:(transfer 2 (twoBoxStage (dyadicSide (n+p)) 0) (hbeta n)).Index↪ι):
    (actualBareWeights n p e).defect=W.defect n p:=by
  unfold actualBareWeights
  rw [wilsonWeights_defect,W.defect_eq_bare]

/-- Corollary 9.2 at the specified physical retained box. The spectral
alignment allows zero padding and uses every native eigenbasis label.
All bounds are on true original finite-volume transfer spectra. -/
theorem actual_wilson_excess_bridge (W:RetainedWilsonTrajectory beta hbeta)
    (p N0:ℕ){betaEff:ℝ}(hbEff:0≤betaEff)
    (eW:(transfer 2 (twoBoxStage (dyadicSide p) 0) hbEff).Index↪ι)
    (eB:∀ n,(transfer 2 (twoBoxStage (dyadicSide (n+p)) 0) (hbeta n)).Index↪ι)
    {a D:ℝ}(hW:wilsonTwoBoxAlpha 2 (dyadicSide p) hbEff≤a)(ha:a<3/50)
    (hE:∀ n≥N0,excess (actualBareWeights n p (eB n)) (wilsonWeights (dyadicSide p) hbEff eW)≤D)
    (hbudget:D<Real.exp (3/100:ℝ)-Real.exp (a/2)):
    tailSup W.defect N0 p<(3/50:ℝ):=by
  have hW':(wilsonWeights (dyadicSide p) hbEff eW).defect≤a:=by rwa [wilsonWeights_defect]
  have h(n:ℕ)(hn:N0≤n):W.defect n p≤2*Real.log (Real.exp (a/2)+D) ∧
      2*Real.log (Real.exp (a/2)+D)<(3/50:ℝ):=by
    have hh:=excess_threshold _ _ hW' ha (hE n hn) hbudget
    rwa [actualBareWeights_defect W] at hh
  exact (tailSup_le fun n hn=>(h n hn).1).trans_lt (h N0 le_rfl).2

/-- The exact finite-volume spectral estimate supplies the strict
terminal response maximum criterion when actual L¹ compactness is
independently given. No zero-mode or physical UV transport omitted. -/
theorem actual_excess_terminal_maximum (W:RetainedWilsonTrajectory beta hbeta)
    (p N0:ℕ){betaEff:ℝ}(hbEff:0≤betaEff)
    (eW:(transfer 2 (twoBoxStage (dyadicSide p) 0) hbEff).Index↪ι)
    (eB:∀ n,(transfer 2 (twoBoxStage (dyadicSide (n+p)) 0) (hbeta n)).Index↪ι)
    {a D:ℝ}(hW:wilsonTwoBoxAlpha 2 (dyadicSide p) hbEff≤a)(ha:a<3/50)
    (hE:∀ n≥N0,excess (actualBareWeights n p (eB n)) (wilsonWeights (dyadicSide p) hbEff eW)≤D)
    (hbudget:D<Real.exp (3/100:ℝ)-Real.exp (a/2))
    {Ωs Ωd:Type*}[MeasurableSpace Ωs][MeasurableSpace Ωd]{μs:Measure Ωs}{μd:Measure Ωd}
    (F:ℕ→DensityPair μs μd)(hF:SimultaneousPrecompact F)
    (hidentity:∀ n,(F n).defect=W.defect n p):
    ∃ Q,SimultaneousLimit F Q ∧ Q.defect<(3/50:ℝ) ∧
      ∀ R,SimultaneousLimit F R→R.defect≤Q.defect:=by
  have h:=actual_wilson_excess_bridge W p N0 hbEff eW eB hW ha hE hbudget
  have he:∃ N0,sSup ((fun n=>(F n).defect) '' Ici N0)<(3/50:ℝ):=by
    refine ⟨N0,?_⟩
    simpa only [hidentity,tailSup] using h
  -- Use the same attained maximum and true strict tail-supremum equivalence.
  obtain ⟨η,hη,hU⟩:=(simultaneous_strict_tail_sup_iff F hF (3/50)).mp he
  obtain ⟨Q,hQ,_,hmax,_⟩:=simultaneous_limsup_attained F hF
  exact ⟨Q,hQ,by linarith [hU Q hQ],hmax⟩

end TruthMines.Results.YangMills4DMassGap.SpectralExcess
end
