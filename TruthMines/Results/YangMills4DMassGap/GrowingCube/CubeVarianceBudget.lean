/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.GrowingCube.CubeEnergy

/-! # The exact half-period covariance budget and window RMS inequality

The half-period covariance is a continuous actual Gibbs moment. For
the diagonal spectral score, measurability/integrability in the coupling
is retained explicitly, because the existing spectral API chooses a
basis separately for each coupling. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace TruthMines.Results.YangMills4DMassGap.GrowingCube

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.RenyiAngle
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open _root_.MeasureTheory Filter Set Finset
open scoped BigOperators Topology

variable (L:ℕ)[NeZero L]
local notation "cubeSpatial" => (twoBoxStage L 0)
local notation "Box" => (Fin.cons L cubeSpatial : Fin 4→ℕ)

/-- The squared actual half-period covariance scale. -/
def cubeKSquare (b:ℝ) : ℝ :=
  ((L:ℝ)*Real.sqrt (originalScoreCovariance (S:=cubeSpatial) (N:=2) b ((L/2:ℕ):ZMod L)))^2

theorem cubeKSquare_continuous : Continuous (cubeKSquare L) := by
  let t:ZMod L:=((L/2:ℕ):ZMod L)
  let f:=originalSlabScore (S:=cubeSpatial) (N:=2) (p:=L) 0
  let g:=originalSlabScore (S:=cubeSpatial) (N:=2) (p:=L) t
  have hf:Continuous f:=continuous_originalSlabScore 0
  have hg:Continuous g:=continuous_originalSlabScore t
  have hF:Continuous (fun b=>∫U,f U ∂wilsonMeasure 2 Box b):=
    continuous_iff_continuousAt.mpr fun b=>(hasDerivAt_wilsonMeasure_integral 2 hf b).continuousAt
  have hG:Continuous (fun b=>∫U,f U*g U ∂wilsonMeasure 2 Box b):=
    continuous_iff_continuousAt.mpr fun b=>(hasDerivAt_wilsonMeasure_integral 2 (hf.mul hg) b).continuousAt
  have hc:Continuous (fun b=>originalScoreCovariance (S:=cubeSpatial) (N:=2) b t):=by
    convert hG.sub (hF.pow 2) using 1
    funext b
    exact originalScoreCovariance_eq_pair_minus_mean b t
  exact (continuous_const.mul hc.sqrt).pow 2

private theorem cubeKSquare_le {b:ℝ}(hb:0<b){m:ℕ}(hp:L=2*m+2)(hm:0<m) :
    cubeKSquare L b≤fullVariance (S:=cubeSpatial) (N:=2) (p:=L) b := by
  have h:=actual_energy_variance_hierarchy (S:=cubeSpatial) (N:=2) (p:=L) hb hp hm
  have hl:L/2=m+1:=by omega
  simpa only [cubeKSquare,hl] using h.2.2.1

/-- The paper's L² budget for the actual midpoint covariance,
including integrability over the whole positive half-line. -/
theorem cubeKSquare_integral_bound {m:ℕ}(hp:L=2*m+2)(hm:0<m) :
    IntegrableOn (cubeKSquare L) (Ioi 0) ∧
      (∫ b in Ioi (0:ℝ),cubeKSquare L b)≤48*(L:ℝ)^4 := by
  obtain ⟨hi,hb⟩:=cube_fullVariance_integral_bound L (by omega)
  have hKi:IntegrableOn (cubeKSquare L) (Ioi 0):=by
    apply hi.mono' (cubeKSquare_continuous L).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact cubeKSquare_le L hb hp hm
  refine ⟨hKi,(setIntegral_mono_on hKi hi measurableSet_Ioi (fun b hb=>cubeKSquare_le L hb hp hm)).trans hb⟩

/-- The actual spectral diagonal score, extended by zero outside
positive coupling only to make the function total. -/
def cubeDiagonalVariance (b:ℝ):ℝ :=
  if hb:0<b then scoreVariance (transfer 2 cubeSpatial hb.le) L
    (insertedWilsonSlabTransfer (S:=cubeSpatial) (N:=2) b slabScore) else 0

/-- The mean spectral diagonal score on an actual window satisfies
the exact RMS bound, whenever the spectral choice is integrable there. -/
theorem cube_score_window_mean {a b:ℝ}(ha:0<a)(hab:a<b)
    (h0:growingLogPurity 2 L 0 a=23/1000)
    (h1:growingLogPurity 2 L 0 b=3/50)
    {m:ℕ}(hp:L=2*m+2)(hm:0<m)
    (hI:IntervalIntegrable (cubeDiagonalVariance L) volume a b) :
    (∫ t in a..b,cubeDiagonalVariance L t)/(b-a)≤
      (366*(L:ℝ)^4*(cubeEnergyDensity L b-cubeEnergyDensity L a))^2 := by
  let D:=cubeMean L b-cubeMean L a
  let w:=b-a
  let e:=cubeEnergyDensity L b-cubeEnergyDensity L a
  have hw:0<w:=sub_pos.mpr hab
  have hL:0<(L:ℝ):=by exact_mod_cast NeZero.pos L
  have hD:0≤D:=sub_nonneg.mpr (fullMean_mono (S:=cubeSpatial) (N:=2) (p:=L) hab.le)
  have he:e=D/(48*(L:ℝ)^4):=by dsimp [e,D,cubeEnergyDensity];rw [sub_div]
  have he0:0≤e:=by rw [he];positivity
  have hI':(∫ t in a..b,cubeDiagonalVariance L t)≤D:=
    scoreVariance_window_integral_le (S:=cubeSpatial) (N:=2) (p:=L) ha hab hp hm _ (by
      intro t ht
      simp [cubeDiagonalVariance,ht]) hI
  have h0':actualWilsonLogPurity (S:=cubeSpatial) (N:=2) (p:=L) a=23/1000:=by simpa [growingLogPurity] using h0
  have h1':actualWilsonLogPurity (S:=cubeSpatial) (N:=2) (p:=L) b=3/50:=by simpa [growingLogPurity] using h1
  have hW:=actual_energy_window_uncertainty (S:=cubeSpatial) (N:=2) (p:=L) ha hab h0' h1' hp hm
  have hsep:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤13125/100000) window_angle_separation 2
  have hwD:(13125/100000:ℝ)^2≤w*D:=hsep.trans hW
  have hDe:D=48*(L:ℝ)^4*e:=by rw [he,mul_div_cancel₀ _ (by positivity : (48:ℝ)*(L:ℝ)^4≠0)]
  have hA:D≤(13125/100000:ℝ)*(366*(L:ℝ)^4*e):=by
    rw [hDe]
    have h := mul_le_mul_of_nonneg_right (by norm_num : (48:ℝ)≤(13125/100000)*366)
      (mul_nonneg (pow_nonneg hL.le 4) he0)
    nlinarith only [h]
  let B:=366*(L:ℝ)^4*e
  have hB:0≤B:=by dsimp [B];positivity
  have hD2:D^2≤((13125/100000:ℝ)*B)^2:=pow_le_pow_left₀ hD hA 2
  have hW2:((13125/100000:ℝ)*B)^2≤w*D*B^2:=by
    have h:=mul_le_mul_of_nonneg_right hwD (sq_nonneg B)
    nlinarith only [h]
  have hDpos:0<D:=by
    by_contra! hn
    have heq:D=0:=le_antisymm hn hD
    rw [heq,mul_zero] at hwD
    norm_num at hwD
  have hbnd:D≤w*B^2:=by
    apply (mul_le_mul_iff_right₀ hDpos).mp
    nlinarith only [hD2.trans hW2]
  exact (div_le_div_of_nonneg_right hI' hw.le).trans ((div_le_iff₀ hw).mpr (by linarith [hbnd]))

end TruthMines.Results.YangMills4DMassGap.GrowingCube
