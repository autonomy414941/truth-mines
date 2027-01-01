/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.GrowingCube.EnergyWindows
public import TruthMines.Results.YangMills4DMassGap.SU2ChordIncidence
public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Twist
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The exact energy normalization of the growing SU(2) cubes

At zero coupling the single-link center change makes each plaquette
trace odd; the four actual boundary links are distinct. The full
energy is bounded by precisely 48L⁴ on the p=L, spatial 2L box.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace TruthMines.Results.YangMills4DMassGap.GrowingCube

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer WilsonThermal WilsonGradient CenterFlux
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.RenyiAngle
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open _root_.MeasureTheory Filter Set Finset
open scoped BigOperators Topology

private theorem haar_plaquette_trace_zero (L:Fin 4→ℕ)[∀i,NeZero (L i)]
    (hL:∀i,2≤L i) (p:Plaquette4D L) :
    (∫U,((plaquetteHolonomy U p).1.trace.re)/(2:ℝ) ∂configHaar 2 L)=0:=by
  classical
  let s:Link4D L→Bool:=fun e=>decide (e=plaquetteEdge p 0)
  let c:GaugeConfig 2 L:=fun e=>signElement (s e)
  have hinj:=BesselEnergy.plaquetteEdge_injective L hL p
  have hn (j:Fin 4) (hj:j≠0):plaquetteEdge p j≠plaquetteEdge p 0:=
    fun h=>hj (hinj h)
  have hs:boundarySign s p=true:=by
    change ((s (plaquetteEdge p 0) ^^ s (plaquetteEdge p 1)) ^^ s (plaquetteEdge p 2)) ^^ s (plaquetteEdge p 3)=true
    simp [s,hn (1:Fin 4) (by decide),hn (2:Fin 4) (by decide),hn (3:Fin 4) (by decide)]
  let f:GaugeConfig 2 L→ℝ:=fun U=>(plaquetteHolonomy U p).1.trace.re/2
  have hflip (U:GaugeConfig 2 L):f (flipConfig s U)=-f U:=by
    dsimp [f]
    rw [plaquetteHolonomy_flipConfig,hs,flip_true_val,Matrix.trace_neg,Complex.neg_re]
    ring
  have h:=integral_mul_left_eq_self (μ:=configHaar 2 L) f c
  change (∫U,f (flipConfig s U) ∂configHaar 2 L)=(∫U,f U ∂configHaar 2 L) at h
  simp_rw [hflip,integral_neg] at h
  change (∫U,f U ∂configHaar 2 L)=0
  linarith

variable (L:ℕ)[NeZero L]
local notation "cubeSpatial" => (twoBoxStage L 0)
local notation "Box" => (Fin.cons L cubeSpatial : Fin 4→ℕ)

theorem growingCube_plaquette_count : Fintype.card (Plaquette4D Box)=48*L^4:=by
  rw [Wegner.card_plaquette4D]
  simp [Site4D,Fintype.card_pi,ZMod.card,Fin.prod_univ_succ,twoBoxStage]
  ring

/-- Physical energy on the actual growing cube, with no additive shift. -/
def cubeMean : ℝ→ℝ:=fullMean (S:=cubeSpatial) (N:=2) (p:=L)

theorem cubeMean_zero (hL:2≤L) : cubeMean L 0=0:=by
  unfold cubeMean fullMean
  rw [wilsonMeasure_zero]
  simp_rw [fullEnergy_eq_sum]
  rw [integral_finsetSum]
  · apply sum_eq_zero
    intro p _
    apply haar_plaquette_trace_zero
    intro i
    refine Fin.cases hL (fun j=>?_) i
    simp [twoBoxStage]
    omega
  · intro p _
    exact ((Complex.continuous_re.comp ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem cubeMean_le (b:ℝ) : cubeMean L b≤48*(L:ℝ)^4:=by
  unfold cubeMean
  rw [fullMean_eq_action,growingCube_plaquette_count,Nat.cast_mul,Nat.cast_pow]
  have hn:0≤∫U:GaugeConfig 2 Box,wilsonAction 1 U ∂wilsonMeasure 2 Box b:=by
    apply integral_nonneg
    intro U
    simp only [wilsonAction,one_mul]
    exact sum_nonneg fun p _=>plaquetteDefect_nonneg (by decide) U p
  norm_num
  linarith

/-- Dimensionless energy per actual plaquette. -/
def cubeEnergyDensity (b:ℝ) : ℝ:=cubeMean L b/(48*(L:ℝ)^4)

/-- Actual normalized window uncertainty, with exactly the 48L⁴
plaquette normalization in the paper. -/
theorem cube_energy_window {a b:ℝ} (ha:0<a) (hab:a<b)
    (h0:growingLogPurity 2 L 0 a=23/1000)
    (h1:growingLogPurity 2 L 0 b=3/50)
    {m:ℕ}(hp:L=2*m+2)(hm:0<m) :
    (angle (3/50)-angle (23/1000))^2/(48*(L:ℝ)^4)≤
      (b-a)*(cubeEnergyDensity L b-cubeEnergyDensity L a) := by
  have h0':actualWilsonLogPurity (S:=cubeSpatial) (N:=2) (p:=L) a=23/1000:=by simpa [growingLogPurity] using h0
  have h1':actualWilsonLogPurity (S:=cubeSpatial) (N:=2) (p:=L) b=3/50:=by simpa [growingLogPurity] using h1
  have h:=actual_energy_window_uncertainty (S:=cubeSpatial) (N:=2) (p:=L) ha hab h0' h1' hp hm
  have hL:0<(L:ℝ):=by exact_mod_cast (NeZero.pos L)
  have hD:0<48*(L:ℝ)^4 := by positivity
  unfold cubeEnergyDensity
  rw [←sub_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right h hD.le

theorem cube_energy_window_numeric {a b:ℝ} (ha:0<a) (hab:a<b)
    (h0:growingLogPurity 2 L 0 a=23/1000)
    (h1:growingLogPurity 2 L 0 b=3/50)
    {m:ℕ}(hp:L=2*m+2)(hm:0<m) :
    (358/1000000:ℝ)/(L:ℝ)^4≤(b-a)*(cubeEnergyDensity L b-cubeEnergyDensity L a):=by
  apply le_trans _ (cube_energy_window L ha hab h0 h1 hp hm)
  have h:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤13125/100000) window_angle_separation 2
  have hL:0<(L:ℝ):=by exact_mod_cast NeZero.pos L
  apply (le_div_iff₀ (by positivity : 0<48*(L:ℝ)^4)).mpr
  have he:((358/1000000:ℝ)/(L:ℝ)^4)*(48*(L:ℝ)^4) = 48*(358/1000000:ℝ):=by
    field_simp
  rw [he]
  linarith

/-- The integrated physical Gibbs variance over the entire positive
coupling axis is at most the exact number of plaquettes. -/
theorem cube_fullVariance_integral_bound (hL:2≤L) :
    IntegrableOn (fullVariance (S:=cubeSpatial) (N:=2) (p:=L)) (Ioi 0) ∧
      (∫ b in Ioi (0:ℝ),fullVariance (S:=cubeSpatial) (N:=2) (p:=L) b)≤48*(L:ℝ)^4 := by
  let U:=cubeMean L
  let V:=fullVariance (S:=cubeSpatial) (N:=2) (p:=L)
  let l:=⨆ b:ℝ,U b
  have hmono:Monotone U:=fullMean_mono
  have hbdd:BddAbove (range U):=⟨48*(L:ℝ)^4,by rintro _ ⟨b,rfl⟩;exact cubeMean_le L b⟩
  have ht:Tendsto U atTop (𝓝 l):=tendsto_atTop_ciSup hmono hbdd
  have hder (b:ℝ) (_:b∈Ici (0:ℝ)):HasDerivAt U (V b) b:=fullMean_hasDerivAt b
  have hpos (b:ℝ) (_:b∈Ioi (0:ℝ)):0≤V b:=fullVariance_nonneg b
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hder hpos ht,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hder hpos ht]
  change l-cubeMean L 0≤_
  rw [cubeMean_zero L hL,sub_zero]
  apply ciSup_le
  exact cubeMean_le L

end TruthMines.Results.YangMills4DMassGap.GrowingCube
