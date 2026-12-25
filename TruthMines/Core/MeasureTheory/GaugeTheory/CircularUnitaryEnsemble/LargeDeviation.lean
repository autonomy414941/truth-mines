/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LargeDeviationLaw
public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LargeDeviationEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # Hiai–Petz large deviation theorem for random unitary matrices

F. Hiai and D. Petz, *A large deviation theorem for the empirical
eigenvalue distribution of random unitary matrices*, Ann. Inst. H.
Poincaré Probab. Statist. 36(1) (2000), 71–85, main theorem, (1.1)–(1.2).

For every real continuous external field V = −Q the actual empirical
eigenvalue probability of tilted Haar U(N) obeys a good large-deviation
principle at speed N², in the full weak topology. No regularity,
atomlessness or prescribed equilibrium measure is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter Set Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
attribute [local instance] spectralBorel
local instance : BorelSpace (ProbabilityMeasure (UN 1)) := ⟨rfl⟩

/-- Infimum on a spectral event, with the empty infimum equal to infinity. -/
def eventRate (V : C(UN 1,ℝ)) (F : Set (ProbabilityMeasure (UN 1))) : ℝ≥0∞ :=
  ⨅ P∈F, unitaryRate V P

theorem eventRate_le (V : C(UN 1,ℝ)) {F : Set (ProbabilityMeasure (UN 1))}
    {P : ProbabilityMeasure (UN 1)} (hP : P∈F) : eventRate V F≤unitaryRate V P :=
  (iInf_le _ P).trans (iInf_le _ hP)

private theorem ofReal_lt_of_coe_lt {x : ℝ} (hx : 0≤x) {r : ℝ≥0∞}
    (h : (x:EReal)<(r:EReal)) : ENNReal.ofReal x<r := by
  apply EReal.coe_ennreal_lt_coe_ennreal_iff.mp
  rw [EReal.coe_ennreal_ofReal,max_eq_left hx]
  exact h

private theorem of_coe_lt_ofReal_lt {x : ℝ} {r : ℝ≥0∞}
    (h : (r:EReal)<(x:EReal)) : r<ENNReal.ofReal x := by
  have hx : 0≤x := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg r).trans h.le)
  apply EReal.coe_ennreal_lt_coe_ennreal_iff.mp
  rw [EReal.coe_ennreal_ofReal,max_eq_left hx]
  exact h

private theorem cost_gt_of_rate_gt (V : C(UN 1,ℝ)) (P : ProbabilityMeasure (UN 1))
    {y : ℝ} (hy : 0≤y) (h : ENNReal.ofReal y < unitaryRate V P) :
    ENNReal.ofReal (y+(unitaryMinimumCost V).toReal)<unitaryCost V P := by
  apply lt_of_not_ge
  intro hh
  apply h.not_ge
  apply tsub_le_iff_right.2
  rw [← ENNReal.ofReal_toReal (unitaryMinimumCost_ne_top V),
    ← ENNReal.ofReal_add hy ENNReal.toReal_nonneg]
  exact hh

private theorem cost_lt_of_rate_lt (V : C(UN 1,ℝ)) (P : ProbabilityMeasure (UN 1))
    {y : ℝ} (hy : 0≤y) (h : unitaryRate V P < ENNReal.ofReal y) :
    unitaryCost V P<ENNReal.ofReal (y+(unitaryMinimumCost V).toReal) := by
  rw [ENNReal.ofReal_add hy ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (unitaryMinimumCost_ne_top V)]
  exact (ENNReal.sub_lt_iff_lt_right (unitaryMinimumCost_ne_top V)
    (unitaryMinimumCost_le V P)).mp h

/-- Closed-set form of the exponential upper bound, with every real
rate strictly below the infimum on the closed set. -/
theorem tiltedSpectralLaw_eventually_upper (V : C(UN 1,ℝ))
    {F : Set (ProbabilityMeasure (UN 1))} (hF : IsClosed F) {x : ℝ}
    (hx : (x:EReal)<(eventRate V F:EReal)) :
    ∀ᶠ n : ℕ in atTop, tiltedSpectralLaw (n+1) V F ≤
      ENNReal.ofReal (Real.exp (-((n+1:ℕ):ℝ)^2*x)) := by
  by_cases hxn : x<0
  · filter_upwards [] with n
    let := tiltedSpectralLaw_probability (n+1) V
    have hp : tiltedSpectralLaw (n+1) V F≤1 := by
      simpa using measure_mono (μ:=tiltedSpectralLaw (n+1) V) (subset_univ F)
    apply hp.trans
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by
      have h := mul_nonneg (sq_nonneg ((n+1:ℕ):ℝ)) (neg_nonneg.mpr hxn.le)
      nlinarith))
  have hx0 := le_of_not_gt hxn
  obtain ⟨y,hxy,hy⟩ := EReal.exists_between_coe_real hx
  have hxy' : x<y := EReal.coe_lt_coe_iff.mp hxy
  have hy0 : 0≤y := hx0.trans hxy'.le
  let m := (unitaryMinimumCost V).toReal
  let B := unitaryPressure V
  let C := Real.log 3+‖V‖
  let a := y+m
  let b := (x+y)/2+m
  let ε := (y-x)/4
  have hε : 0<ε := by dsimp [ε]; linarith
  have hba : b<a := by dsimp [a,b]; linarith
  have hcost (P : ProbabilityMeasure (UN 1)) (hP : P∈F) :
      ENNReal.ofReal a<unitaryCost V P :=
    cost_gt_of_rate_gt V P hy0 ((ofReal_lt_of_coe_lt hy0 hy).trans_le (eventRate_le V hP))
  have hp := unitaryRawFreeEnergy_tendsto V
  filter_upwards [eventually_restrictedRawPartition_upper V hF hcost hba,
    hp.eventually (Ioi_mem_nhds (show B-ε<unitaryPressure V by dsimp [B]; linarith))]
    with n hn hden
  let N := n+1
  have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by dsimp [N]; omega)
  have hZ := rawLogGasPartition_pos N V.continuous
  have hden' : Real.exp ((N:ℝ)^2*(B-ε))≤rawLogGasPartition N V := by
    rw [← Real.exp_log hZ,Real.exp_le_exp,mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hN)).mp hden.le
  have hcomp : Real.exp ((N:ℝ)^2*(C-b)) ≤
      Real.exp ((N:ℝ)^2*(B-ε))*Real.exp (-(N:ℝ)^2*x) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    have h : C-b≤B-ε-x := by dsimp [C,b,B,unitaryPressure,ε,m]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (N:ℝ))]
  rw [tiltedSpectralLaw_apply _ V hF.measurableSet]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hZ).2
  rw [mul_comm]
  exact hn.trans (hcomp.trans (mul_le_mul_of_nonneg_right hden' (Real.exp_pos _).le))

/-- Open-set lower bound, with every real rate strictly above the infimum
on the open set. Infinite-cost probabilities do not impose fake finite
constraints. -/
theorem tiltedSpectralLaw_eventually_lower (V : C(UN 1,ℝ))
    {G : Set (ProbabilityMeasure (UN 1))} (hG : IsOpen G) {x : ℝ}
    (hx : (eventRate V G:EReal)<(x:EReal)) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.exp (-((n+1:ℕ):ℝ)^2*x))≤
      tiltedSpectralLaw (n+1) V G := by
  obtain ⟨y,hy,hyx⟩ := EReal.exists_between_coe_real hx
  have hyx' : y<x := EReal.coe_lt_coe_iff.mp hyx
  have hy0 : 0≤y := EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans hy.le)
  have hInf : eventRate V G<ENNReal.ofReal y := of_coe_lt_ofReal_lt hy
  obtain ⟨P,hP⟩ := iInf_lt_iff.mp hInf
  obtain ⟨hPG,hPy⟩ := iInf_lt_iff.mp hP
  let m := (unitaryMinimumCost V).toReal
  let B := unitaryPressure V
  let ε := (x-y)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  have hcost : unitaryCost V P<ENNReal.ofReal (y+m) := cost_lt_of_rate_lt V P hy0 hPy
  have hp := unitaryRawFreeEnergy_tendsto V
  filter_upwards [eventually_restrictedRawPartition_lower V hG P hPG hcost,
    hp.eventually (Iio_mem_nhds (show unitaryPressure V<B+ε by dsimp [B]; linarith))]
    with n hn hden
  let N := n+1
  have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by dsimp [N]; omega)
  have hZ := rawLogGasPartition_pos N V.continuous
  have hden' : rawLogGasPartition N V≤Real.exp ((N:ℝ)^2*(B+ε)) := by
    rw [← Real.exp_log hZ,Real.exp_le_exp,mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos hN)).mp hden.le
  have hcomp : Real.exp ((N:ℝ)^2*(B+ε))*Real.exp (-(N:ℝ)^2*x)≤
      Real.exp ((N:ℝ)^2*(Real.log 3+‖V‖-(y+m))) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    have h : B+ε-x≤Real.log 3+‖V‖-(y+m) := by dsimp [B,unitaryPressure,ε,m]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (N:ℝ))]
  rw [tiltedSpectralLaw_apply _ V hG.measurableSet]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ hZ).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hden' (Real.exp_pos _).le).trans (hcomp.trans hn)

/-- Extended logarithm of a probability divided by the positive speed.
The logarithm of a zero probability is minus infinity. -/
def scaledSpectralLog (N : ℕ) (p : ℝ≥0∞) : EReal :=
  ENNReal.log (p ^ (((N:ℝ)^2)⁻¹))

theorem scaledSpectralLog_eq (N : ℕ) (p : ℝ≥0∞) :
    scaledSpectralLog N p = (((((N:ℝ)^2)⁻¹):ℝ):EReal)*ENNReal.log p :=
  ENNReal.log_rpow

theorem scaledSpectralLog_monotone (N : ℕ) : Monotone (scaledSpectralLog N) := by
  intro p q hpq
  exact ENNReal.log_monotone (ENNReal.rpow_le_rpow hpq (inv_nonneg.mpr (sq_nonneg _)))

theorem scaledSpectralLog_exp (N : ℕ) [NeZero N] (x : ℝ) :
    scaledSpectralLog N (ENNReal.ofReal (Real.exp (-(N:ℝ)^2*x)))=-(x:EReal) := by
  rw [scaledSpectralLog,ENNReal.log_rpow,ENNReal.log_ofReal_of_pos (Real.exp_pos _),
    Real.log_exp,← EReal.coe_mul,← EReal.coe_neg]
  congr 1
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  field_simp

/-- Closed sets in the native weak topology satisfy the standard extended
logarithmic LDP upper bound. -/
theorem tiltedSpectralLaw_limsup (V : C(UN 1,ℝ)) {F : Set (ProbabilityMeasure (UN 1))}
    (hF : IsClosed F) :
    limsup (fun n : ℕ => scaledSpectralLog (n+1) (tiltedSpectralLaw (n+1) V F)) atTop
      ≤ -(eventRate V F:EReal) := by
  apply (Filter.limsup_le_iff).mpr
  intro t ht
  obtain ⟨y,hy,hyt⟩ := EReal.exists_between_coe_real ht
  have hx : ((-y:ℝ):EReal)<(eventRate V F:EReal) := by
    rw [EReal.coe_neg]
    simpa only [neg_neg] using EReal.neg_lt_neg_iff.2 hy
  filter_upwards [tiltedSpectralLaw_eventually_upper V hF hx] with n hn
  have h := scaledSpectralLog_monotone (n+1) hn
  rw [scaledSpectralLog_exp,EReal.coe_neg,neg_neg] at h
  exact h.trans_lt hyt

/-- Open sets in the native weak topology satisfy the matching standard
extended logarithmic LDP lower bound. -/
theorem tiltedSpectralLaw_liminf (V : C(UN 1,ℝ)) {G : Set (ProbabilityMeasure (UN 1))}
    (hG : IsOpen G) :
    -(eventRate V G:EReal) ≤
      liminf (fun n : ℕ => scaledSpectralLog (n+1) (tiltedSpectralLaw (n+1) V G)) atTop := by
  apply (Filter.le_liminf_iff).mpr
  intro t ht
  obtain ⟨y,hty,hy⟩ := EReal.exists_between_coe_real ht
  have hx : (eventRate V G:EReal)<((-y:ℝ):EReal) := by
    rw [EReal.coe_neg]
    simpa only [neg_neg] using EReal.neg_lt_neg_iff.2 hy
  filter_upwards [tiltedSpectralLaw_eventually_lower V hG hx] with n hn
  have h := scaledSpectralLog_monotone (n+1) hn
  rw [scaledSpectralLog_exp,EReal.coe_neg,neg_neg] at h
  exact hty.trans_le h

/-- The extended integral of −log |z−w| against P × P. Its negative
part is bounded on the circle, so the integral is canonically expressed
by shifting the nonnegative extended integral by log 3. -/
def negativeLogarithmicEnergy (P : ProbabilityMeasure (UN 1)) : EReal :=
  (trueCost P.toMeasure:EReal)-(Real.log 3:EReal)

/-- The rate in precisely the external-field normalization of the source:
negative logarithmic energy minus the field integral plus the limit of
the logarithmic normalizing constant. Taking V = −Q yields (1.2). -/
theorem unitaryRate_source_formula (V : C(UN 1,ℝ)) (P : ProbabilityMeasure (UN 1)) :
    (unitaryRate V P:EReal)=negativeLogarithmicEnergy P-
      ((∫ u,V u ∂P.toMeasure : ℝ):EReal)+(unitaryPressure V:EReal) := by
  unfold negativeLogarithmicEnergy
  by_cases ht : trueCost P.toMeasure=⊤
  · have hJ : unitaryCost V P=⊤ := by simp [unitaryCost,ht]
    have hI : unitaryRate V P=⊤ := ENNReal.sub_eq_top_iff.2 ⟨hJ,unitaryMinimumCost_ne_top V⟩
    rw [hI,ht]
    simp
  · have hJ : unitaryCost V P≠⊤ := ENNReal.add_ne_top.2 ⟨ht,ENNReal.ofReal_ne_top⟩
    have hI : unitaryRate V P≠⊤ := ENNReal.sub_ne_top hJ
    rw [← EReal.coe_ennreal_toReal hI,← EReal.coe_ennreal_toReal ht,
      ← EReal.coe_sub,← EReal.coe_sub,← EReal.coe_add]
    congr 1
    unfold unitaryRate
    rw [ENNReal.toReal_sub_of_le (unitaryMinimumCost_le V P) hJ,unitaryCost,fieldCost,
      ENNReal.toReal_add ht ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (fieldIntegral_le_norm V P))]
    unfold unitaryPressure
    ring

/-- Hiai–Petz (2000), main theorem: actual tilted Haar U(N) spectral
probabilities, speed N², good rate, full open/closed bounds, and the
finite normalizing free energy and the unique zero-rate equilibrium. The indexing N = n+1 omits only rank zero. -/
theorem hiai_petz_large_deviation (V : C(UN 1,ℝ)) :
    (Tendsto (fun n : ℕ => Real.log (∫ U : UN (n+1), unitaryTiltWeight (n+1) V U
      ∂unHaar (n+1))/((n+1:ℕ):ℝ)^2) atTop (𝓝 (unitaryPressure V))) ∧
    (∀ P, (unitaryRate V P:EReal)=negativeLogarithmicEnergy P-
      ((∫ u,V u ∂P.toMeasure : ℝ):EReal)+(unitaryPressure V:EReal)) ∧
    (∀ r : ℝ≥0∞, IsCompact {P | unitaryRate V P≤r}) ∧
    (⨅ P,unitaryRate V P)=0 ∧ (∃! P, unitaryRate V P=0) ∧
    (∀ F : Set (ProbabilityMeasure (UN 1)), IsClosed F →
      limsup (fun n : ℕ => scaledSpectralLog (n+1) (tiltedSpectralLaw (n+1) V F)) atTop
        ≤ -(eventRate V F:EReal)) ∧
    (∀ G : Set (ProbabilityMeasure (UN 1)), IsOpen G →
      -(eventRate V G:EReal) ≤
        liminf (fun n : ℕ => scaledSpectralLog (n+1) (tiltedSpectralLaw (n+1) V G)) atTop) := by
  refine ⟨?_,unitaryRate_source_formula V,unitaryRate_compact_sublevel V,unitaryRate_iInf V,unitaryRate_unique_zero V,
    fun _ hF => tiltedSpectralLaw_limsup V hF,fun _ hG => tiltedSpectralLaw_liminf V hG⟩
  simp_rw [unitaryTilt_partition]
  exact (tendsto_add_atTop_iff_nat 1).2 (unitaryPressure_tendsto V)

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
