/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LogGasLimit
public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.GrossWittenEquilibrium

/-! # Gross–Witten–Wadia large-rank one-plaquette free energy

D. J. Gross and E. Witten, *Possible third-order phase transition in the
large-N lattice gauge theory*, Phys. Rev. D **21** (1980), 446–453,
equations (8), (14), (30), (32), (33). Their coupling λ=g²N corresponds
to t=2/λ here. The partition function is the normalized Haar U(N)
integral of exp(N t Re Tr U). For every t≥0 its log divided by N²
converges to the exact two-phase formula.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology ENNReal
open Finset MeasureTheory Filter Set Matrix
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

open UnitaryWeylIntegration

def grossWittenField (t : ℝ) (u : UN 1) : ℝ := t*(un1Entry u).re

theorem continuous_grossWittenField (t : ℝ) : Continuous (grossWittenField t) :=
  continuous_const.mul (Complex.continuous_re.comp continuous_un1Entry)

/-- The actual single-plaquette U(N) integral at inverse coupling t. -/
def grossWittenPartition (N : ℕ) [NeZero N] (t : ℝ) : ℝ :=
  ∫ U : UN N, Real.exp ((N:ℝ)*t*(Matrix.trace U.val).re) ∂unHaar N

theorem grossWittenPartition_eq_logGas (N : ℕ) [NeZero N] (t : ℝ) :
    grossWittenPartition N t=logGasPartition N (grossWittenField t) := by
  let V := grossWittenField t
  let h : C(FullTorus N,ℂ) := ⟨fun z => (Real.exp ((N:ℝ)*∑ i, V (z i)):ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum _ (fun i _ =>
        (continuous_grossWittenField t).comp (continuous_apply i)))))⟩
  have hs : IsSymmetric h := by
    intro z σ
    change ((Real.exp ((N:ℝ)*∑ i, V (z (σ i)))):ℂ)=((Real.exp ((N:ℝ)*∑ i, V (z i))):ℂ)
    rw [Equiv.sum_comp σ (fun i => V (z i))]
  obtain ⟨f,_,hf,hI⟩ := cue_spectral_law h hs
  have hF (U : UN N) : f U=(Real.exp ((N:ℝ)*t*(Matrix.trace U.val).re):ℂ) := by
    obtain ⟨p,rfl⟩ := conjugationParam_surjective U
    rw [hf]
    change ((Real.exp ((N:ℝ)*∑ i, V (p.2 i))):ℂ) = _
    have he := trace_power_conjugationParam p 1
    simp only [pow_one] at he
    rw [he,Complex.re_sum]
    unfold V grossWittenField
    rw [← Finset.mul_sum,mul_assoc]
  have hEq : (∫ U : UN N, ((Real.exp ((N:ℝ)*t*(Matrix.trace U.val).re)):ℂ) ∂unHaar N) =
      ∫ z : FullTorus N, ((Real.exp ((N:ℝ)*∑ i, V (z i))):ℂ) ∂cueLaw N := by
    change _=(∫ z,h z ∂cueLaw N)
    rw [← hI]
    exact integral_congr_ae (ae_of_all _ (fun U => (hF U).symm))
  rw [integral_complex_ofReal,integral_complex_ofReal] at hEq
  have hEq' := Complex.ofReal_injective hEq
  unfold grossWittenPartition
  rw [hEq',cueLaw,integral_withDensity_eq_integral_toReal_smul]
  · simp only [smul_eq_mul]
    unfold logGasPartition rawLogGasPartition rawLogGasWeight
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ (fun z => by
      dsimp only
      rw [ENNReal.toReal_ofReal (cueDensity_nonneg z),cueDensity]
      dsimp [V]
      ring))
  · exact ENNReal.measurable_ofReal.comp continuous_cueDensity.measurable
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

/-- The small-t phase, including the critical point. -/
theorem grossWitten_logGas_weak {t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    Tendsto (fun N => logGasFreeEnergy N (grossWittenField t)) atTop (𝓝 (t^2/4)) := by
  let ν := weakEquilibrium t
  let : IsProbabilityMeasure ν := weakEquilibrium_probability ht ht1
  have hi (u : UN 1) : Integrable (circleLogKernel u) ν := integrable_weakEquilibrium_log ht ht1 u
  have hc : Continuous (logPotential ν) := by
    rw [show logPotential ν = fun u => -t*(un1Entry u).re/2 by
      funext u; exact weakEquilibrium_potential ht ht1 u]
    exact (continuous_const.mul (Complex.continuous_re.comp continuous_un1Entry)).div_const _
  have he (u : UN 1) : grossWittenField t u+2*logPotential ν u=0 := by
    rw [weakEquilibrium_potential ht ht1]
    unfold grossWittenField
    ring
  have htend := logGasFreeEnergy_tendsto ν hi hc (continuous_grossWittenField t) 0
    (fun u => (he u).le) (ae_of_all _ he)
  have hv : (∫ u, grossWittenField t u ∂ν)=t*(t/2) := by
    unfold grossWittenField
    rw [integral_const_mul]
    have hm := weakEquilibrium_firstMoment ht ht1
    simp only [realCircleMoment,pow_one] at hm
    rw [hm]
  have hE : logEnergy ν= -t*(t/2)/2 := by
    unfold logEnergy
    rw [show logPotential ν = fun u => -t*(un1Entry u).re/2 by
      funext u; exact weakEquilibrium_potential ht ht1 u]
    rw [integral_div,integral_const_mul]
    have hm := weakEquilibrium_firstMoment ht ht1
    simp only [realCircleMoment,pow_one] at hm
    rw [hm]
  rw [hv,hE,show t*(t/2)+ -t*(t/2)/2=t^2/4 by ring] at htend
  exact htend

/-- The large-t phase, including the critical point by agreement. -/
theorem grossWitten_logGas_strong {t : ℝ} (ht : 1≤t) :
    Tendsto (fun N => logGasFreeEnergy N (grossWittenField t)) atTop
      (𝓝 (t-Real.log t/2-3/4)) := by
  have ht0 : 0<t := lt_of_lt_of_le zero_lt_one ht
  let R := (Real.sqrt t)⁻¹
  have hR : 0<R := inv_pos.mpr (Real.sqrt_pos.2 ht0)
  have hR1 : R≤1 := inv_le_one_of_one_le₀ (by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht)
  have htR : t*R^2=1 := by
    unfold R
    rw [inv_pow,Real.sq_sqrt ht0.le,mul_inv_cancel₀ ht0.ne']
  let ν := arcEquilibrium R hR.le hR1
  let : NullSingletonClass ν := arcEquilibrium_nullSingleton hR hR1
  have hi (u : UN 1) : Integrable (circleLogKernel u) ν := integrable_arcEquilibrium_log hR hR1 u
  have hc : Continuous (logPotential ν) := continuous_arcPotential hR hR1
  let C := t+2*Real.log R-1
  have hb (u : UN 1) : grossWittenField t u+2*logPotential ν u≤C :=
    arcPotential_variational hR hR1 htR u
  have he : ∀ᵐ u ∂ν, grossWittenField t u+2*logPotential ν u=C :=
    arcPotential_variational_support hR hR1 htR
  have htend := logGasFreeEnergy_tendsto ν hi hc (continuous_grossWittenField t) C hb he
  have hv : (∫ u, grossWittenField t u ∂ν)=t*(1-R^2/2) := by
    unfold grossWittenField
    rw [integral_const_mul]
    have hm := arcEquilibrium_firstMoment R hR.le hR1
    simp only [realCircleMoment,pow_one] at hm
    rw [hm]
  have hC : (∫ u,grossWittenField t u ∂ν)+2*logEnergy ν=C := by
    have hh := integral_congr_ae he
    have hV : Integrable (grossWittenField t) ν :=
      (continuous_grossWittenField t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hU : Integrable (fun u => 2*logPotential ν u) ν :=
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
    rw [integral_add hV hU,integral_const_mul,integral_const] at hh
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hh
    change (∫ u,grossWittenField t u ∂ν)+2*logEnergy ν=C at hh
    exact hh
  have hlog : Real.log R= -Real.log t/2 := by
    unfold R
    rw [Real.log_inv,Real.log_sqrt ht0.le]
    ring
  have hvalue : (∫ u,grossWittenField t u ∂ν)+logEnergy ν=t-Real.log t/2-3/4 := by
    rw [hv] at hC ⊢
    dsimp [C] at hC
    nlinarith
  rw [hvalue] at htend
  exact htend

/-- Free energy along all positive matrix ranks, indexed by N=n+1. -/
def grossWittenFreeEnergy (n : ℕ) (t : ℝ) : ℝ :=
  Real.log (grossWittenPartition (n+1) t)/((n+1:ℕ):ℝ)^2

/-- The full Gross–Witten–Wadia free-energy theorem at every nonnegative
inverse coupling, with the genuine normalized Haar U(N) integral. -/
theorem gross_witten_wadia (t : ℝ) (ht : 0≤t) :
    Tendsto (fun n => grossWittenFreeEnergy n t) atTop
      (𝓝 (if t≤1 then t^2/4 else t-Real.log t/2-3/4)) := by
  have he : (fun n => grossWittenFreeEnergy n t) =
      fun n => logGasFreeEnergy (n+1) (grossWittenField t) := by
    funext n
    rw [grossWittenFreeEnergy,grossWittenPartition_eq_logGas,logGasFreeEnergy]
  rw [he]
  by_cases ht1 : t≤1
  · rw [ite_eq_left ht1]
    exact (grossWitten_logGas_weak ht ht1).comp ((tendsto_add_atTop_iff_nat 1).2 tendsto_id)
  · rw [ite_eq_right ht1]
    exact (grossWitten_logGas_strong (le_of_lt (lt_of_not_ge ht1))).comp
      ((tendsto_add_atTop_iff_nat 1).2 tendsto_id)


/-- Source coupling convention λ = g²N > 0, with t = 2/λ. -/
theorem gross_witten_wadia_source_coupling (coupling : ℝ) (hcpl : 0<coupling) :
    Tendsto (fun n => grossWittenFreeEnergy n (2/coupling)) atTop
      (𝓝 (if 2≤coupling then 1/coupling^2 else 2/coupling-Real.log (2/coupling)/2-3/4)) := by
  have h := gross_witten_wadia (2/coupling) (by positivity)
  by_cases hcpl2 : 2≤coupling
  · rw [ite_eq_left hcpl2]
    rw [ite_eq_left ((div_le_one hcpl).2 hcpl2)] at h
    have he : (2/coupling)^2/4=1/coupling^2 := by field_simp; ring
    rwa [he] at h
  · rw [ite_eq_right hcpl2]
    rw [ite_eq_right (fun h => hcpl2 ((div_le_one hcpl).1 h))] at h
    exact h

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
