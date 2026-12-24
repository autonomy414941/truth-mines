module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.WilsonArea
public import TruthMines.Core.MeasureTheory.GaugeTheory.Vortex.FreeEnergy
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Thermodynamic consequences of vortex condensation

The finite-volume result implies a vanishing odd electric sector and a
positive area-decay exponent for macroscopic half-period Wilson rectangles
on growing tori with polynomially bounded transverse area. No uniqueness
or existence of an infinite-volume continuum gauge field is used.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex

open Filter StaticCharge
open scoped Topology

/-- Exact elementary range in which the geometric ratio in the estimate is less than one. -/
theorem area_ratio_lt_one_iff (β : ℝ) :
    400*(Real.exp (2*β)-1) < 1 ↔ β < Real.log (401/400)/2 := by
  have e : Real.exp (2*β) < 401/400 ↔ 2*β < Real.log (401/400) :=
    Real.lt_log_iff_exp_lt (by norm_num) |>.symm
  constructor <;> intro h
  · have := e.mp (by linarith)
    linarith
  · have := e.mpr (by linarith)
    linarith

variable {Λ : ℕ → Fin 4 → ℕ} [∀ n i, NeZero (Λ n i)]

omit [∀ n i, NeZero (Λ n i)] in
/-- In the stated strong-coupling strip, the exponential absorbs the
transverse prefactor along sequences with growing normal area and an
eventual polynomial bound on transverse area in terms of normal area. -/
theorem errorBudget_tendsto_zero (d : Fin 4) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : β < Real.log (401/400)/2) (p : ℕ)
    (hg : Tendsto (fun n => Λ n d * Λ n 0) atTop atTop)
    (ht : ∀ᶠ n in atTop, transverseArea (Λ n) d ≤ (Λ n d * Λ n 0)^p) :
    Tendsto (fun n => errorBudget (L := Λ n) β d) atTop (𝓝 0) := by
  let k (n : ℕ) := Λ n d * Λ n 0
  let ρ := 400*(Real.exp (2*β)-1)
  have hρ : 0 ≤ ρ := mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one p hρ
    ((area_ratio_lt_one_iff β).mpr hsmall)).comp hg
  apply squeeze_zero' _ _ hlim
  · exact Filter.Eventually.of_forall fun n =>
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ _)
  · filter_upwards [ht] with n hn
    have hp : (transverseArea (Λ n) d : ℝ) ≤ (k n : ℝ)^p := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_right hp (pow_nonneg hρ _)

/-- The ratio of the genuinely twisted and untwisted Wilson partitions tends
to one, including for odd periodic side lengths. -/
theorem twistRatio_tendsto_one (d : Fin 4) (hd : d ≠ 0) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : β < Real.log (401/400)/2) (p : ℕ)
    (hg : Tendsto (fun n => Λ n d * Λ n 0) atTop atTop)
    (ht : ∀ᶠ n in atTop, transverseArea (Λ n) d ≤ (Λ n d * Λ n 0)^p) :
    Tendsto (fun n => twistRatio (L := Λ n) β d) atTop (𝓝 1) := by
  have he := errorBudget_tendsto_zero d hβ hsmall p hg ht
  have lo : Tendsto (fun n => 1-errorBudget (L := Λ n) β d) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub he
  have hi := lo.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have hs := he.eventually_lt_const (by norm_num : (0:ℝ)<1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo (by simpa using hi)
  · exact hs.mono fun n hn => (twistRatio_bounds (L := Λ n) hβ d hd hn).1
  · exact hs.mono fun n hn => (twistRatio_bounds (L := Λ n) hβ d hd hn).2

/-- Vanishing of the actual vortex free-energy cost in the thermodynamic
limit, without an even-period or infinite-volume-state hypothesis. -/
theorem vortexFreeEnergy_tendsto_zero (d : Fin 4) (hd : d ≠ 0) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : β < Real.log (401/400)/2) (p : ℕ)
    (hg : Tendsto (fun n => Λ n d * Λ n 0) atTop atTop)
    (ht : ∀ᶠ n in atTop, transverseArea (Λ n) d ≤ (Λ n d * Λ n 0)^p) :
    Tendsto (fun n => vortexFreeEnergy (L := Λ n) β d) atTop (𝓝 0) := by
  have h := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp
    (twistRatio_tendsto_one d hd hβ hsmall p hg ht)
  simpa [vortexFreeEnergy, Function.comp_def] using h.neg

/-- The physical odd electric sector tends to zero for any choice of
translated center sheet, even or odd periods alike. -/
theorem electricFlux_tendsto_zero (d : Fin 4) (hd : d ≠ 0) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : β < Real.log (401/400)/2) (p : ℕ)
    (hg : Tendsto (fun n => Λ n d * Λ n 0) atTop atTop)
    (ht : ∀ᶠ n in atTop, transverseArea (Λ n) d ≤ (Λ n d * Λ n 0)^p)
    (v : (n : ℕ) → ZMod (Λ n d)) :
    Tendsto (fun n => electricFlux (L := Λ n) β d (v n)) atTop (𝓝 0) := by
  have hr := twistRatio_tendsto_one d hd hβ hsmall p hg ht
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hr).div_const 2
  have hsheet : (fun n => electricFlux (L := Λ n) β d (v n)) =
      (fun n => electricFlux (L := Λ n) β d 0) :=
    funext fun n => electricFlux_eq_zero_sheet β d hd (v n)
  rw [hsheet]
  simpa only [electricFlux, twistRatio, sub_self, zero_div] using h

/-- Every area rate strictly between the geometric ratio and one eventually
bounds the fourth power of the actual winding half-period rectangle. This is
a genuine exponential area bound, not a statement that assumes decay of
the electric sector. -/
theorem halfRectangle_eventually_area (d : Fin 4) (hd : d ≠ 0) {β η : ℝ} (hβ : 0 ≤ β)
    (hη : 400*(Real.exp (2*β)-1) < η) (hη1 : η < 1) (p : ℕ)
    (H M : ℕ → ℕ) (he : ∀ n, Λ n d = 2*H n) (hs : ∀ n, Λ n 0 = 2*M n)
    (hg : Tendsto (fun n => Λ n d*Λ n 0) atTop atTop)
    (ht : ∀ᶠ n in atTop, transverseArea (Λ n) d ≤ (Λ n d*Λ n 0)^p)
    (x : (n : ℕ) → Site4D (Λ n)) :
    Tendsto (fun n => η^(Λ n d*Λ n 0)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
      |rectangleMean β (x n) d 0 (H n) (M n)|^4 ≤ η^(Λ n d*Λ n 0) := by
  let k (n : ℕ) := Λ n d*Λ n 0
  let ρ := 400*(Real.exp (2*β)-1)
  have hρ : 0 ≤ ρ := mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
  have hη0 : 0 < η := lt_of_le_of_lt hρ hη
  refine ⟨(tendsto_pow_atTop_nhds_zero_of_lt_one hη0.le hη1).comp hg, ?_⟩
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one p (div_nonneg hρ hη0.le)
    ((div_lt_one hη0).mpr hη)).comp hg
  have small : ∀ᶠ n in atTop, 32*((k n : ℝ)^p*(ρ/η)^(k n)) ≤ 1 := by
    have hz : Tendsto (fun n => 32*((k n : ℝ)^p*(ρ/η)^(k n))) atTop (𝓝 0) := by
      simpa [k] using hlim.const_mul 32
    exact (hz.eventually_lt_const (by norm_num : (0:ℝ) < 1)).mono fun _ h => h.le
  filter_upwards [ht,small] with n hn hh
  have hw := halfRectangle_area_law hd (he n) (hs n) hβ (x n)
  rw [← he n, ← hs n] at hw
  have hp : (transverseArea (Λ n) d : ℝ) ≤ (k n : ℝ)^p := by exact_mod_cast hn
  have hnp : 0 < η^(k n) := pow_pos hη0 _
  have hc : (32*(k n : ℝ)^p)*ρ^(k n) ≤ η^(k n) := by
    have scaled : (32*(k n : ℝ)^p*ρ^(k n))/η^(k n) ≤ 1 := by
      simpa only [div_pow, mul_div_assoc, mul_assoc] using hh
    simpa using (div_le_iff₀ hnp).mp scaled
  exact hw.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤32)) (pow_nonneg hρ _)).trans hc)

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
