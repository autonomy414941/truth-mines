/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.Measure
import TruthMines.Core.NumberTheory.Arith.Thesis.Poisson
public import TruthMines.Core.NumberTheory.Arith.Thesis.Standard

/-!
# Self-dual additive adelic covolume

The scalar covolume-one theorem originally used by the parabolic
constant-term construction. Keep its established declaration names
while putting the shared Tate normalization beside the additive Haar
and the adelic Poisson summation it uses.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set NumberField Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Adele
open TruthMines.Core.NumberTheory.Transcendence
open scoped ENNReal

namespace TruthMines.Core.NumberTheory.Automorphic

variable {K : Type*} [Field K] [NumberField K]

private theorem standard_one_eq_ofReal_nonneg (v : Place K) (y : v.Completion) :
    (1 : CFT.Hecke K).standard v y = (((1 : CFT.Hecke K).standard v y).re : ℂ) ∧
      0 ≤ ((1 : CFT.Hecke K).standard v y).re := by
  cases v with
  | inf w =>
    rcases w.isReal_or_isComplex with hw | hw
    · rw [CFT.Hecke.standard_real 1 hw, CFT.Hecke.parityBit_one]
      let r : ℝ := Wave.G 0 0 (Place.Infinity.equivReal hw y)
      have hr : Place.Infinity.wave hw 0 0 y = (r : ℂ) := rfl
      have hpos : 0 ≤ r := by
        dsimp [r, Wave.G, Wave.gaussian]
        rw [Wave.H_zero, one_mul]
        positivity
      rw [hr, Complex.ofReal_re]
      exact ⟨rfl, hpos⟩
    · rw [CFT.Hecke.standard_complex 1 hw]
      let r : ℝ := Real.exp (-(2 * Real.pi) * ‖Place.Infinity.equivComplex hw y‖ ^ 2)
      change (r : ℂ) = (((r : ℂ).re : ℝ) : ℂ) ∧ 0 ≤ (r : ℂ).re
      rw [Complex.ofReal_re]
      exact ⟨rfl, by dsimp [r]; positivity⟩
  | fin w =>
    have hfun : (1 : CFT.Hecke K).standard (.fin w) = (Place.fin w).basic := by
      simp [CFT.Hecke.standard]
    rw [hfun]
    dsimp [Place.basic]
    by_cases hy : ‖y‖ ≤ 1
    · have hmem : y ∈ {x : (Place.fin w).Completion | ‖x‖ ≤ 1} := hy
      rw [Set.indicator_of_mem hmem]
      simp
    · have hnot : y ∉ {x : (Place.fin w).Completion | ‖x‖ ≤ 1} := hy
      rw [Set.indicator_of_notMem hnot]
      simp

private theorem standard_one_at_zero (v : Place K) :
    ((1 : CFT.Hecke K).standard v 0).re = 1 := by
  cases v with
  | inf w =>
    rcases w.isReal_or_isComplex with hw | hw
    · rw [CFT.Hecke.standard_real 1 hw, CFT.Hecke.parityBit_one]
      change ((Wave.G 0 0 (Place.Infinity.equivReal hw 0) : ℂ)).re = 1
      rw [Complex.ofReal_re, map_zero]
      simp [Wave.G, Wave.H_zero, Wave.gaussian]
    · rw [CFT.Hecke.standard_complex 1 hw, Complex.ofReal_re, map_zero]
      simp
  | fin w =>
    have hfun : (1 : CFT.Hecke K).standard (.fin w) = (Place.fin w).basic := by
      simp [CFT.Hecke.standard]
    rw [hfun]
    dsimp [Place.basic]
    have hmem : (0 : (Place.fin w).Completion) ∈ {x : (Place.fin w).Completion | ‖x‖ ≤ 1} := by
      simp
    rw [Set.indicator_of_mem hmem, Complex.one_re]

/-- The local standard Tate test for the trivial character takes value one at zero. -/
theorem standard_one_apply_zero (v : Place K) : (1 : CFT.Hecke K).standard v 0 = 1 := by
  rw [(standard_one_eq_ofReal_nonneg v 0).1, standard_one_at_zero]
  norm_num

private theorem traceSum_standard_one_ne_zero :
    Thesis.traceSum (1 : CFT.Hecke K).standard ≠ 0 := by
  let f : Thesis.Tests K := (1 : CFT.Hecke K).standard
  have hf : Thesis.Test f := (1 : CFT.Hecke K).test_standard
  let r : ∀ v : Place K, v.Completion → ℝ := fun v y => (f v y).re
  let R : K → ℝ := fun x => ∏ᶠ v : Place K, r v (algebraMap K (Adele K) x v)
  have htensor : ∀ x : K, Thesis.tensor f (algebraMap K (Adele K) x) = (R x : ℂ) := by
    intro x
    let z : Adele K := algebraMap K (Adele K) x
    have hfin : Function.HasFiniteMulSupport (fun v : Place K => r v (z v)) := by
      refine (hf.finite z).subset ?_
      intro v hv
      rw [Function.mem_mulSupport] at hv ⊢
      intro h1
      apply hv
      dsimp only [r]
      rw [h1, Complex.one_re]
    change (∏ᶠ v : Place K, f v (z v)) = ((∏ᶠ v : Place K, r v (z v) : ℝ) : ℂ)
    have hpt : (fun v : Place K => f v (z v)) =
        (fun v : Place K => Complex.ofRealHom (r v (z v))) :=
      funext fun v => (standard_one_eq_ofReal_nonneg v (z v)).1
    rw [hpt]
    exact (map_finprod Complex.ofRealHom hfin).symm
  have hR_nonneg : ∀ x : K, 0 ≤ R x :=
    fun x => finprod_nonneg fun v => (standard_one_eq_ofReal_nonneg v _).2
  have hR_zero : R 0 = 1 := by
    have h0 : (fun v : Place K => r v (algebraMap K (Adele K) 0 v)) = fun _ => 1 := by
      funext v
      dsimp only [r, f]
      rw [map_zero]
      exact standard_one_at_zero v
    dsimp only [R]
    rw [h0]
    exact finprod_one
  have hsum_C : Summable (fun x : K => (R x : ℂ)) :=
    hf.summable.congr htensor
  have hsum_R : Summable R :=
    (Complex.reCLM.summable hsum_C).congr fun x => Complex.ofReal_re (R x)
  have hre_ge : (1 : ℝ) ≤ (Thesis.traceSum f).re := by
    have htr : Thesis.traceSum f = ∑' x : K, (R x : ℂ) := by
      dsimp [Thesis.traceSum]
      exact tsum_congr htensor
    have hre : (Thesis.traceSum f).re = ∑' x : K, R x := by
      rw [htr]
      change Complex.reCLM (∑' x : K, (R x : ℂ)) = ∑' x : K, R x
      rw [Complex.reCLM.map_tsum hsum_C]
      exact tsum_congr fun x => Complex.ofReal_re (R x)
    rw [hre, ← hR_zero]
    exact hsum_R.le_tsum 0 fun x _ => hR_nonneg x
  intro hzero
  rw [hzero, Complex.zero_re] at hre_ge
  linarith

/-- Every additive fundamental domain for `K` in `𝔸_K` has normalized Haar volume `1`. -/
theorem adele_dx_domain_eq_one {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (principal K) s (dx K)) :
    dx K s = 1 := by
  obtain ⟨s₀, hs₀, hvol₀⟩ := exists_domain K
  have hhat := Thesis.traceSum_hat hs₀ hvol₀ (1 : CFT.Hecke K).test_standard
  rw [← Thesis.poisson (1 : CFT.Hecke K).test_standard] at hhat
  have hrealC : ((dx K).real s₀ : ℂ) = 1 := by
    apply mul_right_cancel₀ (traceSum_standard_one_ne_zero (K := K))
    rw [one_mul]
    exact hhat.symm
  have hreal : (dx K).real s₀ = 1 := by exact_mod_cast hrealC
  have hs₀_one : dx K s₀ = 1 := by
    rw [Measure.real] at hreal
    exact (ENNReal.toReal_eq_one_iff (dx K s₀)).mp hreal
  rw [hs.measure_eq hs₀, hs₀_one]

/-- Real-valued Haar covolume `1` for every additive fundamental domain of `K` in `𝔸_K`. -/
theorem adele_dx_domain_real_eq_one {s : Set (Adele K)}
    (hs : IsAddFundamentalDomain (principal K) s (dx K)) :
    (dx K).real s = 1 := by
  rw [Measure.real, adele_dx_domain_eq_one hs, ENNReal.toReal_one]

end TruthMines.Core.NumberTheory.Automorphic
