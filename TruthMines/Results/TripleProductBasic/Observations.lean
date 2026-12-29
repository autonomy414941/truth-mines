/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.JointBalls

/-!
# Observation of the section on finite strata
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Canonical

/-!
## Exact Fourier cutoff for normalized box measure
-/

section

variable (x : Base) (n : ℤ) (ξ : Scale v)

private lemma as_product (c : Free v) :
    kernel v ξ x n c 1 =
    phase v ξ (∑ i, (entry v (orderAt x n) 1 * fiber v x 1 i) * c.1 i) *
    phase v ξ (power v (orderAt x n) * c.2) := by
  simp only [kernel,joint,mul_one,mul_add,mul_sum,entry,Subgroup.coe_one,Units.val_one,
    AddChar.map_add_eq_mul,mul_assoc]
  exact mul_comm _ _

private lemma cutoff_cond :
    (0 ≤ orderAt x n ∧ ∀ i, (x.b i : ℤ) ≤ orderAt x n + x.κ i) ↔ upperBound x ≤ n := by
  rw [upper_iff,orderAt]
  constructor
  · exact fun h => ⟨by omega,fun i => by have := h.2 i; omega⟩
  · exact fun h => ⟨by omega,fun i => by have := h.2 i; omega⟩

public lemma rectangle_wave :
    q v ^ (-(size x.b : ℤ)) *
      waveIntegral v ξ x n ((rectangle v x.b).indicator 1) =
      if upperBound x ≤ n then 1 else 0 := by
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  have he (c : Free v) :
      (rectangle v x.b).indicator (1 : Free v → ℂ) c * kernel v ξ x n c 1 =
      (rectangle v x.b).indicator (fun z => kernel v ξ x n z 1) c := by
    simp [Set.indicator_apply]
  have ht : ‖power v (orderAt x n)‖ * v.step ^ (0 : ℤ) ≤ 1 ↔ 0 ≤ orderAt x n := by
    rw [norm_power,zpow_zero,mul_one,← zpow_zero v.step,step_cmp]
    omega
  simp only [waveIntegral,he]
  rw [integral_indicator (rectangle_measurable v _)]
  simp only [as_product,freeMeasure,rectangle]
  rw [setIntegral_prod_mul (fun y : Triple v => phase v ξ (∑ i,
      (entry v (orderAt x n) 1 * fiber v x 1 i) * y i))
      (fun z => phase v ξ (power v (orderAt x n) * z)),
    box_transform,ball_transform]
  simp only [ht,ray_cutoff,← cutoff_cond,prod_pow_eq_pow_sum,size]
  by_cases hd : 0 ≤ orderAt x n
  · simp only [hd,true_and,ite_true,zpow_zero,mul_one]
    split
    · rw [← zpow_natCast,← zpow_add₀ (q_ne_zero v),neg_add_cancel,zpow_zero]
    · rw [mul_zero]
  · simp [hd]

public lemma rectangle_step :
    q v * cumulative v x n 1 - cumulative v x (n+1) 1 =
    (q v - 1) * (if upperBound x ≤ n then 1 else 0) := by
  obtain ⟨ξ⟩ := scale_exists v
  rw [← rectangle_wave v x n ξ]
  apply cumulative_step
  · apply (integrable_indicator_iff (rectangle_measurable v _)).mpr
    exact integrableOn_const (by rw [rectangle_mass]; exact ENNReal.ofReal_ne_top)
  · intro z c
    simp [Set.indicator_apply,rectangle_mem,unitChange,norm_mul,
      (Place.mem_subgroup_fin v z.val).mp z.property]

end

/-!
## Sizes of joint balls and a finite descent principle
-/

section

attribute [local instance] probability

public lemma descent {P : ℤ → Prop} {N n : ℤ}
    (base : P N) (step : ∀ e, e < N → P (e+1) → P e) (h : n ≤ N) : P n := by
  induction n using Int.inductionOn' (b := N) with
  | zero => exact base
  | succ k hk _ => omega
  | pred k hk ih =>
    apply step _ (by omega)
    rw [sub_add_cancel]
    exact ih hk

variable (x : Base) {n : ℤ}

public lemma unit_value (hn : n ≤ upperBound x) :
    cumulative v x n 1 = q v ^ (n - upperBound x) := by
  apply descent (P := fun e => cumulative v x e 1 = q v ^ (e - upperBound x)) _ _ hn
  · rw [cumulative_tail x _ _ le_rfl,sub_self,zpow_zero]
    simp
  · intro e he ih
    have ht := rectangle_step v x e
    rw [ite_eq_right (not_le.mpr he),mul_zero,ih,show e+1-upperBound x = e-upperBound x+1 by
      omega,zpow_add_one₀ (q_ne_zero v),mul_comm _ (q v)] at ht
    exact mul_left_cancel₀ (q_ne_zero v) (sub_eq_zero.mp ht)

@[expose] public def fieldSize : ℝ := v.asIdeal.absNorm

public lemma field_two : 2 ≤ fieldSize v := by
  unfold fieldSize
  exact_mod_cast (show 2 ≤ v.asIdeal.absNorm from NumberField.HeightOneSpectrum.one_lt_absNorm v)

public lemma field_pos : 0 < fieldSize v := lt_of_lt_of_le (by norm_num) (field_two v)

public lemma field_complex : (fieldSize v : ℂ) = q v := by simp [fieldSize,q]

public lemma field_norm : ‖q v‖ = fieldSize v := by
  rw [← field_complex,Complex.norm_of_nonneg (field_pos v).le]

public lemma window_mass (hn : n ≤ upperBound x) :
    (law v x).real (window v x 1 n) = fieldSize v ^ (n - upperBound x) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zpow,field_complex,← unit_value v x hn]
  simp [cumulative,Complex.real_smul]

end

/-!
## Joint strata visible to the spherical period

The first stratum is an entire ball. Higher strata are annuli.
-/

section

attribute [local instance] probability

variable (x : Base) (w : Angles v) (n : ℤ)

@[expose] public def stratum : Set (Free v) :=
  if n = lower (label x) then window v x w n
  else window v x w n \ window v x w (n-1)

@[expose] public def share : ℝ := (law v x).real (stratum v x 1 n)

public lemma stratum_sub : stratum v x w n ⊆ window v x w n := by
  unfold stratum
  split
  · exact Set.Subset.rfl
  · exact Set.sdiff_subset

public lemma stratum_clopen :
    IsClopen {a : Domain v | a.2 ∈ stratum v x a.1 n} := by
  by_cases h : n = lower (label x)
  · simpa only [stratum,ite_eq_left h] using chart_clopen v x n
  · simp only [stratum,ite_eq_right h]
    exact (chart_clopen v x n).inter (chart_clopen v x (n-1)).compl

public lemma stratum_measurable : MeasurableSet (stratum v x w n) :=
  ((stratum_clopen v x n).preimage (continuous_const.prodMk continuous_id)).isClosed.measurableSet

public lemma share_nonneg : 0 ≤ share v x n := ENNReal.toReal_nonneg

public lemma share_lower (hn : n ≤ upperBound x) :
    fieldSize v ^ (n-upperBound x) ≤ 2 * share v x n := by
  unfold share stratum
  split
  · rw [window_mass v x hn]
    exact le_mul_of_one_le_left (zpow_pos (field_pos v) _).le (by norm_num)
  · rw [measureReal_sdiff (window_mono v x 1 (show n-1 ≤ n by omega))
      (window_clopen v _ _ _).isClosed.measurableSet,window_mass v x hn,
      window_mass v x (show n-1 ≤ upperBound x by omega)]
    have he : fieldSize v ^ (n-upperBound x) =
        fieldSize v ^ (n-1-upperBound x) * fieldSize v := by
      rw [← zpow_add_one₀ (field_pos v).ne',show n-1-upperBound x+1 = n-upperBound x by omega]
    linarith [mul_le_mul_of_nonneg_left (field_two v)
      (zpow_pos (field_pos v) (n-1-upperBound x)).le]

public lemma share_pos (hn : n ≤ upperBound x) : 0 < share v x n := by
  have := share_lower v x n hn
  linarith [zpow_pos (field_pos v) (n-upperBound x)]

public lemma stratum_unique {e : ℤ} {c : Free v}
    (hn : lower (label x) ≤ n) (he : lower (label x) ≤ e)
    (h : c ∈ stratum v x w n) (h' : c ∈ stratum v x w e) : n = e := by
  rcases lt_trichotomy n e with hl|hl|hl
  · rw [stratum,ite_eq_right (show e ≠ lower (label x) by omega)] at h'
    exact (h'.2 (window_mono v x w (show n ≤ e-1 by omega) (stratum_sub v x w n h))).elim
  · exact hl
  · rw [stratum,ite_eq_right (show n ≠ lower (label x) by omega)] at h
    exact (h.2 (window_mono v x w (show e ≤ n-1 by omega) (stratum_sub v x w e h'))).elim

public lemma stratum_exists (hi : x.integral) {c : Free v} (hc : c ∈ rectangle v x.b) :
    ∃ e ∈ Icc (lower (label x)) (upperBound x), c ∈ stratum v x w e := by
  let S := (Icc (lower (label x)) (upperBound x)).filter fun e => c ∈ window v x w e
  have hr : S.Nonempty :=
    ⟨upperBound x,mem_filter.mpr ⟨mem_Icc.mpr ⟨lower_le hi,le_rfl⟩,window_max v x w le_rfl hc⟩⟩
  obtain ⟨ha,hb⟩ := mem_filter.mp (S.min'_mem hr)
  refine ⟨_,ha,?_⟩
  rw [stratum]
  split
  · exact hb
  · refine ⟨hb,fun hh => ?_⟩
    rw [mem_Icc] at ha
    have := S.min'_le (S.min' hr - 1) (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hh⟩)
    omega

end

/-!
## Normalized sections and the moment at a joint frequency

The factor is the square root of the relative cost after changing
from additive measure to probability on a box.
-/

section

@[expose] public def index (x : Base) : ℤ :=
  -(size x.T : ℤ) - 2 * ((size x.a : ℤ) + size x.b)

@[expose] public def factor (x : Base) : ℂ := (rootQ v : ℂ) ^ index x

@[expose] public def coefficient (x : Base) : ℂ := q v ^ (-(size x.b : ℤ)) * factor v x

@[expose] public def density (f : Section v) (x : Base) (c : Free v) : ℂ :=
  factor v x * f x 1 c.1 c.2

@[expose] public def observation (ξ : Scale v) (f : Section v) (x : Base) (n : ℤ) : ℂ :=
  coefficient v x * orbital v ξ f x (orderAt x n)

@[expose] public def moment (f : Section v) (x : Base) (n : ℤ) : ℂ :=
  cumulative v x n (density v f x)

@[expose] public def piece (f : Section v) (x : Base) (n : ℤ) : ℂ :=
  ∫ c in stratum v x 1 n, density v f x c ∂law v x

public lemma root_pos : 0 < rootQ v := zero_lt_one.trans (rootQ_pos v)

public lemma factor_ne (x : Base) : factor v x ≠ 0 :=
  zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (root_pos v).ne')

public lemma factor_norm (x : Base) : ‖factor v x‖ = rootQ v ^ index x := by
  rw [factor,norm_zpow,Complex.norm_of_nonneg (root_pos v).le]

variable {v} {f : Section v} (x : Base)

public lemma in_box {w : Angles v} {c : Free v} (hu : supported v f)
    (h : f x w c.1 c.2 ≠ 0) : c ∈ rectangle v x.b := by
  obtain ⟨_,hd,hy⟩ := hu _ _ _ _ h
  refine (rectangle_mem v _ _).mpr ⟨fun i => ?_,hd⟩
  have hh := hy i
  rwa [norm_mul,norm_power,zpow_neg,← div_eq_mul_inv,zpow_natCast,
    div_le_iff₀ (pow_pos v.step_pos _),one_mul] at hh

public lemma density_box (hu : supported v f) :
    (rectangle v x.b).indicator (density v f x) = density v f x := by
  funext c
  by_cases hc : c ∈ rectangle v x.b
  · exact Set.indicator_of_mem hc _
  · have hz : f x 1 c.1 c.2 = 0 := by
      by_contra hn
      exact hc (in_box x hu hn)
    rw [Set.indicator_of_notMem hc,density,hz,mul_zero]

public lemma density_free (hu : supported v f) (hm : smooth v f) :
    Integrable (density v f x) (freeMeasure v) :=
  (free_integrable x 1 hu hm).const_mul _

public lemma density_integrable (hu : supported v f) (hm : smooth v f) :
    Integrable (density v f x) (law v x) :=
  ((density_free x hu hm).restrict (s := rectangle v x.b)).smul_measure ENNReal.ofReal_ne_top

variable (ξ : Scale v) (n : ℤ) (hu : supported v f) (hm : smooth v f) (hs : spherical v f)

include hu hm hs in
public lemma wave_observation :
    q v ^ (-(size x.b : ℤ)) * waveIntegral v ξ x n (density v f x) =
      observation v ξ f x n := by
  rw [observation,coefficient,orbital_free x ξ _ hu hm hs,mul_assoc,← integral_const_mul]
  simp only [waveIntegral,density,kernel,localWave,oscillator,entry,Subgroup.coe_one,
    Units.val_one,mul_one,mul_assoc]

include hu hm hs in
public lemma moment_step :
    q v * moment v f x n - moment v f x (n+1) =
      (q v - 1) * observation v ξ f x n := by
  have hi := density_free x hu hm
  have he := density_box x hu
  have ht : ∀ (z : Angular v) c, density v f x (unitChange v z 1 c) = density v f x c :=
    fun z c => congrArg (factor v x * ·) (unit_section x z 1 hs c)
  have hk := cumulative_step x n (density v f x) ξ (by rwa [he]) (by rwa [he])
  rwa [he,wave_observation x ξ n hu hm hs] at hk

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
