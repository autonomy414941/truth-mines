/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Observations

/-!
# Moment constraints and assembly on each stratum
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
## Moment differences, stabilization and the inverse relation
-/

section

variable {v} {f : Section v} (x : Base) (n : ℤ)

public lemma piece_formula (hu : supported v f) (hm : smooth v f) :
    piece v f x n =
    if n = lower (label x) then moment v f x n
    else moment v f x n - moment v f x (n-1) := by
  unfold piece stratum moment cumulative
  split
  · rfl
  · exact setIntegral_sdiff (window_clopen v x 1 _).isClosed.measurableSet
      (density_integrable x hu hm).integrableOn (window_mono v x 1 (by omega))

public lemma piece_vanish (hi : x.integral) (hn : upperBound x < n)
    (hu : supported v f) (hm : smooth v f) : piece v f x n = 0 := by
  have := lower_le hi
  rw [piece_formula x n hu hm,ite_eq_right (show n ≠ lower (label x) by omega),
    moment,moment,cumulative_tail x n _ hn.le,cumulative_tail x (n-1) _ (by omega),sub_self]

public lemma q_sub_ne (v : FinPlace K) : q v - 1 ≠ 0 := by
  rw [← field_complex,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.ofReal_ne_zero]
  linarith [field_two v]

public lemma moment_end (ξ : Scale v) (hn : upperBound x ≤ n)
    (hu : supported v f) (hm : smooth v f) (hs : spherical v f) :
    moment v f x n = observation v ξ f x n := by
  have he : moment v f x (n+1) = moment v f x n := by
    rw [moment,moment,cumulative_tail x n _ hn,cumulative_tail x (n+1) _ (by omega)]
  have ht := moment_step x ξ n hu hm hs
  rw [he,← sub_one_mul] at ht
  exact mul_left_cancel₀ (q_sub_ne v) ht

@[expose] public def ceilingAt (s : Label) : ℤ :=
  ∑ y ∈ members s, 2 * (y.mass : ℤ)

public lemma ceiling_bound {x : Base} {s : Label} (h : x ∈ members s) :
    upperBound x ≤ ceilingAt s :=
  (upper_bound (mem_members.mp h).1).trans
    (single_le_sum (f := fun y : Base => 2 * (y.mass : ℤ)) (fun _ _ => by positivity) h)

public structure Admissible (f : Section v) : Prop where
  support : supported v f
  regular : smooth v f
  radial : spherical v f

variable {s : Label} (hf : Admissible f) (ξ : Scale v)
include hf

public lemma sum_step (s : Label) :
    q v * (∑ y ∈ members s, moment v f y n) - (∑ y ∈ members s, moment v f y (n+1)) =
      (q v - 1) * (∑ y ∈ members s, observation v ξ f y n) := by
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun y _ => moment_step y ξ n hf.support hf.regular hf.radial

public lemma sum_end (hn : ceilingAt s ≤ n) :
    (∑ y ∈ members s, moment v f y n) = ∑ y ∈ members s, observation v ξ f y n :=
  sum_congr rfl fun y h => moment_end y n ξ ((ceiling_bound h).trans hn)
    hf.support hf.regular hf.radial

public lemma sum_piece (s : Label) :
    (∑ y ∈ members s, piece v f y n) = (∑ y ∈ members s, moment v f y n) -
      (if n = lower s then 0 else ∑ y ∈ members s, moment v f y (n-1)) := by
  by_cases hn : n = lower s
  · rw [ite_eq_left hn,sub_zero]
    apply sum_congr rfl
    intro y h
    rw [piece_formula y n hf.support hf.regular,(mem_members.mp h).2,ite_eq_left hn]
  · rw [ite_eq_right hn,← sum_sub_distrib]
    apply sum_congr rfl
    intro y h
    rw [piece_formula y n hf.support hf.regular,(mem_members.mp h).2,ite_eq_right hn]

end

/-!
## Equivalent descriptions of the constraints at finite places
-/

section

variable {v}

@[expose] public def agreeAt (F G : Base → ℤ → ℂ) : Prop :=
  ∀ s : Label, ∀ n, lower s ≤ n → (∑ x ∈ members s, F x n) = ∑ x ∈ members s, G x n

variable {f g : Section v} (hf : Admissible f) (hg : Admissible g)
include hf hg

public lemma moments_of_observations {ξ : Scale v}
    (h : agreeAt (observation v ξ f) (observation v ξ g)) :
    agreeAt (moment v f) (moment v g) := by
  intro s n hn
  let P (m : ℤ) := lower s ≤ m →
    (∑ x ∈ members s, moment v f x m) = ∑ x ∈ members s, moment v g x m
  have h₀ (m : ℤ) (hm : ceilingAt s ≤ m) : P m := fun hl => by
    rw [sum_end m hf ξ hm,sum_end m hg ξ hm,h s m hl]
  by_cases he : ceilingAt s ≤ n
  · exact h₀ n he hn
  · refine (descent (P := P) (h₀ _ le_rfl) ?_ (le_of_not_ge he)) hn
    intro e _ ih hl
    apply mul_left_cancel₀ (q_ne_zero v)
    have ht := sum_step e hf ξ s
    rw [ih (by omega),h s e hl,← sum_step e hg ξ s] at ht
    exact sub_left_inj.mp ht

public lemma pieces_of_moments (h : agreeAt (moment v f) (moment v g)) :
    agreeAt (piece v f) (piece v g) := by
  intro s n hn
  rw [sum_piece n hf,sum_piece n hg,h s n hn]
  split
  · rfl
  · rw [h s _ (by omega)]

public lemma moments_of_pieces (h : agreeAt (piece v f) (piece v g)) :
    agreeAt (moment v f) (moment v g) := by
  intro s n hn
  induction n using Int.inductionOn' (b := lower s) with
  | zero =>
    have ht := h s _ le_rfl
    simpa only [sum_piece _ hf,sum_piece _ hg,ite_true,sub_zero] using ht
  | succ k hk ih =>
    have ht := h s _ hn
    rw [sum_piece _ hf,sum_piece _ hg,ite_eq_right (show k+1 ≠ lower s by omega),
      ite_eq_right (show k+1 ≠ lower s by omega),add_sub_cancel_right,ih hk] at ht
    exact sub_left_inj.mp ht
  | pred _ _ _ => omega

public lemma observations_of_moments (ξ : Scale v)
    (h : agreeAt (moment v f) (moment v g)) :
    agreeAt (observation v ξ f) (observation v ξ g) := by
  intro s n hn
  apply mul_left_cancel₀ (q_sub_ne v)
  rw [← sum_step n hf ξ,← sum_step n hg ξ,h s n hn,h s (n+1) (by omega)]

public theorem observation_iff (ξ : Scale v) :
    agreeAt (observation v ξ f) (observation v ξ g) ↔ agreeAt (piece v f) (piece v g) :=
  ⟨fun h => pieces_of_moments hf hg (moments_of_observations hf hg h),
    fun h => observations_of_moments hf hg ξ (moments_of_pieces hf hg h)⟩

end

/-!
## A section with one normalized value per label and stratum
-/

section

public abbrev StratumValues := Label → ℤ → ℂ

@[expose] public def assemble (C : StratumValues) : Section v := fun x w y d =>
  if x.integral then
    (rectangle v x.b).indicator (fun c =>
      ∑ e ∈ Icc (lower (label x)) (upperBound x),
        (stratum v x w e).indicator (fun _ => (factor v x)⁻¹ * C (label x) e) c) (y,d)
  else 0

public lemma rectangle_clopen (J : Orders) : IsClopen (rectangle v J) :=
  (smooth_box v J).prod (IsUltrametricDist.isClopen_closedBall (0 : LocalField v)
    (zpow_pos v.step_pos (0 : ℤ)).ne')

variable (C : StratumValues)

public lemma assembled_smooth : smooth v (assemble v C) := by
  intro x
  by_cases hi : x.integral
  · simp only [assemble,ite_eq_left hi]
    have he : IsLocallyConstant (fun a : Domain v =>
        ∑ e ∈ Icc (lower (label x)) (upperBound x),
          (stratum v x a.1 e).indicator (fun _ => (factor v x)⁻¹ * C (label x) e) a.2) := by
      induction Icc (lower (label x)) (upperBound x) using Finset.induction_on with
      | empty =>
        simp only [sum_empty]
        exact IsLocallyConstant.const _
      | @insert e s he ih =>
        simp only [sum_insert he]
        exact (smooth_cut (stratum_clopen v x e)
          (IsLocallyConstant.const ((factor v x)⁻¹ * C (label x) e))).add ih
    exact smooth_cut ((rectangle_clopen v x.b).preimage continuous_snd) he
  · simp only [assemble,ite_eq_right hi]
    exact IsLocallyConstant.const _

public lemma assembled_support : supported v (assemble v C) := by
  intro x w y d hn
  have hi : x.integral := by by_contra h; simp [assemble,h] at hn
  have hc : (y,d) ∈ rectangle v x.b := by
    by_contra h
    simp [assemble,h] at hn
  obtain ⟨hy,hd⟩ := (rectangle_mem v _ _).mp hc
  refine ⟨hi,hd,fun i => ?_⟩
  rw [norm_mul,norm_power,zpow_neg,← div_eq_mul_inv,zpow_natCast,
    div_le_iff₀ (pow_pos v.step_pos _),one_mul]
  exact hy i

variable {v} {x : Base} {w : Angles v} {c : Free v} {n : ℤ}

public lemma assembled_value (hi : x.integral) (hc : c ∈ rectangle v x.b)
    (hn : lower (label x) ≤ n) (hs : c ∈ stratum v x w n) :
    assemble v C x w c.1 c.2 = (factor v x)⁻¹ * C (label x) n := by
  obtain ⟨e,he,ha⟩ := stratum_exists v x w hi hc
  have hne := stratum_unique v x w n hn (mem_Icc.mp he).1 hs ha
  subst e
  rw [assemble,ite_eq_left hi,Set.indicator_of_mem hc,sum_eq_single_of_mem _ he,
    Set.indicator_of_mem hs]
  intro j hj hjn
  exact Set.indicator_of_notMem (fun h => hjn
    (stratum_unique v x w j (mem_Icc.mp hj).1 hn h hs)) _

public lemma assembled_density (hi : x.integral) (hc : c ∈ rectangle v x.b)
    (hn : lower (label x) ≤ n) (hs : c ∈ stratum v x 1 n) :
    density v (assemble v C) x c = C (label x) n := by
  rw [density,assembled_value C hi hc hn hs,mul_inv_cancel_left₀ (factor_ne v x)]

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
