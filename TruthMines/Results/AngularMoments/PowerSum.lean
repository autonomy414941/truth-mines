module

public import TruthMines.Results.AngularMoments.Exponents
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Adding nonnegative signals with geometrically falling heights
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.MixedSlicing TruthMines.FourierCritical
open scoped ContDiff

variable {d n i j N : ℕ} {a s t u x y r β m q K H L B D R C : ℝ}

variable {b : ℝ} {w f : ℕ → ℝ}

lemma power_increment (hr : 1 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^r ≤ y^r + r * x * (x+y)^(r-1) := by
  by_cases h : x+y = 0
  · rw [h,Real.zero_rpow (by linarith : r ≠ 0),
      Real.zero_rpow (by linarith : r-1 ≠ 0),mul_zero,add_zero]
    exact Real.rpow_nonneg hy _
  have ht : 0 < x+y := lt_of_le_of_ne (by linarith) (Ne.symm h)
  have he := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y/(x+y)-1 by linarith [div_nonneg hy ht.le]) hr.le
  rw [add_sub_cancel,Real.div_rpow hy ht.le,le_div_iff₀ (by positivity)] at he
  rw [Real.rpow_sub ht,Real.rpow_one]
  have hu : (1+r*(y/(x+y)-1))*(x+y)^r = (x+y)^r - r*x*((x+y)^r/(x+y)) := by
    field_simp
    ring
  linarith

def multiplier (r b : ℝ) := r * ((1-b)⁻¹)^(r-1)

lemma multiplier_pos (hr : 1 < r) (hb : b < 1) : 0 < multiplier r b := by
  have : 0 < r := by linarith
  have : 0 < 1-b := by linarith
  unfold multiplier
  positivity

lemma geometric_sum (hr : 1 < r) (hb : b < 1) (hw : ∀ i, 0 < w i)
    (step : ∀ i, w (i+1) ≤ b*w i) (hf : ∀ i < N, 0 ≤ f i)
    (bound : ∀ i < N, f i ≤ w i) :
    (∑ i ∈ range N, f i) ≤ (1-b)⁻¹*w 0 ∧
    (∑ i ∈ range N, f i)^r ≤ multiplier r b * ∑ i ∈ range N, f i * w i^(r-1) := by
  have hp := sub_pos.mpr hb
  induction N generalizing w f with
  | zero =>
    simp only [sum_range_zero,Real.zero_rpow (by linarith : r ≠ 0),mul_zero,le_refl,and_true]
    exact mul_nonneg (by positivity) (hw 0).le
  | succ N ih =>
    have hu := ih (w := fun i => w (i+1)) (f := fun i => f (i+1))
      (fun i => hw _) (fun i => step _) (fun i hi => hf _ (by omega))
      (fun i hi => bound _ (by omega))
    let S := ∑ i ∈ range N, f (i+1)
    have hS : 0 ≤ S := sum_nonneg fun i hi => hf _ (Nat.succ_lt_succ (mem_range.mp hi))
    have ht : f 0 + S ≤ (1-b)⁻¹*w 0 := by
      refine (add_le_add (bound 0 (by omega)) (hu.1.trans
        (mul_le_mul_of_nonneg_left (step 0) (by positivity)))).trans_eq ?_
      field_simp
      ring
    simp only [sum_range_succ']
    rw [add_comm _ (f 0)]
    refine ⟨ht,(power_increment hr (hf 0 (by omega)) hS).trans ?_⟩
    rw [mul_add]
    refine add_le_add hu.2 ?_
    have he := Real.rpow_le_rpow (add_nonneg (hf 0 (by omega)) hS) ht (sub_nonneg.mpr hr.le)
    refine (mul_le_mul_of_nonneg_left he (mul_nonneg (by linarith : 0 ≤ r)
      (hf 0 (by omega)))).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (hw 0).le,multiplier]
    ring


/-- Each layer pays only the product of its angular L¹ norm and the
(r−1)-st power of its height. The layer profiles can overlap. -/
lemma sum_signals [NeZero d] {μ ν : Measure (Space d)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : First μ) (hν : First ν) (hr : 1 < r)
    (ht : 0 ≤ t) (hb : b < 1) (hw : ∀ i, 0 < w i) (step : ∀ i, w (i+1) ≤ b*w i)
    {F : ℕ → Orth d → ℝ} (hf : ∀ i < N, ∀ g, 0 ≤ F i g)
    (hi : ∀ i < N, Integrable (F i) (orthHaar d))
    (bound : ∀ i < N, ∀ g, F i g ≤ w i)
    (cost : ∀ i < N, (∫ g, F i g ∂orthHaar d) * w i^(r-1) ≤ K^r)
    (dom : ∀ g, discrepancy μ ν g ≤ t * ∑ i ∈ range N, F i g) :
    (∫ g, discrepancy μ ν g ^ r ∂orthHaar d) ≤
      t^r * (multiplier r b * (N * K^r)) := by
  have hp := zero_lt_one.trans hr
  have hc := multiplier_pos hr hb
  let G (i : ℕ) (g : Orth d) := F i g * w i^(r-1)
  have hg (i : ℕ) (h : i ∈ range N) : Integrable (G i) (orthHaar d) :=
    (hi i (mem_range.mp h)).mul_const _
  have hu : Integrable (fun g => t^r * (multiplier r b * ∑ i ∈ range N, G i g))
      (orthHaar d) := ((integrable_finsetSum _ hg).const_mul _).const_mul _
  refine (integral_mono (disc_power hμ hν hp) hu (fun g => ?_)).trans ?_
  · refine (Real.rpow_le_rpow (disc_nn hμ hν g) (dom g) hp.le).trans ?_
    have h₀ (i : ℕ) (h : i < N) : 0 ≤ F i g := hf i h g
    rw [Real.mul_rpow ht (sum_nonneg fun i h => h₀ i (mem_range.mp h))]
    exact mul_le_mul_of_nonneg_left (geometric_sum hr hb hw step h₀
      (fun i h => bound i h g)).2 (Real.rpow_nonneg ht _)
  rw [integral_const_mul,integral_const_mul,integral_finsetSum _ hg]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc.le)
    (Real.rpow_nonneg ht _)
  calc
    _ ≤ ∑ _i ∈ range N, K^r := by
      refine sum_le_sum fun i h => ?_
      unfold G
      rw [integral_mul_const]
      exact cost i (mem_range.mp h)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

end TruthMines.AngularMoments
