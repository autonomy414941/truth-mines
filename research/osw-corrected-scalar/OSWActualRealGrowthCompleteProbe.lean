import Mathlib.MeasureTheory.Group.Integral

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutCauchy
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerOSII
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutFourier

import Mathlib.Analysis.Calculus.ContDiff.Bounds

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Bounds
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerPhysicalCut
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section

open MeasureTheory Set Function
open scoped ContDiff Topology

namespace OSWEhrenpreis

/-- Integral averaging with a finite translation interval. Starting with a
smooth compact cutoff avoids any smoothing assertion about a discontinuous seed. -/
def avg (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in (x-δ)..(x+δ), f y) / (2*δ)

def diff (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x+δ) - f (x-δ)) / (2*δ)

theorem avg_hasDerivAt (δ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (avg δ f) (diff δ f x) x := by
  let P : ℝ → ℝ := fun u => ∫ y in (0:ℝ)..u, f y
  have hp (u : ℝ) : HasDerivAt P (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (μ := volume) 0 u)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have p := (hp (x+δ)).comp x ((hasDerivAt_id x).add_const δ)
  have m := (hp (x-δ)).comp x ((hasDerivAt_id x).sub_const δ)
  have he : avg δ f = fun x => (P (x+δ)-P (x-δ))/(2*δ) := by
    funext x
    unfold avg
    congr 1
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 (x-δ)) (hf.intervalIntegrable (μ := volume) (x-δ) (x+δ))
    dsimp only [P]
    linarith
  rw [he]
  simpa only [diff, Pi.sub_apply, Function.comp_apply, id_eq, mul_one] using (p.sub m).div_const (2*δ)

theorem avg_smooth {δ : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (avg δ f) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => (avg_hasDerivAt δ hf.continuous x).differentiableAt, ?_⟩
  rw [show deriv (avg δ f) = diff δ f from funext fun x => (avg_hasDerivAt δ hf.continuous x).deriv]
  change ContDiff ℝ ∞ (fun x => (f (x+δ) - f (x-δ)) * (2*δ)⁻¹)
  exact ((hf.comp (contDiff_id.add contDiff_const)).sub
    (hf.comp (contDiff_id.sub contDiff_const))).mul contDiff_const

theorem avg_norm_le {δ B : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (x : ℝ) :
    ‖avg δ f x‖ ≤ B := by
  have h2 : 0 < 2*δ := mul_pos (by norm_num) hδ
  rw [avg, norm_div, Real.norm_of_nonneg h2.le, div_le_iff₀ h2]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun y _ => hB y)).trans_eq ?_
  rw [show x+δ-(x-δ) = 2*δ by ring, abs_of_nonneg (by positivity)]

private theorem diff_iteratedDeriv (δ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (x : ℝ) :
    iteratedDeriv k (diff δ f) x = diff δ (iteratedDeriv k f) x := by
  have hp : ContDiff ℝ (k : ℕ∞ω) (fun t => f (t+δ)) :=
    (hf.of_le (by simp)).comp (contDiff_id.add contDiff_const)
  have hm : ContDiff ℝ (k : ℕ∞ω) (fun t => f (t+ -δ)) :=
    (hf.of_le (by simp)).comp (contDiff_id.add contDiff_const)
  have hfun : diff δ f = fun x => (2*δ)⁻¹ * (f (x+δ)-f (x+-δ)) := by
    funext x
    rw [diff, div_eq_mul_inv, sub_eq_add_neg x δ, mul_comm]
  rw [hfun, iteratedDeriv_const_mul_field]
  change (2*δ)⁻¹ * iteratedDeriv k ((fun t => f (t+δ)) - (fun t => f (t+-δ))) x = _
  rw [iteratedDeriv_sub hp.contDiffAt hm.contDiffAt]
  simp only [iteratedDeriv_comp_add_const, diff, sub_eq_add_neg, div_eq_mul_inv]
  ring

def avgIter (δ : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | N+1 => avg δ (avgIter δ f N)

theorem avgIter_smooth {δ : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (N : ℕ) :
    ContDiff ℝ ∞ (avgIter δ f N) := by
  induction N with
  | zero => exact hf
  | succ N ih => exact avg_smooth ih

/-- Width-δ averaging N times costs only δ⁻¹ per differentiating coordinate,
for the first N derivatives. No high derivatives of the seed enter this bound. -/
theorem avgIter_deriv_norm {δ B : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hB : ∀ x, ‖f x‖ ≤ B) (N k : ℕ) (hk : k ≤ N) (x : ℝ) :
    ‖iteratedDeriv k (avgIter δ f N) x‖ ≤ B / δ^k := by
  induction k generalizing N x with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, div_one]
    induction N generalizing x with
    | zero => exact hB x
    | succ N ih => exact avg_norm_le hδ (fun y => ih (Nat.zero_le N) y) x
  | succ k ih =>
    obtain ⟨N,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    let u := avgIter δ f N
    have hu : ContDiff ℝ ∞ u := avgIter_smooth hf N
    have h : deriv (avg δ u) = diff δ u :=
      funext fun y => (avg_hasDerivAt δ hu.continuous y).deriv
    change ‖iteratedDeriv (k+1) (avg δ u) x‖ ≤ _
    have h2 : 0 < 2*δ := mul_pos (by norm_num) hδ
    rw [iteratedDeriv_succ', h, diff_iteratedDeriv δ hu, diff, norm_div,
      Real.norm_of_nonneg h2.le, div_le_iff₀ h2]
    have hh (y : ℝ) : ‖iteratedDeriv k u y‖ ≤ B/δ^k :=
      ih N (Nat.le_of_succ_le_succ hk) y
    refine (norm_sub_le _ _).trans ((add_le_add (hh _) (hh _)).trans_eq ?_)
    rw [pow_succ]
    field_simp [hδ.ne']
    ring

private theorem avg_eq_const {δ c x : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ}
    (h : ∀ y ∈ Icc (x-δ) (x+δ), f y = c) :
    avg δ f x = c := by
  have h2 : 0 < 2*δ := mul_pos (by norm_num) hδ
  have hI : (Set.uIcc (x-δ) (x+δ)) = Icc (x-δ) (x+δ) := uIcc_of_le (by linarith)
  have he := intervalIntegral.integral_congr (μ := volume) (f := f) (g := fun _ => c)
    (show EqOn f (fun _ => c) (Set.uIcc (x-δ) (x+δ)) by rwa [hI])
  unfold avg
  rw [he, intervalIntegral.integral_const]
  change (x+δ-(x-δ))*c/(2*δ)=c
  rw [show x+δ-(x-δ)=2*δ by ring, mul_comm, mul_div_cancel_right₀ _ h2.ne']

private theorem abs_sub_le_of_mem_avg_interval {δ x y : ℝ}
    (hy : y ∈ Icc (x-δ) (x+δ)) : |y-x| ≤ δ :=
  abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem avgIter_plateau {δ r c : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf : ∀ x, |x| ≤ r → f x = c) (N : ℕ) :
    ∀ x, |x|+(N:ℝ)*δ ≤ r → avgIter δ f N x = c := by
  induction N with
  | zero => simpa [avgIter] using hf
  | succ N ih =>
    intro x hx
    change avg δ (avgIter δ f N) x = c
    apply avg_eq_const hδ
    intro y hy
    have he : |y| ≤ |x|+δ := by
      calc
        |y| = |(y-x)+x| := by rw [sub_add_cancel]
        _ ≤ |y-x|+|x| := abs_add_le _ _
        _ ≤ |x|+δ := by linarith [abs_sub_le_of_mem_avg_interval hy]
    apply ih
    push_cast at hx
    linarith

theorem avgIter_zero_outside {δ r : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf : ∀ x, r ≤ |x| → f x = 0) (N : ℕ) :
    ∀ x, r+(N:ℝ)*δ ≤ |x| → avgIter δ f N x = 0 := by
  induction N with
  | zero => simpa [avgIter] using hf
  | succ N ih =>
    intro x hx
    change avg δ (avgIter δ f N) x = 0
    apply avg_eq_const hδ
    intro y hy
    have he : |x| ≤ |y|+δ := by
      calc
        |x| = |(x-y)+y| := by rw [sub_add_cancel]
        _ ≤ |x-y|+|y| := abs_add_le _ _
        _ ≤ |y|+δ := by rw [abs_sub_comm x y]; linarith [abs_sub_le_of_mem_avg_interval hy]
    apply ih
    push_cast at hx
    linarith

/-- A true cutoff with a fixed plateau and fixed support, whose first N
derivatives cost only (N+1) per derivative. The map is smooth in all orders;
the quantitative claim is only for orders used by the Fourier argument. -/
theorem ehrenpreis_cutoff (N : ℕ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.closedBall (0:ℝ) 4 ∧
      (∀ x, |x| ≤ 1 → f x = 1) ∧
      ∀ k ≤ N, ∀ x, ‖iteratedDeriv k f x‖ ≤ ((N:ℝ)+1)^k := by
  let seed : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  let δ := 1/((N:ℝ)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hN : (N:ℝ)*δ ≤ 1 := by
    dsimp only [δ]
    rw [mul_one_div]
    exact (div_le_one (by positivity)).2 (by linarith)
  refine ⟨avgIter δ seed N, avgIter_smooth seed.contDiff _, ?_, ?_, fun k hk x => ?_⟩
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    apply Metric.mem_closedBall.2
    rw [Real.dist_eq, sub_zero]
    by_contra! hb
    exact hx (avgIter_zero_outside hδ (f := seed) (r := 3) (fun y hy =>
      seed.zero_of_le_dist (by simpa only [Real.dist_eq, sub_zero] using hy)) N x (by linarith))
  · intro x hx
    exact avgIter_plateau hδ (f := seed) (r := 2) (c := 1)
      (fun y hy => seed.one_of_mem_closedBall (Metric.mem_closedBall.2 (by
        simpa only [Real.dist_eq, sub_zero] using hy))) N x (by linarith)
  · have h := avgIter_deriv_norm hδ seed.contDiff (B := 1) (fun x => by
      rw [Real.norm_of_nonneg seed.nonneg]
      exact seed.le_one) N k hk x
    simpa [δ, one_div, inv_pow] using h

#print axioms avgIter_deriv_norm
#print axioms ehrenpreis_cutoff

end OSWEhrenpreis

namespace OSWCellCutoff

open Set Function
open scoped ContDiff Topology SchwartzMap BigOperators

/-- The derivative envelope of a finite pointwise product is additive, not
multiplicative, in the per-factor exponential bases. -/
private theorem product_jet_envelope {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E → ℂ) (B : ℝ) (hB : 0 ≤ B) (N : ℕ)
    (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (hD : ∀ i k, k ≤ N → ∀ x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ B^k)
    (s : Finset ι) (k : ℕ) (hk : k ≤ N) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y => ∏ i ∈ s, f i y) x‖ ≤ ((s.card : ℝ)*B)^k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    by_cases h : k = 0
    · subst k
      rw [norm_iteratedFDeriv_zero]
      simp
    · simp only [Finset.prod_empty]
      rw [iteratedFDeriv_const_of_ne h]
      exact norm_zero.trans_le (by positivity)
  | @insert i s hi ih =>
    have hgs : ContDiff ℝ ∞ (fun y => ∏ j ∈ s, f j y) :=
      contDiff_prod (fun j _ => hs j)
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    apply (norm_iteratedFDeriv_mul_le (hs i) hgs x (n := k) (by simp)).trans
    rw [add_mul, one_mul, add_comm ((s.card : ℝ)*B), add_pow]
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    rw [mul_comm (B^j * ((s.card : ℝ)*B)^(k-j)), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul (hD i j (hj'.trans hk) _) (ih (k-j) ((Nat.sub_le _ _).trans hk))
      (norm_nonneg _) (by positivity)

abbrev ED (d : ℕ) := EuclideanSpace ℝ (Fin d)

def innerCube (d : ℕ) : Set (ED d) := {x | ∀ i, |10 * x i - 5| < 1}
def outerCube (d : ℕ) : Set (ED d) := {x | ∀ i, |10 * x i - 5| ≤ 4}

theorem innerCube_open (d : ℕ) : IsOpen (innerCube d) := by
  rw [show innerCube d = ⋂ i : Fin d, {x | |10*x i-5| < 1} by ext; simp [innerCube]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

theorem outerCube_compact (d : ℕ) : IsCompact (outerCube d) := by
  have hc : IsClosed (outerCube d) := by
    rw [show outerCube d = ⋂ i : Fin d, {x | |10*x i-5| ≤ 4} by ext; simp [outerCube]]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  apply (Metric.isCompact_iff_isClosed_bounded.2 ⟨hc, ?_⟩)
  apply (isBounded_iff_forall_norm_le.2 ?_)
  refine ⟨(d:ℝ)+1,fun x hx => ?_⟩
  have hb (i : Fin d) : ‖x i‖ ≤ (1:ℝ) := by
    have h := abs_le.mp (hx i)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [h.1,h.2]
  rw [PiLp.norm_eq_of_L2]
  have hh : (∑ i : Fin d, ‖x i‖ ^ 2) ≤ (d:ℝ) := by
    calc
      _ ≤ ∑ _i : Fin d, (1:ℝ)^2 := Finset.sum_le_sum
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb i) 2)
      _ = _ := by simp
  have hs := Real.sqrt_le_sqrt hh
  exact hs.trans <| (Real.sqrt_le_left (by positivity)).2 (by nlinarith [show (0:ℝ) ≤ d from by positivity])

theorem outerCube_inside_unit (d : ℕ) :
    outerCube d ⊆ {x : ED d | ∀ i, x i ∈ Ioo 0 1} := by
  intro x hx i
  have h := abs_le.mp (hx i)
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

private def cellFactor {d : ℕ} (f : ℝ → ℝ) (i : Fin d) (x : ED d) : ℂ :=
  (f (10*x i-5) : ℂ)

private theorem cellFactor_smooth {d : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (cellFactor f i) := by
  have hP : ContDiff ℝ ∞ (fun x : ED d => x i) :=
    (PiLp.proj 2 (fun _ : Fin d => ℝ) i : ED d →L[ℝ] ℝ).contDiff
  exact Complex.ofRealCLM.contDiff.comp
    (hf.comp ((contDiff_const.mul hP).sub contDiff_const))

private theorem cellFactor_jet {d N : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hD : ∀ k ≤ N, ∀ x : ℝ, ‖iteratedDeriv k f x‖ ≤ ((N:ℝ)+1)^k)
    (i : Fin d) (k : ℕ) (hk : k ≤ N) (x : ED d) :
    ‖iteratedFDeriv ℝ k (cellFactor f i) x‖ ≤ (10*((N:ℝ)+1))^k := by
  let L : ED d →L[ℝ] ℝ := (10:ℝ) • PiLp.proj 2 (fun _ : Fin d => ℝ) i
  have hL : ‖L‖ ≤ 10 := by
    apply L.opNorm_le_bound (by norm_num)
    intro y
    change ‖(10:ℝ) * y i‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 10)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) (by norm_num)
  let g := Complex.ofReal ∘ f
  let u := fun y : ℝ => g (y + (-5))
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hf
  have hu : ContDiff ℝ ∞ u := hg.comp (contDiff_id.add contDiff_const)
  have he : cellFactor f i = u ∘ L := by
    funext y
    rfl
  rw [he,L.iteratedFDeriv_comp_right hu x (i := k) (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hj : ‖iteratedFDeriv ℝ k u (L x)‖ ≤ ((N:ℝ)+1)^k := by
    change ‖iteratedFDeriv ℝ k (fun y => g (y + (-5))) (L x)‖ ≤ _
    rw [iteratedFDeriv_comp_add_right]
    change ‖iteratedFDeriv ℝ k (Complex.ofRealLI ∘ f) (L x + -5)‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hD k hk _
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  exact (mul_le_mul hj (pow_le_pow_left₀ (norm_nonneg L) hL k)
    (by positivity) (by positivity)).trans_eq (mul_comm _ _)

/-- Fixed inner plateau, fixed support inside a single fundamental cell,
and quantitative Fréchet derivative estimates up to the chosen order. -/
theorem exists_cell_cutoff (d N : ℕ) :
    ∃ a : 𝓢(ED d,ℂ), tsupport (a : ED d → ℂ) ⊆ outerCube d ∧
      EqOn (a : ED d → ℂ) (fun _ => 1) (innerCube d) ∧
      ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (a : ED d → ℂ) x‖ ≤
        (10*(d:ℝ)*((N:ℝ)+1))^k := by
  obtain ⟨f,hf,hs,hp,hD⟩ := OSWEhrenpreis.ehrenpreis_cutoff N
  let b := fun x : ED d => ∏ i : Fin d, cellFactor f i x
  have hb : ContDiff ℝ ∞ b := contDiff_prod (fun i _ => cellFactor_smooth hf i)
  have ht : tsupport b ⊆ outerCube d := by
    apply closure_minimal _ (outerCube_compact d).isClosed
    intro x hx
    by_contra h
    have hx' : ∃ i, ¬ |10*x i-5| ≤ 4 := not_forall.mp h
    obtain ⟨i,hi⟩ := hx'
    have h4 : 10*x i-5 ∉ tsupport f :=
      fun j => hi (by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hs j)
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) (by
      simp only [cellFactor,image_eq_zero_of_notMem_tsupport h4,Complex.ofReal_zero]))
  let hbc : HasCompactSupport b := (outerCube_compact d).of_isClosed_subset (isClosed_tsupport b) ht
  let a := hbc.toSchwartzMap hb
  refine ⟨a,ht,?_ ,?_⟩
  · intro x hx
    change (∏ i : Fin d, cellFactor f i x) = 1
    exact Finset.prod_eq_one fun i _ => by simp only [cellFactor,hp _ (hx i).le,Complex.ofReal_one]
  · intro k hk x
    change ‖iteratedFDeriv ℝ k b x‖ ≤ _
    convert product_jet_envelope (cellFactor f) (10*((N:ℝ)+1)) (by positivity) N
      (cellFactor_smooth hf) (cellFactor_jet hf hD) Finset.univ k hk x using 1
    rw [Finset.card_univ,Fintype.card_fin]; ring
#print axioms exists_cell_cutoff
end OSWCellCutoff

namespace OSWCellCutoff
open LineDeriv
open scoped ContDiff Topology SchwartzMap BigOperators

private def snocRepeated {E : Type*} {k : ℕ} (v : E) (w : Fin k → E) (j : ℕ) :
    Fin (k+j) → E :=
  match j with
  | 0 => w
  | j+1 => Fin.snoc (snocRepeated v w j) v

private theorem norm_prod_snocRepeated {E : Type*} [Norm E] {k : ℕ}
    (v : E) (w : Fin k → E) (j : ℕ) :
    (∏ i, ‖snocRepeated v w j i‖) = (∏ i, ‖w i‖) * ‖v‖^j := by
  induction j with
  | zero => simp [snocRepeated]
  | succ j ih =>
    rw [show (fun i => ‖snocRepeated v w (j+1) i‖) =
      Fin.snoc (fun i => ‖snocRepeated v w j i‖) ‖v‖ from by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [snocRepeated]]
    change (∏ i : Fin (k+j+1), (Fin.snoc (fun i => ‖snocRepeated v w j i‖) ‖v‖) i) = _
    rw [Fin.prod_snoc,ih,pow_succ,mul_assoc]

private theorem direction_power_jet_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (v : E) (w : Fin k → E) (j : ℕ)
    (f : 𝓢(E,ℂ)) (x : E) :
    iteratedFDeriv ℝ k ((((fun g : 𝓢(E,ℂ) => ∂_{v} g)^[j]) f : 𝓢(E,ℂ)) : E → ℂ) x w =
      iteratedFDeriv ℝ (k+j) (f : E → ℂ) x (snocRepeated v w j) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply,ih]
    rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv
      (m := snocRepeated v w j) (f := (∂_{v} f : 𝓢(E,ℂ))),
      ← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv (m := snocRepeated v w (j+1)),
      iteratedLineDerivOp_succ_right]
    simp [snocRepeated]

theorem norm_direction_power_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (k j : ℕ) (f : 𝓢(E,ℂ)) (x : E) :
    ‖iteratedFDeriv ℝ k ((((fun g : 𝓢(E,ℂ) => ∂_{v} g)^[j]) f : 𝓢(E,ℂ)) : E → ℂ) x‖ ≤
      ‖iteratedFDeriv ℝ (k+j) (f : E → ℂ) x‖ * ‖v‖^j := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro w
  rw [direction_power_jet_apply]
  refine ((iteratedFDeriv ℝ (k+j) (f : E → ℂ) x).le_opNorm _).trans_eq ?_
  rw [norm_prod_snocRepeated]
  ring

#print axioms norm_direction_power_jet
end OSWCellCutoff

namespace OSWCellCutoff
open Set LineDeriv
open scoped ContDiff Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

/-- Ordinary Schwartz seminorm of a differentiated compact cutoff times
the actual character, with the Fourier scale independent from the number
of derivatives placed on the cutoff. -/
theorem masked_direction_seminorm {d N : ℕ} (a : 𝓢(Eucl d,ℂ))
    (R B : ℝ) (hR : 0 ≤ R) (hB : 1 ≤ B)
    (hS : ∀ x ∈ tsupport (a : Eucl d → ℂ), ‖x‖ ≤ R)
    (hD : ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (a : Eucl d → ℂ) x‖ ≤ B^k)
    (w v : Eucl d) (hv : ‖v‖ ≤ 1) (j k l : ℕ) (hjl : l+j ≤ N) :
    SchwartzMap.seminorm ℂ k l
        (maskedPhase (((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[j]) a) w) ≤
      ((1+2*Real.pi)*(1+‖w‖))^l * (R^k * ((2*B)^l * B^j)) := by
  let b := ((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[j]) a
  have hbS : tsupport (b : Eucl d → ℂ) ⊆ tsupport (a : Eucl d → ℂ) := by
    dsimp only [b]
    rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp]
    exact SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _
  have hbD (p : ℕ) (hp : p ≤ l) :
      SchwartzMap.seminorm ℂ k p b ≤ R^k * B^(p+j) := by
    apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
    intro x
    by_cases hx : x ∈ tsupport (b : Eucl d → ℂ)
    · have hh := (norm_direction_power_jet v p j a x).trans
        (mul_le_mul (hD (p+j) (by omega) x) (pow_le_one₀ (norm_nonneg v) hv)
          (by positivity) (by positivity))
      rw [mul_one] at hh
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hS x (hbS hx)) _)
        hh (by positivity) (by positivity)
    · have hz : iteratedFDeriv ℝ p (b : Eucl d → ℂ) x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hx' => hx (tsupport_iteratedFDeriv_subset _ hx'))
      rw [hz,norm_zero,mul_zero]
      positivity
  apply (maskedPhase_seminorm_le b w k l).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ i ∈ Finset.range (l+1), (l.choose i : ℝ) * (R^k * B^(l+j)) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hbD (l-i) (Nat.sub_le _ _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) (by positivity))
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
        mul_pow,pow_add]
      ring

#print axioms masked_direction_seminorm

end OSWCellCutoff
open MeasureTheory VectorFourier
open scoped Topology ContDiff SchwartzMap FourierTransform InnerProductSpace

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

variable {d : ℕ}

private theorem phase_neg_integral (f : 𝓢(Eucl d,ℂ)) (w : Eucl d) :
    (∫ x, phase (-w) x * f x) = (𝓕 f) w := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [phase_apply, inner_neg_left, real_inner_comm w x, smul_eq_mul, mul_neg, neg_mul]

/-- Synthesize the cutoff distribution by summing its tested characters on
one fixed fundamental cell. This uses the actual Schwartz test identity,
not a pre-assumed Fourier transform density on a Fréchet space. -/
theorem compact_cutoff_series_representation (T : 𝓢(Eucl d,ℂ) →L[ℂ] ℂ)
    (a f : 𝓢(Eucl d,ℂ))
    (hf : ∀ x : RVec d, ¬inOpen x → f (realPoint x) = 0)
    (ha : ∀ x : RVec d, ¬(∀ i, x i ∈ Set.Ioc (0:ℝ) (0+1)) → a (realPoint x) = 0)
    (hm : ∀ x : Eucl d, f x * a x = f x)
    (hA : Summable (fun j : KVec d => ‖T (maskedPhase a (latticePoint j))‖)) :
    T f = ∫ x, (∑' j : KVec d, T (maskedPhase a (latticePoint j)) *
      phase (-latticePoint j) x) * f x := by
  let c (j : KVec d) := T (maskedPhase a (latticePoint j))
  let u (j : KVec d) (x : Eucl d) := c j * phase (-latticePoint j) x
  let g (j : KVec d) (x : Eucl d) := u j x * f x
  have hu (j : KVec d) (x : Eucl d) : ‖u j x‖ = ‖c j‖ := by
    simp only [u,norm_mul,phase_norm,mul_one]
  have hg (j : KVec d) : Integrable (g j) := by
    apply ((f.integrable.norm).const_mul ‖c j‖).mono
    · have h : Continuous (g j) := (continuous_const.mul (phase_smooth _).continuous).mul f.continuous
      exact h.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [show ‖g j x‖ = ‖u j x‖ * ‖f x‖ from norm_mul _ _, hu]
        exact le_abs_self _
  have hsum : Summable (fun j : KVec d => ∫ x, ‖g j x‖) := by
    convert hA.mul_right (∫ x, ‖f x‖) using 1
    funext j
    rw [show (fun x => ‖g j x‖) = (fun x => ‖c j‖ * ‖f x‖) by
      funext x
      rw [show ‖g j x‖ = ‖u j x‖ * ‖f x‖ from norm_mul _ _, hu], integral_const_mul]
  have ht := hasSum_integral_of_summable_integral_norm hg hsum
  have hcoeff (j : KVec d) : (∫ x, g j x) = (𝓕 f) (latticePoint j) • c j := by
    have h : (fun x => g j x) = fun x => c j * (phase (-latticePoint j) x * f x) := by
      funext x
      exact mul_assoc _ _ _
    rw [h, integral_const_mul, phase_neg_integral, smul_eq_mul, mul_comm]
  simp_rw [hcoeff] at ht
  rw [← (T.hasSum (hasSum_masked_fourier f a hf ha hm)).tsum_eq]
  simp_rw [map_smul]
  change (∑' j : KVec d, (𝓕 f) (latticePoint j) • c j) =
    ∫ x, (∑' j : KVec d, u j x) * f x
  rw [ht.tsum_eq]
  apply integral_congr_ae
  filter_upwards [] with x
  exact tsum_mul_right

private theorem sampledPhase_derivative_le (c : ℂ) (w x : Eucl d) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => c * phase (-w) y) x‖ ≤ ‖c‖ * (2*Real.pi*‖w‖)^k := by
  change ‖iteratedFDeriv ℝ k (c • phase (-w)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((phase_smooth (-w)).of_le (by simp)).contDiffAt,
    norm_smul]
  exact mul_le_mul_of_nonneg_left (by simpa only [norm_neg] using phase_derivative_le (-w) x k)
    (norm_nonneg c)

/-- Absolute moments of the tested characters yield the corresponding
smoothness and derivative bound on the same Fourier representative. -/
theorem compact_cutoff_series_smooth (c : KVec d → ℂ) (r : ℕ)
    (hs : ∀ k ≤ r, Summable (fun j => ‖c j‖ * (2*Real.pi*‖latticePoint j‖)^k)) :
    ContDiff ℝ r (fun x : Eucl d => ∑' j : KVec d, c j * phase (-latticePoint j) x) ∧
      ∀ (k : ℕ), k ≤ r → ∀ x : Eucl d,
        ‖iteratedFDeriv ℝ k (fun x : Eucl d => ∑' j : KVec d, c j * phase (-latticePoint j) x) x‖ ≤
          ∑' j : KVec d, ‖c j‖ * (2*Real.pi*‖latticePoint j‖)^k := by
  let u (j : KVec d) (x : Eucl d) := c j * phase (-latticePoint j) x
  let v (k : ℕ) (j : KVec d) := ‖c j‖ * (2*Real.pi*‖latticePoint j‖)^k
  have hd (j : KVec d) : ContDiff ℝ (r : ℕ∞) (u j) := by
    change ContDiff ℝ ((r : ℕ∞) : ℕ∞ω) (fun x => c j • phase (-latticePoint j) x)
    exact ContDiff.const_smul (c j) ((phase_smooth (-latticePoint j)).of_le (by simp))
  have hv (k : ℕ) (hk : (k : ℕ∞) ≤ (r : ℕ∞)) : Summable (v k) :=
    hs k (by exact_mod_cast hk)
  have hb (k : ℕ) (j : KVec d) (x : Eucl d) :
      ‖iteratedFDeriv ℝ k (u j) x‖ ≤ v k j :=
    sampledPhase_derivative_le (c j) (latticePoint j) x k
  have hh : ContDiff ℝ (r : ℕ∞) (fun x => ∑' j, u j x) :=
    contDiff_tsum hd hv (fun k j x _ => hb k j x)
  refine ⟨by simpa only [WithTop.coe_natCast] using hh, fun k hk x => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun x => ∑' j, u j x) x‖ ≤ ∑' j, v k j
  rw [iteratedFDeriv_tsum_apply hd hv (fun k j x _ => hb k j x) (by exact_mod_cast hk)]
  have hj := (hs k hk).of_nonneg_of_le (fun j => norm_nonneg _) (fun j => hb k j x)
  exact (norm_tsum_le_tsum_norm hj).trans (hj.tsum_le_tsum (fun j => hb k j x) (hs k hk))

#print axioms compact_cutoff_series_representation
#print axioms compact_cutoff_series_smooth

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open MeasureTheory Set Filter
open scoped Topology ContDiff SchwartzMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

/-- Continuous Fourier representatives of the same tempered functional
on the open physical patch are independent of every auxiliary cutoff. -/
theorem continuous_representatives_eqOn {d : ℕ} {U : Set (Eucl d)} (hU : IsOpen U)
    {g h : Eucl d → ℂ} (hg : Continuous g) (hh : Continuous h)
    (he : ∀ φ : 𝓢(Eucl d,ℂ), HasCompactSupport (φ : Eucl d → ℂ) →
      tsupport (φ : Eucl d → ℂ) ⊆ U → (∫ x, g x * φ x) = ∫ x, h x * φ x) :
    EqOn g h U := by
  have loc : LocallyIntegrableOn (fun x => g x - h x) U (volume : Measure (Eucl d)) :=
    (hg.sub hh).continuousOn.locallyIntegrableOn hU.measurableSet
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero loc (fun φ hφ hc hs => by
    let c : Eucl d → ℂ := Complex.ofRealCLM ∘ φ
    have c0 : HasCompactSupport c := hc.comp_left rfl
    have cs : tsupport c ⊆ U := (tsupport_comp_subset rfl φ).trans hs
    have cd : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp hφ
    let a : 𝓢(Eucl d,ℂ) := c0.toSchwartzMap cd
    have hi : (∫ x, g x * c x) = ∫ x, h x * c x := he a c0 cs
    have hg' : Integrable (fun x => g x * c x) :=
      (hg.mul cd.continuous).integrable_of_hasCompactSupport c0.mul_left
    have hh' : Integrable (fun x => h x * c x) :=
      (hh.mul cd.continuous).integrable_of_hasCompactSupport c0.mul_left
    have hrewrite : (fun x => φ x • (g x - h x)) = fun x => g x * c x - h x * c x := by
      funext x
      change c x * (g x - h x) = _
      ring
    rw [hrewrite, integral_sub hg' hh', hi, sub_self])
  apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Eucl d))) _ hU hg.continuousOn hh.continuousOn
  apply (ae_restrict_iff' hU.measurableSet).2
  filter_upwards [hae] with x hx hxu
  exact sub_eq_zero.mp (hx hxu)

#print axioms continuous_representatives_eqOn

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal NNReal

namespace OSWAnalyticRepresentative

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- A genuine real Taylor series of the distribution representative,
not a declaration that it is analytic or a family of scalar restrictions. -/
theorem analyticOnNhd_of_local_jet_bound {f : E → G} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 < A)
    (hD : ∀ k (x : E), x ∈ U → ‖iteratedFDeriv ℝ k f x‖ ≤ C*A^k*(k.factorial : ℝ)) :
    AnalyticOnNhd ℝ f U := by
  intro x hx
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hU x hx
  let ρ : ℝ≥0 := ⟨min (ε/2) (1/(4*A)), le_min (by positivity) (by positivity)⟩
  have hρ : 0 < (ρ : ℝ) := lt_min (by positivity) (by positivity)
  have hρe : (ρ : ℝ) ≤ ε/2 := min_le_left _ _
  have hρA : (ρ : ℝ) ≤ 1/(4*A) := min_le_right _ _
  have hρA' : 2*A*(ρ : ℝ) ≤ 1/2 := by
    have he := (le_div_iff₀ (show 0 < 4*A by positivity)).mp hρA
    linarith
  let p : FormalMultilinearSeries ℝ E G := fun k => ((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k f x
  have hp (k : ℕ) : ‖p k‖ ≤ C*A^k := by
    have hpos : 0 < (k.factorial : ℝ) := by positivity
    change ‖((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k f x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul, div_le_iff₀ hpos]
    exact hD k x hx
  have hpρ : (ρ : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound C fun k => ?_
    calc
      _ ≤ (C*A^k)*(ρ : ℝ)^k := mul_le_mul_of_nonneg_right (hp k) (by positivity)
      _ = C*(A*(ρ : ℝ))^k := by rw [mul_pow,mul_assoc]
      _ ≤ C := by
        apply mul_le_of_le_one_right hC
        exact pow_le_one₀ (by positivity) (by nlinarith [hρA',mul_nonneg hA.le hρ.le])
  refine ⟨p,ρ,⟨hpρ,by exact_mod_cast hρ,?_⟩⟩
  intro y hy
  have hny : ‖y‖ < (ρ : ℝ) := by
    simpa only [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hy
  let u := 2*A*‖y‖
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu1 : u < 1 := by
    dsimp only [u]
    have he := mul_le_mul_of_nonneg_left hny.le (show 0 ≤ 2*A by positivity)
    linarith
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : x+t•y ∈ U := by
    apply hεU
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) (by linarith)
  have hJ (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ k f (x+t•y) (fun _ => y)‖ ≤ C*A^k*(k.factorial : ℝ)*‖y‖^k := by
    refine ((iteratedFDeriv ℝ k f (x+t•y)).le_opNorm _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hD k _ (hz t ht)) (by positivity)
  have hrem (n : ℕ) :
      ‖f (x+y) - ∑ k ∈ Finset.range (n+1), p k (fun _ => y)‖ ≤ C*u^(n+1) := by
    let Q := fun t : ℝ => (1-t)^n • iteratedFDeriv ℝ (n+1) f (x+t•y) (fun _ => y)
    rw [map_add_eq_sum_add_integral_iteratedFDeriv (n := n)
      (fun t ht => (hf.contDiffAt (hU.mem_nhds (hz t ht))).of_le (by simp))]
    simp only [p, smul_apply]
    change ‖(_ + (n.factorial : ℝ)⁻¹ • (∫ t in (0:ℝ)..1, Q t)) - _‖ ≤ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    let D := C*A^(n+1)*((n+1).factorial : ℝ)*‖y‖^(n+1)
    have hQ : ∀ t ∈ Icc (0:ℝ) 1, ‖Q t‖ ≤ D := by
      intro t ht
      dsimp only [Q]
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith [ht.2]) _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by linarith [ht.2])
        (by linarith [ht.1]))).trans (hJ _ _ ht)
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := Q) (a := (0:ℝ)) (b := 1) (C := D) (fun t ht => hQ t (by simpa only [uIcc_of_le zero_le_one] using (uIoc_subset_uIcc ht)))
    rw [sub_zero,abs_one,mul_one] at hi
    calc
      _ ≤ (n.factorial : ℝ)⁻¹ * D := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = (n+1 : ℝ)*(C*(A*‖y‖)^(n+1)) := by
        dsimp only [D]
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_pow]
        field_simp
      _ ≤ (2:ℝ)^(n+1)*(C*(A*‖y‖)^(n+1)) := by
        have ht : ∀ j : ℕ, (j:ℝ) ≤ (2:ℝ)^j := by
          intro j
          induction j with
          | zero => norm_num
          | succ j ih =>
            rw [pow_succ,Nat.cast_succ]
            have h1 : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
            linarith
        exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_succ] using ht (n+1)) (by positivity)
      _ = C*u^(n+1) := by dsimp only [u]; simp only [mul_pow]; ring
  have hyA : A*‖y‖ < 1 := by dsimp [u] at hu1; nlinarith [mul_nonneg hA.le (norm_nonneg y)]
  have habs : Summable (fun k => ‖p k (fun _ => y)‖) := by
    refine ((summable_geometric_of_lt_one (by positivity) hyA).mul_left C).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun k => ?_)
    calc
      _ ≤ ‖p k‖*‖y‖^k := by simpa using (p k).le_opNorm (fun _ => y)
      _ ≤ (C*A^k)*‖y‖^k := mul_le_mul_of_nonneg_right (hp k) (by positivity)
      _ = _ := by rw [mul_pow,mul_assoc]
  let S := fun n => ∑ k ∈ Finset.range (n+1), p k (fun _ => y)
  have hS₁ : Tendsto S atTop (𝓝 (∑' k, p k (fun _ => y))) :=
    ((hasSum_iff_tendsto_nat_of_summable_norm habs).mp habs.of_norm.hasSum).comp
      (tendsto_add_atTop_nat 1)
  have hS₂ : Tendsto S atTop (𝓝 (f (x+y))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have ht : Tendsto (fun n : ℕ => C*u^(n+1)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hu hu1).comp
        (tendsto_add_atTop_nat 1)).const_mul C
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht
    rw [norm_sub_rev]
    exact hrem n
  rw [← tendsto_nhds_unique hS₁ hS₂]
  exact habs.of_norm.hasSum

#print axioms analyticOnNhd_of_local_jet_bound
end OSWAnalyticRepresentative
namespace OSWActualAnalyticSeed
open Set Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWCellCutoff

/-- Recover one genuine analytic representative from order-dependent
compact Fourier seeds. The local tests and the plateau never change,
so distributional uniqueness is applied before taking all derivatives. -/
theorem analytic_seed_of_moment_bounds {d : ℕ} (T : 𝓢(Eucl d,ℂ) →L[ℂ] ℂ)
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 < A)
    (hmom : ∀ q : ℕ, ∃ a : 𝓢(Eucl d,ℂ), tsupport (a : Eucl d → ℂ) ⊆ outerCube d ∧
      EqOn (a : Eucl d → ℂ) (fun _ => 1) (innerCube d) ∧
      (∀ k ≤ q, Summable (fun j : KVec d =>
        ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^k)) ∧
      (∑' j : KVec d, ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^q) ≤
        C*A^q*(q.factorial : ℝ)) :
    ∃ g : Eucl d → ℂ, Continuous g ∧ AnalyticOnNhd ℝ g (innerCube d) ∧
      (∀ k (x : Eucl d), x ∈ innerCube d → ‖iteratedFDeriv ℝ k g x‖ ≤ C*A^k*(k.factorial : ℝ)) ∧
      ∀ f : 𝓢(Eucl d,ℂ), tsupport (f : Eucl d → ℂ) ⊆ innerCube d →
        T f = ∫ x, g x*f x := by
  classical
  choose a hS hplate hs hbound using hmom
  let c := fun (q : ℕ) (j : KVec d) => T (maskedPhase (a q) (latticePoint j))
  let G := fun (q : ℕ) (x : Eucl d) => ∑' j : KVec d, c q j * phase (-latticePoint j) x
  have hSm (q : ℕ) := compact_cutoff_series_smooth (c q) q (hs q)
  have hCt (q : ℕ) : Continuous (G q) := (hSm q).1.continuous
  have hRepr (q : ℕ) (f : 𝓢(Eucl d,ℂ)) (hf : tsupport (f : Eucl d → ℂ) ⊆ innerCube d) :
      T f = ∫ x, G q x*f x := by
    have hf' (x : RVec d) (hx : ¬ inOpen x) : f (realPoint x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro he
      apply hx
      have hi := outerCube_inside_unit d (a := realPoint x)
        (fun i => (hf he i).le.trans (by norm_num))
      change ∀ i, x i ∈ Ioo (0:ℝ) (0+1)
      simpa [realPoint] using hi
    have ha' (x : RVec d) (hx : ¬ (∀ i, x i ∈ Ioc (0:ℝ) (0+1))) :
        a q (realPoint x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro he
      apply hx
      intro i
      have hi := outerCube_inside_unit d (hS q he) i
      exact ⟨hi.1,hi.2.le.trans (by norm_num)⟩
    have hm' (x : Eucl d) : f x * a q x = f x := by
      by_cases hx : x ∈ tsupport (f : Eucl d → ℂ)
      · rw [hplate q (hf hx),mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
    exact compact_cutoff_series_representation T (a q) f hf' ha' hm'
      (by simpa only [pow_zero,mul_one] using hs q 0 (Nat.zero_le q))
  have hEq (q : ℕ) : EqOn (G q) (G 0) (innerCube d) :=
    continuous_representatives_eqOn (innerCube_open d) (hCt q) (hCt 0)
      (fun f _ hf => (hRepr q f hf).symm.trans (hRepr 0 f hf))
  have hCd : ContDiffOn ℝ ∞ (G 0) (innerCube d) :=
    contDiffOn_infty.2 fun q => (hSm q).1.contDiffOn.congr (hEq q).symm
  have hJet (k : ℕ) (x : Eucl d) (hx : x ∈ innerCube d) :
      ‖iteratedFDeriv ℝ k (G 0) x‖ ≤ C*A^k*(k.factorial : ℝ) := by
    have hE : G k =ᶠ[𝓝 x] G 0 := (hEq k).eventuallyEq_of_mem ((innerCube_open d).mem_nhds hx)
    rw [← (hE.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds]
    exact ((hSm k).2 k le_rfl x).trans (hbound k)
  exact ⟨G 0,hCt 0,OSWAnalyticRepresentative.analyticOnNhd_of_local_jet_bound
    (innerCube_open d) hCd hC hA hJet,hJet,hRepr 0⟩

#print axioms analytic_seed_of_moment_bounds
end OSWActualAnalyticSeed
namespace OSWLeibnizCommutator

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The exact frequency extraction identity. Here D is the actual Schwartz
directional derivative, M a character multiplier, and D M - M D = a M. -/
theorem eigen_commutator_power (D M : A) (a : R) (h : D*M - M*D = a • M) (n : ℕ) :
    a^n • M = ∑ j ∈ Finset.range (n+1), ((-1:R)^j * (n.choose j : R)) •
      (D^(n-j) * M * D^j) := by
  classical
  let P := LinearMap.mulLeft R D
  let Q := LinearMap.mulRight R D
  let L : Module.End R A := -Q+P
  have hL : L M = a • M := by
    change -(M*D)+D*M = _
    rw [add_comm, ← sub_eq_add_neg]
    exact h
  have hen (k : ℕ) : (L^k) M = a^k • M := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hL, smul_smul, pow_succ]
  rw [← hen n, show L = -Q+P from rfl,
    ((LinearMap.commute_mulLeft_right (R := R) D D).symm.neg_left).add_pow]
  simp only [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  let B := (-Q)^j * P^(n-j)
  change (B * (n.choose j : Module.End R A)) M = _
  have hh : B * (n.choose j : Module.End R A) = (n.choose j) • B := by
    rw [nsmul_eq_mul]
    exact (Nat.cast_commute (n.choose j) B).eq.symm
  have hE : ((n.choose j) • B) M = (n.choose j) • B M :=
    map_nsmul (LinearMap.applyₗ (R := R) (M₂ := A) M) (n.choose j) B
  rw [hh, hE]
  dsimp only [B]
  rw [← neg_one_smul R Q, smul_pow, smul_mul_assoc, LinearMap.smul_apply,
    Module.End.mul_apply]
  dsimp only [P,Q]
  rw [LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, mul_comm]

#print axioms eigen_commutator_power

end OSWLeibnizCommutator

open LineDeriv
open scoped SchwartzMap InnerProductSpace ContDiff

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

variable {d : ℕ}

private def phaseArgument (w : Eucl d) : Eucl d →L[ℝ] ℂ :=
  (↑(2*Real.pi:ℝ)*Complex.I : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ w))

private theorem phaseArgument_apply (w v : Eucl d) :
    phaseArgument w v = (↑(2*Real.pi*inner ℝ w v) * Complex.I : ℂ) := by
  change (↑(2*Real.pi:ℝ)*Complex.I : ℂ) * (↑(inner ℝ w v)) = _
  push_cast
  ring

private theorem phase_directional_deriv (w v x : Eucl d) :
    fderiv ℝ (phase w) x v = phaseArgument w v * phase w x := by
  have he : (fun x => Complex.exp (phaseArgument w x)) = phase w := by
    funext x
    rw [phase_apply, phaseArgument_apply]
  rw [← he, (phaseArgument w).hasFDerivAt.cexp.fderiv]
  change Complex.exp (phaseArgument w x) * phaseArgument w v =
    phaseArgument w v * Complex.exp (phaseArgument w x)
  exact mul_comm _ _

/-- The exact commutator on the actual Schwartz space. In conjunction with
commuting left and right multiplication, this extracts an arbitrary Fourier
frequency power using only pure-direction tested derivatives. -/
theorem maskedPhase_directional_commutator (w v : Eucl d) :
    let D := (lineDerivOpCLM ℂ 𝓢(Eucl d,ℂ) v).toLinearMap
    let M := (SchwartzMap.smulLeftCLM ℂ (phase w)).toLinearMap
    D*M - M*D = phaseArgument w v • M := by
  intro D M
  ext a x
  change (D (M a) - M (D a)) x = (phaseArgument w v • M a) x
  have ha (b : 𝓢(Eucl d,ℂ)) : D b x = fderiv ℝ (b : Eucl d → ℂ) x v :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
  have hm (b : 𝓢(Eucl d,ℂ)) (y : Eucl d) : M b y = phase w y * b y :=
    maskedPhase_apply b w y
  rw [sub_apply, smul_apply, ha, hm, hm, ha]
  have hmul : (M a : Eucl d → ℂ) = phase w * a := funext (hm a)
  rw [hmul]
  have hφ : DifferentiableAt ℝ (phase w) x := ((phase_smooth w).differentiable (by simp)) x
  have hd := hφ.hasFDerivAt.mul (a.hasFDerivAt x)
  rw [hd.fderiv, add_apply, smul_apply,
    smul_apply, phase_directional_deriv]
  simp only [smul_eq_mul]
  ring

/-- Pure-direction extraction of a Fourier monomial from the actual compact
Schwartz mask. All terms keep the original support of the mask. -/
theorem maskedPhase_frequency_pow (a : 𝓢(Eucl d,ℂ)) (w v : Eucl d) (n : ℕ) :
    let D := (lineDerivOpCLM ℂ 𝓢(Eucl d,ℂ) v).toLinearMap
    (phaseArgument w v)^n • maskedPhase a w =
      ∑ j ∈ Finset.range (n+1), ((-1:ℂ)^j * (n.choose j : ℂ)) •
        (D^(n-j)) (maskedPhase ((D^j) a) w) := by
  intro D
  let M := (SchwartzMap.smulLeftCLM ℂ (phase w)).toLinearMap
  have h : D*M - M*D = phaseArgument w v • M := maskedPhase_directional_commutator w v
  have he := OSWLeibnizCommutator.eigen_commutator_power D M (phaseArgument w v) h n
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    M, maskedPhase, ContinuousLinearMap.coe_coe] using
    congrArg (fun L : Module.End ℂ 𝓢(Eucl d,ℂ) => L a) he

#print axioms maskedPhase_directional_commutator
#print axioms maskedPhase_frequency_pow

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
namespace OSWCellCutoff
open Set LineDeriv
open scoped ContDiff Topology SchwartzMap BigOperators InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

private theorem comp_mask_tsupport {d : ℕ} (g : 𝓢(Eucl d,ℂ)) (w : Eucl d) :
    tsupport (maskedPhase g w : Eucl d → ℂ) ⊆ tsupport (g : Eucl d → ℂ) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  exact subset_tsupport g (fun he => hx (by simp only [maskedPhase_apply,he,mul_zero]))

private theorem phaseArgument_norm {d : ℕ} (w v : Eucl d) :
    ‖TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.phaseArgument w v‖ =
      2*Real.pi*|inner ℝ w v| := by
  rw [TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.phaseArgument_apply,
    norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (show 0 ≤ 2*Real.pi by positivity)]

/-- This uses the true distribution Cauchy bound in one coordinate and
the exact frequency commutator. The factor linear in mask base in the
quantity raised to order s does not multiply the analytic-order exponent. -/
theorem localized_character_power {d N : ℕ} (T : 𝓢(Eucl d,ℂ) →L[ℂ] ℂ)
    (K : Set (Eucl d)) (a : 𝓢(Eucl d,ℂ)) (w v : Eucl d)
    (hv : ‖v‖ ≤ 1) (s : ℕ) (R B A M : ℝ)
    (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hs : tsupport (a : Eucl d → ℂ) ⊆ K)
    (hS : ∀ x ∈ tsupport (a : Eucl d → ℂ), ‖x‖ ≤ R)
    (hD : ∀ k ≤ N+s, ∀ x, ‖iteratedFDeriv ℝ k (a : Eucl d → ℂ) x‖ ≤ B^k)
    (hT : ∀ (g : 𝓢(Eucl d,ℂ)) (q : ℕ) (U : ℝ),
      tsupport (g : Eucl d → ℂ) ⊆ K →
      0 ≤ U → (∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l g ≤ U) →
      ‖T (((fun f : 𝓢(Eucl d,ℂ) => ∂_{v} f)^[q]) g)‖ ≤
        M*A^q*(q.factorial : ℝ)*U) :
    (2*Real.pi*|inner ℝ w v|)^N * ‖T (maskedPhase a w)‖ ≤
      (M*(R*(2*B)*((1+2*Real.pi)*(1+‖w‖)))^s) *
        ∑ j ∈ Finset.range (N+1), (N.choose j : ℝ) * ((N-j).factorial : ℝ) *
          A^(N-j) * B^j := by
  let D := (lineDerivOpCLM ℂ 𝓢(Eucl d,ℂ) v).toLinearMap
  let e := (1+2*Real.pi)*(1+‖w‖)
  let H := (R*(2*B)*e)^s
  have he : 1 ≤ e := by
    dsimp only [e]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_pos]) (by linarith [norm_nonneg w])
  have h2B : 1 ≤ 2*B := by linarith
  have hpow (g : 𝓢(Eucl d,ℂ)) (j : ℕ) :
      (D^j) g = ((fun f : 𝓢(Eucl d,ℂ) => ∂_{v} f)^[j]) g := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']; rfl
  have hS' (j : ℕ) :
      tsupport (maskedPhase ((D^j) a) w : Eucl d → ℂ) ⊆ K := by
    apply (comp_mask_tsupport _ _).trans
    rw [hpow, ← iteratedLineDerivOp_const_eq_iter_lineDerivOp]
    exact (SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _).trans hs
  have hsemin (j : ℕ) (hj : j ≤ N) (k : ℕ) (hk : k ≤ s) (l : ℕ) (hl : l ≤ s) :
      SchwartzMap.seminorm ℂ k l (maskedPhase ((D^j) a) w) ≤ H * B^j := by
    rw [hpow]
    have hb := masked_direction_seminorm a R B (by linarith) hB hS hD w v hv j k l
      (by omega)
    apply hb.trans
    change e^l*(R^k*((2*B)^l*B^j)) ≤ _
    calc
      _ ≤ e^s*(R^s*((2*B)^s*B^j)) := by
        apply mul_le_mul (pow_le_pow_right₀ he hl) _ (by positivity) (by positivity)
        apply mul_le_mul (pow_le_pow_right₀ hR hk) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2B hl) (by positivity)
      _ = _ := by simp only [H, e, mul_pow]; ring
  have hterm (j : ℕ) (hj : j ≤ N) :
      ‖T ((D^(N-j)) (maskedPhase ((D^j) a) w))‖ ≤
        M*A^(N-j)*((N-j).factorial : ℝ)*(H*B^j) := by
    rw [hpow]
    exact hT _ _ _ (hS' j) (by dsimp [H,e]; positivity) (hsemin j hj)
  have hf := congrArg T (maskedPhase_frequency_pow a w v N)
  change T (_ • maskedPhase a w) = T (∑ j ∈ Finset.range (N+1),
    ((-1:ℂ)^j * (N.choose j : ℂ)) • (D^(N-j)) (maskedPhase ((D^j) a) w)) at hf
  simp only [map_smul,map_sum] at hf
  have hnorm : (2*Real.pi*|inner ℝ w v|)^N * ‖T (maskedPhase a w)‖ =
      ‖(TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.phaseArgument w v)^N •
        T (maskedPhase a w)‖ := by rw [norm_smul,norm_pow,phaseArgument_norm]
  rw [hnorm,hf]
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  rw [norm_smul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (hterm j hj') (by positivity)).trans_eq (by
    change _ = (M*H)*_
    ring)

#print axioms localized_character_power

end OSWCellCutoff
open Set
open scoped BigOperators RealInnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

namespace OSWGridEstimate

private theorem one_le_intAbs_of_ne_zero (j : ℤ) (hj : j ≠ 0) : 1 ≤ |(j:ℝ)| := by
  by_cases hj' : 0 ≤ j
  · rw [abs_of_nonneg (by exact_mod_cast hj')]
    exact_mod_cast (show 1 ≤ j by omega)
  · rw [abs_of_nonpos (by exact_mod_cast (le_of_not_ge hj'))]
    exact_mod_cast (show 1 ≤ -j by omega)

private theorem lattice_norm_le_of_max {d : ℕ} (j : KVec d) (i : Fin d)
    (hi : ∀ a, |(j a:ℝ)| ≤ |(j i:ℝ)|) :
    ‖latticePoint j‖ ≤ ((d:ℝ)+1) * |(j i:ℝ)| := by
  rw [PiLp.norm_eq_of_L2]
  apply (Real.sqrt_le_left (by positivity)).2
  have h (a : Fin d) : ‖latticePoint j a‖ ≤ |(j i:ℝ)| := by
    change ‖(j a : ℝ)‖ ≤ _
    exact hi a
  calc
    _ ≤ ∑ _a : Fin d, |(j i:ℝ)|^2 := Finset.sum_le_sum
      (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h a) 2)
    _ = (d:ℝ)*|(j i:ℝ)|^2 := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- Any nonzero Fourier lattice character has an actual coordinate
on which its multiplier controls the full physical frequency. -/
theorem exists_dominant_lattice_coordinate {d : ℕ} (j : KVec d) (hj : j ≠ 0) :
    ∃ i : Fin d,
      1 + ‖latticePoint j‖ ≤ (((d:ℝ)+2)/(2*Real.pi)) *
        (2*Real.pi*|inner ℝ (latticePoint j) (EuclideanSpace.single i 1)|) := by
  classical
  have hn : ∃ i, j i ≠ 0 := by
    by_contra! h
    exact hj (funext h)
  obtain ⟨k,hk⟩ := hn
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun a => |(j a:ℝ)|) ⟨k,Finset.mem_univ k⟩
  have h₀ := (one_le_intAbs_of_ne_zero _ hk).trans (hi k (Finset.mem_univ k))
  refine ⟨i,?_⟩
  have hn₀ := lattice_norm_le_of_max j i (fun k => hi k (Finset.mem_univ k))
  have hE : inner ℝ (latticePoint j) (EuclideanSpace.single i 1) = j i := by
    rw [real_inner_comm, EuclideanSpace.inner_single_left]
    norm_num
    rfl
  rw [hE]
  calc
    _ ≤ ((d:ℝ)+2)*|(j i:ℝ)| := by linarith
    _ = _ := by field_simp

/-- The summable product weight is recovered from the polynomial
decay of order 2d on the full lattice. -/
theorem inverse_norm_power_le_grid_weight {d : ℕ} (j : KVec d) :
    (1+‖latticePoint j‖)⁻¹^(2*d) ≤ ∏ i, intWeight (j i) := by
  have hp (i : Fin d) : 1+|(j i:ℝ)| ≤ 1+‖latticePoint j‖ := by
    have h := PiLp.norm_apply_le (latticePoint j) i
    change ‖(j i:ℝ)‖ ≤ _ at h
    simpa only [Real.norm_eq_abs,add_le_add_iff_left] using h
  have h (i : Fin d) : ((1+‖latticePoint j‖)⁻¹)^2 ≤ intWeight (j i) := by
    rw [intWeight, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (hp i)) 2
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
    using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin d))) (fun _ _ => by positivity) (fun i _ => h i)

private theorem factorial_shift (q t : ℕ) :
    ((q+t).factorial : ℝ) ≤ (q.factorial : ℝ)*((q:ℝ)+t+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have H : (q:ℝ)+t+1 ≤ (q:ℝ)+(t+1)+1 := by linarith
    rw [Nat.add_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.cast_add,
      pow_succ,Nat.cast_succ]
    calc
      _ ≤ ((q:ℝ)+t+1)*((q.factorial : ℝ)*((q:ℝ)+t+1)^t) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ ((q:ℝ)+(t+1)+1)*((q.factorial : ℝ)*((q:ℝ)+(t+1)+1)^t) := by
        gcongr
      _ = _ := by ring

/-- Taking finitely many extra derivatives for the fixed seminorm order
and lattice summability leaves a single Cauchy factorial. -/
theorem shifted_factorial_envelope (q t s : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ((q+t).factorial : ℝ)*((q:ℝ)+t+s+1)^s * L^(q+t) ≤
      (q.factorial : ℝ) * (((t:ℝ)+s+1)^(s+t)*L^t) * ((2:ℝ)^(s+t)*L)^q := by
  have hpow (k : ℕ) : (k:ℝ)+1 ≤ (2:ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ]
      have h : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
      linarith
  let C := (t:ℝ)+s+1
  have hG : (q:ℝ)+t+s+1 ≤ C*(2:ℝ)^q := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hpow q) (by positivity))
    dsimp only [C]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ q from by positivity) (show (0:ℝ) ≤ (t:ℝ)+s from by positivity)]
  have hr : (q:ℝ)+t+1 ≤ C*(2:ℝ)^q := by
    refine (show (q:ℝ)+t+1 ≤ (q:ℝ)+t+s+1 by linarith [show (0:ℝ) ≤ s from by positivity]).trans hG
  calc
    _ ≤ ((q.factorial : ℝ)*(C*(2:ℝ)^q)^t) * (C*(2:ℝ)^q)^s * L^(q+t) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hG s) (by positivity) (by positivity)
      exact (factorial_shift q t).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hr t) (by positivity))
    _ = _ := by
      change _ = (q.factorial : ℝ)*(C^(s+t)*L^t)*((2:ℝ)^(s+t)*L)^q
      rw [pow_add C, pow_add L, mul_pow ((2:ℝ)^(s+t)) L, mul_pow C, mul_pow C]
      have hr (a : ℕ) : ((2:ℝ)^q)^a = ((2:ℝ)^a)^q := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [hr t,hr s,pow_add (2:ℝ) s t,mul_pow ((2:ℝ)^s) ((2:ℝ)^t)]
      ring

#print axioms exists_dominant_lattice_coordinate
#print axioms inverse_norm_power_le_grid_weight
#print axioms shifted_factorial_envelope

end OSWGridEstimate
namespace OSWQuantitativeSeed

/-- The cutoff Leibniz sum has just one factorial: derivative order on the
mask and Cauchy derivative order do not produce a second factorial. -/
theorem cauchy_cutoff_leibniz_bound {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (N s : ℕ) :
    (∑ j ∈ Finset.range (N+1),
      (N.choose j : ℝ) * ((N-j).factorial : ℝ) * A^(N-j) * (B*((N+s : ℕ):ℝ))^j) ≤
        (N.factorial : ℝ) * Real.exp (B*(s:ℝ)/A) * (A*Real.exp (B/A))^N := by
  let X := B*((N+s:ℕ):ℝ)/A
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have he (j : ℕ) (hj : j ≤ N) :
      (N.choose j : ℝ) * ((N-j).factorial : ℝ) * A^(N-j) * (B*((N+s : ℕ):ℝ))^j =
        ((N.factorial : ℝ)*A^N) * (X^j/(j.factorial:ℝ)) := by
    have hf : (N.choose j : ℝ) * ((N-j).factorial : ℝ) * (j.factorial:ℝ) =
        (N.factorial:ℝ) := by
      exact_mod_cast (by rw [Nat.mul_right_comm]; exact Nat.choose_mul_factorial_mul_factorial hj :
        N.choose j * (N-j).factorial * j.factorial = N.factorial)
    have hp : A^(N-j) * (B*((N+s : ℕ):ℝ))^j = A^N * X^j := by
      have hX' : B*((N+s : ℕ):ℝ) = A*X := by dsimp [X]; field_simp
      calc
        _ = A^(N-j) * (A*X)^j := by rw [hX']
        _ = A^((N-j)+j) * X^j := by rw [mul_pow, pow_add, mul_assoc]
        _ = _ := by rw [Nat.sub_add_cancel hj]
    rw [mul_assoc, hp, ← mul_div_assoc]
    have hj' : (j.factorial : ℝ) ≠ 0 := by positivity
    apply (eq_div_iff hj').2
    calc
      _ = ((N.choose j : ℝ) * ((N-j).factorial : ℝ) * (j.factorial:ℝ)) *
          (A^N * X^j) := by ring
      _ = _ := by rw [hf, mul_assoc]
  calc
    _ = ((N.factorial:ℝ)*A^N) * (∑ j ∈ Finset.range (N+1), X^j / (j.factorial:ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact he j (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)
    _ ≤ ((N.factorial:ℝ)*A^N) * Real.exp X :=
      mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hX _) (by positivity)
    _ = _ := by
      have h : X = B*(s:ℝ)/A+(N:ℝ)*(B/A) := by dsimp [X]; push_cast; ring
      rw [h, Real.exp_add, Real.exp_nat_mul, mul_pow]
      ring

#print axioms cauchy_cutoff_leibniz_bound

end OSWQuantitativeSeed
namespace OSWActualAnalyticSeed
open Set Filter MeasureTheory LineDeriv
open scoped Topology ContDiff SchwartzMap BigOperators RealInnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWCellCutoff OSWGridEstimate OSWQuantitativeSeed

/-- An actual moment envelope at cutoff order q+2s+2d, stable under
using a different quantitative cutoff for every q. -/
theorem cauchy_cell_moment_pointwise {d : ℕ} (T : 𝓢(Eucl d,ℂ) →L[ℂ] ℂ)
    (q s : ℕ) (R A M : ℝ) (hR : 1 ≤ R) (hA : 0 < A) (hM : 0 ≤ M)
    (a : 𝓢(Eucl d,ℂ)) (K : Set (Eucl d))
    (hS : tsupport (a : Eucl d → ℂ) ⊆ K)
    (hRad : ∀ x ∈ tsupport (a : Eucl d → ℂ), ‖x‖ ≤ R)
    (hD : ∀ k ≤ q+s+2*d+s, ∀ x,
      ‖iteratedFDeriv ℝ k (a : Eucl d → ℂ) x‖ ≤
        (10*((d:ℝ)+1)*((q:ℝ)+s+2*d+s+1))^k)
    (hT : ∀ (i : Fin d) (g : 𝓢(Eucl d,ℂ)) (r : ℕ) (U : ℝ),
      tsupport (g : Eucl d → ℂ) ⊆ K →
      0 ≤ U → (∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l g ≤ U) →
      ‖T (((fun f : 𝓢(Eucl d,ℂ) => ∂_{EuclideanSpace.single i (1:ℝ)} f)^[r]) g)‖ ≤
        M*A^r*(r.factorial : ℝ)*U)
    (hT₀ : ∀ (g : 𝓢(Eucl d,ℂ)) (U : ℝ), tsupport (g : Eucl d → ℂ) ⊆ K →
      0 ≤ U → (∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l g ≤ U) → ‖T g‖ ≤ M*U)
    (j : KVec d) :
    let b := 10*((d:ℝ)+1)
    let aπ := 1+2*Real.pi
    let J := max 1 (((d:ℝ)+2)/(2*Real.pi))
    let L := J * max 1 (A*Real.exp (b/A))
    let t := s+2*d
    let C := M * (R*(2*b)*aπ)^s * Real.exp (b*((s:ℝ)+1)/A)
    ‖T (maskedPhase a (latticePoint j))‖ * (aπ*(1+‖latticePoint j‖))^q ≤
      (C * (((t:ℝ)+s+1)^(s+t)*L^t)) * (aπ*((2:ℝ)^(s+t)*L))^q * (q.factorial : ℝ) *
        ∏ i, intWeight (j i) := by
  intro b aπ J L t C
  let N := q+t
  let B := b*(((N+s+1 : ℕ):ℝ))
  let w := latticePoint j
  let W := 1+‖w‖
  let z := ‖T (maskedPhase a w)‖
  have hz : 0 ≤ z := norm_nonneg _
  have hb : 1 ≤ b := by dsimp [b]; nlinarith [show (0:ℝ) ≤ d from by positivity]
  have haπ : 1 ≤ aπ := by dsimp [aπ]; linarith [Real.pi_pos]
  have hJ : 1 ≤ J := le_max_left _ _
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hJ (le_max_left _ _)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hb (by push_cast; linarith [show (0:ℝ) ≤ N from by positivity, show (0:ℝ) ≤ s from by positivity])
  have hW : 1 ≤ W := by dsimp [W]; linarith [norm_nonneg w]
  have hW' : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hDN : ∀ k ≤ N+s, ∀ x, ‖iteratedFDeriv ℝ k (a : Eucl d → ℂ) x‖ ≤ B^k := by
    intro k hk x
    have hk' : k ≤ q+s+2*d+s := by dsimp only [N,t] at hk; omega
    convert hD k hk' x using 1
    dsimp only [B,N,t,b]; push_cast; ring
  let H := C * ((N:ℝ)+s+1)^s * (N.factorial:ℝ) * L^N
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hZ : z*W^N ≤ H*W^s := by
    by_cases hj : j = 0
    · have hw : w = 0 := by subst j; ext i; simp [w,latticePoint,realPoint]
      have hU : ‖T (maskedPhase a w)‖ ≤ M*(R*(2*B)*aπ)^s := by
        apply hT₀ _ _ ((comp_mask_tsupport _ _).trans hS) (by positivity)
        intro k hk l hl
        have hh := masked_direction_seminorm a R B (by positivity) hB hRad hDN w 0
          (by simp) 0 k l (by omega)
        rw [hw] at hh ⊢
        simp only [Function.iterate_zero,id_eq,norm_zero,add_zero,mul_one,pow_zero] at hh
        refine hh.trans ?_
        change aπ^l * (R^k * (2*B)^l) ≤ _
        calc
          _ ≤ aπ^s * (R^s*(2*B)^s) :=
            mul_le_mul (pow_le_pow_right₀ haπ hl)
              (mul_le_mul (pow_le_pow_right₀ hR hk) (pow_le_pow_right₀ (by linarith) hl)
                (by positivity) (by positivity)) (by positivity) (by positivity)
          _ = _ := by simp only [mul_pow]; ring
      have hW0 : W = 1 := by simp [W,hw]
      rw [hW0,one_pow,one_pow,mul_one,mul_one]
      refine hU.trans ?_
      have hH' : H = M*(R*(2*B)*aπ)^s *
          (Real.exp (b*((s:ℝ)+1)/A)*(N.factorial:ℝ)*L^N) := by
        dsimp only [H,C,B]
        push_cast
        simp only [mul_pow]
        ring
      rw [hH']
      apply le_mul_of_one_le_right (by positivity)
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
          (by exact_mod_cast (Nat.factorial_pos N))) (one_le_pow₀ hL)
    · obtain ⟨i,hi⟩ := exists_dominant_lattice_coordinate j hj
      let v : Eucl d := EuclideanSpace.single i 1
      let Z := 2*Real.pi*|inner ℝ w v|
      have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
      have hv : ‖v‖ ≤ 1 := by simp [v,EuclideanSpace.single,PiLp.norm_single]
      have hWZ : W ≤ J*Z := hi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hZ0)
      have hmode := localized_character_power T K a w v hv s R B A M hR hB hS hRad hDN (hT i)
      have hle := cauchy_cutoff_leibniz_bound hA (show 0 ≤ b by positivity) N (s+1)
      have hmode' : Z^N*z ≤ (M*(R*(2*B)*(aπ*W))^s) *
          ((N.factorial:ℝ)*Real.exp (b*((s:ℝ)+1)/A)*(A*Real.exp (b/A))^N) := by
        apply hmode.trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [B, Nat.add_assoc,Nat.cast_succ] using hle
      calc
        _ ≤ z*(J*Z)^N := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW'.le hWZ N) hz
        _ = J^N*(Z^N*z) := by rw [mul_pow]; ring
        _ ≤ J^N*((M*(R*(2*B)*(aπ*W))^s) *
            ((N.factorial:ℝ)*Real.exp (b*((s:ℝ)+1)/A)*(max 1 (A*Real.exp (b/A)))^N)) := by
          apply mul_le_mul_of_nonneg_left (hmode'.trans _) (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by positivity)
        _ = _ := by
          dsimp only [H,C,B,L]
          push_cast
          simp only [mul_pow]
          ring
  have hE : z*W^q ≤ H * (W⁻¹)^(2*d) := by
    have hp : 0 < W^(s+2*d) := pow_pos hW' _
    have hN : N = q+(s+2*d) := rfl
    rw [hN, pow_add] at hZ
    have hd : z*W^q ≤ (H*W^s)/(W^(s+2*d)) := by
      apply (le_div_iff₀ hp).2
      rwa [mul_assoc]
    refine hd.trans_eq ?_
    rw [pow_add,inv_pow]
    field_simp [hW'.ne']
  have hGW : (W⁻¹)^(2*d) ≤ ∏ i, intWeight (j i) :=
    inverse_norm_power_le_grid_weight j
  have hX := shifted_factorial_envelope q t s L (by positivity)
  calc
    _ = aπ^q*(z*W^q) := by rw [mul_pow]; ring
    _ ≤ aπ^q*(H * (∏ i, intWeight (j i))) :=
      mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hGW hH)) (by positivity)
    _ ≤ _ := by
      have he : H ≤ C * ((q.factorial : ℝ)*(((t:ℝ)+s+1)^(s+t)*L^t)*((2:ℝ)^(s+t)*L)^q) := by
        apply le_trans _ (mul_le_mul_of_nonneg_left hX hC)
        dsimp only [H,N]
        push_cast
        apply le_of_eq
        ring
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he
        (by apply Finset.prod_nonneg; intro i hi; unfold intWeight; positivity))
        (show 0 ≤ aπ^q from by positivity)).trans_eq
      rw [mul_pow]
      ring

#print axioms cauchy_cell_moment_pointwise

end OSWActualAnalyticSeed

namespace OSWActualAnalyticSeed
open scoped BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
theorem intWeight_summable : Summable intWeight := by
  have h := (Real.summable_one_div_int_add_rpow (1/2) 2).mpr (by norm_num)
  refine h.of_nonneg_of_le (fun n => by unfold intWeight; positivity) fun n => ?_
  rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast]
  have hp : 0 < |(n:ℝ)+1/2| := by
    apply abs_pos.mpr
    intro hzero
    have hi : (2*n : ℤ) = -1 := by exact_mod_cast (show 2*(n:ℝ) = -1 by linarith)
    omega
  rw [intWeight, ← one_div]
  refine one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_left₀ (abs_nonneg _) ?_ _)
  linarith [abs_add_le (n:ℝ) (1/2:ℝ), show |(1/2:ℝ)|=1/2 by norm_num]

private theorem gridWeight_summable (d : ℕ) :
    Summable (fun n : KVec d => ∏ i, intWeight (n i)) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℤ)
    let w : KVec d → ℝ := fun n => ∏ i, intWeight (n i)
    apply e.summable_iff.mp
    have he : (fun p : ℤ × KVec d => ∏ i, intWeight (e p i)) =
        (fun p => intWeight p.1 * w p.2) := by
      funext p
      rw [Fin.prod_univ_succ]
      rfl
    change Summable (fun p : ℤ × KVec d => ∏ i, intWeight (e p i))
    rw [he]
    have hnn (p : ℤ × KVec d) : 0 ≤ intWeight p.1 * w p.2 := by
      dsimp only [w, intWeight]
      positivity
    refine (summable_prod_of_nonneg hnn).mpr ⟨fun x => ih.mul_left (intWeight x), ?_⟩
    have hh (x : ℤ) : (∑' y : KVec d, intWeight x * w y) = intWeight x * ∑' y : KVec d, w y :=
      tsum_mul_left
    simp_rw [hh]
    exact intWeight_summable.mul_right _


end OSWActualAnalyticSeed
namespace OSWActualAnalyticSeed
open Set Filter MeasureTheory LineDeriv
open scoped Topology ContDiff SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWCellCutoff

/-- Local analytic regularity of an actual tempered distribution from
the uniform pure-direction Cauchy estimate on compactly supported tests
in a fixed cell. -/
theorem analytic_cell_from_directional_bounds {d : ℕ} (T : 𝓢(Eucl d,ℂ) →L[ℂ] ℂ)
    (s : ℕ) (A M : ℝ) (hA : 0 < A) (hM : 0 ≤ M)
    (hT : ∀ (i : Fin d) (g : 𝓢(Eucl d,ℂ)) (r : ℕ) (U : ℝ),
      tsupport (g : Eucl d → ℂ) ⊆ outerCube d →
      0 ≤ U → (∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l g ≤ U) →
      ‖T (((fun f : 𝓢(Eucl d,ℂ) => ∂_{EuclideanSpace.single i (1:ℝ)} f)^[r]) g)‖ ≤
        M*A^r*(r.factorial : ℝ)*U)
    (hT₀ : ∀ (g : 𝓢(Eucl d,ℂ)) (U : ℝ), tsupport (g : Eucl d → ℂ) ⊆ outerCube d →
      0 ≤ U → (∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l g ≤ U) → ‖T g‖ ≤ M*U) :
    ∃ g : Eucl d → ℂ, Continuous g ∧ AnalyticOnNhd ℝ g (innerCube d) ∧
      ∀ f : 𝓢(Eucl d,ℂ), tsupport (f : Eucl d → ℂ) ⊆ innerCube d →
        T f = ∫ x, g x*f x := by
  classical
  obtain ⟨r,hr⟩ := (outerCube_compact d).isBounded.subset_closedBall (0:Eucl d)
  let R := max 1 r
  have hR : 1 ≤ R := le_max_left _ _
  let b := 10*((d:ℝ)+1)
  let aπ := 1+2*Real.pi
  let J := max 1 (((d:ℝ)+2)/(2*Real.pi))
  let L := J * max 1 (A*Real.exp (b/A))
  let t := s+2*d
  let C := M * (R*(2*b)*aπ)^s * Real.exp (b*((s:ℝ)+1)/A)
  let C' := C * (((t:ℝ)+s+1)^(s+t)*L^t)
  let A' := aπ*((2:ℝ)^(s+t)*L)
  let Z := ∑' j : KVec d, ∏ i, intWeight (j i)
  have haπ : 1 ≤ aπ := by dsimp only [aπ]; linarith [Real.pi_pos]
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hA' : 0 < A' := by dsimp only [A']; positivity
  have hC' : 0 ≤ C' := by dsimp only [C',C]; positivity
  have hZ : 0 ≤ Z := tsum_nonneg fun j => by
    apply Finset.prod_nonneg
    intro i _
    unfold intWeight
    positivity
  have hMom (q : ℕ) : ∃ a : 𝓢(Eucl d,ℂ), tsupport (a : Eucl d → ℂ) ⊆ outerCube d ∧
      EqOn (a : Eucl d → ℂ) (fun _ => 1) (innerCube d) ∧
      (∀ k ≤ q, Summable (fun j : KVec d =>
        ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^k)) ∧
      (∑' j : KVec d, ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^q) ≤
        (C'*Z)*A'^q*(q.factorial : ℝ) := by
    let N := q+s+2*d+s
    obtain ⟨a,haS,haP,haD⟩ := exists_cell_cutoff d N
    have hD (k : ℕ) (hk : k ≤ N) (x : Eucl d) :
        ‖iteratedFDeriv ℝ k (a : Eucl d → ℂ) x‖ ≤
          (10*((d:ℝ)+1)*((q:ℝ)+s+2*d+s+1))^k := by
      apply (haD k hk x).trans
      apply pow_le_pow_left₀ (by positivity)
      dsimp only [N]
      push_cast
      gcongr
      linarith
    have hB (j : KVec d) :
        ‖T (maskedPhase a (latticePoint j))‖ * (aπ*(1+‖latticePoint j‖))^q ≤
          C' * A'^q * (q.factorial : ℝ) * ∏ i, intWeight (j i) :=
      cauchy_cell_moment_pointwise T q s R A M hR hA hM a (outerCube d) haS
        (fun x hx => (by
          have he := hr (haS hx)
          simp only [Metric.mem_closedBall,dist_zero_right] at he
          exact he.trans (le_max_right _ _))) hD hT hT₀ j
    let f := fun j : KVec d => C' * A'^q * (q.factorial : ℝ) * ∏ i, intWeight (j i)
    have hf : Summable f := (gridWeight_summable d).mul_left _
    have hq (k : ℕ) (hk : k ≤ q) (j : KVec d) :
        ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^k ≤ f j := by
      refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hB j)
      have h₁ : 2*Real.pi*‖latticePoint j‖ ≤ aπ*(1+‖latticePoint j‖) := by
        dsimp only [aπ]
        nlinarith [Real.pi_pos,norm_nonneg (latticePoint j)]
      refine (pow_le_pow_left₀ (by positivity) h₁ k).trans ?_
      exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le haπ
        (by linarith [norm_nonneg (latticePoint j)])) hk
    have hsum (k : ℕ) (hk : k ≤ q) :
        Summable (fun j : KVec d => ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^k) :=
      hf.of_nonneg_of_le (fun _ => by positivity) (hq k hk)
    refine ⟨a,haS,haP,hsum,?_⟩
    apply ((hsum q le_rfl).tsum_le_tsum (hq q le_rfl) hf).trans_eq
    dsimp only [f]
    rw [tsum_mul_left]
    change (C'*A'^q*(q.factorial:ℝ))*Z = _
    ring
  obtain ⟨g,hg,ha,_,hRepr⟩ := analytic_seed_of_moment_bounds T
    (show 0 ≤ C'*Z by positivity) hA' hMom
  exact ⟨g,hg,ha,hRepr⟩

#print axioms analytic_cell_from_directional_bounds
end OSWActualAnalyticSeed
open Filter Set LineDeriv
open scoped SchwartzMap ContDiff Topology BigOperators

namespace OSWTestedDirectionTranslation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional derivatives in the actual Schwartz space commute by the
real C² Schwarz lemma, not by assuming analytic test functions. -/
theorem schwartz_directional_comm (v w : E) (f : 𝓢(E,ℂ)) :
    ∂_{v} (∂_{w} f) = ∂_{w} (∂_{v} f) := by
  ext x
  have he (u : E) : ((∂_{u} f : 𝓢(E,ℂ)) : E → ℂ) = fun y => fderiv ℝ (f : E → ℂ) y u :=
    funext fun y => SchwartzMap.lineDerivOp_apply_eq_fderiv u f y
  have hs := f.smooth'.fderiv_right (m := (1:ℕ∞ω)) (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (f : E → ℂ)) x :=
    (hs.differentiable (by norm_num)).differentiableAt
  have hcalc (u : E) :
      fderiv ℝ (fun y => fderiv ℝ (f : E → ℂ) y u) x =
        (fderiv ℝ (fderiv ℝ (f : E → ℂ)) x).flip u := by
    rw [fderiv_clm_apply hd (differentiableAt_const u), (hasFDerivAt_const u x).fderiv,
      ContinuousLinearMap.comp_zero,
      zero_add]
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    he, he, hcalc, hcalc]
  exact second_derivative_symmetric f.hasFDerivAt hd.hasFDerivAt v w

theorem schwartz_directional_comm_iterated {n : ℕ} (v : E) (m : Fin n → E) (f : 𝓢(E,ℂ)) :
    ∂^{m} (∂_{v} f) = ∂_{v} (∂^{m} f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left, iteratedLineDerivOp_succ_left, ih,
      schwartz_directional_comm (m 0) v]

/-- Differentiating the test in a fixed direction and differentiating its
whole j-th jet along that direction are the same, including when the
multilinear arguments are arbitrary. -/
theorem jet_directional_eq {n : ℕ} (m : Fin n → E) (v x : E) (f : 𝓢(E,ℂ)) :
    iteratedFDeriv ℝ n ((∂_{v} f : 𝓢(E,ℂ)) : E → ℂ) x m =
      fderiv ℝ (fun y => iteratedFDeriv ℝ n (f : E → ℂ) y m) x v := by
  rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, schwartz_directional_comm_iterated,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [show ((∂^{m} f : 𝓢(E,ℂ)) : E → ℂ) = fun y => iteratedFDeriv ℝ n (f : E → ℂ) y m from
    funext fun y => SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]

private theorem testedJetTranslation_hasDerivAt (f : 𝓢(E,ℂ)) (j : ℕ) (v x : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => iteratedFDeriv ℝ j (f : E → ℂ) (x-u•v))
      (-(iteratedFDeriv ℝ j ((∂_{v} f : 𝓢(E,ℂ)) : E → ℂ) (x-t•v))) t := by
  let U := iteratedFDeriv ℝ j (f : E → ℂ)
  have hj : ContDiff ℝ ((j+1 : ℕ):ℕ∞ω) (f : E → ℂ) := f.smooth'.of_le (by simp)
  have hU : Differentiable ℝ U := hj.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self _)
  have harg : HasDerivAt (fun u : ℝ => x-u•v) (-v) t := by
    change HasDerivAt ((fun _ : ℝ => x) - (fun u => u•v)) (-v) t
    simpa only [id_eq, one_smul, zero_sub] using
      (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const v)
  have h := (hU (x-t•v)).hasFDerivAt.comp_hasDerivAt t harg
  have he : fderiv ℝ U (x-t•v) v =
      iteratedFDeriv ℝ j ((∂_{v} f : 𝓢(E,ℂ)) : E → ℂ) (x-t•v) := by
    ext m
    rw [jet_directional_eq, fderiv_continuousMultilinear_apply_const_apply (hU _)]
  change HasDerivAt (U ∘ (fun u : ℝ => x-u•v))
    (-(iteratedFDeriv ℝ j ((∂_{v} f : 𝓢(E,ℂ)) : E → ℂ) (x-t•v))) t
  rwa [map_neg, he] at h

/-- Quadratic remainder of the actual Schwartz translation curve in each
seminorm. Hence composing with any fixed tempered functional commutes
with the directional derivative. -/
theorem translation_seminorm_quadratic_remainder (f : 𝓢(E,ℂ)) (k j : ℕ)
    (v : E) (t : ℝ) (ht : ‖t‖ * ‖v‖ ≤ 1) :
    let g : 𝓢(E,ℂ) := ∂_{v} f
    let B := 2^k * (SchwartzMap.seminorm ℂ 0 (j+1) g + SchwartzMap.seminorm ℂ k (j+1) g)
    SchwartzMap.seminorm ℂ k j (f.compSubConstCLM ℂ (t•v) - f + t•g) ≤ B*‖v‖*‖t‖^2 := by
  intro g B
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  let w := ‖x‖^k
  let U := iteratedFDeriv ℝ j (f : E → ℂ)
  let V := iteratedFDeriv ℝ j (g : E → ℂ)
  let R := w • ((fun u : ℝ => U (x-u•v)-U x) + fun u : ℝ => u•V x)
  have hR (u : ℝ) : HasDerivAt R (w • (V x - V (x-u•v))) u := by
    have hp := testedJetTranslation_hasDerivAt f j v x u
    have he := ((hp.sub_const (U x)).add ((hasDerivAt_id u).smul_const (V x))).const_smul w
    simpa only [R,U,V,g,one_smul,id_eq,neg_add_eq_sub] using he
  let I : Set ℝ := Metric.closedBall 0 ‖t‖
  have hbound (u : ℝ) (hu : u ∈ I) :
      ‖w • (V x - V (x-u•v))‖ ≤ B*‖v‖*‖t‖ := by
    have hu' : ‖u‖ ≤ ‖t‖ := by simpa only [I,Metric.mem_closedBall,dist_zero_right] using hu
    have hnorm : ‖u•v‖ ≤ 1 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right hu' (norm_nonneg _)).trans ht
    rw [norm_smul, Real.norm_of_nonneg (by dsimp [w]; positivity), norm_sub_rev]
    have hh := (SchwartzMap.le_seminorm ℂ k j (g.compSubConstCLM ℂ (u•v) - g) x).trans
      (TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.translation_seminorm_at_zero g k j (u•v) hnorm)
    have hG : ((g.compSubConstCLM ℂ (u•v)-g : 𝓢(E,ℂ)) : E → ℂ) =
        (fun y => g (y-u•v))-(g : E→ℂ) := rfl
    have hSmooth : ContDiff ℝ j (g : E → ℂ) := g.smooth'.of_le (by simp)
    rw [hG, iteratedFDeriv_sub (f := fun y => g (y-u•v)) (g := (g : E → ℂ))
      (hSmooth.comp (contDiff_id.sub contDiff_const)) hSmooth, Pi.sub_apply,
      iteratedFDeriv_comp_sub, norm_smul] at hh
    change w * ‖V (x-u•v)-V x‖ ≤ B*(‖u‖*‖v‖) at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hu' (norm_nonneg v)) hB).trans_eq (by ring))
  have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hR u).hasDerivWithinAt) hbound (convex_closedBall (0:ℝ) ‖t‖)
    (Metric.mem_closedBall_self (norm_nonneg t))
    (show t ∈ I by simp [I,Metric.mem_closedBall,dist_zero_right])
  have h0 : R 0 = 0 := by simp [R,Pi.smul_apply,Pi.add_apply]
  rw [h0, sub_zero, sub_zero, mul_assoc, ← pow_two] at hMV
  have hF : ((f.compSubConstCLM ℂ (t•v) - f + t•g : 𝓢(E,ℂ)) : E → ℂ) =
    ((fun y => f (y-t•v)) - (f : E→ℂ)) + t • (g : E→ℂ) := rfl
  have hf : ContDiff ℝ j (f : E → ℂ) := f.smooth'.of_le (by simp)
  have hg : ContDiff ℝ j (g : E → ℂ) := g.smooth'.of_le (by simp)
  have hft : ContDiff ℝ j (fun y => f (y-t•v)) := hf.comp (contDiff_id.sub contDiff_const)
  rw [hF, iteratedFDeriv_add (f := (fun y => f (y-t•v)) - (f : E→ℂ))
    (g := t • (g : E→ℂ)) (hft.sub hf) (hg.const_smul t),
    iteratedFDeriv_sub (f := fun y => f (y-t•v)) (g := (f : E→ℂ)) hft hf,
    Pi.add_apply, Pi.sub_apply,
    iteratedFDeriv_const_smul_apply (f := (g : E→ℂ)) (a := t) (x := x) hg.contDiffAt,
    iteratedFDeriv_comp_sub]
  simpa only [R, U, V, Pi.smul_apply, Pi.add_apply, norm_smul, Real.norm_of_nonneg (show 0 ≤ w by dsimp [w]; positivity)] using hMV

/-- Translating a Schwartz test differentiates under any genuine tempered
functional. The proof uses the scalar slope, not a nonexistent Schwartz
space norm or a choice of product tests. -/
theorem tested_translation_hasDerivAt_zero
    (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (f : 𝓢(E,ℂ)) (v : E) :
    HasDerivAt (fun t : ℝ => T (f.compSubConstCLM ℂ (t•v))) (-(T (∂_{v} f))) 0 := by
  let g : 𝓢(E,ℂ) := ∂_{v} f
  let Q (t : ℝ) := t⁻¹ • (f.compSubConstCLM ℂ (t•v)-f+t•g)
  have hQ : Tendsto Q (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ 0).2
    rintro ⟨k,j⟩ ε hε
    let B := 2^k * (SchwartzMap.seminorm ℂ 0 (j+1) g + SchwartzMap.seminorm ℂ k (j+1) g)
    have hn0 : Tendsto (fun t : ℝ => ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    have ht0 : Tendsto (fun t : ℝ => ‖t‖ * ‖v‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_mul] using hn0.mul tendsto_const_nhds
    have ht1 : Tendsto (fun t : ℝ => (B*‖v‖)*‖t‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hn0
    filter_upwards [ht0.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1)),
      ht1.eventually (Iio_mem_nhds hε), self_mem_nhdsWithin] with t ht hs hnt
    have ht' : t ≠ 0 := hnt
    change SchwartzMap.seminorm ℂ k j (Q t - 0) < ε
    rw [sub_zero, show Q t = ((t⁻¹:ℝ):ℂ) • (f.compSubConstCLM ℂ (t•v)-f+t•g) from rfl,
      map_smul_eq_mul, Complex.norm_real, norm_inv]
    have hbound := translation_seminorm_quadratic_remainder f k j v t ht.le
    change SchwartzMap.seminorm ℂ k j (f.compSubConstCLM ℂ (t•v)-f+t•g) ≤
      B*‖v‖*‖t‖^2 at hbound
    refine ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_).trans_lt hs
    have hn : ‖t‖ ≠ 0 := by simpa using ht'
    field_simp
  let Tℝ := T.restrictScalars ℝ
  have hT : Tendsto (fun t : ℝ => Tℝ (Q t)-T g) (𝓝[≠] 0) (𝓝 (-(T g))) := by
    simpa only [map_zero, zero_sub, Function.comp_apply] using ((Tℝ.continuous.tendsto 0).comp hQ).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => T g) (𝓝[≠] 0) (𝓝 (T g)))
  apply hasDerivAt_iff_tendsto_slope_zero.2
  apply hT.congr'
  filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with t ht
  have ht' : t ≠ 0 := ht
  have he : Tℝ (Q t)-T g = t⁻¹ • (T (f.compSubConstCLM ℂ (t•v))-T f) := by
    change Tℝ (t⁻¹ • (f.compSubConstCLM ℂ (t•v)-f+t•g))-Tℝ g = _
    rw [smul_add, smul_smul, inv_mul_cancel₀ ht', one_smul, map_add, add_sub_cancel_right,
      map_smul, map_sub]
    rfl
  simpa only [zero_add, zero_smul, SchwartzMap.compSubConstCLM_zero,
    ContinuousLinearMap.id_apply] using he

/-- At every real shift, the physical translated test derivative is
the corresponding translated Schwartz derivative. -/
theorem tested_translation_hasDerivAt (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (f : 𝓢(E,ℂ))
    (v : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => T (f.compSubConstCLM ℂ (r•v)))
      (-(T ((∂_{v} f : 𝓢(E,ℂ)).compSubConstCLM ℂ (t•v)))) t := by
  let Tt := T.comp (SchwartzMap.compSubConstCLM ℂ (t•v))
  have h := (tested_translation_hasDerivAt_zero Tt f v).tendsto_slope_zero
  apply hasDerivAt_iff_tendsto_slope_zero.2
  change Tendsto _ _ (𝓝 (-(Tt (∂_{v} f))))
  convert h using 1
  funext u
  simp only [Tt, ContinuousLinearMap.comp_apply, zero_add, zero_smul,
    SchwartzMap.compSubConstCLM_zero, ContinuousLinearMap.id_apply,
    SchwartzMap.compSubConstCLM_comp, ← add_smul, add_comm t u]

/-- Exact identification in every order of real Cauchy derivatives with
tested directional powers of the original Schwartz data. -/
theorem tested_translation_iteratedDeriv (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (f : 𝓢(E,ℂ))
    (v : E) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun r : ℝ => T (f.compSubConstCLM ℂ (r•v))) t =
      (-1:ℂ)^n * T (((fun g : 𝓢(E,ℂ) => ∂_{v} g)^[n] f).compSubConstCLM ℂ (t•v)) := by
  let D : 𝓢(E,ℂ) → 𝓢(E,ℂ) := fun g => ∂_{v} g
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have h : iteratedDeriv n (fun r : ℝ => T (f.compSubConstCLM ℂ (r•v))) =
        fun t => (-1:ℂ)^n * T ((D^[n] f).compSubConstCLM ℂ (t•v)) := funext ih
    rw [iteratedDeriv_succ, h]
    have ht' := (tested_translation_hasDerivAt T (D^[n] f) v t).const_smul ((-1:ℂ)^n)
    change deriv (((-1:ℂ)^n) • fun t => T ((D^[n] f).compSubConstCLM ℂ (t•v))) t =
      (-1:ℂ)^(n+1) * T ((D^[n+1] f).compSubConstCLM ℂ (t•v))
    rw [ht'.deriv, Function.iterate_succ_apply', pow_succ]
    simp only [smul_eq_mul, D]
    ring

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

/-- Complex derivatives of a true central-gap continuation agree with the
signed original tested directional derivatives on the positive real axis. -/
theorem complex_cut_derivative_eq_tested
    (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (f : 𝓢(E,ℂ)) (v : E) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H openHalf)
    (hReal : ∀ t : ℝ, 0 < t → H t = T (f.compSubConstCLM ℂ (t•v))) (n : ℕ) :
    ∀ t : ℝ, 0 < t →
      iteratedDeriv n H (t:ℂ) =
        (-1:ℂ)^n * T (((fun g : 𝓢(E,ℂ) => ∂_{v} g)^[n] f).compSubConstCLM ℂ (t•v)) := by
  let D : 𝓢(E,ℂ) → 𝓢(E,ℂ) := fun g => ∂_{v} g
  have hA (k : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv k H) openHalf := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using
        hH.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
    | succ k hk =>
      rw [iteratedDeriv_succ]
      exact hk.deriv
  induction n with
  | zero => intro t ht; simpa using hReal t ht
  | succ n ih =>
    intro t ht
    have htC : (t:ℂ) ∈ openHalf := by simpa [openHalf] using ht
    have hd : DifferentiableAt ℂ (iteratedDeriv n H) (t:ℂ) :=
      (hA n (t:ℂ) htC).differentiableAt
    have hL := hd.hasDerivAt.comp_ofReal
    have hE : (fun y : ℝ => iteratedDeriv n H (y:ℂ)) =ᶠ[𝓝 t]
        (((-1:ℂ)^n) • fun y => T ((D^[n] f).compSubConstCLM ℂ (y•v))) := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact ih y hy
    have hR := (tested_translation_hasDerivAt T (D^[n] f) v t).const_smul ((-1:ℂ)^n)
    rw [iteratedDeriv_succ, ← hL.deriv, hE.deriv_eq, hR.deriv,
      Function.iterate_succ_apply', pow_succ]
    simp only [smul_eq_mul, D]
    ring

theorem complex_cut_derivative_bounds_tested
    (T : 𝓢(E,ℂ) →L[ℂ] ℂ) (f : 𝓢(E,ℂ)) (v : E) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H openHalf)
    (hReal : ∀ t : ℝ, 0 < t → H t = T (f.compSubConstCLM ℂ (t•v)))
    {M t r : ℝ} (hM : ∀ z ∈ closedHalf, ‖H z‖ ≤ M) (hr : 0 < r) (hrt : r < t)
    (n : ℕ) :
    ‖T (((fun g : 𝓢(E,ℂ) => ∂_{v} g)^[n] f).compSubConstCLM ℂ (t•v))‖ ≤
      n.factorial*M/r^n := by
  have hb := cauchy_derivative_real_cut_center hH hr hrt hM n
  rwa [complex_cut_derivative_eq_tested T f v hH hReal n t (hr.trans hrt),
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hb

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open scoped NNReal

private theorem physical_shift_eq_smul (m n : ℕ) (t : ℝ) :
    shiftSecondBlock m n t = t • shiftSecondBlock m n 1 := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [shiftSecondBlock, Fin.append_left]
  · intro j
    simp only [shiftSecondBlock, Fin.append_right, Pi.smul_apply]
    ext k
    by_cases hk : k = 0
    · subst k
      simp [timeVector, EuclideanSpace.single]
    · simp [timeVector, EuclideanSpace.single, hk]

/-- Cauchy's actual cut estimate controls tested powers of the original
physical right-block derivative, with one finite Schwartz cost for all
tests in the chart, and no assumption of product structure. -/
theorem physical_cut_tested_directional_bound {F : Family PUnit} (h : ReflectedOSTimeData F)
    {m n : ℕ} (K : Set (Tuples (m+n))) (hK : IsCompact K)
    (hKU : ∀ x ∈ K, PositiveTimeChamber (cutL x) ∧ PositiveTimeChamber (cutR x)) :
    ∃ (p : ℕ) (C : ℝ), 0 ≤ C ∧
      ∃ A : Test (m+n) →L[ℂ] 𝓢(Eucl ((m+n)*4),ℂ),
        ∀ (φ : Test (m+n)), tsupport (φ : Tuples (m+n) → ℂ) ⊆ K →
        ∀ (t r : ℝ), 0 < r → r < t → ∀ j : ℕ,
          ‖F (m+n) (fun _ => PUnit.unit)
              (((fun g : Test (m+n) => ∂_{shiftSecondBlock m n 1} g)^[j] φ).compSubConstCLM ℂ
                (shiftSecondBlock m n t))‖ ≤
            j.factorial*(C*weightedTorusCost (A φ) p)/r^j := by
  obtain ⟨p,C,hC,A,J,hHol,_,hReal,hBound⟩ := continuous_linear_analytic_cut h K hK hKU
  refine ⟨p,C,hC,A,fun φ hφ t r hr hrt j => ?_⟩
  let ψ : cutTests (m := m) (n := n) K hK.isClosed := ⟨φ,hφ⟩
  let H := fun z => J z ψ
  let L := F (m+n) (fun _ => PUnit.unit)
  let v := shiftSecondBlock m n 1
  have hL (s : ℝ) (hs : 0 < s) : H s = L (φ.compSubConstCLM ℂ (s•v)) := by
    let s' : ℝ≥0 := ⟨s,hs.le⟩
    change J (realComplex s') ψ = _
    rw [hReal, jointAdvance]
    change L (φ.compSubConstCLM ℂ (shiftSecondBlock m n s)) = _
    rw [physical_shift_eq_smul]
  rw [physical_shift_eq_smul]
  exact complex_cut_derivative_bounds_tested L φ v (hHol ψ) hL
    (fun z hz => hBound z hz ψ) hr hrt j

/-- The global translation directions of an absolute-coordinate ordering
patch have zero tested derivatives. Thus the local analytic seed can work in
absolute slots, without first integrating out a pinned Euclidean anchor. -/
theorem corrected_tested_global_direction_zero {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (φ : Test n) (hp : CollisionFlat φ)
    (w : Fin n → PUnit) (v : Euclidean4) {j : ℕ} (hj : 0 < j) :
    F n w ((fun g : Test n => ∂_{fun _ : Fin n => v} g)^[j] φ) = 0 := by
  let u : Fin n → Euclidean4 := fun _ => v
  let L := F n w
  have he : (fun t : ℝ => L (φ.compSubConstCLM ℂ (t•u))) = fun _ => L φ := by
    funext t
    have hφ : φ.compSubConstCLM ℂ (t•u) = translationTest n (-t•v) φ := by
      ext x
      rw [SchwartzMap.compSubConstCLM_apply, translationTest_apply]
      congr 1
      funext i
      change x i - t•v = x i + (-t)•v
      rw [neg_smul, sub_eq_add_neg]
    rw [hφ]
    exact (h.translations n w φ hp (-t•v)).symm
  have hj' := tested_translation_iteratedDeriv L φ u j 0
  have hc := congrArg (fun G : ℝ → ℂ => iteratedDeriv j G 0) he
  change iteratedDeriv j (fun t : ℝ => L (φ.compSubConstCLM ℂ (t•u))) 0 =
    iteratedDeriv j (fun _ : ℝ => L φ) 0 at hc
  rw [iteratedDeriv_const, ite_eq_right hj.ne'] at hc
  have hz := hc.symm.trans hj'
  rw [zero_smul, SchwartzMap.compSubConstCLM_zero, ContinuousLinearMap.id_apply] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (pow_ne_zero _ (by norm_num))

/-- Translation and successive suffix directions span every spacetime
slot direction. The formula is pointwise and preserves the actual gap order. -/
theorem absolute_slot_suffix_decompose {k : ℕ} {V : Type*} [AddCommGroup V]
    (x : Fin (k+1) → V) (j : Fin (k+1)) :
    x j = x 0 + ∑ i : Fin k, if i.val < j.val then x i.succ - x i.castSucc else 0 := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have h (i : Fin k) :
        (if i.val < j.succ.val then x i.succ-x i.castSucc else 0) =
        (if i.val < j.castSucc.val then x i.succ-x i.castSucc else 0) +
          (if i = j then x i.succ-x i.castSucc else 0) := by
      by_cases hj : i = j
      · subst i
        simp
      · by_cases hi : i.val < j.val
        · have hs : i.val < j.succ.val := by simp only [Fin.val_succ]; omega
          simp only [ite_eq_left hs, Fin.val_castSucc, ite_eq_left hi, ite_eq_right hj, add_zero]
        · have hne : i.val ≠ j.val := fun e => hj (Fin.ext e)
          have hs : ¬i.val < j.succ.val := by simp only [Fin.val_succ]; omega
          simp only [ite_eq_right hs, Fin.val_castSucc, ite_eq_right hi, ite_eq_right hj, add_zero]
    simp_rw [h]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← add_assoc, ← ih]
    exact (add_sub_cancel _ _).symm

#print axioms schwartz_directional_comm
#print axioms jet_directional_eq
#print axioms translation_seminorm_quadratic_remainder
#print axioms tested_translation_hasDerivAt_zero
#print axioms tested_translation_hasDerivAt
#print axioms tested_translation_iteratedDeriv
#print axioms complex_cut_derivative_eq_tested
#print axioms physical_cut_tested_directional_bound
#print axioms corrected_tested_global_direction_zero
#print axioms absolute_slot_suffix_decompose

end OSWTestedDirectionTranslation

open Set Filter
open scoped SchwartzMap ContDiff Topology

namespace OSWRotatedCut

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

/-- Rotate every physical slot by the same isometry. -/
def slotRotation (n : ℕ) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) : Tuples n ≃L[ℝ] Tuples n :=
  ContinuousLinearEquiv.piCongrRight (fun _ : Fin n => R.toContinuousLinearEquiv)

theorem slotRotation_apply {n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (x : Tuples n) (i : Fin n) :
    slotRotation n R x i = R (x i) := rfl

theorem slotRotation_symm_apply {n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (x : Tuples n) (i : Fin n) :
    (slotRotation n R).symm x i = R.symm (x i) := rfl

private theorem timeVector_zeroCoord (t : ℝ) : timeVector t 0 = t := by
  simp [timeVector, EuclideanSpace.single]

/-- Actual shifted rotated absolute tuples, with no integration of an
auxiliary Euclidean anchor. -/
def chartPoint {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (a : Euclidean4) (s : ℝ)
    (x : Tuples (m+n)) : Tuples (m+n) :=
  slotRotation (m+n) R x + ((fun _ => a) - shiftSecondBlock m n s)

private theorem chartPoint_left_time {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (a : Euclidean4) (s : ℝ) (x : Tuples (m+n)) (i : Fin m) :
    chartPoint (m := m) (n := n) R a s x (Fin.castAdd n i) 0 =
      R (x (Fin.castAdd n i)) 0 + a 0 := by
  simp [chartPoint, slotRotation_apply, shiftSecondBlock, Fin.append_left]

private theorem chartPoint_right_time {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (a : Euclidean4) (s : ℝ) (x : Tuples (m+n)) (i : Fin n) :
    chartPoint (m := m) (n := n) R a s x (Fin.natAdd m i) 0 =
      R (x (Fin.natAdd m i)) 0 + (a 0 - s) := by
  simp [chartPoint, slotRotation_apply, shiftSecondBlock, Fin.append_right]

theorem chartPoint_continuous {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (a : Euclidean4) (s : ℝ) :
    Continuous (chartPoint (m := m) (n := n) R a s) :=
  (slotRotation (m+n) R).continuous.add continuous_const

def strictChronological {n : ℕ} (x : Tuples n) : Prop :=
  StrictMono (fun i => x i 0)

theorem strictChronological_open (n : ℕ) :
    IsOpen {x : Tuples n | strictChronological x} := by
  have ct (i : Fin n) : Continuous (fun x : Tuples n => x i 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp (continuous_apply i)
  have e : {x : Tuples n | strictChronological x} =
      ⋂ i : Fin n, ⋂ j : Fin n, {x | i < j → x i 0 < x j 0} := by
    ext x
    simp only [strictChronological, mem_ofPred_eq, mem_iInter, StrictMono]
  rw [e]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  by_cases hij : i < j
  · simpa only [hij, true_implies] using isOpen_lt (ct i) (ct j)
  · simp [hij]

theorem physicalCut_open (m n : ℕ) :
    IsOpen {x : Tuples (m+n) | PositiveTimeChamber (cutL x) ∧ PositiveTimeChamber (cutR x)} := by
  have hL : Continuous (cutL (m := m) (n := n)) :=
    continuous_pi fun i => timeFlip.continuous.comp (continuous_apply (Fin.castAdd n i.rev))
  have hR : Continuous (cutR (m := m) (n := n)) :=
    continuous_pi fun i => continuous_apply (Fin.natAdd m i)
  exact ((positiveChamber_open m).preimage hL).inter ((positiveChamber_open n).preimage hR)

/-- Choose an actual rotated strict cut at every time gap, with the right
block first moved backward by one quarter of the central gap. -/
theorem physicalChart_center {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (X : Tuples ((m+1)+(n+1))) (hX : strictChronological (slotRotation _ R X)) :
    ∃ (a : Euclidean4) (t : ℝ), 0 < t ∧
      let Y := chartPoint (m := m+1) (n := n+1) R a t X
      PositiveTimeChamber (cutL Y : Tuples (m+1)) ∧
        PositiveTimeChamber (cutR Y : Tuples (n+1)) := by
  let l := (R (X (Fin.castAdd (n+1) (Fin.last m)))) 0
  let r := (R (X (Fin.natAdd (m+1) (0 : Fin (n+1))))) 0
  have hlr : l < r := hX (show (Fin.castAdd (n+1) (Fin.last m)) <
    Fin.natAdd (m+1) (0 : Fin (n+1)) by simp [Fin.lt_def])
  let a := timeVector (-(l+r)/2)
  let s := (r-l)/4
  refine ⟨a,s,by dsimp [s]; linarith, ?_⟩
  let Y := chartPoint (m := m+1) (n := n+1) R a s X
  have hL (i : Fin (m+1)) : Y (Fin.castAdd (n+1) i) 0 =
      R (X (Fin.castAdd (n+1) i)) 0 + (-(l+r)/2) := by
    rw [chartPoint_left_time]
    dsimp [a]
    rw [timeVector_zeroCoord]
  have hR (i : Fin (n+1)) : Y (Fin.natAdd (m+1) i) 0 =
      R (X (Fin.natAdd (m+1) i)) 0 + ((-(l+r)/2) - s) := by
    rw [chartPoint_right_time]
    dsimp [a]
    rw [timeVector_zeroCoord]
  constructor
  · constructor
    · intro i
      change 0 < timeFlip (Y (Fin.castAdd (n+1) i.rev)) 0
      simp only [timeFlip_apply, hL, eq_self, ite_true]
      have hm : R (X (Fin.castAdd (n+1) i.rev)) 0 ≤ l :=
        hX.monotone (show (Fin.castAdd (n+1) i.rev) ≤ Fin.castAdd (n+1) (Fin.last m) from
          by simpa only [Fin.le_def, Fin.val_castAdd] using (Fin.le_last i.rev))
      linarith
    · intro i j hij
      change timeFlip (Y (Fin.castAdd (n+1) i.rev)) 0 <
        timeFlip (Y (Fin.castAdd (n+1) j.rev)) 0
      simp only [timeFlip_apply, hL, eq_self, ite_true]
      have hm := hX (show (Fin.castAdd (n+1) j.rev) < Fin.castAdd (n+1) i.rev from
        by simpa only [Fin.lt_def, Fin.val_castAdd] using (show j.rev < i.rev from Fin.rev_lt_rev.2 hij))
      change R (X (Fin.castAdd (n+1) j.rev)) 0 < R (X (Fin.castAdd (n+1) i.rev)) 0 at hm
      linarith
  · constructor
    · intro i
      change 0 < Y (Fin.natAdd (m+1) i) 0
      rw [hR]
      have hm : r ≤ R (X (Fin.natAdd (m+1) i)) 0 :=
        hX.monotone (show Fin.natAdd (m+1) (0 : Fin (n+1)) ≤ Fin.natAdd (m+1) i from
          (Fin.natAdd_le_natAdd_iff (m+1)).2 (Fin.zero_le _))
      dsimp [s]
      linarith
    · intro i j hij
      change Y (Fin.natAdd (m+1) i) 0 < Y (Fin.natAdd (m+1) j) 0
      rw [hR,hR]
      apply add_lt_add_left
      exact hX ((Fin.natAdd_lt_natAdd_iff (m+1)).2 hij)

/-- One whole compact absolute support neighbourhood whose image is inside
the true reflected positive chamber. -/
theorem physicalChart_compact_neighborhood {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (X : Tuples ((m+1)+(n+1))) (hX : strictChronological X)
    (hRX : strictChronological (slotRotation _ R X)) :
    ∃ (a : Euclidean4) (t : ℝ) (K : Set (Tuples ((m+1)+(n+1)))), 0 < t ∧ IsCompact K ∧
      X ∈ interior K ∧ K ⊆ {x | strictChronological x} ∧
      (∀ x ∈ K, let Y := chartPoint (m := m+1) (n := n+1) R a t x
        PositiveTimeChamber (cutL Y : Tuples (m+1)) ∧
          PositiveTimeChamber (cutR Y : Tuples (n+1))) := by
  obtain ⟨a,t,ht,ha⟩ := physicalChart_center R X hRX
  let U := {x : Tuples ((m+1)+(n+1)) | strictChronological x} ∩
    (chartPoint (m := m+1) (n := n+1) R a t) ⁻¹'
      {y | PositiveTimeChamber (cutL y : Tuples (m+1)) ∧
          PositiveTimeChamber (cutR y : Tuples (n+1))}
  have hU : IsOpen U := (strictChronological_open _).inter
    ((physicalCut_open _ _).preimage (chartPoint_continuous R a t))
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hU X (show X ∈ U from ⟨hX,ha⟩)
  let K := Metric.closedBall X (ε/2)
  have hK : K ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans he
  have hXK : X ∈ interior K :=
    (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
      (Metric.mem_ball_self (by positivity))
  exact ⟨a,t,K,ht,isCompact_closedBall _ _,hXK,fun x hx => (hK hx).1,
    fun x hx => (hK hx).2⟩

#print axioms physicalChart_center
#print axioms physicalChart_compact_neighborhood

end OSWRotatedCut

namespace OSWRotatedCut

open Set Filter LineDeriv
open scoped SchwartzMap ContDiff Topology BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWTestedDirectionTranslation

/-- The genuine pullback of an absolute test to the affine reflected chart. -/
def chartTest (m n : ℕ) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (a : Euclidean4) (s : ℝ) :
    Test (m+n) →L[ℂ] Test (m+n) :=
  (SchwartzMap.compSubConstCLM ℂ ((fun _ : Fin (m+n) => a) - shiftSecondBlock m n s)).comp
    (rotateTest (m+n) R.symm)

theorem chartTest_at_chartPoint {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (a : Euclidean4)
    (s : ℝ) (φ : Test (m+n)) (x : Tuples (m+n)) :
    chartTest m n R a s φ (chartPoint R a s x) = φ x := by
  simp only [chartTest, ContinuousLinearMap.comp_apply, SchwartzMap.compSubConstCLM_apply,
    chartPoint, add_sub_cancel_right, rotateTest_apply]
  congr 1
  funext i
  rw [slotRotation_apply, LinearIsometryEquiv.symm_apply_apply]

theorem chartTest_tsupport_subset {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (a : Euclidean4) (s : ℝ) {K : Set (Tuples (m+n))} (hK : IsCompact K) (φ : Test (m+n))
    (hφ : tsupport (φ : Tuples (m+n) → ℂ) ⊆ K) :
    tsupport (chartTest m n R a s φ : Tuples (m+n) → ℂ) ⊆ (chartPoint R a s) '' K := by
  apply closure_minimal _ (hK.image (chartPoint_continuous R a s)).isClosed
  intro y hy
  let c : Tuples (m+n) := (fun _ => a) - shiftSecondBlock m n s
  let x := (slotRotation (m+n) R).symm (y-c)
  have he : chartPoint (m := m) (n := n) R a s x = y := by
    change slotRotation (m+n) R ((slotRotation (m+n) R).symm (y-c)) + c = _
    rw [ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
  have hxy : φ x ≠ 0 := by
    change chartTest m n R a s φ y ≠ 0 at hy
    rwa [← he, chartTest_at_chartPoint] at hy
  exact ⟨x, hφ (subset_tsupport _ hxy), he⟩

private theorem chartTest_advances_to_centered {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (a : Euclidean4) (s : ℝ) (φ : Test (m+n)) :
    (chartTest m n R a s φ).compSubConstCLM ℂ (shiftSecondBlock m n s) =
      translationTest (m+n) (-a) (rotateTest (m+n) R.symm φ) := by
  rw [chartTest, ContinuousLinearMap.comp_apply, SchwartzMap.compSubConstCLM_comp, sub_add_cancel]
  simp only [translationTest, neg_neg]

private theorem direction_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : 𝓢(E,ℂ)) (a v : E) :
    ∂_{v} (φ.compSubConstCLM ℂ a) = (∂_{v} φ : 𝓢(E,ℂ)).compSubConstCLM ℂ a := by
  ext x
  have he : (φ.compSubConstCLM ℂ a : E → ℂ) = fun y => φ (y-a) := rfl
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, he, fderiv_comp_sub]

private theorem direction_rotate {n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (φ : Test n) (v : Tuples n) :
    ∂_{v} (rotateTest n R φ) = rotateTest n R (∂_{slotRotation n R v} φ) := by
  exact SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv ℂ v (slotRotation n R) φ

private theorem chartTest_direction_powers {m n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (a : Euclidean4) (s : ℝ) (v : Tuples (m+n)) (φ : Test (m+n)) (j : ℕ) :
    ((fun g : Test (m+n) => ∂_{v} g)^[j]) (chartTest m n R a s φ) =
      chartTest m n R a s
        (((fun g : Test (m+n) => ∂_{slotRotation (m+n) R.symm v} g)^[j]) φ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [chartTest, ContinuousLinearMap.comp_apply, direction_translate, direction_rotate]

private theorem collisionFlat_of_chronological_support {n : ℕ} (φ : Test n)
    (hφ : tsupport (φ : Tuples n → ℂ) ⊆ {x | strictChronological x}) :
    CollisionFlat φ := by
  intro x hx
  obtain ⟨i,j,hij,hx⟩ := hx
  have hx' : x ∉ tsupport (φ : Tuples n → ℂ) := by
    intro hxmem
    have h := (hφ hxmem : strictChronological x)
    exact hij (h.injective (congrArg (fun y : Euclidean4 => y 0) hx))
  refine ⟨image_eq_zero_of_notMem_tsupport hx', fun j => image_eq_zero_of_notMem_tsupport ?_⟩
  exact fun hj => hx' (tsupport_iteratedFDeriv_subset j hj)

private theorem collisionFlat_rotate {n : ℕ} (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (φ : Test n)
    (hφ : CollisionFlat φ) : CollisionFlat (rotateTest n R φ) := by
  intro x hx
  let L := slotRotation n R
  have he : (rotateTest n R φ : Tuples n → ℂ) = (φ : Tuples n → ℂ) ∘ L := rfl
  obtain ⟨i,j,hij,hijx⟩ := hx
  obtain ⟨h0,hD⟩ := hφ (L x) ⟨i,j,hij,congrArg R hijx⟩
  refine ⟨?_, fun j => ?_⟩
  · exact h0
  · rw [he]
    change iteratedFDeriv ℝ j ((φ : Tuples n → ℂ) ∘ L.toContinuousLinearMap) x = 0
    rw [L.toContinuousLinearMap.iteratedFDeriv_comp_right
      (f := (φ : Tuples n → ℂ)) φ.smooth' x (i := j) (by simp)]
    change (iteratedFDeriv ℝ j (φ : Tuples n → ℂ) (L x)).compContinuousLinearMap
      (fun _ => L.toContinuousLinearMap) = 0
    rw [hD]
    ext v
    simp

private theorem det_rotation_symm {R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4}
    (hR : LinearMap.det R.toLinearEquiv.toLinearMap = 1) :
    LinearMap.det R.symm.toLinearEquiv.toLinearMap = 1 := by
  have he : R.symm.toLinearEquiv.toLinearMap.comp R.toLinearEquiv.toLinearMap =
      LinearMap.id := by
    ext v j
    change R.symm (R v) j = v j
    rw [LinearIsometryEquiv.symm_apply_apply]
  have h := congrArg LinearMap.det he
  rw [LinearMap.det_comp, hR, mul_one, LinearMap.det_id] at h
  exact h

/-- A uniform Cauchy bound for the original absolute Schwartz distribution
along the specified geometric suffix of one oriented time cut chart. -/
theorem corrected_rotated_suffix_cauchy {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {m n : ℕ} (X : Tuples ((m+1)+(n+1))) (hX : strictChronological X)
    (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (hR : LinearMap.det R.toLinearEquiv.toLinearMap = 1)
    (hRX : strictChronological (slotRotation _ R X)) :
    ∃ (K : Set (Tuples ((m+1)+(n+1)))) (r : ℝ) (p : ℕ) (C : ℝ),
      IsCompact K ∧ X ∈ interior K ∧ 0 < r ∧ 0 ≤ C ∧
      ∃ A : Test ((m+1)+(n+1)) →L[ℂ] 𝓢(Eucl (((m+1)+(n+1))*4),ℂ),
        ∀ (φ : Test ((m+1)+(n+1))) (j : ℕ),
          tsupport (φ : Tuples ((m+1)+(n+1)) → ℂ) ⊆ K →
          let v := slotRotation ((m+1)+(n+1)) R.symm (shiftSecondBlock (m+1) (n+1) 1)
          ‖F ((m+1)+(n+1)) (fun _ => PUnit.unit) (((fun g : Test ((m+1)+(n+1)) => ∂_{v} g)^[j]) φ)‖ ≤
            j.factorial*(C*weightedTorusCost (A φ) p)/r^j := by
  obtain ⟨a,s,K,hs,hK,hXK,hKord,hKcut⟩ := physicalChart_compact_neighborhood R X hX hRX
  let J := chartPoint (m := m+1) (n := n+1) R a s
  let K' := J '' K
  have hK' : IsCompact K' := hK.image (chartPoint_continuous R a s)
  have hK'cut : ∀ x ∈ K', PositiveTimeChamber (cutL x : Tuples (m+1)) ∧
      PositiveTimeChamber (cutR x : Tuples (n+1)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hKcut x hx
  obtain ⟨p,C,hC,A,hA⟩ := physical_cut_tested_directional_bound h.reflectedTimeData K' hK' hK'cut
  let B := chartTest (m+1) (n+1) R a s
  refine ⟨K,s/2,p,C,hK,hXK,by linarith,hC,A.comp B,fun φ j hφ => ?_⟩
  let v := slotRotation ((m+1)+(n+1)) R.symm (shiftSecondBlock (m+1) (n+1) 1)
  let φj := ((fun g : Test ((m+1)+(n+1)) => ∂_{v} g)^[j]) φ
  have hφj : tsupport (φj : Tuples ((m+1)+(n+1)) → ℂ) ⊆ K := by
    dsimp only [φj]
    rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp]
    exact (SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _).trans hφ
  have hf := collisionFlat_of_chronological_support φj (hφj.trans hKord)
  have h1 := h.rotations _ (fun _ => PUnit.unit) φj hf R.symm (det_rotation_symm hR)
  have h2 := h.translations _ (fun _ => PUnit.unit) (rotateTest _ R.symm φj)
    (collisionFlat_rotate R.symm φj hf) (-a)
  have hb := hA (B φ) (chartTest_tsupport_subset R a s hK φ hφ) s (s/2)
    (by linarith) (by linarith) j
  change ‖F _ (fun _ => PUnit.unit) φj‖ ≤ _
  rw [h1,h2]
  change ‖F _ (fun _ => PUnit.unit) (translationTest _ (-a) (rotateTest _ R.symm φj))‖ ≤ _
  change ‖F _ (fun _ => PUnit.unit)
      (((fun g : Test ((m+1)+(n+1)) => ∂_{shiftSecondBlock (m+1) (n+1) 1} g)^[j])
        (chartTest (m+1) (n+1) R a s φ) |>.compSubConstCLM ℂ (shiftSecondBlock (m+1) (n+1) s))‖ ≤ _ at hb
  rw [chartTest_direction_powers, chartTest_advances_to_centered] at hb
  exact hb

#print axioms chartTest_tsupport_subset
#print axioms corrected_rotated_suffix_cauchy

end OSWRotatedCut
open scoped RealInnerProductSpace
open Module Submodule TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace OSWProperRotation

/-- Two genuine hyperplane reflections, not an assumed ability to rotate an
arbitrary chart direction to the OS time axis. -/
theorem exists_proper_isometry {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u v : E) (h : ‖u‖ = ‖v‖) (hv : v ≠ 0) (hb : u+v ≠ 0) :
    ∃ R : E ≃ₗᵢ[ℝ] E, LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∧ R u = v := by
  let R₁ := ((ℝ ∙ (u+v))ᗮ).reflection
  let R₂ := ((ℝ ∙ v)ᗮ).reflection
  have h₁ : R₁ u = -v := by
    have h' : ‖u‖ = ‖-v‖ := by simpa only [norm_neg] using h
    simpa only [R₁, sub_neg_eq_add] using reflection_sub h'
  have h₂ : R₂ v = -v := reflection_orthogonalComplement_singleton_eq_neg v
  have det₁ : LinearMap.det R₁.toLinearEquiv.toLinearMap = -1 := by
    change LinearMap.det ((ℝ ∙ (u+v))ᗮ).reflection.toLinearMap = _
    rw [det_reflection, orthogonal_orthogonal, finrank_span_singleton hb, pow_one]
  have det₂ : LinearMap.det R₂.toLinearEquiv.toLinearMap = -1 := by
    change LinearMap.det ((ℝ ∙ v)ᗮ).reflection.toLinearMap = _
    rw [det_reflection, orthogonal_orthogonal, finrank_span_singleton hv, pow_one]
  refine ⟨R₁.trans R₂, ?_, ?_⟩
  · change LinearMap.det (R₂.toLinearMap.comp R₁.toLinearMap) = _
    rw [LinearMap.det_comp, det₁, det₂]
    norm_num
  · change R₂ (R₁ u) = v
    rw [h₁, map_neg, h₂, neg_neg]

/-- Every forward tilted direction determines a genuine SO(4) chart whose
time coordinate is the normalized old Euclidean projection. -/
theorem time_rotation_from_positive_direction (v : Euclidean4) (hv : 0 < v 0) :
    ∃ R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4,
      LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∧
      ∀ x : Euclidean4, R x 0 = (‖v‖⁻¹)*inner ℝ v x := by
  let e : Euclidean4 := EuclideanSpace.single 0 1
  let u : Euclidean4 := ‖v‖⁻¹ • v
  have hv' : v ≠ 0 := by
    intro hz
    simp [hz] at hv
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv'
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  have he' : e ≠ 0 := by intro hz; simp [hz] at he
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hb : u+e ≠ 0 := by
    intro h0
    have h := congrArg (fun y : Euclidean4 => y 0) h0
    change ‖v‖⁻¹ * v 0 + e 0 = 0 at h
    have e0 : e 0 = 1 := by simp [e, EuclideanSpace.single]
    linarith [mul_pos (inv_pos.mpr hn) hv]
  obtain ⟨R,hR,heq⟩ := exists_proper_isometry u e (hu.trans he.symm) he' hb
  refine ⟨R,hR,fun x => ?_⟩
  calc
    R x 0 = inner ℝ e (R x) := by simp [e, EuclideanSpace.inner_single_left]
    _ = inner ℝ u x := by rw [← heq, R.inner_map_map]
    _ = _ := by simp [u, real_inner_smul_left]

#print axioms exists_proper_isometry
#print axioms time_rotation_from_positive_direction

end OSWProperRotation
namespace OSWForwardAtlas

open Set Filter LineDeriv Module
open scoped ContDiff Topology BigOperators RealInnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWProperRotation

/-- An actual forward frame made of the old time axis and three nearby
directions, rather than a neighbourhood in a dual parameter space. -/
private def tilt (δ : ℝ) (j : Fin 4) : Euclidean4 :=
  timeVector 1 + (if j = 0 then 0 else δ • EuclideanSpace.single j 1)

private theorem tilt_time (δ : ℝ) (j : Fin 4) : tilt δ j 0 = 1 := by
  by_cases hj : j = 0
  · simp [tilt,hj,timeVector,EuclideanSpace.single]
  · simp [tilt,hj,timeVector,EuclideanSpace.single,Ne.symm hj]

private theorem tilt_space (δ : ℝ) (i j : Fin 4) (hi : i ≠ 0) :
    tilt δ j i = if i = j then δ else 0 := by
  by_cases hj : j = 0
  · simp [tilt,hj,hi,timeVector,EuclideanSpace.single]
  · simp [tilt,hj,hi,timeVector,EuclideanSpace.single]

private theorem tilt_zero (j : Fin 4) : tilt 0 j = timeVector 1 := by
  by_cases hj : j = 0 <;> simp [tilt,hj]

private theorem tilt_continuous (j : Fin 4) : Continuous fun δ : ℝ => tilt δ j := by
  by_cases hj : j = 0
  · simpa only [tilt,ite_eq_left hj] using continuous_const (y := timeVector 1+(0:Euclidean4))
  · simp only [tilt,ite_eq_right hj]
    fun_prop

private theorem tilt_independent {δ : ℝ} (hd : δ ≠ 0) :
    LinearIndependent ℝ (tilt δ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hz (j : Fin 4) (hj : j ≠ 0) : c j = 0 := by
    have he := congrArg (PiLp.proj 2 (fun _ : Fin 4 => ℝ) j : Euclidean4 →L[ℝ] ℝ) hc
    simp only [map_sum,map_smul,smul_eq_mul, PiLp.proj_apply,tilt_space δ j _ hj] at he
    have he' : c j * δ = 0 := by
      simp only [mul_ite,mul_zero,PiLp.zero_apply] at he
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)] at he
      simpa using he
    exact (mul_eq_zero.mp he').resolve_right hd
  by_cases hi : i = 0
  · subst i
    have he := congrArg (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : Euclidean4 →L[ℝ] ℝ) hc
    simp only [map_sum,map_smul,smul_eq_mul,PiLp.proj_apply,tilt_time,mul_one,PiLp.zero_apply] at he
    rwa [Finset.sum_eq_single 0 (fun j _ hj => hz j hj) (by simp)] at he
  · exact hz i hi

private theorem inner_timeVector (x : Euclidean4) : inner ℝ (timeVector 1) x = x 0 := by
  simp [timeVector,EuclideanSpace.inner_single_left]

private theorem one_common_tilt {n : ℕ} (X : Tuples n) (hX : strictChronological X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Fin 4, StrictMono (fun i => inner ℝ (tilt δ j) (X i)) := by
  let U := ⋂ j : Fin 4, ⋂ r : Fin n, ⋂ t : Fin n,
    {δ : ℝ | r < t → inner ℝ (tilt δ j) (X r) < inner ℝ (tilt δ j) (X t)}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro r
    apply isOpen_iInter_of_finite
    intro t
    by_cases h : r < t
    · simpa only [h,true_implies] using isOpen_lt
        ((tilt_continuous j).inner continuous_const (𝕜 := ℝ) (g := fun _ => X r))
        ((tilt_continuous j).inner continuous_const (𝕜 := ℝ) (g := fun _ => X t))
    · simp [h]
  have h0 : (0:ℝ) ∈ U := by
    simp only [U,mem_iInter,mem_ofPred_eq,tilt_zero,inner_timeVector]
    exact fun _ _ _ h => hX h
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hU 0 h0
  have hh : r/2 ∈ U := hb (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
    linarith)
  refine ⟨r/2,by positivity,?_⟩
  simpa only [U,mem_iInter,mem_ofPred_eq,StrictMono] using hh

private theorem direction_eq_norm_smul {R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4} {v : Euclidean4}
    (hR : ∀ x : Euclidean4, R x 0 = ‖v‖⁻¹*inner ℝ v x) :
    R.symm (timeVector 1) = ‖v‖⁻¹ • v := by
  have he (x : Euclidean4) :
      inner ℝ (R.symm (timeVector 1)) x = inner ℝ (‖v‖⁻¹ • v) x := by
    calc
      _ = inner ℝ (timeVector 1) (R x) := by rw [← R.inner_map_map, R.apply_symm_apply]
      _ = R x 0 := inner_timeVector _
      _ = _ := by rw [hR,real_inner_smul_left]
  let q := R.symm (timeVector 1) - ‖v‖⁻¹ • v
  have hq : inner ℝ q q = 0 := by dsimp only [q] at ⊢; rw [inner_sub_left, he, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hq)

/-- The same four physical SO(4) charts preserve all strict physical gaps,
and their actual rotated-back time axes form a full basis of E^4. -/
theorem exists_common_proper_charts {n : ℕ} (X : Tuples n) (hX : strictChronological X) :
    ∃ R : Fin 4 → (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4),
      (∀ j, LinearMap.det (R j).toLinearEquiv.toLinearMap = 1 ∧
        strictChronological (slotRotation n (R j) X)) ∧
      LinearIndependent ℝ (fun j => (R j).symm (timeVector 1)) := by
  obtain ⟨δ,hδ,hδX⟩ := one_common_tilt X hX
  have hv (j : Fin 4) : 0 < tilt δ j 0 := by rw [tilt_time]; norm_num
  choose R hR hP using fun j => time_rotation_from_positive_direction _ (hv j)
  have hn (j : Fin 4) : 0 < ‖tilt δ j‖ := by
    apply norm_pos_iff.2
    intro h
    have he := congrArg (fun x : Euclidean4 => x 0) h
    rw [tilt_time] at he
    simp at he
  refine ⟨R,fun j => ⟨hR j,?_⟩,?_⟩
  · intro i k hik
    simp only [slotRotation_apply,hP]
    exact mul_lt_mul_of_pos_left (hδX j hik) (inv_pos.2 (hn j))
  · let u := fun j => Units.mk0 (‖tilt δ j‖⁻¹) (inv_ne_zero (hn j).ne')
    have he : (fun j => (R j).symm (timeVector 1)) = u • tilt δ := by
      funext j
      exact direction_eq_norm_smul (hP j)
    rw [he]
    exact (tilt_independent hδ.ne').units_smul u

#print axioms exists_common_proper_charts
end OSWForwardAtlas
namespace OSWForwardAtlas

open Set Filter LineDeriv Module
open scoped ContDiff Topology BigOperators RealInnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWTestedDirectionTranslation

/-- All columns are for actual suffix translations. The column with
slot threshold zero is an ordinary simultaneous translation. -/
def suffixColumns {n : ℕ} (u : Fin 4 → Euclidean4) (i : Fin n × Fin 4) :
    Tuples n := fun j => if i.1 ≤ j then u i.2 else 0

theorem suffixColumns_independent {n : ℕ} (u : Fin 4 → Euclidean4)
    (hu : LinearIndependent ℝ u) :
    LinearIndependent ℝ (suffixColumns (n := n) u) := by
  classical
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro c hc i
  let r := fun j : Fin n => ∑ a : Fin 4, c (j,a) • u a
  have hr (j : Fin n) : ∑ k ∈ Finset.Iic j, r k = 0 := by
    have he := congrArg (LinearMap.proj j : (Fin n → Euclidean4) →ₗ[ℝ] Euclidean4) hc
    simp only [map_sum,map_smul,LinearMap.proj_apply,Pi.zero_apply,suffixColumns,
      Fintype.sum_prod_type,smul_ite,smul_zero,Finset.sum_ite_irrel] at he
    have hf : (Finset.univ.filter (fun k : Fin n => k ≤ j)) = Finset.Iic j := by
      ext k; simp
    simpa only [Finset.sum_const_zero, ← Finset.sum_filter, hf, r] using he
  have hz (j : Fin n) : r j = 0 := by
    refine (wellFounded_lt : WellFounded ((· < ·) : Fin n → Fin n → Prop)).induction (C := fun j => r j = 0) j ?_
    intro j ih
    have he := hr j
    rw [Finset.sum_eq_single j
      (fun k hk hkj => ih k (lt_of_le_of_ne (Finset.mem_Iic.1 hk) hkj))
      (fun h => False.elim (h (Finset.mem_Iic.2 le_rfl)))] at he
    exact he
  exact hu (fun j => c (i.1,j)) (hz i.1) i.2

/-- These are a coordinate basis of the original absolute tensor test space. -/
def suffixBasis {n : ℕ} (u : Fin 4 → Euclidean4) (hu : LinearIndependent ℝ u) :
    Basis (Fin n × Fin 4) ℝ (Tuples n) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (suffixColumns_independent u hu) (by
    simp [Module.finrank_pi_fintype])

@[simp] theorem suffixBasis_apply {n : ℕ} (u : Fin 4 → Euclidean4) (hu : LinearIndependent ℝ u)
    (i : Fin n × Fin 4) : suffixBasis u hu i = suffixColumns u i := by
  simp [suffixBasis]

/-- The suffix associated with the nonzero block threshold is the rotated
back OS semigroup shift, exactly (including its normalization). -/
theorem suffixColumns_eq_actual_shift {m n : ℕ} (R : Fin 4 → (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4))
    (j : Fin ((m+1)+(n+1))) (hj : j.val = m+1) (a : Fin 4) :
    suffixColumns (fun i => (R i).symm (timeVector 1)) (j,a) =
      slotRotation _ (R a).symm (shiftSecondBlock (m+1) (n+1) 1) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · have hk : ¬ j ≤ Fin.castAdd (n+1) k := by
      rw [Fin.le_def,Fin.val_castAdd,hj]
      omega
    simp [suffixColumns,hk,slotRotation_apply,shiftSecondBlock,Fin.append_left]
  · have hk : j ≤ Fin.natAdd (m+1) k := by
      rw [Fin.le_def,Fin.val_natAdd,hj]
      omega
    simp [suffixColumns,hk,slotRotation_apply,shiftSecondBlock,Fin.append_right]

#print axioms suffixColumns_independent
#print axioms suffixBasis_apply
#print axioms suffixColumns_eq_actual_shift

end OSWForwardAtlas
namespace OSWForwardAtlas
open Set Filter LineDeriv Module
open scoped ContDiff Topology BigOperators RealInnerProductSpace SchwartzMap FourierTransform NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWTestedDirectionTranslation

private theorem continuous_physical_cost {n : ℕ}
    (B : Test n →L[ℂ] 𝓢(Eucl (n*4),ℂ)) (p : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ P : Seminorm ℂ (Test n), Continuous P ∧ ∀ φ, P φ = C * weightedTorusCost (B φ) p := by
  let S : Test n →L[ℂ] 𝓢(Eucl (n*4),ℂ) := (FourierTransform.fourierCLM ℂ (𝓢(Eucl (n*4),ℂ))).comp B
  let b : ℝ≥0 := ⟨C*(2:ℝ)^(p+2*(n*4)), by positivity⟩
  let P₁ := (SchwartzMap.seminorm ℂ 0 0).comp S.toLinearMap
  let P₂ := (SchwartzMap.seminorm ℂ (p+2*(n*4)) 0).comp S.toLinearMap
  refine ⟨b • (P₁+P₂),?_,fun φ => ?_⟩
  · have h1 : Continuous P₁ := ((schwartz_withSeminorms ℂ (Eucl (n*4)) ℂ).continuous_seminorm (0,0)).comp S.continuous
    have h2 : Continuous P₂ :=
      ((schwartz_withSeminorms ℂ (Eucl (n*4)) ℂ).continuous_seminorm (p+2*(n*4),0)).comp S.continuous
    exact (h1.add h2).const_mul (b : ℝ)
  · change (C*(2:ℝ)^(p+2*(n*4)))*_ = C*_
    unfold weightedTorusCost
    rw [mul_assoc]
    rfl

private theorem one_physical_suffix_cauchy {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (X : Tuples n) (hX : strictChronological X)
    (R : Fin 4 → (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4))
    (hR : ∀ a, LinearMap.det (R a).toLinearEquiv.toLinearMap = 1 ∧
      strictChronological (slotRotation n (R a) X))
    (i : Fin n × Fin 4) :
    let v := suffixColumns (fun j => (R j).symm (timeVector 1)) i
    ∃ (K : Set (Tuples n)) (r : ℝ) (P : Seminorm ℂ (Test n)),
      IsCompact K ∧ X ∈ interior K ∧ 0 < r ∧ Continuous P ∧
      ∀ (φ : Test n) (q : ℕ), tsupport (φ : Tuples n → ℂ) ⊆ K →
        ‖F n (fun _ => PUnit.unit) (((fun f : Test n => ∂_{v} f)^[q]) φ)‖ ≤
          (q.factorial : ℝ) * P φ / r^q := by
  intro v
  obtain ⟨j,a⟩ := i
  by_cases hj : j.val = 0
  · let T := F n (fun _ => PUnit.unit)
    let P := (normSeminorm ℂ ℂ).comp T.toLinearMap
    obtain ⟨ε,hε,hεX⟩ := Metric.isOpen_iff.mp (strictChronological_open n) X hX
    let K := Metric.closedBall X (ε/2)
    have hK : K ⊆ {x | strictChronological x} :=
      (Metric.closedBall_subset_ball (by linarith)).trans hεX
    have hXK : X ∈ interior K :=
      (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball)
        (Metric.mem_ball_self (by positivity))
    refine ⟨K,1,P,isCompact_closedBall _ _,hXK,zero_lt_one,continuous_norm.comp T.continuous,
      fun φ q hφ => ?_⟩
    by_cases hq : q = 0
    · subst q
      simp only [Function.iterate_zero,id_eq,Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,div_one]
      exact le_rfl
    · have hp := collisionFlat_of_chronological_support φ (hφ.trans hK)
      have hv : v = fun _ : Fin n => (R a).symm (timeVector 1) := by
        funext k
        change (if j ≤ k then (R a).symm (timeVector 1) else 0) = _
        exact ite_eq_left (by simp [Fin.le_def,hj])
      rw [hv, corrected_tested_global_direction_zero h φ hp (fun _ => PUnit.unit)
        ((R a).symm (timeVector 1)) (Nat.pos_of_ne_zero hq), norm_zero]
      positivity
  · obtain ⟨m,k,hn,hj'⟩ : ∃ m k : ℕ, n = (m+1)+(k+1) ∧ j.val = m+1 := by
      refine ⟨j.val-1,n-j.val-1,?_ ,?_⟩ <;> omega
    subst n
    obtain ⟨K,r,p,C,hK,hXK,hr,hC,B,hB⟩ := corrected_rotated_suffix_cauchy h X hX
      (R a) (hR a).1 (hR a).2
    obtain ⟨P,hP,hφP⟩ := continuous_physical_cost B p C hC
    refine ⟨K,r,P,hK,hXK,hr,hP,fun φ q hφ => ?_⟩
    simpa only [v,suffixColumns_eq_actual_shift R j hj' a,hφP] using hB φ q hφ

/-- One common neighbourhood, one continuous seminorm and one exponential
base control every pure derivative in an actual basis of absolute slots.
Neither the cut nor the derivative order changes the allowed test. -/
theorem corrected_all_suffix_Cauchy {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (X : Tuples n) (hX : strictChronological X) :
    ∃ (b : Basis (Fin n × Fin 4) ℝ (Tuples n))
      (K : Set (Tuples n)) (A : ℝ) (P : Seminorm ℂ (Test n)),
      IsCompact K ∧ X ∈ interior K ∧ 1 ≤ A ∧ Continuous P ∧
      ∀ (i : Fin n × Fin 4) (φ : Test n) (q : ℕ), tsupport (φ : Tuples n → ℂ) ⊆ K →
        ‖F n (fun _ => PUnit.unit) (((fun f : Test n => ∂_{b i} f)^[q]) φ)‖ ≤
          (q.factorial : ℝ) * P φ * A^q := by
  classical
  obtain ⟨R,hR,hI⟩ := exists_common_proper_charts X hX
  let b : Basis (Fin n × Fin 4) ℝ (Tuples n) :=
    suffixBasis (fun j => (R j).symm (timeVector 1)) hI
  choose K r P hK hXK hr hP hbound using fun i => one_physical_suffix_cauchy h X hX R hR i
  let J := Metric.closedBall X 1 ∩ ⋂ i, K i
  have hJ : IsCompact J :=
    (isCompact_closedBall X 1).inter_right (isClosed_iInter fun i => (hK i).isClosed)
  have hXJ : X ∈ interior J := by
    apply (interior_maximal (t := Metric.ball X 1 ∩ ⋂ i, interior (K i)) ?_
      (Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun i => isOpen_interior)))
    · exact ⟨Metric.mem_ball_self zero_lt_one,mem_iInter.2 hXK⟩
    · intro x hx
      simp only [J,mem_inter_iff,mem_iInter] at hx ⊢
      exact ⟨Metric.ball_subset_closedBall hx.1, fun i => interior_subset (hx.2 i)⟩
  let Q := ∑ i, P i
  have hsum (I : Finset (Fin n × Fin 4)) (φ : Test n) :
      (∑ i ∈ I, P i) φ = ∑ i ∈ I, P i φ := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => simp [Finset.sum_insert,hi,ih]
  let A := 1 + ∑ i, (r i)⁻¹
  have hA : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hr i).le)
  refine ⟨b,J,A,Q,hJ,hXJ,hA,?_ ,fun i φ q hφ => ?_⟩
  · have he : (Q : Test n → ℝ) = fun φ => ∑ i, P i φ := funext (hsum Finset.univ)
    rw [he]
    exact continuous_finsetSum _ (fun i _ => hP i)
  · have hv : b i = suffixColumns (fun j => (R j).symm (timeVector 1)) i := by simp [b]
    have hφ' : tsupport (φ : Tuples n → ℂ) ⊆ K i :=
      fun x hx => mem_iInter.1 (hφ hx).2 i
    rw [hv]
    refine (hbound i φ q hφ').trans ?_
    rw [div_eq_mul_inv,← inv_pow]
    have hp : P i φ ≤ Q φ := by
      change P i φ ≤ (∑ j, P j) φ
      rw [hsum]
      exact Finset.single_le_sum (fun j _ => apply_nonneg (P j) φ) (Finset.mem_univ i)
    have hrA : (r i)⁻¹ ≤ A := by
      apply (Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hr j).le) (Finset.mem_univ i)).trans
      exact le_add_of_nonneg_left zero_le_one
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity))
      (pow_le_pow_left₀ (inv_nonneg.mpr (hr i).le) hrA _)
      (pow_nonneg (inv_nonneg.mpr (hr i).le) q)
      (mul_nonneg (by positivity) (apply_nonneg Q φ))

#print axioms corrected_all_suffix_Cauchy
end OSWForwardAtlas
namespace OSWForwardAtlas
open Set Filter LineDeriv Module
open scoped ContDiff Topology BigOperators RealInnerProductSpace SchwartzMap FourierTransform NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut

/-- The existing affine pullback formula, only using the real normed
space structure. In the combined package its existing declaration can
drop the unnecessary inner-product requirements. -/
def coordinatePull {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G] (L : G ≃L[ℝ] E) (a : E) :
    𝓢(E,ℂ) →L[ℂ] 𝓢(G,ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L).comp
    (SchwartzMap.compSubConstCLM ℂ (-a))

@[simp] theorem coordinatePull_apply {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G] (L : G ≃L[ℝ] E) (a : E) (f : 𝓢(E,ℂ)) (x : G) :
    coordinatePull L a f x = f (L x+a) := by
  simp only [coordinatePull, ContinuousLinearMap.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]

theorem coordinatePull_tsupport {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G] (L : G ≃L[ℝ] E) (a : E) (f : 𝓢(E,ℂ)) :
    tsupport (coordinatePull L a f : G → ℂ) =
      (fun x => L x+a) ⁻¹' tsupport (f : E → ℂ) := by
  let e : G ≃ₜ E := L.toHomeomorph.trans (Homeomorph.addRight a)
  change _ = e ⁻¹' tsupport (f : E → ℂ)
  rw [tsupport, tsupport, e.preimage_closure]
  congr 1
  ext x
  simp only [Function.mem_support, coordinatePull_apply, Set.mem_preimage]
  rfl

@[simp] theorem coordinatePull_inverse {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G] (L : G ≃L[ℝ] E) (a : E) (f : 𝓢(E,ℂ)) :
    coordinatePull L.symm (-L.symm a) (coordinatePull L a f) = f := by
  ext x
  simp only [coordinatePull_apply, map_add, map_neg, ContinuousLinearEquiv.apply_symm_apply]
  rw [neg_add_cancel_right]

private theorem direction_affinePull {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G]
    (L : G ≃L[ℝ] E) (a : E) (v : G) (f : 𝓢(E,ℂ)) (q : ℕ) :
    ((fun g : 𝓢(G,ℂ) => ∂_{v} g)^[q]) (coordinatePull L a f) =
      coordinatePull L a (((fun g : 𝓢(E,ℂ) => ∂_{L v} g)^[q]) f) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    rw [show ∀ g : 𝓢(E,ℂ), ∂_{v} (coordinatePull L a g) = coordinatePull L a (∂_{L v} g) by
      intro g
      simp only [coordinatePull,ContinuousLinearMap.comp_apply,
        SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv ℂ,OSWRotatedCut.direction_translate]]

private theorem direction_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (v : E) (f : 𝓢(E,ℂ)) (q : ℕ) :
    ((fun g : 𝓢(E,ℂ) => ∂_{r•v} g)^[q]) f =
      (r:ℂ)^q • ((fun g : 𝓢(E,ℂ) => ∂_{v} g)^[q]) f := by
  have h (g : 𝓢(E,ℂ)) : ∂_{r•v} g = (r:ℂ) • (∂_{v} g : 𝓢(E,ℂ)) := by
    ext x
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,smul_apply,map_smul,
      Complex.real_smul]
    rfl
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,h]
    change (r:ℂ) •
      (lineDerivOpCLM ℂ 𝓢(E,ℂ) v (((r:ℂ)^q) • ((fun g : 𝓢(E,ℂ) => ∂_{v} g)^[q]) f))
      = _
    rw [map_smul,smul_smul,pow_succ']
    rfl

/-- A small affine coordinate cell in the actual physical suffix basis.
The whole closed cut-off cube lies inside the original compact patch. -/
theorem suffix_cell_inside {n : ℕ} (X : Tuples n) (b : Basis (Fin n × Fin 4) ℝ (Tuples n))
    {K : Set (Tuples n)} (hX : X ∈ interior K) :
    ∃ (E : Eucl (n*4) ≃L[ℝ] Tuples n) (a : Tuples n) (r : ℝ), 0 < r ∧
      (∀ i, E (EuclideanSpace.single i 1) = r • b (finProdFinEquiv.symm i)) ∧
      (fun y => E y+a) '' OSWCellCutoff.outerCube (n*4) ⊆ K ∧
      X ∈ (fun y => E y+a) '' OSWCellCutoff.innerCube (n*4) := by
  let d := n*4
  let U : Eucl d ≃L[ℝ] Tuples n :=
    ((PiLp.basisFun 2 ℝ (Fin d)).equiv b finProdFinEquiv.symm).toContinuousLinearEquiv
  obtain ⟨ε,hε,hεK⟩ := Metric.isOpen_iff.mp isOpen_interior X hX
  let c : Eucl d := WithLp.toLp 2 (fun _ => (1/2:ℝ))
  have hc : c ∈ OSWCellCutoff.innerCube d := by
    intro i
    change |10*(1/2:ℝ)-5| < 1
    norm_num
  have hc' (y : Eucl d) (hy : y ∈ OSWCellCutoff.outerCube d) : y-c ∈ (fun y : Eucl d => y-c) '' OSWCellCutoff.outerCube d :=
    ⟨y,hy,rfl⟩
  have hbounded : Bornology.IsBounded ((fun y : Eucl d => y-c) '' OSWCellCutoff.outerCube d) :=
    ((OSWCellCutoff.outerCube_compact d).image (continuous_id.sub continuous_const)).isBounded
  obtain ⟨ρ,hρ⟩ := hbounded.subset_closedBall (0 : Eucl d)
  let B := (1+‖U.toContinuousLinearMap‖)*(1+max 0 ρ)
  have hB : 0 < B := by dsimp only [B]; positivity
  let r := ε/(2*B)
  have hr : 0 < r := by dsimp [r]; positivity
  let S : Eucl d ≃L[ℝ] Eucl d := (LinearEquiv.smulOfNeZero ℝ (Eucl d) r hr.ne').toContinuousLinearEquiv
  let E := S.trans U
  let a := X-E c
  have hE (y : Eucl d) : E y = r • U y := by
    change U (r • y) = _
    rw [map_smul]
  refine ⟨E,a,r,hr,fun i => ?_,?_ ,?_⟩
  · rw [hE]
    change r • ((PiLp.basisFun 2 ℝ (Fin d)).equiv b finProdFinEquiv.symm)
        (EuclideanSpace.single i 1) = _
    have he : EuclideanSpace.single i (1:ℝ) = PiLp.basisFun 2 ℝ (Fin d) i := by
      rw [PiLp.basisFun_apply]
    rw [he, Basis.equiv_apply]
  · rintro _ ⟨y,hy,rfl⟩
    apply interior_subset
    apply hεK
    rw [Metric.mem_ball,dist_eq_norm]
    have he : E y+a-X = E (y-c) := by dsimp only [a]; rw [map_sub]; abel
    rw [he,hE,norm_smul,Real.norm_of_nonneg hr.le]
    have hn : ‖y-c‖ ≤ ρ := by simpa only [Metric.mem_closedBall,dist_zero_right] using hρ (hc' y hy)
    have hU : ‖U (y-c)‖ ≤ ‖U.toContinuousLinearMap‖ * ‖y-c‖ :=
      U.toContinuousLinearMap.le_opNorm _
    have hsmall : ‖U (y-c)‖ ≤ B := by
      apply hU.trans
      dsimp only [B]
      exact mul_le_mul (by linarith) (hn.trans (by linarith [le_max_right 0 ρ]))
        (norm_nonneg _) (by positivity)
    apply (mul_le_mul_of_nonneg_left hsmall hr.le).trans_lt
    dsimp only [r]
    have he' : ε/(2*B)*B = ε/2 := by field_simp
    rw [he']
    linarith
  · refine ⟨c,hc,?_⟩
    dsimp only [a]
    abel

#print axioms suffix_cell_inside
end OSWForwardAtlas
namespace OSWForwardAtlas
open Set Filter MeasureTheory LineDeriv Module
open scoped ContDiff Topology BigOperators SchwartzMap NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWCellCutoff OSWActualAnalyticSeed

/-- At every strict absolute ordering point the original corrected OS
distribution, not only its separated products, is an analytic density
in a physical affine chart. The integration is the actual normalized
Lebesgue measure in that chart. -/
theorem corrected_OS_analytic_absolute_germ {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (hn : 0 < n) (X : Tuples n) (hX : strictChronological X) :
    ∃ (E : Eucl (n*4) ≃L[ℝ] Tuples n) (a : Tuples n) (g : Eucl (n*4) → ℂ),
      Continuous g ∧ AnalyticOnNhd ℝ g (innerCube (n*4)) ∧
      X ∈ (fun y => E y+a) '' innerCube (n*4) ∧
      ∀ φ : Test n, tsupport (φ : Tuples n → ℂ) ⊆ (fun y => E y+a) '' innerCube (n*4) →
        F n (fun _ => PUnit.unit) φ = ∫ y, g y * φ (E y+a) := by
  classical
  obtain ⟨b,K,A,P,_,hXK,hA,hP,hbound⟩ := corrected_all_suffix_Cauchy h X hX
  obtain ⟨E,a,r,hr,hE,hCell,hXCell⟩ := suffix_cell_inside X b hXK
  let d := n*4
  let B : 𝓢(Eucl d,ℂ) →L[ℂ] Test n := coordinatePull E.symm (-E.symm a)
  let T := (F n (fun _ => PUnit.unit)).comp B
  let Q := P.comp B.toLinearMap
  obtain ⟨I,M,_,hM⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (Eucl d) ℂ) Q (hP.comp B.continuous)
  let s := max (I.sup Prod.fst) (I.sup Prod.snd)
  have hQ (f : 𝓢(Eucl d,ℂ)) (U : ℝ) (hU : 0 ≤ U)
      (hU' : ∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l f ≤ U) : P (B f) ≤ (M:ℝ)*U := by
    apply (hM f).trans
    change (M:ℝ) * (I.sup (schwartzSeminormFamily ℂ (Eucl d) ℂ)) f ≤ _
    apply mul_le_mul_of_nonneg_left _ M.property
    apply Seminorm.finset_sup_apply_le hU
    intro i hi
    exact hU' i.1 ((Finset.le_sup (f := Prod.fst) hi).trans (le_max_left _ _))
      i.2 ((Finset.le_sup (f := Prod.snd) hi).trans (le_max_right _ _))
  have hSupp (f : 𝓢(Eucl d,ℂ)) (hf : tsupport (f : Eucl d → ℂ) ⊆ outerCube d) :
      tsupport (B f : Tuples n → ℂ) ⊆ K := by
    change tsupport (coordinatePull E.symm (-E.symm a) f : Tuples n → ℂ) ⊆ K
    rw [coordinatePull_tsupport]
    intro x hx
    apply hCell
    refine ⟨E.symm x + -E.symm a,hf hx,?_⟩
    simp only [map_add,map_neg,ContinuousLinearEquiv.apply_symm_apply,neg_add_cancel_right]
  have hT (i : Fin d) (f : 𝓢(Eucl d,ℂ)) (q : ℕ) (U : ℝ)
      (hf : tsupport (f : Eucl d → ℂ) ⊆ outerCube d)
      (hU : 0 ≤ U) (hU' : ∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l f ≤ U) :
      ‖T (((fun g : 𝓢(Eucl d,ℂ) => ∂_{EuclideanSpace.single i (1:ℝ)} g)^[q]) f)‖ ≤
        (M:ℝ)*(r*A)^q*(q.factorial : ℝ)*U := by
    let v : Eucl d := EuclideanSpace.single i 1
    have he : B (((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[q]) f) =
        (r:ℂ)^q • (((fun g : Test n => ∂_{b (finProdFinEquiv.symm i)} g)^[q]) (B f)) := by
      have he₀ := direction_affinePull E.symm (-E.symm a) (E v) f q
      rw [ContinuousLinearEquiv.symm_apply_apply] at he₀
      change (((fun g : Test n => ∂_{E v} g)^[q]) (B f)) =
         B (((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[q]) f) at he₀
      rw [← he₀,hE,direction_scale]
    change ‖F n (fun _ => PUnit.unit) (B (((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[q]) f))‖ ≤ _
    rw [he,map_smul,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
    calc
      _ ≤ r^q*((q.factorial:ℝ)*P (B f)*A^q) :=
        mul_le_mul_of_nonneg_left (hbound _ _ _ (hSupp f hf)) (by positivity)
      _ ≤ r^q*((q.factorial:ℝ)*((M:ℝ)*U)*A^q) := by
        gcongr
        exact hQ f U hU hU'
      _ = _ := by rw [mul_pow]; ring
  have hT₀ (f : 𝓢(Eucl d,ℂ)) (U : ℝ) (hf : tsupport (f : Eucl d → ℂ) ⊆ outerCube d)
      (hU : 0 ≤ U) (hU' : ∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l f ≤ U) :
      ‖T f‖ ≤ (M:ℝ)*U := by
    let i : Fin d := ⟨0,by dsimp only [d]; omega⟩
    simpa only [Function.iterate_zero,id_eq,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one]
      using hT i f 0 U hf hU hU'
  have hRA : 0 < r*A := mul_pos hr (lt_of_lt_of_le zero_lt_one hA)
  obtain ⟨g,hg,hag,hRepr⟩ := analytic_cell_from_directional_bounds T s (r*A) M hRA M.property hT hT₀
  refine ⟨E,a,g,hg,hag,hXCell,fun φ hφ => ?_⟩
  let f := coordinatePull E a φ
  have hf : tsupport (f : Eucl d → ℂ) ⊆ innerCube d := by
    change tsupport (coordinatePull E a φ : Eucl d → ℂ) ⊆ innerCube d
    rw [coordinatePull_tsupport]
    intro y hy
    obtain ⟨z,hz,he⟩ := hφ hy
    have hz' : z = y := E.injective (add_right_cancel he)
    exact hz' ▸ hz
  have hcalc := hRepr f hf
  change F n (fun _ => PUnit.unit) (coordinatePull E.symm (-E.symm a) (coordinatePull E a φ)) =
    ∫ y, g y * coordinatePull E a φ y at hcalc
  simpa only [coordinatePull_inverse,coordinatePull_apply] using hcalc

#print axioms corrected_OS_analytic_absolute_germ
end OSWForwardAtlas
open Set Filter MeasureTheory
open scoped Topology BigOperators SchwartzMap ContDiff
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

namespace OSWAbsoluteNormalization

/-- An analytic chart representative is assigned its genuine density in
the fixed Euclidean coordinates, including its exact inverse absolute
Jacobian. No additional translation-invariance axiom is used. -/
theorem affine_density_exact {d : ℕ} (L : Eucl d ≃L[ℝ] Eucl d) (a : Eucl d)
    (g : Eucl d → ℂ) (hg : Continuous g) {U : Set (Eucl d)}
    (ha : AnalyticOnNhd ℝ g U) :
    let J := fun x => L x+a
    let k := fun x => (|(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| : ℝ) • g (L.symm (x-a))
    Continuous k ∧ AnalyticOnNhd ℝ k (J '' U) ∧
      ∀ f : Eucl d → ℂ, Continuous f → (∫ y, g y*f (J y)) = ∫ x, k x*f x := by
  intro J k
  have hD : LinearMap.det L.toLinearEquiv.toLinearMap ≠ 0 := by
    have he : L.symm.toLinearEquiv.toLinearMap.comp L.toLinearEquiv.toLinearMap = LinearMap.id := by
      ext1 x
      exact L.symm_apply_apply x
    have hd := congrArg LinearMap.det he
    rw [LinearMap.det_comp,LinearMap.det_id] at hd
    intro hn
    rw [hn,mul_zero] at hd
    exact zero_ne_one hd
  let c := |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹|
  let P := fun x => L.symm (x-a)
  have hP : Continuous P := L.symm.continuous.comp (continuous_id.sub continuous_const)
  have hJ : Continuous J := L.continuous.add continuous_const
  have hc : 0 ≤ c := abs_nonneg _
  have hPInv (y : Eucl d) : P (J y) = y := by
    change L.symm (L y+a-a) = y
    rw [add_sub_cancel_right,L.symm_apply_apply]
  refine ⟨(show Continuous (fun x => c • g (P x)) from
    (hg.comp hP).const_smul c), ?_, fun f hf => ?_⟩
  · rintro x ⟨y,hy,rfl⟩
    have hP' : AnalyticAt ℝ P (J y) :=
      (L.symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
    have hG : AnalyticAt ℝ g (P (J y)) := by rw [hPInv]; exact ha y hy
    have hC : AnalyticAt ℝ (fun _ : Eucl d => c) (J y) := analyticAt_const
    exact hC.smul (hG.comp hP')
  · have hMap : Measure.map J (volume : Measure (Eucl d)) = ENNReal.ofReal c • volume := by
      have hM : Measure.map L (volume : Measure (Eucl d)) = ENNReal.ofReal c • volume :=
        Measure.map_linearMap_addHaar_eq_smul_addHaar volume hD
      let Ad := fun x : Eucl d => x+a
      have hAd : Continuous Ad := continuous_id.add continuous_const
      change Measure.map (Ad ∘ L) _ = _
      rw [← Measure.map_map hAd.measurable L.continuous.measurable, hM,
        Measure.map_smul _ hAd.measurable.aemeasurable]
      dsimp only [Ad]
      rw [map_add_right_eq_self]
    let fG := fun z => g (P z)*f z
    have hInt : (∫ z, fG z ∂(Measure.map J volume)) = ∫ y, fG (J y) :=
      integral_map hJ.measurable.aemeasurable ((hg.comp hP).mul hf).aestronglyMeasurable
    rw [hMap,integral_smul_measure,ENNReal.toReal_ofReal hc] at hInt
    have hmain : (∫ y, fG (J y)) = ∫ y, g y*f (J y) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by dsimp only [fG]; rw [hPInv]
    rw [hmain] at hInt
    rw [← hInt, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with x
    change c • (g (P x)*f x) = (c • g (P x))*f x
    exact (smul_mul_assoc c _ _).symm

#print axioms affine_density_exact

end OSWAbsoluteNormalization
namespace OSWAbsoluteNormalization
open Set Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWForwardAtlas OSWCellCutoff OSWRotatedCut

/-- Fix one Euclidean volume normalization for every absolute chart. -/
def canonicalAbsoluteCoords (n : ℕ) : Tuples n ≃L[ℝ] Eucl (n*4) :=
  (flat n).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv).toContinuousLinearEquiv

def canonicalAbsoluteDistribution (F : ScalarFamily) (n : ℕ) : 𝓢(Eucl (n*4),ℂ) →L[ℂ] ℂ :=
  (F n (fun _ => PUnit.unit)).comp (coordinatePull (canonicalAbsoluteCoords n) 0)

/-- Local analytic reconstruction of the original corrected distribution
on one fixed Euclidean reference measure. In overlapping rotated cut
charts the coordinate densities now agree on the nose after the exact
Jacobian correction, by uniqueness of a continuous tested density. -/
theorem canonical_OS_analytic_germ {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (hn : 0 < n) (x : Eucl (n*4))
    (hx : strictChronological ((canonicalAbsoluteCoords n).symm x)) :
    ∃ (U : Set (Eucl (n*4))) (g : Eucl (n*4) → ℂ), IsOpen U ∧ x ∈ U ∧ Continuous g ∧
      AnalyticOnNhd ℝ g U ∧ ∀ f : 𝓢(Eucl (n*4),ℂ), tsupport (f : Eucl (n*4) → ℂ) ⊆ U →
        canonicalAbsoluteDistribution F n f = ∫ y, g y*f y := by
  let Q := canonicalAbsoluteCoords n
  obtain ⟨E,a,g,hg,ha,hx',hRepr⟩ := corrected_OS_analytic_absolute_germ h hn (Q.symm x) hx
  let L := E.trans Q
  let a' := Q a
  let J := fun y => L y+a'
  let V := J '' innerCube (n*4)
  let k := fun y => (|(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| : ℝ) • g (L.symm (y-a'))
  have hJ (y) : J y = Q (E y+a) := (map_add Q _ _).symm
  obtain ⟨hk,ha',hInt⟩ := affine_density_exact L a' g hg ha
  have hV : IsOpen V :=
    ((L.toHomeomorph.trans (Homeomorph.addRight a')).isOpenMap _ (innerCube_open (n*4)))
  have hxV : x ∈ V := by
    obtain ⟨y,hy,he⟩ := hx'
    change E y+a = Q.symm x at he
    exact ⟨y,hy,by rw [hJ,he,Q.apply_symm_apply]⟩
  refine ⟨V,k,hV,hxV,hk,ha',fun f hf => ?_⟩
  have hSupp : tsupport (coordinatePull Q 0 f : Tuples n → ℂ) ⊆ (fun y => E y+a) '' innerCube (n*4) := by
    rw [coordinatePull_tsupport]
    intro y hy
    have hy' : Q y ∈ tsupport (f : Eucl (n*4) → ℂ) := by simpa only [mem_preimage,add_zero] using hy
    obtain ⟨z,hz,he⟩ := hf hy'
    exact ⟨z,hz,Q.injective ((hJ z).symm.trans he)⟩
  calc
    _ = ∫ y, g y * coordinatePull Q 0 f (E y+a) := hRepr _ hSupp
    _ = ∫ y, g y * f (J y) := by simp only [coordinatePull_apply,add_zero,hJ]
    _ = _ := hInt f f.continuous

#print axioms canonical_OS_analytic_germ
end OSWAbsoluteNormalization
namespace OSWAbsoluteNormalization
open Set Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut

def canonicalChronological (n : ℕ) : Set (Eucl (n*4)) :=
  (canonicalAbsoluteCoords n).symm ⁻¹' {x | strictChronological x}

theorem canonicalChronological_isOpen (n : ℕ) : IsOpen (canonicalChronological n) :=
  (strictChronological_open n).preimage (canonicalAbsoluteCoords n).symm.continuous

/-- The uniquely normalized local representatives agree on intersections.
They therefore define one analytic function on the entire strictly
chronological chamber, representing the distribution in every
neighbourhood there. -/
theorem canonical_OS_analytic_chamber {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (hn : 0 < n) :
    ∃ g : Eucl (n*4) → ℂ, AnalyticOnNhd ℝ g (canonicalChronological n) ∧
      ∀ x ∈ canonicalChronological n, ∃ U : Set (Eucl (n*4)),
        IsOpen U ∧ x ∈ U ∧ U ⊆ canonicalChronological n ∧
        ∀ f : 𝓢(Eucl (n*4),ℂ), tsupport (f : Eucl (n*4) → ℂ) ⊆ U →
          canonicalAbsoluteDistribution F n f = ∫ y, g y*f y := by
  classical
  let O := canonicalChronological n
  let T := canonicalAbsoluteDistribution F n
  choose U u hU hUx hu ha hlo using fun x : O => canonical_OS_analytic_germ h hn x.val x.property
  let g := fun x : Eucl (n*4) => if hx : x ∈ O then u ⟨x,hx⟩ x else 0
  have hAgree (x : O) : EqOn (u x) g (U x ∩ O) := by
    intro y hy
    obtain ⟨hyx,hyO⟩ := hy
    let z : O := ⟨y,hyO⟩
    change u x y = dite (y ∈ O) _ _
    rw [dite_eq_left hyO]
    change u x y = u z y
    have he := continuous_representatives_eqOn ((hU x).inter (hU z)) (hu x) (hu z)
      (fun f _ hf => (hlo x f (hf.trans inter_subset_left)).symm.trans
        (hlo z f (hf.trans inter_subset_right)))
    exact he ⟨hyx,hUx z⟩
  refine ⟨g,fun x hx => ?_,fun x hx => ?_⟩
  · let z : O := ⟨x,hx⟩
    have h₁ : x ∈ U z := hUx z
    have h₂ : AnalyticAt ℝ (u z) x := ha z x h₁
    exact h₂.congr ((hAgree z).eventuallyEq_of_mem
      (((hU z).inter (canonicalChronological_isOpen n)).mem_nhds ⟨h₁,hx⟩))
  · let z : O := ⟨x,hx⟩
    refine ⟨U z ∩ O,(hU z).inter (canonicalChronological_isOpen n),⟨hUx z,hx⟩,inter_subset_right,
      fun f hf => ?_⟩
    change T f = _
    rw [hlo z f (hf.trans inter_subset_left)]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ U z ∩ O
    · rw [hAgree z hy]
    · have h0 : f y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hf h))
      simp only [h0,mul_zero]

#print axioms canonical_OS_analytic_chamber
end OSWAbsoluteNormalization
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

/-- Apply the actual OS II coordinate-weighted supremum norm to a test with
a radius bound and quantitative Fréchet jets; no continuity-to-seminorm
existence theorem or unspecified derivative order is involved. -/
theorem osGrowthNorm_compact_jet_envelope {n k : ℕ} (f : Test n)
    (R B : ℝ) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hs : ∀ x ∈ tsupport (f : Tuples n → ℂ), ‖x‖ ≤ R)
    (hD : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (f : Tuples n → ℂ) x‖ ≤ B^j) :
    osGrowthNorm k f ≤ (((n:ℝ)+1)*R*B)^k := by
  change sSup _ ≤ _
  apply csSup_le
  · exact ⟨_,0,Nat.zero_le k,0,Fin.elim0,rfl⟩
  · rintro _ ⟨j,hj,x,w,rfl⟩
    by_cases hx : x ∈ tsupport (f : Tuples n → ℂ)
    · have hw : osWeight k x ≤ (((n:ℝ)+1)*R)^k := by
        unfold osWeight
        apply pow_le_pow_left₀ (Real.sqrt_nonneg _) _ k
        apply (Real.sqrt_le_left (by positivity)).2
        have hh : (∑ a : Fin n, ‖x a‖^2) ≤ (n:ℝ)*R^2 := by
          calc
            _ ≤ ∑ _a : Fin n, R^2 := Finset.sum_le_sum (fun a _ =>
              pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x a).trans (hs x hx)) 2)
            _ = _ := by simp [nsmul_eq_mul]
        have hR2 : 1 ≤ R^2 := one_le_pow₀ hR
        have hnR : (n:ℝ)*R^2 ≤ ((n:ℝ)+1)^2*R^2 - R^2 := by
          calc
            _ ≤ (((n:ℝ)+1)^2-1)*R^2 :=
              mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
            _ = _ := by ring
        rw [mul_pow]
        linarith
      have hn : ‖iteratedFDeriv ℝ j (f : Tuples n → ℂ) x
          (fun i => coordinateAxis (w i))‖ ≤ B^k := by
        apply ((iteratedFDeriv ℝ j (f : Tuples n → ℂ) x).le_opNorm _).trans
        apply le_trans _ ((hD j hj x).trans (pow_le_pow_right₀ hB hj))
        apply mul_le_of_le_one_right (norm_nonneg _)
        simpa using Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin j => (1:ℝ))
          (fun _ _ => norm_nonneg _) (fun i _ => norm_coordinateAxis_le (w i))
      simpa only [mul_pow] using mul_le_mul hw hn (by positivity) (by positivity)
    · have he : iteratedFDeriv ℝ j (f : Tuples n → ℂ) x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_iteratedFDeriv_subset _ h))
      rw [he,zero_apply,norm_zero,mul_zero]
      positivity

private def leftCutOp (m n : ℕ) : Tuples (m+n) →L[ℝ] Tuples m :=
  ContinuousLinearMap.pi fun i => timeFlip.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (Fin.castAdd n i.rev))

private def rightCutOp (m n : ℕ) : Tuples (m+n) →L[ℝ] Tuples n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd m i)

private theorem leftCutOp_norm (m n : ℕ) : ‖leftCutOp m n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  change ‖timeFlip (x (Fin.castAdd n i.rev))‖ ≤ ‖x‖
  rw [LinearIsometryEquiv.norm_map]
  exact norm_le_pi_norm x _

private theorem rightCutOp_norm (m n : ℕ) : ‖rightCutOp m n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  exact norm_le_pi_norm x (Fin.natAdd m i)

private theorem cut_norm_jet {E G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ G] (L : E →L[ℝ] G) (hL : ‖L‖ ≤ 1)
    (f : 𝓢(G,ℂ)) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k ((f : G → ℂ) ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k (f : G → ℂ) (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right (f := (f : G → ℂ)) f.smooth' x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

theorem reflected_pair_jet_envelope {m n k : ℕ} (a : Test m) (b : Test n) (B D : ℝ)
    (hB : 0 ≤ B) (_hD : 0 ≤ D)
    (ha : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (a : Tuples m → ℂ) x‖ ≤ B^j)
    (hb : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (b : Tuples n → ℂ) x‖ ≤ D^j) :
    ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (reflectedTestPair timeFlip a b :
      Tuples (m+n) → ℂ) x‖ ≤ (B+D)^j := by
  intro j hj x
  let f := (a : Tuples m → ℂ) ∘ leftCutOp m n
  let g := (b : Tuples n → ℂ) ∘ rightCutOp m n
  let F := Complex.conjLIE ∘ f
  have hf : ContDiff ℝ ∞ f := a.smooth'.comp (leftCutOp m n).contDiff
  have hg : ContDiff ℝ ∞ g := b.smooth'.comp (rightCutOp m n).contDiff
  have hF : ContDiff ℝ ∞ F := Complex.conjCLE.contDiff.comp hf
  have hleft (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i F x‖ ≤ B^i := by
    change ‖iteratedFDeriv ℝ i (Complex.conjLIE ∘ f) x‖ ≤ _
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
    exact (cut_norm_jet _ (leftCutOp_norm m n) a _ _).trans (ha i hi _)
  have hright (i : ℕ) (hi : i ≤ k) : ‖iteratedFDeriv ℝ i g x‖ ≤ D^i :=
    (cut_norm_jet _ (rightCutOp_norm m n) b _ _).trans (hb i hi _)
  have he : (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ) = fun x => F x*g x := by
    funext x
    rw [reflectedTestPair_apply]
    rfl
  rw [he]
  apply (norm_iteratedFDeriv_mul_le hF hg x (by simp)).trans
  rw [add_pow]
  apply Finset.sum_le_sum
  intro i hi
  have hle : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  rw [mul_comm (B^i * D^(j-i)),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hleft i (hle.trans hj)) (hright (j-i) ((Nat.sub_le _ _).trans hj))
      (norm_nonneg _) (pow_nonneg hB i)) (by positivity)

theorem reflected_pair_radial_support {m n : ℕ} (a : Test m) (b : Test n) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ x ∈ tsupport (a : Tuples m → ℂ), ‖x‖ ≤ R)
    (hb : ∀ x ∈ tsupport (b : Tuples n → ℂ), ‖x‖ ≤ R) :
    ∀ x ∈ tsupport (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ), ‖x‖ ≤ R := by
  suffices tsupport (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ) ⊆ Metric.closedBall 0 R by
    intro x hx
    simpa only [Metric.mem_closedBall,dist_zero_right] using this hx
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hV : (reflectedTestPair timeFlip a b) x ≠ 0 := hx
  rw [reflectedTestPair_apply,mul_ne_zero_iff] at hV
  have hL : ‖(cutL x : Tuples m)‖ ≤ R :=
    ha _ (subset_tsupport a (fun h => hV.1 (by
      change star (a (cutL x : Tuples m)) = 0
      rw [h,star_zero])))
  have hR' : ‖(cutR x : Tuples n)‖ ≤ R := hb _ (subset_tsupport b hV.2)
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hR]
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have he := (norm_le_pi_norm (cutL x : Tuples m) j.rev).trans hL
    simpa only [cutL,Fin.rev_rev,LinearIsometryEquiv.norm_map] using he
  · exact (norm_le_pi_norm (cutR x : Tuples n) j).trans hR'

/-- The genuine diagonal Gram datum can be tested with quantitative masks
at an arbitrary degree. This is the E0′ input to the explicit mode bound. -/
theorem reflected_pair_growth_envelope {m n k : ℕ} (a : Test m) (b : Test n) (R B D : ℝ)
    (hR : 1 ≤ R) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (hsa : ∀ x ∈ tsupport (a : Tuples m → ℂ), ‖x‖ ≤ R)
    (hsb : ∀ x ∈ tsupport (b : Tuples n → ℂ), ‖x‖ ≤ R)
    (ha : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (a : Tuples m → ℂ) x‖ ≤ B^j)
    (hb : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (b : Tuples n → ℂ) x‖ ≤ D^j) :
    osGrowthNorm k (reflectedTestPair timeFlip a b) ≤
      ((((m+n:ℕ):ℝ)+1)*R*(B+D))^k :=
  osGrowthNorm_compact_jet_envelope _ R (B+D) hR (by linarith)
    (reflected_pair_radial_support a b (by positivity) hsa hsb)
    (reflected_pair_jet_envelope a b B D (by positivity) (by positivity) ha hb)

#print axioms reflected_pair_growth_envelope

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
noncomputable section

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

open Cut.Wick

/-- The exact E0′ factor controls the true Hilbert norm on every positive
word, including cutoff/oscillatory words and arbitrary degree. -/
theorem CorrectedScalarOSAxioms.quantized_word_linear_growth {F : ScalarFamily}
    (h : CorrectedScalarOSAxioms F) :
    ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
      ∀ p : PositiveWord PUnit,
        ‖FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial p)‖^2 ≤
          A * ((p.degree + p.degree).factorial : ℝ)^b *
            osGrowthNorm ((p.degree + p.degree)*s)
              (reflectedTestPair timeFlip p.test p.test) := by
  obtain ⟨s,A,b,hs,hA,hb,hbound⟩ := h.linear_growth
  refine ⟨s,A,b,hs,hA,hb,fun p => ?_⟩
  let Q := FormDomain.quantize (schwingerForm F h.reflected)
  have hdiag : inner ℂ (Q (wordPolynomial p)) (Q (wordPolynomial p)) =
      F (p.degree+p.degree) (reflectedLabels p p) (reflectedTestPair timeFlip p.test p.test) := by
    rw [FormDomain.inner_quantize]
    change schwingerPair F (wordPolynomial p) (wordPolynomial p) = _
    simp only [wordPolynomial, schwingerPair, realizePolynomial_single, one_smul, star_star]
    rfl
  have hw := hbound (p.degree+p.degree) (reflectedLabels p p) _
    (reflectedTestPair_collisionFlat p.future p.future)
  rw [← hdiag, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hw
  exact hw

#print axioms CorrectedScalarOSAxioms.quantized_word_linear_growth

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open ComplexOrder Wick

private theorem actual_mode_apply {n : ℕ} (a : Test n) (w : Flat n) (x : Tuples n) :
    physicalMode a w x = phase w (flat n x) * a x := by
  simp only [physicalMode, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    maskedPhase_apply, ContinuousLinearEquiv.symm_apply_apply]

private theorem support_actual_mode {n : ℕ} (a : Test n) (w : Flat n) :
    tsupport (physicalMode a w : Tuples n → ℂ) ⊆ tsupport (a : Tuples n → ℂ) := by
  rw [show (physicalMode a w : Tuples n → ℂ) = (phase w ∘ flat n) * a from funext (actual_mode_apply a w)]
  exact tsupport_mul_subset_right

/-- Quantitative version of the layout equivalence from the sup norm on
absolute slots to the Euclidean coordinate norm. -/
theorem flat_layout_norm_le (n : ℕ) : ‖(flat n).toContinuousLinearMap‖ ≤ ((n*4:ℕ):ℝ)+1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖flat n x‖ ≤ _
  rw [PiLp.norm_eq_of_L2]
  apply (Real.sqrt_le_left (by positivity)).2
  have h (i : Fin n × Fin 4) : ‖flat n x i‖ ≤ ‖x‖ := by
    change ‖x i.1 i.2‖ ≤ _
    exact (PiLp.norm_apply_le (x i.1) i.2).trans (norm_le_pi_norm x i.1)
  calc
    _ ≤ ∑ _i : Fin n × Fin 4, ‖x‖^2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    _ = ((n*4:ℕ):ℝ)*‖x‖^2 := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem actual_mode_jet_envelope {n k : ℕ} (a : Test n) (w : Flat n) (B : ℝ)
    (_hB : 0 ≤ B) (hD : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (a : Tuples n → ℂ) x‖ ≤ B^j) :
    ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (physicalMode a w : Tuples n → ℂ) x‖ ≤
      (B + 2*Real.pi*‖w‖*((n:ℝ)*4+1))^j := by
  let f := phase w ∘ flat n
  let L := (flat n).toContinuousLinearMap
  let D := 2*Real.pi*‖w‖*((n:ℝ)*4+1)
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hf : ContDiff ℝ ∞ f := (phase_smooth w).comp L.contDiff
  have hjet (j : ℕ) (x : Tuples n) : ‖iteratedFDeriv ℝ j f x‖ ≤ D^j := by
    change ‖iteratedFDeriv ℝ j (phase w ∘ L) x‖ ≤ _
    rw [L.iteratedFDeriv_comp_right (phase_smooth w) x (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    dsimp only [D]
    rw [mul_pow]
    exact mul_le_mul (phase_derivative_le _ _ _) (pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [L,Nat.cast_mul,Nat.cast_ofNat] using flat_layout_norm_le n) j)
      (pow_nonneg (norm_nonneg L) _) (by positivity)
  intro j hj x
  have he : (physicalMode a w : Tuples n → ℂ) = fun x => f x*a x := funext (actual_mode_apply a w)
  rw [he]
  apply (norm_iteratedFDeriv_mul_le hf a.smooth' x (by simp)).trans
  change _ ≤ (B+D)^j
  rw [add_comm B D,add_pow]
  apply Finset.sum_le_sum
  intro i hi
  have hle : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
  rw [mul_comm (D^i * B^(j-i)),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hjet i x) (hD (j-i) ((Nat.sub_le _ _).trans hj) x)
      (norm_nonneg _) (pow_nonneg hD₀ _)) (by positivity)

/-- A fixed-frequency diagonal vector for the actual Wilson/OS Hilbert
space, with E0′ controlling its entire squared norm at order 2 n s. -/
theorem corrected_quantized_mode_explicit {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) :
    ∃ (s : ℕ) (A b : ℝ), 0 < s ∧ 0 < A ∧ 0 ≤ b ∧
      ∀ {n : ℕ} (a : Test n) (w : Flat n) (R B : ℝ),
        1 ≤ R → 1 ≤ B → (∀ x ∈ tsupport (a : Tuples n → ℂ), ‖x‖ ≤ R) →
        (∀ j ≤ (n+n)*s, ∀ x, ‖iteratedFDeriv ℝ j (a : Tuples n → ℂ) x‖ ≤ B^j) →
        ∀ p : PositiveWord PUnit, ∀ hn : p.degree = n, hn ▸ p.test = physicalMode a w →
          ‖FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial p)‖ ≤
            Real.sqrt (A*((n+n).factorial : ℝ)^b) *
              ((((n+n:ℕ):ℝ)+1)*R*(2*(B+2*Real.pi*‖w‖*((n:ℝ)*4+1))))^(n*s) := by
  obtain ⟨s,A,b,hs,hA,hb,hq⟩ := h.quantized_word_linear_growth
  refine ⟨s,A,b,hs,hA,hb,fun {n} a w R B hR hB hS hjet p hp ht => ?_⟩
  subst n
  have ht' : p.test = physicalMode a w := ht
  let D := B+2*Real.pi*‖w‖*((p.degree:ℝ)*4+1)
  let U := ((((p.degree+p.degree:ℕ):ℝ)+1)*R*(2*D))
  have hD : 1 ≤ D := by
    dsimp [D]
    exact hB.trans (le_add_of_nonneg_right (by positivity))
  have ha : ∀ x ∈ tsupport (physicalMode a w : Tuples p.degree → ℂ), ‖x‖ ≤ R :=
    fun x hx => hS x (support_actual_mode a w hx)
  have hj := actual_mode_jet_envelope a w B (show 0 ≤ B by linarith) hjet
  have hOS : osGrowthNorm ((p.degree+p.degree)*s) (reflectedTestPair timeFlip p.test p.test) ≤
      U^((p.degree+p.degree)*s) := by
    rw [ht',show U = ((((p.degree+p.degree:ℕ):ℝ)+1)*R*(D+D)) by dsimp only [U]; ring]
    exact reflected_pair_growth_envelope _ _ R D D hR hD hD ha ha hj hj
  apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ Real.sqrt (A*((p.degree+p.degree).factorial : ℝ)^b) *
    U^(p.degree*s) by positivity)).mp
  change _ ≤ (Real.sqrt (A*((p.degree+p.degree).factorial : ℝ)^b) * U^(p.degree*s))^2
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
    show (p.degree*s)*2 = (p.degree+p.degree)*s by ring]
  exact (hq p).trans (mul_le_mul_of_nonneg_left hOS (by positivity))

#print axioms corrected_quantized_mode_explicit

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
namespace OSWAbsoluteNormalization
open Set Filter LineDeriv
open scoped Topology ContDiff SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWCellCutoff OSWForwardAtlas

private theorem canonical_coord_apply {n : ℕ} (x : Tuples n) (i : Fin n) (j : Fin 4) :
    canonicalAbsoluteCoords n x (finProdFinEquiv (i,j)) = x i j := by
  change (flat n x) (finProdFinEquiv.symm (finProdFinEquiv (i,j))) = x i j
  rw [Equiv.symm_apply_apply]
  rfl

private theorem canonical_coord_norm {n : ℕ} (x : Tuples n) :
    ‖canonicalAbsoluteCoords n x‖ ≤ (((n*4:ℕ):ℝ)+1)*‖x‖ := by
  change ‖(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv) (flat n x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ((flat n).toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (flat_layout_norm_le n) (norm_nonneg x))

/-- A genuinely quantitative Schwartz mask on a physical absolute cube.
Its derivative order and radial size are explicit, and no anonymous
finite-order bound is used. -/
theorem exists_absolute_quantitative_mask {n : ℕ} (X : Tuples n) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ a : Test n, tsupport (a : Tuples n → ℂ) ⊆ Metric.closedBall X (8*ε) ∧
      EqOn (a : Tuples n → ℂ) (fun _ => 1) (Metric.ball X ε) ∧
      ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (a : Tuples n → ℂ) x‖ ≤
        (((n*4:ℕ):ℝ)*(((n*4:ℕ):ℝ)+1)*((N:ℝ)+1)/ε)^k := by
  let d := n*4
  obtain ⟨φ,hφS,hφP,hφD⟩ := exists_cell_cutoff d N
  let Q := canonicalAbsoluteCoords n
  let r := 1/(10*ε)
  have hr : 0 < r := by dsimp [r]; positivity
  let L : Tuples n ≃L[ℝ] Eucl d :=
    Q.trans ((LinearEquiv.smulOfNeZero ℝ (Eucl d) r hr.ne').toContinuousLinearEquiv)
  let c : Eucl d := WithLp.toLp 2 (fun _ => (1/2:ℝ))
  let b := c-L X
  let a := coordinatePull L b φ
  have hc (x : Tuples n) (i : Fin n) (j : Fin 4) :
      10*(L x+b) (finProdFinEquiv (i,j))-5 = (x-X) i j / ε := by
    have hL : L x+b = c+L (x-X) := by dsimp only [b]; rw [map_sub]; abel
    rw [hL]
    change 10*((1/2:ℝ)+r*Q (x-X) (finProdFinEquiv (i,j)))-5 = _
    rw [canonical_coord_apply]
    dsimp only [r]
    field_simp
    ring
  refine ⟨a,?_ ,?_ ,?_⟩
  · change tsupport (coordinatePull L b φ : Tuples n → ℂ) ⊆ _
    rw [coordinatePull_tsupport]
    intro x hx
    have hh := hφS hx
    rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [PiLp.norm_eq_of_L2]
    apply (Real.sqrt_le_left (by positivity)).2
    have hC (j : Fin 4) : ‖(x-X) i j‖ ≤ 4*ε := by
      have he := hh (finProdFinEquiv (i,j))
      rw [hc] at he
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hε] at *
      exact (div_le_iff₀ hε).1 he
    calc
      _ ≤ ∑ _j : Fin 4, (4*ε)^2 :=
        Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hC j) 2)
      _ = _ := by simp; ring
  · intro x hx
    rw [Metric.mem_ball,dist_eq_norm] at hx
    change coordinatePull L b φ x = 1
    rw [coordinatePull_apply]
    apply hφP
    intro i
    obtain ⟨⟨p,q⟩,rfl⟩ := finProdFinEquiv.surjective i
    rw [hc,abs_div,abs_of_pos hε,div_lt_one hε]
    exact (PiLp.norm_apply_le ((x-X) p) q).trans_lt ((norm_le_pi_norm (x-X) p).trans_lt hx)
  · intro k hk x
    have hL : ‖L.toContinuousLinearMap‖ ≤ r*((d:ℝ)+1) := by
      apply L.toContinuousLinearMap.opNorm_le_bound (by positivity)
      intro y
      change ‖r • Q y‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg hr.le,mul_assoc]
      exact mul_le_mul_of_nonneg_left (canonical_coord_norm y) hr.le
    have hφ : ContDiff ℝ ∞ (fun y => φ (y+b)) := φ.smooth'.comp (contDiff_id.add contDiff_const)
    have he : (a : Tuples n → ℂ) = (fun y => φ (y+b)) ∘ L.toContinuousLinearMap :=
      funext (coordinatePull_apply L b φ)
    rw [he,L.toContinuousLinearMap.iteratedFDeriv_comp_right hφ x (by simp),
      iteratedFDeriv_comp_add_right]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    refine (mul_le_mul (hφD k hk _) (pow_le_pow_left₀ (norm_nonneg _) hL _)
      (by positivity) (by positivity)).trans_eq ?_
    rw [← mul_pow]
    dsimp only [r,d]
    congr 1
    field_simp

/-- Positive-time windows with a uniform gap have explicit fixed masks
through the full degree required by E0′. -/
theorem exists_quantitative_positive_mask {n : ℕ} (X : Tuples n) {τ : ℝ} (hτ : 0 < τ)
    (h₁ : ∀ i, τ ≤ X i 0) (h₂ : ∀ i j, i < j → τ ≤ X j 0-X i 0) (N : ℕ) :
    ∃ a : Test n, tsupport (a : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x} ∧
      tsupport (a : Tuples n → ℂ) ⊆ Metric.closedBall X (τ/4) ∧
      EqOn (a : Tuples n → ℂ) (fun _ => 1) (Metric.ball X (τ/32)) ∧
      ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (a : Tuples n → ℂ) x‖ ≤
        (32*((n*4:ℕ):ℝ)*(((n*4:ℕ):ℝ)+1)*((N:ℝ)+1)/τ)^k := by
  obtain ⟨a,hs,hp,hD⟩ := exists_absolute_quantitative_mask X
    (show 0 < τ/32 by positivity) N
  have he : 8*(τ/32) = τ/4 := by ring
  rw [he] at hs
  refine ⟨a,?_ ,hs,hp,fun k hk x => ?_⟩
  · intro x hx
    have hnorm : ‖x-X‖ ≤ τ/4 := Metric.mem_closedBall.1 (hs hx)
    have hδ (i : Fin n) : |x i 0-X i 0| ≤ τ/4 :=
      (PiLp.norm_apply_le ((x-X) i) 0).trans ((norm_le_pi_norm (x-X) i).trans hnorm)
    constructor
    · intro i
      linarith [h₁ i,(abs_le.mp (hδ i)).1]
    · intro i j hij
      linarith [h₂ i j hij,(abs_le.mp (hδ i)).2,(abs_le.mp (hδ j)).1]
  · convert hD k hk x using 1
    congr 1
    field_simp

#print axioms exists_quantitative_positive_mask
end OSWAbsoluteNormalization
namespace OSWAbsoluteNormalization
open Set Filter LineDeriv
open scoped Topology ContDiff SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWCellCutoff OSWForwardAtlas

private theorem leftCut_sub_norm {m n : ℕ} (x X : Tuples (m+n)) :
    ‖(cutL x : Tuples m)-cutL X‖ ≤ ‖x-X‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  change ‖timeFlip (x (Fin.castAdd n i.rev)) - timeFlip (X (Fin.castAdd n i.rev))‖ ≤ _
  rw [← map_sub timeFlip,LinearIsometryEquiv.norm_map]
  exact norm_le_pi_norm (x-X) _

private theorem rightCut_sub_norm {m n : ℕ} (x X : Tuples (m+n)) :
    ‖(cutR x : Tuples n)-cutR X‖ ≤ ‖x-X‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact norm_le_pi_norm (x-X) (Fin.natAdd m i)

theorem reflected_pair_centred_support {m n : ℕ} (X : Tuples (m+n))
    (a : Test m) (b : Test n) {r : ℝ} (hr : 0 ≤ r)
    (ha : tsupport (a : Tuples m → ℂ) ⊆ Metric.closedBall (cutL X) r)
    (hb : tsupport (b : Tuples n → ℂ) ⊆ Metric.closedBall (cutR X) r) :
    tsupport (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ) ⊆ Metric.closedBall X r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hp : reflectedTestPair timeFlip a b x ≠ 0 := hx
  rw [reflectedTestPair_apply,mul_ne_zero_iff] at hp
  have hL : ‖(cutL x : Tuples m)-cutL X‖ ≤ r := by
    rw [← dist_eq_norm]
    apply ha (subset_tsupport a _)
    intro he
    apply hp.1
    change star (a (cutL x : Tuples m)) = 0
    rw [he,star_zero]
  have hR : ‖(cutR x : Tuples n)-cutR X‖ ≤ r := by
    rw [← dist_eq_norm]
    exact hb (subset_tsupport b hp.2)
  rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg hr]
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have hh := (norm_le_pi_norm ((cutL x : Tuples m)-cutL X) i.rev).trans hL
    change ‖timeFlip (x (Fin.castAdd n i.rev.rev))-timeFlip (X (Fin.castAdd n i.rev.rev))‖ ≤ r at hh
    change ‖x (Fin.castAdd n i)-X (Fin.castAdd n i)‖ ≤ r
    simpa only [Fin.rev_rev,← map_sub timeFlip,LinearIsometryEquiv.norm_map] using hh
  · exact (norm_le_pi_norm ((cutR x : Tuples n)-cutR X) i).trans hR

/-- The actual two reflected masks have one quantitative fundamental box.
Both masks use the full E0′ derivative orders chosen by the caller. -/
theorem calibrated_physical_cut_geometry {m n : ℕ} (Y : Tuples (m+n)) {τ : ℝ} (hτ : 0 < τ)
    (hL₁ : ∀ i : Fin m, τ ≤ cutL Y i 0)
    (hL₂ : ∀ i j : Fin m, i < j → τ ≤ cutL Y j 0-cutL Y i 0)
    (hR₁ : ∀ i : Fin n, τ ≤ cutR Y i 0)
    (hR₂ : ∀ i j : Fin n, i < j → τ ≤ cutR Y j 0-cutR Y i 0)
    (N₁ N₂ : ℕ) :
    let K := Metric.closedBall Y (τ/64)
    ∃ (a : Test m) (b : Test n)
      (L : Eucl ((m+n)*4) ≃L[ℝ] Eucl ((m+n)*4)) (α : Eucl ((m+n)*4)),
      (tsupport (a : Tuples m → ℂ) ⊆ {x | PositiveTimeChamber x}) ∧
      (tsupport (b : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x}) ∧
      (tsupport (a : Tuples m → ℂ) ⊆ Metric.closedBall (cutL Y) (τ/4)) ∧
      (tsupport (b : Tuples n → ℂ) ⊆ Metric.closedBall (cutR Y) (τ/4)) ∧
      (∀ j ≤ N₁, ∀ x, ‖iteratedFDeriv ℝ j (a : Tuples m → ℂ) x‖ ≤
        (32*((m*4:ℕ):ℝ)*(((m*4:ℕ):ℝ)+1)*((N₁:ℝ)+1)/τ)^j) ∧
      (∀ j ≤ N₂, ∀ x, ‖iteratedFDeriv ℝ j (b : Tuples n → ℂ) x‖ ≤
        (32*((n*4:ℕ):ℝ)*(((n*4:ℕ):ℝ)+1)*((N₂:ℝ)+1)/τ)^j) ∧
      (∀ x ∈ K, reflectedTestPair timeFlip a b x = 1) ∧
      (∀ x, L x = τ • x) ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ τ⁻¹ ∧
      {x | L x+α ∈ (canonicalAbsoluteCoords (m+n)) ''
        (K ∪ tsupport (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ))} ⊆
        {x | ∀ i, x i ∈ Ioo (0:ℝ) 1} := by
  intro K
  obtain ⟨a,ha,haS,haP,haJ⟩ := exists_quantitative_positive_mask (cutL Y) hτ hL₁ hL₂ N₁
  obtain ⟨b,hb,hbS,hbP,hbJ⟩ := exists_quantitative_positive_mask (cutR Y) hτ hR₁ hR₂ N₂
  let d := (m+n)*4
  let Q := canonicalAbsoluteCoords (m+n)
  let L : Eucl d ≃L[ℝ] Eucl d :=
    (LinearEquiv.smulOfNeZero ℝ (Eucl d) τ hτ.ne').toContinuousLinearEquiv
  let c : Eucl d := WithLp.toLp 2 (fun _ => (1/2:ℝ))
  let α := Q Y-L c
  refine ⟨a,b,L,α,ha,hb,haS,hbS,haJ,hbJ,?_ ,fun _ => rfl,?_ ,?_⟩
  · intro x hx
    have hxN : ‖x-Y‖ ≤ τ/64 := Metric.mem_closedBall.1 hx
    rw [reflectedTestPair_apply]
    have ha' : cutL x ∈ Metric.ball (cutL Y : Tuples m) (τ/32) := by
      rw [Metric.mem_ball,dist_eq_norm]
      exact (leftCut_sub_norm x Y).trans_lt (hxN.trans_lt (by linarith))
    have hb' : cutR x ∈ Metric.ball (cutR Y : Tuples n) (τ/32) := by
      rw [Metric.mem_ball,dist_eq_norm]
      exact (rightCut_sub_norm x Y).trans_lt (hxN.trans_lt (by linarith))
    change star (a (cutL x))*b (cutR x) = 1
    rw [haP ha',hbP hb',star_one,mul_one]
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hτ.le)
    intro x
    change ‖τ⁻¹ • x‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 hτ.le)]
  · rintro x ⟨z,hz,he⟩ i
    have hz' : ‖z-Y‖ ≤ τ/4 := by
      rcases hz with hz | hz
      · exact (Metric.mem_closedBall.1 hz).trans (by linarith)
      · exact Metric.mem_closedBall.1 (reflected_pair_centred_support Y a b
          (show 0 ≤ τ/4 by positivity) haS hbS hz)
    have he' : Q (z-Y) = L (x-c) := by
      change Q z = L x+α at he
      rw [map_sub,map_sub,he]
      dsimp only [α]
      abel
    obtain ⟨ij,rfl⟩ := finProdFinEquiv.surjective i
    have hi : ‖Q (z-Y) (finProdFinEquiv ij)‖ ≤ τ/4 := by
      rw [canonical_coord_apply]
      exact (PiLp.norm_apply_le ((z-Y) ij.1) ij.2).trans
        ((norm_le_pi_norm (z-Y) ij.1).trans hz')
    rw [he'] at hi
    change ‖τ*(x (finProdFinEquiv ij)-1/2)‖ ≤ τ/4 at hi
    rw [norm_mul,Real.norm_of_nonneg hτ.le,Real.norm_eq_abs] at hi
    have hb' : |x (finProdFinEquiv ij)-1/2| ≤ (1/4:ℝ) := by
      apply (mul_le_mul_iff_right₀ hτ).mp
      convert hi using 1 <;> ring
    exact ⟨by linarith [(abs_le.1 hb').1],by linarith [(abs_le.1 hb').2]⟩

#print axioms calibrated_physical_cut_geometry
end OSWAbsoluteNormalization

namespace OSWRotatedCut
open Set Filter LineDeriv
open scoped Topology ContDiff SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWTestedDirectionTranslation

theorem chartPoint_dist_preserved {m n : ℕ} (Q : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (a : Euclidean4) (s : ℝ) (x y : Tuples (m+n)) :
    dist (chartPoint Q a s x) (chartPoint Q a s y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  have he : chartPoint Q a s x - chartPoint Q a s y = slotRotation (m+n) Q (x-y) := by
    rw [chartPoint,chartPoint,map_sub]
    abel
  rw [he]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa only [slotRotation_apply,LinearIsometryEquiv.norm_map] using norm_le_pi_norm (x-y) i
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa only [slotRotation_apply,LinearIsometryEquiv.norm_map] using
      norm_le_pi_norm (slotRotation (m+n) Q (x-y)) i

/-- The exact real advance in the rotated chart has an explicit lower
margin. Positivity of each block and its internal time gaps hold at the
same calibrated scale, including the two central slots. -/
theorem calibrated_rotated_cut_center {m n : ℕ}
    (Q : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (X : Tuples ((m+1)+(n+1))) {τ R : ℝ}
    (hτ : 0 < τ) (hR : 0 ≤ R)
    (hX : ∀ i, ‖X i‖ ≤ R)
    (hGap : ∀ i j, i < j → τ ≤ (Q (X j)) 0-(Q (X i)) 0) :
    ∃ (a : Euclidean4) (s : ℝ), τ/4 ≤ s ∧ s ≤ R/2 ∧ ‖a‖ ≤ R ∧
      let Y := chartPoint (m := m+1) (n := n+1) Q a s X
      (∀ i, ‖Y i‖ ≤ (5/2:ℝ)*R) ∧
      (∀ i : Fin (m+1), τ/4 ≤ cutL Y i 0) ∧
      (∀ i j : Fin (m+1), i < j → τ/4 ≤ cutL Y j 0-cutL Y i 0) ∧
      (∀ i : Fin (n+1), τ/4 ≤ cutR Y i 0) ∧
      (∀ i j : Fin (n+1), i < j → τ/4 ≤ cutR Y j 0-cutR Y i 0) := by
  let l := (Q (X (Fin.castAdd (n+1) (Fin.last m)))) 0
  let r := (Q (X (Fin.natAdd (m+1) (0 : Fin (n+1))))) 0
  have hlr : τ ≤ r-l := hGap _ _ (show (Fin.castAdd (n+1) (Fin.last m)) <
    Fin.natAdd (m+1) (0 : Fin (n+1)) by simp [Fin.lt_def])
  have hb (i) : |(Q (X i)) 0| ≤ R := by
    have hh := (PiLp.norm_apply_le (Q (X i)) 0).trans (show ‖Q (X i)‖ ≤ R by simpa using hX i)
    rwa [Real.norm_eq_abs] at hh
  have hl : |l| ≤ R := hb _
  have hr : |r| ≤ R := hb _
  let a := timeVector (-(l+r)/2)
  let s := (r-l)/4
  have hs : 0 < s := by dsimp [s]; linarith
  have hsR : s ≤ R/2 := by
    dsimp only [s]
    linarith [(abs_le.mp hr).2,(abs_le.mp hl).1]
  have ha : ‖a‖ ≤ R := by
    dsimp only [a]
    rw [timeVector_norm,abs_le]
    constructor <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp hl).1,(abs_le.mp hl).2]
  refine ⟨a,s,by dsimp only [s]; linarith,hsR,ha,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro i
    have hm : ‖shiftSecondBlock (m+1) (n+1) s i‖ ≤ s := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [shiftSecondBlock,Fin.append_left,norm_zero,hs.le]
      · rw [shiftSecondBlock,Fin.append_right,timeVector_norm,abs_of_pos hs]
    change ‖Q (X i)+(a-shiftSecondBlock (m+1) (n+1) s i)‖ ≤ _
    have hu : ‖Q (X i)‖ ≤ R := by simpa using hX i
    have hv := norm_sub_le a (shiftSecondBlock (m+1) (n+1) s i)
    linarith [norm_add_le (Q (X i)) (a-shiftSecondBlock (m+1) (n+1) s i)]
  · intro i
    change τ/4 ≤ timeFlip (chartPoint Q a s X (Fin.castAdd (n+1) i.rev)) 0
    simp only [timeFlip_apply,chartPoint_left_time,eq_self,ite_true]
    have h₀ : a 0 = -(l+r)/2 := by simp [a,timeVector,EuclideanSpace.single]
    rw [h₀]
    have hle : (Q (X (Fin.castAdd (n+1) i.rev))) 0 ≤ l := by
      by_cases hj : i.rev = Fin.last m
      · simp [hj,l]
      · have hh := hGap _ _ (show (Fin.castAdd (n+1) i.rev) < Fin.castAdd (n+1) (Fin.last m) by
          have h := lt_of_le_of_ne (Fin.le_last i.rev) hj
          simpa only [Fin.lt_def,Fin.val_castAdd] using h)
        change τ ≤ l-(Q (X (Fin.castAdd (n+1) i.rev))) 0 at hh
        linarith
    linarith
  · intro i j hij
    change τ/4 ≤ timeFlip (chartPoint Q a s X (Fin.castAdd (n+1) j.rev)) 0 -
      timeFlip (chartPoint Q a s X (Fin.castAdd (n+1) i.rev)) 0
    simp only [timeFlip_apply,chartPoint_left_time,eq_self,ite_true]
    have hh := hGap _ _ (show (Fin.castAdd (n+1) j.rev) < Fin.castAdd (n+1) i.rev by
      simpa only [Fin.lt_def,Fin.val_castAdd] using (show j.rev < i.rev from Fin.rev_lt_rev.2 hij))
    linarith
  · intro i
    change τ/4 ≤ chartPoint Q a s X (Fin.natAdd (m+1) i) 0
    rw [chartPoint_right_time]
    have h₀ : a 0 = -(l+r)/2 := by simp [a,timeVector,EuclideanSpace.single]
    rw [h₀]
    have hle : r ≤ (Q (X (Fin.natAdd (m+1) i))) 0 := by
      by_cases hj : i = 0
      · simp [hj,r]
      · have hh := hGap _ _ ((Fin.natAdd_lt_natAdd_iff (m+1)).2 (Fin.pos_iff_ne_zero.2 hj))
        change τ ≤ (Q (X (Fin.natAdd (m+1) i))) 0-r at hh
        linarith
    dsimp only [s]
    linarith
  · intro i j hij
    change τ/4 ≤ chartPoint Q a s X (Fin.natAdd (m+1) j) 0 -
      chartPoint Q a s X (Fin.natAdd (m+1) i) 0
    rw [chartPoint_right_time,chartPoint_right_time]
    have hh := hGap _ _ ((Fin.natAdd_lt_natAdd_iff (m+1)).2 hij)
    linarith

#print axioms chartPoint_dist_preserved
#print axioms calibrated_rotated_cut_center
end OSWRotatedCut

noncomputable section

open Filter Set MeasureTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open scoped BigOperators FourierTransform InnerProductSpace NNReal SchwartzMap Topology ContDiff

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

private theorem joined_apply {m n : ℕ} (x : Tuples (m+n)) :
    joined x = WithLp.toLp 2 (flat m (cutL x), flat n (cutR x)) := rfl


@[simp] private theorem physicalMode_apply {n : ℕ} (a : Test n) (w : Flat n) (x : Tuples n) :
    physicalMode a w x = phase w (flat n x) * a x := by
  simp only [physicalMode, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    maskedPhase_apply, ContinuousLinearEquiv.symm_apply_apply]

private theorem physicalMode_positive {n : ℕ} (a : Test n)
    (ha : tsupport (a : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x}) (w : Flat n) :
    PositiveOrdered (physicalMode a w) := by
  apply positiveOrdered_of_tsupport
  have hE : ((physicalMode a w : Test n) : Tuples n → ℂ) = (phase w ∘ flat n) * a := by
    funext x
    exact physicalMode_apply a w x
  rw [hE]
  exact tsupport_mul_subset_right.trans ha


private def modeWord {n : ℕ} (a : Test n)
    (ha : tsupport (a : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x}) (w : Flat n) :
    PositiveWord PUnit := ⟨n, fun _ => PUnit.unit, physicalMode a w, physicalMode_positive a ha w⟩


private theorem joined_phase {m n : ℕ} (w : Flat (m+n)) (x : Tuples (m+n)) :
    phase w (flat (m+n) x) =
      phase (joinFreq w).fst (flat m (cutL x)) *
        phase (joinFreq w).snd (flat n (cutR x)) := by
  have h (v) :
      ((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap v =
        flat (m+n) ((joined (m := m) (n := n)).symm v) := rfl
  have h0 : phase w (0 : Flat (m+n)) = 1 := by
    simp only [phase_apply, inner_zero_right, Complex.ofReal_zero,
      mul_zero, zero_mul, Complex.exp_zero]
  have z := phase_comp_affine
    ((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap
    (0 : Flat (m+n)) w (joined x)
  rw [add_zero, h, ContinuousLinearEquiv.symm_apply_apply, h0, one_mul] at z
  rw [z]
  change phase (joinFreq w) (WithLp.toLp 2 (flat m (cutL x), flat n (cutR x))) = _
  simpa only [show WithLp.toLp 2 ((joinFreq w).fst, (joinFreq w).snd) = joinFreq w by rfl] using
    phase_prod (joinFreq w).fst (joinFreq w).snd (flat m (cutL x)) (flat n (cutR x))

/-- A whole-configuration Fourier mode on a fixed reflected cut splits
into the permitted true OS words; the adjoint left sign is essential. -/
private theorem whole_mode_split {m n : ℕ} (a : Test m) (b : Test n) (w : Flat (m+n)) :
    physicalMode (reflectedTestPair timeFlip a b) w =
      reflectedTestPair timeFlip (physicalMode a (-(joinFreq w).fst)) (physicalMode b (joinFreq w).snd) := by
  ext x
  rw [physicalMode_apply, joined_phase]
  simp only [reflectedTestPair_apply, physicalMode_apply, star_mul, phase_neg_conj, neg_neg]
  unfold cutL cutR
  ring

private theorem joined_left_freq_le {m n : ℕ} (w : Flat (m+n)) :
    ‖-(joinFreq (m := m) (n := n) w).fst‖ ≤
      ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖*‖w‖ := by
  rw [norm_neg]
  exact (WithLp.norm_fst_le (Flat m) (joinFreq w)).trans (ContinuousLinearMap.le_opNorm _ w)

private theorem joined_right_freq_le {m n : ℕ} (w : Flat (m+n)) :
    ‖(joinFreq (m := m) (n := n) w).snd‖ ≤
      ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖*‖w‖ := by
  exact (WithLp.norm_snd_le (Flat m) (joinFreq w)).trans (ContinuousLinearMap.le_opNorm _ w)





private theorem quantitative_mode_series {F : Family PUnit} (h : ReflectedOSTimeData F)
    {ι : Type*} {m n : ℕ} (a : Test m) (b : Test n)
    (ha : tsupport (a : Tuples m → ℂ) ⊆ {x | PositiveTimeChamber x})
    (hb : tsupport (b : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x})
    (u : ι → Flat m) (v : ι → Flat n) (R : ι → ℝ)
    (hR : ∀ i, 0 ≤ R i) {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hu : ∀ i, ‖u i‖ ≤ A₁*(1+R i)) (hv : ∀ i, ‖v i‖ ≤ A₂*(1+R i))
    (p q : ℕ) (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hpol₁ : ∀ w, ‖FormDomain.quantize (schwingerForm F h.reflected)
      (wordPolynomial (modeWord a ha w))‖ ≤ B₁*(1+‖w‖)^p)
    (hpol₂ : ∀ w, ‖FormDomain.quantize (schwingerForm F h.reflected)
      (wordPolynomial (modeWord b hb w))‖ ≤ B₂*(1+‖w‖)^q) :
    let C₁ := B₁*(1+A₁)^p
    let C₂ := B₂*(1+A₂)^q
    ∀ (φ : Test (m+n)) (c : ι → ℂ),
      (∀ t : ℕ, Summable (fun i => ‖c i‖*(1+R i)^t)) →
      HasSum (fun i => c i • reflectedTestPair timeFlip (physicalMode a (u i)) (physicalMode b (v i))) φ →
      ∃ H : ℂ → ℂ,
        DifferentiableOn ℂ H openHalf ∧ ContinuousOn H closedHalf ∧
        (∀ t : ℝ≥0, H (realComplex t) = F (m+n) (fun _ => PUnit.unit) (jointAdvance m n t φ)) ∧
        (∀ z ∈ closedHalf, ‖H z‖ ≤ (C₁*C₂) * ∑' i, ‖c i‖ * (1+R i)^(p+q)) := by
  intro C₁ C₂
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  let J := FormDomain.quantize (schwingerForm F h.reflected)
  let P := fun i => wordPolynomial (modeWord a ha (u i))
  let Q := fun i => wordPolynomial (modeWord b hb (v i))
  have h₁ (i) : ‖J (P i)‖ ≤ C₁*(1+R i)^p := by
    refine (hpol₁ _).trans ?_
    have hm : 1+‖u i‖ ≤ (1+A₁)*(1+R i) := by linarith [hu i, hR i, mul_add A₁ 1 (R i)]
    have he := pow_le_pow_left₀ (show 0 ≤ 1+‖u i‖ by positivity) hm p
    rw [mul_pow] at he
    exact (mul_le_mul_of_nonneg_left he hB₁).trans_eq (by simp [C₁,mul_assoc])
  have h₂ (i) : ‖J (Q i)‖ ≤ C₂*(1+R i)^q := by
    refine (hpol₂ _).trans ?_
    have hm : 1+‖v i‖ ≤ (1+A₂)*(1+R i) := by linarith [hv i, hR i, mul_add A₂ 1 (R i)]
    have he := pow_le_pow_left₀ (show 0 ≤ 1+‖v i‖ by positivity) hm q
    rw [mul_pow] at he
    exact (mul_le_mul_of_nonneg_left he hB₂).trans_eq (by simp [C₂,mul_assoc])
  intro φ c hc hx
  have hpt (i) : ‖c i‖ * (‖J (P i)‖ * ‖J (Q i)‖) ≤
      (C₁*C₂)*(‖c i‖*(1+R i)^(p+q)) := by
    calc
      _ ≤ ‖c i‖*((C₁*(1+R i)^p)*(C₂*(1+R i)^q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (h₁ i) (h₂ i) (norm_nonneg _)
          (mul_nonneg hC₁ (pow_nonneg (add_nonneg zero_le_one (hR i)) p))) (norm_nonneg _)
      _ = _ := by rw [pow_add]; ring
  have hm := (hc (p+q)).mul_left (C₁*C₂)
  have hB := hm.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hpt
  refine ⟨boundedGapSeries h P Q c, boundedGapSeries_hol h P Q c hB,
    boundedGapSeries_continuousOn h P Q c hB, ?_, ?_⟩
  · intro t
    rw [boundedGapSeries_real]
    let T : Test (m+n) →L[ℂ] ℂ := F (m+n) (fun _ => PUnit.unit)
    let A := T.comp (jointAdvance m n t)
    have hsum : HasSum (fun i => c i * schwingerPair F (P i) (advancePolynomial t (Q i)))
        (F (m+n) (fun _ => PUnit.unit) (jointAdvance m n t φ)) := by
      apply (A.hasSum hx).congr_fun
      intro i
      rw [map_smul, smul_eq_mul]
      congr 1
      exact (jointAdvance_word (physicalMode a (u i)) (physicalMode b (v i))
        (physicalMode_positive a ha (u i)) (physicalMode_positive b hb (v i)) t).symm
    exact hsum.tsum_eq
  · intro z hz
    refine (boundedGapSeries_norm_le h P Q c hB hz).trans ?_
    rw [← tsum_mul_left]
    exact hB.tsum_le_tsum hpt hm




def cutCoordEquiv (n : ℕ) : Flat n ≃L[ℝ] Eucl (n*4) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv).toContinuousLinearEquiv

/-- The same physical-cut Fourier sum with controlled datum: the caller
provides the actual masks, their checked Hilbert norm bounds, and the
specific affine fundamental cell. This keeps the E0′ degree and constants. -/
theorem compact_physical_gap_explicit {F : Family PUnit} (h : ReflectedOSTimeData F)
    {m n : ℕ} (K₀ : Set (Tuples (m+n))) (a : Test m) (b : Test n)
    (ha : tsupport (a : Tuples m → ℂ) ⊆ {x | PositiveTimeChamber x})
    (hb : tsupport (b : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x})
    (hm₀ : ∀ x ∈ K₀, reflectedTestPair timeFlip a b x = 1)
    (L : Eucl ((m+n)*4) ≃L[ℝ] Eucl ((m+n)*4)) (α : Eucl ((m+n)*4))
    (hcell : {x | L x+α ∈
      ((flat (m+n)).trans (cutCoordEquiv (m+n))) '' (K₀ ∪ tsupport
        (reflectedTestPair timeFlip a b : Tuples (m+n) → ℂ))} ⊆
      {x | ∀ i, x i ∈ Ioo (0:ℝ) 1})
    (p q : ℕ) (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hpol₁ : ∀ w, ‖FormDomain.quantize (schwingerForm F h.reflected)
      (wordPolynomial (modeWord a ha w))‖ ≤ B₁*(1+‖w‖)^p)
    (hpol₂ : ∀ w, ‖FormDomain.quantize (schwingerForm F h.reflected)
      (wordPolynomial (modeWord b hb w))‖ ≤ B₂*(1+‖w‖)^q) :
    let A := ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖
    let B := ‖((L.trans (cutCoordEquiv (m+n)).symm).symm.toContinuousLinearMap.adjoint)‖
    let C := ((B₁*(1+A*B)^p)*(B₂*(1+A*B)^q)) *
      (∑' j : KVec ((m+n)*4), ∏ i, intWeight (j i))
    ∀ (φ : Test (m+n)), tsupport (φ : Tuples (m+n) → ℂ) ⊆ K₀ →
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H openHalf ∧ ContinuousOn H closedHalf ∧
      (∀ t : ℝ≥0, H (realComplex t) = F (m+n) (fun _ => PUnit.unit) (jointAdvance m n t φ)) ∧
      (∀ z ∈ closedHalf, ‖H z‖ ≤ C * weightedTorusCost (affinePull (L.trans (cutCoordEquiv (m+n)).symm)
        ((cutCoordEquiv (m+n)).symm α)
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (m+n)).symm φ)) (p+q)) := by
  dsimp only
  let d := (m+n)*4
  let e := cutCoordEquiv (m+n)
  let Q := (flat (m+n)).trans e
  let γ := reflectedTestPair timeFlip a b
  let K := Q '' (K₀ ∪ tsupport (γ : Tuples (m+n) → ℂ))
  let P := L.trans e.symm
  let β := e.symm α
  let D : Test (m+n) →L[ℂ] 𝓢(Flat (m+n),ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (m+n)).symm
  let C : 𝓢(Flat (m+n),ℂ) →L[ℂ] Test (m+n) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (m+n))

  let NCLM := (affinePull P β).comp D
  let η : Eucl d := -P.symm β
  let w (j : KVec d) := P.symm.toContinuousLinearMap.adjoint (latticePoint j)
  let A := ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖
  let B := ‖P.symm.toContinuousLinearMap.adjoint‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hw (j : KVec d) : ‖w j‖ ≤ B*‖latticePoint j‖ := ContinuousLinearMap.le_opNorm _ _
  have hwl (j : KVec d) : ‖-(joinFreq (m := m) (n := n) (w j)).fst‖ ≤ A*B*(1+‖latticePoint j‖) :=
    (joined_left_freq_le (w j)).trans ((mul_le_mul_of_nonneg_left (hw j) hA).trans
      (by rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_left zero_le_one))
  have hwr (j : KVec d) : ‖(joinFreq (m := m) (n := n) (w j)).snd‖ ≤ A*B*(1+‖latticePoint j‖) :=
    (joined_right_freq_le (w j)).trans ((mul_le_mul_of_nonneg_left (hw j) hA).trans
      (by rw [← mul_assoc]; gcongr; exact le_add_of_nonneg_left zero_le_one))

  let C₀ := (B₁*(1+A*B)^p)*(B₂*(1+A*B)^q)
  let k := p+q
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hext := quantitative_mode_series h a b ha hb
    (fun j => -(joinFreq (m := m) (n := n) (w j)).fst)
    (fun j => (joinFreq (m := m) (n := n) (w j)).snd) (fun j => ‖latticePoint j‖)
    (fun _ => norm_nonneg _) (mul_nonneg hA hB) (mul_nonneg hA hB) hwl hwr p q B₁ B₂ hB₁ hB₂ hpol₁ hpol₂
  let G := ∑' j : KVec d, ∏ i, intWeight (j i)
  intro φ hφ
  have hm (x : Tuples (m+n)) : φ x * γ x = φ x := by
    by_cases hx : x ∈ tsupport (φ : Tuples (m+n) → ℂ)
    · have hh : γ x = 1 := hm₀ x (hφ hx)
      rw [hh,mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
  let f₀ := NCLM φ
  let g₀ := affinePull P β (D γ)
  have hf_eval (p : Eucl d) :
      f₀ p = φ (Q.symm (L p+α)) := by
    simp only [f₀, NCLM, ContinuousLinearMap.comp_apply, D, Q, P, β, affinePull_apply, ContinuousLinearEquiv.trans_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, map_add]
    rfl
  have hg_eval (p : Eucl d) :
      g₀ p = γ (Q.symm (L p+α)) := by
    simp only [g₀, D, Q, P, β, affinePull_apply, ContinuousLinearEquiv.trans_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, map_add]
    rfl
  have hf_cell (x : RVec d) (hx : ¬inOpen x) : f₀ (realPoint x) = 0 := by
    by_contra hne
    have hx' : L (realPoint x)+α ∈ K := by
      refine ⟨Q.symm (L (realPoint x)+α), Or.inl (hφ (subset_closure ?_)), Q.apply_symm_apply _⟩
      change φ (Q.symm _) ≠ 0
      rwa [← hf_eval]
    have hh := hcell (show realPoint x ∈ {p | L p+α ∈ K} from hx')
    exact hx (by simpa [inOpen, realPoint] using hh)
  have hg_cell (x : RVec d) (hx : ¬(∀ i, x i ∈ Ioc (0:ℝ) (0+1))) :
      g₀ (realPoint x) = 0 := by
    by_contra hne
    have hx' : L (realPoint x)+α ∈ K := by
      refine ⟨Q.symm (L (realPoint x)+α), Or.inr (subset_closure ?_), Q.apply_symm_apply _⟩
      change γ (Q.symm _) ≠ 0
      rwa [← hg_eval]
    have hh := hcell (show realPoint x ∈ {p | L p+α ∈ K} from hx')
    exact hx fun i => ⟨(hh i).1, (hh i).2.le.trans (by norm_num)⟩
  have hfg (p : Eucl d) : f₀ p * g₀ p = f₀ p := by
    rw [hf_eval,hg_eval]
    exact hm _
  let c₀ : KVec d → ℂ := fun j => (𝓕 f₀) (latticePoint j)
  let c (j : KVec d) : ℂ := c₀ j * phase (latticePoint j) η
  have hs₀ := hasSum_masked_fourier f₀ g₀ hf_cell hg_cell hfg
  have hs₁ := affinePull_hasSum P.symm η f₀ g₀ c₀ latticePoint hs₀
  have hf' : affinePull P.symm η f₀ = D φ := affinePull_inverse P β _
  have hg' : affinePull P.symm η g₀ = D γ := affinePull_inverse P β _
  rw [hf',hg'] at hs₁
  change HasSum (fun j => c j • maskedPhase (D γ) (w j)) (D φ) at hs₁
  have hs₂ : HasSum (fun j => c j • physicalMode γ (w j)) φ := by
    have hC : C (D φ) = φ := by
      ext x
      simp only [C,D,SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    have ht : HasSum (fun j => c j • C (maskedPhase (D γ) (w j))) (C (D φ)) := by
      simpa only [map_smul] using C.hasSum hs₁
    rw [hC] at ht
    apply ht.congr_fun
    intro j
    congr 1
  simp_rw [show γ = reflectedTestPair timeFlip a b by rfl, whole_mode_split] at hs₂
  have hc (p : ℕ) : Summable (fun j : KVec d => ‖c j‖*(1+‖latticePoint j‖)^p) := by
    simpa only [c,c₀,norm_mul,phase_norm,mul_one] using fourier_sample_weight_summable f₀ p

  obtain ⟨H,Hhol,Hcont,Hreal,Hbound⟩ := hext φ c hc hs₂
  refine ⟨H,Hhol,Hcont,Hreal,fun z hz => (Hbound z hz).trans ?_⟩
  have hsum :=
    (fourier_sample_tsum_weight_bound f₀ k)
  have hsum' : (∑' j : KVec d, ‖c j‖*(1+‖latticePoint j‖)^k) ≤ weightedTorusCost f₀ k * G := by
    simpa only [c,c₀,norm_mul,phase_norm,mul_one,G] using hsum
  refine (mul_le_mul_of_nonneg_left hsum' hC₀).trans_eq ?_
  change C₀*(weightedTorusCost f₀ k*G) = (C₀*G)*weightedTorusCost f₀ k
  ring



#print axioms compact_physical_gap_explicit

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

/-- Exact degree-dependent budget for a physical mode word. -/
def physicalModeBudget (s n : ℕ) (A b R B : ℝ) : ℝ :=
  Real.sqrt (A*((n+n).factorial:ℝ)^b) *
    ((((n+n:ℕ):ℝ)+1)*R*(2*(B+2*Real.pi*((n:ℝ)*4+1))))^(n*s)

/-- Reuse the calibrated E0′ mode estimate to obtain a uniform all-mode
bound for one actual compact mask, with exponent exactly n*s. -/
theorem quantitative_mode_envelope_from_E0 {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {s : ℕ} {A b : ℝ} (_hA : 0 ≤ A)
    (hExact : ∀ {n : ℕ} (a : Test n) (w : Flat n) (R B : ℝ),
      1 ≤ R → 1 ≤ B → (∀ x ∈ tsupport (a : Tuples n → ℂ), ‖x‖ ≤ R) →
      (∀ j ≤ (n+n)*s, ∀ x, ‖iteratedFDeriv ℝ j (a : Tuples n → ℂ) x‖ ≤ B^j) →
      ∀ p : PositiveWord PUnit, ∀ hn : p.degree = n, hn ▸ p.test = physicalMode a w →
        ‖FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial p)‖ ≤
          Real.sqrt (A*((n+n).factorial : ℝ)^b) *
            ((((n+n:ℕ):ℝ)+1)*R*(2*(B+2*Real.pi*‖w‖*((n:ℝ)*4+1))))^(n*s))
    {n : ℕ} (a : Test n) (ha : tsupport (a : Tuples n → ℂ) ⊆ {x | PositiveTimeChamber x})
    (R B : ℝ) (hR : 1 ≤ R) (hB : 1 ≤ B)
    (hS : ∀ x ∈ tsupport (a : Tuples n → ℂ), ‖x‖ ≤ R)
    (hD : ∀ j ≤ (n+n)*s, ∀ x, ‖iteratedFDeriv ℝ j (a : Tuples n → ℂ) x‖ ≤ B^j) :
    ∀ w, ‖FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (modeWord a ha w))‖ ≤
      physicalModeBudget s n A b R B * (1+‖w‖)^(n*s) := by
  intro w
  have he := hExact a w R B hR hB hS hD (modeWord a ha w) rfl rfl
  let E : ℝ := 2*Real.pi*((n:ℝ)*4+1)
  have hM : B + 2*Real.pi*‖w‖*((n:ℝ)*4+1) ≤ (B+E)*(1+‖w‖) := by
    dsimp only [E]
    nlinarith [Real.pi_pos, norm_nonneg w, mul_nonneg (show 0 ≤ B from by positivity) (norm_nonneg w),
      show 0 ≤ (n:ℝ) from by positivity]
  refine he.trans ((show Real.sqrt (A*((n+n).factorial:ℝ)^b) *
      ((((n+n:ℕ):ℝ)+1)*R*(2*(B+2*Real.pi*‖w‖*((n:ℝ)*4+1))))^(n*s) ≤
        Real.sqrt (A*((n+n).factorial:ℝ)^b) * ((((n+n:ℕ):ℝ)+1)*R*(2*((B+E)*(1+‖w‖))))^(n*s)
      from ?_).trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    have h2 : (2:ℝ)* (B + 2*Real.pi*‖w‖*((n:ℝ)*4+1)) ≤ 2*((B+E)*(1+‖w‖)) :=
      mul_le_mul_of_nonneg_left hM (by norm_num)
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · change _ ≤ Real.sqrt (A*((n+n).factorial:ℝ)^b) * ((((n+n:ℕ):ℝ)+1)*R*(2*(B+E)))^(n*s) *
      (1+‖w‖)^(n*s)
    have hh : (((n+n:ℕ):ℝ)+1)*R*(2*((B+E)*(1+‖w‖))) =
        ((((n+n:ℕ):ℝ)+1)*R*(2*(B+E)))*(1+‖w‖) := by ring
    simp only [hh,mul_pow,mul_assoc]
    exact le_refl (_ : ℝ)

#print axioms quantitative_mode_envelope_from_E0
end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

namespace OSWRotatedCut
open Set Filter LineDeriv
open scoped Topology ContDiff SchwartzMap BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open OSWTestedDirectionTranslation OSWAbsoluteNormalization

private def cutMaskJet (m p : ℕ) (τ : ℝ) : ℝ :=
  max 1 (32*((m*4:ℕ):ℝ)*(((m*4:ℕ):ℝ)+1)*(((m+m)*p:ℕ)+1:ℝ)/(τ/4))

private def cutFourierBudget (m n p : ℕ) (A b R τ : ℝ)
    (L : Eucl ((m+n)*4) ≃L[ℝ] Eucl ((m+n)*4)) : ℝ :=
  let j := ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖
  let k := ‖((L.trans (cutCoordEquiv (m+n)).symm).symm.toContinuousLinearMap.adjoint)‖
  let B₁ := physicalModeBudget p m A b (3*R+1) (cutMaskJet m p τ)
  let B₂ := physicalModeBudget p n A b (3*R+1) (cutMaskJet n p τ)
  ((B₁*(1+j*k)^(m*p))*(B₂*(1+j*k)^(n*p))) *
    (∑' j : KVec ((m+n)*4), ∏ i, intWeight (j i))

/-- An actual uniform-order estimate in every suffix direction, on the
same nonseparated E0' test distribution, with calibrated cutoff data. -/
theorem corrected_E0_rotated_suffix_calibrated {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) :
    ∃ (p : ℕ) (A b : ℝ), 0 < A ∧ 0 ≤ b ∧
    ∀ {m n : ℕ} (X : Tuples ((m+1)+(n+1))) (Q : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
      (hQ : LinearMap.det Q.toLinearEquiv.toLinearMap = 1) {τ R : ℝ}
      (hτ : 0 < τ) (hR : 0 ≤ R)
      (hX : ∀ i, ‖X i‖ ≤ R)
      (hGap : ∀ i j, i < j → τ ≤ (Q (X j)) 0-(Q (X i)) 0),
      ∃ (a : Euclidean4) (s : ℝ)
        (L : Eucl (((m+1)+(n+1))*4) ≃L[ℝ] Eucl (((m+1)+(n+1))*4))
        (α : Eucl (((m+1)+(n+1))*4)),
        τ/4 ≤ s ∧ ‖a‖ ≤ R ∧ s ≤ R/2 ∧
        (∀ x, L x = (τ/4) • x) ∧ ‖L.symm.toContinuousLinearMap‖ ≤ (τ/4)⁻¹ ∧
        ∀ (φ : Test ((m+1)+(n+1))) (j : ℕ),
          tsupport (φ : Tuples ((m+1)+(n+1)) → ℂ) ⊆ Metric.closedBall X (τ/256) →
          tsupport (φ : Tuples ((m+1)+(n+1)) → ℂ) ⊆ {x | strictChronological x} →
          let v := slotRotation ((m+1)+(n+1)) Q.symm (shiftSecondBlock (m+1) (n+1) 1)
          let f₀ := affinePull (L.trans (cutCoordEquiv _).symm) ((cutCoordEquiv _).symm α)
              (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat _).symm
                (chartTest (m+1) (n+1) Q a s φ))
          (tsupport (f₀ : Eucl (((m+1)+(n+1))*4) → ℂ) ⊆ {x | ∀ i, x i ∈ Ioo (0:ℝ) 1}) ∧
          ‖F ((m+1)+(n+1)) (fun _ => PUnit.unit)
              (((fun g : Test ((m+1)+(n+1)) => ∂_{v} g)^[j]) φ)‖ ≤
            j.factorial * (cutFourierBudget (m+1) (n+1) p A b R τ L *
              weightedTorusCost f₀ ((m+1)*p+(n+1)*p)) / (s/2)^j := by
  obtain ⟨p,A,b,_,hA,hb,hExact⟩ := corrected_quantized_mode_explicit h
  refine ⟨p,A,b,hA,hb,?_⟩
  intro m n X Q hQ τ R hτ hR hX hGap
  obtain ⟨a,s,hs,hsR,ha,hY,hL₁,hL₂,hR₁,hR₂⟩ := calibrated_rotated_cut_center Q X hτ hR hX hGap
  let Y := chartPoint (m := m+1) (n := n+1) Q a s X
  let N₁ := ((m+1)+(m+1))*p
  let N₂ := ((n+1)+(n+1))*p
  let K := Metric.closedBall Y ((τ/4)/64)
  obtain ⟨l,r,L,α,hl,hr,hlS,hrS,hlJ,hrJ,hplateau,hScale,hInv,hCell⟩ :=
    calibrated_physical_cut_geometry Y (show 0 < τ/4 by positivity) hL₁ hL₂ hR₁ hR₂ N₁ N₂
  let J := chartPoint (m := m+1) (n := n+1) Q a s
  let KX := Metric.closedBall X (τ/256)
  have hlocal : J '' KX ⊆ K := by
    rintro y ⟨x,hx,rfl⟩
    change dist (J x) (J X) ≤ (τ/4)/64
    dsimp only [J]
    rw [chartPoint_dist_preserved,show (τ/4)/64 = τ/256 by ring]
    exact Metric.mem_closedBall.mp hx
  have hll (x : Tuples (m+1)) (hx : x ∈ tsupport (l : Tuples (m+1) → ℂ)) :
      ‖x‖ ≤ 3*R+1 := by
    have hd := Metric.mem_closedBall.mp (hlS hx)
    rw [dist_eq_norm] at hd
    have hy : ‖cutL Y‖ ≤ (5/2:ℝ)*R := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      change ‖timeFlip (Y (Fin.castAdd (n+1) i.rev))‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact hY _
    have hh := norm_add_le (x-cutL Y) (cutL Y)
    rw [sub_add_cancel] at hh
    linarith
  have hrr (x : Tuples (n+1)) (hx : x ∈ tsupport (r : Tuples (n+1) → ℂ)) :
      ‖x‖ ≤ 3*R+1 := by
    have hd := Metric.mem_closedBall.mp (hrS hx)
    rw [dist_eq_norm] at hd
    have hy : ‖cutR Y‖ ≤ (5/2:ℝ)*R := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      exact hY _
    have hh := norm_add_le (x-cutR Y) (cutR Y)
    rw [sub_add_cancel] at hh
    linarith
  have hRad : 1 ≤ 3*R+1 := by linarith
  have hJet (k : ℕ) : 1 ≤ cutMaskJet k p τ := le_max_left _ _
  have hBoundL (j : ℕ) (hj : j ≤ N₁) (x : Tuples (m+1)) : 
      ‖iteratedFDeriv ℝ j (l : Tuples (m+1) → ℂ) x‖ ≤ (cutMaskJet (m+1) p τ)^j := by
    refine (hlJ j hj x).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact le_max_right _ _
  have hBoundR (j : ℕ) (hj : j ≤ N₂) (x : Tuples (n+1)) :
      ‖iteratedFDeriv ℝ j (r : Tuples (n+1) → ℂ) x‖ ≤ (cutMaskJet (n+1) p τ)^j := by
    refine (hrJ j hj x).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    exact le_max_right _ _
  have hPL := quantitative_mode_envelope_from_E0 h hA.le (@hExact) l hl (3*R+1) _ hRad (hJet _) hll hBoundL
  have hPR := quantitative_mode_envelope_from_E0 h hA.le (@hExact) r hr (3*R+1) _ hRad (hJet _) hrr hBoundR
  have hE := compact_physical_gap_explicit h.reflectedTimeData K l r hl hr hplateau L α hCell
    ((m+1)*p) ((n+1)*p) (physicalModeBudget p (m+1) A b (3*R+1) (cutMaskJet (m+1) p τ))
    (physicalModeBudget p (n+1) A b (3*R+1) (cutMaskJet (n+1) p τ))
    (by unfold physicalModeBudget cutMaskJet; positivity) (by unfold physicalModeBudget cutMaskJet; positivity) hPL hPR
  refine ⟨a,s,L,α,hs,ha,hsR,hScale,hInv,?_⟩
  intro φ j hφ hφord v f₀
  let ψ := chartTest (m+1) (n+1) Q a s φ
  have hψ : tsupport (ψ : Tuples ((m+1)+(n+1)) → ℂ) ⊆ K :=
    (chartTest_tsupport_subset Q a s (isCompact_closedBall _ _) φ hφ).trans hlocal
  refine ⟨?_,?_⟩
  · have hcell : IsClosed {x | L x + α ∈ canonicalAbsoluteCoords ((m+1)+(n+1)) '' K} :=
      ((isCompact_closedBall _ _).image (canonicalAbsoluteCoords _).continuous).isClosed.preimage
        (L.continuous.add continuous_const)
    have he : (f₀ : Eucl (((m+1)+(n+1))*4) → ℂ) =
        fun x => ψ ((canonicalAbsoluteCoords _).symm (L x+α)) := by
      funext x
      simp only [f₀, affinePull_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
        Function.comp_apply, ContinuousLinearEquiv.trans_apply, map_add]
      rfl
    have hin : Function.support (f₀ : Eucl (((m+1)+(n+1))*4) → ℂ) ⊆
        {x | L x + α ∈ canonicalAbsoluteCoords ((m+1)+(n+1)) '' K} := by
      intro x hx
      change L x+α ∈ canonicalAbsoluteCoords _ '' K
      refine ⟨_, hψ (subset_tsupport _ ?_), (canonicalAbsoluteCoords _).apply_symm_apply _⟩
      change f₀ x ≠ 0 at hx
      have hh := congrFun he x
      rwa [hh] at hx
    refine (closure_minimal hin hcell).trans ?_
    intro x hx
    apply hCell
    obtain ⟨y, hy, heq⟩ := hx
    exact ⟨y,Or.inl hy,heq⟩
  · obtain ⟨H,hHol,_,hReal,hB⟩ := hE ψ hψ
    let D := F ((m+1)+(n+1)) (fun _ => PUnit.unit)
    let u := shiftSecondBlock (m+1) (n+1) 1
    have hre (t : ℝ) (ht : 0 < t) : H (t:ℂ) = D (ψ.compSubConstCLM ℂ (t•u)) := by
      let t' : ℝ≥0 := ⟨t, ht.le⟩
      change H (realComplex t') = _
      rw [hReal, jointAdvance]
      change D (ψ.compSubConstCLM ℂ (shiftSecondBlock (m+1) (n+1) t)) = _
      rw [physical_shift_eq_smul]
    have hbs := complex_cut_derivative_bounds_tested D ψ u hHol hre hB
      (show 0 < s/2 by linarith) (show s/2 < s by linarith) j
    rw [← physical_shift_eq_smul, show u = shiftSecondBlock (m+1) (n+1) 1 from rfl,
      chartTest_direction_powers, chartTest_advances_to_centered] at hbs
    let φj := ((fun g : Test ((m+1)+(n+1)) => ∂_{v} g)^[j]) φ
    have hφj : tsupport (φj : Tuples ((m+1)+(n+1)) → ℂ) ⊆ {x | strictChronological x} := by
      dsimp only [φj]
      rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp]
      exact (SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _).trans hφord
    have hf := collisionFlat_of_chronological_support φj hφj
    change ‖F _ (fun _ => PUnit.unit) φj‖ ≤ _
    rw [h.rotations _ _ φj hf Q.symm (det_rotation_symm hQ),
      h.translations _ _ (rotateTest _ Q.symm φj) (collisionFlat_rotate Q.symm φj hf) (-a)]
    exact hbs

#print axioms corrected_E0_rotated_suffix_calibrated
end OSWRotatedCut


noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick

namespace OSWBoundaryGramProbe

variable {I H : Type*} {l : Filter I} [l.NeBot]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If the actual mixed-regulator reflected diagonal converges as both
heights vanish independently, the regulated words converge in the
original Hilbert space in norm. Same-regulator convergence is not enough. -/
theorem has_norm_limit_of_double_gram (v : I → H) (K : ℂ)
    (hK : Tendsto (fun p : I×I => inner ℂ (v p.1) (v p.2)) (l ×ˢ l) (𝓝 K)) :
    ∃ V : H, Tendsto v l (𝓝 V) := by
  apply cauchy_map_iff_exists_tendsto.mp
  apply cauchy_map_iff'.mpr
  rw [Metric.uniformity_basis_dist.tendsto_right_iff]
  intro ε hε
  have hre : Tendsto (fun p : I×I => (inner ℂ (v p.1) (v p.2)).re) (l ×ˢ l) (𝓝 K.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hK
  have h₁ : Tendsto (fun p : I×I => (inner ℂ (v p.1) (v p.1)).re) (l ×ˢ l) (𝓝 K.re) :=
    hre.comp (tendsto_fst.prodMk tendsto_fst)
  have h₂ : Tendsto (fun p : I×I => (inner ℂ (v p.2) (v p.2)).re) (l ×ˢ l) (𝓝 K.re) :=
    hre.comp (tendsto_snd.prodMk tendsto_snd)
  have hh := ((h₁.sub (tendsto_const_nhds.mul hre)).add h₂ :
    Tendsto _ _ (𝓝 (K.re-2*K.re+K.re)))
  have h0 : Tendsto (fun p : I×I => ‖v p.1-v p.2‖^2) (l ×ˢ l) (𝓝 (0:ℝ)) := by
    rw [show (0:ℝ) = K.re-2*K.re+K.re by ring]
    apply hh.congr'
    apply Filter.Eventually.of_forall
    intro p
    change (inner ℂ (v p.1) (v p.1)).re - 2*(inner ℂ (v p.1) (v p.2)).re +
      (inner ℂ (v p.2) (v p.2)).re = ‖v p.1-v p.2‖^2
    rw [norm_sub_sq (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp only [← RCLike.ofReal_pow]
    rfl
  filter_upwards [h0.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with p hp
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hp

/-- The crossed cut limits live in the very same OS Hilbert space, with
their original mixed Schwinger matrix elements. -/
theorem realize_boundary_gram {B : Type*} (v : B → I → H) (K : B → B → ℂ)
    (hK : ∀ x y, Tendsto (fun p : I×I => inner ℂ (v x p.1) (v y p.2)) (l ×ˢ l) (𝓝 (K x y))) :
    ∃ V : B → H, (∀ x, Tendsto (v x) l (𝓝 (V x))) ∧ ∀ x y, inner ℂ (V x) (V y) = K x y := by
  choose V hV using (fun x => has_norm_limit_of_double_gram (v x) (K x x) (hK x x))
  refine ⟨V,hV,fun x y => ?_⟩
  have h : Tendsto (fun p : I×I => inner ℂ (v x p.1) (v y p.2)) (l ×ˢ l)
      (𝓝 (inner ℂ (V x) (V y))) := ((hV x).comp tendsto_fst).inner ((hV y).comp tendsto_snd)
  exact tendsto_nhds_unique h (hK x y)

/-- Positivity is on all finite Wightman Gram matrices of arbitrary
Schwartz words; the limit vectors need not themselves be sharp fields. -/
theorem boundary_gram_nonnegative {B : Type*} (v : B → I → H) (K : B → B → ℂ)
    (hK : ∀ x y, Tendsto (fun p : I×I => inner ℂ (v x p.1) (v y p.2)) (l ×ˢ l) (𝓝 (K x y)))
    {J : Type*} (s : Finset J) (b : J → B) (c : J → ℂ) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (c i)*c j*K (b i) (b j)).re := by
  obtain ⟨V,hV,hG⟩ := realize_boundary_gram v K hK
  let U := ∑ i ∈ s, c i • V (b i)
  have hu : inner ℂ U U = (∑ i ∈ s, ∑ j ∈ s, star (c i)*c j*K (b i) (b j)) := by
    unfold U
    rw [sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, hG]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    change c j * (star (c i) * K (b i) (b j)) = star (c i)*c j*K (b i) (b j)
    ring
  rw [← hu]
  change 0 ≤ RCLike.re (inner ℂ U U)
  exact inner_self_nonneg

#print axioms has_norm_limit_of_double_gram
#print axioms realize_boundary_gram
#print axioms boundary_gram_nonnegative
end OSWBoundaryGramProbe

namespace OSWPointGramGeometry

private theorem flat_norm_sq (n : ℕ) (x : Tuples n) :
    ‖flat n x‖^2 = ∑ i, ‖x i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

private theorem joined_norm_sq {m n : ℕ} (x : Tuples (m+n)) :
    ‖joined (m := m) (n := n) x‖^2 = ‖flat (m+n) x‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖flat m (cutL x)‖^2 + ‖flat n (cutR x)‖^2 = ‖flat (m+n) x‖^2
  simp_rw [flat_norm_sq]
  rw [Fin.sum_univ_add]
  congr 1
  change (∑ i : Fin m, ‖timeFlip (x (Fin.castAdd n i.rev))‖ ^ 2) =
    ∑ i : Fin m, ‖x (Fin.castAdd n i)‖ ^ 2
  simp only [LinearIsometryEquiv.norm_map]
  exact Equiv.sum_comp (Fin.revPerm : Fin m ≃ Fin m) (fun i : Fin m => ‖x (Fin.castAdd n i)‖ ^ 2)

def flatGramCut (m n : ℕ) : Flat (m+n) ≃ₗᵢ[ℝ] WithLp 2 (Flat m × Flat n) :=
  { ((flat (m+n)).symm.trans (joined (m := m) (n := n))).toLinearEquiv with
    norm_map' := fun y => by
      change ‖joined (m := m) (n := n) ((flat (m+n)).symm y)‖ = ‖y‖
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [joined_norm_sq,ContinuousLinearEquiv.apply_symm_apply] }

theorem reflected_cut_mass_factorizes {m n : ℕ} (a : Flat m → ℝ) (b : Flat n → ℝ) :
    (∫ y : Flat (m+n), a (flat m (cutL ((flat (m+n)).symm y))) *
      b (flat n (cutR ((flat (m+n)).symm y)))) = (∫ u, a u)*(∫ v, b v) := by
  calc
    _ = ∫ q : WithLp 2 (Flat m × Flat n), a q.fst * b q.snd :=
      (flatGramCut m n).measurePreserving.integral_comp (flatGramCut m n).toHomeomorph.measurableEmbedding _
    _ = ∫ z : Flat m × Flat n, a z.1 * b z.2 :=
      (WithLp.volume_preserving_ofLp (Flat m) (Flat n)).integral_comp
        (MeasurableEquiv.toLp 2 (Flat m × Flat n)).symm.measurableEmbedding
        (fun z : Flat m × Flat n => a z.1 * b z.2)
    _ = _ := integral_prod_mul a b

private def bumpAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E)
    (r : ℝ) (hr : 0 < r) : ContDiffBump x := ⟨r/2,r,by positivity,by linarith⟩

private def bumpC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [IsLocallyFiniteMeasure (volume : Measure E)] [(volume : Measure E).IsOpenPosMeasure]
    {x : E} (ψ : ContDiffBump x) : 𝓢(E,ℂ) := by
  let g : E → ℂ := fun y => (ψ.normed volume y : ℂ)
  have h : Function.support g = Function.support (ψ.normed volume) := by
    ext y
    simp [g, Function.mem_support]
  refine HasCompactSupport.toSchwartzMap (f := g) ?_
    (Complex.ofRealCLM.contDiff.comp (ψ.contDiff_normed (μ := volume)))
  rw [HasCompactSupport,tsupport,h]
  exact ψ.hasCompactSupport_normed (μ := volume)

theorem normalized_positive_word_masks {n : ℕ} (X : Tuples n) (hX : PositiveTimeChamber X) :
    ∃ (a : ℕ → Test n) (r : ℕ → ℝ),
      (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ k, PositiveOrdered (a k)) ∧
      (∀ k y, 0 ≤ ((a k) ((flat n).symm y)).re) ∧
      (∀ k y, ((a k) ((flat n).symm y)).im = 0) ∧
      (∀ k, tsupport (fun y : Flat n => (a k) ((flat n).symm y)) ⊆ Metric.closedBall (flat n X) (r k)) ∧
      (∀ k, ∫ y : Flat n, ((a k) ((flat n).symm y)).re = 1) := by
  let U : Set (Flat n) := (flat n).symm ⁻¹' chamber n
  have hU : IsOpen U := (positiveChamber_open n).preimage (flat n).symm.continuous
  have hX' : flat n X ∈ U := by simpa [U,chamber] using hX
  obtain ⟨ε,hε,hεS⟩ := Metric.isOpen_iff.1 hU _ hX'
  let r (k : ℕ) : ℝ := ε / (2*((k:ℝ)+1))
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  let f (k : ℕ) := bumpAt (flat n X) (r k) (hr k)
  let a : ℕ → Test n := fun k => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat n) (bumpC (f k))
  have hfa (k : ℕ) (y : Flat n) : a k ((flat n).symm y) = (f k).normed volume y := by
    change bumpC (f k) (flat n ((flat n).symm y)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hfs (k : ℕ) : tsupport (fun y : Flat n => a k ((flat n).symm y)) =
      Metric.closedBall (flat n X) (r k) := by
    simp_rw [hfa]
    have he : Function.support (fun y : Flat n => ((f k).normed volume y : ℂ)) =
        Function.support ((f k).normed volume) := by
      ext y
      simp [Function.mem_support]
    rw [tsupport,he,← tsupport,ContDiffBump.tsupport_normed_eq]
    rfl
  refine ⟨a,r,hr,?_,?_,?_,?_,fun k => (hfs k).le,?_⟩
  · have ht : Tendsto (fun k : ℕ => (1:ℝ)/((k:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hp : Tendsto (fun n : ℕ => (ε/2)*(1/((n:ℝ)+1))) atTop (𝓝 ((ε/2)*0)) :=
      tendsto_const_nhds.mul ht
    simp only [mul_zero] at hp
    refine hp.congr (fun k => ?_)
    dsimp [r]
    field_simp
  · intro k
    apply positiveOrdered_of_tsupport
    have hh : tsupport (a k : Tuples n → ℂ) =
        (flat n) ⁻¹' (tsupport (fun y : Flat n => a k ((flat n).symm y))) := by
      have he : Function.support (a k : Tuples n → ℂ) =
          (flat n).toHomeomorph ⁻¹' Function.support (fun y : Flat n => a k ((flat n).symm y)) := by
        ext x
        change a k x ≠ 0 ↔ a k ((flat n).symm (flat n x)) ≠ 0
        rw [ContinuousLinearEquiv.symm_apply_apply]
      rw [tsupport,he,← (flat n).toHomeomorph.preimage_closure]
      rfl
    rw [hh,hfs]
    intro x hx
    have hc : r k < ε := by
      dsimp only [r]
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith [show 0 ≤ (k:ℝ) by positivity]
    have hu : flat n x ∈ U := hεS (Metric.closedBall_subset_ball hc hx)
    simpa [U] using hu
  · intro k y
    rw [hfa,Complex.ofReal_re]
    exact (f k).nonneg_normed y
  · intro k y
    rw [hfa,Complex.ofReal_im (r := (f k).normed volume y)]
  · intro k
    simp_rw [hfa, Complex.ofReal_re]
    exact (f k).integral_normed

/-- Two independent smearings converge against a true continuous density
on the original Gram cut, with no same-regulator substitution. -/
theorem shrinking_kernel_evaluation {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} {I : Type*} {l : Filter I} {x : E}
    (u : I → E → ℝ) (g : E → ℂ) (hg : ContinuousAt g x)
    (hu : ∀ i, Integrable (u i) μ) (hpos : ∀ i y, 0 ≤ u i y)
    (hmass : ∀ i, ∫ y, u i y ∂μ = 1)
    (hs : ∀ ε > 0, ∀ᶠ i in l, Function.support (u i) ⊆ Metric.ball x ε)
    (hi : ∀ᶠ i in l, Integrable (fun y => u i y • g y) μ) :
    Tendsto (fun i => ∫ y, u i y • g y ∂μ) l (𝓝 (g x)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ,hδ,hgδ⟩ := Metric.continuousAt_iff.1 hg (ε/2) (by positivity)
  filter_upwards [hs δ hδ,hi] with i hs' hi'
  have hc : (∫ y, u i y • g x ∂μ) = g x := by rw [integral_smul_const,hmass,one_smul]
  have he : dist (∫ y, u i y • g y ∂μ) (g x) = ‖∫ y, u i y • (g y - g x) ∂μ‖ := by
    rw [dist_eq_norm]
    nth_rw 1 [← hc]
    rw [← integral_sub hi' ((hu i).smul_const (g x))]
    simp_rw [smul_sub]
  rw [he]
  refine ((norm_integral_le_integral_norm _).trans ?_).trans_lt (show ε/2 < ε by linarith)
  have hvi : Integrable (fun y => u i y • (g y-g x)) μ := by
    simp_rw [smul_sub]
    exact hi'.sub ((hu i).smul_const (g x))
  have hle (y : E) : ‖u i y • (g y - g x)‖ ≤ u i y*(ε/2) := by
    by_cases hy : y ∈ Function.support (u i)
    · rw [norm_smul,Real.norm_of_nonneg (hpos i y)]
      exact mul_le_mul_of_nonneg_left
        (by simpa [dist_eq_norm] using (hgδ (Metric.mem_ball.mp (hs' hy))).le) (hpos i y)
    · have hz : u i y = 0 := by by_contra h; exact hy h
      rw [hz,zero_smul,norm_zero,zero_mul]
  refine (integral_mono hvi.norm ((hu i).mul_const _) hle).trans_eq ?_
  rw [integral_mul_const,hmass,one_mul]


def gluedPoint {m n : ℕ} (x : Tuples m) (y : Tuples n) : Tuples (m+n) :=
  (joined (m := m) (n := n)).symm (WithLp.toLp 2 (flat m x,flat n y))

@[simp] theorem cutL_gluedPoint {m n : ℕ} (x : Tuples m) (y : Tuples n) :
    cutL (gluedPoint x y) = x := by
  change (flat m).symm ((joined (gluedPoint x y)).fst) = x
  simp only [gluedPoint,ContinuousLinearEquiv.apply_symm_apply,WithLp.toLp_fst,
    ContinuousLinearEquiv.symm_apply_apply]

@[simp] theorem cutR_gluedPoint {m n : ℕ} (x : Tuples m) (y : Tuples n) :
    cutR (gluedPoint x y) = y := by
  change (flat n).symm ((joined (gluedPoint x y)).snd) = y
  simp only [gluedPoint,ContinuousLinearEquiv.apply_symm_apply,WithLp.toLp_snd,
    ContinuousLinearEquiv.symm_apply_apply]

theorem gluedPoint_chronological {m n : ℕ} {x : Tuples m} {y : Tuples n}
    (hx : PositiveTimeChamber x) (hy : PositiveTimeChamber y) :
    StrictMono (fun i => gluedPoint x y i 0) := by
  have hLeft (i : Fin m) : gluedPoint x y (Fin.castAdd n i) = timeFlip (x i.rev) := by
    change Fin.append (fun k => timeFlip ((flat m).symm (flat m x) k.rev))
      ((flat n).symm (flat n y)) (Fin.castAdd n i) = _
    rw [Fin.append_left,ContinuousLinearEquiv.symm_apply_apply]
  have hRight (j : Fin n) : gluedPoint x y (Fin.natAdd m j) = y j := by
    change Fin.append (fun k => timeFlip ((flat m).symm (flat m x) k.rev))
      ((flat n).symm (flat n y)) (Fin.natAdd m j) = _
    rw [Fin.append_right,ContinuousLinearEquiv.symm_apply_apply]
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro i
    refine Fin.addCases ?_ ?_ j
    · intro j hij
      change (gluedPoint x y (Fin.castAdd n i)) 0 < (gluedPoint x y (Fin.castAdd n j)) 0
      rw [hLeft,hLeft]
      simp only [timeFlip_apply, eq_self, ite_true, neg_lt_neg_iff]
      have hij' : i < j := show i.val < j.val from hij
      exact hx.2 (Fin.rev_lt_rev.2 hij')
    · intro j _
      change (gluedPoint x y (Fin.castAdd n i)) 0 < (gluedPoint x y (Fin.natAdd m j)) 0
      rw [hLeft,hRight]
      simp only [timeFlip_apply, eq_self, ite_true]
      exact (neg_lt_zero.mpr (hx.1 i.rev)).trans (hy.1 j)
  · intro i
    refine Fin.addCases ?_ ?_ j
    · intro j hij
      have hh : (Fin.castAdd n j).val < (Fin.natAdd m i).val := by
        have := j.isLt
        change j.val < m+i.val
        omega
      have hhi : (Fin.natAdd m i).val < (Fin.castAdd n j).val := hij
      omega
    · intro j hij
      change (gluedPoint x y (Fin.natAdd m i)) 0 < (gluedPoint x y (Fin.natAdd m j)) 0
      rw [hRight,hRight]
      apply hy.2
      have hi : m+i.val < m+j.val := hij
      exact show i.val < j.val by omega

/-- Actual normalized reflected tensor distinguished from a point field. -/
def realCutKernel {m n : ℕ} (a : Test m) (b : Test n) (z : Flat (m+n)) : ℝ :=
  (a (cutL ((flat (m+n)).symm z))).re * (b (cutR ((flat (m+n)).symm z))).re

private theorem prodLp_norm_le_add {A B : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup B] (z : WithLp 2 (A × B)) : ‖z‖ ≤ ‖z.fst‖+‖z.snd‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  nlinarith [mul_nonneg (norm_nonneg z.fst) (norm_nonneg z.snd)]

private theorem flatGramCut_at_gluedPoint {m n : ℕ} (X : Tuples m) (Y : Tuples n) :
    flatGramCut m n (flat _ (gluedPoint X Y)) = WithLp.toLp 2 (flat m X, flat n Y) := by
  change joined ((flat _).symm (flat _ (gluedPoint X Y))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,gluedPoint,ContinuousLinearEquiv.apply_symm_apply]

theorem reflected_kernel_tsupport_radius {m n : ℕ} (X : Tuples m) (Y : Tuples n)
    (a : Test m) (b : Test n) {r s : ℝ}
    (ha : tsupport (fun x : Flat m => a ((flat m).symm x)) ⊆ Metric.closedBall (flat m X) r)
    (hb : tsupport (fun y : Flat n => b ((flat n).symm y)) ⊆ Metric.closedBall (flat n Y) s) :
    tsupport (realCutKernel a b) ⊆ Metric.closedBall (flat (m+n) (gluedPoint X Y)) (r+s) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro z hz
  let q := flatGramCut m n z
  have hL : q.fst = flat m (cutL ((flat (m+n)).symm z)) := rfl
  have hR : q.snd = flat n (cutR ((flat (m+n)).symm z)) := rfl
  change (a (cutL ((flat (m+n)).symm z))).re * (b (cutR ((flat (m+n)).symm z))).re ≠ 0 at hz
  have ha' : q.fst ∈ tsupport (fun x : Flat m => a ((flat m).symm x)) := by
    apply subset_tsupport
    simp only [Function.mem_support,hL,ContinuousLinearEquiv.symm_apply_apply]
    intro h0
    exact hz (by rw [h0,Complex.zero_re,zero_mul])
  have hb' : q.snd ∈ tsupport (fun y : Flat n => b ((flat n).symm y)) := by
    apply subset_tsupport
    simp only [Function.mem_support,hR,ContinuousLinearEquiv.symm_apply_apply]
    intro h0
    exact hz (by rw [h0,Complex.zero_re,mul_zero])
  have hl := Metric.mem_closedBall.1 (ha ha')
  have hr := Metric.mem_closedBall.1 (hb hb')
  rw [Metric.mem_closedBall,dist_eq_norm,← (flatGramCut m n).norm_map, map_sub,
    flatGramCut_at_gluedPoint]
  exact (prodLp_norm_le_add _).trans (add_le_add
    (by convert hl using 1; rw [dist_eq_norm]; rfl)
    (by convert hr using 1; rw [dist_eq_norm]; rfl))

/-- Actual mixed-regulator limit with independent rates for the two point
states, in the original flat-volume normalization. -/
theorem reflected_kernel_integral_tendsto {m n : ℕ} (X : Tuples m) (Y : Tuples n)
    (a : ℕ → Test m) (b : ℕ → Test n) (r s : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 0))
    (ha : ∀ i, tsupport (fun x : Flat m => a i ((flat m).symm x)) ⊆ Metric.closedBall (flat m X) (r i))
    (hb : ∀ i, tsupport (fun y : Flat n => b i ((flat n).symm y)) ⊆ Metric.closedBall (flat n Y) (s i))
    (hap : ∀ i x, 0 ≤ (a i ((flat m).symm x)).re) (hbp : ∀ i y, 0 ≤ (b i ((flat n).symm y)).re)
    (haI : ∀ i, ∫ x : Flat m, (a i ((flat m).symm x)).re = 1)
    (hbI : ∀ i, ∫ y : Flat n, (b i ((flat n).symm y)).re = 1)
    (g : Flat (m+n) → ℂ) (hg : Continuous g) :
    Tendsto (fun i : ℕ × ℕ => ∫ z, (realCutKernel (a i.1) (b i.2) z) • g z) (atTop ×ˢ atTop)
      (𝓝 (g (flat (m+n) (gluedPoint X Y)))) := by
  let u (i : ℕ × ℕ) := realCutKernel (a i.1) (b i.2)
  have hL : Continuous (cutL (m := m) (n := n)) :=
    continuous_pi fun i => timeFlip.continuous.comp (continuous_apply (Fin.castAdd n i.rev))
  have hR : Continuous (cutR (m := m) (n := n)) :=
    continuous_pi fun i => continuous_apply (Fin.natAdd m i)
  have hC (i : ℕ × ℕ) : Continuous (u i) := by
    dsimp [u,realCutKernel]
    exact (Complex.continuous_re.comp ((a i.1).continuous.comp (hL.comp
      (flat _).symm.continuous))).mul (Complex.continuous_re.comp ((b i.2).continuous.comp
      (hR.comp (flat _).symm.continuous)))
  have hSupp (i : ℕ × ℕ) : HasCompactSupport (u i) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      (reflected_kernel_tsupport_radius X Y (a i.1) (b i.2) (ha i.1) (hb i.2))
  apply shrinking_kernel_evaluation u g hg.continuousAt
    (fun i => (hC i).integrable_of_hasCompactSupport (hSupp i))
  · intro i z
    exact mul_nonneg
      (by simpa [ContinuousLinearEquiv.symm_apply_apply] using hap i.1 (flat m (cutL ((flat _).symm z))))
      (by simpa [ContinuousLinearEquiv.symm_apply_apply] using hbp i.2 (flat n (cutR ((flat _).symm z))))
  · intro i
    let l (x : Flat m) := (a i.1 ((flat m).symm x)).re
    let r (y : Flat n) := (b i.2 ((flat n).symm y)).re
    have he := reflected_cut_mass_factorizes l r
    have hf : (fun z => u i z) =
        fun z => l (flat m (cutL ((flat (m+n)).symm z))) * r (flat n (cutR ((flat (m+n)).symm z))) := by
      funext z
      simp [u,realCutKernel,l,r]
    rw [hf,he]
    change (∫ x, l x)*(∫ y, r y) = 1
    rw [haI i.1,hbI i.2,one_mul]
  · intro ε hε
    have hlim : Tendsto (fun i : ℕ × ℕ => r i.1 + s i.2) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [Function.comp_def,add_zero] using (hr.comp tendsto_fst).add (hs.comp tendsto_snd)
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with i hi
    exact (subset_closure.trans (reflected_kernel_tsupport_radius X Y (a i.1) (b i.2)
      (ha i.1) (hb i.2))).trans (Metric.closedBall_subset_ball hi)
  · exact Eventually.of_forall (fun i => ((hC i).smul hg).integrable_of_hasCompactSupport
      (hSupp i).smul_right)

#print axioms gluedPoint_chronological
#print axioms reflected_kernel_integral_tendsto

#print axioms reflected_cut_mass_factorizes
#print axioms normalized_positive_word_masks
#print axioms shrinking_kernel_evaluation

/-- A positive insertion configuration, retaining the actual time chamber
and its degree. The zero-degree vacuum is available separately. -/
def PointWord := Σ n : ℕ, {x : Tuples (n+1) // PositiveTimeChamber x}

def PointWord.config (w : PointWord) : Tuples (w.1+1) := w.2.val

private theorem quantize_word_pair {F : Family PUnit} (h : ReflectedOSTimeData F)
    {m n : ℕ} (a : Test m) (b : Test n) (ha : PositiveOrdered a) (hb : PositiveOrdered b) :
    inner ℂ (FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (makeWord a ha)))
      (FormDomain.quantize (schwingerForm F h.reflected) (wordPolynomial (makeWord b hb))) =
      F (m+n) (fun _ => PUnit.unit) (reflectedTestPair timeFlip a b) := by
  rw [FormDomain.inner_quantize]
  change schwingerPair F (wordPolynomial (makeWord a ha)) (wordPolynomial (makeWord b hb)) = _
  have hp := jointAdvance_word (F := F) a b ha hb 0
  have hz : shiftSecondBlock m n (0:ℝ) = 0 := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [shiftSecondBlock]
    · intro j
      ext k
      simp [shiftSecondBlock,timeVector,EuclideanSpace.single]
  have h0 : jointAdvance m n 0 (reflectedTestPair timeFlip a b) = reflectedTestPair timeFlip a b := by
    ext y
    simp only [jointAdvance, SchwartzMap.compSubConstCLM_apply, NNReal.coe_zero, hz, sub_zero]
  rw [h0,advancePolynomial_zero] at hp
  exact hp.symm

private theorem reflected_pair_flat_real {m n : ℕ} (a : Test m) (b : Test n)
    (ha : ∀ u : Flat m, (a ((flat m).symm u)).im = 0)
    (hb : ∀ v : Flat n, (b ((flat n).symm v)).im = 0) (z : Flat (m+n)) :
    reflectedTestPair timeFlip a b ((flat (m+n)).symm z) = (realCutKernel a b z : ℂ) := by
  have ha' := ha (flat m (cutL ((flat (m+n)).symm z)))
  have hb' := hb (flat n (cutR ((flat (m+n)).symm z)))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at ha' hb'
  rw [reflectedTestPair_apply]
  change star (a (cutL ((flat (m+n)).symm z))) * b (cutR ((flat (m+n)).symm z)) = _
  dsimp only [realCutKernel]
  rw [Complex.ofReal_mul]
  congr 1
  · apply Complex.ext <;> simp [ha']
  · apply Complex.ext <;> simp [hb']

def cutCenter (w v : PointWord) : Flat ((w.1+1)+(v.1+1)) :=
  flat _ (gluedPoint w.config v.config)

def flatSchwinger (F : Family PUnit) (n : ℕ) : 𝓢(Flat n,ℂ) →L[ℂ] ℂ :=
  (F n (fun _ => PUnit.unit)).comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat n))

/-- The same OS Hilbert space contains sharp positive-configuration states
when the given genuine distribution has the previously established local
densities. Off-diagonal point Gram entries are limits with independently
varying compact Schwartz regulators. -/
theorem realize_original_positive_point_gram {F : Family PUnit} (h : ReflectedOSTimeData F)
    (K : PointWord → PointWord → ℂ)
    (hGerm : ∀ w v : PointWord, ∃ (U : Set (Flat ((w.1+1)+(v.1+1))))
      (g : Flat ((w.1+1)+(v.1+1)) → ℂ), IsOpen U ∧ cutCenter w v ∈ U ∧
      Continuous g ∧ g (cutCenter w v) = K w v ∧
      ∀ f : 𝓢(Flat ((w.1+1)+(v.1+1)),ℂ), tsupport (f : Flat ((w.1+1)+(v.1+1)) → ℂ) ⊆ U →
        flatSchwinger F _ f = ∫ z, g z * f z) :
    ∃ V : PointWord → FormDomain.PhysicalHilbert (schwingerForm F h.reflected),
      ∀ w v, inner ℂ (V w) (V v) = K w v := by
  choose a r hr hlim hOrd hP hReal hS hMass using
    (fun w : PointWord => normalized_positive_word_masks w.config w.2.property)
  let W (w : PointWord) (k : ℕ) := FormDomain.quantize (schwingerForm F h.reflected)
    (wordPolynomial (makeWord (a w k) (hOrd w k)))
  refine (OSWBoundaryGramProbe.realize_boundary_gram (l := atTop) W K ?_).imp
    (fun _ q => q.2)
  intro w v
  obtain ⟨U,g,hU,hcen,hg,hK,hRep⟩ := hGerm w v
  let m := w.1+1
  let n := v.1+1
  have hA := reflected_kernel_integral_tendsto w.config v.config (a w) (a v) (r w) (r v)
    (hlim w) (hlim v) (hS w) (hS v) (hP w) (hP v) (hMass w) (hMass v) g hg
  rw [show g (flat (m+n) (gluedPoint w.config v.config)) = K w v from hK] at hA
  refine hA.congr' ?_
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.1 hU _ hcen
  have hRad : Tendsto (fun i : ℕ × ℕ => r w i.1 + r v i.2) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [Function.comp_def,add_zero] using
      ((hlim w).comp tendsto_fst).add ((hlim v).comp tendsto_snd)
  filter_upwards [hRad.eventually (gt_mem_nhds hε)] with i hi
  let P := reflectedTestPair timeFlip (a w i.1) (a v i.2)
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (m+n)).symm P
  have hf (z : Flat (m+n)) : f z = (realCutKernel (a w i.1) (a v i.2) z : ℂ) := by
    exact reflected_pair_flat_real _ _ (hReal w i.1) (hReal v i.2) z
  have hs : tsupport (f : Flat (m+n) → ℂ) ⊆ U := by
    have he : Function.support (f : Flat (m+n) → ℂ) =
        Function.support (realCutKernel (a w i.1) (a v i.2)) := by
      ext z
      simp only [Function.mem_support,hf,Complex.ofReal_ne_zero]
    exact (closure_mono he.le).trans
      ((reflected_kernel_tsupport_radius w.config v.config _ _ (hS w _) (hS v _)).trans
        ((Metric.closedBall_subset_ball hi).trans hεU))
  have hD : flatSchwinger F (m+n) f = F (m+n) (fun _ => PUnit.unit) P := by
    change F (m+n) (fun _ => PUnit.unit) (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat _) f) = _
    congr 1
  change (∫ z, realCutKernel (a w i.1) (a v i.2) z • g z) = inner ℂ (W w i.1) (W v i.2)
  dsimp only [W]
  rw [quantize_word_pair h,← hD,hRep f hs]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [hf, Complex.real_smul]
  exact mul_comm _ _

#print axioms realize_original_positive_point_gram


end OSWPointGramGeometry



namespace OSWPointGramGeometry

open Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWAbsoluteNormalization OSWRotatedCut OSWForwardAtlas

/-- The mixed reflected point states use genuine canonical chronological
germs of the original OS distributions. No point evaluation on an
arbitrary distribution or additional OS positivity assumption is used. -/
theorem corrected_OS_real_point_states {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) :
    ∃ (K : PointWord → PointWord → ℂ)
      (V : PointWord → FormDomain.PhysicalHilbert (schwingerForm F h.reflected)),
      (∀ w v, inner ℂ (V w) (V v) = K w v) ∧
      ∀ w v, ∃ (U : Set (Eucl (((w.1+1)+(v.1+1))*4))) (g : Eucl (((w.1+1)+(v.1+1))*4) → ℂ),
        IsOpen U ∧ canonicalAbsoluteCoords _ (gluedPoint w.config v.config) ∈ U ∧
        Continuous g ∧ AnalyticOnNhd ℝ g U ∧
        g (canonicalAbsoluteCoords _ (gluedPoint w.config v.config)) = K w v ∧
        ∀ f : 𝓢(Eucl (((w.1+1)+(v.1+1))*4),ℂ), tsupport (f : Eucl (((w.1+1)+(v.1+1))*4) → ℂ) ⊆ U →
          canonicalAbsoluteDistribution F _ f = ∫ z, g z*f z := by
  have h₀ (w v : PointWord) :
      strictChronological ((canonicalAbsoluteCoords _).symm
        (canonicalAbsoluteCoords _ (gluedPoint w.config v.config))) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact gluedPoint_chronological w.2.property v.2.property
  choose U g hU hX hG hAnal hEval using
    (fun w v : PointWord => canonical_OS_analytic_germ h
      (show 0 < (w.1+1)+(v.1+1) from by omega)
      (canonicalAbsoluteCoords _ (gluedPoint w.config v.config)) (h₀ w v))
  let K (w v : PointWord) := g w v (canonicalAbsoluteCoords _ (gluedPoint w.config v.config))
  have hGerm (w v : PointWord) : ∃ (A : Set (Flat ((w.1+1)+(v.1+1))))
      (b : Flat ((w.1+1)+(v.1+1)) → ℂ), IsOpen A ∧ cutCenter w v ∈ A ∧
      Continuous b ∧ b (cutCenter w v) = K w v ∧
      ∀ f : 𝓢(Flat ((w.1+1)+(v.1+1)),ℂ), tsupport (f : Flat ((w.1+1)+(v.1+1)) → ℂ) ⊆ A →
        flatSchwinger F _ f = ∫ z, b z * f z := by
    let n := (w.1+1)+(v.1+1)
    let E : Flat n ≃ₗᵢ[ℝ] Eucl (n*4) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv
    let b : Flat n → ℂ := g w v ∘ E
    refine ⟨E ⁻¹' U w v,b,(hU w v).preimage E.continuous,hX w v,
      (hG w v).comp E.continuous,rfl,fun f hf => ?_⟩
    let φ := coordinatePull E.symm.toContinuousLinearEquiv 0 f
    have hφ (y : Eucl (n*4)) : φ y = f (E.symm y) := by
      simp only [φ,coordinatePull_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,add_zero]
    have hS : tsupport (φ : Eucl (n*4) → ℂ) ⊆ U w v := by
      rw [coordinatePull_tsupport]
      intro y hy
      have hy' : E.symm y ∈ tsupport (f : Flat n → ℂ) := by
        simpa only [mem_preimage,LinearIsometryEquiv.coe_toContinuousLinearEquiv,add_zero] using hy
      have he := hf hy'
      change E (E.symm y) ∈ U w v at he
      rwa [LinearIsometryEquiv.apply_symm_apply] at he
    have he : canonicalAbsoluteDistribution F n φ = flatSchwinger F n f := by
      change F n _ (coordinatePull (canonicalAbsoluteCoords n) 0 φ) =
        F n _ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat n) f)
      congr 1
      ext y
      rw [coordinatePull_apply,add_zero,hφ,SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
      change f (E.symm (E (flat n y))) = f (flat n y)
      rw [LinearIsometryEquiv.symm_apply_apply]
    rw [← he,hEval w v φ hS]
    refine ((E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding
      (fun y => g w v y * φ y)).symm).trans ?_
    congr 1
    funext z
    rw [hφ,LinearIsometryEquiv.symm_apply_apply]
    rfl
  obtain ⟨V,hV⟩ := realize_original_positive_point_gram h.reflectedTimeData K hGerm
  exact ⟨K,V,hV,fun w v => ⟨U w v,g w v,hU w v,hX w v,hG w v,hAnal w v,rfl,hEval w v⟩⟩

#print axioms corrected_OS_real_point_states
end OSWPointGramGeometry


noncomputable section
open Set MeasureTheory LineDeriv
open scoped Topology BigOperators ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

namespace OSWQuantifiedCellMeasures

def openCell (d : ℕ) : Set (Eucl d) := {x | ∀ i, x i ∈ Ioo (0:ℝ) 1}

theorem openCell_measurable (d : ℕ) : MeasurableSet (openCell d) := by
  rw [show openCell d = ⋂ i : Fin d, {x | x i ∈ Ioo (0:ℝ) 1} by
    ext x
    simp only [openCell,mem_ofPred_eq,mem_iInter]]
  exact MeasurableSet.iInter fun i => measurableSet_Ioo.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable

theorem volume_openCell (d : ℕ) : volume (openCell d) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage (openCell_measurable d).nullMeasurableSet]
  have he : (WithLp.toLp 2 ⁻¹' openCell d) = Set.pi Set.univ (fun _ : Fin d => Ioo (0:ℝ) 1) := by
    ext x
    simp [openCell,Set.mem_pi]
  rw [he]
  exact (Real.volume_pi_Ioo (a := (0 : Fin d → ℝ)) (b := 1)).trans (by simp)

/-- The calibrated Fourier cell has unit volume; the cost of all
coordinate derivatives is bounded by the genuine supremum of the jets. -/
theorem unitCell_direction_integral_bound {d : ℕ} (f : 𝓢(Eucl d,ℂ)) (v : Eucl d) (j : ℕ)
    (hv : ‖v‖ ≤ 1) (hf : tsupport (f : Eucl d → ℂ) ⊆ openCell d)
    (M : ℝ) (_hM : 0 ≤ M) (hD : ∀ x, ‖iteratedFDeriv ℝ j (f : Eucl d → ℂ) x‖ ≤ M) :
    (∫ x, ‖((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[j]) f x‖) ≤ M := by
  let g := ((fun f : 𝓢(Eucl d,ℂ) => ∂_{v} f)^[j]) f
  have hgs : tsupport (g : Eucl d → ℂ) ⊆ openCell d := by
    dsimp only [g]
    rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp]
    exact (SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _).trans hf
  have hjet (x : Eucl d) : ‖g x‖ ≤ M := by
    change ‖((fun f : 𝓢(Eucl d,ℂ) => ∂_{v} f)^[j]) f x‖ ≤ M
    rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp,SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    refine ((iteratedFDeriv ℝ j (f : Eucl d → ℂ) x).le_opNorm _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)).trans (hD x)
  let U := openCell d
  have hI : Integrable (U.indicator (fun _ => M)) (volume : Measure (Eucl d)) := by
    rw [integrable_indicator_iff (openCell_measurable d)]
    exact integrableOn_const (by simp [volume_openCell])
  have hh (x : Eucl d) : ‖g x‖ ≤ U.indicator (fun _ => M) x := by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact hjet x
    · rw [indicator_of_notMem hx,image_eq_zero_of_notMem_tsupport (fun he => hx (hgs he)),norm_zero]
  change (∫ x, ‖g x‖) ≤ _
  refine (integral_mono g.integrable.norm hI hh).trans_eq ?_
  rw [integral_indicator_const _ (openCell_measurable d)]
  simp [measureReal_def, volume_openCell]

private theorem grid_weight_summable (h : Summable intWeight) :
    ∀ d, Summable (fun n : KVec d => ∏ i, intWeight (n i))
  | 0 => (hasSum_fintype _).summable
  | d+1 => by
    let E := Fin.consEquiv (fun _ : Fin (d+1) => ℤ)
    let w : KVec d → ℝ := fun n => ∏ i, intWeight (n i)
    apply E.summable_iff.mp
    have he : (fun p : ℤ × KVec d => ∏ i, intWeight (E p i)) =
        (fun p => intWeight p.1 * w p.2) := by
      funext p
      rw [Fin.prod_univ_succ]
      rfl
    change Summable (fun p : ℤ × KVec d => ∏ i, intWeight (E p i))
    rw [he]
    exact Summable.mul_of_nonneg h (grid_weight_summable h d)
      (fun _ => by dsimp [intWeight]; positivity) (fun _ => by dsimp [w,intWeight]; positivity)

/-- The grid factor in the Fourier estimate is exactly exponential in
dimension, not an unknown degree-dependent constant. -/
theorem grid_weight_factorizes (h : Summable intWeight) (d : ℕ) :
    (∑' j : KVec d, ∏ i, intWeight (j i)) = (∑' k : ℤ, intWeight k)^d := by
  induction d with
  | zero => simp [KVec,tsum_fintype]
  | succ d ih =>
    let E := Fin.consEquiv (fun _ : Fin (d+1) => ℤ)
    let v : KVec d → ℝ := fun n => ∏ i, intWeight (n i)
    have h₀ : ∀ n : KVec d, 0 ≤ v n := by
      intro n
      dsimp only [v,intWeight]
      positivity
    have hs : Summable v := grid_weight_summable h d
    rw [← E.tsum_eq]
    have he : (fun p : ℤ × KVec d => ∏ i, intWeight (E p i)) = fun p => intWeight p.1*v p.2 := by
      funext p
      rw [Fin.prod_univ_succ]
      rfl
    rw [he]
    have hm := Summable.mul_of_nonneg h hs (fun _ => by dsimp [intWeight]; positivity) h₀
    rw [hm.tsum_prod' (fun k => hs.mul_left (intWeight k))]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right,show (∑' j : KVec d, v j) = _ from ih,pow_succ']

/-- In normalized coordinates the actual change-of-variables factor is
controlled by the inverse operator norm with one degree-linear factorial. -/
theorem determinant_le_factorial_norm {d : ℕ} (S : Eucl d →L[ℝ] Eucl d) :
    |LinearMap.det S.toLinearMap| ≤ (d.factorial:ℝ)*‖S‖^d := by
  let b := PiLp.basisFun 2 ℝ (Fin d)
  let A := LinearMap.toMatrix b b S.toLinearMap
  have hA (i j : Fin d) : ‖A i j‖ ≤ ‖S‖ := by
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    change ‖(S (b j)) i‖ ≤ ‖S‖
    have hb : ‖b j‖ = 1 := by
      change ‖PiLp.basisFun 2 ℝ (Fin d) j‖ = 1
      rw [PiLp.basisFun_apply]
      simp [PiLp.norm_single]
    exact (PiLp.norm_apply_le (S (b j)) i).trans ((S.le_opNorm _).trans_eq (by rw [hb,mul_one]))
  rw [← LinearMap.det_toMatrix b]
  change |A.det| ≤ _
  rw [← Real.norm_eq_abs,Matrix.det_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), ‖S‖^d := by
      apply Finset.sum_le_sum
      intro σ _
      have hSign : ‖Equiv.Perm.sign σ • (∏ i, A (σ i) i)‖ = ‖∏ i, A (σ i) i‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h,Units.smul_def]
      rw [hSign,norm_prod]
      simpa only [Finset.prod_const, Finset.card_univ,Fintype.card_fin] using
        Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin d => ‖S‖)
          (fun _ _ => norm_nonneg _) (fun i _ => hA (σ i) i)
    _ = _ := by simp [Fintype.card_perm,nsmul_eq_mul]

#print axioms unitCell_direction_integral_bound
#print axioms grid_weight_factorizes
#print axioms determinant_le_factorial_norm
end OSWQuantifiedCellMeasures

noncomputable section
open Set
open scoped ContDiff BigOperators SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

namespace OSWNormBudget

/-- The inverse of flattening measures the largest Euclidean slot,
so no hidden dimensional cost is introduced at this stage. -/
theorem flat_symm_norm_le (n : ℕ) :
    ‖(flat n).symm.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  change (∑ j : Fin 4, ‖x (i,j)‖^2) ≤ ∑ a : Fin n, ∑ j : Fin 4, ‖x (a,j)‖^2
  have h (a : Fin n) : 0 ≤ ∑ j : Fin 4, ‖x (a,j)‖^2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  exact Finset.single_le_sum (f := fun a : Fin n => ∑ j : Fin 4, ‖x (a,j)‖^2)
    (fun a _ => h a) (Finset.mem_univ i)

theorem euclidean_inverse_from_coordinate_bounds {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (L : Eucl d ≃L[ℝ] E) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x i, ‖L.symm x i‖ ≤ B*‖x‖) :
    ‖L.symm.toContinuousLinearMap‖ ≤ ((d:ℝ)+1)*B := by
  apply L.symm.toContinuousLinearMap.opNorm_le_bound (by positivity)
  intro x
  rw [mul_assoc]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _i : Fin d, (B*‖x‖)^2 := Finset.sum_le_sum
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h x i) _)
    _ = (d:ℝ)*(B*‖x‖)^2 := by simp [nsmul_eq_mul]
    _ ≤ (((d:ℝ)+1)*(B*‖x‖))^2 := by
      rw [show (((d:ℝ)+1)*(B*‖x‖))^2 = ((d:ℝ)+1)^2*(B*‖x‖)^2 from mul_pow _ _ _]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [show 0 ≤ (d:ℝ) by positivity]

/-- All cutoff jets move through the actual affine pullback with the
explicit power of the affine linear part, including order zero. -/
theorem affine_jet_le {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : 𝓢(G,ℂ)) (L : E →L[ℝ] G) (b : G) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (fun y => f (L y+b)) x‖ ≤
      ‖iteratedFDeriv ℝ j (f : G → ℂ) (L x+b)‖ * ‖L‖^j := by
  let g : G → ℂ := fun y => f (y+b)
  have hg : ContDiff ℝ ∞ g := f.smooth'.comp (contDiff_id.add contDiff_const)
  change ‖iteratedFDeriv ℝ j (g ∘ L.toLinearMap) x‖ ≤ _
  have he : g ∘ L.toLinearMap = g ∘ L := rfl
  rw [he,L.iteratedFDeriv_comp_right hg x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq
  simp only [g,iteratedFDeriv_comp_add_right,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- A product of individually bounded columns controls the forward
cell diameter with a single degree-linear factor. -/
theorem opNorm_le_basis_columns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (L : Eucl d →L[ℝ] E) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖L (EuclideanSpace.single i 1)‖ ≤ B) :
    ‖L‖ ≤ (d:ℝ)*B := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  have hx : (∑ i : Fin d, x i • EuclideanSpace.single i (1:ℝ)) = x := by
    let b := PiLp.basisFun 2 ℝ (Fin d)
    change (∑ i : Fin d, x i • EuclideanSpace.single i (1:ℝ)) = x
    simpa only [b,PiLp.basisFun_apply,PiLp.basisFun_repr] using b.sum_repr x
  calc
    _ = ‖∑ i : Fin d, x i • L (EuclideanSpace.single i (1:ℝ))‖ := by
      conv_lhs => rw [← hx]
      simp only [map_sum,map_smul]
    _ ≤ ∑ i : Fin d, ‖x i • L (EuclideanSpace.single i (1:ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖x‖*B := Finset.sum_le_sum (fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le x i) (h i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp [nsmul_eq_mul]; ring


/-- The real stage uses an explicit affine unit cell in a basis of
physical directions, with both the support radius and inverse norm
controlled by the same chosen scale. -/
theorem calibrated_basis_cell {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {d : ℕ} (b : Module.Basis (Fin d) ℝ G)
    (hcol : ∀ i, ‖b i‖ ≤ 1) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hc : ∀ y i, ‖b.repr y i‖ ≤ B*‖y‖) (X : G) :
    let r := ε/(2*((d:ℝ)+1)^2)
    ∃ (E : Eucl d ≃L[ℝ] G) (a : G),
      (∀ i, E (EuclideanSpace.single i (1:ℝ)) = r • b i) ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ ((d:ℝ)+1)*B*r⁻¹ ∧
      ((fun x => E x+a) '' {x | ∀ i, |10*x i-5| ≤ 4}) ⊆ Metric.closedBall X (ε/2) ∧
      X ∈ (fun x => E x+a) '' {x | ∀ i, |10*x i-5| < 1} := by
  intro r
  have hr : 0 < r := by dsimp only [r]; positivity
  let c := PiLp.basisFun 2 ℝ (Fin d)
  let U : Eucl d ≃L[ℝ] G := (c.equivFun.trans b.equivFun.symm).toContinuousLinearEquiv
  have hU (i : Fin d) : U (EuclideanSpace.single i (1:ℝ)) = b i := by
    change b.equivFun.symm (c.equivFun (EuclideanSpace.single i 1)) = _
    apply b.equivFun.injective
    have he : EuclideanSpace.single i (1:ℝ) = c i := by simp [c,PiLp.basisFun_apply]
    rw [LinearEquiv.apply_symm_apply,he]
    ext j
    simp only [Module.Basis.equivFun_self]
  have hUi (x : G) (i : Fin d) : (U.symm x) i = b.repr x i := by
    change (c.equivFun.symm (b.equivFun x)) i = _
    have he : c.equivFun (c.equivFun.symm (b.equivFun x)) = b.equivFun x := c.equivFun.apply_symm_apply _
    have h := congrFun he i
    simpa only [c,Module.Basis.equivFun_apply,PiLp.basisFun_repr] using h
  have hUop : ‖U.toContinuousLinearMap‖ ≤ (d:ℝ) := by
    simpa only [mul_one] using opNorm_le_basis_columns U.toContinuousLinearMap zero_le_one
      (fun i => (congrArg norm (hU i)).symm ▸ hcol i)
  let L : Eucl d ≃L[ℝ] Eucl d :=
    (LinearEquiv.smulOfNeZero ℝ (Eucl d) r hr.ne').toContinuousLinearEquiv
  let E := L.trans U
  let z : Eucl d := WithLp.toLp 2 (fun _ => (1/2:ℝ))
  let a := X-E z
  have hE (x : Eucl d) : E x = r•U x := by
    change U (r•x) = _
    rw [map_smul]
  refine ⟨E,a,fun i => by rw [hE,hU],?_,?_,?_⟩
  · apply E.symm.toContinuousLinearMap.opNorm_le_bound (by positivity)
    intro x
    have he : E.symm x = r⁻¹ • U.symm x := by
      apply E.injective
      rw [E.apply_symm_apply,hE,map_smul,U.apply_symm_apply,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    change ‖E.symm x‖ ≤ ((d:ℝ)+1)*B*r⁻¹*‖x‖
    rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hInv := euclidean_inverse_from_coordinate_bounds U hB (fun y i => hUi y i ▸ hc y i)
    have hy := (U.symm.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hInv (norm_nonneg x))
    change ‖U.symm x‖ ≤ (((d:ℝ)+1)*B)*‖x‖ at hy
    refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_
    ring
  · rintro y ⟨x,hx,rfl⟩
    rw [Metric.mem_closedBall,dist_eq_norm]
    have he : E x+a-X = E (x-z) := by dsimp only [a]; rw [map_sub]; abel
    rw [he,hE,norm_smul,Real.norm_of_nonneg hr.le]
    have hrad : ‖x-z‖ ≤ (d:ℝ)+1 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        _ ≤ ∑ _i : Fin d, (1:ℝ)^2 := Finset.sum_le_sum (fun i _ => by
          apply pow_le_pow_left₀ (norm_nonneg _) _ _
          change ‖x i-(1/2:ℝ)‖ ≤ 1
          rw [Real.norm_eq_abs,abs_le]
          have hi := abs_le.mp (hx i)
          constructor <;> linarith)
        _ ≤ _ := by simp; nlinarith [show 0 ≤ (d:ℝ) by positivity]
    have hOp : ‖U (x-z)‖ ≤ (d:ℝ)*((d:ℝ)+1) :=
      (U.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul hUop hrad (norm_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left hOp hr.le).trans ?_
    have hi : (d:ℝ)*((d:ℝ)+1) ≤ ((d:ℝ)+1)^2 := by nlinarith [show 0 ≤ (d:ℝ) by positivity]
    refine (mul_le_mul_of_nonneg_left hi hr.le).trans_eq ?_
    dsimp only [r]
    field_simp
  · refine ⟨z,fun i => ?_,?_⟩
    · change |10*(1/2:ℝ)-5| < 1
      norm_num
    · dsimp only [a]
      abel

#print axioms calibrated_basis_cell

#print axioms flat_symm_norm_le
#print axioms euclidean_inverse_from_coordinate_bounds
#print axioms affine_jet_le
#print axioms opNorm_le_basis_columns
end OSWNormBudget


namespace OSWRotatedCut
open Set Filter MeasureTheory LineDeriv
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointGramGeometry OSWAbsoluteNormalization OSWNormBudget OSWQuantifiedCellMeasures

private theorem join_adjoint_norm_le_one (m n : ℕ) :
    ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖ ≤ 1 := by
  let J := (flatGramCut m n).symm
  have he : ((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap =
      J.toContinuousLinearEquiv.toContinuousLinearMap := rfl
  rw [he,LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖J x‖ ≤ 1*‖x‖
  rw [J.norm_map,one_mul]

private theorem normalized_cell_adjoint_bound {n : ℕ}
    (L : Eucl (n*4) ≃L[ℝ] Eucl (n*4)) {B : ℝ} (hB : 0 ≤ B)
    (hL : ‖L.symm.toContinuousLinearMap‖ ≤ B) :
    ‖((L.trans (cutCoordEquiv n).symm).symm.toContinuousLinearMap.adjoint)‖ ≤ B := by
  rw [LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro x
  change ‖L.symm ((cutCoordEquiv n) x)‖ ≤ _
  have he : ‖(cutCoordEquiv n) x‖ = ‖x‖ :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv).norm_map x
  exact ((L.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))).trans_eq (congrArg (B*·) he)

/-- The Fourier budget of every calibrated physical cut is determined
by the same E0' data and a linear-degree scale factor. -/
theorem calibrated_budget_le {m n p : ℕ} {A b R τ : ℝ} (hτ : 0 < τ) (hR : 0 ≤ R)
    (L : Eucl ((m+n)*4) ≃L[ℝ] Eucl ((m+n)*4))
    (hL : ‖L.symm.toContinuousLinearMap‖ ≤ (τ/4)⁻¹) (hS : Summable intWeight) :
    cutFourierBudget m n p A b R τ L ≤
      (physicalModeBudget p m A b (3*R+1) (cutMaskJet m p τ) *
        physicalModeBudget p n A b (3*R+1) (cutMaskJet n p τ)) *
        ((1+(τ/4)⁻¹)^((m+n)*p)*(∑' z : ℤ, intWeight z)^((m+n)*4)) := by
  unfold cutFourierBudget
  dsimp only
  rw [grid_weight_factorizes hS]
  have hA := join_adjoint_norm_le_one m n
  have hW := normalized_cell_adjoint_bound L (by positivity) hL
  have hAB :
      ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖ *
      ‖((L.trans (cutCoordEquiv (m+n)).symm).symm.toContinuousLinearMap.adjoint)‖ ≤ (τ/4)⁻¹ := by
    simpa only [one_mul] using mul_le_mul hA hW (by positivity) (by norm_num)
  have hg : 0 ≤ ∑' z : ℤ, intWeight z := tsum_nonneg (fun _ => by dsimp [intWeight]; positivity)
  let U := ‖((joined (m := m) (n := n)).symm.trans (flat (m+n))).toContinuousLinearMap.adjoint‖
  let V := ‖((L.trans (cutCoordEquiv (m+n)).symm).symm.toContinuousLinearMap.adjoint)‖
  let M₁ := physicalModeBudget p m A b (3*R+1) (cutMaskJet m p τ)
  let M₂ := physicalModeBudget p n A b (3*R+1) (cutMaskJet n p τ)
  let D := 1+(τ/4)⁻¹
  have h₁ : M₁*(1+U*V)^(m*p) ≤ M₁*D^(m*p) := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [U,V]; positivity)
      (by dsimp only [D,U,V]; linarith) _) (by dsimp [M₁,physicalModeBudget,cutMaskJet]; positivity)
  have h₂ : M₂*(1+U*V)^(n*p) ≤ M₂*D^(n*p) := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [U,V]; positivity)
      (by dsimp only [D,U,V]; linarith) _) (by dsimp [M₂,physicalModeBudget,cutMaskJet]; positivity)
  let G := (∑' z : ℤ, intWeight z)^((m+n)*4)
  change (M₁*(1+U*V)^(m*p))*(M₂*(1+U*V)^(n*p))*G ≤ M₁*M₂*(D^((m+n)*p)*G)
  calc
    _ ≤ ((M₁*D^(m*p))*(M₂*D^(n*p)))*G := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hg _)
      exact mul_le_mul h₁ h₂ (by dsimp [M₂,physicalModeBudget,cutMaskJet,U,V]; positivity)
        (by dsimp [M₁,physicalModeBudget,cutMaskJet,D]; positivity)
    _ = _ := by rw [Nat.add_mul,pow_add]; ring

#print axioms calibrated_budget_le
end OSWRotatedCut


namespace OSWRotatedCut
open Set Filter MeasureTheory LineDeriv
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWAbsoluteNormalization OSWForwardAtlas OSWNormBudget OSWQuantifiedCellMeasures

private theorem canonicalAbsoluteCoords_symm_opNorm_le (N : ℕ) :
    ‖(canonicalAbsoluteCoords N).symm.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finProdFinEquiv : (Fin N × Fin 4) ≃ Fin (N*4))
  change ‖(flat N).symm (E.symm x)‖ ≤ _
  have he := ((flat N).symm.toContinuousLinearMap.le_opNorm (E.symm x)).trans
    (mul_le_mul_of_nonneg_right (flat_symm_norm_le N) (norm_nonneg _))
  change ‖(flat N).symm (E.symm x)‖ ≤ 1 * ‖E.symm x‖ at he
  rwa [E.symm.norm_map] at he

private theorem slotRotation_opNorm_le (N : ℕ) (Q : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) :
    ‖(slotRotation N Q).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact Q.norm_map (x i) ▸ norm_le_pi_norm x i

/-- Closed form for the true affine normalization chain inside a physical
cut, for a source test given on the common suffix cell. -/
theorem actual_cut_normalization_jet {m n : ℕ} (Q : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (a : Euclidean4) (s : ℝ) (E : Eucl ((m+n)*4) ≃L[ℝ] Tuples (m+n)) (b : Tuples (m+n))
    (L : Eucl ((m+n)*4) ≃L[ℝ] Eucl ((m+n)*4)) (α : Eucl ((m+n)*4))
    (f : 𝓢(Eucl ((m+n)*4),ℂ)) {γ : ℝ} (hγ : 0 ≤ γ) (hL : ∀ x, L x = γ • x) :
    let φ := coordinatePull E.symm (-E.symm b) f
    let g := affinePull (L.trans (cutCoordEquiv (m+n)).symm) ((cutCoordEquiv (m+n)).symm α)
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat (m+n)).symm (chartTest m n Q a s φ))
    ∃ (A : Eucl ((m+n)*4) →L[ℝ] Eucl ((m+n)*4)) (c : Eucl ((m+n)*4)),
      ‖A‖ ≤ γ*‖E.symm.toContinuousLinearMap‖ ∧
      (g : Eucl ((m+n)*4) → ℂ) = fun x => f (A x+c) := by
  intro φ g
  let T := slotRotation (m+n) Q.symm
  let U := (canonicalAbsoluteCoords (m+n)).symm
  let d : Tuples (m+n) := (fun _ => a) - shiftSecondBlock m n s
  let A := (E.symm.toContinuousLinearMap.comp T.toContinuousLinearMap).comp
    (U.toContinuousLinearMap.comp L.toContinuousLinearMap)
  let c := E.symm (T (U α-d)) - E.symm b
  refine ⟨A,c,?_ ,?_⟩
  · have hOp : ‖L.toContinuousLinearMap‖ ≤ γ := by
      apply ContinuousLinearMap.opNorm_le_bound _ hγ
      intro x
      change ‖L x‖ ≤ _
      rw [hL,norm_smul,Real.norm_of_nonneg hγ]
    have hU : ‖U.toContinuousLinearMap‖ ≤ 1 := canonicalAbsoluteCoords_symm_opNorm_le _
    have hT : ‖T.toContinuousLinearMap‖ ≤ 1 := slotRotation_opNorm_le _ _
    unfold A
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      _ ≤ (‖E.symm.toContinuousLinearMap‖*‖T.toContinuousLinearMap‖)*
           (‖U.toContinuousLinearMap‖*‖L.toContinuousLinearMap‖) :=
        mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _) (by positivity)
      _ ≤ (‖E.symm.toContinuousLinearMap‖*1)*(1*γ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
          (mul_le_mul hU hOp (norm_nonneg _) (by norm_num)) (by positivity) (by positivity)
      _ = _ := by ring
  · funext x
    have hf : g x = φ (T (U (L x + α)-d)) := by
      simp only [g,affinePull_apply,ContinuousLinearEquiv.trans_apply,map_add,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply,Function.comp_apply,chartTest,
        ContinuousLinearMap.comp_apply,SchwartzMap.compSubConstCLM_apply,rotateTest_apply,
        T,U,d]
      rfl
    rw [hf]
    rw [show φ (T (U (L x+α)-d)) = f (E.symm (T (U (L x+α)-d)) + -E.symm b) from coordinatePull_apply _ _ _ _]
    congr 1
    simp only [map_add,map_sub,A,c,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    abel

#print axioms actual_cut_normalization_jet
end OSWRotatedCut


noncomputable section
open MeasureTheory Set LineDeriv
open scoped Topology ContDiff BigOperators FourierTransform SchwartzMap RealInnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

namespace OSWExplicitCost

private def multiplier {d : ℕ} (w v : Eucl d) : ℂ :=
  (2*Real.pi*inner ℝ w v : ℝ)*Complex.I

private theorem fourier_direction_eval {d : ℕ} (f : 𝓢(Eucl d,ℂ)) (w v : Eucl d) :
    (𝓕 (∂_{v} f : 𝓢(Eucl d,ℂ))) w = multiplier w v * (𝓕 f) w := by
  have h : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply, SchwartzMap.smulLeftCLM_apply h]
  change ((2:ℂ)*↑Real.pi*Complex.I) * ((inner ℝ w v : ℂ) * _) = _
  dsimp only [multiplier]
  push_cast
  ring

private theorem fourier_direction_power_eval {d : ℕ} (f : 𝓢(Eucl d,ℂ)) (w v : Eucl d)
    (k : ℕ) :
    (𝓕 (((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[k]) f)) w =
      (multiplier w v)^k * (𝓕 f) w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',fourier_direction_eval,ih,pow_succ',mul_assoc]

private theorem multiplier_norm {d : ℕ} (w v : Eucl d) :
    ‖multiplier w v‖ = 2*Real.pi*|inner ℝ w v| := by
  rw [multiplier,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*Real.pi)]

private theorem dominant_coordinate {d : ℕ} (hd : 0 < d) (w : Eucl d) :
    ∃ i : Fin d, ‖w‖ ≤ (((d:ℝ)+1)/(2*Real.pi)) * ‖multiplier w (EuclideanSpace.single i 1)‖ := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun i => ‖w i‖) ⟨⟨0,hd⟩,Finset.mem_univ _⟩
  refine ⟨i,?_⟩
  have hI : inner ℝ w (EuclideanSpace.single i 1) = w i := by
    rw [real_inner_comm,EuclideanSpace.inner_single_left]
    simp
  rw [multiplier_norm,hI,← Real.norm_eq_abs]
  have hM : (((d:ℝ)+1)/(2*Real.pi))*(2*Real.pi*‖w i‖) = ((d:ℝ)+1)*‖w i‖ := by
    field_simp
  rw [hM,PiLp.norm_eq_of_L2]
  apply (Real.sqrt_le_left (by positivity)).2
  calc
    _ ≤ ∑ _j : Fin d, ‖w i‖^2 := Finset.sum_le_sum (fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hi j (Finset.mem_univ _)) 2)
    _ = (d:ℝ)*‖w i‖^2 := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- Replace the Fourier seminorm in the actual cut proof by a finite,
explicit derivative order and one uniform L¹ envelope. -/
theorem weightedTorusCost_from_coordinate_integrals {d : ℕ} (hd : 0 < d)
    (m : ℕ) (f : 𝓢(Eucl d,ℂ)) (M : ℝ) (hM : 0 ≤ M)
    (h0 : (∫ x, ‖f x‖) ≤ M)
    (h : ∀ i : Fin d, (∫ x, ‖((fun g : 𝓢(Eucl d,ℂ) => ∂_{EuclideanSpace.single i (1:ℝ)} g)^[m+2*d]) f x‖) ≤ M) :
    weightedTorusCost f m ≤
      (2:ℝ)^(m+2*d)*M*(1+(((d:ℝ)+1)/(2*Real.pi))^(m+2*d)) := by
  let k := m+2*d
  let C := ((d:ℝ)+1)/(2*Real.pi)
  let g : 𝓢(Eucl d,ℂ) := 𝓕 f
  have h0' : SchwartzMap.seminorm ℂ 0 0 g ≤ M := by
    apply SchwartzMap.seminorm_le_bound _ _ _ _ hM
    intro w
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    exact (Real.norm_fourier_le_integral_norm (f : Eucl d → ℂ) w).trans h0
  have hk' : SchwartzMap.seminorm ℂ k 0 g ≤ M*C^k := by
    apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
    intro w
    rw [norm_iteratedFDeriv_zero]
    obtain ⟨i,hi⟩ := dominant_coordinate hd w
    let v : Eucl d := EuclideanSpace.single i 1
    have he := (Real.norm_fourier_le_integral_norm
      ((((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[k]) f : 𝓢(Eucl d,ℂ)) : Eucl d → ℂ) w).trans (h i)
    change ‖(𝓕 (((fun g : 𝓢(Eucl d,ℂ) => ∂_{v} g)^[k]) f)) w‖ ≤ M at he
    rw [fourier_direction_power_eval,norm_mul,norm_pow] at he
    calc
      _ ≤ (C*‖multiplier w v‖)^k*‖g w‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hi _) (norm_nonneg _)
      _ = C^k*(‖multiplier w v‖^k*‖g w‖) := by rw [mul_pow,mul_assoc]
      _ ≤ C^k*M := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := mul_comm _ _
  change (2:ℝ)^k*(SchwartzMap.seminorm ℂ 0 0 g+SchwartzMap.seminorm ℂ k 0 g) ≤ (2:ℝ)^k*M*(1+C^k)
  calc
    _ ≤ (2:ℝ)^k*(M+M*C^k) := mul_le_mul_of_nonneg_left (add_le_add h0' hk') (by positivity)
    _ = _ := by ring

#print axioms weightedTorusCost_from_coordinate_integrals

end OSWExplicitCost

namespace OSWNormBudget
open Set Filter MeasureTheory LineDeriv
open scoped Topology BigOperators ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWQuantifiedCellMeasures OSWExplicitCost

/-- Quantitative Fourier cost of the true normalized cut pullback. This
is the ordinary degree-linear jet bound on the original source test. -/
theorem weightedTorusCost_affine_from_unitJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (hd : 0 < d) (m : ℕ) (f : 𝓢(E,ℂ)) (g : 𝓢(Eucl d,ℂ))
    (A : Eucl d →L[ℝ] E) (b : E)
    (hcomp : (g : Eucl d → ℂ) = fun x => f (A x+b))
    (hg : tsupport (g : Eucl d → ℂ) ⊆ openCell d)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 1 ≤ L) (hA : ‖A‖ ≤ L)
    (hf : ∀ j ≤ m+2*d, ∀ x, ‖iteratedFDeriv ℝ j (f : E → ℂ) x‖ ≤ M) :
    weightedTorusCost g m ≤
      (2:ℝ)^(m+2*d)*(M*L^(m+2*d))*(1+(((d:ℝ)+1)/(2*Real.pi))^(m+2*d)) := by
  have he (j : ℕ) (hj : j ≤ m+2*d) (x : Eucl d) :
      ‖iteratedFDeriv ℝ j (g : Eucl d → ℂ) x‖ ≤ M*L^(m+2*d) := by
    rw [hcomp]
    exact (affine_jet_le f A b j x).trans
      (mul_le_mul (hf j hj _) ((pow_le_pow_left₀ (norm_nonneg _) hA _).trans
        (pow_le_pow_right₀ hL hj)) (by positivity) hM)
  have hm : 0 ≤ M*L^(m+2*d) := by positivity
  have h₀ := unitCell_direction_integral_bound g 0 0 (by simp) hg _
    hm (he 0 (Nat.zero_le _))
  simp only [Function.iterate_zero, id_eq] at h₀
  apply weightedTorusCost_from_coordinate_integrals hd m g _ hm h₀
  intro i
  exact unitCell_direction_integral_bound g (EuclideanSpace.single i (1:ℝ)) _
    (by simp [EuclideanSpace.single,PiLp.norm_single]) hg _ hm (he _ le_rfl)

#print axioms weightedTorusCost_affine_from_unitJet
end OSWNormBudget


namespace OSWRotatedCut
open Set Filter MeasureTheory LineDeriv
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWAbsoluteNormalization OSWForwardAtlas OSWNormBudget OSWQuantifiedCellMeasures

private def cutNumericalCoefficient (m n p : ℕ) (A b R τ : ℝ) : ℝ :=
  (physicalModeBudget p m A b (3*R+1) (cutMaskJet m p τ) *
    physicalModeBudget p n A b (3*R+1) (cutMaskJet n p τ)) *
    ((1+(τ/4)⁻¹)^((m+n)*p)*(∑' z : ℤ, intWeight z)^((m+n)*4))

private def packedJetCoefficient (N p : ℕ) (L : ℝ) : ℝ :=
  (2*L)^(N*p+2*(N*4))*(1+((((N*4:ℕ):ℝ)+1)/(2*Real.pi))^(N*p+2*(N*4)))

/-- A single genuine physical cut with all Fourier costs discharged
against jets in the common source chart. The test remains nonseparated. -/
theorem corrected_E0_rotated_affine_cauchy {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (hSum : Summable intWeight) :
    ∃ (p : ℕ) (A b : ℝ), 0 < A ∧ 0 ≤ b ∧
    ∀ {m n : ℕ} (X : Tuples ((m+1)+(n+1))) (Q : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
      (hQ : LinearMap.det Q.toLinearEquiv.toLinearMap = 1) {τ R : ℝ}
      (hτ : 0 < τ) (hR : 0 ≤ R)
      (hX : ∀ i, ‖X i‖ ≤ R)
      (hGap : ∀ i j, i < j → τ ≤ (Q (X j)) 0-(Q (X i)) 0)
      (E : Eucl (((m+1)+(n+1))*4) ≃L[ℝ] Tuples ((m+1)+(n+1))) (c : Tuples ((m+1)+(n+1)))
      (f : 𝓢(Eucl (((m+1)+(n+1))*4),ℂ)) (j : ℕ) (M L : ℝ),
      0 ≤ M → 1 ≤ L → (τ/4)*‖E.symm.toContinuousLinearMap‖ ≤ L →
      (∀ i ≤ ((m+1)+(n+1))*p+2*(((m+1)+(n+1))*4), ∀ y,
        ‖iteratedFDeriv ℝ i (f : Eucl (((m+1)+(n+1))*4) → ℂ) y‖ ≤ M) →
      let φ := coordinatePull E.symm (-E.symm c) f
      tsupport (φ : Tuples ((m+1)+(n+1)) → ℂ) ⊆ Metric.closedBall X (τ/256) →
      tsupport (φ : Tuples ((m+1)+(n+1)) → ℂ) ⊆ {x | strictChronological x} →
      let v := slotRotation ((m+1)+(n+1)) Q.symm (shiftSecondBlock (m+1) (n+1) 1)
      ‖F ((m+1)+(n+1)) (fun _ => PUnit.unit)
          (((fun g : Test ((m+1)+(n+1)) => ∂_{v} g)^[j]) φ)‖ ≤
        j.factorial * (cutNumericalCoefficient (m+1) (n+1) p A b R τ *
          packedJetCoefficient ((m+1)+(n+1)) p L * M) / (τ/8)^j := by
  obtain ⟨p,A,b,hA,hb,hCut⟩ := corrected_E0_rotated_suffix_calibrated h
  refine ⟨p,A,b,hA,hb,?_⟩
  intro m n X Q hQ τ R hτ hR hX hGap E c f j M L hM hL hE hD φ hφ hφord v
  obtain ⟨a,s,D,α,hs,ha,hsR,hScale,hInv,hEst⟩ := hCut X Q hQ hτ hR hX hGap
  obtain ⟨hg,hj⟩ := hEst φ j hφ hφord
  obtain ⟨C,d,hC,he⟩ := actual_cut_normalization_jet Q a s E c D α f
    (show 0 ≤ τ/4 by positivity) hScale
  let N := (m+1)+(n+1)
  let g := affinePull (D.trans (cutCoordEquiv N).symm) ((cutCoordEquiv N).symm α)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat N).symm (chartTest (m+1) (n+1) Q a s φ))
  let k := N*p+2*(N*4)
  let P := packedJetCoefficient N p L
  let B := cutNumericalCoefficient (m+1) (n+1) p A b R τ
  have hD' : ∀ i ≤ k, ∀ y, ‖iteratedFDeriv ℝ i (f : Eucl (N*4) → ℂ) y‖ ≤ M := hD
  have hg' : tsupport (g : Eucl (N*4) → ℂ) ⊆ openCell (N*4) := hg
  have hn : 0 < N*4 := by dsimp only [N]; positivity
  have hG := weightedTorusCost_affine_from_unitJet hn (N*p) f g C d he hg' hM hL (hC.trans hE) hD'
  have hG' : weightedTorusCost g ((m+1)*p+(n+1)*p) ≤ P*M := by
    rw [← Nat.add_mul]
    refine hG.trans_eq ?_
    dsimp only [P,packedJetCoefficient]
    rw [mul_pow]
    ring
  have hB := calibrated_budget_le hτ hR D hInv hSum (m := m+1) (n := n+1) (p := p)
    (A := A) (b := b) (R := R)
  have hB' : cutFourierBudget (m+1) (n+1) p A b R τ D ≤ B := hB
  have hBpos : 0 ≤ B := by
    have hSumPos : 0 ≤ ∑' z : ℤ, intWeight z := tsum_nonneg (by intro i; dsimp [intWeight]; positivity)
    have hMode (j : ℕ) : 0 ≤ physicalModeBudget p j A b (3*R+1) (cutMaskJet j p τ) := by
      unfold physicalModeBudget cutMaskJet
      positivity
    have hInv : 0 ≤ 1+(τ/4)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (hMode _) (hMode _))
      (mul_nonneg (pow_nonneg hInv _) (pow_nonneg hSumPos _))
  have hNum : cutFourierBudget (m+1) (n+1) p A b R τ D *
      weightedTorusCost g ((m+1)*p+(n+1)*p) ≤ B*P*M := by
    rw [mul_assoc]
    exact mul_le_mul hB' hG' (by unfold weightedTorusCost; positivity) hBpos
  refine hj.trans ?_
  have hs0 : 0 < s/2 := by linarith
  rw [div_le_div_iff₀ (pow_pos hs0 _) (by positivity)]
  calc
    _ ≤ ((j.factorial:ℝ)*(B*P*M)) * (τ/8)^j := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hNum (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show τ/8 ≤ s/2 by linarith) j)
      (by have hL0 : 0 ≤ L := zero_le_one.trans hL; unfold P packedJetCoefficient; positivity)

#print axioms corrected_E0_rotated_affine_cauchy
end OSWRotatedCut


namespace OSWForwardAtlas

open Set Filter LineDeriv Module
open scoped ContDiff Topology BigOperators RealInnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

/-- The quantitative inverse of the unnormalized four-direction frame,
independent of the number of spacetime slots. -/
private theorem tilt_coefficients_le {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (c : Fin 4 → ℝ) (i : Fin 4) :
    ‖c i‖ ≤ (5/δ)*‖∑ j : Fin 4, c j • tilt δ j‖ := by
  classical
  let x : Euclidean4 := ∑ j : Fin 4, c j • tilt δ j
  have hcoord (i : Fin 4) (hi : i ≠ 0) : x i = c i*δ := by
    change (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : Euclidean4 →L[ℝ] ℝ) x = _
    simp only [x,map_sum,map_smul,PiLp.proj_apply,smul_eq_mul,tilt_space δ i _ hi,mul_ite,mul_zero]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  have htime : x 0 = ∑ j : Fin 4, c j := by
    change (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 : Euclidean4 →L[ℝ] ℝ) x = _
    simp only [x,map_sum,map_smul,PiLp.proj_apply,smul_eq_mul,tilt_time,mul_one]
  have hsp (j : Fin 4) (hj : j ≠ 0) : ‖c j‖ ≤ ‖x‖/δ := by
    apply (le_div_iff₀ hδ).2
    have he := PiLp.norm_apply_le x j
    rw [hcoord j hj,norm_mul,Real.norm_of_nonneg hδ.le] at he
    exact he
  change ‖c i‖ ≤ _
  by_cases hi : i = 0
  · subst i
    let s := (Finset.univ : Finset (Fin 4)).erase 0
    have he : c 0 = x 0 - ∑ j ∈ s, c j := by
      rw [htime, ← Finset.sum_erase_add (Finset.univ : Finset (Fin 4)) c (Finset.mem_univ 0)]
      change _ = (∑ j ∈ s, c j)+c 0-(∑ j ∈ s,c j)
      exact (add_sub_cancel_left _ _).symm
    rw [he]
    have hs : (∑ j ∈ s, ‖c j‖) ≤ 4*(‖x‖/δ) := by
      calc
        _ ≤ ∑ _j ∈ s, ‖x‖/δ := Finset.sum_le_sum (fun j hj => hsp j (Finset.mem_erase.1 hj).1)
        _ = (s.card:ℝ)*(‖x‖/δ) := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (show s.card ≤ 4 by
            simpa only [Fintype.card_fin] using (Finset.card_le_univ s))
    have hfirst : ‖x 0‖ ≤ ‖x‖/δ := (PiLp.norm_apply_le x 0).trans (le_div_iff₀ hδ |>.2
      (mul_le_of_le_one_right (norm_nonneg _) hδ'))
    calc
      _ ≤ ‖x 0‖+‖∑ j ∈ s, c j‖ := norm_sub_le _ _
      _ ≤ ‖x‖/δ+(4*(‖x‖/δ)) := add_le_add hfirst ((norm_sum_le _ _).trans hs)
      _ = _ := by ring
  · refine (hsp i hi).trans ?_
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hδ]
    linarith [norm_nonneg x]

private theorem tilt_norm_le_two {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (j : Fin 4) :
    ‖tilt δ j‖ ≤ 2 := by
  by_cases hj : j = 0
  · simp [tilt,hj,timeVector_norm]
  · simp only [tilt,ite_eq_right hj]
    refine (norm_add_le _ _).trans ?_
    rw [timeVector_norm,norm_smul,Real.norm_of_nonneg hδ]
    have he : ‖EuclideanSpace.single j (1:ℝ)‖ = 1 := by
      simp [EuclideanSpace.single,PiLp.norm_single]
    rw [he,abs_one,mul_one]
    linarith

/-- After normalizing the four tilted axes for proper rotations, the
coordinate coefficients still cost at most 10/delta. This controls the
absolute affine Jacobian and derivative transport uniformly in degree. -/
theorem normalized_tilt_inverse {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (c : Fin 4 → ℝ) (i : Fin 4) :
    ‖c i‖ ≤ (10/δ)*‖∑ j : Fin 4, c j • (‖tilt δ j‖⁻¹ • tilt δ j)‖ := by
  let b := fun j : Fin 4 => c j * ‖tilt δ j‖⁻¹
  have hn (j : Fin 4) : 0 < ‖tilt δ j‖ := by
    have h := PiLp.norm_apply_le (tilt δ j) 0
    rw [tilt_time, norm_one] at h
    linarith
  have hsum : (∑ j : Fin 4, c j • (‖tilt δ j‖⁻¹ • tilt δ j)) =
      ∑ j : Fin 4, b j • tilt δ j := by simp only [b,smul_smul]
  have he : ‖c i‖ = ‖b i‖ * ‖tilt δ i‖ := by
    change ‖c i‖ = ‖c i * ‖tilt δ i‖⁻¹‖ * ‖tilt δ i‖
    rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),mul_assoc,
      inv_mul_cancel₀ (hn i).ne',mul_one]
  rw [hsum,he]
  calc
    _ ≤ ((5/δ)*‖∑ j : Fin 4, b j • tilt δ j‖)*2 :=
      mul_le_mul (tilt_coefficients_le hδ hδ' b i) (tilt_norm_le_two hδ.le hδ' i)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

#print axioms normalized_tilt_inverse
end OSWForwardAtlas
namespace OSWForwardAtlas
open Set Filter LineDeriv Module
open scoped ContDiff Topology BigOperators RealInnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

/-- Taking consecutive differences, rather than inverting a large opaque
matrix, doubles the inverse cost only. This keeps the absolute chart
Jacobian polynomial-per-coordinate in the degree and gap scale. -/
theorem suffix_coefficients_inverse {n : ℕ} (u : Fin 4 → Euclidean4) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ (c : Fin 4 → ℝ) (i : Fin 4), ‖c i‖ ≤ C*‖∑ a : Fin 4, c a • u a‖)
    (c : Fin n × Fin 4 → ℝ) (i : Fin n × Fin 4) :
    ‖c i‖ ≤ (2*C)*‖∑ j : Fin n × Fin 4, c j • suffixColumns u j‖ := by
  classical
  let r := fun j : Fin n => ∑ a : Fin 4, c (j,a) • u a
  let x : Tuples n := ∑ j : Fin n × Fin 4, c j • suffixColumns u j
  have hsum (j : Fin n) : x j = ∑ k ∈ Finset.Iic j, r k := by
    change (LinearMap.proj j : (Fin n → Euclidean4) →ₗ[ℝ] Euclidean4) x = _
    have hF : (Finset.univ.filter (fun k : Fin n => k≤j)) = Finset.Iic j := by ext k; simp
    simp only [x, map_sum,map_smul,LinearMap.proj_apply,Fintype.sum_prod_type,suffixColumns,smul_ite,
      smul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero,← Finset.sum_filter,hF,r]
  have hdiff (j : Fin n) : ‖r j‖ ≤ 2*‖x‖ := by
    by_cases hj : j.val = 0
    · have he : Finset.Iic j = {j} := by
        ext i
        rw [Finset.mem_Iic,Finset.mem_singleton]
        refine ⟨fun hi => Fin.ext (by simp only [Fin.le_def] at hi; omega),fun hi => hi.le⟩
      have hh := hsum j
      rw [he,Finset.sum_singleton] at hh
      rw [← hh]
      exact (norm_le_pi_norm x j).trans (by linarith [norm_nonneg x])
    · let p : Fin n := ⟨j.val-1,by omega⟩
      have hne : j ∉ Finset.Iic p := by rw [Finset.mem_Iic,Fin.le_def]; dsimp [p]; omega
      have hI : Finset.Iic j = insert j (Finset.Iic p) := by
        ext i
        rw [Finset.mem_Iic,Finset.mem_insert,Finset.mem_Iic,Fin.le_def,Fin.le_def,Fin.ext_iff]
        dsimp [p]
        omega
      have hJ := hsum j
      rw [hI,Finset.sum_insert hne,← hsum p] at hJ
      have he : r j = x j-x p := by rw [hJ,add_sub_cancel_right]
      rw [he]
      have hh := (norm_sub_le (x j) (x p)).trans
        (add_le_add (norm_le_pi_norm x j) (norm_le_pi_norm x p))
      exact hh.trans_eq (by ring)
  change ‖c i‖ ≤ (2*C)*‖x‖
  calc
    _ ≤ C*‖r i.1‖ := hU (fun a => c (i.1,a)) i.2
    _ ≤ C*(2*‖x‖) := mul_le_mul_of_nonneg_left (hdiff i.1) hC
    _ = _ := by ring

#print axioms suffix_coefficients_inverse
end OSWForwardAtlas
namespace OSWForwardAtlas
open Set Filter LineDeriv Module
open scoped ContDiff Topology BigOperators RealInnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWProperRotation

/-- An explicit common tilt and a uniform lower margin for every
projected time gap. The actual inverse frame estimate survives
simultaneous proper rotations and specialization to the suffix basis. -/
theorem quantitative_common_OS_charts {n : ℕ} (X : Tuples n) (τ R : ℝ)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hR : 0 ≤ R)
    (hX : ∀ i : Fin n, ‖X i‖ ≤ R)
    (hGap : ∀ i j : Fin n, i < j → τ ≤ X j 0 - X i 0) :
    ∃ Q : Fin 4 → (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4),
      (∀ j, LinearMap.det (Q j).toLinearEquiv.toLinearMap = 1) ∧
      (∀ (a : Fin 4) i j, i < j → τ/4 ≤ (Q a (X j)) 0 - (Q a (X i)) 0) ∧
      (∀ (c : Fin 4 → ℝ) (a : Fin 4),
        ‖c a‖ ≤ (80*(1+R)/τ) *
          ‖∑ j : Fin 4, c j • (Q j).symm (timeVector 1)‖) := by
  let δ := τ/(8*(1+R))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 := by
    dsimp [δ]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hv (j : Fin 4) : 0 < tilt δ j 0 := by rw [tilt_time]; norm_num
  choose Q hQ hP using fun j => time_rotation_from_positive_direction _ (hv j)
  have hc : δ*(2*R) ≤ τ/4 := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg hτ.le hR]
  refine ⟨Q,hQ,fun a i j hij => ?_,fun c a => ?_⟩
  · let z := X j-X i
    have hSz : |z a| ≤ 2*R := by
      change ‖z a‖ ≤ _
      exact (PiLp.norm_apply_le z a).trans ((norm_sub_le _ _).trans (by linarith [hX j,hX i]))
    have hθ : τ/2 ≤ inner ℝ (tilt δ a) z := by
      by_cases ha : a = 0
      · rw [tilt,ite_eq_left ha,add_zero,inner_timeVector]
        change τ/2 ≤ X j 0-X i 0
        linarith [hGap i j hij]
      · rw [tilt,ite_eq_right ha,inner_add_left,inner_timeVector,real_inner_smul_left,
          EuclideanSpace.inner_single_left]
        simp only [map_one,one_mul]
        have he := mul_le_mul_of_nonneg_left (abs_le.mp hSz).1 hδ.le
        change τ/2 ≤ X j 0-X i 0+δ*z a
        linarith [hGap i j hij,hc]
    have hn : 0 < ‖tilt δ a‖ := lt_of_lt_of_le (norm_pos_iff.2 (show tilt δ a ≠ 0 by
      intro h; simpa only [tilt_time,PiLp.zero_apply,one_ne_zero] using congrArg (fun x : Euclidean4 => x 0) h)) le_rfl
    rw [hP,hP,← mul_sub,← inner_sub_right,← div_eq_inv_mul]
    apply (le_div_iff₀ hn).2
    calc
      _ ≤ (τ/4)*2 := mul_le_mul_of_nonneg_left (tilt_norm_le_two hδ.le hδ' a) (by positivity)
      _ = τ/2 := by ring
      _ ≤ _ := hθ
  · have he (j : Fin 4) := direction_eq_norm_smul (hP j)
    simp_rw [he]
    have he' : 10/δ = 80*(1+R)/τ := by dsimp only [δ]; field_simp; norm_num
    rw [← he']
    exact normalized_tilt_inverse hδ hδ' c a

#print axioms quantitative_common_OS_charts
end OSWForwardAtlas

namespace OSWForwardAtlas
open Set Filter MeasureTheory LineDeriv Module
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWAbsoluteNormalization OSWNormBudget OSWCellCutoff

/-- One explicit physical source cell serves every rotated suffix chart. -/
theorem quantitative_common_source_cell {n : ℕ} (X : Tuples n) {τ R : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hR : 0 ≤ R)
    (hX : ∀ i : Fin n, ‖X i‖ ≤ R)
    (hGap : ∀ i j : Fin n, i < j → τ ≤ X j 0-X i 0) :
    let r := (τ/512)/(2*(((n*4:ℕ):ℝ)+1)^2)
    ∃ (Q : Fin 4 → (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4))
      (E : Eucl (n*4) ≃L[ℝ] Tuples n) (a : Tuples n),
      (∀ i, LinearMap.det (Q i).toLinearEquiv.toLinearMap = 1) ∧
      (∀ (k : Fin 4) i j, i < j → τ/4 ≤ (Q k (X j)) 0-(Q k (X i)) 0) ∧
      (∀ i, E (EuclideanSpace.single i (1:ℝ)) =
        r•suffixColumns (fun j => (Q j).symm (timeVector 1)) (finProdFinEquiv.symm i)) ∧
      ‖E.symm.toContinuousLinearMap‖ ≤ (((n*4:ℕ):ℝ)+1)*(160*(1+R)/τ)*r⁻¹ ∧
      ((fun y => E y+a) '' outerCube (n*4)) ⊆ Metric.closedBall X (τ/1024) ∧
      X ∈ (fun y => E y+a) '' innerCube (n*4) := by
  intro r
  obtain ⟨Q,hQ,hQGap,hcoef⟩ := quantitative_common_OS_charts X τ R hτ hτ₁ hR hX hGap
  let u : Fin 4 → Euclidean4 := fun j => (Q j).symm (timeVector 1)
  have hu : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hl := hcoef g i
    change ‖g i‖ ≤ 80*(1+R)/τ * ‖∑ j, g j • u j‖ at hl
    rw [hg,norm_zero,mul_zero] at hl
    exact norm_le_zero_iff.mp hl
  let b := suffixBasis (n := n) u hu
  let e : Fin n × Fin 4 ≃ Fin (n*4) := finProdFinEquiv
  let B := b.reindex e
  have hB (i : Fin (n*4)) : B i = suffixColumns u (e.symm i) := by simp [B,b]
  have hcol (i : Fin (n*4)) : ‖B i‖ ≤ 1 := by
    rw [hB,pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    dsimp only [suffixColumns,u]
    split_ifs
    · simp [LinearIsometryEquiv.norm_map,timeVector,EuclideanSpace.single,PiLp.norm_single]
    · simp
  have hC (x : Tuples n) (i : Fin (n*4)) : ‖B.repr x i‖ ≤ (160*(1+R)/τ)*‖x‖ := by
    let f (j : Fin n × Fin 4) := b.repr x j
    have hs : (∑ j : Fin n × Fin 4, f j • suffixColumns u j) = x := by
      simpa only [f,b,suffixBasis_apply] using b.sum_repr x
    have hh := suffix_coefficients_inverse u (show 0 ≤ 80*(1+R)/τ by positivity) hcoef f (e.symm i)
    rw [hs] at hh
    rw [show 2*(80*(1+R)/τ) = 160*(1+R)/τ by ring] at hh
    simpa only [B,Module.Basis.repr_reindex_apply,f] using hh
  obtain ⟨E,a,hE,hInv,hCell,hXCell⟩ := calibrated_basis_cell B hcol
    (show 0 ≤ 160*(1+R)/τ by positivity) (show 0 < τ/512 by positivity) hC X
  refine ⟨Q,E,a,hQ,hQGap,fun i => ?_,hInv,?_,hXCell⟩
  · rw [hE,hB]
  · simpa only [outerCube,show (τ/512)/2 = τ/1024 by ring] using hCell

/-- The chosen common cut cell stays in the original strictly ordered
chamber as well as in all the rotated support balls. -/
theorem common_source_cell_chronological {n : ℕ} (X : Tuples n) {τ : ℝ} (hτ : 0 < τ)
    (hGap : ∀ i j : Fin n, i < j → τ ≤ X j 0-X i 0) :
    Metric.closedBall X (τ/1024) ⊆ {y | strictChronological y} := by
  intro y hy i j hij
  have hn : ‖y-X‖ ≤ τ/1024 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
  have hδ (i : Fin n) : |y i 0-X i 0| ≤ τ/1024 :=
    ((PiLp.norm_apply_le ((y-X) i) 0).trans (norm_le_pi_norm (y-X) i)).trans hn
  linarith [(abs_le.mp (hδ i)).2,(abs_le.mp (hδ j)).1,hGap i j hij]

#print axioms quantitative_common_source_cell
#print axioms common_source_cell_chronological
end OSWForwardAtlas


namespace OSWForwardAtlas
open Set Filter MeasureTheory LineDeriv Module
open scoped Topology BigOperators ContDiff SchwartzMap InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWAbsoluteNormalization OSWNormBudget OSWCellCutoff

private theorem cutNumericalCoefficient_nonneg {m n p : ℕ} {A b R τ : ℝ}
    (hτ : 0 < τ) (hR : 0 ≤ R) : 0 ≤ cutNumericalCoefficient m n p A b R τ := by
  have hg : 0 ≤ ∑' i : ℤ, intWeight i := tsum_nonneg (fun _ => by dsimp [intWeight]; positivity)
  unfold cutNumericalCoefficient physicalModeBudget cutMaskJet
  positivity

private def degreeCutCeiling (N p : ℕ) (A b R τ : ℝ) :=
  ∑ m ∈ Finset.range (N+1), ∑ n ∈ Finset.range (N+1), cutNumericalCoefficient m n p A b R τ

private theorem numericalCut_le_degreeCeiling {m n N p : ℕ} {A b R τ : ℝ}
    (hm : m ≤ N) (hn : n ≤ N) (hτ : 0 < τ) (hR : 0 ≤ R) :
    cutNumericalCoefficient m n p A b R τ ≤ degreeCutCeiling N p A b R τ := by
  unfold degreeCutCeiling
  have h1 : cutNumericalCoefficient m n p A b R τ ≤
      ∑ j ∈ Finset.range (N+1), cutNumericalCoefficient m j p A b R τ :=
    Finset.single_le_sum (f := fun j => cutNumericalCoefficient m j p A b R τ)
      (fun _ _ => cutNumericalCoefficient_nonneg hτ hR) (Finset.mem_range_succ_iff.mpr hn)
  exact h1.trans (Finset.single_le_sum
    (f := fun i => ∑ j ∈ Finset.range (N+1), cutNumericalCoefficient i j p A b R τ)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => cutNumericalCoefficient_nonneg hτ hR))
    (Finset.mem_range_succ_iff.mpr hm))

/-- Uniform-order tested Cauchy control in the common physical source
cell, including translation columns and order zero. The input is the
original OS distribution and output tests are arbitrary Schwartz tests. -/
theorem corrected_OS_common_source_Cauchy {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (hSum : Summable intWeight) :
    ∃ (p : ℕ) (A b : ℝ), 0 < A ∧ 0 ≤ b ∧
    ∀ {n : ℕ} (hn : 2 ≤ n) (X : Tuples n) {τ R : ℝ}
      (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hR : 0 ≤ R)
      (hX : ∀ i, ‖X i‖ ≤ R)
      (hGap : ∀ i j : Fin n, i < j → τ ≤ X j 0-X i 0),
      let r := (τ/512)/(2*(((n*4:ℕ):ℝ)+1)^2)
      ∃ (E : Eucl (n*4) ≃L[ℝ] Tuples n) (a : Tuples n),
        ‖E.symm.toContinuousLinearMap‖ ≤ (((n*4:ℕ):ℝ)+1)*(160*(1+R)/τ)*r⁻¹ ∧
        ((fun y => E y+a) '' outerCube (n*4)) ⊆ Metric.closedBall X (τ/1024) ∧
        X ∈ (fun y => E y+a) '' innerCube (n*4) ∧
        let T := (F n (fun _ => PUnit.unit)).comp (coordinatePull E.symm (-E.symm a))
        let L := max 1 ((τ/16)*‖E.symm.toContinuousLinearMap‖)
        let C := degreeCutCeiling n p A b R (τ/4) * packedJetCoefficient n p L
        ∀ (i : Fin (n*4)) (f : 𝓢(Eucl (n*4),ℂ)) (q : ℕ) (M : ℝ),
          tsupport (f : Eucl (n*4) → ℂ) ⊆ outerCube (n*4) → 0 ≤ M →
          (∀ j ≤ n*p+2*(n*4), ∀ y, ‖iteratedFDeriv ℝ j (f : Eucl (n*4) → ℂ) y‖ ≤ M) →
            ‖T (((fun g : 𝓢(Eucl (n*4),ℂ) => ∂_{EuclideanSpace.single i (1:ℝ)} g)^[q]) f)‖ ≤
              (q.factorial:ℝ)*C*M := by
  obtain ⟨p,A,b,hA,hb,hCut⟩ := corrected_E0_rotated_affine_cauchy h hSum
  refine ⟨p,A,b,hA,hb,?_⟩
  intro n hn X τ R hτ hτ₁ hR hX hGap r
  obtain ⟨Q,E,a,hQ,hQGap,hE,hInv,hCell,hXCell⟩ := quantitative_common_source_cell X hτ hτ₁ hR hX hGap
  refine ⟨E,a,hInv,hCell,hXCell,?_⟩
  intro T L C i f q M hf hM hD
  let B := coordinatePull E.symm (-E.symm a)
  have hSupp : tsupport (B f : Tuples n → ℂ) ⊆ Metric.closedBall X (τ/1024) := by
    change tsupport (coordinatePull E.symm (-E.symm a) f : Tuples n → ℂ) ⊆ _
    rw [coordinatePull_tsupport]
    intro x hx
    apply hCell
    refine ⟨E.symm x + -E.symm a,hf hx,?_⟩
    simp only [map_add,map_neg,ContinuousLinearEquiv.apply_symm_apply,neg_add_cancel_right]
  have hOrd := hSupp.trans (common_source_cell_chronological X hτ hGap)
  have hr : 0 < r := by dsimp [r]; positivity
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : ((τ/4)/4)*‖E.symm.toContinuousLinearMap‖ ≤ L := by
    rw [show (τ/4)/4 = τ/16 by ring]
    exact le_max_right _ _
  have hC : 0 ≤ C := by
    have hcol : 0 ≤ degreeCutCeiling n p A b R (τ/4) :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        cutNumericalCoefficient_nonneg (by positivity) hR))
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    dsimp only [C,packedJetCoefficient]
    positivity
  have hPositive (j : Fin n) (k : Fin 4) (hq : j.val ≠ 0) (l : ℕ) :
      ‖F n (fun _ => PUnit.unit) (((fun g : Test n =>
        ∂_{suffixColumns (fun i => (Q i).symm (timeVector 1)) (j,k)} g)^[l]) (B f))‖ ≤
        (l.factorial:ℝ)*C*M/(τ/32)^l := by
    obtain ⟨m,j',heq,hj⟩ : ∃ m j' : ℕ, n = (m+1)+(j'+1) ∧ j.val = m+1 := by
      refine ⟨j.val-1,n-j.val-1,?_ ,?_⟩ <;> omega
    subst n
    have hSup : tsupport (B f : Tuples ((m+1)+(j'+1)) → ℂ) ⊆ Metric.closedBall X ((τ/4)/256) := by
      rwa [show (τ/4)/256 = τ/1024 by ring]
    have hEpot := hCut X (Q k) (hQ k) (show 0 < τ/4 by positivity) hR hX
      (hQGap k) E a f l M L hM hL hL' hD hSup hOrd
    rw [suffixColumns_eq_actual_shift Q j hj k]
    refine hEpot.trans ?_
    rw [show (τ/4)/8 = τ/32 by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_assoc (l.factorial:ℝ) C M]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hco := numericalCut_le_degreeCeiling (m := m+1) (n := j'+1)
      (N := (m+1)+(j'+1)) (p := p) (A := A) (b := b) (R := R)
      (τ := τ/4) (by omega) (by omega) (by positivity) hR
    have hP : 0 ≤ packedJetCoefficient ((m+1)+(j'+1)) p L := by
      have hL₀ : 0 ≤ L := zero_le_one.trans hL
      unfold packedJetCoefficient
      positivity
    simpa only [C,mul_assoc] using (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hco hP) hM)
  let v : Eucl (n*4) := EuclideanSpace.single i 1
  let j : Fin n × Fin 4 := finProdFinEquiv.symm i
  let u := suffixColumns (fun k => (Q k).symm (timeVector 1)) j
  by_cases hq : q = 0
  · subst q
    let k : Fin n := ⟨1,by omega⟩
    simp only [Function.iterate_zero,id_eq,Nat.factorial_zero,Nat.cast_one,one_mul]
    change ‖F n (fun _ => PUnit.unit) (B f)‖ ≤ C*M
    simpa only [Function.iterate_zero,id_eq,Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,div_one]
      using hPositive k 0 (by simp [k]) 0
  have he : B (((fun g : 𝓢(Eucl (n*4),ℂ) => ∂_{v} g)^[q]) f) =
      (r:ℂ)^q • (((fun g : Test n => ∂_{u} g)^[q]) (B f)) := by
    have he₀ := direction_affinePull E.symm (-E.symm a) (E v) f q
    rw [ContinuousLinearEquiv.symm_apply_apply] at he₀
    change (((fun g : Test n => ∂_{E v} g)^[q]) (B f)) =
        B (((fun g : 𝓢(Eucl (n*4),ℂ) => ∂_{v} g)^[q]) f) at he₀
    rw [← he₀,hE,direction_scale]
  change ‖F n _ (B (((fun g : 𝓢(Eucl (n*4),ℂ) => ∂_{v} g)^[q]) f))‖ ≤ _
  rw [he,map_smul,norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
  by_cases hj : j.1.val = 0
  · have hu : u = fun _ : Fin n => (Q j.2).symm (timeVector 1) := by
      funext k
      change (if j.1 ≤ k then (Q j.2).symm (timeVector 1) else 0) = _
      exact ite_eq_left (by simp [Fin.le_def,hj])
    have hm := collisionFlat_of_chronological_support (B f) hOrd
    rw [hu,OSWTestedDirectionTranslation.corrected_tested_global_direction_zero h (B f)
      hm (fun _ => PUnit.unit) ((Q j.2).symm (timeVector 1)) (Nat.pos_of_ne_zero hq),norm_zero,mul_zero]
    positivity
  · have hu := hPositive j.1 j.2 hj q
    change ‖F n (fun _ => PUnit.unit) (((fun g : Test n => ∂_{u} g)^[q]) (B f))‖ ≤ _ at hu
    have hrsmall : r ≤ τ/32 := by
      dsimp only [r]
      apply (div_le_iff₀ (by positivity)).2
      have hN : 1 ≤ (((n*4:ℕ):ℝ)+1)^2 := one_le_pow₀ (show (1:ℝ) ≤ ((n*4:ℕ):ℝ)+1 by linarith [show 0 ≤ ((n*4:ℕ):ℝ) by positivity])
      nlinarith [mul_le_mul_of_nonneg_left hN hτ.le]
    have hp : r^q ≤ (τ/32)^q := pow_le_pow_left₀ hr.le hrsmall _
    have hJ : 0 ≤ (q.factorial:ℝ)*C*M := by positivity
    have hτp : 0 < (τ/32)^q := by positivity
    calc
      _ ≤ r^q*(((q.factorial:ℝ)*C*M)/(τ/32)^q) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = (r^q*((q.factorial:ℝ)*C*M))/(τ/32)^q := (mul_div_assoc _ _ _).symm
      _ ≤ _ := (div_le_iff₀ hτp).2 ((mul_le_mul_of_nonneg_right hp hJ).trans_eq (mul_comm _ _))

#print axioms corrected_OS_common_source_Cauchy
end OSWForwardAtlas



namespace OSWActualAnalyticSeed
open Set Filter MeasureTheory LineDeriv
open scoped Topology ContDiff BigOperators SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWCellCutoff OSWQuantifiedCellMeasures
theorem quantitative_density_from_directional_bounds {d : ℕ} (T : 𝓢(Eucl d,ℂ) →L[ℂ] ℂ)
    (s : ℕ) (A M : ℝ) (hA : 0 < A) (hM : 0 ≤ M)
    (hT : ∀ (i : Fin d) (g : 𝓢(Eucl d,ℂ)) (r : ℕ) (U : ℝ),
      tsupport (g : Eucl d → ℂ) ⊆ outerCube d →
      0 ≤ U → (∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l g ≤ U) →
      ‖T (((fun f : 𝓢(Eucl d,ℂ) => ∂_{EuclideanSpace.single i (1:ℝ)} f)^[r]) g)‖ ≤
        M*A^r*(r.factorial : ℝ)*U)
    (hT₀ : ∀ (g : 𝓢(Eucl d,ℂ)) (U : ℝ), tsupport (g : Eucl d → ℂ) ⊆ outerCube d →
      0 ≤ U → (∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l g ≤ U) → ‖T g‖ ≤ M*U) :
    let R := (d:ℝ)+1
    let b := 10*((d:ℝ)+1)
    let aπ := 1+2*Real.pi
    let J := max 1 (((d:ℝ)+2)/(2*Real.pi))
    let L := J * max 1 (A*Real.exp (b/A))
    let t := s+2*d
    let Z := ∑' j : KVec d, ∏ i, intWeight (j i)
    let C := M * (R*(2*b)*aπ)^s * Real.exp (b*((s:ℝ)+1)/A)
    let C' := C * (((t:ℝ)+s+1)^(s+t)*L^t)
    ∃ g : Eucl d → ℂ, Continuous g ∧ AnalyticOnNhd ℝ g (innerCube d) ∧
      (∀ x ∈ innerCube d, ‖g x‖ ≤ C'*Z) ∧
      ∀ f : 𝓢(Eucl d,ℂ), tsupport (f : Eucl d → ℂ) ⊆ innerCube d →
        T f = ∫ x, g x*f x := by
  classical
  intro R b aπ J L t Z C C'
  have hR : 1 ≤ R := by dsimp [R]; linarith [show (0:ℝ) ≤ d by positivity]
  have hr (x : Eucl d) (hx : x ∈ outerCube d) : x ∈ Metric.closedBall (0:Eucl d) R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) (by dsimp [R]; positivity)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : Fin d, (1:ℝ)^2 := Finset.sum_le_sum (fun i _ => by
        apply pow_le_pow_left₀ (norm_nonneg _) _ _
        rw [Real.norm_eq_abs,abs_le]
        have hi := abs_le.mp (hx i)
        constructor <;> linarith)
      _ ≤ _ := by dsimp [R]; simp; nlinarith [show 0 ≤ (d:ℝ) by positivity]
  let A' := aπ*((2:ℝ)^(s+t)*L)
  let Z := ∑' j : KVec d, ∏ i, intWeight (j i)
  have haπ : 1 ≤ aπ := by dsimp only [aπ]; linarith [Real.pi_pos]
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hA' : 0 < A' := by dsimp only [A']; positivity
  have hC' : 0 ≤ C' := by dsimp only [C',C]; positivity
  have hZ : 0 ≤ Z := tsum_nonneg fun j => by
    apply Finset.prod_nonneg
    intro i _
    unfold intWeight
    positivity
  have hMom (q : ℕ) : ∃ a : 𝓢(Eucl d,ℂ), tsupport (a : Eucl d → ℂ) ⊆ outerCube d ∧
      EqOn (a : Eucl d → ℂ) (fun _ => 1) (innerCube d) ∧
      (∀ k ≤ q, Summable (fun j : KVec d =>
        ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^k)) ∧
      (∑' j : KVec d, ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^q) ≤
        (C'*Z)*A'^q*(q.factorial : ℝ) := by
    let N := q+s+2*d+s
    obtain ⟨a,haS,haP,haD⟩ := exists_cell_cutoff d N
    have hD (k : ℕ) (hk : k ≤ N) (x : Eucl d) :
        ‖iteratedFDeriv ℝ k (a : Eucl d → ℂ) x‖ ≤
          (10*((d:ℝ)+1)*((q:ℝ)+s+2*d+s+1))^k := by
      apply (haD k hk x).trans
      apply pow_le_pow_left₀ (by positivity)
      dsimp only [N]
      push_cast
      gcongr
      linarith
    have hB (j : KVec d) :
        ‖T (maskedPhase a (latticePoint j))‖ * (aπ*(1+‖latticePoint j‖))^q ≤
          C' * A'^q * (q.factorial : ℝ) * ∏ i, intWeight (j i) :=
      cauchy_cell_moment_pointwise T q s R A M hR hA hM a (outerCube d) haS
        (fun x hx => (by
          have he := hr x (haS hx)
          simp only [Metric.mem_closedBall,dist_zero_right] at he
          exact he)) hD hT hT₀ j
    let f := fun j : KVec d => C' * A'^q * (q.factorial : ℝ) * ∏ i, intWeight (j i)
    have hf : Summable f := (gridWeight_summable d).mul_left _
    have hq (k : ℕ) (hk : k ≤ q) (j : KVec d) :
        ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^k ≤ f j := by
      refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hB j)
      have h₁ : 2*Real.pi*‖latticePoint j‖ ≤ aπ*(1+‖latticePoint j‖) := by
        dsimp only [aπ]
        nlinarith [Real.pi_pos,norm_nonneg (latticePoint j)]
      refine (pow_le_pow_left₀ (by positivity) h₁ k).trans ?_
      exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le haπ
        (by linarith [norm_nonneg (latticePoint j)])) hk
    have hsum (k : ℕ) (hk : k ≤ q) :
        Summable (fun j : KVec d => ‖T (maskedPhase a (latticePoint j))‖ * (2*Real.pi*‖latticePoint j‖)^k) :=
      hf.of_nonneg_of_le (fun _ => by positivity) (hq k hk)
    refine ⟨a,haS,haP,hsum,?_⟩
    apply ((hsum q le_rfl).tsum_le_tsum (hq q le_rfl) hf).trans_eq
    dsimp only [f]
    rw [tsum_mul_left]
    change (C'*A'^q*(q.factorial:ℝ))*Z = _
    ring
  obtain ⟨g,hg,ha,hJ,hRepr⟩ := analytic_seed_of_moment_bounds T
    (show 0 ≤ C'*Z by positivity) hA' hMom
  refine ⟨g,hg,ha,fun x hx => ?_,hRepr⟩
  simpa only [norm_iteratedFDeriv_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one] using hJ 0 x hx


#print axioms quantitative_density_from_directional_bounds
end OSWActualAnalyticSeed

namespace OSWAbsoluteNormalization
open Set Filter MeasureTheory LineDeriv
open scoped Topology BigOperators ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWForwardAtlas OSWNormBudget OSWCellCutoff OSWActualAnalyticSeed
open OSWQuantifiedCellMeasures

private def explicitSeedFactor (d s : ℕ) : ℝ :=
  let b := 10*((d:ℝ)+1)
  let aπ := 1+2*Real.pi
  let J := max 1 (((d:ℝ)+2)/(2*Real.pi))
  let L := J * max 1 (b*Real.exp 1)
  let t := s+2*d
  (((d:ℝ)+1)*(2*b)*aπ)^s * Real.exp ((s:ℝ)+1) *
    ((((t:ℝ)+s+1)^(s+t)*L^t)) * (∑' j : KVec d, ∏ i, intWeight (j i))

private def explicitInverseBudget (n : ℕ) (τ R : ℝ) : ℝ :=
  (((n*4:ℕ):ℝ)+1)*(160*(1+R)/τ)*((τ/512)/(2*(((n*4:ℕ):ℝ)+1)^2))⁻¹

private def explicitRealDensityBudget (n p : ℕ) (A b R τ : ℝ) : ℝ :=
  let I := explicitInverseBudget n τ R
  let L := max 1 ((τ/16)*I)
  (((n*4).factorial:ℝ)*I^(n*4)) *
    (degreeCutCeiling n p A b R (τ/4) * packedJetCoefficient n p L *
      explicitSeedFactor (n*4) (n*p+2*(n*4)))

/-- The normalized value of the original real OS distribution has an
explicit uniform-degree bound on every genuinely ordered configuration.
The normalization uses the true affine Jacobian, not a point functional. -/
theorem corrected_OS_canonical_quantitative_density {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (hSum : Summable intWeight) :
    ∃ (p : ℕ) (A b : ℝ), 0 < A ∧ 0 ≤ b ∧
    ∀ {n : ℕ} (hn : 2 ≤ n) (X : Tuples n) {τ R : ℝ}
      (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hR : 0 ≤ R)
      (hX : ∀ i, ‖X i‖ ≤ R)
      (hGap : ∀ i j : Fin n, i < j → τ ≤ X j 0-X i 0),
      ∃ (U : Set (Eucl (n*4))) (g : Eucl (n*4) → ℂ),
        IsOpen U ∧ canonicalAbsoluteCoords n X ∈ U ∧ Continuous g ∧ AnalyticOnNhd ℝ g U ∧
        ‖g (canonicalAbsoluteCoords n X)‖ ≤ explicitRealDensityBudget n p A b R τ ∧
        ∀ f : 𝓢(Eucl (n*4),ℂ), tsupport (f : Eucl (n*4) → ℂ) ⊆ U →
          canonicalAbsoluteDistribution F n f = ∫ y, g y*f y := by
  obtain ⟨p,A,b,hA,hb,hSource⟩ := corrected_OS_common_source_Cauchy h hSum
  refine ⟨p,A,b,hA,hb,?_⟩
  intro n hn X τ R hτ hτ₁ hR hX hGap
  obtain ⟨E,a,hI,hCell,hXCell,hE⟩ := hSource hn X hτ hτ₁ hR hX hGap
  let I0 := explicitInverseBudget n τ R
  let L0 := max 1 ((τ/16)*I0)
  let C := degreeCutCeiling n p A b R (τ/4)*packedJetCoefficient n p L0
  let T := (F n (fun _ => PUnit.unit)).comp (coordinatePull E.symm (-E.symm a))
  let d := n*4
  let s := n*p+2*d
  let B := 10*((d:ℝ)+1)
  have hB : 1 ≤ B := by dsimp [B]; linarith [show (0:ℝ) ≤ d from by positivity]
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hc0 : 0 ≤ degreeCutCeiling n p A b R (τ/4) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
      (fun _ _ => cutNumericalCoefficient_nonneg (by positivity) hR))
  have hL0 : 0 ≤ L0 := zero_le_one.trans (le_max_left _ _)
  have hC : 0 ≤ C := by dsimp [C,packedJetCoefficient]; positivity
  have hcoef : degreeCutCeiling n p A b R (τ/4) *
      packedJetCoefficient n p (max 1 ((τ/16)*‖E.symm.toContinuousLinearMap‖)) ≤ C := by
    have hI' : ‖E.symm.toContinuousLinearMap‖ ≤ I0 := hI
    have he := max_le_max_left (1:ℝ) (mul_le_mul_of_nonneg_left hI' (by positivity : 0 ≤ τ/16))
    dsimp only [C,packedJetCoefficient,L0]
    gcongr
  have hT (i : Fin d) (f : 𝓢(Eucl d,ℂ)) (q : ℕ) (V : ℝ)
      (hS : tsupport (f : Eucl d → ℂ) ⊆ outerCube d) (hV : 0 ≤ V)
      (hW : ∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l f ≤ V) :
      ‖T (((fun g : 𝓢(Eucl d,ℂ) => ∂_{EuclideanSpace.single i (1:ℝ)} g)^[q]) f)‖ ≤
        C*B^q*(q.factorial:ℝ)*V := by
    have hJ (j : ℕ) (hj : j ≤ s) (y : Eucl d) :
        ‖iteratedFDeriv ℝ j (f : Eucl d → ℂ) y‖ ≤ V := by
      have hb : ‖iteratedFDeriv ℝ j (f : Eucl d → ℂ) y‖ ≤ SchwartzMap.seminorm ℂ 0 j f := by
        simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm ℂ 0 j f y
      exact hb.trans (hW 0 (Nat.zero_le _) j hj)
    refine (hE i f q V hS hV hJ).trans ?_
    calc
      _ ≤ (q.factorial:ℝ)*C*V := by gcongr
      _ ≤ (q.factorial:ℝ)*C*V * B^q := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB)
      _ = _ := by ring
  have hT₀ (f : 𝓢(Eucl d,ℂ)) (V : ℝ)
      (hS : tsupport (f : Eucl d → ℂ) ⊆ outerCube d) (hV : 0 ≤ V)
      (hW : ∀ k ≤ s, ∀ l ≤ s, SchwartzMap.seminorm ℂ k l f ≤ V) :
      ‖T f‖ ≤ C*V := by
    let i : Fin d := ⟨0,by dsimp only [d]; omega⟩
    simpa only [Function.iterate_zero,id_eq,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one] using
      hT i f 0 V hS hV hW
  obtain ⟨g,hg,ha,hG,hRep⟩ := quantitative_density_from_directional_bounds T s B C hB0 hC hT hT₀
  let Q := canonicalAbsoluteCoords n
  let L := E.trans Q
  let a' := Q a
  let J := fun y => L y+a'
  let U := J '' innerCube d
  let u := fun y => (|(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| : ℝ) • g (L.symm (y-a'))
  have hJ (y : Eucl d) : J y = Q (E y+a) := (map_add Q _ _).symm
  obtain ⟨hu,huA,hInt⟩ := affine_density_exact L a' g hg ha
  have hOpen : IsOpen U :=
    (L.toHomeomorph.trans (Homeomorph.addRight a')).isOpenMap _ (innerCube_open d)
  obtain ⟨x,hx,hXeq⟩ := hXCell
  change E x+a = X at hXeq
  have hloc : Q X ∈ U := ⟨x,hx,(hJ x).trans (congrArg Q hXeq)⟩
  refine ⟨U,u,hOpen,hloc,hu,huA,?_ ,?_⟩
  · have hP : L.symm (Q X-a') = x := by
      have he : Q X-a' = L x := by
        rw [← hXeq,map_add]
        change Q (E x)+Q a-Q a = Q (E x)
        rw [add_sub_cancel_right]
      rw [he,L.symm_apply_apply]
    have hx' : ‖g x‖ ≤ C * explicitSeedFactor d s := by
      have h := hG x hx
      have hAeq : (10*(((n*4:ℕ):ℝ)+1) * ((s:ℝ)+1))/B = (s:ℝ)+1 := by
        change (B*((s:ℝ)+1))/B = _
        field_simp [hB0.ne']
      dsimp only [explicitSeedFactor]
      have hOne : (10*(((n*4:ℕ):ℝ)+1))/B = 1 := div_self hB0.ne'
      rw [hAeq,hOne] at h
      exact h.trans_eq (by dsimp only [B]; ring)
    have hLinv : ‖L.symm.toContinuousLinearMap‖ ≤ I0 := by
      change ‖E.symm.toContinuousLinearMap.comp Q.symm.toContinuousLinearMap‖ ≤ _
      have hQinv := OSWRotatedCut.canonicalAbsoluteCoords_symm_opNorm_le n
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hI' : ‖E.symm.toContinuousLinearMap‖ ≤ I0 := hI
      have hQ' : ‖Q.symm.toContinuousLinearMap‖ ≤ 1 := hQinv
      have hv : ‖E.symm.toContinuousLinearMap‖*‖Q.symm.toContinuousLinearMap‖ ≤ I0*1 :=
        mul_le_mul hI' hQ' (norm_nonneg _) ((norm_nonneg _).trans hI')
      rwa [mul_one] at hv
    have hJac : |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| ≤ (d.factorial:ℝ)*I0^d := by
      rw [← LinearEquiv.coe_det,← Units.val_inv_eq_inv_val,LinearEquiv.coe_inv_det]
      exact (determinant_le_factorial_norm L.symm.toContinuousLinearMap).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hLinv _) (by positivity))
    change ‖u (Q X)‖ ≤ _
    rw [show ‖u (Q X)‖ = |(LinearMap.det L.toLinearEquiv.toLinearMap)⁻¹| * ‖g x‖ from
      by dsimp only [u]; rw [hP,norm_smul,Real.norm_of_nonneg (abs_nonneg _)]]
    exact mul_le_mul hJac hx' (norm_nonneg _) (by have hI0 := (norm_nonneg _).trans hLinv; positivity)
  · intro f hf
    let φ := coordinatePull L a' f
    have hS : tsupport (φ : Eucl d → ℂ) ⊆ innerCube d := by
      change tsupport (coordinatePull L a' f : Eucl d → ℂ) ⊆ _
      rw [coordinatePull_tsupport]
      intro y hy
      obtain ⟨z,hz,hzy⟩ := hf hy
      have hh : z=y := L.injective (add_right_cancel hzy)
      exact hh ▸ hz
    have h := hRep φ hS
    have he : T φ = canonicalAbsoluteDistribution F n f := by
      change F n _ (coordinatePull E.symm (-E.symm a) φ) = F n _ (coordinatePull Q 0 f)
      congr 1
      ext y
      simp only [φ,coordinatePull_apply,L,a',ContinuousLinearEquiv.trans_apply,map_add,map_neg,
        ContinuousLinearEquiv.apply_symm_apply,neg_add_cancel_right,add_zero]
    rw [← he,h]
    simp only [φ,coordinatePull_apply]
    change (∫ y, g y * f (J y)) = ∫ y, u y * f y
    exact hInt f f.continuous

#print axioms corrected_OS_canonical_quantitative_density
end OSWAbsoluteNormalization



noncomputable section
open Filter Set MeasureTheory
open scoped Topology SchwartzMap ContDiff
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWForwardAtlas
namespace OSWAbsoluteNormalization

/-- A test supported in the canonical strict chamber has no collision jet.
This permits use of E1 on the true test without any claim about contact terms. -/
private theorem canonical_test_collisionFlat {n : ℕ} (f : 𝓢(Eucl (n*4),ℂ))
    (hf : tsupport (f : Eucl (n*4) → ℂ) ⊆ canonicalChronological n) :
    CollisionFlat (coordinatePull (canonicalAbsoluteCoords n) 0 f) := by
  intro x hx
  let φ := coordinatePull (canonicalAbsoluteCoords n) 0 f
  have hNot : x ∉ tsupport (φ : Tuples n → ℂ) := by
    intro hs
    have h : (canonicalAbsoluteCoords n) x ∈ tsupport (f : Eucl (n*4) → ℂ) := by
      change x ∈ tsupport (coordinatePull (canonicalAbsoluteCoords n) 0 f : Tuples n → ℂ) at hs
      rw [coordinatePull_tsupport] at hs
      simpa only [mem_preimage,add_zero] using hs
    have h' := hf h
    change strictChronological ((canonicalAbsoluteCoords n).symm (canonicalAbsoluteCoords n x)) at h'
    rw [ContinuousLinearEquiv.symm_apply_apply] at h'
    obtain ⟨i,j,hij,heq⟩ := hx
    exact hij (h'.injective (congrArg (fun p : Euclidean4 => p 0) heq))
  have he : (φ : Tuples n → ℂ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport (φ : Tuples n → ℂ)).isOpen_compl.mem_nhds hNot]
      with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  refine ⟨he.eq_of_nhds,fun k => ?_⟩
  rw [((he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds)]
  simp

private def absoluteDisplacement (n : ℕ) (a : Euclidean4) : Eucl (n*4) :=
  canonicalAbsoluteCoords n (fun _ => a)

private theorem canonical_translate {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (a : Euclidean4) (f : 𝓢(Eucl (n*4),ℂ))
    (hf : tsupport (f : Eucl (n*4) → ℂ) ⊆ canonicalChronological n) :
    canonicalAbsoluteDistribution F n f =
      canonicalAbsoluteDistribution F n (coordinatePull (ContinuousLinearEquiv.refl ℝ _) (-absoluteDisplacement n a) f) := by
  let Q := canonicalAbsoluteCoords n
  let shift := coordinatePull (ContinuousLinearEquiv.refl ℝ (Eucl (n*4))) (-absoluteDisplacement n a) f
  have he : coordinatePull Q 0 shift = translationTest n (-a) (coordinatePull Q 0 f) := by
    ext y
    simp only [shift,coordinatePull_apply,translationTest_apply,ContinuousLinearEquiv.refl_apply,add_zero]
    congr 1
  change F n _ (coordinatePull Q 0 f) = F n _ (coordinatePull Q 0 shift)
  rw [he]
  exact h.translations n (fun _ => PUnit.unit) _ (canonical_test_collisionFlat f hf) (-a)

/-- The same canonical density at ordered absolute points is invariant
under a simultaneous translation. The proof compares original tested
distributions after the actual Lebesgue change of variables. -/
theorem canonical_density_translation {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (a : Euclidean4) {x : Eucl (n*4)} (hx : x ∈ canonicalChronological n)
    {U V : Set (Eucl (n*4))} (hU : IsOpen U) (hV : IsOpen V)
    (hX : x ∈ U) (hY : x+absoluteDisplacement n a ∈ V)
    {g k : Eucl (n*4) → ℂ} (hg : Continuous g) (hk : Continuous k)
    (hG : ∀ f : 𝓢(Eucl (n*4),ℂ), tsupport (f : Eucl (n*4) → ℂ) ⊆ U →
      canonicalAbsoluteDistribution F n f = ∫ y, g y*f y)
    (hK : ∀ f : 𝓢(Eucl (n*4),ℂ), tsupport (f : Eucl (n*4) → ℂ) ⊆ V →
      canonicalAbsoluteDistribution F n f = ∫ y, k y*f y) :
    g x = k (x+absoluteDisplacement n a) := by
  let d := absoluteDisplacement n a
  let L (y : Eucl (n*4)) := y+d
  let W := (U ∩ L ⁻¹' V) ∩ canonicalChronological n
  have hW : IsOpen W := (hU.inter (hV.preimage (continuous_id.add continuous_const))).inter
    (canonicalChronological_isOpen n)
  have hE : EqOn g (k ∘ L) W := by
    apply continuous_representatives_eqOn hW hg (hk.comp (continuous_id.add continuous_const))
    intro f hfC hf
    let f' := coordinatePull (ContinuousLinearEquiv.refl ℝ (Eucl (n*4))) (-d) f
    have hf' : tsupport (f' : Eucl (n*4) → ℂ) ⊆ V := by
      change tsupport (coordinatePull (ContinuousLinearEquiv.refl ℝ (Eucl (n*4))) (-d) f : Eucl (n*4) → ℂ) ⊆ V
      rw [coordinatePull_tsupport]
      intro y hy
      have hP : y-d ∈ tsupport (f : Eucl (n*4) → ℂ) := by
        simpa only [ContinuousLinearEquiv.refl_apply,mem_preimage,sub_eq_add_neg] using hy
      have hM : (y-d)+d ∈ V := (hf hP).1.2
      rwa [sub_add_cancel] at hM
    have hS : (∫ y, k y*f' y) = ∫ y, (k ∘ L) y*f y := by
      calc
        _ = ∫ y, k (y+d)*f' (y+d) :=
          (integral_add_right_eq_self (fun y => k y*f' y) d).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with y
          simp only [f',coordinatePull_apply,ContinuousLinearEquiv.refl_apply,add_neg_cancel_right,
            Function.comp_apply,L]
    calc
      _ = canonicalAbsoluteDistribution F n f :=
        (hG f (hf.trans (inter_subset_left.trans inter_subset_left))).symm
      _ = canonicalAbsoluteDistribution F n f' := canonical_translate h a f (hf.trans inter_subset_right)
      _ = _ := hK f' hf'
      _ = _ := hS
  exact hE ⟨⟨hX,hY⟩,hx⟩

#print axioms canonical_density_translation
end OSWAbsoluteNormalization


noncomputable section
open Filter Set MeasureTheory
open scoped Topology SchwartzMap ContDiff
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWForwardAtlas
namespace OSWAbsoluteNormalization

def canonicalPointValue {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) {n : ℕ}
    (hn : 0 < n) (x : Eucl (n*4)) (hx : x ∈ canonicalChronological n) : ℂ :=
  let u := canonical_OS_analytic_germ h hn x hx
  u.choose_spec.choose x

/-- The canonical scalar point value is evaluated on the very same
relative configuration after a simultaneous spatial-time translation. -/
theorem canonicalPointValue_translate {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (hn : 0 < n) (x : Eucl (n*4)) (hx : x ∈ canonicalChronological n)
    (a : Euclidean4) (hy : x+absoluteDisplacement n a ∈ canonicalChronological n) :
    canonicalPointValue h hn x hx = canonicalPointValue h hn (x+absoluteDisplacement n a) hy := by
  let p := canonical_OS_analytic_germ h hn x hx
  let q := canonical_OS_analytic_germ h hn (x+absoluteDisplacement n a) hy
  have hp := p.choose_spec.choose_spec
  have hq := q.choose_spec.choose_spec
  exact canonical_density_translation h a hx hp.1 hq.1 hp.2.1 hq.2.1
    hp.2.2.1 hq.2.2.1 hp.2.2.2.2 hq.2.2.2.2

private theorem canonicalChronological_coords_add {n : ℕ} (x : Tuples n)
    (hx : StrictMono (fun i => x i 0)) (a : Euclidean4) :
    canonicalAbsoluteCoords n x + absoluteDisplacement n a ∈ canonicalChronological n := by
  change (canonicalAbsoluteCoords n).symm
    (canonicalAbsoluteCoords n x + canonicalAbsoluteCoords n (fun _ => a)) ∈
      {z | strictChronological z}
  rw [← map_add,ContinuousLinearEquiv.symm_apply_apply]
  intro i j hij
  have hi := hx hij
  change x i 0+a 0 < x j 0+a 0
  linarith

theorem canonicalPointValue_first_origin {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {k : ℕ} (X : Tuples (k+1)) (hX : StrictMono (fun i => X i 0)) :
    ∃ (hc : canonicalAbsoluteCoords (k+1) X ∈ canonicalChronological (k+1))
      (hc' : canonicalAbsoluteCoords (k+1) (fun i => X i-X 0) ∈ canonicalChronological (k+1)),
      canonicalPointValue h (Nat.succ_pos k) _ hc =
      canonicalPointValue h (Nat.succ_pos k) _ hc' := by
  let Q := canonicalAbsoluteCoords (k+1)
  let a := -(X 0)
  have hc : Q X ∈ canonicalChronological (k+1) := by
    change strictChronological (Q.symm (Q X))
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hb : Q X+absoluteDisplacement (k+1) a = Q (fun i => X i-X 0) := by
    change Q X+Q (fun _ : Fin (k+1) => a) = _
    rw [← map_add]
    congr 1
  have hc₁ := canonicalChronological_coords_add X hX a
  have ht := canonicalPointValue_translate h (Nat.succ_pos k) (Q X) hc a hc₁
  refine ⟨hc,hb ▸ hc₁,?_⟩
  subst_vars
  exact ht

#print axioms canonicalPointValue_translate
#print axioms canonicalPointValue_first_origin
end OSWAbsoluteNormalization


noncomputable section
namespace OSWRealRelativePacket
open scoped BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

def prefixSum {A : Type*} [AddCommMonoid A] {k : ℕ} (g : Fin k → A) (j : Fin (k+1)) : A :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), g i

private theorem prefixSum_succ {A : Type*} [AddCommMonoid A] {k : ℕ} (g : Fin k → A) (j : Fin k) :
    prefixSum g j.succ = prefixSum g j.castSucc + g j := by
  classical
  have h : Finset.univ.filter (fun i : Fin k => i.val < j.succ.val) =
      insert j (Finset.univ.filter (fun i : Fin k => i.val < j.castSucc.val)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Fin.val_castSucc,Fin.val_succ,← Fin.val_eq_val]
    omega
  unfold prefixSum
  rw [h,Finset.sum_insert (by simp),add_comm]

theorem prefixSum_zero {A : Type*} [AddCommMonoid A] {k : ℕ} (g : Fin k → A) :
    prefixSum g 0 = 0 := by simp [prefixSum]

def spacetimeIncrement (t : ℝ) (x : SpatialGap) : Euclidean4 :=
  WithLp.toLp 2 (Fin.cons t (fun j : Fin 3 => x j))

@[simp] private theorem spacetimeIncrement_time (t : ℝ) (x : SpatialGap) :
    spacetimeIncrement t x 0 = t := rfl

@[simp] private theorem spacetimeIncrement_space (t : ℝ) (x : SpatialGap) (j : Fin 3) :
    spacetimeIncrement t x j.succ = x j := rfl

def accumulate (a : Euclidean4) {k : ℕ} (t : Fin k → ℝ) (x : Fin k → SpatialGap) :
    Fin (k+1) → Euclidean4 :=
  fun j => a + prefixSum (fun i => spacetimeIncrement (t i) (x i)) j

theorem accumulate_adjacent {k : ℕ} (a : Euclidean4) (t : Fin k → ℝ)
    (x : Fin k → SpatialGap) (j : Fin k) :
    accumulate a t x j.succ - accumulate a t x j.castSucc = spacetimeIncrement (t j) (x j) := by
  simp only [accumulate,prefixSum_succ]
  abel

theorem accumulate_original_gaps {k : ℕ} (a : Euclidean4) (t : Fin k → ℝ)
    (x : Fin k → SpatialGap) :
    timeGaps (accumulate a t x) = (fun i => (t i:ℂ)) ∧ spaceGaps (accumulate a t x) = x := by
  constructor
  · funext i
    have h := congrArg (fun p : Euclidean4 => p 0) (accumulate_adjacent a t x i)
    exact congrArg Complex.ofReal h
  · funext i
    ext j
    exact congrArg (fun p : Euclidean4 => p j.succ) (accumulate_adjacent a t x i)

private theorem accumulate_time_eq {k : ℕ} (a : Euclidean4) (t : Fin k → ℝ)
    (x : Fin k → SpatialGap) (j : Fin (k+1)) :
    accumulate a t x j 0 = a 0 + prefixSum t j := by
  let J : Euclidean4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0
  change J (a + prefixSum (fun i => spacetimeIncrement (t i) (x i)) j) = J a + prefixSum t j
  rw [map_add]
  congr 1
  unfold prefixSum
  rw [map_sum]
  rfl

theorem accumulate_strict {k : ℕ} (a : Euclidean4) (t : Fin k → ℝ) (x : Fin k → SpatialGap)
    (ht : ∀ i, 0 < t i) : StrictMono (fun j => accumulate a t x j 0) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  rw [accumulate_time_eq,accumulate_time_eq,prefixSum_succ]
  linarith [ht i]

theorem accumulate_positive {k : ℕ} (a : Euclidean4) (t : Fin k → ℝ) (x : Fin k → SpatialGap)
    (ha : 0 < a 0) (ht : ∀ i, 0 < t i) : PositiveTimeChamber (accumulate a t x) :=
  ⟨fun j => by
    rw [accumulate_time_eq]
    exact add_pos_of_pos_of_nonneg ha (Finset.sum_nonneg fun i _ => (ht i).le),
    accumulate_strict a t x ht⟩

private theorem increment_norm_le (t : ℝ) (x : SpatialGap) :
    ‖spacetimeIncrement t x‖ ≤ |t|+‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have h : ‖spacetimeIncrement t x‖^2 = t^2+‖x‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
    simp only [spacetimeIncrement_time,spacetimeIncrement_space,Real.norm_eq_abs,sq_abs]
  rw [h]
  rw [← sq_abs t]
  nlinarith only [mul_nonneg (abs_nonneg t) (norm_nonneg x)]

private theorem spaceTimeRadius {k : ℕ} (t : Fin k → ℝ) (x : Fin k → SpatialGap)
    (ht : ∀ i, 0 ≤ t i) (j : Fin (k+1)) :
    ‖accumulate 0 t x j‖ ≤ (∑ i, t i)+(k:ℝ)*‖x‖ := by
  rw [accumulate,zero_add,prefixSum]
  apply (norm_sum_le _ _).trans
  have h1 : ∀ i : Fin k, ‖spacetimeIncrement (t i) (x i)‖ ≤ t i + ‖x‖ := fun i => by
    have hi := increment_norm_le (t i) (x i)
    rw [abs_of_nonneg (ht i)] at hi
    exact hi.trans (add_le_add (le_refl (t i)) (norm_le_pi_norm x i))
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val), (t i+‖x‖) :=
      Finset.sum_le_sum (fun i _ => h1 i)
    _ ≤ ∑ i : Fin k, (t i+‖x‖) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => add_nonneg (ht i) (norm_nonneg x))
    _ = _ := by simp [Finset.sum_add_distrib,nsmul_eq_mul]

def gapFloor {k : ℕ} (t : Fin k → ℝ) : ℝ := (1+∑ i, (t i)⁻¹)⁻¹

private theorem floor_le_gap {k : ℕ} (t : Fin k → ℝ) (ht : ∀ i,0<t i) (i : Fin k) :
    gapFloor t ≤ t i := by
  have h0 : 0 ≤ ∑ j, (t j)⁻¹ := Finset.sum_nonneg fun j _ => inv_nonneg.mpr (ht j).le
  have h1 : (t i)⁻¹ ≤ ∑ j, (t j)⁻¹ :=
    Finset.single_le_sum (fun j _ => inv_nonneg.mpr (ht j).le) (Finset.mem_univ i)
  rw [gapFloor,← one_div]
  apply (div_le_iff₀ (by positivity)).2
  have hm := mul_le_mul_of_nonneg_left (h1.trans (by linarith : (∑ j, (t j)⁻¹) ≤ 1+∑ j, (t j)⁻¹)) (ht i).le
  simpa only [mul_inv_cancel₀ (ht i).ne'] using hm

/-- Actual chronological slots anchored at zero meet the calibrated
absolute real-density geometry with precisely the cumulative physical
radius and the harmonic inverse-gap scale used by equation (4.5). -/
theorem relative_actual_packet_geometry {k : ℕ} (t : Fin k → ℝ) (x : Fin k → SpatialGap)
    (ht : ∀ i, 0 < t i) :
    let R := (∑ i,t i) + (k:ℝ)*‖x‖
    let X : Tuples (k+1) := OSWRealRelativePacket.accumulate 0 t x
    let τ := gapFloor t
    0 < τ ∧ τ ≤ 1 ∧ 0 ≤ R ∧ (∀ i, ‖X i‖ ≤ R) ∧
    (∀ i j : Fin (k+1), i<j → τ ≤ X j 0-X i 0) ∧
    (1+R)/τ ≤ (k+1)*((1+‖x‖)*(1+∑ i,t i)*(1+∑ i,(t i)⁻¹)) := by
  dsimp only
  have hT : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => (ht i).le
  have hI : 0 ≤ ∑ i, (t i)⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (ht i).le
  have hI' : 0 < 1+∑ i, (t i)⁻¹ := by positivity
  refine ⟨inv_pos.mpr hI',inv_le_one_of_one_le₀ (by linarith),by positivity,
    spaceTimeRadius t x (fun i => (ht i).le),?_,?_⟩
  · intro i j hij
    let p : Fin k := ⟨i.val,by omega⟩
    have hp : p.castSucc = i := Fin.ext rfl
    have hpm : p.succ ≤ j := by
      change i.val + 1 ≤ j.val
      exact hij
    have hs := (accumulate_strict 0 t x ht).monotone hpm
    have hD := congrArg (fun y : Euclidean4 => y 0) (accumulate_adjacent 0 t x p)
    change accumulate 0 t x p.succ 0-accumulate 0 t x p.castSucc 0 = t p at hD
    rw [hp] at hD
    linarith [floor_le_gap t ht p]
  · rw [gapFloor,div_inv_eq_mul]
    have h1 : 1+(∑ i,t i)+(k:ℝ)*‖x‖ ≤
        ((k:ℝ)+1)*(1+‖x‖)*(1+∑ i,t i) := by
      have hS := norm_nonneg x
      nlinarith [mul_nonneg hT hS,mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) hT,
        mul_nonneg (mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) hT) hS]
    simpa only [← mul_assoc,Nat.cast_add,Nat.cast_one,add_assoc] using
      mul_le_mul_of_nonneg_right h1 hI'.le

#print axioms accumulate_original_gaps
#print axioms relative_actual_packet_geometry
end OSWRealRelativePacket


noncomputable section
open scoped BigOperators
namespace OSWRealFactorialBudget

private theorem double_factorial_le (n : ℕ) :
    ((n+n).factorial : ℝ) ≤ (4:ℝ)^n*(n.factorial:ℝ)^2 := by
  have hNat : (n+n).factorial ≤ (2:ℕ)^(n+n)*n.factorial*n.factorial := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial n n]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  have hR : ((n+n).factorial : ℝ) ≤ (2:ℝ)^(n+n)*(n.factorial:ℝ)*(n.factorial:ℝ) := by
    exact_mod_cast hNat
  refine hR.trans_eq ?_
  rw [pow_add, ← mul_pow]
  ring

private theorem quadruple_factorial_le (n : ℕ) :
    ((4*n).factorial : ℝ) ≤ (256:ℝ)^n*(n.factorial:ℝ)^4 := by
  rw [show 4*n = (n+n)+(n+n) by omega]
  calc
    _ ≤ (4:ℝ)^(n+n)*((n+n).factorial:ℝ)^2 := double_factorial_le (n+n)
    _ ≤ (4:ℝ)^(n+n)*((4:ℝ)^n*(n.factorial:ℝ)^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (double_factorial_le n) 2) (by positivity)
    _ = (256:ℝ)^n*(n.factorial:ℝ)^4 := by
      have h : ((4:ℝ)^n)^4 = (256:ℝ)^n := by
        rw [← pow_mul,Nat.mul_comm, pow_mul]
        norm_num
      rw [← h,pow_add,mul_pow]
      ring

private theorem degree_polynomial_factorial {n : ℕ} (hn : 1 ≤ n) (D : ℕ) :
    ((n:ℝ)+1)^(D*n) ≤ ((2*Real.exp 1)^D)^n*(n.factorial:ℝ)^D := by
  have he : (n:ℝ)^n ≤ Real.exp (n:ℝ)*(n.factorial:ℝ) :=
    (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).1
      (Real.pow_div_factorial_le_exp (n:ℝ) (Nat.cast_nonneg n) n)
  have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hN : ((n:ℝ)+1)^n ≤ (2*Real.exp 1)^n*(n.factorial:ℝ) := calc
    _ ≤ (2*(n:ℝ))^n := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ (2:ℝ)^n*(Real.exp (n:ℝ)*(n.factorial:ℝ)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      rw [show (n:ℝ)=(n:ℝ)*1 by ring,Real.exp_nat_mul,mul_pow]
      ring
  have hd := pow_le_pow_left₀ (by positivity : 0 ≤ ((n:ℝ)+1)^n) hN D
  have hpow : (((2*Real.exp 1)^n)^D) = ((2*Real.exp 1)^D)^n := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [← pow_mul,mul_pow,hpow,Nat.mul_comm n D] at hd
  exact hd

/-- The exact (4.5) coefficient bookkeeping absorbs a polynomial
whose degree is linear in the arity, and both enlarged factorials,
in a single factorial-growth constant. In particular no hidden
quadratic-exponential loss is introduced on the real slice. -/
theorem absorb_real_density_degree_factors {C b : ℝ} (hC : 0 ≤ C) (D n : ℕ) (hn : 1 ≤ n) :
    C^n*((n:ℝ)+1)^(D*n)*((4*n).factorial:ℝ)*((n+n).factorial:ℝ)^b ≤
      (C*(2*Real.exp 1)^D*256*(4:ℝ)^(⌈b⌉₊))^n *
        (n.factorial:ℝ)^(D+4+2*⌈b⌉₊) := by
  let e : ℕ := ⌈b⌉₊
  let f : ℝ := n.factorial
  have hF : 1 ≤ ((n+n).factorial:ℝ) := by
    exact_mod_cast (show 1 ≤ (n+n).factorial from Nat.factorial_pos _)
  have hb₀ := Real.rpow_le_rpow_of_exponent_le hF (Nat.le_ceil b)
  rw [Real.rpow_natCast] at hb₀
  have hb : ((n+n).factorial:ℝ)^b ≤ ((4:ℝ)^e)^n*(f^2)^e := by
    apply hb₀.trans
    have hP := pow_le_pow_left₀ (by positivity : 0 ≤ ((n+n).factorial:ℝ))
      (double_factorial_le n) e
    rw [mul_pow,← pow_mul,Nat.mul_comm n e,pow_mul] at hP
    exact hP
  have hD := mul_le_mul_of_nonneg_left (degree_polynomial_factorial hn D) (pow_nonneg hC n)
  have hQ := mul_le_mul hD (quadruple_factorial_le n) (by positivity) (by positivity)
  have hAll := mul_le_mul hQ hb (Real.rpow_nonneg (by positivity) _) (by positivity)
  refine hAll.trans_eq ?_
  change ((C^n*(((2*Real.exp 1)^D)^n*f^D))*((256:ℝ)^n*f^4)) *
      (((4:ℝ)^e)^n*(f^2)^e) =
    (C*(2*Real.exp 1)^D*256*(4:ℝ)^e)^n * f^(D+4+2*e)
  simp only [mul_pow,← pow_mul,pow_add]
  ring

#print axioms absorb_real_density_degree_factors
end OSWRealFactorialBudget


namespace OSWRealGeometryArithmetic

def W (R τ : ℝ) := (1+R)/τ

def K (n : ℕ) : ℝ := 163840*(((n*4:ℕ):ℝ)+1)^3

def I (n : ℕ) (R τ : ℝ) : ℝ := K n*(1+R)*(τ⁻¹)^2

def L (n : ℕ) (R τ : ℝ) : ℝ := max 1 ((τ/16)*I n R τ)

def mask (m p : ℕ) (τ : ℝ) : ℝ :=
  max 1 (32*((m*4:ℕ):ℝ)*(((m*4:ℕ):ℝ)+1)*(((m+m)*p:ℕ)+1:ℝ)/(τ/4))

def mode (m p : ℕ) (A b R τ : ℝ) : ℝ :=
  Real.sqrt (A*((m+m).factorial:ℝ)^b) *
    ((((m+m:ℕ):ℝ)+1)*(3*R+1)*(2*(mask m p τ+2*Real.pi*((m:ℝ)*4+1))))^(m*p)

def cut (m n p : ℕ) (A b R τ S : ℝ) : ℝ :=
  (mode m p A b R τ * mode n p A b R τ) *
    ((1+(τ/4)⁻¹)^((m+n)*p)*S^((m+n)*4))

def ceil (N p : ℕ) (A b R τ S : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (N+1), ∑ n ∈ Finset.range (N+1), cut m n p A b R τ S

def pack (n p : ℕ) (L : ℝ) : ℝ :=
  (2*L)^(n*p+2*(n*4))*(1+((((n*4:ℕ):ℝ)+1)/(2*Real.pi))^(n*p+2*(n*4)))

def budget (n p : ℕ) (A b R τ S G : ℝ) : ℝ :=
  ((n*4).factorial:ℝ)*I n R τ^(n*4) * (ceil n p A b R (τ/4) S * pack n p (L n R τ) * G)

private theorem W_one_le {R τ : ℝ} (hτ : 0<τ) (ht : τ≤1) (hR : 0≤R) : 1≤W R τ :=
  (le_div_iff₀ hτ).2 (by linarith)

private theorem inv_le_W {R τ : ℝ} (hτ : 0<τ) (hR : 0≤R) : τ⁻¹≤W R τ := by
  unfold W
  rw [div_eq_mul_inv]
  linarith [mul_nonneg hR (inv_nonneg.mpr hτ.le)]

private theorem max_scale {x y T : ℝ} (hT : 1≤T) (h : x≤y*T) : max 1 x≤max 1 y*T := by
  apply max_le
  · exact hT.trans (le_mul_of_one_le_left (zero_le_one.trans hT) (le_max_left _ _))
  · exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hT))

private theorem I_scale (n : ℕ) {R τ : ℝ} (hτ : 0<τ) (hR : 0≤R) :
    I n R τ ≤ I n 1 1*(W R τ)^2 := by
  unfold I W
  simp only [inv_one,one_pow,mul_one,div_eq_mul_inv,mul_pow]
  have h : 1+R ≤ (1+1)*(1+R)^2 := by nlinarith [sq_nonneg R]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by unfold K; positivity))
    (by positivity)).trans_eq (by ring)

private theorem L_scale (n : ℕ) {R τ : ℝ} (hτ : 0<τ) (ht : τ≤1) (hR : 0≤R) :
    L n R τ ≤ L n 1 1*W R τ := by
  unfold L
  apply max_scale (W_one_le hτ ht hR)
  have h : (τ/16)*I n R τ = (K n/16)*W R τ := by
    unfold I W
    field_simp [hτ.ne'] <;> ring
  rw [h]
  apply mul_le_mul_of_nonneg_right _ ((W_one_le hτ ht hR).trans' zero_le_one)
  unfold I
  simp only [inv_one, one_pow, mul_one]
  linarith [show 0 ≤ K n by unfold K; positivity]

private theorem mask_scale (n p : ℕ) {τ : ℝ} (hτ : 0<τ) (ht : τ≤1) :
    mask n p (τ/4) ≤ mask n p (1/4)*τ⁻¹ := by
  unfold mask
  apply max_scale (one_le_inv_iff₀.2 ⟨hτ,ht⟩)
  apply le_of_eq
  field_simp [hτ.ne'] <;> ring

private theorem mode_nonneg (n p : ℕ) (A b : ℝ) {R τ : ℝ} (hR : 0≤R) :
    0≤mode n p A b R τ := by
  have hB : 0≤mask n p τ := zero_le_one.trans (le_max_left _ _)
  unfold mode
  positivity

private theorem mode_scale (n p : ℕ) {A b R τ : ℝ} (hτ : 0<τ) (ht : τ≤1) (hR : 0≤R) :
    mode n p A b R (τ/4) ≤ mode n p A b 1 (1/4)*(W R τ)^(n*p) := by
  let D := 2*Real.pi*((n:ℝ)*4+1)
  let Q := (((n+n:ℕ):ℝ)+1)
  let P := Real.sqrt (A*((n+n).factorial:ℝ)^b)
  have hD : 0≤D := by dsimp [D]; positivity
  have hW : 0≤W R τ := zero_le_one.trans (W_one_le hτ ht hR)
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have h₁ : 0≤mask n p (τ/4)+D := add_nonneg (zero_le_one.trans (le_max_left _ _)) hD
  have h₂ : mask n p (τ/4)+D ≤ (mask n p (1/4)+D)*τ⁻¹ := by
    rw [add_mul]
    exact add_le_add (mask_scale n p hτ ht)
      (le_mul_of_one_le_right hD (one_le_inv_iff₀.2 ⟨hτ,ht⟩))
  have hI : Q*(3*R+1)*(2*(mask n p (τ/4)+D)) ≤
      (Q*4*(2*(mask n p (1/4)+D)))*W R τ := by
    have hR' : 3*R+1 ≤ 4*(1+R) := by linarith
    calc
      _ ≤ Q*(4*(1+R))*(2*(mask n p (τ/4)+D)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR' hQ) (by positivity)
      _ ≤ Q*(4*(1+R))*(2*((mask n p (1/4)+D)*τ⁻¹)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (by positivity)
      _ = _ := by unfold W; rw [div_eq_mul_inv]; ring
  change P*(Q*(3*R+1)*(2*(mask n p (τ/4)+D)))^(n*p) ≤
    P*(Q*(3*1+1)*(2*(mask n p (1/4)+D)))^(n*p)*(W R τ)^(n*p)
  rw [show (3:ℝ)*1+1=4 by norm_num]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0≤Q*(3*R+1)*(2*(mask n p (τ/4)+D)) by positivity)
    hI _) (Real.sqrt_nonneg _)).trans_eq
  rw [mul_pow,← mul_assoc]

private theorem cut_scale (m n p : ℕ) {A b R τ S : ℝ} (hτ : 0<τ) (ht : τ≤1) (hR : 0≤R)
    (hS : 0≤S) : cut m n p A b R (τ/4) S ≤
      cut m n p A b 1 (1/4) S*(W R τ)^(2*((m+n)*p)) := by
  let v := W R τ
  have hv : 0≤v := zero_le_one.trans (W_one_le hτ ht hR)
  have hq : 0≤(1+((τ/4)/4)⁻¹) := by positivity
  have hq' : 1+((τ/4)/4)⁻¹ ≤ (1+(((1:ℝ)/4)/4)⁻¹)*v := by
    have he : ((τ/4)/4)⁻¹ = 16*τ⁻¹ := by field_simp [hτ.ne']; ring
    rw [he]
    norm_num
    have h1 : 1≤v := W_one_le hτ ht hR
    have h2 : τ⁻¹≤v := inv_le_W hτ hR
    linarith
  unfold cut
  have hm := mode_scale m p (A := A) (b := b) hτ ht hR
  have hn := mode_scale n p (A := A) (b := b) hτ ht hR
  have hmn := mul_le_mul hm hn (mode_nonneg _ _ _ _ hR)
    (mul_nonneg (mode_nonneg _ _ _ _ zero_le_one) (pow_nonneg hv _))
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hq' ((m+n)*p))
    (pow_nonneg hS ((m+n)*4))
  have hbase : 0≤(mode m p A b 1 (1/4)*v^(m*p))*(mode n p A b 1 (1/4)*v^(n*p)) :=
    mul_nonneg (mul_nonneg (mode_nonneg _ _ _ _ zero_le_one) (pow_nonneg hv _))
      (mul_nonneg (mode_nonneg _ _ _ _ zero_le_one) (pow_nonneg hv _))
  apply (mul_le_mul hmn hs (mul_nonneg (pow_nonneg hq _) (pow_nonneg hS _)) hbase).trans_eq
  change ((mode m p A b 1 (1/4)*v^(m*p))*(mode n p A b 1 (1/4)*v^(n*p))) *
    ((((1+(((1:ℝ)/4)/4)⁻¹)*v)^((m+n)*p))*S^((m+n)*4)) = _
  rw [mul_pow]
  have h : v^(m*p)*v^(n*p)*v^((m+n)*p) = v^(2*((m+n)*p)) := by
    rw [← pow_add,← pow_add]
    congr 1
    ring
  change _ = _ * v^(2*((m+n)*p))
  rw [← h]
  ring

private theorem ceil_scale (N p : ℕ) {A b R τ S : ℝ} (hτ : 0<τ) (ht : τ≤1) (hR : 0≤R)
    (hS : 0≤S) : ceil N p A b R (τ/4) S ≤
      ceil N p A b 1 (1/4) S*(W R τ)^(4*N*p) := by
  unfold ceil
  simp_rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  apply Finset.sum_le_sum
  intro n hn
  have h1 := Finset.mem_range_succ_iff.mp hm
  have h2 := Finset.mem_range_succ_iff.mp hn
  have hp : 2*((m+n)*p) ≤ 4*N*p := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hc : 0≤cut m n p A b 1 (1/4) S := by
    unfold cut
    have ha := mode_nonneg m p A b (τ := 1/4) zero_le_one
    have hb := mode_nonneg n p A b (τ := 1/4) zero_le_one
    positivity
  exact (cut_scale m n p hτ ht hR hS).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (W_one_le hτ ht hR) hp) hc)

private theorem pack_scale (N p : ℕ) {x y v : ℝ} (hx : 0≤x) (hv : 0≤v)
    (h : x≤y*v) : pack N p x ≤ pack N p y*v^(N*p+2*(N*4)) := by
  let j := N*p+2*(N*4)
  let c := 1+((((N*4:ℕ):ℝ)+1)/(2*Real.pi))^j
  have hc : 0≤c := by dsimp [c]; positivity
  have h₂ : 2*x ≤ (2*y)*v := by nlinarith
  have h0 := pow_le_pow_left₀ (mul_nonneg zero_le_two hx) h₂ j
  change (2*x)^j*c ≤ (2*y)^j*c*v^j
  calc
    _ ≤ ((2*y)*v)^j*c := mul_le_mul_of_nonneg_right h0 hc
    _ = _ := by rw [mul_pow]; ring

/-- All physical-coordinate growth in the actual real estimate is a
single power W^((5p+16)N). The remaining factors depend only on degree
and the original linear-growth parameters. -/
theorem budget_geometry (N p : ℕ) {A b R τ S G : ℝ} (hτ : 0<τ) (ht : τ≤1) (hR : 0≤R)
    (hS : 0≤S) (hG : 0≤G) :
    budget N p A b R τ S G ≤
      budget N p A b 1 1 S G*(W R τ)^((5*p+16)*N) := by
  let v := W R τ
  have hv : 0≤v := zero_le_one.trans (W_one_le hτ ht hR)
  have hI0 : 0≤I N R τ := by unfold I K; positivity
  have hI := pow_le_pow_left₀ hI0 (I_scale N hτ hR) (N*4)
  rw [mul_pow,← pow_mul] at hI
  have hL0 : 0≤L N R τ := zero_le_one.trans (le_max_left _ _)
  have hL := pack_scale N p hL0 hv (L_scale N hτ ht hR)
  have hC := ceil_scale N p (A := A) (b := b) hτ ht hR hS
  have hc0 (x s : ℝ) (hx : 0≤x) (hs : 0<s) : 0≤ceil N p A b x s S := by
    unfold ceil
    apply Finset.sum_nonneg
    intro m _
    apply Finset.sum_nonneg
    intro n _
    unfold cut
    have ha := mode_nonneg m p A b (τ := s) hx
    have hb := mode_nonneg n p A b (τ := s) hx
    positivity
  have hP : 0≤pack N p (L N R τ) := by unfold pack; positivity
  have hQ := mul_le_mul hC hL hP
    (mul_nonneg (hc0 1 (1/4) zero_le_one (by norm_num)) (pow_nonneg hv _))
  unfold budget
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hI (by positivity))
    (mul_le_mul_of_nonneg_right hQ hG)
    (mul_nonneg (mul_nonneg (hc0 R (τ/4) hR (by positivity)) hP) hG)
    (by unfold I K; positivity)).trans_eq
  have hpow : v^(2*(N*4))*v^(4*N*p)*v^(N*p+2*(N*4)) = v^((5*p+16)*N) := by
    rw [← pow_add,← pow_add]
    congr 1
    ring
  change _ = _ * v^((5*p+16)*N)
  rw [← hpow]
  ring

#print axioms budget_geometry
def Q (N : ℕ) : ℝ := (N:ℝ)+1

private theorem one_le_Q (N : ℕ) : 1 ≤ Q N := by unfold Q; exact le_add_of_nonneg_left (Nat.cast_nonneg N)

private theorem c_one {p : ℕ} {c : ℝ}
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) : 1 ≤ c := by
  have hc : (1:ℝ) ≤ (10^9:ℝ)*((p:ℝ)+1) := by
    have hp : (0:ℝ) ≤ p := by positivity
    nlinarith
  exact (hc.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.exp_pos 1).le))).trans hC

private theorem positive_scale {K c q : ℝ} (hK : K ≤ c)
    (hc : 1 ≤ c) (hq : 0 ≤ q) {d : ℕ} (hd : 1 ≤ d) :
    K*q^d ≤ (c*q)^d := by
  rw [mul_pow]
  have h := (show c^1 ≤ c^d from pow_le_pow_right₀ hc hd)
  rw [pow_one] at h
  exact mul_le_mul_of_nonneg_right (hK.trans h) (pow_nonneg hq _)

private theorem base_mode_poly {N m : ℕ} (hm : m ≤ N) (p : ℕ) :
    (17:ℝ)*((((m+m:ℕ):ℝ)+1)*(3*1+1)*(2*(mask m p (1/4)+2*Real.pi*((m:ℝ)*4+1)))) ≤
      (10^8:ℝ)*((p:ℝ)+1)*(Q N)^4 := by
  let q := Q N
  have hq : 1 ≤ q := one_le_Q N
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hp : 1 ≤ (p:ℝ)+1 := one_le_Q p
  have hmR : (m:ℝ) ≤ (N:ℝ) := by exact_mod_cast hm
  have hm4 : ((m*4:ℕ):ℝ) ≤ 4*q := by push_cast; dsimp [q,Q]; linarith
  have hm4' : ((m*4:ℕ):ℝ)+1 ≤ 4*q := by push_cast; dsimp [q,Q]; linarith
  have hm2 : ((m+m:ℕ):ℝ)+1 ≤ 2*q := by push_cast; dsimp [q,Q]; linarith
  have hmp : (((m+m)*p:ℕ):ℝ)+1 ≤ 2*((p:ℝ)+1)*q := by
    push_cast
    dsimp [q,Q]
    nlinarith [mul_nonneg (sub_nonneg.mpr hmR) (show (0:ℝ) ≤ p by positivity)]
  have hmask : mask m p (1/4) ≤ 16384*((p:ℝ)+1)*q^3 := by
    unfold mask
    apply max_le
    · have hpow := one_le_pow₀ (n := 3) hq
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hpow)]
    · calc
        _ = 512 * ((m*4:ℕ):ℝ) * (((m*4:ℕ):ℝ)+1) * ((((m+m)*p:ℕ):ℝ)+1) := by ring
        _ ≤ 512 * (4*q) * (4*q) * (2*((p:ℝ)+1)*q) := by gcongr
        _ = _ := by ring
  have hphase : 2*Real.pi*((m:ℝ)*4+1) ≤ 32*q := by
    calc
      _ ≤ 2*4*(4*q) := by
        have hpi := Real.pi_lt_four.le
        have hm' : (m:ℝ)*4+1 ≤ 4*q := by dsimp [q,Q]; linarith
        gcongr
      _ = _ := by ring
  have hl : (32:ℝ)*q ≤ 32*((p:ℝ)+1)*q^3 := by
    have hq' : q^1 ≤ q^3 := pow_le_pow_right₀ hq (by decide)
    rw [pow_one] at hq'
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hq'.trans (le_mul_of_one_le_left (pow_nonneg hq0 3) hp)) (show (0:ℝ)≤32 by norm_num)
  have he : mask m p (1/4)+2*Real.pi*((m:ℝ)*4+1) ≤ 16416*((p:ℝ)+1)*q^3 :=
    (add_le_add hmask (hphase.trans hl)).trans_eq (by ring)
  have hMask0 : 0 ≤ mask m p (1/4) := zero_le_one.trans (le_max_left _ _)
  calc
    _ ≤ 17*((2*q)*4*(2*(16416*((p:ℝ)+1)*q^3))) := by
      norm_num only [mul_one,show (3:ℝ)+1=4 by norm_num]
      gcongr
    _ = (4465152:ℝ)*((p:ℝ)+1)*q^4 := by ring
    _ ≤ _ := by gcongr <;> norm_num

private theorem mode_plus_regulator {N m p : ℕ} (hm : m ≤ N) {A b c : ℝ}
    (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) :
    mode m p A b 1 (1/4) * (17:ℝ)^(m*p) ≤
      Real.sqrt (A*(((N+N).factorial:ℝ)^b)) * (c*Q N)^(4*(m*p)) := by
  have hc := c_one hC
  have hq : 0≤Q N := zero_le_one.trans (one_le_Q N)
  have hC' : (10^8:ℝ)*((p:ℝ)+1) ≤ c := by
    apply le_trans _ hC
    have he : (1:ℝ) ≤ 1+Real.exp 1 := le_add_of_nonneg_right (Real.exp_pos 1).le
    have hp : (0:ℝ) ≤ (p:ℝ)+1 := by positivity
    calc
      _ ≤ (10^9:ℝ)*((p:ℝ)+1) := by gcongr <;> norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) he
  let B : ℝ := (((m+m:ℕ):ℝ)+1)*(3*1+1)*(2*(mask m p (1/4)+2*Real.pi*((m:ℝ)*4+1)))
  have hMask : 0 ≤ mask m p (1/4) := zero_le_one.trans (le_max_left _ _)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hpoly : 17*B ≤ (c*Q N)^4 :=
    (base_mode_poly hm p).trans (positive_scale hC' hc hq (by decide))
  have hfac : ((m+m).factorial:ℝ) ≤ ((N+N).factorial:ℝ) := by
    have hf : Monotone Nat.factorial := monotone_nat_of_le_succ (fun n => by
      rw [Nat.factorial_succ]
      exact calc
        n.factorial = 1*n.factorial := by simp
        _ ≤ (n+1)*n.factorial := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le n)))
    exact_mod_cast hf (Nat.add_le_add hm hm)
  have hsqrt : Real.sqrt (A * ((m + m).factorial:ℝ)^b) ≤
      Real.sqrt (A * ((N + N).factorial:ℝ)^b) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hfac hb) hA
  unfold mode
  change Real.sqrt (A * ((m + m).factorial:ℝ)^b) * B^(m*p) * 17^(m*p) ≤ _
  rw [mul_assoc,← mul_pow, mul_comm B]
  have hpow := pow_le_pow_left₀ (show 0≤17*B by positivity) hpoly (m*p)
  rw [← pow_mul] at hpow
  exact mul_le_mul hsqrt hpow (by positivity) (by positivity)

private theorem ceil_at_one_poly (N p : ℕ) {A b S c : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hS : 0 ≤ S) (hSc : S ≤ c)
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) :
    ceil N p A b 1 (1/4) S ≤
      (A*(((N+N).factorial:ℝ)^b))*(c*Q N)^(8*N*p+8*N+2) := by
  let X := c*Q N
  let D := A*(((N+N).factorial:ℝ)^b)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hc := c_one hC
  have hq := one_le_Q N
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le hc hq
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hSX : S ≤ X := hSc.trans (le_mul_of_one_le_right (zero_le_one.trans hc) hq)
  have hQX : Q N ≤ X := le_mul_of_one_le_left (zero_le_one.trans hq) hc
  have hcut (m n : ℕ) (hm : m ≤ N) (hn : n ≤ N) : cut m n p A b 1 (1/4) S ≤
      D*X^(8*N*p+8*N) := by
    let a := mode m p A b 1 (1/4)
    let b' := mode n p A b 1 (1/4)
    have ha : 0 ≤ a := mode_nonneg m p A b zero_le_one
    have hb' : 0 ≤ b' := mode_nonneg n p A b zero_le_one
    have hx := mode_plus_regulator hm hA hb hC
    have hy := mode_plus_regulator hn hA hb hC
    change a * 17^(m*p) ≤ Real.sqrt D*X^(4*(m*p)) at hx
    change b' * 17^(n*p) ≤ Real.sqrt D*X^(4*(n*p)) at hy
    have hbound : 4*(m*p)+4*(n*p)+(m+n)*4 ≤ 8*N*p+8*N := by
      calc
        _ = (m+n)*(4*p+4) := by ring
        _ ≤ (N+N)*(4*p+4) := Nat.mul_le_mul_right _ (Nat.add_le_add hm hn)
        _ = _ := by ring
    calc
      _ = ((a*17^(m*p))*(b'*17^(n*p)))*S^((m+n)*4) := by
        unfold cut
        rw [Nat.add_mul,pow_add]
        norm_num
        ring
      _ ≤ ((Real.sqrt D*X^(4*(m*p)))*(Real.sqrt D*X^(4*(n*p))))*X^((m+n)*4) := by
        apply mul_le_mul (mul_le_mul hx hy (by positivity) (by positivity))
          (pow_le_pow_left₀ hS hSX _) (by positivity) (by positivity)
      _ = D*X^(4*(m*p)+4*(n*p)+(m+n)*4) := by
        rw [pow_add,pow_add]
        calc
          _ = (Real.sqrt D)^2*(X^(4*(m*p))*X^(4*(n*p))*X^((m+n)*4)) := by ring
          _ = _ := by rw [Real.sq_sqrt hD]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hbound) hD
  unfold ceil
  calc
    _ ≤ ∑ _m ∈ Finset.range (N+1), ∑ _n ∈ Finset.range (N+1), D*X^(8*N*p+8*N) := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro n hn
      exact hcut m n (Finset.mem_range_succ_iff.mp hm) (Finset.mem_range_succ_iff.mp hn)
    _ = (Q N)^2*(D*X^(8*N*p+8*N)) := by
      simp [Q,nsmul_eq_mul]
      ring
    _ ≤ X^2*(D*X^(8*N*p+8*N)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hq) hQX 2) (by positivity)
    _ = _ := by rw [pow_add]; ring

#print axioms ceil_at_one_poly
private theorem const_upper {p : ℕ} {c : ℝ}
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) : (10^9:ℝ) ≤ c := by
  have hp := one_le_Q p
  have he : (1:ℝ) ≤ 1+Real.exp 1 := le_add_of_nonneg_right (Real.exp_pos 1).le
  exact (le_mul_of_one_le_right (show (0:ℝ) ≤ 10^9 by norm_num) hp).trans
    ((le_mul_of_one_le_right (by positivity) he).trans hC)

private theorem exp_const_upper {p : ℕ} {c : ℝ}
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) :
    (10^9:ℝ)*Real.exp 1 ≤ c := by
  apply le_trans _ hC
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (le_add_of_nonneg_left (show (0:ℝ)≤1 by norm_num)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_Q p))

private theorem base_I_poly (N : ℕ) :
    I N 1 1 ≤ (21000000:ℝ)*(Q N)^3 := by
  have h : ((N*4:ℕ):ℝ)+1 ≤ 4*Q N := by push_cast; unfold Q; linarith
  unfold I K
  simp only [inv_one,one_pow,mul_one]
  calc
    _ ≤ (163840:ℝ)*(4*Q N)^3*(1+1) := by gcongr
    _ = (20971520:ℝ)*(Q N)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (zero_le_one.trans (one_le_Q N)) _)

private theorem base_I_at_one_bound (N p : ℕ) {c : ℝ}
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) : I N 1 1 ≤ (c*Q N)^3 :=
  (base_I_poly N).trans (positive_scale ((show (21000000:ℝ)≤10^9 by norm_num).trans
    (const_upper hC)) (c_one hC) (zero_le_one.trans (one_le_Q N)) (by decide))

private theorem base_jet_at_one_bound (N p : ℕ) {c : ℝ}
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) :
    pack N p (L N 1 1) ≤ (c*Q N)^(4*(N*p+2*(N*4))+1) := by
  let X := c*Q N
  let d := N*p+2*(N*4)
  have hc := c_one hC
  have hq := one_le_Q N
  have hx : 1 ≤ X := one_le_mul_of_one_le_of_one_le hc hq
  have hX0 : 0 ≤ X := zero_le_one.trans hx
  have hc2 : (2:ℝ) ≤ c := (by norm_num : (2:ℝ) ≤ 10^9).trans (const_upper hC)
  have h2 : (2:ℝ) ≤ X := hc2.trans (le_mul_of_one_le_right (zero_le_one.trans hc) hq)
  have h2' : (2:ℝ)≤X^3 := h2.trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ hx (show 1≤3 by decide) : X^1≤X^3))
  have hI : I N 1 1 ≤ X^3 := base_I_at_one_bound N p hC
  have hI0 : 0≤I N 1 1 := by unfold I K; positivity
  have hL : 2*L N 1 1 ≤ X^3 := by
    unfold L
    by_cases h : (1:ℝ)/16*I N 1 1 ≤ 1
    · simpa only [max_eq_left h,mul_one] using h2'
    · rw [max_eq_right (le_of_not_ge h)]
      exact (show (2:ℝ)*(1/16*I N 1 1) ≤ I N 1 1 by nlinarith).trans hI
  let J : ℝ := (((N*4:ℕ):ℝ)+1)/(2*Real.pi)
  have hJ0 : 0 ≤ J := by dsimp [J]; positivity
  have hJQ : J ≤ 4*Q N := by
    dsimp only [J]
    apply (div_le_iff₀ (by positivity)).2
    have hK : ((N*4:ℕ):ℝ)+1 ≤ 4*Q N := by push_cast; unfold Q; linarith
    have hpi : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    exact hK.trans (le_mul_of_one_le_right (by unfold Q; positivity) hpi)
  have hJ : J ≤ X := hJQ.trans (mul_le_mul_of_nonneg_right
    ((by norm_num : (4:ℝ) ≤ 10^9).trans (const_upper hC)) (zero_le_one.trans hq))
  have hG : 1+J^d ≤ X^(d+1) := by
    calc
      _ ≤ X^d+X^d := add_le_add (one_le_pow₀ hx) (pow_le_pow_left₀ hJ0 hJ _)
      _ = X^d*2 := by ring
      _ ≤ X^d*X := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [pow_succ]
  have hL0 : 0 ≤ L N 1 1 := zero_le_one.trans (le_max_left _ _)
  unfold pack
  change (2*L N 1 1)^d * (1+J^d) ≤ X^(4*d+1)
  calc
    _ ≤ (X^3)^d * X^(d+1) := mul_le_mul (pow_le_pow_left₀ (by positivity) hL _)
      hG (by positivity) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- The native final Fourier factor with the exactly factorized
one-dimensional lattice mass. Its physical-radius dependence is zero. -/
def seedDegreeFactor (N p : ℕ) (S : ℝ) : ℝ :=
  let d := N*4
  let s := N*p+2*d
  let b := 10*((d:ℝ)+1)
  let aπ := 1+2*Real.pi
  let J := max 1 (((d:ℝ)+2)/(2*Real.pi))
  let L := J * max 1 (b*Real.exp 1)
  let t := s+2*d
  (((d:ℝ)+1)*(2*b)*aπ)^s * Real.exp ((s:ℝ)+1) *
    ((((t:ℝ)+s+1)^(s+t)*L^t)) * S^d

private theorem seedFactor_poly (N p : ℕ) {c S : ℝ} (hS : 0≤S) (hSc : S ≤ c)
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c) :
    seedDegreeFactor N p S ≤ (c*Q N)^((7*p+84)*N+1) := by
  let X := c*Q N
  let d := N*4
  let s := N*p+2*d
  let t := s+2*d
  let q := Q N
  let b : ℝ := 10*((d:ℝ)+1)
  let J : ℝ := max 1 (((d:ℝ)+2)/(2*Real.pi))
  let L : ℝ := J*max 1 (b*Real.exp 1)
  have hq := one_le_Q N
  have hq0 := zero_le_one.trans hq
  have hc := c_one hC
  have hc' := const_upper hC
  have hce := exp_const_upper hC
  have hx : 1 ≤ X := one_le_mul_of_one_le_of_one_le hc hq
  have hx0 := zero_le_one.trans hx
  have hdc : (d:ℝ)+2 ≤ 4*q := by dsimp [d,q,Q]; push_cast; linarith
  have hb : b ≤ 40*q := by dsimp only [b]; linarith
  have hpi : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hJ1 : J ≤ 4*q := by
    apply max_le
    · linarith
    · exact (div_le_iff₀ (by positivity)).2 (hdc.trans (le_mul_of_one_le_right (by positivity) hpi))
  have hE : (1:ℝ) ≤ Real.exp 1 := (Real.one_le_exp_iff).2 zero_le_one
  have hL1 : max 1 (b*Real.exp 1) ≤ 40*Real.exp 1*q := by
    apply max_le
    · calc
        _ ≤ Real.exp 1 := hE
        _ ≤ 40*Real.exp 1 := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hq
    · exact (mul_le_mul_of_nonneg_right hb (Real.exp_pos 1).le).trans_eq (by ring)
  have hL0 : 0 ≤ L := by dsimp [L,J]; positivity
  have hL : L ≤ X^2 := by
    have hJ0 : 0 ≤ J := zero_le_one.trans (le_max_left _ _)
    calc
      _ ≤ (4*q)*(40*Real.exp 1*q) := mul_le_mul hJ1 hL1
        (zero_le_one.trans (le_max_left _ _)) (by positivity)
      _ = 160*Real.exp 1*q^2 := by ring
      _ ≤ _ := positive_scale (hce.trans' (by
        exact mul_le_mul_of_nonneg_right (show (160:ℝ)≤10^9 by norm_num) (Real.exp_pos 1).le))
        hc hq0 (by decide)
  have hAπ : 1+2*Real.pi ≤ (9:ℝ) := by linarith [Real.pi_lt_four]
  have hfac : ((d:ℝ)+1)*(2*b)*(1+2*Real.pi) ≤ X^2 := by
    have h1 : (d:ℝ)+1 ≤ 4*q := by linarith
    calc
      _ ≤ (4*q)*(2*(40*q))*9 := by gcongr <;> dsimp [b] <;> positivity
      _ = 2880*q^2 := by ring
      _ ≤ _ := positive_scale ((show (2880:ℝ)≤10^9 by norm_num).trans hc') hc hq0 (by decide)
  have hst : (t:ℝ)+s+1 ≤ X := by
    have hP : 2*(p:ℝ)+25 ≤ c := by
      have hCp : (10^9:ℝ)*((p:ℝ)+1) ≤ c :=
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.exp_pos 1).le)).trans hC
      linarith [show (0:ℝ)≤p by positivity]
    calc
      _ ≤ (2*(p:ℝ)+25)*q := by
        dsimp [t,s,d,q,Q]
        push_cast
        nlinarith [show 0 ≤ (p:ℝ) by positivity, show 0 ≤ (N:ℝ) by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_right hP hq0
  have hE' : Real.exp 1 ≤ X := by
    apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans hc) hq)
    linarith [Real.exp_pos 1]
  have hS' : S ≤ X := hSc.trans (le_mul_of_one_le_right (zero_le_one.trans hc) hq)
  have hexp : Real.exp ((s:ℝ)+1) ≤ X^(s+1) := by
    have he : Real.exp ((s:ℝ)+1) = (Real.exp 1)^(s+1) := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring
    rw [he]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le hE' _
  have hb0 : 0≤b := by dsimp [b]; positivity
  change (((d:ℝ)+1)*(2*b)*(1+2*Real.pi))^s * Real.exp ((s:ℝ)+1) *
    (((t:ℝ)+s+1)^(s+t)*L^t)*S^d ≤ _
  calc
    _ ≤ (X^2)^s*X^(s+1)*(X^(s+t)*(X^2)^t)*X^d := by
      gcongr <;> positivity
    _ = _ := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
      congr 1
      dsimp [d,s,t]
      ring

#print axioms seedFactor_poly

private theorem checked_raw_relative_bound (N p : ℕ) (hN : 1≤N) {A b R τ S c H : ℝ}
    (hA : 0≤A) (hAc : A≤c) (hb : 0≤b) (hS : 0≤S) (hSc : S≤c)
    (hC : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c)
    (hτ : 0<τ) (ht : τ≤1) (hR : 0≤R) (hH : 1≤H) (hW : W R τ≤Q N*H) :
    budget N p A b R τ S (seedDegreeFactor N p S) ≤
      (c^((24*p+157)))^N*(Q N)^((24*p+157)*N)*
        ((4*N).factorial:ℝ)*((N+N).factorial:ℝ)^b*H^((5*p+16)*N) := by
  let X := c*Q N
  let g := (5*p+16)*N
  let u := 8*N*p+8*N+2
  let v := 4*(N*p+2*(N*4))+1
  let z := (7*p+84)*N+1
  let e := 3*(N*4)+u+v+z
  let d := 24*p+157
  let fac := ((N*4).factorial:ℝ)*((N+N).factorial:ℝ)^b
  have hq := one_le_Q N
  have hc := c_one hC
  have hX : 1≤X := one_le_mul_of_one_le_of_one_le hc hq
  have hX0 := zero_le_one.trans hX
  have hH0 := zero_le_one.trans hH
  have hIp : 0≤I N 1 1 := by unfold I K; positivity
  have hL : 0≤L N 1 1 := zero_le_one.trans (le_max_left _ _)
  have hP : 0≤pack N p (L N 1 1) := by unfold pack; positivity
  have hI := base_I_at_one_bound N p hC
  have hp := base_jet_at_one_bound N p hC
  have he := ceil_at_one_poly N p hA hb hS hSc hC
  have hG : 0≤seedDegreeFactor N p S := by unfold seedDegreeFactor; positivity
  have hG' := seedFactor_poly N p hS hSc hC
  have hB₀ : 0≤ceil N p A b 1 (1/4) S := by
    unfold ceil
    apply Finset.sum_nonneg
    intro m _
    apply Finset.sum_nonneg
    intro n _
    have hm := mode_nonneg m p A b (τ := 1/4) zero_le_one
    have hn := mode_nonneg n p A b (τ := 1/4) zero_le_one
    unfold cut
    positivity
  have hFac : 0 ≤ fac := by dsimp [fac]; positivity
  have hB : budget N p A b 1 1 S (seedDegreeFactor N p S) ≤ A*fac*X^e := by
    unfold budget
    calc
      _ ≤ (((N*4).factorial:ℝ)*(X^3)^(N*4)) *
          ((A*(((N+N).factorial:ℝ)^b)*X^u)*X^v*X^z) := by
        gcongr <;> positivity
      _ = _ := by
        dsimp only [e,fac]
        rw [← pow_mul,pow_add,pow_add,pow_add]
        ring
  have hqX : Q N≤X := le_mul_of_one_le_left (zero_le_one.trans hq) hc
  have hW' : W R τ≤X*H := hW.trans (mul_le_mul_of_nonneg_right hqX hH0)
  have hWp : 0≤W R τ := zero_le_one.trans (W_one_le hτ ht hR)
  have hA' : A≤X := hAc.trans (le_mul_of_one_le_right (zero_le_one.trans hc) hq)
  have E : e+g+1≤d*N := by
    have he' : e+g+1=(24*p+152)*N+5 := by dsimp only [e,g,u,v,z]; ring
    rw [he']
    dsimp only [d]
    have h : 5≤5*N := by simpa only [mul_one] using Nat.mul_le_mul_left 5 hN
    calc
      _ ≤ (24*p+152)*N+5*N := Nat.add_le_add_left h _
      _ = _ := by ring
  calc
    _ ≤ budget N p A b 1 1 S (seedDegreeFactor N p S)*(W R τ)^g :=
      budget_geometry N p hτ ht hR hS hG
    _ ≤ A*fac*X^e*(X*H)^g :=
      mul_le_mul hB (pow_le_pow_left₀ hWp hW' _) (by positivity) (by positivity)
    _ = A*fac*X^(e+g)*H^g := by rw [mul_pow,pow_add]; ring
    _ ≤ X*fac*X^(e+g)*H^g := by gcongr
    _ = fac*X^(e+g+1)*H^g := by rw [pow_succ]; ring
    _ ≤ fac*X^(d*N)*H^g := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX E) hFac)
        (pow_nonneg hH0 _)
    _ = _ := by
      change fac*(c*Q N)^(d*N)*H^g =
        (c^d)^N*(Q N)^(d*N)*((4*N).factorial:ℝ)*((N+N).factorial:ℝ)^b*H^g
      dsimp only [fac]
      rw [mul_pow,pow_mul c,show N*4=4*N by omega]
      ring

/-- The verified native real (4.5) coefficient, after the exact
one-dimensional lattice mass factorization. The degree in physical
geometry is linear and the coefficient is only factorial in degree. -/
theorem raw_budget_factorial_relative (p : ℕ) {A b S : ℝ} (hA : 0≤A) (hb : 0≤b) (hS : 0≤S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ {R τ H : ℝ},
      0<τ → τ≤1 → 0≤R → 1≤H → W R τ≤Q N*H →
      budget N p A b R τ S (seedDegreeFactor N p S) ≤
        C^N*(N.factorial:ℝ)^(24*p+157+4+2*⌈b⌉₊)*H^((5*p+16)*N) := by
  let c := (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1)+A+S+1
  let d := 24*p+157
  let C := c^d*(2*Real.exp 1)^d*256*(4:ℝ)^(⌈b⌉₊)
  have hc' : (10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) ≤ c := by dsimp [c]; linarith
  have hc := c_one hc'
  have hcA : A≤c := by dsimp [c]; linarith [show (0:ℝ)≤(10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) by positivity]
  have hcS : S≤c := by dsimp [c]; linarith [show (0:ℝ)≤(10^9:ℝ)*((p:ℝ)+1)*(1+Real.exp 1) by positivity]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro N hN R τ H hτ ht hR hH hW
  apply (checked_raw_relative_bound N p hN hA hcA hb hS hcS hc' hτ ht hR hH hW).trans
  exact mul_le_mul_of_nonneg_right
    (OSWRealFactorialBudget.absorb_real_density_degree_factors (C := c^d) (b := b)
      (by positivity) d N hN) (pow_nonneg (zero_le_one.trans hH) _)

#print axioms raw_budget_factorial_relative

end OSWRealGeometryArithmetic

noncomputable section
namespace OSWPhysicalFlatVolume
open Set MeasureTheory
open scoped BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

/-- The actual rectangle decomposition compares the original product
Lebesgue law of the spacetime slots with the Euclidean flattened
volume. No unidentified Haar proportionality constant is left. -/
theorem flat_preserves_actual_volume (n : ℕ) : MeasurePreserving (flat n) := by
  let c : Tuples n → (Fin n × Fin 4 → ℝ) := fun x ij => x ij.1 ij.2
  have hc : Measurable c :=
    (continuous_pi fun (ij : Fin n × Fin 4) => (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) ij.2).comp
      (continuous_apply ij.1)).measurable
  have hC : MeasurePreserving c := by
    refine ⟨hc,?_⟩
    change Measure.map c volume = Measure.pi (fun _ : Fin n × Fin 4 => (volume : Measure ℝ))
    refine (Measure.pi_eq (fun s hs => ?_)).symm
    let S (i : Fin n) : Set Euclidean4 :=
      (WithLp.ofLp : Euclidean4 → Fin 4 → ℝ) ⁻¹' Set.pi Set.univ (fun j => s (i,j))
    have hPre : c ⁻¹' Set.pi Set.univ s = Set.pi Set.univ S := by
      ext x
      constructor
      · intro h
        exact fun i _ j _ => h (i,j) (mem_univ _)
      · intro h
        exact fun ij _ => h ij.1 (mem_univ _) ij.2 (mem_univ _)
    have hSi (i : Fin n) : volume (S i) = ∏ j, volume (s (i,j)) := by
      let r := Set.pi Set.univ (fun j : Fin 4 => s (i,j))
      have hr : MeasurableSet r := MeasurableSet.univ_pi (fun j => hs (i,j))
      have h := congrArg (fun ν : Measure (Fin 4 → ℝ) => ν r)
        (PiLp.volume_preserving_ofLp (Fin 4)).map_eq
      rw [Measure.map_apply (PiLp.volume_preserving_ofLp (Fin 4)).measurable hr,volume_pi_pi] at h
      exact h
    rw [Measure.map_apply hc (MeasurableSet.univ_pi hs),hPre,volume_pi_pi]
    simp only [hSi,Fintype.prod_prod_type]
  exact (PiLp.volume_preserving_toLp (Fin n × Fin 4)).comp hC

#print axioms flat_preserves_actual_volume
end OSWPhysicalFlatVolume

noncomputable section
open Set Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWRotatedCut OSWForwardAtlas OSWQuantifiedCellMeasures
namespace OSWAbsoluteNormalization

private theorem native_real_density_budget_eq_checked (n p : ℕ) (A b R τ : ℝ)
    (hτ : 0<τ) (hS : Summable intWeight) :
    explicitRealDensityBudget n p A b R τ =
      OSWRealGeometryArithmetic.budget n p A b R τ (∑' z : ℤ, intWeight z)
        (OSWRealGeometryArithmetic.seedDegreeFactor n p (∑' z : ℤ, intWeight z)) := by
  have hI : explicitInverseBudget n τ R = OSWRealGeometryArithmetic.I n R τ := by
    unfold explicitInverseBudget OSWRealGeometryArithmetic.I OSWRealGeometryArithmetic.K
    have hp : (((n*4:ℕ):ℝ)+1) ≠ 0 := by positivity
    field_simp [hτ.ne',hp] <;> ring
  unfold explicitRealDensityBudget OSWRealGeometryArithmetic.budget OSWRealGeometryArithmetic.L
  rw [hI]
  unfold degreeCutCeiling OSWRealGeometryArithmetic.ceil cutNumericalCoefficient
    OSWRealGeometryArithmetic.cut physicalModeBudget OSWRealGeometryArithmetic.mode cutMaskJet
    OSWRealGeometryArithmetic.mask packedJetCoefficient OSWRealGeometryArithmetic.pack
    explicitSeedFactor OSWRealGeometryArithmetic.seedDegreeFactor
  rw [grid_weight_factorizes hS]

private theorem chosen_analytic_point_le {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {n : ℕ} (hn : 0<n) {x : Eucl (n*4)} (hx : x ∈ canonicalChronological n)
    {U : Set (Eucl (n*4))} {g : Eucl (n*4)→ℂ} (hU : IsOpen U) (hxU : x∈U)
    (hg : Continuous g) {B : ℝ} (hB : ‖g x‖≤B)
    (hr : ∀ f : 𝓢(Eucl (n*4),ℂ), tsupport (f : Eucl (n*4) → ℂ) ⊆ U →
      canonicalAbsoluteDistribution F n f = ∫ y, g y*f y) :
    ‖canonicalPointValue h hn x hx‖≤B := by
  let q := canonical_OS_analytic_germ h hn x hx
  obtain ⟨hV,hxV,hc,_,hRep⟩ := q.choose_spec.choose_spec
  have he : EqOn q.choose_spec.choose g (q.choose ∩ U) :=
    continuous_representatives_eqOn (hV.inter hU) hc hg (fun f _ hf =>
      (hRep f (hf.trans inter_subset_left)).symm.trans (hr f (hf.trans inter_subset_right)))
  change ‖q.choose_spec.choose x‖≤B
  rw [he ⟨hxV,hxU⟩]
  exact hB

open OSWRealRelativePacket

def relativeActualGrowthFactor {k : ℕ} (t : Fin k → ℝ) (x : Fin k → SpatialGap) : ℝ :=
  (1+‖x‖)*(1+∑ i,t i)*(1+∑ i,(t i)⁻¹)

private theorem relativeActualGrowthFactor_ge_one {k : ℕ} (t : Fin k → ℝ) (x : Fin k → SpatialGap)
    (ht : ∀ i,0<t i) : 1≤relativeActualGrowthFactor t x := by
  unfold relativeActualGrowthFactor
  have ht0 : 0≤∑ i,t i := Finset.sum_nonneg fun i _ => (ht i).le
  have ht1 : 0≤∑ i,(t i)⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (ht i).le
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_right ht0))
    (le_add_of_nonneg_right ht1)

def exactRealRelativeValue {F : ScalarFamily} (h : CorrectedScalarOSAxioms F) {k : ℕ}
    (t : Fin k → ℝ) (x : Fin k → SpatialGap) (ht : ∀ i,0<t i) : ℂ :=
  canonicalPointValue h (Nat.succ_pos k) (canonicalAbsoluteCoords (k+1) (accumulate 0 t x))
    (by
      change strictChronological ((canonicalAbsoluteCoords (k+1)).symm
        (canonicalAbsoluteCoords (k+1) (accumulate 0 t x)))
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact accumulate_strict 0 t x ht)

private theorem length_succ_le_two_pow (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem exact_factorial_succ_bound {C H : ℝ} (hC : 0≤C) (hH : 1≤H)
    {k : ℕ} (hk : 1≤k) (B d : ℕ) :
    C^(k+1)*((k+1).factorial:ℝ)^B*H^(d*(k+1)) ≤
      C*(C*(2:ℝ)^B)^k*(k.factorial:ℝ)^B*H^((2*d)*k) := by
  have hs : ((k:ℝ)+1) ≤ (2:ℝ)^k := by exact_mod_cast length_succ_le_two_pow k
  have hF : ((k+1).factorial:ℝ) ≤ (2:ℝ)^k*(k.factorial:ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  have he : d*(k+1) ≤ (2*d)*k := calc
    _ ≤ d*(k+k) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  calc
    _ ≤ C^(k+1)*((2:ℝ)^k*(k.factorial:ℝ))^B*H^((2*d)*k) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hF _) (by positivity))
        (pow_le_pow_right₀ hH he) (by positivity) (by positivity)
    _ = _ := by
      rw [pow_succ C k,mul_pow,← pow_mul, Nat.mul_comm k B,pow_mul,mul_pow]
      ring

/-- Actual all-degree OS II (4.5) in true relative Euclidean coordinates,
including the degree-one constant. There is one factorial coefficient
and a physical exponent linear in the number of gaps. No auxiliary
analytic representative or arbitrary contact extension enters the value. -/
theorem corrected_OS_relative_real_growth {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (hS : Summable intWeight) :
    ∃ (M B : ℕ) (A C : ℝ), 0<M ∧ 0<A ∧ 0<C ∧
      ∀ (k : ℕ) (t : Fin k → ℝ) (x : Fin k → SpatialGap) (ht : ∀ i,0<t i),
        ‖exactRealRelativeValue h t x ht‖ ≤
          A*C^k*(k.factorial:ℝ)^B*(relativeActualGrowthFactor t x)^(M*k) := by
  obtain ⟨p,A,b,hA,hb,hBound⟩ := corrected_OS_canonical_quantitative_density h hS
  let S := ∑' z : ℤ, intWeight z
  have hS0 : 0≤S := tsum_nonneg (fun z => by dsimp [intWeight]; positivity)
  obtain ⟨C,hC,hRaw⟩ := OSWRealGeometryArithmetic.raw_budget_factorial_relative p hA.le hb hS0
  let t₀ : Fin 0 → ℝ := fun _ => 0
  let x₀ : Fin 0 → SpatialGap := fun _ => 0
  let κ := ‖exactRealRelativeValue h t₀ x₀ (fun j => Fin.elim0 j)‖
  let B := 24*p+157+4+2*⌈b⌉₊
  let d := 5*p+16
  have hA₀ : 0 < max C κ := hC.trans_le (le_max_left _ _)
  refine ⟨2*d,B,max C κ,C*(2:ℝ)^B,by dsimp [d]; omega,hA₀,by positivity,?_⟩
  intro k t x ht
  by_cases hk : k=0
  · subst k
    have ht0 : t=t₀ := by funext j; exact Fin.elim0 j
    have hx0 : x=x₀ := by funext j; exact Fin.elim0 j
    subst t
    subst x
    simpa only [pow_zero,Nat.mul_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one] using
      (le_max_right C κ)
  · have hk' : 1≤k := by omega
    let R := (∑ i,t i)+(k:ℝ)*‖x‖
    let X : Tuples (k+1) := OSWRealRelativePacket.accumulate 0 t x
    let τ := gapFloor t
    let H := relativeActualGrowthFactor t x
    obtain ⟨hτ,ht1,hR,hX,hGap,hW⟩ := relative_actual_packet_geometry t x ht
    change (1+R)/τ ≤ ((k:ℝ)+1)*H at hW
    have hH : 1≤H := relativeActualGrowthFactor_ge_one t x ht
    have hW' : OSWRealGeometryArithmetic.W R τ ≤ OSWRealGeometryArithmetic.Q (k+1)*H := by
      apply hW.trans
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hH)
      unfold OSWRealGeometryArithmetic.Q
      push_cast
      linarith
    obtain ⟨U,g,hU,hXU,hGc,hGa,hGB,hRepr⟩ :=
      hBound (show 2≤k+1 by omega) X (τ := τ) (R := R) hτ ht1 hR hX hGap
    have hV : ‖exactRealRelativeValue h t x ht‖ ≤ explicitRealDensityBudget (k+1) p A b R τ :=
      chosen_analytic_point_le h (Nat.succ_pos k) _ hU hXU hGc hGB hRepr
    have hR' := hRaw (k+1) (Nat.succ_pos k) hτ ht1 hR hH hW'
    rw [native_real_density_budget_eq_checked (k+1) p A b R τ hτ hS] at hV
    have hFinal := exact_factorial_succ_bound hC.le hH hk' B d
    exact (hV.trans hR').trans (hFinal.trans (by
      gcongr
      exact le_max_left _ _))

#print axioms native_real_density_budget_eq_checked
#print axioms corrected_OS_relative_real_growth
end OSWAbsoluteNormalization
