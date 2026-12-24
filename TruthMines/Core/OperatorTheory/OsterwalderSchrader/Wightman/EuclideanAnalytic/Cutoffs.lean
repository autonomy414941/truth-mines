module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Constructions
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.RealDeriv
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutCauchy
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerOSII
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerCutFourier
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Choose.Bounds
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerPhysicalCut
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators SchwartzMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.Ehrenpreis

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


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.Ehrenpreis

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

open Set Function
open scoped ContDiff Topology SchwartzMap BigOperators

/-- The derivative envelope of a finite pointwise product is additive, not
multiplicative, in the per-factor exponential bases. -/
private theorem product_jet_envelope {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E → ℂ) (B : ℝ) (N : ℕ)
    (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (hD : ∀ i k, k ≤ N → ∀ x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ B^k)
    (s : Finset ι) (k : ℕ) (hk : k ≤ N) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y => ∏ i ∈ s, f i y) x‖ ≤ ((s.card : ℝ)*B)^k := by
  classical
  refine (norm_iteratedFDeriv_prod_le (f := f) (u := s) (fun i _ => hs i) (n := k) (x := x) (by simp)).trans ?_
  rw [← show (∑ i ∈ s, B) = (s.card : ℝ)*B by simp, Finset.sum_pow]
  apply Finset.sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.prod_multiset_map_count]
  have hsub : p.val.toFinset ⊆ s := fun i hi =>
    (Finset.mem_sym_iff.mp hp) i (Multiset.mem_toFinset.mp hi)
  have hprod : (∏ j ∈ p.val.toFinset, B ^ p.val.count j) =
      ∏ j ∈ s, B ^ p.val.count j := by
    apply Finset.prod_subset hsub
    intro j _ hj
    rw [Multiset.count_eq_zero.mpr (fun h => hj (Multiset.mem_toFinset.mpr h)),pow_zero]
  change (∏ j ∈ s, ‖iteratedFDeriv ℝ (p.val.count j) (f j) x‖) ≤
    ∏ m ∈ p.val.toFinset, B ^ p.val.count m
  rw [hprod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
  apply hD
  exact (Multiset.count_le_card _ _).trans (by simpa using hk)


def innerCube (d : ℕ) : Set (Eucl d) := {x | ∀ i, |10 * x i - 5| < 1}
def outerCube (d : ℕ) : Set (Eucl d) := {x | ∀ i, |10 * x i - 5| ≤ 4}

theorem innerCube_open (d : ℕ) : IsOpen (innerCube d) := by
  rw [show innerCube d = ⋂ i : Fin d, {x | |10*x i-5| < 1} by ext; simp [innerCube]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

theorem outerCube_compact (d : ℕ) : IsCompact (outerCube d) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph
  have h : outerCube d = e ⁻¹' (univ.pi (fun _ : Fin d => Icc (1/10:ℝ) (9/10))) := by
    ext x
    simp only [outerCube,mem_ofPred_eq,mem_preimage,Set.mem_univ_pi]
    constructor
    · intro hx i
      have hi := abs_le.mp (hx i)
      change (1/10:ℝ) ≤ x i ∧ x i ≤ (9/10:ℝ)
      exact ⟨by linarith [hi.1],by linarith [hi.2]⟩
    · intro hx i
      have hi := hx i
      change (1/10:ℝ) ≤ x i ∧ x i ≤ (9/10:ℝ) at hi
      exact abs_le.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩
  rw [h]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi (fun _ : Fin d => isCompact_Icc))

theorem outerCube_inside_unit (d : ℕ) :
    outerCube d ⊆ {x : Eucl d | ∀ i, x i ∈ Ioo 0 1} := by
  intro x hx i
  have h := abs_le.mp (hx i)
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

private def cellFactor {d : ℕ} (f : ℝ → ℝ) (i : Fin d) (x : Eucl d) : ℂ :=
  (f (10*x i-5) : ℂ)

private theorem cellFactor_smooth {d : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (cellFactor f i) := by
  have hP : ContDiff ℝ ∞ (fun x : Eucl d => x i) :=
    (PiLp.proj 2 (fun _ : Fin d => ℝ) i : Eucl d →L[ℝ] ℝ).contDiff
  exact Complex.ofRealCLM.contDiff.comp
    (hf.comp ((contDiff_const.mul hP).sub contDiff_const))

private theorem cellFactor_jet {d N : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hD : ∀ k ≤ N, ∀ x : ℝ, ‖iteratedDeriv k f x‖ ≤ ((N:ℝ)+1)^k)
    (i : Fin d) (k : ℕ) (hk : k ≤ N) (x : Eucl d) :
    ‖iteratedFDeriv ℝ k (cellFactor f i) x‖ ≤ (10*((N:ℝ)+1))^k := by
  let L : Eucl d →L[ℝ] ℝ := (10:ℝ) • PiLp.proj 2 (fun _ : Fin d => ℝ) i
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
    ∃ a : 𝓢(Eucl d,ℂ), tsupport (a : Eucl d → ℂ) ⊆ outerCube d ∧
      EqOn (a : Eucl d → ℂ) (fun _ => 1) (innerCube d) ∧
      ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k (a : Eucl d → ℂ) x‖ ≤
        (10*(d:ℝ)*((N:ℝ)+1))^k := by
  obtain ⟨f,hf,hs,hp,hD⟩ := TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.Ehrenpreis.ehrenpreis_cutoff N
  let b := fun x : Eucl d => ∏ i : Fin d, cellFactor f i x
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
    convert product_jet_envelope (cellFactor f) (10*((N:ℝ)+1)) N
      (cellFactor_smooth hf) (cellFactor_jet hf hD) Finset.univ k hk x using 1
    rw [Finset.card_univ,Fintype.card_fin]; ring
end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open LineDeriv
open scoped ContDiff Topology SchwartzMap BigOperators

private def snocRepeated {E : Type*} {k : ℕ} (v : E) (w : Fin k → E) (j : ℕ) :
    Fin (k+j) → E := Fin.append w (fun _ : Fin j => v)

private theorem snocRepeated_succ {E : Type*} {k : ℕ} (v : E) (w : Fin k → E) (j : ℕ) :
    snocRepeated v w (j+1) = Fin.snoc (snocRepeated v w j) v := by
  unfold snocRepeated
  rw [← Fin.append_snoc]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

private theorem norm_prod_snocRepeated {E : Type*} [Norm E] {k : ℕ}
    (v : E) (w : Fin k → E) (j : ℕ) :
    (∏ i, ‖snocRepeated v w j i‖) = (∏ i, ‖w i‖) * ‖v‖^j := by
  unfold snocRepeated
  rw [Fin.prod_univ_add]
  simp

private theorem direction_power_jet_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (v : E) (w : Fin k → E) (j : ℕ)
    (f : 𝓢(E,ℂ)) (x : E) :
    iteratedFDeriv ℝ k ((((fun g : 𝓢(E,ℂ) => ∂_{v} g)^[j]) f : 𝓢(E,ℂ)) : E → ℂ) x w =
      iteratedFDeriv ℝ (k+j) (f : E → ℂ) x (snocRepeated v w j) := by
  induction j generalizing f with
  | zero =>
    have he : snocRepeated v w 0 = w := by
      unfold snocRepeated
      rw [Fin.append_right_nil _ _ rfl]
      rfl
    rw [he]
    rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply,ih]
    rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv
      (m := snocRepeated v w j) (f := (∂_{v} f : 𝓢(E,ℂ))),
      ← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv (m := snocRepeated v w (j+1)),
      iteratedLineDerivOp_succ_right]
    simp [snocRepeated_succ]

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

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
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


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.CellCutoff
