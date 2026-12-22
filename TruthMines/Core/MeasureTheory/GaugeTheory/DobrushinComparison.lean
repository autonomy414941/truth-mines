module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Dobrushin comparison for finite-range Gibbs laws on compact product spaces

Let `X` be a compact metrizable space with a reference probability measure `ν`, and let
`H i` be the log-density of the coordinate `i ∈ ι` given all the others. The index set is
countable, so infinite lattices are included, and each `H i` may depend on `i` itself and on
finitely many neighbours `nb i k`, `k ∈ κ`, only.

If changing one neighbour changes `H i` by at most `2 b` (counted with multiplicity), the
total-variation influence of that neighbour is at most `tanh b`. Let `q = |κ| tanh b`. This file
proves the following explicit finite-range form of Dobrushin's theorem, for laws with the same
single-site specification. Uniqueness needs `q < 1` and the estimates need `q ≤ 1`:

* `integral_siteAverage_of_rotate`: on a compact group, a law which is invariant under rotation
  of the coordinate `i` after division by `exp (H i)` satisfies the single-site equation at `i`;
* `FiniteRangeInteraction.exists_resampling`: averaging `F` finitely often over sites of a set
  `V` with `D i ≥ 1` leaves a function of total oscillation at most `∑ i ∈ V, q ^ D i * osc_i F`
  in the directions of `V`. Here `q = m tanh b ≤ 1`, where `m` counts only neighbours inside `V`;
* `dobrushin_comparison`: two normalized positive functionals, which satisfy the single-site
  equations wherever the integer gauge `D` is positive, differ on a local function `F` by at
  most `∑ i, q ^ D i * osc_i F`;
* `IsSingleSiteGibbs.unique`: there is at most one Gibbs law;
* `IsSingleSiteGibbs.abs_covariance_le`: covariances of local functions decay like `q ^ D`.

References: R. L. Dobrushin, *Theory Probab. Appl.* 13 (1968) 197–224 and 15 (1970) 458–486;
H.-O. Georgii, *Gibbs Measures and Phase Transitions*, Theorems 8.7 and 8.20.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set

/-! ## Total variation of an exponential tilt -/

section Tilt

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
private theorem integral_tilted_eq_div (u f : X → ℝ) :
    ∫ t, f t ∂ν.tilted u = (∫ t, f t * Real.exp (u t) ∂ν) / ∫ t, Real.exp (u t) ∂ν := by
  rw [integral_tilted, ← integral_div]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change Real.exp (u t) / _ * f t = f t * Real.exp (u t) / _
  ring

private theorem tanh_eq_div {b s : ℝ} (hs : s = Real.exp b * Real.exp b) :
    Real.tanh b = (s - 1) / (s + 1) := by
  have h := Real.exp_pos b
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hs]
  have h1 : Real.exp b + (Real.exp b)⁻¹ ≠ 0 := by positivity
  have h2 : Real.exp b * Real.exp b + 1 ≠ 0 := by positivity
  field_simp

private theorem integral_tilted_sub_le_aux {u v f : X → ℝ}
    (hu : Integrable (fun t => Real.exp (u t)) ν) (hv : Integrable (fun t => Real.exp (v t)) ν)
    (hfu : Integrable (fun t => f t * Real.exp (u t)) ν)
    (hfv : Integrable (fun t => f t * Real.exp (v t)) ν)
    {b c d : ℝ} (hb : 0 < b) (hc : ∀ t, c ≤ f t) (hd : ∀ t, f t ≤ c + d)
    (huv : ∀ t, |u t - v t| ≤ 2 * b) :
    ∫ t, f t ∂ν.tilted u - ∫ t, f t ∂ν.tilted v ≤ Real.tanh b * d := by
  have hZ : 0 < ∫ t, Real.exp (u t) ∂ν := integral_exp_pos hu
  have hW : 0 < ∫ t, Real.exp (v t) ∂ν := integral_exp_pos hv
  obtain ⟨t₀⟩ := ν.nonempty_of_neZero
  have hd0 : 0 ≤ d := by linarith [hc t₀, hd t₀]
  simp only [integral_tilted_eq_div]
  set Z := ∫ t, Real.exp (u t) ∂ν
  set W := ∫ t, Real.exp (v t) ∂ν
  let s : ℝ := Real.exp b * Real.exp b
  have hs : 1 < s := by
    have h1 : 1 < Real.exp b := Real.one_lt_exp_iff.mpr hb
    nlinarith
  have hs0 : 0 < s := by linarith
  have hsexp : s = Real.exp (2 * b) := by rw [two_mul, Real.exp_add]
  let x : X → ℝ := fun t => Real.exp (u t) / Z
  let y : X → ℝ := fun t => Real.exp (v t) / W
  have hxi : Integrable x ν := hu.div_const Z
  have hyi : Integrable y ν := hv.div_const W
  have hx1 : ∫ t, x t ∂ν = 1 := by
    simp only [x]; rw [integral_div]; exact div_self hZ.ne'
  have hy1 : ∫ t, y t ∂ν = 1 := by
    simp only [y]; rw [integral_div]; exact div_self hW.ne'
  let a : ℝ := W / Z
  have ha : 0 < a := div_pos hW hZ
  have hupper (t : X) : x t ≤ a * s * y t := by
    have h : Real.exp (u t) ≤ s * Real.exp (v t) := by
      rw [hsexp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (huv t)).2])
    calc
      x t ≤ s * Real.exp (v t) / Z := div_le_div_of_nonneg_right h hZ.le
      _ = a * s * y t := by simp only [a, y]; field_simp
  have hlower (t : X) : a * y t ≤ s * x t := by
    have h : Real.exp (v t) ≤ s * Real.exp (u t) := by
      rw [hsexp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (huv t)).1])
    calc
      a * y t = Real.exp (v t) / Z := by simp only [a, y]; field_simp
      _ ≤ s * Real.exp (u t) / Z := div_le_div_of_nonneg_right h hZ.le
      _ = s * x t := by simp only [x]; ring
  have hM : 1 ≤ a * s := by
    have h := integral_mono hxi (hyi.const_mul (a * s)) hupper
    rwa [integral_const_mul, hx1, hy1, mul_one] at h
  have hm : a ≤ s := by
    have h := integral_mono (hyi.const_mul a) (hxi.const_mul s) hlower
    rwa [integral_const_mul, integral_const_mul, hx1, hy1, mul_one, mul_one] at h
  -- the chord of the convex function `(r - 1)⁺` on `[a / s, a s]`
  let α : ℝ := (a * s - 1) / (a * (s ^ 2 - 1))
  have hden : 0 < a * (s ^ 2 - 1) := mul_pos ha (by nlinarith)
  have hα : 0 ≤ α := div_nonneg (by linarith) hden.le
  have hpt (t : X) : (f t - c) * (x t - y t) ≤ d * (α * (s * x t - a * y t)) := by
    have hlow := hlower t
    rcases le_total (x t) (y t) with h | h
    · have h1 : (f t - c) * (x t - y t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [hc t]) (by linarith)
      have h2 : 0 ≤ d * (α * (s * x t - a * y t)) :=
        mul_nonneg hd0 (mul_nonneg hα (by linarith))
      linarith
    · have hchord : x t - y t ≤ α * (s * x t - a * y t) := by
        simp only [α]
        rw [div_mul_eq_mul_div, le_div_iff₀ hden]
        nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr (hupper t))]
      calc
        _ ≤ d * (x t - y t) := mul_le_mul_of_nonneg_right (by linarith [hd t]) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left hchord hd0
  have hfx : Integrable (fun t => f t * x t) ν := by
    simpa only [x, mul_div_assoc] using hfu.div_const Z
  have hfy : Integrable (fun t => f t * y t) ν := by
    simpa only [y, mul_div_assoc] using hfv.div_const W
  have hleft : ∫ t, (f t - c) * (x t - y t) ∂ν =
      (∫ t, f t * Real.exp (u t) ∂ν) / Z - (∫ t, f t * Real.exp (v t) ∂ν) / W := by
    have h1 : (fun t => (f t - c) * (x t - y t)) =
        fun t => (f t * x t - f t * y t) - (c * x t - c * y t) := by funext t; ring
    have h2 : ∫ t, ((f t * x t - f t * y t) - (c * x t - c * y t)) ∂ν =
        (∫ t, (f t * x t - f t * y t) ∂ν) - ∫ t, (c * x t - c * y t) ∂ν :=
      integral_sub (hfx.sub hfy) ((hxi.const_mul c).sub (hyi.const_mul c))
    rw [h1, h2, integral_sub hfx hfy, integral_sub (hxi.const_mul c) (hyi.const_mul c),
      integral_const_mul, integral_const_mul, hx1, hy1]
    simp only [x, y, ← mul_div_assoc]
    rw [integral_div, integral_div]
    ring
  have hright : ∫ t, d * (α * (s * x t - a * y t)) ∂ν = d * (α * (s - a)) := by
    rw [integral_const_mul, integral_const_mul,
      integral_sub (hxi.const_mul s) (hyi.const_mul a), integral_const_mul, integral_const_mul,
      hx1, hy1, mul_one, mul_one]
  have hint1 : Integrable (fun t => (f t - c) * (x t - y t)) ν := by
    have h1 : (fun t => (f t - c) * (x t - y t)) =
        fun t => (f t * x t - f t * y t) - (c * x t - c * y t) := by funext t; ring
    rw [h1]
    exact (hfx.sub hfy).sub ((hxi.const_mul c).sub (hyi.const_mul c))
  have hint2 : Integrable (fun t => d * (α * (s * x t - a * y t))) ν :=
    (((hxi.const_mul s).sub (hyi.const_mul a)).const_mul α).const_mul d
  have hmain := integral_mono hint1 hint2 hpt
  rw [hleft, hright] at hmain
  refine hmain.trans ?_
  rw [tanh_eq_div (b := b) (s := s) rfl, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hd0
  simp only [α]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by linarith)]
  nlinarith [mul_nonneg hs0.le (mul_nonneg (sub_nonneg.mpr hs.le) (sq_nonneg (a - 1))),
    mul_nonneg (mul_nonneg hs0.le (by linarith : (0:ℝ) ≤ s + 1)) (sq_nonneg (a - 1))]

private theorem tanh_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ Real.tanh b := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hb) (Real.cosh_pos b).le

private theorem tanh_natCast_mul_le {b : ℝ} (hb : 0 ≤ b) (m : ℕ) :
    Real.tanh (m * b) ≤ m * Real.tanh b := by
  have hadd {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
      Real.tanh (a + c) ≤ Real.tanh a + Real.tanh c := by
    have h1 := Real.cosh_pos a
    have h2 := Real.cosh_pos c
    have h3 := Real.sinh_nonneg_iff.mpr ha
    have h4 := Real.sinh_nonneg_iff.mpr hc
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      Real.sinh_add, Real.cosh_add, div_add_div _ _ h1.ne' h2.ne']
    refine div_le_div₀ ?_ ?_ (mul_pos h1 h2) ?_
    · positivity
    · exact (add_comm _ _).le.trans (by linarith)
    · nlinarith [mul_nonneg h3 h4]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact (hadd (mul_nonneg (Nat.cast_nonneg m) hb) hb).trans (by linarith)

/-- Two exponential densities whose logarithms differ by at most `2 b` have total-variation
distance at most `tanh b`; stated for the means of a function of oscillation at most `d`. -/
theorem abs_integral_tilted_sub_integral_tilted_le {u v f : X → ℝ}
    (hu : Integrable (fun t => Real.exp (u t)) ν) (hv : Integrable (fun t => Real.exp (v t)) ν)
    (hfu : Integrable (fun t => f t * Real.exp (u t)) ν)
    (hfv : Integrable (fun t => f t * Real.exp (v t)) ν)
    {b c d : ℝ} (hb : 0 ≤ b) (hc : ∀ t, c ≤ f t) (hd : ∀ t, f t ≤ c + d)
    (huv : ∀ t, |u t - v t| ≤ 2 * b) :
    |∫ t, f t ∂ν.tilted u - ∫ t, f t ∂ν.tilted v| ≤ Real.tanh b * d := by
  rcases hb.eq_or_lt with rfl | hb
  · have h : u = v := funext fun t => by
      have := huv t
      rw [mul_zero] at this
      linarith [abs_nonpos_iff.mp this]
    simp [h]
  · refine abs_le.mpr ⟨?_, integral_tilted_sub_le_aux hu hv hfu hfv hb hc hd huv⟩
    have h := integral_tilted_sub_le_aux hv hu hfv hfu hb hc hd
      (fun t => by rw [abs_sub_comm]; exact huv t)
    linarith

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The total-variation bound for the means of a function with values in a Banach space. -/
theorem norm_integral_tilted_sub_integral_tilted_le {u v : X → ℝ} {f : X → Y}
    (hu : Integrable (fun t => Real.exp (u t)) ν) (hv : Integrable (fun t => Real.exp (v t)) ν)
    (hfu : Integrable (fun t => Real.exp (u t) • f t) ν)
    (hfv : Integrable (fun t => Real.exp (v t) • f t) ν)
    {b d : ℝ} (hb : 0 ≤ b) (hd : ∀ s t, ‖f s - f t‖ ≤ d) (huv : ∀ t, |u t - v t| ≤ 2 * b) :
    ‖∫ t, f t ∂ν.tilted u - ∫ t, f t ∂ν.tilted v‖ ≤ Real.tanh b * d := by
  obtain ⟨t₀⟩ := ν.nonempty_of_neZero
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd t₀ t₀)
  refine NormedSpace.norm_le_dual_bound ℝ _ (mul_nonneg (tanh_nonneg hb) hd0) fun φ => ?_
  have hint {w : X → ℝ} (hw : Integrable (fun t => Real.exp (w t)) ν)
      (hfw : Integrable (fun t => Real.exp (w t) • f t) ν) :
      Integrable (fun t => φ (f t) * Real.exp (w t)) ν ∧
        φ (∫ t, f t ∂ν.tilted w) = ∫ t, φ (f t) ∂ν.tilted w := by
    refine ⟨(φ.integrable_comp hfw).congr (.of_forall fun t => ?_),
      (φ.integral_comp_comm ((integrable_tilted_iff hw f).mpr hfw)).symm⟩
    simp [mul_comm]
  have hosc (s t : X) : φ (f s) - φ (f t) ≤ ‖φ‖ * d := by
    rw [← map_sub]
    exact (le_abs_self _).trans ((φ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hd s t) (norm_nonneg _)))
  have hbdd : BddBelow (range fun t => φ (f t)) :=
    ⟨φ (f t₀) - ‖φ‖ * d, by rintro _ ⟨t, rfl⟩; linarith [hosc t₀ t]⟩
  have : Nonempty X := ⟨t₀⟩
  rw [map_sub, (hint hu hfu).2, (hint hv hfv).2, Real.norm_eq_abs, mul_assoc,
    mul_comm d]
  refine abs_integral_tilted_sub_integral_tilted_le (c := ⨅ t, φ (f t)) hu hv (hint hu hfu).1
    (hint hv hfv).1 hb (ciInf_le hbdd) (fun t => ?_) huv
  linarith [le_ciInf fun s => (by linarith [hosc t s] : φ (f t) - ‖φ‖ * d ≤ φ (f s))]

end Tilt

/-! ## Single-site averages and oscillations -/

section SingleSite

variable {ι X κ Y : Type*} [DecidableEq ι] [NormedAddCommGroup Y]

/-- `d i` bounds the change of `F` when only the coordinate `i` is changed. -/
def OscillationBound (F : (ι → X) → Y) (d : ι → ℝ) : Prop :=
  ∀ i x t, ‖F (Function.update x i t) - F x‖ ≤ d i

theorem OscillationBound.nonneg {F : (ι → X) → Y} {d : ι → ℝ} (h : OscillationBound F d)
    [Nonempty X] (i : ι) : 0 ≤ d i :=
  (norm_nonneg _).trans (h i (fun _ => Classical.arbitrary X) (Classical.arbitrary X))

/-- The oscillation of a local function between two configurations which agree off `V` is at
most the sum of its coordinate oscillations in `V`. -/
theorem OscillationBound.norm_sub_le_sum {F : (ι → X) → Y} {d : ι → ℝ}
    (h : OscillationBound F d) {S : Finset ι} (hS : DependsOn F S) {V : Set ι}
    [DecidablePred (· ∈ V)] {x y : ι → X} (hxy : ∀ i ∉ V, x i = y i) :
    ‖F x - F y‖ ≤ ∑ i ∈ S with i ∈ V, d i := by
  have key (T : Finset ι) : ‖F (T.piecewise x y) - F y‖ ≤ ∑ i ∈ T, d i := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih =>
      rw [Finset.piecewise_insert, Finset.sum_insert hi]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (F (T.piecewise x y)) _).trans
        (add_le_add (h i _ _) ih)
  have hx : F x = F ((S.filter (· ∈ V)).piecewise x y) := by
    refine hS fun i hi => ?_
    by_cases hV : i ∈ V
    · rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_filter.mpr ⟨hi, hV⟩)]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ (by simp [hV]), hxy i hV]
  rw [hx]
  exact key _

variable [MeasurableSpace X] [NormedSpace ℝ Y]

/-- The conditional mean of `F` over the coordinate `i`, when `H i` is the log-density of that
coordinate given all the others with respect to the reference law `ν`: the conditional law is
`ν` tilted by `exp (H i)`. -/
noncomputable def siteAverage (ν : Measure X) (H : ι → (ι → X) → ℝ) (i : ι)
    (F : (ι → X) → Y) (x : ι → X) : Y :=
  ∫ t, F (Function.update x i t) ∂ν.tilted fun t => H i (Function.update x i t)

theorem siteAverage_update_self (ν : Measure X) (H : ι → (ι → X) → ℝ) (i : ι)
    (F : (ι → X) → Y) (x : ι → X) (t : X) :
    siteAverage ν H i F (Function.update x i t) = siteAverage ν H i F x := by
  simp only [siteAverage, Function.update_idem]

/-- Factors not depending on the averaged coordinate may be taken out. -/
theorem siteAverage_mul_of_update_eq (ν : Measure X) (H : ι → (ι → X) → ℝ) (i : ι)
    (F : (ι → X) → ℝ) {G : (ι → X) → ℝ} (hG : ∀ x t, G (Function.update x i t) = G x)
    (x : ι → X) :
    siteAverage ν H i (fun y => F y * G y) x = siteAverage ν H i F x * G x := by
  simp only [siteAverage, integral_tilted_eq_div, hG]
  have h : (fun t => F (Function.update x i t) * G x * Real.exp (H i (Function.update x i t))) =
      fun t => G x * (F (Function.update x i t) * Real.exp (H i (Function.update x i t))) := by
    funext t; ring
  rw [h, integral_const_mul]
  ring

theorem dependsOn_siteAverage [Fintype κ] {ν : Measure X} {H : ι → (ι → X) → ℝ} {nb : ι → κ → ι}
    (hdep : ∀ i, DependsOn (H i) (insert i (Set.range (nb i)))) (i : ι)
    {F : (ι → X) → Y} {S : Finset ι} (hS : DependsOn F S) :
    DependsOn (siteAverage ν H i F) ((S ∪ Finset.univ.image (nb i)).erase i : Finset ι) := by
  intro x y hxy
  have hF (t : X) : F (Function.update x i t) = F (Function.update y i t) := by
    refine hS fun j hj => ?_
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact hxy j (by simp [hji, Finset.mem_coe.mp hj])
  have hH (t : X) : H i (Function.update x i t) = H i (Function.update y i t) := by
    refine hdep i fun j hj => ?_
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      obtain ⟨k, rfl⟩ := (Set.mem_insert_iff.mp hj).resolve_left hji
      exact hxy _ (by simp [hji])
  simp only [siteAverage, hF, hH]

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X]
  {ν : Measure X} [IsProbabilityMeasure ν]

omit [NormedSpace ℝ Y] in
private theorem integrable_of_continuous_compact {f : X → Y} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [MeasurableSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X] in
theorem continuous_update_right (x : ι → X) (i : ι) : Continuous (Function.update x i) :=
  continuous_const.update i continuous_id

omit [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X]
  [IsProbabilityMeasure ν] in
private theorem siteAverage_eq_smul (H : ι → (ι → X) → ℝ) (i : ι) (F : (ι → X) → Y)
    (x : ι → X) :
    siteAverage ν H i F x = (∫ t, Real.exp (H i (Function.update x i t)) ∂ν)⁻¹ •
      ∫ t, Real.exp (H i (Function.update x i t)) • F (Function.update x i t) ∂ν := by
  rw [siteAverage, integral_tilted, ← integral_smul]
  simp only [smul_smul, div_eq_inv_mul]

theorem continuous_siteAverage [Countable ι] {H : ι → (ι → X) → ℝ} {i : ι}
    (hH : Continuous (H i)) {F : (ι → X) → Y} (hF : Continuous F) :
    Continuous (siteAverage ν H i F) := by
  have hup : Continuous (fun p : (ι → X) × X => Function.update p.1 i p.2) :=
    continuous_fst.update i continuous_snd
  have hexp : Continuous (fun x => Real.exp (H i x)) := Real.continuous_exp.comp hH
  have h1 := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun (x : ι → X) (t : X) => Real.exp (H i (Function.update x i t)))
    (hexp.comp hup) isCompact_univ
  have h2 := continuous_parametric_integral_of_continuous (μ := ν)
    (f := fun (x : ι → X) (t : X) => Real.exp (H i (Function.update x i t)) •
      F (Function.update x i t)) ((hexp.smul hF).comp hup) isCompact_univ
  simp only [Measure.restrict_univ] at h1 h2
  rw [show siteAverage ν H i F = _ from funext (siteAverage_eq_smul H i F)]
  refine (h1.inv₀ fun x => ?_).smul h2
  exact (integral_exp_pos (integrable_of_continuous_compact
    (Real.continuous_exp.comp (hH.comp (continuous_update_right x i))))).ne'

/-- A linear functional which does not depend on the averaged coordinate commutes with the
single-site average. -/
theorem siteAverage_clm_apply [CompleteSpace Y] {H : ι → (ι → X) → ℝ} {i : ι}
    (hH : Continuous (H i)) {F : (ι → X) → Y} (hF : Continuous F) {Λ : (ι → X) → Y →L[ℝ] ℝ}
    (hΛ : ∀ x t, Λ (Function.update x i t) = Λ x) (x : ι → X) :
    siteAverage ν H i (fun y => Λ y (F y)) x = Λ x (siteAverage ν H i F x) := by
  simp only [siteAverage, hΛ]
  have hexp : Continuous fun t => Real.exp (H i (Function.update x i t)) :=
    Real.continuous_exp.comp (hH.comp (continuous_update_right x i))
  exact (Λ x).integral_comp_comm ((integrable_tilted_iff (integrable_of_continuous_compact hexp)
    _).mpr (integrable_of_continuous_compact
      (hexp.smul (hF.comp (continuous_update_right x i)))))

/-- The single-site average commutes with a transformation `θ` of configurations which rotates
the averaged coordinate, preserves its log-density, and acts linearly on `F`. -/
theorem siteAverage_equivariant [CompleteSpace Y] [Group X] [IsTopologicalGroup X]
    [ν.IsMulLeftInvariant] {H : ι → (ι → X) → ℝ} {i : ι} (hH : Continuous (H i))
    {F : (ι → X) → Y} (hF : Continuous F) {θ : (ι → X) → ι → X} {c : X}
    (hθ : ∀ x t, θ (Function.update x i t) = Function.update (θ x) i (c * t))
    (hHθ : ∀ x, H i (θ x) = H i x) {A : Y →L[ℝ] Y} (hA : ∀ x, F (θ x) = A (F x))
    (x : ι → X) : siteAverage ν H i F (θ x) = A (siteAverage ν H i F x) := by
  have hexp : Continuous fun t => Real.exp (H i (Function.update x i t)) :=
    Real.continuous_exp.comp (hH.comp (continuous_update_right x i))
  rw [siteAverage_eq_smul, siteAverage_eq_smul,
    ← integral_mul_left_eq_self (fun t => Real.exp (H i (Function.update (θ x) i t))) c,
    ← integral_mul_left_eq_self (fun t => Real.exp (H i (Function.update (θ x) i t)) •
      F (Function.update (θ x) i t)) c]
  have hint : Integrable (fun t => Real.exp (H i (Function.update x i t)) •
      F (Function.update x i t)) ν :=
    integrable_of_continuous_compact (hexp.smul (hF.comp (continuous_update_right x i)))
  simp only [← hθ, hHθ, hA, map_smul, ← A.integral_comp_comm hint]

/-- Suppose that the coordinates lie in a compact group and that `μ`, divided by `exp (H i)`, is
invariant under left multiplication of the coordinate `i`. Then `μ` satisfies the single-site
equation at `i` for every continuous function. -/
theorem integral_siteAverage_of_rotate [Countable ι] [Group X] [IsTopologicalGroup X]
    [ν.IsMulRightInvariant] {H : ι → (ι → X) → ℝ} {i : ι} (hH : Continuous (H i))
    {μ : Measure (ι → X)} [IsFiniteMeasure μ]
    (hrot : ∀ (r : X) (Φ : (ι → X) → ℝ), Continuous Φ →
      ∫ x, Real.exp (-H i x) * Φ (Function.update x i (r * x i)) ∂μ =
        ∫ x, Real.exp (-H i x) * Φ x ∂μ)
    {F : (ι → X) → ℝ} (hF : Continuous F) :
    ∫ x, siteAverage ν H i F x ∂μ = ∫ x, F x ∂μ := by
  have hneg : Continuous fun x => Real.exp (-H i x) := Real.continuous_exp.comp hH.neg
  have hexp : Continuous fun x => Real.exp (H i x) := Real.continuous_exp.comp hH
  have havg {Φ : (ι → X) → ℝ} (hΦ : Continuous Φ) :
      ∫ x, Real.exp (-H i x) * ∫ t, Φ (Function.update x i t) ∂ν ∂μ =
        ∫ x, Real.exp (-H i x) * Φ x ∂μ := by
    have hc : Continuous (Function.uncurry fun (x : ι → X) (r : X) =>
        Real.exp (-H i x) * Φ (Function.update x i (r * x i))) :=
      (hneg.comp continuous_fst).mul (hΦ.comp (continuous_fst.update i
        (continuous_snd.mul ((continuous_apply i).comp continuous_fst))))
    calc
      _ = ∫ x, ∫ r, Real.exp (-H i x) * Φ (Function.update x i (r * x i)) ∂ν ∂μ := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        dsimp only
        rw [integral_const_mul,
          integral_mul_right_eq_self (fun t => Φ (Function.update x i t)) (x i)]
      _ = ∫ r, ∫ x, Real.exp (-H i x) * Φ (Function.update x i (r * x i)) ∂μ ∂ν :=
        integral_integral_swap_of_hasCompactSupport hc (HasCompactSupport.of_compactSpace _)
      _ = _ := by simp only [hrot _ Φ hΦ, integral_const, probReal_univ, one_smul]
  have hZ (x : ι → X) : 0 < ∫ t, Real.exp (H i (Function.update x i t)) ∂ν :=
    integral_exp_pos (integrable_of_continuous_compact
      (hexp.comp (continuous_update_right x i)))
  have hF' := havg (hF.mul hexp)
  have hS' := havg ((continuous_siteAverage (ν := ν) hH hF).mul hexp)
  simp only [Pi.mul_apply, siteAverage_update_self, integral_const_mul] at hF' hS'
  have hcancel (G : (ι → X) → ℝ) (x : ι → X) :
      Real.exp (-H i x) * (G x * Real.exp (H i x)) = G x := by
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  simp only [hcancel] at hF' hS'
  rw [← hF', ← hS']
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [siteAverage, integral_tilted_eq_div]
  rw [div_mul_cancel₀ _ (hZ x).ne']

/-- One single-site average removes the oscillation at `i` and passes at most the fraction
`tanh b` of it to each neighbour, counted with multiplicity. -/
theorem OscillationBound.siteAverage [CompleteSpace Y] [Fintype κ] {H : ι → (ι → X) → ℝ}
    {nb : ι → κ → ι} (hH : ∀ i, Continuous (H i)) {b : ℝ} (hb : 0 ≤ b)
    (hdiff : ∀ i j x t, j ≠ i → |H i (Function.update x j t) - H i x| ≤
      2 * (((Finset.univ.filter fun k => nb i k = j).card : ℝ) * b))
    {F : (ι → X) → Y} (hF : Continuous F) {d : ι → ℝ} (hd : OscillationBound F d) (i : ι) :
    OscillationBound (siteAverage ν H i F)
      (Function.update (fun j => d j + (Finset.univ.filter fun k => nb i k = j).card *
        Real.tanh b * d i) i 0) := by
  intro j x t
  by_cases hji : j = i
  · subst hji
    rw [siteAverage_update_self, sub_self, norm_zero, Function.update_self]
  rw [Function.update_of_ne hji]
  set y := Function.update x j t
  have hcomm (s : X) : Function.update y i s = Function.update (Function.update x i s) j t :=
    Function.update_comm hji _ _ _
  have hcF (z : ι → X) : Continuous (fun s => F (Function.update z i s)) :=
    hF.comp (continuous_update_right z i)
  have hcH (z : ι → X) : Continuous (fun s => Real.exp (H i (Function.update z i s))) :=
    Real.continuous_exp.comp ((hH i).comp (continuous_update_right z i))
  have hd0 : 0 ≤ d i := (norm_nonneg _).trans (hd i x t)
  have hint (z : ι → X) : Integrable (fun s => F (Function.update z i s))
      (ν.tilted fun s => H i (Function.update y i s)) :=
    (integrable_tilted_iff (integrable_of_continuous_compact (hcH y)) _).mpr
      (integrable_of_continuous_compact ((hcH y).smul (hcF z)))
  have h1 : ‖∫ s, F (Function.update y i s) ∂ν.tilted (fun s => H i (Function.update y i s)) -
      ∫ s, F (Function.update x i s) ∂ν.tilted (fun s => H i (Function.update y i s))‖ ≤
      d j := by
    have := isProbabilityMeasure_tilted (integrable_of_continuous_compact (ν := ν) (hcH y))
    rw [← integral_sub (hint y) (hint x)]
    refine (norm_integral_le_of_norm_le_const (C := d j) (.of_forall fun s => ?_)).trans
      (by simp)
    rw [hcomm]
    exact hd j _ t
  have h2 : ‖∫ s, F (Function.update x i s) ∂ν.tilted (fun s => H i (Function.update y i s)) -
      ∫ s, F (Function.update x i s) ∂ν.tilted (fun s => H i (Function.update x i s))‖ ≤
      Real.tanh ((Finset.univ.filter fun k => nb i k = j).card * b) * d i := by
    refine norm_integral_tilted_sub_integral_tilted_le
      (integrable_of_continuous_compact (hcH y)) (integrable_of_continuous_compact (hcH x))
      (integrable_of_continuous_compact ((hcH y).smul (hcF x)))
      (integrable_of_continuous_compact ((hcH x).smul (hcF x)))
      (mul_nonneg (Nat.cast_nonneg _) hb) (fun s s' => ?_) fun s => ?_
    · have := hd i (Function.update x i s') s
      rwa [Function.update_idem] at this
    · rw [hcomm]
      exact hdiff i j _ t hji
  calc
    ‖GaugeTheory.siteAverage ν H i F y - GaugeTheory.siteAverage ν H i F x‖ ≤ _ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ d j + Real.tanh ((Finset.univ.filter fun k => nb i k = j).card * b) * d i :=
      add_le_add h1 h2
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_right (tanh_natCast_mul_le hb
        (Finset.univ.filter fun k => nb i k = j).card) hd0
      linarith

end SingleSite

/-! ## The comparison theorem -/

section Comparison

variable {ι X κ : Type*} [DecidableEq ι] [Countable ι] [Fintype κ]
  [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [BorelSpace X] [Nonempty X] {ν : Measure X} [IsProbabilityMeasure ν]

/-- A functional between the infimum and the supremum of every continuous function. -/
def IsMeanFunctional (E : ((ι → X) → ℝ) → ℝ) : Prop :=
  ∀ F, Continuous F → ∀ a c, (∀ x, a ≤ F x) → (∀ x, F x ≤ c) → a ≤ E F ∧ E F ≤ c

/-- The single-site equation at `i`, tested on continuous local functions. -/
def SingleSiteEquation (ν : Measure X) (H : ι → (ι → X) → ℝ) (E : ((ι → X) → ℝ) → ℝ)
    (i : ι) : Prop :=
  ∀ F, Continuous F → (∃ S : Finset ι, DependsOn F S) → E (siteAverage ν H i F) = E F

/-- The log-densities `H` have range `nb`, and changing one neighbour of `i` changes `H i` by
at most `2 b`, counted with the multiplicity of that neighbour. -/
structure FiniteRangeInteraction (H : ι → (ι → X) → ℝ) (nb : ι → κ → ι) (b : ℝ) : Prop where
  continuous : ∀ i, Continuous (H i)
  nonneg : 0 ≤ b
  dependsOn : ∀ i, DependsOn (H i) (insert i (Set.range (nb i)))
  abs_update_sub_le : ∀ i j x t, j ≠ i → |H i (Function.update x j t) - H i x| ≤
    2 * (((Finset.univ.filter fun k => nb i k = j).card : ℝ) * b)

variable {H : ι → (ι → X) → ℝ} {nb : ι → κ → ι} {b : ℝ}

omit [Countable ι] [MeasurableSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [BorelSpace X] [Nonempty X] in
/-- Dobrushin's constant `|κ| tanh b` is nonnegative. -/
theorem FiniteRangeInteraction.rate_nonneg (hH : FiniteRangeInteraction H nb b) :
    0 ≤ Fintype.card κ * Real.tanh b :=
  mul_nonneg (Nat.cast_nonneg _) (tanh_nonneg hH.nonneg)

/-! ### Repeated single-site averages -/

section Resampling

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `G` arises from `F` by finitely many single-site averages at sites of `s`. -/
inductive Resampling (ν : Measure X) (H : ι → (ι → X) → ℝ) (s : Set ι) (F : (ι → X) → Y) :
    ((ι → X) → Y) → Prop
  | refl : Resampling ν H s F F
  | average {G : (ι → X) → Y} {i : ι} (hG : Resampling ν H s F G) (hi : i ∈ s) :
      Resampling ν H s F (siteAverage ν H i G)

namespace Resampling

variable {s : Set ι} {F G : (ι → X) → Y}

omit [Countable ι] [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [BorelSpace X] [Nonempty X] [IsProbabilityMeasure ν] in
theorem trans {K : (ι → X) → Y} (h : Resampling ν H s F G) (h' : Resampling ν H s G K) :
    Resampling ν H s F K := by
  induction h' with
  | refl => exact h
  | average _ hi ih => exact ih.average hi

omit [Nonempty X] in
theorem continuous (hH : FiniteRangeInteraction H nb b) (h : Resampling ν H s F G)
    (hF : Continuous F) : Continuous G := by
  induction h with
  | refl => exact hF
  | average _ _ ih => exact continuous_siteAverage (hH.continuous _) ih

omit [Countable ι] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X]
  [Nonempty X] [IsProbabilityMeasure ν] in
theorem exists_dependsOn (hH : FiniteRangeInteraction H nb b) (h : Resampling ν H s F G)
    (hF : ∃ S : Finset ι, DependsOn F S) : ∃ S : Finset ι, DependsOn G S := by
  induction h with
  | refl => exact hF
  | average _ _ ih =>
    obtain ⟨S, hS⟩ := ih
    exact ⟨_, dependsOn_siteAverage hH.dependsOn _ hS⟩

omit [Countable ι] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X]
  [Nonempty X] [IsProbabilityMeasure ν] in
/-- Averaging away from `j` and its neighbours creates no dependence on `j`. -/
theorem update_eq (hH : FiniteRangeInteraction H nb b) (h : Resampling ν H s F G) {j : ι}
    (hj : ∀ i ∈ s, j ≠ i ∧ ∀ k, nb i k ≠ j) (hF : ∀ x t, F (Function.update x j t) = F x) :
    ∀ x t, G (Function.update x j t) = G x := by
  induction h with
  | refl => exact hF
  | @average G i _ hi ih =>
    intro x t
    have hHi (r : X) : H i (Function.update (Function.update x i r) j t) =
        H i (Function.update x i r) := by
      refine hH.dependsOn i fun l hl => Function.update_of_ne ?_ _ _
      rcases Set.mem_insert_iff.mp hl with rfl | ⟨k, rfl⟩
      exacts [(hj l hi).1.symm, (hj i hi).2 k]
    simp only [siteAverage, hHi, Function.update_comm (hj i hi).1, ih]

omit [Countable ι] [Nonempty X] in
theorem equivariant [CompleteSpace Y] [Countable ι] [Group X] [IsTopologicalGroup X]
    [ν.IsMulLeftInvariant] (hH : FiniteRangeInteraction H nb b) (h : Resampling ν H s F G)
    (hF : Continuous F) {θ : (ι → X) → ι → X} {c : X}
    (hθ : ∀ i ∈ s, ∀ x t, θ (Function.update x i t) = Function.update (θ x) i (c * t))
    (hHθ : ∀ i ∈ s, ∀ x, H i (θ x) = H i x) {A : Y →L[ℝ] Y} (hA : ∀ x, F (θ x) = A (F x)) :
    ∀ x, G (θ x) = A (G x) := by
  induction h with
  | refl => exact hA
  | average hG hi ih =>
    exact siteAverage_equivariant (hH.continuous _) (hG.continuous hH hF) (hθ _ hi) (hHθ _ hi) ih

omit [Nonempty X] in
/-- A functional satisfying the single-site equations on `s` does not change. -/
theorem apply_eq (hH : FiniteRangeInteraction H nb b) {F G : (ι → X) → ℝ}
    (h : Resampling ν H s F G) {E : ((ι → X) → ℝ) → ℝ} (hE : ∀ i ∈ s, SingleSiteEquation ν H E i)
    (hF : Continuous F) (hS : ∃ S : Finset ι, DependsOn F S) : E G = E F := by
  induction h with
  | refl => rfl
  | average hG hi ih =>
    rw [hE _ hi _ (hG.continuous hH hF) (hG.exists_dependsOn hH hS), ih]

end Resampling

omit [Nonempty X] in
private theorem resampling_step [CompleteSpace Y] (hH : FiniteRangeInteraction H nb b)
    {V : Set ι} [DecidablePred (· ∈ V)] {m : ℕ}
    (hm : ∀ i ∈ V, (Finset.univ.filter fun k => nb i k ∈ V).card ≤ m)
    (hq : m * Real.tanh b ≤ 1) {D : ι → ℕ}
    (hD : ∀ i ∈ V, ∀ k, nb i k ∈ V → D i ≤ D (nb i k) + 1) (n : ℕ)
    (hn : ∀ F : (ι → X) → Y, Continuous F → ∀ S : Finset ι, DependsOn F S → ∀ d,
      OscillationBound F d → ∃ G, Resampling ν H {i | i ∈ V ∧ 1 ≤ D i} F G ∧
        ∃ (S' : Finset ι) (d' : ι → ℝ), DependsOn G S' ∧ OscillationBound G d' ∧
          ∑ i ∈ S' with i ∈ V, d' i ≤ ∑ i ∈ S with i ∈ V, (m * Real.tanh b) ^ min n (D i) * d i)
    (T : Finset ι) :
    ∀ F : (ι → X) → Y, Continuous F → ∀ S : Finset ι, DependsOn F S → ∀ d,
      OscillationBound F d → ∃ G, Resampling ν H {i | i ∈ V ∧ 1 ≤ D i} F G ∧
        ∃ (S' : Finset ι) (d' : ι → ℝ), DependsOn G S' ∧ OscillationBound G d' ∧
          ∑ i ∈ S' with i ∈ V, d' i ≤ ∑ i ∈ S with i ∈ V, (m * Real.tanh b) ^
            (if i ∈ T then min (n + 1) (D i) else min n (D i)) * d i := by
  set q := m * Real.tanh b with hqdef
  have htanh : 0 ≤ Real.tanh b := tanh_nonneg hH.nonneg
  have hq0 : 0 ≤ q := mul_nonneg (Nat.cast_nonneg _) htanh
  induction T using Finset.induction_on with
  | empty => simpa using hn
  | insert i T hiT ih =>
    intro F hF S hS d hd
    set a : ι → ℝ := fun j => q ^ (if j ∈ T then min (n + 1) (D j) else min n (D j)) with ha
    have ha0 (j : ι) : 0 ≤ a j := pow_nonneg hq0 _
    have hne {j : ι} (hj : j ≠ i) :
        q ^ (if j ∈ insert i T then min (n + 1) (D j) else min n (D j)) = a j := by
      simp only [ha, Finset.mem_insert, hj, false_or]
    by_cases hcase : i ∈ S ∧ i ∈ V ∧ n + 1 ≤ D i
    swap
    · obtain ⟨G, hG, S', d', hS', hd', hle⟩ := ih F hF S hS d hd
      refine ⟨G, hG, S', d', hS', hd', hle.trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))⟩
      obtain ⟨hjS, hjV⟩ := Finset.mem_filter.mp hj
      by_cases hji : j = i
      · subst hji
        have hDj : D j ≤ n := by
          by_contra h
          exact hcase ⟨hjS, hjV, by omega⟩
        simp [hiT, hDj, Nat.le_succ_of_le hDj]
      · rw [hne hji]
    obtain ⟨hiS, hiV, hDi⟩ := hcase
    have hdi : 0 ≤ d i := by
      obtain ⟨t⟩ := ν.nonempty_of_neZero
      exact (norm_nonneg _).trans (hd i (fun _ => t) t)
    -- oscillations outside the support may be taken to vanish
    let d₀ : ι → ℝ := fun j => if j ∈ S then d j else 0
    have hd₀ : OscillationBound F d₀ := by
      intro j x t
      by_cases hj : j ∈ S
      · simpa only [d₀, hj, ite_true] using hd j x t
      · have hxt : F (Function.update x j t) = F x := by
          refine hS fun l hl => Function.update_of_ne ?_ _ _
          rintro rfl
          exact hj hl
        simp [d₀, hj, hxt]
    let c : ι → ℝ := fun j => ((Finset.univ.filter fun k => nb i k = j).card : ℝ)
    obtain ⟨G, hG, S', d', hS', hd', hle⟩ := ih _
      (continuous_siteAverage (hH.continuous i) hF) _ (dependsOn_siteAverage hH.dependsOn i hS) _
      (hd₀.siteAverage (ν := ν) hH.continuous hH.nonneg hH.abs_update_sub_le hF i)
    refine ⟨G, (Resampling.average .refl (show i ∈ {i | i ∈ V ∧ 1 ≤ D i} from
      ⟨hiV, by omega⟩)).trans hG, S', d', hS', hd',
      hle.trans ?_⟩
    set S₁ := ((S ∪ Finset.univ.image (nb i)).erase i).filter (· ∈ V) with hS₁
    set S₀ := S.filter (· ∈ V) with hS₀
    have hiS₀ : i ∈ S₀ := Finset.mem_filter.mpr ⟨hiS, hiV⟩
    have hsplit : ∑ j ∈ S₁, a j * Function.update
          (fun j => d₀ j + (Finset.univ.filter fun k => nb i k = j).card *
            Real.tanh b * d₀ i) i 0 j =
        ∑ j ∈ S₁, a j * d₀ j + Real.tanh b * d i * ∑ j ∈ S₁, a j * c j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1)]
      simp only [d₀, hiS, ite_true, c]
      ring
    have hold : ∑ j ∈ S₁, a j * d₀ j = ∑ j ∈ S₀.erase i, a j * d j := by
      symm
      calc
        _ = ∑ j ∈ S₀.erase i, a j * d₀ j := Finset.sum_congr rfl fun j hj => by
          simp only [d₀, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).1, ite_true]
        _ = _ := by
          refine Finset.sum_subset (fun j hj => ?_) fun j hj hjS => ?_
          · simp only [hS₀, hS₁, Finset.mem_erase, Finset.mem_filter, Finset.mem_union] at hj ⊢
            exact ⟨⟨hj.1, .inl hj.2.1⟩, hj.2.2⟩
          · simp only [hS₀, hS₁, Finset.mem_erase, Finset.mem_filter] at hj hjS
            have : j ∉ S := fun h => hjS ⟨hj.1.1, h, hj.2⟩
            simp [d₀, this]
    have hnew : ∑ j ∈ S₁, a j * c j ≤ m * q ^ n := by
      calc
        ∑ j ∈ S₁, a j * c j = ∑ j ∈ S₁, ∑ k : κ, if nb i k = j then a j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [c, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp
        _ = ∑ k : κ, ∑ j ∈ S₁, if nb i k = j then a j else 0 := Finset.sum_comm
        _ ≤ ∑ k : κ, if nb i k ∈ V then q ^ n else 0 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Finset.sum_ite_eq]
          by_cases hk : nb i k ∈ V
          · have hDk : n ≤ D (nb i k) := by have := hD i hiV k hk; omega
            rw [ite_eq_left hk]
            split_ifs with h
            · refine pow_le_pow_of_le_one hq0 hq ?_
              split_ifs <;> omega
            · exact pow_nonneg hq0 n
          · simp [hS₁, hk]
        _ = (Finset.univ.filter fun k => nb i k ∈ V).card * q ^ n := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm i hiV)) (pow_nonneg hq0 n)
    change ∑ j ∈ S₁, a j * _ ≤ _
    rw [hsplit, hold, ← Finset.add_sum_erase S₀ _ hiS₀, add_comm]
    refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
    · rw [ite_eq_left (Finset.mem_insert_self i T), min_eq_left hDi, pow_succ]
      calc
        _ ≤ Real.tanh b * d i * (m * q ^ n) :=
          mul_le_mul_of_nonneg_left hnew (mul_nonneg htanh hdi)
        _ = _ := by rw [hqdef]; ring
    · rw [hne (Finset.ne_of_mem_erase hj)]

omit [Nonempty X] in
/-- **Contraction of oscillations inside a set of sites.** Let every site of `V` have at most
`m` neighbours in `V`, counted with multiplicity, and put `q = m tanh b ≤ 1`. Let `D` be an
integer gauge that drops by at most one from a site of `V` to its neighbours in `V`. Averaging a
continuous local function `F` finitely often over sites of `V` with `D i ≥ 1` gives a local
function whose oscillations in the directions of `V` sum to at most `∑ i ∈ V, q ^ D i * osc_i F`.
The coordinates outside `V` are parameters, and no bound on their number is needed. -/
theorem FiniteRangeInteraction.exists_resampling [CompleteSpace Y]
    (hH : FiniteRangeInteraction H nb b) {V : Set ι} [DecidablePred (· ∈ V)] {m : ℕ}
    (hm : ∀ i ∈ V, (Finset.univ.filter fun k => nb i k ∈ V).card ≤ m)
    (hq : m * Real.tanh b ≤ 1) {D : ι → ℕ}
    (hD : ∀ i ∈ V, ∀ k, nb i k ∈ V → D i ≤ D (nb i k) + 1)
    {F : (ι → X) → Y} (hF : Continuous F) {S : Finset ι} (hS : DependsOn F S)
    {d : ι → ℝ} (hd : OscillationBound F d) :
    ∃ G, Resampling ν H {i | i ∈ V ∧ 1 ≤ D i} F G ∧
      ∃ (S' : Finset ι) (d' : ι → ℝ), DependsOn G S' ∧ OscillationBound G d' ∧
        ∑ i ∈ S' with i ∈ V, d' i ≤ ∑ i ∈ S with i ∈ V, (m * Real.tanh b) ^ D i * d i := by
  have key (n : ℕ) : ∀ F : (ι → X) → Y, Continuous F → ∀ S : Finset ι, DependsOn F S → ∀ d,
      OscillationBound F d → ∃ G, Resampling ν H {i | i ∈ V ∧ 1 ≤ D i} F G ∧
        ∃ (S' : Finset ι) (d' : ι → ℝ), DependsOn G S' ∧ OscillationBound G d' ∧
          ∑ i ∈ S' with i ∈ V, d' i ≤
            ∑ i ∈ S with i ∈ V, (m * Real.tanh b) ^ min n (D i) * d i := by
    induction n with
    | zero => exact fun F _ S hS d hd => ⟨F, .refl, S, d, hS, hd, by simp⟩
    | succ n ih =>
      intro F hF S hS d hd
      obtain ⟨G, hG, S', d', hS', hd', hle⟩ := resampling_step hH hm hq hD n ih S F hF S hS d hd
      refine ⟨G, hG, S', d', hS', hd', hle.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))⟩
      rw [ite_eq_left (Finset.mem_filter.mp hi).1]
  obtain ⟨G, hG, S', d', hS', hd', hle⟩ := key (S.sup D) F hF S hS d hd
  refine ⟨G, hG, S', d', hS', hd', hle.trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))⟩
  rw [min_eq_right (Finset.le_sup (Finset.mem_filter.mp hi).1)]

end Resampling

/-- **Dobrushin comparison.** Suppose that changing one of the `|κ|` neighbours of a site
changes its log-density by at most `2 b`, and put `q = |κ| tanh b ≤ 1`. Let `D` be an integer
gauge that drops by at most one from a site to its neighbours. Two mean functionals which
satisfy the single-site equations at all sites with `D i ≥ 1` differ on a continuous local
function `F` by at most `∑ i, q ^ D i * osc_i F`. -/
theorem dobrushin_comparison (hH : FiniteRangeInteraction H nb b)
    (hq : Fintype.card κ * Real.tanh b ≤ 1) {E E' : ((ι → X) → ℝ) → ℝ}
    (hE : IsMeanFunctional E) (hE' : IsMeanFunctional E')
    {D : ι → ℕ} (hD : ∀ i k, D i ≤ D (nb i k) + 1)
    (hinv : ∀ i, 1 ≤ D i → SingleSiteEquation ν H E i)
    (hinv' : ∀ i, 1 ≤ D i → SingleSiteEquation ν H E' i)
    {F : (ι → X) → ℝ} (hF : Continuous F) {S : Finset ι} (hS : DependsOn F S)
    {d : ι → ℝ} (hd : OscillationBound F d) :
    |E F - E' F| ≤ ∑ i ∈ S, (Fintype.card κ * Real.tanh b) ^ D i * d i := by
  obtain ⟨G, hG, S', d', hS', hd', hle⟩ := hH.exists_resampling (ν := ν) (V := Set.univ)
    (fun _ _ => by simp) hq (fun i _ k _ => hD i k) hF hS hd
  simp only [mem_univ, Finset.filter_true] at hle
  have hGc := hG.continuous hH hF
  rw [← hG.apply_eq hH (fun i hi => hinv i hi.2) hF ⟨S, hS⟩,
    ← hG.apply_eq hH (fun i hi => hinv' i hi.2) hF ⟨S, hS⟩]
  refine le_trans ?_ hle
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hGc.continuousOn
  have hlow (x : ι → X) : G x₀ ≤ G x := hx₀ (mem_univ x)
  have hup (x : ι → X) : G x ≤ G x₀ + ∑ i ∈ S', d' i := by
    have h := hd'.norm_sub_le_sum hS' (V := Set.univ) (x := x) (y := x₀) (by simp)
    simp only [mem_univ, Finset.filter_true] at h
    linarith [(abs_le.mp h).2]
  have h1 := hE G hGc _ _ hlow hup
  have h2 := hE' G hGc _ _ hlow hup
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-! ## Gibbs laws: uniqueness and decay of covariances -/

/-- A law on configurations satisfying every single-site (DLR) equation. -/
def IsSingleSiteGibbs (ν : Measure X) (H : ι → (ι → X) → ℝ) (μ : Measure (ι → X)) : Prop :=
  ∀ i, SingleSiteEquation ν H (fun F => ∫ x, F x ∂μ) i

omit [Nonempty X] in
/-- Under a Gibbs law, a vector-valued function may be resampled inside every linear functional
which does not depend on the averaged sites. -/
theorem IsSingleSiteGibbs.integral_resampling {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] (hH : FiniteRangeInteraction H nb b)
    {μ : Measure (ι → X)} (hμ : IsSingleSiteGibbs ν H μ) {s : Set ι} {F G : (ι → X) → Y}
    (h : Resampling ν H s F G) (hF : Continuous F) (hS : ∃ S : Finset ι, DependsOn F S)
    {Λ : (ι → X) → Y →L[ℝ] ℝ} (hΛ : ∀ K : (ι → X) → Y, Continuous K → Continuous fun x => Λ x (K x))
    (hT : ∃ T : Finset ι, DependsOn Λ T) (hs : ∀ i ∈ s, ∀ x t, Λ (Function.update x i t) = Λ x) :
    ∫ x, Λ x (G x) ∂μ = ∫ x, Λ x (F x) ∂μ := by
  induction h with
  | refl => rfl
  | @average G i hG hi ih =>
    obtain ⟨T, hT⟩ := hT
    obtain ⟨S, hS⟩ := hG.exists_dependsOn hH hS
    have hGc := hG.continuous hH hF
    have h := hμ i (fun x => Λ x (G x)) (hΛ G hGc) ⟨S ∪ T, fun x y hxy => ?_⟩
    · simp only [siteAverage_clm_apply (hH.continuous i) hGc (hs i hi)] at h
      exact h.trans ih
    · dsimp only
      rw [hS fun j hj => hxy j (by simp [Finset.mem_coe.mp hj]),
        hT fun j hj => hxy j (by simp [Finset.mem_coe.mp hj])]

omit [DecidableEq ι] [Countable ι] [Nonempty X] in
private theorem isMeanFunctional_integral_mul (μ : Measure (ι → X)) [Countable ι]
    [IsProbabilityMeasure μ] {G : (ι → X) → ℝ} (hG : Continuous G) (h0 : ∀ x, 0 ≤ G x)
    (h1 : ∫ x, G x ∂μ = 1) : IsMeanFunctional fun F => ∫ x, F x * G x ∂μ := by
  intro F hF a c ha hc
  have hi {Φ : (ι → X) → ℝ} (hΦ : Continuous Φ) : Integrable Φ μ :=
    hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  constructor
  · have h : ∫ x, a * G x ∂μ ≤ ∫ x, F x * G x ∂μ :=
      integral_mono (hi (continuous_const.mul hG)) (hi (hF.mul hG))
        (fun x => mul_le_mul_of_nonneg_right (ha x) (h0 x))
    simpa only [integral_const_mul, h1, mul_one] using h
  · have h : ∫ x, F x * G x ∂μ ≤ ∫ x, c * G x ∂μ :=
      integral_mono (hi (hF.mul hG)) (hi (continuous_const.mul hG))
        (fun x => mul_le_mul_of_nonneg_right (hc x) (h0 x))
    simpa only [integral_const_mul, h1, mul_one] using h

omit [DecidableEq ι] [Nonempty X] in
private theorem isMeanFunctional_integral (μ : Measure (ι → X)) [IsProbabilityMeasure μ] :
    IsMeanFunctional fun F => ∫ x, F x ∂μ := by
  simpa only [mul_one] using
    isMeanFunctional_integral_mul μ (G := fun _ => 1) continuous_const (fun _ => zero_le_one)
      (by simp)

/-- **Dobrushin uniqueness.** If `|κ| tanh b < 1`, there is at most one Gibbs law. -/
theorem IsSingleSiteGibbs.unique (hH : FiniteRangeInteraction H nb b)
    (hq : Fintype.card κ * Real.tanh b < 1) {μ μ' : Measure (ι → X)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (hμ : IsSingleSiteGibbs ν H μ) (hμ' : IsSingleSiteGibbs ν H μ') :
    μ = μ' := by
  have hq0 : 0 ≤ Fintype.card κ * Real.tanh b := hH.rate_nonneg
  have hloc {F : (ι → X) → ℝ} (hF : Continuous F) {S : Finset ι} (hS : DependsOn F S) :
      ∫ x, F x ∂μ = ∫ x, F x ∂μ' := by
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hF.continuousOn
    obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hF.continuousOn
    have hd : OscillationBound F fun _ => F x₁ - F x₀ := by
      intro i x t
      have h1 : F x₀ ≤ F x := hx₀ (mem_univ _)
      have h2 : F x ≤ F x₁ := hx₁ (mem_univ _)
      have h3 : F x₀ ≤ F (Function.update x i t) := hx₀ (mem_univ _)
      have h4 : F (Function.update x i t) ≤ F x₁ := hx₁ (mem_univ _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hbound (n : ℕ) := dobrushin_comparison hH hq.le (isMeanFunctional_integral μ)
      (isMeanFunctional_integral μ') (D := fun _ => n) (fun _ _ => Nat.le_succ n)
      (fun i _ => hμ i) (fun i _ => hμ' i) hF hS hd
    have hlim : Filter.Tendsto (fun n : ℕ => ∑ _i ∈ S,
        (Fintype.card κ * Real.tanh b) ^ n * (F x₁ - F x₀)) Filter.atTop (nhds 0) := by
      have h := tendsto_finsetSum S fun _ (_ : _ ∈ S) =>
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const (F x₁ - F x₀)
      simpa using h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' hlim hbound))
  let P : ∀ I : Finset ι, Measure (I → X) := fun I => μ.map I.restrict
  have h1 : IsProjectiveLimit μ P := fun _ => rfl
  have h2 : IsProjectiveLimit μ' P := by
    intro I
    have hr : Continuous (I.restrict : (ι → X) → I → X) :=
      continuous_pi fun i => continuous_apply (i : ι)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map hr.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hr.aemeasurable f.continuous.aestronglyMeasurable]
    refine (hloc (S := I) (f.continuous.comp hr) fun x y hxy => ?_).symm
    exact congrArg f (funext fun i => hxy i i.2)
  exact h1.unique h2

/-- **Exponential decay of covariances.** Under a Gibbs law with `q = |κ| tanh b ≤ 1`, let `G`
be a continuous local function bounded by `M` which does not depend on the sites with
`D i ≥ 1`. Then `|Cov(F, G)| ≤ 2 M ∑ i, q ^ D i * osc_i F` for continuous local `F`. -/
theorem IsSingleSiteGibbs.abs_covariance_le (hH : FiniteRangeInteraction H nb b)
    (hq : Fintype.card κ * Real.tanh b ≤ 1) {μ : Measure (ι → X)} [IsProbabilityMeasure μ]
    (hμ : IsSingleSiteGibbs ν H μ) {D : ι → ℕ} (hD : ∀ i k, D i ≤ D (nb i k) + 1)
    {F G : (ι → X) → ℝ} (hF : Continuous F) (hG : Continuous G) {S T : Finset ι}
    (hS : DependsOn F S) (hT : DependsOn G T) (hDT : ∀ i ∈ T, D i = 0) {M : ℝ}
    (hM : ∀ x, |G x| ≤ M) {d : ι → ℝ} (hd : OscillationBound F d) :
    |∫ x, F x * G x ∂μ - (∫ x, F x ∂μ) * ∫ x, G x ∂μ| ≤
      2 * M * ∑ i ∈ S, (Fintype.card κ * Real.tanh b) ^ D i * d i := by
  have hi {Φ : (ι → X) → ℝ} (hΦ : Continuous Φ) : Integrable Φ μ :=
    hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq0 : 0 ≤ Fintype.card κ * Real.tanh b := hH.rate_nonneg
  have hsum : 0 ≤ ∑ i ∈ S, (Fintype.card κ * Real.tanh b) ^ D i * d i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hq0 _) (hd.nonneg i)
  let g : ℝ := ∫ x, G x ∂μ + M
  have hGM (x : ι → X) : 0 ≤ G x + M := by linarith [(abs_le.mp (hM x)).1]
  have hgint : ∫ x, (G x + M) ∂μ = g := by
    rw [integral_add (hi hG) (integrable_const M)]; simp [g]
  have hg0 : 0 ≤ g := hgint ▸ integral_nonneg hGM
  have hg2 : g ≤ 2 * M := by
    have h := integral_mono (hi hG) (integrable_const M) fun x => (abs_le.mp (hM x)).2
    simp only [integral_const, probReal_univ, one_smul] at h
    simp only [g]; linarith
  have hprod : ∫ x, F x * (G x + M) ∂μ = ∫ x, F x * G x ∂μ + (∫ x, F x ∂μ) * M := by
    have h : ∫ x, (F x * G x + F x * M) ∂μ = ∫ x, F x * G x ∂μ + ∫ x, F x * M ∂μ :=
      integral_add (hi (hF.mul hG)) (hi (hF.mul continuous_const))
    simp only [mul_add]
    rw [h, integral_mul_const]
  have hcov : ∫ x, F x * G x ∂μ - (∫ x, F x ∂μ) * ∫ x, G x ∂μ =
      ∫ x, F x * (G x + M) ∂μ - (∫ x, F x ∂μ) * g := by
    rw [hprod]; simp only [g]; ring
  rw [hcov]
  rcases hg0.eq_or_lt with hg | hg
  · have hzero : (fun x => G x + M) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hGM (hi (hG.add continuous_const))).mp (hgint.trans hg.symm)
    have h : ∫ x, F x * (G x + M) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hzero] with x hx
      simpa using Or.inr hx
    rw [h, ← hg, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg (by linarith) hsum
  let W : (ι → X) → ℝ := fun x => (G x + M) / g
  have hW : Continuous W := (hG.add continuous_const).div_const g
  have hW1 : ∫ x, W x ∂μ = 1 := by
    simp only [W]; rw [integral_div, hgint, div_self hg.ne']
  have hWT : DependsOn W T := fun x y hxy => by simp only [W, hT hxy]
  have hE' := isMeanFunctional_integral_mul μ hW (fun x => div_nonneg (hGM x) hg.le) hW1
  have hinv' (i : ι) (hDi : 1 ≤ D i) :
      SingleSiteEquation ν H (fun F => ∫ x, F x * W x ∂μ) i := by
    intro Φ hΦ hΦS
    obtain ⟨R, hR⟩ := hΦS
    have hiT : i ∉ T := fun h => by have := hDT i h; omega
    have hWi (x : ι → X) (t : X) : W (Function.update x i t) = W x :=
      hWT fun j hj => Function.update_of_ne (by rintro rfl; exact hiT hj) _ _
    have h := hμ i (fun x => Φ x * W x) (hΦ.mul hW) ⟨R ∪ T, fun x y hxy => ?_⟩
    · simpa only [siteAverage_mul_of_update_eq ν H i Φ hWi] using h
    · dsimp only
      rw [hR fun j hj => hxy j (by simp [Finset.mem_coe.mp hj]),
        hWT fun j hj => hxy j (by simp [Finset.mem_coe.mp hj])]
  have hmain := dobrushin_comparison hH hq hE' (isMeanFunctional_integral μ) hD hinv'
    (fun i _ => hμ i) hF hS hd
  have hrew : ∫ x, F x * (G x + M) ∂μ - (∫ x, F x ∂μ) * g =
      g * (∫ x, F x * W x ∂μ - ∫ x, F x ∂μ) := by
    have h : ∫ x, F x * W x ∂μ = (∫ x, F x * (G x + M) ∂μ) / g := by
      simp only [W, ← mul_div_assoc]; rw [integral_div]
    rw [h]; field_simp
  rw [hrew, abs_mul, abs_of_pos hg]
  exact mul_le_mul hg2 hmain (abs_nonneg _) (by linarith)

end Comparison

end TruthMines.Core.MeasureTheory.GaugeTheory
