/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryGap.Sobolev4D

/-!
# One-Dimensional Laplace-Box Smoothing Kernel `w_r(t)` and `C¹` Compact Cutoff

Constructs the 1D Laplace-box kernel `laplaceBox1D r t = ∫_{t - 1/2}^{t + 1/2} (r/2) e^{-r|u|} du`
(`r > 0`) and proves all 1D analytic and discrete-variance properties required for both the
explicit small-curvature isolation cap (`r = 4 / 5`, Clause 2) and the asymptotic
`2 π²` small-curvature lower bound (`r → 0⁺`, Clause 3).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open MeasureTheory Set Filter Topology intervalIntegral
open scoped BigOperators

/-! ### 1. Laplace Density, CDF, and Box Kernel `laplaceBox1D` -/

/-- Centered 1D Laplace probability density `g_r(u) = (r / 2) e^{-r |u|}`. -/
noncomputable def laplaceDensity (r u : ℝ) : ℝ :=
  (r / 2) * Real.exp (-r * |u|)

theorem laplaceDensity_pos {r : ℝ} (hr : 0 < r) (u : ℝ) : 0 < laplaceDensity r u := by
  unfold laplaceDensity; positivity

theorem laplaceDensity_even (r u : ℝ) : laplaceDensity r (-u) = laplaceDensity r u := by
  unfold laplaceDensity; rw [abs_neg]

theorem continuous_laplaceDensity (r : ℝ) : Continuous (laplaceDensity r) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))

/-- Centered 1D Laplace CDF `F_r(z) = 1 / 2 + ∫_0^z g_r(u) du`. -/
noncomputable def laplaceCDF (r z : ℝ) : ℝ :=
  (1 / 2 : ℝ) + ∫ u in (0 : ℝ)..z, laplaceDensity r u

theorem hasDerivAt_laplaceCDF (r z : ℝ) :
    HasDerivAt (laplaceCDF r) (laplaceDensity r z) z := by
  have hc := continuous_laplaceDensity r
  exact (integral_hasDerivAt_right (hc.intervalIntegrable 0 z)
    (hc.stronglyMeasurableAtFilter volume (𝓝 z)) hc.continuousAt).const_add (1 / 2 : ℝ)

theorem continuous_laplaceCDF (r : ℝ) : Continuous (laplaceCDF r) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_laplaceCDF r z).continuousAt

theorem laplaceCDF_of_nonneg {r z : ℝ} (_hr : 0 < r) (hz : 0 ≤ z) :
    laplaceCDF r z = 1 - (1 / 2 : ℝ) * Real.exp (-r * z) := by
  unfold laplaceCDF
  have hcongr : ∫ u in (0 : ℝ)..z, laplaceDensity r u =
      ∫ u in (0 : ℝ)..z, (r / 2) * Real.exp (-r * u) := by
    refine integral_congr fun u hu => ?_
    rw [uIcc_of_le hz] at hu
    unfold laplaceDensity; rw [abs_of_nonneg hu.1]
  rw [hcongr]
  let F (u : ℝ) : ℝ := -(1 / 2 : ℝ) * Real.exp (-r * u)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) z, HasDerivAt F ((r / 2) * Real.exp (-r * u)) u := by
    intro u _
    have hd := (((hasDerivAt_id' u).const_mul (-r)).exp).const_mul (-(1 / 2 : ℝ))
    refine hd.congr_deriv ?_; ring
  rw [integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 z)]
  dsimp [F]; rw [mul_zero, Real.exp_zero]; ring

theorem laplaceCDF_of_nonpos {r z : ℝ} (_hr : 0 < r) (hz : z ≤ 0) :
    laplaceCDF r z = (1 / 2 : ℝ) * Real.exp (r * z) := by
  unfold laplaceCDF
  rw [intervalIntegral.integral_symm z 0]
  have hcongr : ∫ u in z..(0 : ℝ), laplaceDensity r u =
      ∫ u in z..(0 : ℝ), (r / 2) * Real.exp (r * u) := by
    refine integral_congr fun u hu => ?_
    rw [uIcc_of_le hz] at hu
    unfold laplaceDensity; rw [abs_of_nonpos hu.2]; ring_nf
  rw [hcongr]
  let F (u : ℝ) : ℝ := (1 / 2 : ℝ) * Real.exp (r * u)
  have hderiv : ∀ u ∈ uIcc z (0 : ℝ), HasDerivAt F ((r / 2) * Real.exp (r * u)) u := by
    intro u _
    have hd := (((hasDerivAt_id' u).const_mul r).exp).const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_; ring
  rw [integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable z 0)]
  dsimp [F]; rw [mul_zero, Real.exp_zero]; ring

theorem laplaceCDF_bounds {r z : ℝ} (hr : 0 < r) :
    0 < laplaceCDF r z ∧ laplaceCDF r z < 1 := by
  by_cases hz : 0 ≤ z
  · rw [laplaceCDF_of_nonneg hr hz]
    have hexp_pos : 0 < Real.exp (-r * z) := Real.exp_pos _
    have hexp_le1 : Real.exp (-r * z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    constructor <;> linarith
  · rw [not_le] at hz
    rw [laplaceCDF_of_nonpos hr (le_of_lt hz)]
    have hexp_pos : 0 < Real.exp (r * z) := Real.exp_pos _
    have hexp_lt1 : Real.exp (r * z) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    constructor <;> linarith

/-- 1D Laplace-box kernel `w_r(t) = F_r(t + 1/2) - F_r(t - 1/2) = ∫_{t-1/2}^{t+1/2} g_r(u) du`. -/
noncomputable def laplaceBox1D (r t : ℝ) : ℝ :=
  laplaceCDF r (t + 1 / 2) - laplaceCDF r (t - 1 / 2)

theorem laplaceBox1D_eq_integral (r t : ℝ) :
    laplaceBox1D r t = ∫ u in (t - 1 / 2)..(t + 1 / 2), laplaceDensity r u := by
  unfold laplaceBox1D
  symm
  exact integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_laplaceCDF r u)
    ((continuous_laplaceDensity r).intervalIntegrable _ _)

theorem hasDerivAt_laplaceBox1D (r t : ℝ) :
    HasDerivAt (laplaceBox1D r)
      (laplaceDensity r (t + 1 / 2) - laplaceDensity r (t - 1 / 2)) t := by
  have h1 := ((hasDerivAt_laplaceCDF r (t + 1 / 2)).comp t
    ((hasDerivAt_id' t).add_const (1 / 2 : ℝ))).congr_deriv (mul_one _)
  have h2 := ((hasDerivAt_laplaceCDF r (t - 1 / 2)).comp t
    ((hasDerivAt_id' t).sub_const (1 / 2 : ℝ))).congr_deriv (mul_one _)
  exact h1.sub h2

theorem continuous_laplaceBox1D (r : ℝ) : Continuous (laplaceBox1D r) :=
  ((continuous_laplaceCDF r).comp (continuous_id.add continuous_const)).sub
    ((continuous_laplaceCDF r).comp (continuous_id.sub continuous_const))

theorem laplaceBox1D_even {r : ℝ} (hr : 0 < r) (t : ℝ) :
    laplaceBox1D r (-t) = laplaceBox1D r t := by
  have hsym : ∀ z : ℝ, laplaceCDF r (-z) = 1 - laplaceCDF r z := by
    intro z
    rcases le_total 0 z with hz | hz
    · rw [laplaceCDF_of_nonneg hr hz, laplaceCDF_of_nonpos hr (by linarith : -z ≤ 0)]
      ring_nf
    · rw [laplaceCDF_of_nonpos hr hz, laplaceCDF_of_nonneg hr (by linarith : 0 ≤ -z)]
      ring_nf
  unfold laplaceBox1D
  rw [show -t + 1 / 2 = -(t - 1 / 2) by ring, show -t - 1 / 2 = -(t + 1 / 2) by ring,
      hsym, hsym]
  ring

theorem laplaceBox1D_closed_mid {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ 1 / 2) :
    laplaceBox1D r t =
      1 - (1 / 2 : ℝ) * Real.exp (-r / 2) * (Real.exp (r * t) + Real.exp (-r * t)) := by
  rcases abs_le.mp ht with ⟨h1, h2⟩
  unfold laplaceBox1D
  rw [laplaceCDF_of_nonneg hr (by linarith), laplaceCDF_of_nonpos hr (by linarith)]
  have e1 : Real.exp (-r * (t + 1 / 2)) = Real.exp (-r / 2) * Real.exp (-r * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (r * (t - 1 / 2)) = Real.exp (-r / 2) * Real.exp (r * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]; ring

theorem laplaceBox1D_closed_pos {r t : ℝ} (hr : 0 < r) (ht : 1 / 2 ≤ t) :
    laplaceBox1D r t =
      (1 / 2 : ℝ) * (Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (-r * t) := by
  unfold laplaceBox1D
  rw [laplaceCDF_of_nonneg hr (by linarith), laplaceCDF_of_nonneg hr (by linarith)]
  have e1 : Real.exp (-r * (t + 1 / 2)) = Real.exp (-r / 2) * Real.exp (-r * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-r * (t - 1 / 2)) = Real.exp (r / 2) * Real.exp (-r * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]; ring

theorem laplaceBox1D_pos {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 < laplaceBox1D r t := by
  wlog ht0 : 0 ≤ t generalizing t
  · rw [← laplaceBox1D_even hr t]
    exact this (-t) (by linarith)
  by_cases ht : t ≤ 1 / 2
  · rw [laplaceBox1D_closed_mid hr (abs_le.mpr ⟨by linarith, ht⟩)]
    have h1 : Real.exp (-r / 2) * Real.exp (r * t) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : Real.exp (-r / 2) * Real.exp (-r * t) < 1 := by
      rw [← Real.exp_add]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  · rw [not_le] at ht
    rw [laplaceBox1D_closed_pos hr (le_of_lt ht)]
    have hsub : 0 < Real.exp (r / 2) - Real.exp (-r / 2) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    positivity

theorem laplaceBox1D_le_one {r : ℝ} (hr : 0 < r) (t : ℝ) : laplaceBox1D r t ≤ 1 := by
  unfold laplaceBox1D
  have h1 := (laplaceCDF_bounds (z := t + 1 / 2) hr).2
  have h2 := (laplaceCDF_bounds (z := t - 1 / 2) hr).1
  linarith

/-- Harnack shift inequality: shifting `t` by `|δ| ≤ L` multiplies `w_r(t)` by at most `e^{r L}`. -/
theorem laplaceBox1D_shift_le_of_abs_le {r L : ℝ} (hr : 0 < r) (t δ : ℝ) (hδ : |δ| ≤ L) :
    laplaceBox1D r (t + δ) ≤ Real.exp (r * L) * laplaceBox1D r t := by
  have hchg : ∫ u in (t + δ - 1 / 2)..(t + δ + 1 / 2), laplaceDensity r u =
      ∫ v in (t - 1 / 2)..(t + 1 / 2), laplaceDensity r (v + δ) := by
    rw [show t + δ - 1 / 2 = (t - 1 / 2) + δ by ring,
        show t + δ + 1 / 2 = (t + 1 / 2) + δ by ring]
    exact (intervalIntegral.integral_comp_add_right (fun u => laplaceDensity r u) δ
      (a := t - 1 / 2) (b := t + 1 / 2)).symm
  rw [laplaceBox1D_eq_integral, laplaceBox1D_eq_integral, hchg,
      ← intervalIntegral.integral_const_mul]
  refine integral_mono_on (by linarith)
    (((continuous_laplaceDensity r).comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_laplaceDensity r)).intervalIntegrable _ _) fun v _ => ?_
  unfold laplaceDensity
  have habs : |v| - |v + δ| ≤ L := by
    have htri := abs_sub_abs_le_abs_sub v (v + δ)
    rw [show v - (v + δ) = -δ by ring, abs_neg] at htri
    linarith
  calc (r / 2) * Real.exp (-r * |v + δ|)
      = Real.exp (r * (|v| - |v + δ|)) * ((r / 2) * Real.exp (-r * |v|)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (r * L) * ((r / 2) * Real.exp (-r * |v|)) := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith

theorem laplaceBox1D_shift_le {r : ℝ} (hr : 0 < r) (t δ : ℝ) (hδ : |δ| ≤ 1) :
    laplaceBox1D r (t + δ) ≤ Real.exp r * laplaceBox1D r t := by
  simpa using laplaceBox1D_shift_le_of_abs_le hr t δ hδ

/-! ### 2. Telescoping `ℤ`-Sums, Uniform Continuity of `ℤ`-Series, and `ℝ`-Integrals -/

theorem sum_Icc_laplaceBox1D_eq (r t : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), laplaceBox1D r (t - (n : ℝ))) =
      laplaceCDF r (t + (N : ℝ) + 1 / 2) - laplaceCDF r (t - (N : ℝ) - 1 / 2) := by
  induction N with
  | zero =>
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
        Int.cast_zero, sub_zero, add_zero]
      rfl
  | succ N ih =>
      have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ))
            (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : -((N + 1 : ℕ) : ℤ) ∉ insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
      unfold laplaceBox1D; push_cast; ring_nf

theorem hasSum_laplaceBox1D_int {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasSum (fun n : ℤ => laplaceBox1D r (t - (n : ℝ))) 1 := by
  have hfin_le : ∀ F : Finset ℤ, (∑ n ∈ F, laplaceBox1D r (t - (n : ℝ))) ≤ 1 := by
    intro F
    let N : ℕ := F.sup (fun z : ℤ => z.natAbs)
    have hsub : F ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro z hz
      have hle : z.natAbs ≤ N := Finset.le_sup (f := fun z : ℤ => z.natAbs) hz
      rw [Finset.mem_Icc]; omega
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ => le_of_lt (laplaceBox1D_pos hr _)) ?_
    rw [sum_Icc_laplaceBox1D_eq]
    have b1 := (laplaceCDF_bounds (z := t + (N : ℝ) + 1 / 2) hr).2
    have b2 := (laplaceCDF_bounds (z := t - (N : ℝ) - 1 / 2) hr).1
    linarith
  have hsum : Summable (fun n : ℤ => laplaceBox1D r (t - (n : ℝ))) :=
    summable_of_sum_le (fun _ => le_of_lt (laplaceBox1D_pos hr _)) hfin_le
  have hlim : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), laplaceBox1D r (t - (n : ℝ)))
      atTop (𝓝 1) := by
    simp_rw [sum_Icc_laplaceBox1D_eq]
    have h1 : Tendsto (fun N : ℕ => laplaceCDF r (t + (N : ℝ) + 1 / 2)) atTop (𝓝 1) := by
      have hev : (fun N : ℕ => laplaceCDF r (t + (N : ℝ) + 1 / 2)) =ᶠ[atTop]
          (fun N : ℕ => 1 - (1 / 2 : ℝ) * Real.exp (-r * (t + (N : ℝ) + 1 / 2))) := by
        filter_upwards [eventually_ge_atTop (Nat.ceil (-t) + 1)] with N hN
        refine laplaceCDF_of_nonneg hr ?_
        have hc : -t ≤ (Nat.ceil (-t) : ℝ) := Nat.le_ceil _
        have hn : ((Nat.ceil (-t) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
        push_cast at hn; linarith
      refine Tendsto.congr' hev.symm ?_
      have hexp0 : Tendsto (fun N : ℕ => Real.exp (-r * (t + (N : ℝ) + 1 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by linarith)
            ((tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds))
      simpa using tendsto_const_nhds.sub (hexp0.const_mul (1 / 2 : ℝ))
    have h2 : Tendsto (fun N : ℕ => laplaceCDF r (t - (N : ℝ) - 1 / 2)) atTop (𝓝 0) := by
      have hev : (fun N : ℕ => laplaceCDF r (t - (N : ℝ) - 1 / 2)) =ᶠ[atTop]
          (fun N : ℕ => (1 / 2 : ℝ) * Real.exp (r * (t - (N : ℝ) - 1 / 2))) := by
        filter_upwards [eventually_ge_atTop (Nat.ceil t + 1)] with N hN
        refine laplaceCDF_of_nonpos hr ?_
        have hc : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil _
        have hn : ((Nat.ceil t + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
        push_cast at hn; linarith
      refine Tendsto.congr' hev.symm ?_
      have hexp0 : Tendsto (fun N : ℕ => Real.exp (r * (t - (N : ℝ) - 1 / 2))) atTop (𝓝 0) := by
        have hrew : (fun N : ℕ => Real.exp (r * (t - (N : ℝ) - 1 / 2))) =
            fun N : ℕ => Real.exp ((-r) * ((t - 1 / 2) * (-1) + (N : ℝ))) := by
          funext N; congr 1; ring
        rw [hrew]
        exact Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by linarith)
            (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop))
      simpa using hexp0.const_mul (1 / 2 : ℝ)
    simpa using h1.sub h2
  have htsum_eq : (∑' n : ℤ, laplaceBox1D r (t - (n : ℝ))) = 1 := by
    refine le_antisymm (hsum.tsum_le_of_sum_le hfin_le) ?_
    exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds (Eventually.of_forall fun N =>
      hsum.sum_le_tsum (Finset.Icc (-(N : ℤ)) (N : ℤ)) fun _ _ => le_of_lt (laplaceBox1D_pos hr _))
  rw [← htsum_eq]
  exact hsum.hasSum

theorem summable_laplaceBox1D_int {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Summable (fun n : ℤ => laplaceBox1D r (t - (n : ℝ))) :=
  (hasSum_laplaceBox1D_int hr t).summable

theorem tsum_laplaceBox1D_int {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∑' n : ℤ, laplaceBox1D r (t - (n : ℝ))) = 1 :=
  (hasSum_laplaceBox1D_int hr t).tsum_eq

theorem abs_tsum_sub_sum_Icc_laplaceBox1D_le {r R B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    {g : ℤ → ℝ} (hg : ∀ n : ℤ, |g n| ≤ B) {N : ℕ} (hNR : R ≤ (N : ℝ))
    {t : ℝ} (ht : |t| ≤ R) :
    |(∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * g n) -
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), laplaceBox1D r (t - (n : ℝ)) * g n| ≤
      B * Real.exp (r * R) * Real.exp (-r * (N : ℝ)) := by
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsum_wg : Summable (fun n : ℤ => laplaceBox1D r (t - (n : ℝ)) * g n) :=
    Summable.of_norm_bounded ((summable_laplaceBox1D_int hr t).mul_right B) fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (laplaceBox1D_pos hr _)]
      exact mul_le_mul_of_nonneg_left (hg n) (le_of_lt (laplaceBox1D_pos hr _))
  have hsum_w : Summable (fun n : ℤ => laplaceBox1D r (t - (n : ℝ))) :=
    summable_laplaceBox1D_int hr t
  rw [← hsum_wg.sum_add_tsum_compl (s := S), add_sub_cancel_left]
  have hcompl_le : |(∑' x : ↑(S : Set ℤ)ᶜ, laplaceBox1D r (t - ((x : ℤ) : ℝ)) * g x)| ≤
      B * ∑' x : ↑(S : Set ℤ)ᶜ, laplaceBox1D r (t - ((x : ℤ) : ℝ)) := by
    have hs1 : Summable (fun x : ↑(S : Set ℤ)ᶜ => ‖laplaceBox1D r (t - ((x : ℤ) : ℝ)) * g x‖) :=
      (hsum_wg.subtype _).norm
    have hs2 : Summable (fun x : ↑(S : Set ℤ)ᶜ => B * laplaceBox1D r (t - ((x : ℤ) : ℝ))) :=
      (hsum_w.subtype _).mul_left B
    have hn := norm_tsum_le_tsum_norm hs1
    rw [Real.norm_eq_abs] at hn
    refine le_trans hn ?_
    rw [← tsum_mul_left]
    refine hs1.tsum_le_tsum (fun x => ?_) hs2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (laplaceBox1D_pos hr _), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hg x) (le_of_lt (laplaceBox1D_pos hr _))
  have htail_eq : (∑' x : ↑(S : Set ℤ)ᶜ, laplaceBox1D r (t - ((x : ℤ) : ℝ))) =
      1 - ∑ n ∈ S, laplaceBox1D r (t - (n : ℝ)) := by
    have h := hsum_w.sum_add_tsum_compl (s := S)
    rw [tsum_laplaceBox1D_int hr t] at h
    linarith
  rw [htail_eq, sum_Icc_laplaceBox1D_eq] at hcompl_le
  rcases abs_le.mp ht with ⟨ht1, ht2⟩
  rw [laplaceCDF_of_nonneg hr (by linarith), laplaceCDF_of_nonpos hr (by linarith)] at hcompl_le
  have he1 : Real.exp (-r * (t + (N : ℝ) + 1 / 2)) ≤ Real.exp (r * R) * Real.exp (-r * (N : ℝ)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have he2 : Real.exp (r * (t - (N : ℝ) - 1 / 2)) ≤ Real.exp (r * R) * Real.exp (-r * (N : ℝ)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc |(∑' x : ↑(S : Set ℤ)ᶜ, laplaceBox1D r (t - ((x : ℤ) : ℝ)) * g x)|
      ≤ B * ((1 / 2 : ℝ) * Real.exp (-r * (t + (N : ℝ) + 1 / 2)) +
          (1 / 2 : ℝ) * Real.exp (r * (t - (N : ℝ) - 1 / 2))) := by linarith
    _ ≤ B * (Real.exp (r * R) * Real.exp (-r * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hB
    _ = B * Real.exp (r * R) * Real.exp (-r * (N : ℝ)) := by ring

theorem continuous_tsum_laplaceBox1D_mul {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    {g : ℤ → ℝ} (hg : ∀ n : ℤ, |g n| ≤ B) :
    Continuous (fun t : ℝ => ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * g n) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  let R := |t₀| + 1
  have hunif : TendstoUniformlyOn
      (fun (N : ℕ) (t : ℝ) => ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), laplaceBox1D r (t - (n : ℝ)) * g n)
      (fun t : ℝ => ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * g n)
      atTop (Icc (-R) R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim0 : Tendsto (fun N : ℕ => B * Real.exp (r * R) * Real.exp (-r * (N : ℝ))) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun N : ℕ => Real.exp (-r * (N : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)
      simpa using hexp0.const_mul (B * Real.exp (r * R))
    filter_upwards [(tendsto_order.mp hlim0).2 ε hε, eventually_ge_atTop (Nat.ceil R)] with N hN_lt hNR t ht
    rw [Real.dist_eq]
    refine lt_of_le_of_lt
      (abs_tsum_sub_sum_Icc_laplaceBox1D_le hr hB hg (le_trans (Nat.le_ceil R) (Nat.cast_le.mpr hNR))
        (abs_le.mpr ht))
      hN_lt
  have hcont_on : ContinuousOn (fun t : ℝ => ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * g n) (Icc (-R) R) :=
    hunif.continuousOn ((Eventually.of_forall fun N : ℕ =>
      (continuous_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (f := fun (n : ℤ) (t : ℝ) => laplaceBox1D r (t - (n : ℝ)) * g n)
        fun _ _ =>
          ((continuous_laplaceBox1D r).comp (continuous_id.sub continuous_const)).mul continuous_const).continuousOn).frequently)
  refine hcont_on.continuousAt (Icc_mem_nhds ?_ ?_)
  · dsimp [R]; linarith [neg_abs_le t₀]
  · dsimp [R]; linarith [le_abs_self t₀]

theorem integral_laplaceBox1D_eq {r A : ℝ} (hr : 0 < r) (hA : 1 / 2 ≤ A) :
    (∫ t in (-A)..A, laplaceBox1D r t) =
      1 - ((Real.exp (r / 2) - Real.exp (-r / 2)) / r) * Real.exp (-r * A) := by
  have hsplit1 : ∫ t in (-A)..A, laplaceBox1D r t =
      (∫ t in (-A)..(-1 / 2 : ℝ), laplaceBox1D r t) +
      ((∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), laplaceBox1D r t) +
        (∫ t in (1 / 2 : ℝ)..A, laplaceBox1D r t)) := by
    have hc := continuous_laplaceBox1D r
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (-A) (-1 / 2)) (hc.intervalIntegrable (-1 / 2) A),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (-1 / 2) (1 / 2)) (hc.intervalIntegrable (1 / 2) A)]
  have heven_tail : (∫ t in (-A)..(-1 / 2 : ℝ), laplaceBox1D r t) =
      ∫ t in (1 / 2 : ℝ)..A, laplaceBox1D r t := by
    have h := intervalIntegral.integral_comp_neg (fun t => laplaceBox1D r t)
      (a := (1 / 2 : ℝ)) (b := A)
    simp only [laplaceBox1D_even hr] at h
    simpa [neg_div] using h.symm
  have hmid : (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), laplaceBox1D r t) =
      1 - (1 - Real.exp (-r)) / r := by
    have hcongr : (∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), laplaceBox1D r t) =
        ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          (1 - (1 / 2 : ℝ) * Real.exp (-r / 2) * (Real.exp (r * t) + Real.exp (-r * t))) := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at ht
      exact laplaceBox1D_closed_mid hr (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
    rw [hcongr]
    let Fm (t : ℝ) : ℝ :=
      t - (1 / (2 * r)) * Real.exp (-r / 2) * (Real.exp (r * t) - Real.exp (-r * t))
    have hdm : ∀ t ∈ uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt Fm (1 - (1 / 2 : ℝ) * Real.exp (-r / 2) * (Real.exp (r * t) + Real.exp (-r * t))) t := by
      intro t _
      have hd1 := ((hasDerivAt_id' t).const_mul r).exp
      have hd2 := ((hasDerivAt_id' t).const_mul (-r)).exp
      have hd := (hasDerivAt_id' t).sub ((hd1.sub hd2).const_mul ((1 / (2 * r)) * Real.exp (-r / 2)))
      refine hd.congr_deriv ?_
      have hr_ne : r ≠ 0 := ne_of_gt hr
      field_simp [hr_ne]; ring
    rw [integral_eq_sub_of_hasDerivAt hdm
      ((continuous_const.sub (continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _)]
    dsimp [Fm]
    have e1 : Real.exp (-r / 2) * (Real.exp (r * (1 / 2)) - Real.exp (-r * (1 / 2))) =
        1 - Real.exp (-r) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add,
          show -r / 2 + r * (1 / 2) = 0 by ring,
          show -r / 2 + -r * (1 / 2) = -r by ring, Real.exp_zero]
    have e2 : Real.exp (-r / 2) * (Real.exp (r * (-1 / 2)) - Real.exp (-r * (-1 / 2))) =
        -(1 - Real.exp (-r)) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      rw [show -r / 2 + r * (-1 / 2) = -r by ring, show -r / 2 + -r * (-1 / 2) = 0 by ring,
          Real.exp_zero]
      ring
    have hr_ne : r ≠ 0 := ne_of_gt hr
    calc (1 / 2 : ℝ) - 1 / (2 * r) * Real.exp (-r / 2) * (Real.exp (r * (1 / 2)) - Real.exp (-r * (1 / 2))) -
          (-1 / 2 - 1 / (2 * r) * Real.exp (-r / 2) * (Real.exp (r * (-1 / 2)) - Real.exp (-r * (-1 / 2))))
        = 1 - 1 / (2 * r) * (Real.exp (-r / 2) * (Real.exp (r * (1 / 2)) - Real.exp (-r * (1 / 2)))) +
            1 / (2 * r) * (Real.exp (-r / 2) * (Real.exp (r * (-1 / 2)) - Real.exp (-r * (-1 / 2)))) := by ring
      _ = 1 - 1 / (2 * r) * (1 - Real.exp (-r)) + 1 / (2 * r) * (-(1 - Real.exp (-r))) := by
            rw [e1, e2]
      _ = 1 - (1 - Real.exp (-r)) / r := by field_simp [hr_ne]; ring
  have htail : (∫ t in (1 / 2 : ℝ)..A, laplaceBox1D r t) =
      ((1 - Real.exp (-r)) / (2 * r)) -
        ((Real.exp (r / 2) - Real.exp (-r / 2)) / (2 * r)) * Real.exp (-r * A) := by
    have hcongr : (∫ t in (1 / 2 : ℝ)..A, laplaceBox1D r t) =
        ∫ t in (1 / 2 : ℝ)..A,
          (1 / 2 : ℝ) * (Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (-r * t) := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le hA] at ht
      exact laplaceBox1D_closed_pos hr ht.1
    rw [hcongr]
    let Ft (t : ℝ) : ℝ :=
      -((Real.exp (r / 2) - Real.exp (-r / 2)) / (2 * r)) * Real.exp (-r * t)
    have hdt : ∀ t ∈ uIcc (1 / 2 : ℝ) A,
        HasDerivAt Ft ((1 / 2 : ℝ) * (Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (-r * t)) t := by
      intro t _
      have hd := (((hasDerivAt_id' t).const_mul (-r)).exp).const_mul
        (-((Real.exp (r / 2) - Real.exp (-r / 2)) / (2 * r)))
      refine hd.congr_deriv ?_
      have hr_ne : r ≠ 0 := ne_of_gt hr
      field_simp [hr_ne]
    rw [integral_eq_sub_of_hasDerivAt hdt
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
    dsimp [Ft]
    have ehalf : (Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (-r * (1 / 2)) =
        1 - Real.exp (-r) := by
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
      rw [show r / 2 + -r * (1 / 2) = 0 by ring, show -r / 2 + -r * (1 / 2) = -r by ring,
          Real.exp_zero]
    calc -((Real.exp (r / 2) - Real.exp (-r / 2)) / (2 * r)) * Real.exp (-r * A) -
          -((Real.exp (r / 2) - Real.exp (-r / 2)) / (2 * r)) * Real.exp (-r * (1 / 2))
        = ((Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (-r * (1 / 2))) / (2 * r) -
            ((Real.exp (r / 2) - Real.exp (-r / 2)) / (2 * r)) * Real.exp (-r * A) := by ring
      _ = _ := by rw [ehalf]
  rw [hsplit1, heven_tail, hmid, htail]
  have hr_ne : r ≠ 0 := ne_of_gt hr
  field_simp [hr_ne]; try ring

theorem integral_laplaceBox1D_shifted_le_one {r a b : ℝ} (hr : 0 < r) (_hab : a ≤ b) :
    (∫ t in a..b, laplaceBox1D r t) ≤ 1 := by
  let A := max (1 / 2 : ℝ) (max (-a) b)
  have hA_half : 1 / 2 ≤ A := le_max_left _ _
  have ha : -A ≤ a := by
    have : -a ≤ A := le_trans (le_max_left _ _) (le_max_right _ _); linarith
  have hb : b ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have hc := continuous_laplaceBox1D r
  have hle_big : (∫ t in a..b, laplaceBox1D r t) ≤ ∫ t in (-A)..A, laplaceBox1D r t := by
    have hsplit : ∫ t in (-A)..A, laplaceBox1D r t =
        (∫ t in (-A)..a, laplaceBox1D r t) +
          ((∫ t in a..b, laplaceBox1D r t) + (∫ t in b..A, laplaceBox1D r t)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-A) a) (hc.intervalIntegrable a A),
          ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a b) (hc.intervalIntegrable b A)]
    have h1 : 0 ≤ ∫ t in (-A)..a, laplaceBox1D r t :=
      integral_nonneg ha fun t _ => le_of_lt (laplaceBox1D_pos hr t)
    have h2 : 0 ≤ ∫ t in b..A, laplaceBox1D r t :=
      integral_nonneg hb fun t _ => le_of_lt (laplaceBox1D_pos hr t)
    linarith
  refine le_trans hle_big ?_
  rw [integral_laplaceBox1D_eq hr hA_half]
  have hsub : 0 ≤ ((Real.exp (r / 2) - Real.exp (-r / 2)) / r) * Real.exp (-r * A) := by
    have : 0 < Real.exp (r / 2) - Real.exp (-r / 2) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    positivity
  linarith

theorem tendsto_integral_laplaceBox1D_shifted {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Tendsto (fun A : ℝ => ∫ t in (-A)..A, laplaceBox1D r (t - c)) atTop (𝓝 1) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hmaj : Tendsto
      (fun A : ℝ => ((Real.exp (r / 2) - Real.exp (-r / 2)) / r) * Real.exp (-r * (A - |c|)))
      atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun A : ℝ => Real.exp (-r * (A - |c|))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_id.atTop_add tendsto_const_nhds))
    simpa using hexp0.const_mul ((Real.exp (r / 2) - Real.exp (-r / 2)) / r)
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop (|c| + 1 / 2)] with A hA
  have hchg : (∫ t in (-A)..A, laplaceBox1D r (t - c)) =
      ∫ u in (-A - c)..(A - c), laplaceBox1D r u :=
    intervalIntegral.integral_comp_sub_right (fun u => laplaceBox1D r u) c
  have hle1 : (∫ t in (-A)..A, laplaceBox1D r (t - c)) ≤ 1 := by
    rw [hchg]; exact integral_laplaceBox1D_shifted_le_one hr (by linarith [abs_nonneg c])
  let B := A - |c|
  have hB : 1 / 2 ≤ B := by dsimp [B]; linarith
  have hc_abs := abs_le.mp (le_refl |c|)
  have ha : -A - c ≤ -B := by dsimp [B]; linarith [hc_abs.1, hc_abs.2]
  have hb : B ≤ A - c := by dsimp [B]; linarith [hc_abs.1, hc_abs.2]
  have hge : 1 - ((Real.exp (r / 2) - Real.exp (-r / 2)) / r) * Real.exp (-r * B) ≤
      ∫ t in (-A)..A, laplaceBox1D r (t - c) := by
    rw [hchg, ← integral_laplaceBox1D_eq hr hB]
    have hcont := continuous_laplaceBox1D r
    have hsplit : ∫ u in (-A - c)..(A - c), laplaceBox1D r u =
        (∫ u in (-A - c)..(-B), laplaceBox1D r u) +
          ((∫ u in (-B)..B, laplaceBox1D r u) + (∫ u in B..(A - c), laplaceBox1D r u)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-A - c) (-B)) (hcont.intervalIntegrable (-B) (A - c)),
          ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-B) B) (hcont.intervalIntegrable B (A - c))]
    have h1 : 0 ≤ ∫ u in (-A - c)..(-B), laplaceBox1D r u :=
      integral_nonneg ha fun u _ => le_of_lt (laplaceBox1D_pos hr u)
    have h2 : 0 ≤ ∫ u in B..(A - c), laplaceBox1D r u :=
      integral_nonneg hb fun u _ => le_of_lt (laplaceBox1D_pos hr u)
    linarith
  try rw [norm_norm]
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [B] at hge
  constructor <;> linarith

/-! ### 3. Endpoint Kernels `laplaceGPlus` and `laplaceGMinus` (Pointwise and `r = 4 / 5` `L²` Bounds) -/

noncomputable def laplaceGPlus (r t : ℝ) : ℝ :=
  (laplaceDensity r (t - 1 / 2) + laplaceDensity r (t + 1 / 2)) / 2

noncomputable def laplaceGMinus (r t : ℝ) : ℝ :=
  (laplaceDensity r (t - 1 / 2) - laplaceDensity r (t + 1 / 2)) / 2

theorem continuous_laplaceGPlus (r : ℝ) : Continuous (laplaceGPlus r) :=
  (((continuous_laplaceDensity r).comp (continuous_id.sub continuous_const)).add
    ((continuous_laplaceDensity r).comp (continuous_id.add continuous_const))).div_const 2

theorem continuous_laplaceGMinus (r : ℝ) : Continuous (laplaceGMinus r) :=
  (((continuous_laplaceDensity r).comp (continuous_id.sub continuous_const)).sub
    ((continuous_laplaceDensity r).comp (continuous_id.add continuous_const))).div_const 2

theorem laplaceGPlus_even (r t : ℝ) : laplaceGPlus r (-t) = laplaceGPlus r t := by
  unfold laplaceGPlus
  rw [show -t - 1 / 2 = -(t + 1 / 2) by ring, show -t + 1 / 2 = -(t - 1 / 2) by ring,
      laplaceDensity_even, laplaceDensity_even]
  ring

theorem laplaceGMinus_odd (r t : ℝ) : laplaceGMinus r (-t) = -laplaceGMinus r t := by
  unfold laplaceGMinus
  rw [show -t - 1 / 2 = -(t + 1 / 2) by ring, show -t + 1 / 2 = -(t - 1 / 2) by ring,
      laplaceDensity_even, laplaceDensity_even]
  ring

theorem laplaceGPlus_pos {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 < laplaceGPlus r t := by
  unfold laplaceGPlus
  linarith [laplaceDensity_pos hr (t - 1 / 2), laplaceDensity_pos hr (t + 1 / 2)]

theorem laplaceGPlus_le {r : ℝ} (hr : 0 < r) (t : ℝ) :
    laplaceGPlus r t ≤ Real.exp r * laplaceBox1D r t := by
  rw [laplaceBox1D_eq_integral, ← intervalIntegral.integral_const_mul]
  have hconst : laplaceGPlus r t = ∫ _ in (t - 1 / 2)..(t + 1 / 2), laplaceGPlus r t := by
    simp [intervalIntegral.integral_const]; ring
  rw [hconst]
  refine integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
    ((continuous_const.mul (continuous_laplaceDensity r)).intervalIntegrable _ _) fun u hu => ?_
  have hle_ep : ∀ s : ℝ, |s - u| ≤ 1 → laplaceDensity r s ≤ Real.exp r * laplaceDensity r u := by
    intro s hs
    unfold laplaceDensity
    have habs : |u| - |s| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub u s
      rw [abs_sub_comm] at this; linarith
    calc (r / 2) * Real.exp (-r * |s|)
        = Real.exp (r * (|u| - |s|)) * ((r / 2) * Real.exp (-r * |u|)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp r * ((r / 2) * Real.exp (-r * |u|)) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  have h1 : laplaceDensity r (t - 1 / 2) ≤ Real.exp r * laplaceDensity r u :=
    hle_ep _ (abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩)
  have h2 : laplaceDensity r (t + 1 / 2) ≤ Real.exp r * laplaceDensity r u :=
    hle_ep _ (abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩)
  unfold laplaceGPlus; linarith

theorem abs_laplaceGMinus_le {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |laplaceGMinus r t| ≤ (r / 2) * laplaceBox1D r t := by
  wlog ht0 : 0 ≤ t generalizing t
  · rw [← neg_neg t, laplaceGMinus_odd, abs_neg, laplaceBox1D_even hr]
    exact this (-t) (by linarith)
  by_cases ht : t ≤ 1 / 2
  · rw [laplaceBox1D_closed_mid hr (abs_le.mpr ⟨by linarith, ht⟩)]
    have hgm : laplaceGMinus r t =
        (r / 4) * Real.exp (-r / 2) * (Real.exp (r * t) - Real.exp (-r * t)) := by
      unfold laplaceGMinus laplaceDensity
      rw [abs_of_nonpos (by linarith : t - 1 / 2 ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ t + 1 / 2)]
      have e1 : Real.exp (-r * -(t - 1 / 2)) = Real.exp (-r / 2) * Real.exp (r * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-r * (t + 1 / 2)) = Real.exp (-r / 2) * Real.exp (-r * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e1, e2]; ring
    rw [hgm, abs_of_nonneg (by
      have : Real.exp (-r * t) ≤ Real.exp (r * t) := Real.exp_le_exp.mpr (by nlinarith)
      positivity)]
    have hprod : Real.exp (-r / 2) * Real.exp (r * t) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  · rw [not_le] at ht
    rw [laplaceBox1D_closed_pos hr (le_of_lt ht)]
    have hgm : laplaceGMinus r t =
        (r / 4) * (Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (-r * t) := by
      unfold laplaceGMinus laplaceDensity
      rw [abs_of_nonneg (by linarith : 0 ≤ t - 1 / 2),
          abs_of_nonneg (by linarith : 0 ≤ t + 1 / 2)]
      have e1 : Real.exp (-r * (t - 1 / 2)) = Real.exp (r / 2) * Real.exp (-r * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-r * (t + 1 / 2)) = Real.exp (-r / 2) * Real.exp (-r * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e1, e2]; ring
    rw [hgm, abs_of_nonneg (by
      have : Real.exp (-r / 2) ≤ Real.exp (r / 2) := Real.exp_le_exp.mpr (by linarith)
      positivity)]
    linarith

theorem integral_laplaceGPlus_GMinus_div_eq_zero {r : ℝ} (hr : 0 < r) (A : ℝ) :
    (∫ t in (-A)..A, (laplaceGPlus r t * laplaceGMinus r t) / laplaceBox1D r t) = 0 := by
  let F (t : ℝ) : ℝ := (laplaceGPlus r t * laplaceGMinus r t) / laplaceBox1D r t
  have hodd : ∀ t : ℝ, F (-t) = -F t := by
    intro t; dsimp [F]
    rw [laplaceGPlus_even, laplaceGMinus_odd, laplaceBox1D_even hr]; ring
  have h := intervalIntegral.integral_comp_neg F (a := -A) (b := A)
  simp only [neg_neg, hodd] at h
  rw [intervalIntegral.integral_neg] at h
  linarith

theorem exp_neg_one_fifth_bounds :
    (307 / 375 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) ∧
      Real.exp (-(1 / 5 : ℝ)) ≤ (12281 / 15000 : ℝ) := by
  have h_chain : ∀ x : ℝ, 0 ≤ x →
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) ∧
        Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
    intro x hx
    let g1 (t : ℝ) : ℝ := Real.exp (-t) - (1 - t)
    have hg1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ g1 t := by
      intro t ht
      have hd_g1 : ∀ s : ℝ, HasDerivAt g1 (1 - Real.exp (-s)) s := fun s => by
        have hd := ((hasDerivAt_id' s).neg.exp).sub ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s))
        refine hd.congr_deriv ?_; change Real.exp (-s) * -1 - (0 - 1) = 1 - Real.exp (-s); ring
      have hmono : MonotoneOn g1 (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (continuous_iff_continuousAt.mpr fun s => (hd_g1 s).continuousAt).continuousOn
          (fun s _ => (hd_g1 s).differentiableAt.differentiableWithinAt)
          fun s hs => by
            rw [(hd_g1 s).deriv]
            rw [interior_Ici] at hs
            have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hs])
            linarith
      have h0 : g1 0 = 0 := by dsimp [g1]; simp
      rw [← h0]; exact hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    let g2 (t : ℝ) : ℝ := (1 - t + t ^ 2 / 2) - Real.exp (-t)
    have hg2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ g2 t := by
      intro t ht
      have hd_g2 : ∀ s : ℝ, HasDerivAt g2 (g1 s) s := fun s => by
        have hd := ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).add
          ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_id' s).neg.exp))
        refine hd.congr_deriv ?_; dsimp [g1]; ring
      have hmono : MonotoneOn g2 (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (continuous_iff_continuousAt.mpr fun s => (hd_g2 s).continuousAt).continuousOn
          (fun s _ => (hd_g2 s).differentiableAt.differentiableWithinAt)
          fun s hs => by rw [(hd_g2 s).deriv]; exact hg1 s (le_of_lt (by rwa [interior_Ici] at hs))
      have h0 : g2 0 = 0 := by dsimp [g2]; simp
      rw [← h0]; exact hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    let g3 (t : ℝ) : ℝ := Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
    have hg3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ g3 t := by
      intro t ht
      have hd_g3 : ∀ s : ℝ, HasDerivAt g3 (g2 s) s := fun s => by
        have hd := ((hasDerivAt_id' s).neg.exp).sub
          ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).add
            ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_pow 3 s).div_const 6))
        refine hd.congr_deriv ?_; dsimp [g2]; ring
      have hmono : MonotoneOn g3 (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (continuous_iff_continuousAt.mpr fun s => (hd_g3 s).continuousAt).continuousOn
          (fun s _ => (hd_g3 s).differentiableAt.differentiableWithinAt)
          fun s hs => by rw [(hd_g3 s).deriv]; exact hg2 s (le_of_lt (by rwa [interior_Ici] at hs))
      have h0 : g3 0 = 0 := by dsimp [g3]; simp
      rw [← h0]; exact hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    let g4 (t : ℝ) : ℝ := (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t)
    have hg4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ g4 t := by
      intro t ht
      have hd_g4 : ∀ s : ℝ, HasDerivAt g4 (g3 s) s := fun s => by
        have hd := (((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).add
          ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_id' s).neg.exp)
        refine hd.congr_deriv ?_; dsimp [g3]; ring
      have hmono : MonotoneOn g4 (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (continuous_iff_continuousAt.mpr fun s => (hd_g4 s).continuousAt).continuousOn
          (fun s _ => (hd_g4 s).differentiableAt.differentiableWithinAt)
          fun s hs => by rw [(hd_g4 s).deriv]; exact hg3 s (le_of_lt (by rwa [interior_Ici] at hs))
      have h0 : g4 0 = 0 := by dsimp [g4]; simp
      rw [← h0]; exact hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    have h3 := hg3 x hx
    have h4 := hg4 x hx
    dsimp [g3, g4] at h3 h4
    constructor <;> linarith
  have h := h_chain (1 / 5 : ℝ) (by norm_num)
  constructor <;> linarith [h.1, h.2]

/-- Two-piece `L²` score bounds at `r = 4 / 5` on any interval `a..b` (`a ≤ b`):
`∫_a^b G_+(4/5, t)² / w_{4/5}(t) dt ≤ 511 / 500` and `∫_a^b G_-(4/5, t)² / w_{4/5}(t) dt ≤ 1 / 8`. -/
theorem integral_laplaceScore_four_fifths_le {a b : ℝ} (_hab : a ≤ b) :
    (∫ t in a..b, laplaceGPlus (4 / 5) t ^ 2 / laplaceBox1D (4 / 5) t) ≤ (513 / 500 : ℝ) ∧
      (∫ t in a..b, laplaceGMinus (4 / 5) t ^ 2 / laplaceBox1D (4 / 5) t) ≤ (127 / 1000 : ℝ) := by
  let r : ℝ := 4 / 5
  have hr : 0 < r := by dsimp [r]; norm_num
  let q : ℝ := Real.exp (-(1 / 5 : ℝ))
  rcases exp_neg_one_fifth_bounds with ⟨hq_lo, hq_hi⟩
  change (307 / 375 : ℝ) ≤ q at hq_lo
  change q ≤ (12281 / 15000 : ℝ) at hq_hi
  have hq_nn : 0 ≤ q := le_trans (by norm_num) hq_lo
  have hq_pow : ∀ n : ℕ, q ^ n = Real.exp (-(n : ℝ) / 5) := fun n => by
    dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring
  let A := max (1 : ℝ) (max (-a) b)
  have hA_half : 1 / 2 ≤ A := le_trans (by norm_num) (le_max_left _ _)
  have haA : -A ≤ a := by
    have : -a ≤ A := le_trans (le_max_left _ _) (le_max_right _ _); linarith
  have hbA : b ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  have henlarge : ∀ {F : ℝ → ℝ}, Continuous F → (∀ t, 0 ≤ F t) → (∀ t, F (-t) = F t) →
      (∫ t in a..b, F t) ≤
        2 * ((∫ t in (0 : ℝ)..(1 / 4 : ℝ), F t) +
          ((∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ), F t) + (∫ t in (1 / 2 : ℝ)..A, F t))) := by
    intro F hFc hFnn hFeven
    have h1 : (∫ t in a..b, F t) ≤ ∫ t in (-A)..A, F t := by
      have hsp : ∫ t in (-A)..A, F t =
          (∫ t in (-A)..a, F t) + ((∫ t in a..b, F t) + (∫ t in b..A, F t)) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable (-A) a) (hFc.intervalIntegrable a A),
            ← intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable a b) (hFc.intervalIntegrable b A)]
      have hi1 : 0 ≤ ∫ t in (-A)..a, F t := integral_nonneg haA fun t _ => hFnn t
      have hi2 : 0 ≤ ∫ t in b..A, F t := integral_nonneg hbA fun t _ => hFnn t
      linarith
    have h2 : ∫ t in (-A)..A, F t = 2 * ∫ t in (0 : ℝ)..A, F t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (hFc.intervalIntegrable (-A) 0) (hFc.intervalIntegrable 0 A)]
      have hneg := intervalIntegral.integral_comp_neg F (a := (0 : ℝ)) (b := A)
      simp only [neg_zero, hFeven] at hneg
      linarith
    have h3 : ∫ t in (0 : ℝ)..A, F t =
        (∫ t in (0 : ℝ)..(1 / 4 : ℝ), F t) +
          ((∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ), F t) + (∫ t in (1 / 2 : ℝ)..A, F t)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
            (hFc.intervalIntegrable 0 (1 / 4)) (hFc.intervalIntegrable (1 / 4) A),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hFc.intervalIntegrable (1 / 4) (1 / 2)) (hFc.intervalIntegrable (1 / 2) A)]
    linarith
  have hcosh_mono : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      Real.exp (r * s) + Real.exp (-r * s) ≤ Real.exp (r * t) + Real.exp (-r * t) := by
    intro s t hs hst
    have hdiff : (Real.exp (r * t) + Real.exp (-r * t)) - (Real.exp (r * s) + Real.exp (-r * s)) =
        (Real.exp (r * t) - Real.exp (r * s)) * (1 - Real.exp (-r * (t + s))) := by
      have e1 : Real.exp (r * t) * Real.exp (-r * (t + s)) = Real.exp (-r * s) := by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (r * s) * Real.exp (-r * (t + s)) = Real.exp (-r * t) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hp1 : 0 ≤ Real.exp (r * t) - Real.exp (r * s) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
    have hp2 : 0 ≤ 1 - Real.exp (-r * (t + s)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    nlinarith
  let w1_lo : ℝ := 1 - (q + q ^ 3) / 2
  let w2_lo : ℝ := (1 - q ^ 4) / 2
  have hw1_pos : 0 < w1_lo := by
    dsimp [w1_lo]
    have hq3 : q ^ 3 ≤ (12281 / 15000 : ℝ) ^ 3 := pow_le_pow_left₀ hq_nn hq_hi 3
    have hnum : (12281 / 15000 : ℝ) + (12281 / 15000 : ℝ) ^ 3 < 2 := by norm_num
    linarith
  have hw2_pos : 0 < w2_lo := by
    dsimp [w2_lo]
    have hq4 : q ^ 4 ≤ (12281 / 15000 : ℝ) ^ 4 := pow_le_pow_left₀ hq_nn hq_hi 4
    have hnum : (12281 / 15000 : ℝ) ^ 4 < 1 := by norm_num
    linarith
  have hw_on_1 : ∀ t ∈ Icc (0 : ℝ) (1 / 4 : ℝ), w1_lo ≤ laplaceBox1D r t := by
    intro t ht
    rw [laplaceBox1D_closed_mid hr (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    have hc := hcosh_mono ht.1 ht.2
    have hmul := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.exp (-r / 2))
    have heq : (1 / 2 : ℝ) * Real.exp (-r / 2) * (Real.exp (r * (1 / 4)) + Real.exp (-r * (1 / 4))) =
        (q + q ^ 3) / 2 := by
      rw [hq_pow 3]; dsimp [q, r]
      rw [mul_add, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      have e1 : Real.exp (-(4 / 5 : ℝ) / 2 + 4 / 5 * (1 / 4)) = Real.exp (-(1 / 5 : ℝ)) := by congr 1; norm_num
      have e2 : Real.exp (-(4 / 5 : ℝ) / 2 + -(4 / 5) * (1 / 4)) = Real.exp (-((3 : ℕ) : ℝ) / 5) := by congr 1; norm_num
      rw [e1, e2]; dsimp [q]; ring
    dsimp [w1_lo]; linarith
  have hw_on_2 : ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2 : ℝ), w2_lo ≤ laplaceBox1D r t := by
    intro t ht
    rw [laplaceBox1D_closed_mid hr (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)]
    have hc := hcosh_mono (by linarith [ht.1] : (0 : ℝ) ≤ t) ht.2
    have hmul := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (1 / 2 : ℝ) * Real.exp (-r / 2))
    have heq : (1 / 2 : ℝ) * Real.exp (-r / 2) * (Real.exp (r * (1 / 2)) + Real.exp (-r * (1 / 2))) =
        (1 + q ^ 4) / 2 := by
      rw [hq_pow 4]; dsimp [r]
      rw [mul_add, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      have e1 : Real.exp (-(4 / 5 : ℝ) / 2 + 4 / 5 * (1 / 2)) = 1 := by
        rw [show -(4 / 5 : ℝ) / 2 + 4 / 5 * (1 / 2) = 0 by norm_num, Real.exp_zero]
      have e2 : Real.exp (-(4 / 5 : ℝ) / 2 + -(4 / 5) * (1 / 2)) = Real.exp (-((4 : ℕ) : ℝ) / 5) := by congr 1; norm_num
      rw [e1, e2]; ring_nf
    dsimp [w2_lo]; linarith
  have hGp_mid : ∀ t ∈ Icc (0 : ℝ) (1 / 2 : ℝ),
      laplaceGPlus r t = (r / 4) * Real.exp (-r / 2) * (Real.exp (r * t) + Real.exp (-r * t)) := by
    intro t ht; unfold laplaceGPlus laplaceDensity
    rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonneg (by linarith [ht.1])]
    have e1 : Real.exp (-r * -(t - 1 / 2)) = Real.exp (-r / 2) * Real.exp (r * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-r * (t + 1 / 2)) = Real.exp (-r / 2) * Real.exp (-r * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2]; ring
  have hGm_mid : ∀ t ∈ Icc (0 : ℝ) (1 / 2 : ℝ),
      laplaceGMinus r t = (r / 4) * Real.exp (-r / 2) * (Real.exp (r * t) - Real.exp (-r * t)) := by
    intro t ht; unfold laplaceGMinus laplaceDensity
    rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonneg (by linarith [ht.1])]
    have e1 : Real.exp (-r * -(t - 1 / 2)) = Real.exp (-r / 2) * Real.exp (r * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-r * (t + 1 / 2)) = Real.exp (-r / 2) * Real.exp (-r * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2]; ring
  have hint_sq : ∀ (sgn : ℝ), sgn ^ 2 = 1 → ∀ (c₁ c₂ : ℝ),
      (∫ t in c₁..c₂,
        ((r / 4) * Real.exp (-r / 2) * (Real.exp (r * t) + sgn * Real.exp (-r * t))) ^ 2) =
      (r ^ 2 / 16) * Real.exp (-r) *
        (2 * sgn * (c₂ - c₁) +
          ((Real.exp (2 * r * c₂) - Real.exp (-2 * r * c₂)) -
            (Real.exp (2 * r * c₁) - Real.exp (-2 * r * c₁))) / (2 * r)) := by
    intro sgn hsgn c₁ c₂
    have hrew : (fun t : ℝ =>
        ((r / 4) * Real.exp (-r / 2) * (Real.exp (r * t) + sgn * Real.exp (-r * t))) ^ 2) =
        fun t : ℝ => (r ^ 2 / 16) * Real.exp (-r) *
          (2 * sgn + (Real.exp (2 * r * t) + Real.exp (-2 * r * t))) := by
      funext t
      have e1 : Real.exp (-r / 2) ^ 2 = Real.exp (-r) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (r * t) ^ 2 = Real.exp (2 * r * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have e3 : Real.exp (-r * t) ^ 2 = Real.exp (-2 * r * t) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have e4 : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
        rw [← Real.exp_add, show r * t + -r * t = 0 by ring, Real.exp_zero]
      calc ((r / 4) * Real.exp (-r / 2) * (Real.exp (r * t) + sgn * Real.exp (-r * t))) ^ 2
          = (r ^ 2 / 16) * Real.exp (-r / 2) ^ 2 *
              (Real.exp (r * t) ^ 2 + 2 * sgn * (Real.exp (r * t) * Real.exp (-r * t)) +
                sgn ^ 2 * Real.exp (-r * t) ^ 2) := by ring
        _ = _ := by rw [e1, e2, e3, e4, hsgn]; ring
    rw [hrew]
    let Fs (t : ℝ) : ℝ :=
      (r ^ 2 / 16) * Real.exp (-r) *
        (2 * sgn * t + (Real.exp (2 * r * t) - Real.exp (-2 * r * t)) / (2 * r))
    have hds : ∀ t ∈ uIcc c₁ c₂,
        HasDerivAt Fs ((r ^ 2 / 16) * Real.exp (-r) *
          (2 * sgn + (Real.exp (2 * r * t) + Real.exp (-2 * r * t)))) t := by
      intro t _
      have hd1 := ((hasDerivAt_id' t).const_mul (2 * r)).exp
      have hd2 := ((hasDerivAt_id' t).const_mul (-2 * r)).exp
      have hd := (((hasDerivAt_id' t).const_mul (2 * sgn)).add
        ((hd1.sub hd2).div_const (2 * r))).const_mul ((r ^ 2 / 16) * Real.exp (-r))
      refine hd.congr_deriv ?_
      have hr_ne : r ≠ 0 := ne_of_gt hr
      field_simp [hr_ne]; ring
    rw [integral_eq_sub_of_hasDerivAt hds
      ((continuous_const.mul (continuous_const.add
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _)]
    dsimp [Fs]; ring
  have htail_Gp : 2 * (∫ t in (1 / 2 : ℝ)..A, laplaceGPlus r t ^ 2 / laplaceBox1D r t) ≤
      (r / 4) * (1 + q ^ 4) ^ 2 / (1 - q ^ 4) := by
    have hq4 : q ^ 4 = Real.exp (-r) := by
      rw [hq_pow 4]; dsimp [r]; congr 1; norm_num
    have h1mq4 : 0 < 1 - q ^ 4 := by dsimp [w2_lo] at hw2_pos; linarith
    have hcongr : (∫ t in (1 / 2 : ℝ)..A, laplaceGPlus r t ^ 2 / laplaceBox1D r t) =
        ∫ t in (1 / 2 : ℝ)..A,
          ((r ^ 2 / 8) * ((Real.exp (r / 2) + Real.exp (-r / 2)) ^ 2 /
            (Real.exp (r / 2) - Real.exp (-r / 2)))) * Real.exp (-r * t) := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le hA_half] at ht
      rw [laplaceBox1D_closed_pos hr ht.1]
      have hgp : laplaceGPlus r t =
          (r / 4) * (Real.exp (r / 2) + Real.exp (-r / 2)) * Real.exp (-r * t) := by
        unfold laplaceGPlus laplaceDensity
        rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith [ht.1])]
        have e1 : Real.exp (-r * (t - 1 / 2)) = Real.exp (r / 2) * Real.exp (-r * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (-r * (t + 1 / 2)) = Real.exp (-r / 2) * Real.exp (-r * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e1, e2]; ring
      rw [hgp]
      have hsub_ne : Real.exp (r / 2) - Real.exp (-r / 2) ≠ 0 :=
        ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      have hexp_ne : Real.exp (-r * t) ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp [hsub_ne, hexp_ne]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    let Ft (t : ℝ) : ℝ := -(1 / r) * Real.exp (-r * t)
    have hdt : ∀ t ∈ uIcc (1 / 2 : ℝ) A, HasDerivAt Ft (Real.exp (-r * t)) t := by
      intro t _
      have hd := (((hasDerivAt_id' t).const_mul (-r)).exp).const_mul (-(1 / r))
      refine hd.congr_deriv ?_; have hr_ne : r ≠ 0 := ne_of_gt hr; field_simp [hr_ne]
    rw [integral_eq_sub_of_hasDerivAt hdt
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    dsimp [Ft]
    have hle_ep : -(1 / r) * Real.exp (-r * A) - -(1 / r) * Real.exp (-r * (1 / 2)) ≤
        (1 / r) * Real.exp (-r / 2) := by
      have : 0 ≤ (1 / r) * Real.exp (-r * A) := by positivity
      rw [show -r * (1 / 2) = -r / 2 by ring]; linarith
    have hcoef_nn : 0 ≤ (r ^ 2 / 8) * ((Real.exp (r / 2) + Real.exp (-r / 2)) ^ 2 /
        (Real.exp (r / 2) - Real.exp (-r / 2))) := by
      have : 0 < Real.exp (r / 2) - Real.exp (-r / 2) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
      positivity
    have h1 := mul_le_mul_of_nonneg_left hle_ep hcoef_nn
    have hsimp : 2 * (((r ^ 2 / 8) * ((Real.exp (r / 2) + Real.exp (-r / 2)) ^ 2 /
        (Real.exp (r / 2) - Real.exp (-r / 2)))) * ((1 / r) * Real.exp (-r / 2))) =
        (r / 4) * (1 + q ^ 4) ^ 2 / (1 - q ^ 4) := by
      rw [hq4]
      have ep : Real.exp (r / 2) * Real.exp (-r / 2) = 1 := by
        rw [← Real.exp_add, show r / 2 + -r / 2 = 0 by ring, Real.exp_zero]
      have em : Real.exp (-r / 2) * Real.exp (-r / 2) = Real.exp (-r) := by
        rw [← Real.exp_add]; congr 1; ring
      have hadd : (Real.exp (r / 2) + Real.exp (-r / 2)) * Real.exp (-r / 2) = 1 + Real.exp (-r) := by
        rw [add_mul, ep, em]
      have hsub : (Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (-r / 2) = 1 - Real.exp (-r) := by
        rw [sub_mul, ep, em]
      have hsub1_ne : Real.exp (r / 2) - Real.exp (-r / 2) ≠ 0 :=
        ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      have hr_ne : r ≠ 0 := ne_of_gt hr
      have hnum : (Real.exp (r / 2) + Real.exp (-r / 2)) ^ 2 * Real.exp (-r / 2) ^ 2 =
          (1 + Real.exp (-r)) ^ 2 := by rw [← mul_pow, hadd]
      have henh : Real.exp (-r / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
      calc 2 * (((r ^ 2 / 8) * ((Real.exp (r / 2) + Real.exp (-r / 2)) ^ 2 /
              (Real.exp (r / 2) - Real.exp (-r / 2)))) * ((1 / r) * Real.exp (-r / 2)))
          = (r / 4) * (((Real.exp (r / 2) + Real.exp (-r / 2)) ^ 2 * Real.exp (-r / 2) ^ 2) /
              (((Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (-r / 2)))) := by
              field_simp [hsub1_ne, hr_ne, henh]; ring
        _ = (r / 4) * (1 + Real.exp (-r)) ^ 2 / (1 - Real.exp (-r)) := by
              rw [hnum, hsub]; ring
    linarith
  have htail_Gm : 2 * (∫ t in (1 / 2 : ℝ)..A, laplaceGMinus r t ^ 2 / laplaceBox1D r t) ≤
      (r / 4) * (1 - q ^ 4) := by
    have hq4 : q ^ 4 = Real.exp (-r) := by
      rw [hq_pow 4]; dsimp [r]; congr 1; norm_num
    have hcongr : (∫ t in (1 / 2 : ℝ)..A, laplaceGMinus r t ^ 2 / laplaceBox1D r t) =
        ∫ t in (1 / 2 : ℝ)..A,
          ((r ^ 2 / 8) * (Real.exp (r / 2) - Real.exp (-r / 2))) * Real.exp (-r * t) := by
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le hA_half] at ht
      rw [laplaceBox1D_closed_pos hr ht.1]
      have hgm : laplaceGMinus r t =
          (r / 4) * (Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (-r * t) := by
        unfold laplaceGMinus laplaceDensity
        rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith [ht.1])]
        have e1 : Real.exp (-r * (t - 1 / 2)) = Real.exp (r / 2) * Real.exp (-r * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have e2 : Real.exp (-r * (t + 1 / 2)) = Real.exp (-r / 2) * Real.exp (-r * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e1, e2]; ring
      rw [hgm]
      have hsub_ne : Real.exp (r / 2) - Real.exp (-r / 2) ≠ 0 :=
        ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      have hexp_ne : Real.exp (-r * t) ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp [hsub_ne, hexp_ne]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    let Ft (t : ℝ) : ℝ := -(1 / r) * Real.exp (-r * t)
    have hdt : ∀ t ∈ uIcc (1 / 2 : ℝ) A, HasDerivAt Ft (Real.exp (-r * t)) t := by
      intro t _
      have hd := (((hasDerivAt_id' t).const_mul (-r)).exp).const_mul (-(1 / r))
      refine hd.congr_deriv ?_; have hr_ne : r ≠ 0 := ne_of_gt hr; field_simp [hr_ne]
    rw [integral_eq_sub_of_hasDerivAt hdt
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    dsimp [Ft]
    have hle_ep : -(1 / r) * Real.exp (-r * A) - -(1 / r) * Real.exp (-r * (1 / 2)) ≤
        (1 / r) * Real.exp (-r / 2) := by
      have : 0 ≤ (1 / r) * Real.exp (-r * A) := by positivity
      rw [show -r * (1 / 2) = -r / 2 by ring]; linarith
    have hcoef_nn : 0 ≤ (r ^ 2 / 8) * (Real.exp (r / 2) - Real.exp (-r / 2)) := by
      have : 0 < Real.exp (r / 2) - Real.exp (-r / 2) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
      positivity
    have h1 := mul_le_mul_of_nonneg_left hle_ep hcoef_nn
    have hsimp : 2 * (((r ^ 2 / 8) * (Real.exp (r / 2) - Real.exp (-r / 2))) *
        ((1 / r) * Real.exp (-r / 2))) = (r / 4) * (1 - q ^ 4) := by
      rw [hq4]
      have ep : Real.exp (r / 2) * Real.exp (-r / 2) = 1 := by
        rw [← Real.exp_add, show r / 2 + -r / 2 = 0 by ring, Real.exp_zero]
      have em : Real.exp (-r / 2) * Real.exp (-r / 2) = Real.exp (-r) := by
        rw [← Real.exp_add]; congr 1; ring
      have hr_ne : r ≠ 0 := ne_of_gt hr
      calc 2 * (((r ^ 2 / 8) * (Real.exp (r / 2) - Real.exp (-r / 2))) * ((1 / r) * Real.exp (-r / 2)))
          = (r / 4) * (Real.exp (r / 2) * Real.exp (-r / 2) - Real.exp (-r / 2) * Real.exp (-r / 2)) := by
              field_simp [hr_ne]; ring
        _ = (r / 4) * (1 - Real.exp (-r)) := by rw [ep, em]
    linarith
  have hexp_q : Real.exp (-r) = q ^ 4 ∧
      Real.exp (-r) * (Real.exp (2 * r * (1 / 4)) - Real.exp (-2 * r * (1 / 4))) = q ^ 2 - q ^ 6 ∧
      Real.exp (-r) * (Real.exp (2 * r * (1 / 2)) - Real.exp (-2 * r * (1 / 2))) = 1 - q ^ 8 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hq_pow 4]; dsimp [r]; congr 1; norm_num
    · rw [mul_sub, ← Real.exp_add, ← Real.exp_add, hq_pow 2, hq_pow 6]
      dsimp [r]; congr 2 <;> norm_num
    · rw [mul_sub, ← Real.exp_add, ← Real.exp_add, hq_pow 8]
      dsimp [r]
      rw [show -(4 / 5 : ℝ) + 2 * (4 / 5) * (1 / 2) = 0 by ring, Real.exp_zero]
      congr 2; norm_num
  have hmid_eval : ∀ (sgn : ℝ), sgn ^ 2 = 1 →
      2 * (∫ t in (0 : ℝ)..(1 / 4 : ℝ),
        ((r / 4) * Real.exp (-r / 2) * (Real.exp (r * t) + sgn * Real.exp (-r * t))) ^ 2) =
        sgn * (r ^ 2 / 16) * q ^ 4 + (r / 16) * (q ^ 2 - q ^ 6) ∧
      2 * (∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ),
        ((r / 4) * Real.exp (-r / 2) * (Real.exp (r * t) + sgn * Real.exp (-r * t))) ^ 2) =
        sgn * (r ^ 2 / 16) * q ^ 4 + (r / 16) * (1 - q ^ 2 + q ^ 6 - q ^ 8) := by
    intro sgn hsgn
    have hr_ne : r ≠ 0 := ne_of_gt hr
    constructor
    · rw [hint_sq sgn hsgn 0 (1 / 4)]
      simp only [mul_zero, Real.exp_zero, sub_self, sub_zero]
      calc 2 * ((r ^ 2 / 16) * Real.exp (-r) *
              (2 * sgn * (1 / 4) +
                (Real.exp (2 * r * (1 / 4)) - Real.exp (-2 * r * (1 / 4))) / (2 * r)))
          = sgn * (r ^ 2 / 16) * Real.exp (-r) +
              (r / 16) * (Real.exp (-r) * (Real.exp (2 * r * (1 / 4)) - Real.exp (-2 * r * (1 / 4)))) := by
              field_simp [hr_ne]; ring
        _ = _ := by rw [hexp_q.2.1, hexp_q.1]
    · rw [hint_sq sgn hsgn (1 / 4) (1 / 2)]
      calc 2 * ((r ^ 2 / 16) * Real.exp (-r) *
              (2 * sgn * (1 / 2 - 1 / 4) +
                ((Real.exp (2 * r * (1 / 2)) - Real.exp (-2 * r * (1 / 2))) -
                  (Real.exp (2 * r * (1 / 4)) - Real.exp (-2 * r * (1 / 4)))) / (2 * r)))
          = sgn * (r ^ 2 / 16) * Real.exp (-r) +
              (r / 16) * ((Real.exp (-r) * (Real.exp (2 * r * (1 / 2)) - Real.exp (-2 * r * (1 / 2)))) -
                (Real.exp (-r) * (Real.exp (2 * r * (1 / 4)) - Real.exp (-2 * r * (1 / 4))))) := by
              field_simp [hr_ne]; ring
        _ = _ := by rw [hexp_q.2.1, hexp_q.2.2, hexp_q.1]; ring
  have hq_hi3 : q ≤ 819 / 1000 := le_trans hq_hi (by norm_num)
  have hq2_lo : (669 / 1000 : ℝ) ≤ q ^ 2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq_lo 2)
  have hq2_hi : q ^ 2 ≤ (671 / 1000 : ℝ) :=
    le_trans (pow_le_pow_left₀ hq_nn hq_hi 2) (by norm_num)
  have hq3_hi : q ^ 3 ≤ (550 / 1000 : ℝ) :=
    le_trans (pow_le_pow_left₀ hq_nn hq_hi 3) (by norm_num)
  have hq4_lo : (447 / 1000 : ℝ) ≤ q ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq_lo 4)
  have hq4_hi : q ^ 4 ≤ (450 / 1000 : ℝ) :=
    le_trans (pow_le_pow_left₀ hq_nn hq_hi 4) (by norm_num)
  have hq6_lo : (299 / 1000 : ℝ) ≤ q ^ 6 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq_lo 6)
  have hq6_hi : q ^ 6 ≤ (302 / 1000 : ℝ) :=
    le_trans (pow_le_pow_left₀ hq_nn hq_hi 6) (by norm_num)
  have hq8_lo : (200 / 1000 : ℝ) ≤ q ^ 8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hq_lo 8)
  have hw1_ge : (3155 / 10000 : ℝ) ≤ w1_lo := by
    change (3155 / 10000 : ℝ) ≤ 1 - (q + q ^ 3) / 2
    linarith
  have hw2_ge : (275 / 1000 : ℝ) ≤ w2_lo := by
    change (275 / 1000 : ℝ) ≤ (1 - q ^ 4) / 2
    linarith
  constructor
  · have hcFp : Continuous (fun t => laplaceGPlus r t ^ 2 / laplaceBox1D r t) :=
      ((continuous_laplaceGPlus r).pow 2).div (continuous_laplaceBox1D r)
        fun t => ne_of_gt (laplaceBox1D_pos hr t)
    have hsplit := henlarge hcFp (fun t => div_nonneg (sq_nonneg _) (le_of_lt (laplaceBox1D_pos hr t)))
      (fun t => by rw [laplaceGPlus_even, laplaceBox1D_even hr])
    have hp1 : 2 * (∫ t in (0 : ℝ)..(1 / 4 : ℝ), laplaceGPlus r t ^ 2 / laplaceBox1D r t) ≤
        ((r ^ 2 / 16) * q ^ 4 + (r / 16) * (q ^ 2 - q ^ 6)) / w1_lo := by
      have hm : (∫ t in (0 : ℝ)..(1 / 4 : ℝ), laplaceGPlus r t ^ 2 / laplaceBox1D r t) ≤
          ∫ t in (0 : ℝ)..(1 / 4 : ℝ),
            ((r / 4) * Real.exp (-r / 2) * (Real.exp (r * t) + 1 * Real.exp (-r * t))) ^ 2 / w1_lo := by
        refine integral_mono_on (by norm_num) (hcFp.intervalIntegrable _ _)
          ((((continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
            (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).pow 2).div_const
              w1_lo).intervalIntegrable _ _) fun t ht => ?_
        rw [hGp_mid t ⟨ht.1, le_trans ht.2 (by norm_num)⟩, one_mul]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hw1_pos (hw_on_1 t ht)
      rw [intervalIntegral.integral_div] at hm
      have hev := (hmid_eval 1 (by norm_num)).1
      rw [one_mul] at hev
      have h2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)
      rw [← mul_div_assoc, hev] at h2
      exact h2
    have hp2 : 2 * (∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ), laplaceGPlus r t ^ 2 / laplaceBox1D r t) ≤
        ((r ^ 2 / 16) * q ^ 4 + (r / 16) * (1 - q ^ 2 + q ^ 6 - q ^ 8)) / w2_lo := by
      have hm : (∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ), laplaceGPlus r t ^ 2 / laplaceBox1D r t) ≤
          ∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ),
            ((r / 4) * Real.exp (-r / 2) * (Real.exp (r * t) + 1 * Real.exp (-r * t))) ^ 2 / w2_lo := by
        refine integral_mono_on (by norm_num) (hcFp.intervalIntegrable _ _)
          ((((continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
            (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).pow 2).div_const
              w2_lo).intervalIntegrable _ _) fun t ht => ?_
        rw [hGp_mid t ⟨le_trans (by norm_num) ht.1, ht.2⟩, one_mul]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hw2_pos (hw_on_2 t ht)
      rw [intervalIntegral.integral_div] at hm
      have hev := (hmid_eval 1 (by norm_num)).2
      rw [one_mul] at hev
      have h2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)
      rw [← mul_div_assoc, hev] at h2
      exact h2
    have hrat1 : ((r ^ 2 / 16) * q ^ 4 + (r / 16) * (q ^ 2 - q ^ 6)) / w1_lo ≤
        ((4 / 5 : ℝ) ^ 2 / 16 * (450 / 1000) + (4 / 5) / 16 * (671 / 1000 - 299 / 1000)) / (3155 / 10000) := by
      refine div_le_div₀ (by norm_num) ?_ (by norm_num) hw1_ge
      have hnum : (r ^ 2 / 16) * q ^ 4 + (r / 16) * (q ^ 2 - q ^ 6) =
          (1 / 25 : ℝ) * q ^ 4 + (1 / 20 : ℝ) * q ^ 2 - (1 / 20 : ℝ) * q ^ 6 := by dsimp [r]; ring
      have hrhs_n : (4 / 5 : ℝ) ^ 2 / 16 * (450 / 1000) + (4 / 5) / 16 * (671 / 1000 - 299 / 1000) =
          (1 / 25 : ℝ) * (450 / 1000) + (1 / 20 : ℝ) * (671 / 1000) - (1 / 20 : ℝ) * (299 / 1000) := by norm_num
      rw [hnum, hrhs_n]
      linarith only [hq4_hi, hq2_hi, hq6_lo]
    have hrat2 : ((r ^ 2 / 16) * q ^ 4 + (r / 16) * (1 - q ^ 2 + q ^ 6 - q ^ 8)) / w2_lo ≤
        ((4 / 5 : ℝ) ^ 2 / 16 * (450 / 1000) + (4 / 5) / 16 * (1 - 669 / 1000 + 302 / 1000 - 200 / 1000)) / (275 / 1000) := by
      refine div_le_div₀ (by norm_num) ?_ (by norm_num) hw2_ge
      have hnum : (r ^ 2 / 16) * q ^ 4 + (r / 16) * (1 - q ^ 2 + q ^ 6 - q ^ 8) =
          (1 / 25 : ℝ) * q ^ 4 + (1 / 20 : ℝ) - (1 / 20 : ℝ) * q ^ 2 + (1 / 20 : ℝ) * q ^ 6 - (1 / 20 : ℝ) * q ^ 8 := by dsimp [r]; ring
      have hrhs_n : (4 / 5 : ℝ) ^ 2 / 16 * (450 / 1000) + (4 / 5) / 16 * (1 - 669 / 1000 + 302 / 1000 - 200 / 1000) =
          (1 / 25 : ℝ) * (450 / 1000) + (1 / 20 : ℝ) - (1 / 20 : ℝ) * (669 / 1000) + (1 / 20 : ℝ) * (302 / 1000) - (1 / 20 : ℝ) * (200 / 1000) := by norm_num
      rw [hnum, hrhs_n]
      linarith only [hq4_hi, hq2_lo, hq6_hi, hq8_lo]
    have hrat3 : (r / 4) * (1 + q ^ 4) ^ 2 / (1 - q ^ 4) ≤
        ((4 / 5 : ℝ) / 4) * (1 + 450 / 1000) ^ 2 / (1 - 450 / 1000) := by
      refine div_le_div₀ (by norm_num) ?_ (by norm_num) (by linarith only [hq4_hi])
      change ((4 / 5 : ℝ) / 4) * (1 + q ^ 4) ^ 2 ≤ _
      have hsq : (1 + q ^ 4) ^ 2 ≤ (1 + (450 / 1000 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hq4_hi]) 2
      linarith only [hsq]
    have hnum_sum :
        ((4 / 5 : ℝ) ^ 2 / 16 * (450 / 1000) + (4 / 5) / 16 * (671 / 1000 - 299 / 1000)) / (3155 / 10000) +
        ((4 / 5 : ℝ) ^ 2 / 16 * (450 / 1000) + (4 / 5) / 16 * (1 - 669 / 1000 + 302 / 1000 - 200 / 1000)) / (275 / 1000) +
        ((4 / 5 : ℝ) / 4) * (1 + 450 / 1000) ^ 2 / (1 - 450 / 1000) ≤ (513 / 500 : ℝ) := by
      norm_num
    change (∫ t in a..b, laplaceGPlus r t ^ 2 / laplaceBox1D r t) ≤ 513 / 500
    linarith only [hsplit, hp1, hp2, htail_Gp, hrat1, hrat2, hrat3, hnum_sum]
  · have hcFm : Continuous (fun t => laplaceGMinus r t ^ 2 / laplaceBox1D r t) :=
      ((continuous_laplaceGMinus r).pow 2).div (continuous_laplaceBox1D r)
        fun t => ne_of_gt (laplaceBox1D_pos hr t)
    have hsplit := henlarge hcFm (fun t => div_nonneg (sq_nonneg _) (le_of_lt (laplaceBox1D_pos hr t)))
      (fun t => by rw [laplaceGMinus_odd, neg_sq, laplaceBox1D_even hr])
    have hm1 : 2 * (∫ t in (0 : ℝ)..(1 / 4 : ℝ), laplaceGMinus r t ^ 2 / laplaceBox1D r t) ≤
        ((-1) * (r ^ 2 / 16) * q ^ 4 + (r / 16) * (q ^ 2 - q ^ 6)) / w1_lo := by
      have hm : (∫ t in (0 : ℝ)..(1 / 4 : ℝ), laplaceGMinus r t ^ 2 / laplaceBox1D r t) ≤
          ∫ t in (0 : ℝ)..(1 / 4 : ℝ),
            ((r / 4) * Real.exp (-r / 2) * (Real.exp (r * t) + (-1) * Real.exp (-r * t))) ^ 2 / w1_lo := by
        refine integral_mono_on (by norm_num) (hcFm.intervalIntegrable _ _)
          ((((continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
            (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).pow 2).div_const
              w1_lo).intervalIntegrable _ _) fun t ht => ?_
        have hrew : laplaceGMinus r t =
            (r / 4) * Real.exp (-r / 2) * (Real.exp (r * t) + (-1) * Real.exp (-r * t)) := by
          rw [hGm_mid t ⟨ht.1, le_trans ht.2 (by norm_num)⟩]; ring
        rw [hrew]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hw1_pos (hw_on_1 t ht)
      rw [intervalIntegral.integral_div] at hm
      have hev := (hmid_eval (-1) (by norm_num)).1
      have h2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)
      rw [← mul_div_assoc, hev] at h2
      exact h2
    have hm2 : 2 * (∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ), laplaceGMinus r t ^ 2 / laplaceBox1D r t) ≤
        ((-1) * (r ^ 2 / 16) * q ^ 4 + (r / 16) * (1 - q ^ 2 + q ^ 6 - q ^ 8)) / w2_lo := by
      have hm : (∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ), laplaceGMinus r t ^ 2 / laplaceBox1D r t) ≤
          ∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ),
            ((r / 4) * Real.exp (-r / 2) * (Real.exp (r * t) + (-1) * Real.exp (-r * t))) ^ 2 / w2_lo := by
        refine integral_mono_on (by norm_num) (hcFm.intervalIntegrable _ _)
          ((((continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
            (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))))).pow 2).div_const
              w2_lo).intervalIntegrable _ _) fun t ht => ?_
        have hrew : laplaceGMinus r t =
            (r / 4) * Real.exp (-r / 2) * (Real.exp (r * t) + (-1) * Real.exp (-r * t)) := by
          rw [hGm_mid t ⟨le_trans (by norm_num) ht.1, ht.2⟩]; ring
        rw [hrew]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hw2_pos (hw_on_2 t ht)
      rw [intervalIntegral.integral_div] at hm
      have hev := (hmid_eval (-1) (by norm_num)).2
      have h2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)
      rw [← mul_div_assoc, hev] at h2
      exact h2
    have hrat1 : ((-1) * (r ^ 2 / 16) * q ^ 4 + (r / 16) * (q ^ 2 - q ^ 6)) / w1_lo ≤
        ((-1 : ℝ) * ((4 / 5) ^ 2 / 16) * (447 / 1000) + (4 / 5) / 16 * (671 / 1000 - 299 / 1000)) / (3155 / 10000) := by
      refine div_le_div₀ (by norm_num) ?_ (by norm_num) hw1_ge
      have hnum : (-1) * (r ^ 2 / 16) * q ^ 4 + (r / 16) * (q ^ 2 - q ^ 6) =
          -(1 / 25 : ℝ) * q ^ 4 + (1 / 20 : ℝ) * q ^ 2 - (1 / 20 : ℝ) * q ^ 6 := by dsimp [r]; ring
      have hrhs_n : (-1 : ℝ) * ((4 / 5) ^ 2 / 16) * (447 / 1000) + (4 / 5) / 16 * (671 / 1000 - 299 / 1000) =
          -(1 / 25 : ℝ) * (447 / 1000) + (1 / 20 : ℝ) * (671 / 1000) - (1 / 20 : ℝ) * (299 / 1000) := by norm_num
      rw [hnum, hrhs_n]
      linarith only [hq4_lo, hq2_hi, hq6_lo]
    have hrat2 : ((-1) * (r ^ 2 / 16) * q ^ 4 + (r / 16) * (1 - q ^ 2 + q ^ 6 - q ^ 8)) / w2_lo ≤
        ((-1 : ℝ) * ((4 / 5) ^ 2 / 16) * (447 / 1000) + (4 / 5) / 16 * (1 - 669 / 1000 + 302 / 1000 - 200 / 1000)) / (275 / 1000) := by
      refine div_le_div₀ (by norm_num) ?_ (by norm_num) hw2_ge
      have hnum : (-1) * (r ^ 2 / 16) * q ^ 4 + (r / 16) * (1 - q ^ 2 + q ^ 6 - q ^ 8) =
          -(1 / 25 : ℝ) * q ^ 4 + (1 / 20 : ℝ) - (1 / 20 : ℝ) * q ^ 2 + (1 / 20 : ℝ) * q ^ 6 - (1 / 20 : ℝ) * q ^ 8 := by dsimp [r]; ring
      have hrhs_n : (-1 : ℝ) * ((4 / 5) ^ 2 / 16) * (447 / 1000) + (4 / 5) / 16 * (1 - 669 / 1000 + 302 / 1000 - 200 / 1000) =
          -(1 / 25 : ℝ) * (447 / 1000) + (1 / 20 : ℝ) - (1 / 20 : ℝ) * (669 / 1000) + (1 / 20 : ℝ) * (302 / 1000) - (1 / 20 : ℝ) * (200 / 1000) := by norm_num
      rw [hnum, hrhs_n]
      linarith only [hq4_lo, hq2_lo, hq6_hi, hq8_lo]
    have hrat3 : (r / 4) * (1 - q ^ 4) ≤ ((4 / 5 : ℝ) / 4) * (1 - 447 / 1000) := by
      have hnum : (r / 4) * (1 - q ^ 4) = (1 / 5 : ℝ) - (1 / 5 : ℝ) * q ^ 4 := by dsimp [r]; ring
      have hrhs_n : ((4 / 5 : ℝ) / 4) * (1 - 447 / 1000) = (1 / 5 : ℝ) - (1 / 5 : ℝ) * (447 / 1000) := by norm_num
      rw [hnum, hrhs_n]
      linarith only [hq4_lo]
    have hnum_sum :
        ((-1 : ℝ) * ((4 / 5) ^ 2 / 16) * (447 / 1000) + (4 / 5) / 16 * (671 / 1000 - 299 / 1000)) / (3155 / 10000) +
        ((-1 : ℝ) * ((4 / 5) ^ 2 / 16) * (447 / 1000) + (4 / 5) / 16 * (1 - 669 / 1000 + 302 / 1000 - 200 / 1000)) / (275 / 1000) +
        ((4 / 5 : ℝ) / 4) * (1 - 447 / 1000) ≤ (127 / 1000 : ℝ) := by
      norm_num
    change (∫ t in a..b, laplaceGMinus r t ^ 2 / laplaceBox1D r t) ≤ 127 / 1000
    linarith only [hsplit, hm1, hm2, htail_Gm, hrat1, hrat2, hrat3, hnum_sum]
/-! ### 4. One-Dimensional Pointwise and Integrated Variance Bounds -/

private theorem nat_geom_conv_sq_le {q C : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hC : 0 ≤ C)
    {P Q Δ : ℕ → ℝ} (hP : ∀ k, 0 ≤ P k) (hQ : ∀ l, 0 ≤ Q l)
    (hratio : ∀ k l : ℕ, l ≤ k → P k ≤ C * (q ^ 2) ^ (k - l) * Q l)
    (hsumQ : Summable (fun l : ℕ => Q l * Δ l ^ 2))
    (hsumP : Summable (fun k : ℕ => P k * (∑ l ∈ Finset.range (k + 1), Δ l) ^ 2)) :
    (∑' k : ℕ, P k * (∑ l ∈ Finset.range (k + 1), Δ l) ^ 2) ≤
      (C / (1 - q) ^ 2) * ∑' l : ℕ, Q l * Δ l ^ 2 := by
  have h1mq : 0 < 1 - q := by linarith
  have hgeom : ∀ M : ℕ, (∑ d ∈ Finset.range M, q ^ d) ≤ 1 / (1 - q) := by
    intro M
    have h := geom_sum_eq (ne_of_lt hq1) M
    have hle : (q ^ M - 1) / (q - 1) ≤ 1 / (1 - q) := by
      have h1 : (q ^ M - 1) / (q - 1) = (1 - q ^ M) / (1 - q) := by
        have hne1 : q - 1 ≠ 0 := by linarith
        have hne2 : 1 - q ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hq0) M]) (le_of_lt h1mq)
    linarith
  refine le_of_tendsto_of_tendsto hsumP.hasSum.tendsto_sum_nat tendsto_const_nhds ?_
  refine Eventually.of_forall fun M => ?_
  have hk_le : ∀ k : ℕ,
      P k * (∑ l ∈ Finset.range (k + 1), Δ l) ^ 2 ≤
        (C / (1 - q)) * ∑ l ∈ Finset.range (k + 1), q ^ (k - l) * (Q l * Δ l ^ 2) := by
    intro k
    have htri : (∑ l ∈ Finset.range (k + 1), Δ l) ^ 2 ≤
        (∑ l ∈ Finset.range (k + 1), |Δ l|) ^ 2 := by
      rw [sq_le_sq]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    have hmulP : P k * (∑ l ∈ Finset.range (k + 1), |Δ l|) ^ 2 ≤
        C * (∑ l ∈ Finset.range (k + 1), q ^ (k - l) * Real.sqrt (Q l) * |Δ l|) ^ 2 := by
      have h1 : Real.sqrt (P k) * (∑ l ∈ Finset.range (k + 1), |Δ l|) ≤
          Real.sqrt C * ∑ l ∈ Finset.range (k + 1), q ^ (k - l) * Real.sqrt (Q l) * |Δ l| := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun l hl => ?_
        have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hr_kl := hratio k l hlk
        have hsq_eq : C * (q ^ 2) ^ (k - l) * Q l = (Real.sqrt C * q ^ (k - l) * Real.sqrt (Q l)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt (hQ l)]; ring
        have hsqrt := Real.sqrt_le_sqrt (hr_kl.trans_eq hsq_eq)
        rw [Real.sqrt_sq (by positivity)] at hsqrt
        calc Real.sqrt (P k) * |Δ l|
            ≤ (Real.sqrt C * q ^ (k - l) * Real.sqrt (Q l)) * |Δ l| :=
              mul_le_mul_of_nonneg_right hsqrt (abs_nonneg _)
          _ = Real.sqrt C * (q ^ (k - l) * Real.sqrt (Q l) * |Δ l|) := by ring
      have hsq := pow_le_pow_left₀
        (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) h1 2
      rw [mul_pow, Real.sq_sqrt (hP k), mul_pow, Real.sq_sqrt hC] at hsq
      exact hsq
    have hcs : (∑ l ∈ Finset.range (k + 1), q ^ (k - l) * Real.sqrt (Q l) * |Δ l|) ^ 2 ≤
        (∑ l ∈ Finset.range (k + 1), q ^ (k - l)) *
          (∑ l ∈ Finset.range (k + 1), q ^ (k - l) * (Q l * Δ l ^ 2)) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
        (fun l => Real.sqrt (q ^ (k - l)))
        (fun l => Real.sqrt (q ^ (k - l)) * Real.sqrt (Q l) * |Δ l|)
      refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
      · congr 1; refine Finset.sum_congr rfl fun l _ => ?_
        have : Real.sqrt (q ^ (k - l)) * (Real.sqrt (q ^ (k - l)) * Real.sqrt (Q l) * |Δ l|) =
            (Real.sqrt (q ^ (k - l)) ^ 2) * Real.sqrt (Q l) * |Δ l| := by ring
        rw [this, Real.sq_sqrt (pow_nonneg (le_of_lt hq0) _)]
      · congr 1
        · exact Finset.sum_congr rfl fun l _ => Real.sq_sqrt (pow_nonneg (le_of_lt hq0) _)
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [mul_pow, mul_pow, Real.sq_sqrt (pow_nonneg (le_of_lt hq0) _),
              Real.sq_sqrt (hQ l), sq_abs, mul_assoc]
    have hrev : (∑ l ∈ Finset.range (k + 1), q ^ (k - l)) ≤ 1 / (1 - q) := by
      have hrefl := Finset.sum_range_reflect (fun d => q ^ d) (k + 1)
      simp only [Nat.add_sub_cancel] at hrefl
      rw [hrefl]; exact hgeom (k + 1)
    calc P k * (∑ l ∈ Finset.range (k + 1), Δ l) ^ 2
        ≤ P k * (∑ l ∈ Finset.range (k + 1), |Δ l|) ^ 2 :=
          mul_le_mul_of_nonneg_left htri (hP k)
      _ ≤ C * ((∑ l ∈ Finset.range (k + 1), q ^ (k - l)) *
            (∑ l ∈ Finset.range (k + 1), q ^ (k - l) * (Q l * Δ l ^ 2))) :=
          le_trans hmulP (mul_le_mul_of_nonneg_left hcs hC)
      _ ≤ C * ((1 / (1 - q)) * (∑ l ∈ Finset.range (k + 1), q ^ (k - l) * (Q l * Δ l ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrev
              (Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (le_of_lt hq0) _)
                (mul_nonneg (hQ _) (sq_nonneg _)))) hC
      _ = (C / (1 - q)) * ∑ l ∈ Finset.range (k + 1), q ^ (k - l) * (Q l * Δ l ^ 2) := by ring
  have hswap : (∑ k ∈ Finset.range M, ∑ l ∈ Finset.range (k + 1), q ^ (k - l) * (Q l * Δ l ^ 2)) ≤
      (1 / (1 - q)) * ∑ l ∈ Finset.range M, Q l * Δ l ^ 2 := by
    have h1 : (∑ k ∈ Finset.range M, ∑ l ∈ Finset.range (k + 1), q ^ (k - l) * (Q l * Δ l ^ 2)) ≤
        ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range M,
          (if l ≤ k then q ^ (k - l) else 0) * (Q l * Δ l ^ 2) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkM : k + 1 ≤ M := Finset.mem_range.mp hk
      have hsub : (∑ l ∈ Finset.range (k + 1), q ^ (k - l) * (Q l * Δ l ^ 2)) =
          ∑ l ∈ Finset.range (k + 1), (if l ≤ k then q ^ (k - l) else 0) * (Q l * Δ l ^ 2) :=
        Finset.sum_congr rfl fun l hl => by
          rw [ite_eq_left_iff.mpr fun h => absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) h]
      rw [hsub]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkM) fun l _ _ =>
        mul_nonneg (by by_cases hlk : l ≤ k <;> simp [hlk, pow_nonneg (le_of_lt hq0)])
          (mul_nonneg (hQ l) (sq_nonneg _))
    rw [Finset.sum_comm] at h1
    refine le_trans h1 ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hQ l) (sq_nonneg _))
    have hlM : l < M := Finset.mem_range.mp hl
    have hinj : (∑ k ∈ Finset.range M, if l ≤ k then q ^ (k - l) else 0) ≤
        ∑ d ∈ Finset.range M, q ^ d := by
      have hrew : (∑ k ∈ Finset.range M, if l ≤ k then q ^ (k - l) else 0) =
          ∑ d ∈ Finset.range (M - l), q ^ d := by
        have hsp : Finset.range M = Finset.range l ∪ Finset.Ico l M := by
          rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
          exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le l) (le_of_lt hlM)).symm
        rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 => by
          simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega)]
        have hz : (∑ k ∈ Finset.range l, if l ≤ k then q ^ (k - l) else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [not_le.mpr (Finset.mem_range.mp hk)]
        rw [hz, zero_add]
        refine Finset.sum_bij (fun k _ => k - l) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro d hd; simp only [Finset.mem_range] at hd
          exact ⟨l + d, Finset.mem_Ico.mpr ⟨Nat.le_add_right l d, by omega⟩, Nat.add_sub_cancel_left l d⟩
        · intro k hk; simp [(Finset.mem_Ico.mp hk).1]
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le M l))
        fun d _ _ => pow_nonneg (le_of_lt hq0) d
    exact le_trans hinj (hgeom M)
  have hfin_le : (∑ l ∈ Finset.range M, Q l * Δ l ^ 2) ≤ ∑' l : ℕ, Q l * Δ l ^ 2 :=
    hsumQ.sum_le_tsum (Finset.range M) fun l _ => mul_nonneg (hQ l) (sq_nonneg _)
  calc ∑ k ∈ Finset.range M, P k * (∑ l ∈ Finset.range (k + 1), Δ l) ^ 2
      ≤ ∑ k ∈ Finset.range M, (C / (1 - q)) * ∑ l ∈ Finset.range (k + 1), q ^ (k - l) * (Q l * Δ l ^ 2) :=
        Finset.sum_le_sum fun k _ => hk_le k
    _ = (C / (1 - q)) * ∑ k ∈ Finset.range M, ∑ l ∈ Finset.range (k + 1), q ^ (k - l) * (Q l * Δ l ^ 2) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (C / (1 - q)) * ((1 / (1 - q)) * ∑' l : ℕ, Q l * Δ l ^ 2) :=
        mul_le_mul_of_nonneg_left
          (le_trans hswap (mul_le_mul_of_nonneg_left hfin_le (by positivity)))
          (div_nonneg hC (le_of_lt h1mq))
    _ = (C / (1 - q) ^ 2) * ∑' l : ℕ, Q l * Δ l ^ 2 := by field_simp [ne_of_gt h1mq]

/-- **Pointwise 1D Laplace-Box Variance Inequality**:
For every `r > 0`, `t ∈ ℝ`, and bounded `f : ℤ → ℝ` (`∀ n, |f n| ≤ H`),
`Var_{w_r(t - ·)}(f) ≤ (e^{2r} / (1 - e^{-r/2})²) ∑'_{n : ℤ} w_r(t - n) (f(n+1) - f(n))²`. -/
private def intSplitAroundEquiv (n₀ : ℤ) : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun k : ℕ => n₀ + (k : ℤ)) (fun k : ℕ => n₀ - ((k : ℤ) + 1))
  invFun n :=
    match n - n₀ with
    | Int.ofNat k => Sum.inl k
    | Int.negSucc k => Sum.inr k
  left_inv x := by
    cases x with
    | inl k => simp
    | inr k =>
        have h : (n₀ - ((k : ℤ) + 1)) - n₀ = Int.negSucc k := by omega
        simp [h]
  right_inv n := by
    dsimp only
    generalize hm : n - n₀ = m
    cases m with
    | ofNat k =>
        dsimp only [Sum.elim_inl]
        rw [Int.ofNat_eq_natCast] at hm; omega
    | negSucc k =>
        dsimp only [Sum.elim_inr]
        rw [Int.negSucc_eq] at hm; omega

@[simp] private theorem intSplitAroundEquiv_inl (n₀ : ℤ) (k : ℕ) :
    intSplitAroundEquiv n₀ (Sum.inl k) = n₀ + (k : ℤ) := rfl

@[simp] private theorem intSplitAroundEquiv_inr (n₀ : ℤ) (k : ℕ) :
    intSplitAroundEquiv n₀ (Sum.inr k) = n₀ - ((k : ℤ) + 1) := rfl

private theorem tsum_intSplitAround_eq (n₀ : ℤ) {g : ℤ → ℝ} (hg : Summable g) :
    (∑' n : ℤ, g n) =
      (∑' k : ℕ, g (n₀ + (k : ℤ))) + (∑' k : ℕ, g (n₀ - ((k : ℤ) + 1))) := by
  let e := intSplitAroundEquiv n₀
  rw [← e.tsum_eq]
  have hsum_e : Summable (g ∘ e) := hg.comp_injective e.injective
  have hinl : Summable (fun k : ℕ => g (n₀ + (k : ℤ))) :=
    (hsum_e.comp_injective Sum.inl_injective).congr fun _ => rfl
  have hinr : Summable (fun k : ℕ => g (n₀ - ((k : ℤ) + 1))) :=
    (hsum_e.comp_injective Sum.inr_injective).congr fun _ => rfl
  let g₁ : ℕ ⊕ ℕ → ℝ := Sum.elim (fun k => g (n₀ + (k : ℤ))) (fun _ => 0)
  let g₂ : ℕ ⊕ ℕ → ℝ := Sum.elim (fun _ => 0) (fun k => g (n₀ - ((k : ℤ) + 1)))
  have hs₁ : HasSum g₁ (∑' k : ℕ, g (n₀ + (k : ℤ))) :=
    (Sum.inl_injective.hasSum_iff (by
      rintro (k | k) h
      · exact absurd ⟨k, rfl⟩ h
      · rfl)).mp hinl.hasSum
  have hs₂ : HasSum g₂ (∑' k : ℕ, g (n₀ - ((k : ℤ) + 1))) :=
    (Sum.inr_injective.hasSum_iff (by
      rintro (k | k) h
      · rfl
      · exact absurd ⟨k, rfl⟩ h)).mp hinr.hasSum
  have hs12 : HasSum (fun x : ℕ ⊕ ℕ => g (e x))
      ((∑' k : ℕ, g (n₀ + (k : ℤ))) + (∑' k : ℕ, g (n₀ - ((k : ℤ) + 1)))) :=
    (hs₁.add hs₂).congr_fun fun x => by cases x <;> simp [g₁, g₂, e]
  exact hs12.tsum_eq

theorem tsum_laplaceBox1D_var_le {r H : ℝ} (hr : 0 < r) {f : ℤ → ℝ} (hf : ∀ n : ℤ, |f n| ≤ H)
    (t : ℝ) :
    (∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) *
        (f n - ∑' m : ℤ, laplaceBox1D r (t - (m : ℝ)) * f m) ^ 2) ≤
      (Real.exp (2 * r) / (1 - Real.exp (-r / 2)) ^ 2) *
        ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * (f (n + 1) - f n) ^ 2 := by
  have hH : 0 ≤ H := le_trans (abs_nonneg _) (hf 0)
  let w (n : ℤ) : ℝ := laplaceBox1D r (t - (n : ℝ))
  have hw_pos : ∀ n, 0 < w n := fun n => laplaceBox1D_pos hr _
  have hw_sum : Summable w := summable_laplaceBox1D_int hr t
  let μ : ℝ := ∑' m : ℤ, w m * f m
  let q : ℝ := Real.exp (-r / 2)
  change (∑' n : ℤ, w n * (f n - μ) ^ 2) ≤
    (Real.exp (2 * r) / (1 - q) ^ 2) * ∑' n : ℤ, w n * (f (n + 1) - f n) ^ 2
  have hsum_wf : Summable (fun n : ℤ => w n * f n) :=
    Summable.of_norm_bounded (hw_sum.mul_right H) fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos n)]
      exact mul_le_mul_of_nonneg_left (hf n) (le_of_lt (hw_pos n))
  have hμ_abs : |μ| ≤ H := by
    have hn := norm_tsum_le_tsum_norm hsum_wf.norm
    rw [Real.norm_eq_abs] at hn
    refine le_trans hn ?_
    have h1 : (∑' m : ℤ, ‖w m * f m‖) ≤ ∑' m : ℤ, w m * H :=
      hsum_wf.norm.tsum_le_tsum (fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos m)]
        exact mul_le_mul_of_nonneg_left (hf m) (le_of_lt (hw_pos m))) (hw_sum.mul_right H)
    rw [tsum_mul_right, tsum_laplaceBox1D_int hr t, one_mul] at h1
    exact h1
  let n₀ : ℤ := Int.floor (t + 1 / 2)
  let s : ℝ := t - (n₀ : ℝ)
  have hs_abs : |s| ≤ 1 / 2 := by
    dsimp [s, n₀]; rw [abs_le]
    have h1 := Int.floor_le (t + 1 / 2)
    have h2 := le_of_lt (Int.lt_floor_add_one (t + 1 / 2))
    constructor <;> linarith
  have hsum_var : Summable (fun n : ℤ => w n * (f n - μ) ^ 2) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (le_of_lt (hw_pos n)) (sq_nonneg _))
      (fun n => mul_le_mul_of_nonneg_left
        (show (f n - μ) ^ 2 ≤ (2 * H) ^ 2 by
          have h2H : |2 * H| = 2 * H := abs_of_nonneg (by linarith)
          rw [sq_le_sq, h2H]
          have htri := abs_sub_le (f n) 0 (μ)
          rw [sub_zero, zero_sub, abs_neg] at htri
          linarith [htri, hf n, hμ_abs])
        (le_of_lt (hw_pos n)))
      (hw_sum.mul_right ((2 * H) ^ 2))
  have hsum_c : Summable (fun n : ℤ => w n * (f n - f n₀) ^ 2) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (le_of_lt (hw_pos n)) (sq_nonneg _))
      (fun n => mul_le_mul_of_nonneg_left
        (show (f n - f n₀) ^ 2 ≤ (2 * H) ^ 2 by
          have h2H : |2 * H| = 2 * H := abs_of_nonneg (by linarith)
          rw [sq_le_sq, h2H]
          have htri := abs_sub_le (f n) 0 (f n₀)
          rw [sub_zero, zero_sub, abs_neg] at htri
          linarith [htri, hf n, hf n₀])
        (le_of_lt (hw_pos n)))
      (hw_sum.mul_right ((2 * H) ^ 2))
  have hmean_min : (∑' n : ℤ, w n * (f n - μ) ^ 2) ≤ ∑' n : ℤ, w n * (f n - f n₀) ^ 2 := by
    have hlin : Summable (fun n : ℤ => w n * (2 * (μ - f n₀) * (f n - μ))) := by
      have hrew : (fun n : ℤ => w n * (2 * (μ - f n₀) * (f n - μ))) =
          fun n : ℤ => (2 * (μ - f n₀)) * (w n * f n - μ * w n) := by funext n; ring
      rw [hrew]; exact (hsum_wf.sub (hw_sum.mul_left μ)).mul_left _
    have hlin0 : (∑' n : ℤ, w n * (2 * (μ - f n₀) * (f n - μ))) = 0 := by
      have hrew : (fun n : ℤ => w n * (2 * (μ - f n₀) * (f n - μ))) =
          fun n : ℤ => (2 * (μ - f n₀)) * (w n * f n - μ * w n) := by funext n; ring
      rw [hrew, tsum_mul_left, Summable.tsum_sub hsum_wf (hw_sum.mul_left μ),
          tsum_mul_left, tsum_laplaceBox1D_int hr t, mul_one]
      dsimp [μ]; ring
    have hid : (fun n : ℤ => w n * (f n - f n₀) ^ 2) =
        fun n : ℤ => (w n * (f n - μ) ^ 2 + w n * (2 * (μ - f n₀) * (f n - μ))) +
          (μ - f n₀) ^ 2 * w n := by funext n; ring
    rw [hid, Summable.tsum_add (hsum_var.add hlin) (hw_sum.mul_left _),
        Summable.tsum_add hsum_var hlin, hlin0, add_zero,
        tsum_mul_left, tsum_laplaceBox1D_int hr t, mul_one]
    linarith [sq_nonneg (μ - f n₀)]
  let ePosNeg := intSplitAroundEquiv n₀
  have hsum_edge : Summable (fun n : ℤ => w n * (f (n + 1) - f n) ^ 2) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (le_of_lt (hw_pos n)) (sq_nonneg _))
      (fun n => mul_le_mul_of_nonneg_left
        (show (f (n + 1) - f n) ^ 2 ≤ (2 * H) ^ 2 by
          have h2H : |2 * H| = 2 * H := abs_of_nonneg (by linarith)
          rw [sq_le_sq, h2H]
          have htri := abs_sub_le (f (n + 1)) 0 (f n)
          rw [sub_zero, zero_sub, abs_neg] at htri
          linarith [htri, hf (n + 1), hf n])
        (le_of_lt (hw_pos n)))
      (hw_sum.mul_right ((2 * H) ^ 2))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq2 : q ^ 2 = Real.exp (-r) := by dsimp [q]; rw [sq, ← Real.exp_add]; congr 1; ring
  let Ppos (k : ℕ) : ℝ := w (n₀ + ((k : ℤ) + 1))
  let Qpos (l : ℕ) : ℝ := w (n₀ + (l : ℤ))
  let Δpos (l : ℕ) : ℝ := f (n₀ + (l : ℤ) + 1) - f (n₀ + (l : ℤ))
  have htel_pos : ∀ k : ℕ, f (n₀ + ((k : ℤ) + 1)) - f n₀ = ∑ l ∈ Finset.range (k + 1), Δpos l := by
    intro k; induction k with
    | zero => simp [Δpos]
    | succ k ih => rw [Finset.sum_range_succ, ← ih]; dsimp [Δpos]; ring_nf
  have hrat_pos : ∀ k l : ℕ, l ≤ k → Ppos k ≤ Real.exp (2 * r) * (q ^ 2) ^ (k - l) * Qpos l := by
    intro k l hlk
    dsimp [Ppos, Qpos, w]
    have hws : ∀ m : ℕ, 1 ≤ m →
        laplaceBox1D r (t - ((n₀ + (m : ℤ) : ℤ) : ℝ)) =
          Real.exp (-r * ((m - 1 : ℕ) : ℝ)) * laplaceBox1D r (s - 1) := by
      intro m hm
      have h1 : t - ((n₀ + (m : ℤ) : ℤ) : ℝ) = -((m : ℝ) - s) := by dsimp [s]; push_cast; ring
      have h2 : s - 1 = -(1 - s) := by ring
      rw [h1, laplaceBox1D_even hr, h2, laplaceBox1D_even hr]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      rcases abs_le.mp hs_abs with ⟨hs1, hs2⟩
      rw [laplaceBox1D_closed_pos hr (by linarith), laplaceBox1D_closed_pos hr (by linarith)]
      have hexp : Real.exp (-r * ((m : ℝ) - s)) =
          Real.exp (-r * ((m - 1 : ℕ) : ℝ)) * Real.exp (-r * (1 - s)) := by
        rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hm]; push_cast; ring
      rw [hexp]; ring
    by_cases hl0 : l = 0
    · subst hl0
      have h1 : (n₀ + ((k : ℤ) + 1) : ℤ) = n₀ + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [Nat.sub_zero, Int.ofNat_zero, add_zero, h1, hws (k + 1) (Nat.succ_pos k)]
      simp only [Nat.add_sub_cancel]
      have hstep : laplaceBox1D r (s - 1) ≤ Real.exp r * laplaceBox1D r s := by
        simpa [sub_eq_add_neg] using laplaceBox1D_shift_le hr s (-1) (by norm_num)
      have hpow : (q ^ 2) ^ k = Real.exp (-r * (k : ℝ)) := by
        rw [hq2, ← Real.exp_nat_mul]; congr 1; ring
      rw [hpow]
      have h1r : Real.exp r ≤ Real.exp (2 * r) := Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (-r * (k : ℝ)) * laplaceBox1D r (s - 1)
          ≤ Real.exp (-r * (k : ℝ)) * (Real.exp r * laplaceBox1D r s) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ Real.exp (-r * (k : ℝ)) * (Real.exp (2 * r) * laplaceBox1D r s) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h1r (le_of_lt (laplaceBox1D_pos hr _))) (by positivity)
        _ = Real.exp (2 * r) * Real.exp (-r * (k : ℝ)) * laplaceBox1D r s := by ring
    · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
      have h1 : (n₀ + ((k : ℤ) + 1) : ℤ) = n₀ + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, hws (k + 1) (Nat.succ_pos k), hws l hl1]
      simp only [Nat.add_sub_cancel]
      have hpow : (q ^ 2) ^ (k - l) = Real.exp (-r * ((k - l : ℕ) : ℝ)) := by
        rw [hq2, ← Real.exp_nat_mul]; congr 1; ring
      rw [hpow]
      have hexp_le : Real.exp (-r * (k : ℝ)) ≤
          Real.exp (2 * r) * Real.exp (-r * ((k - l : ℕ) : ℝ)) * Real.exp (-r * ((l - 1 : ℕ) : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [Nat.cast_sub hlk, Nat.cast_sub hl1]; push_cast; linarith
      calc Real.exp (-r * (k : ℝ)) * laplaceBox1D r (s - 1)
          ≤ (Real.exp (2 * r) * Real.exp (-r * ((k - l : ℕ) : ℝ)) *
              Real.exp (-r * ((l - 1 : ℕ) : ℝ))) * laplaceBox1D r (s - 1) :=
            mul_le_mul_of_nonneg_right hexp_le (le_of_lt (laplaceBox1D_pos hr _))
        _ = Real.exp (2 * r) * Real.exp (-r * ((k - l : ℕ) : ℝ)) *
              (Real.exp (-r * ((l - 1 : ℕ) : ℝ)) * laplaceBox1D r (s - 1)) := by ring
  let Pneg (k : ℕ) : ℝ := w (n₀ - ((k : ℤ) + 1))
  let Qneg (l : ℕ) : ℝ := w (n₀ - ((l : ℤ) + 1))
  let Δneg (l : ℕ) : ℝ := f (n₀ - ((l : ℤ) + 1)) - f (n₀ - (l : ℤ))
  have htel_neg : ∀ k : ℕ, f (n₀ - ((k : ℤ) + 1)) - f n₀ = ∑ l ∈ Finset.range (k + 1), Δneg l := by
    intro k; induction k with
    | zero => simp [Δneg]
    | succ k ih => rw [Finset.sum_range_succ, ← ih]; dsimp [Δneg]; ring_nf
  have hrat_neg : ∀ k l : ℕ, l ≤ k → Pneg k ≤ Real.exp (2 * r) * (q ^ 2) ^ (k - l) * Qneg l := by
    intro k l hlk
    dsimp [Pneg, Qneg, w]
    rcases abs_le.mp hs_abs with ⟨hs1, _⟩
    have h1 : t - ((n₀ - ((k : ℤ) + 1) : ℤ) : ℝ) = s + (k : ℝ) + 1 := by dsimp [s]; push_cast; ring
    have h2 : t - ((n₀ - ((l : ℤ) + 1) : ℤ) : ℝ) = s + (l : ℝ) + 1 := by dsimp [s]; push_cast; ring
    have hk_ge : 1 / 2 ≤ s + (k : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
    have hl_ge : 1 / 2 ≤ s + (l : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l; linarith
    rw [h1, h2, laplaceBox1D_closed_pos hr hk_ge, laplaceBox1D_closed_pos hr hl_ge]
    have hpow : (q ^ 2) ^ (k - l) = Real.exp (-r * ((k - l : ℕ) : ℝ)) := by
      rw [hq2, ← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    have hexp_eq : Real.exp (-r * (s + (k : ℝ) + 1)) =
        Real.exp (-r * ((k - l : ℕ) : ℝ)) * Real.exp (-r * (s + (l : ℝ) + 1)) := by
      rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hlk]; ring
    rw [hexp_eq]
    have h1e : (1 : ℝ) ≤ Real.exp (2 * r) := Real.one_le_exp (by linarith)
    have hsub_nn : 0 ≤ (1 / 2 : ℝ) * (Real.exp (r / 2) - Real.exp (-r / 2)) *
        Real.exp (-r * ((k - l : ℕ) : ℝ)) * Real.exp (-r * (s + (l : ℝ) + 1)) := by
      have : 0 < Real.exp (r / 2) - Real.exp (-r / 2) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
      positivity
    calc (1 / 2 : ℝ) * (Real.exp (r / 2) - Real.exp (-r / 2)) *
            (Real.exp (-r * ((k - l : ℕ) : ℝ)) * Real.exp (-r * (s + (l : ℝ) + 1)))
        = 1 * ((1 / 2 : ℝ) * (Real.exp (r / 2) - Real.exp (-r / 2)) *
            Real.exp (-r * ((k - l : ℕ) : ℝ)) * Real.exp (-r * (s + (l : ℝ) + 1))) := by ring
      _ ≤ Real.exp (2 * r) * ((1 / 2 : ℝ) * (Real.exp (r / 2) - Real.exp (-r / 2)) *
            Real.exp (-r * ((k - l : ℕ) : ℝ)) * Real.exp (-r * (s + (l : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right h1e hsub_nn
      _ = Real.exp (2 * r) * Real.exp (-r * ((k - l : ℕ) : ℝ)) *
            ((1 / 2 : ℝ) * (Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (-r * (s + (l : ℝ) + 1))) := by ring
  have hsum_c_sum := hsum_c.comp_injective ePosNeg.injective
  have hsum_e_sum := hsum_edge.comp_injective ePosNeg.injective
  have hsumP_pos : Summable (fun k : ℕ => Ppos k * (∑ l ∈ Finset.range (k + 1), Δpos l) ^ 2) := by
    have hs := hsum_c_sum.comp_injective (Sum.inl_injective : Function.Injective (Sum.inl : ℕ → ℕ ⊕ ℕ))
    have hs' := (summable_nat_add_iff 1).mpr hs
    refine hs'.congr fun k => ?_
    dsimp [Function.comp, ePosNeg, Ppos]
    rw [htel_pos k]
  have hsumQ_pos : Summable (fun l : ℕ => Qpos l * Δpos l ^ 2) := by
    have hs := hsum_e_sum.comp_injective (Sum.inl_injective : Function.Injective (Sum.inl : ℕ → ℕ ⊕ ℕ))
    exact hs.congr fun _ => rfl
  have hsumP_neg : Summable (fun k : ℕ => Pneg k * (∑ l ∈ Finset.range (k + 1), Δneg l) ^ 2) := by
    have hs := hsum_c_sum.comp_injective (Sum.inr_injective : Function.Injective (Sum.inr : ℕ → ℕ ⊕ ℕ))
    refine hs.congr fun k => ?_
    dsimp [Function.comp, ePosNeg, Pneg]; rw [← htel_neg k]
  have hsumQ_neg : Summable (fun l : ℕ => Qneg l * Δneg l ^ 2) := by
    have hs := hsum_e_sum.comp_injective (Sum.inr_injective : Function.Injective (Sum.inr : ℕ → ℕ ⊕ ℕ))
    refine hs.congr fun l => ?_
    dsimp [Function.comp, ePosNeg, Qneg, Δneg]
    congr 1; rw [show n₀ - ((l : ℤ) + 1) + 1 = n₀ - (l : ℤ) by ring]; try ring
  have hle_pos := nat_geom_conv_sq_le hq0 hq1 (le_of_lt (Real.exp_pos _))
    (fun _ => le_of_lt (hw_pos _)) (fun _ => le_of_lt (hw_pos _)) hrat_pos hsumQ_pos hsumP_pos
  have hle_neg := nat_geom_conv_sq_le hq0 hq1 (le_of_lt (Real.exp_pos _))
    (fun _ => le_of_lt (hw_pos _)) (fun _ => le_of_lt (hw_pos _)) hrat_neg hsumQ_neg hsumP_neg
  have hlhs_split : (∑' n : ℤ, w n * (f n - f n₀) ^ 2) =
      (∑' k : ℕ, Ppos k * (∑ l ∈ Finset.range (k + 1), Δpos l) ^ 2) +
        (∑' k : ℕ, Pneg k * (∑ l ∈ Finset.range (k + 1), Δneg l) ^ 2) := by
    rw [tsum_intSplitAround_eq n₀ hsum_c]
    congr 1
    · have hinl : Summable (fun k : ℕ => w (n₀ + (k : ℤ)) * (f (n₀ + (k : ℤ)) - f n₀) ^ 2) :=
        (hsum_c_sum.comp_injective Sum.inl_injective).congr fun _ => rfl
      rw [← hinl.sum_add_tsum_nat_add 1]
      have hz0 : (∑ k ∈ Finset.range 1, w (n₀ + (k : ℤ)) * (f (n₀ + (k : ℤ)) - f n₀) ^ 2) = 0 := by
        simp
      rw [hz0, zero_add]
      refine tsum_congr fun k => ?_
      dsimp [Ppos]
      rw [htel_pos k]
    · refine tsum_congr fun k => ?_
      dsimp [Pneg]; rw [htel_neg k]
  have hrhs_split : (∑' n : ℤ, w n * (f (n + 1) - f n) ^ 2) =
      (∑' l : ℕ, Qpos l * Δpos l ^ 2) + (∑' l : ℕ, Qneg l * Δneg l ^ 2) := by
    rw [tsum_intSplitAround_eq n₀ hsum_edge]
    congr 1
    refine tsum_congr fun l => ?_
    dsimp [Qneg, Δneg]
    congr 1; rw [show n₀ - ((l : ℤ) + 1) + 1 = n₀ - (l : ℤ) by ring]; ring
  refine le_trans hmean_min ?_
  rw [hlhs_split, hrhs_split, mul_add]
  exact add_le_add hle_pos hle_neg

theorem integral_sq_mul_laplaceBox1D_le {r K : ℝ} (hr : 0 < r) (hK : 1 / 2 ≤ K) :
    (∫ u in (-K)..K, u ^ 2 * laplaceBox1D r u) ≤ 2 / r ^ 2 + 1 / 12 := by
  have hc : Continuous (fun u : ℝ => u ^ 2 * laplaceBox1D r u) :=
    (continuous_pow 2).mul (continuous_laplaceBox1D r)
  have heven : (∫ u in (-K)..K, u ^ 2 * laplaceBox1D r u) =
      2 * ((∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ 2 * laplaceBox1D r u) +
        (∫ u in (1 / 2 : ℝ)..K, u ^ 2 * laplaceBox1D r u)) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (-K) 0) (hc.intervalIntegrable 0 K)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable (1 / 2) K)).symm
    have hneg := intervalIntegral.integral_comp_neg (fun u : ℝ => u ^ 2 * laplaceBox1D r u)
      (a := (0 : ℝ)) (b := K)
    simp only [neg_zero, even_two.neg_pow, laplaceBox1D_even hr] at hneg
    linarith
  have hmid : (∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ 2 * laplaceBox1D r u) =
      (1 / 24 : ℝ) -
        (1 / (2 * r ^ 3)) *
          ((r ^ 2 / 4 - r + 2) - (r ^ 2 / 4 + r + 2) * Real.exp (-r)) := by
    have hcongr : (∫ u in (0 : ℝ)..(1 / 2 : ℝ), u ^ 2 * laplaceBox1D r u) =
        ∫ u in (0 : ℝ)..(1 / 2 : ℝ),
          u ^ 2 * (1 - (1 / 2 : ℝ) * Real.exp (-r / 2) * (Real.exp (r * u) + Real.exp (-r * u))) := by
      refine integral_congr fun u hu => ?_
      rw [uIcc_of_le (by norm_num)] at hu
      rw [laplaceBox1D_closed_mid hr (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩)]
    rw [hcongr]
    let Fm (u : ℝ) : ℝ :=
      u ^ 3 / 3 - (1 / (2 * r ^ 3)) * Real.exp (-r / 2) *
        ((r ^ 2 * u ^ 2 - 2 * r * u + 2) * Real.exp (r * u) -
          (r ^ 2 * u ^ 2 + 2 * r * u + 2) * Real.exp (-r * u))
    have hdm : ∀ u ∈ uIcc (0 : ℝ) (1 / 2 : ℝ),
        HasDerivAt Fm
          (u ^ 2 * (1 - (1 / 2 : ℝ) * Real.exp (-r / 2) * (Real.exp (r * u) + Real.exp (-r * u)))) u := by
      intro u _
      have hp1 : HasDerivAt (fun s : ℝ => r ^ 2 * s ^ 2 - 2 * r * s + 2) (2 * r ^ 2 * u - 2 * r) u := by
        have hd := (((hasDerivAt_pow 2 u).const_mul (r ^ 2)).sub ((hasDerivAt_id' u).const_mul (2 * r))).add_const 2
        refine hd.congr_deriv ?_; ring
      have hp2 : HasDerivAt (fun s : ℝ => r ^ 2 * s ^ 2 + 2 * r * s + 2) (2 * r ^ 2 * u + 2 * r) u := by
        have hd := (((hasDerivAt_pow 2 u).const_mul (r ^ 2)).add ((hasDerivAt_id' u).const_mul (2 * r))).add_const 2
        refine hd.congr_deriv ?_; ring
      have he1 := ((hasDerivAt_id' u).const_mul r).exp
      have he2 := ((hasDerivAt_id' u).const_mul (-r)).exp
      have hd := ((hasDerivAt_pow 3 u).div_const 3).sub
        (((hp1.mul he1).sub (hp2.mul he2)).const_mul ((1 / (2 * r ^ 3)) * Real.exp (-r / 2)))
      refine hd.congr_deriv ?_
      have hr_ne : r ≠ 0 := ne_of_gt hr
      field_simp [hr_ne]; ring
    rw [integral_eq_sub_of_hasDerivAt hdm
      (((continuous_pow 2).mul (continuous_const.sub (continuous_const.mul
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))))).intervalIntegrable _ _)]
    dsimp [Fm]
    simp only [mul_zero, Real.exp_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
      zero_div, sub_zero, add_zero, zero_add, mul_one, sub_self]
    have e1 : Real.exp (-r / 2) * Real.exp (r * (1 / 2)) = 1 := by
      rw [← Real.exp_add, show -r / 2 + r * (1 / 2) = 0 by ring, Real.exp_zero]
    have e2 : Real.exp (-r / 2) * Real.exp (-r * (1 / 2)) = Real.exp (-r) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 / 2 : ℝ) ^ 3 / 3 -
          1 / (2 * r ^ 3) * Real.exp (-r / 2) *
            ((r ^ 2 * (1 / 2) ^ 2 - 2 * r * (1 / 2) + 2) * Real.exp (r * (1 / 2)) -
              (r ^ 2 * (1 / 2) ^ 2 + 2 * r * (1 / 2) + 2) * Real.exp (-r * (1 / 2)))
        = (1 / 24 : ℝ) -
          (1 / (2 * r ^ 3)) *
            ((r ^ 2 / 4 - r + 2) * (Real.exp (-r / 2) * Real.exp (r * (1 / 2))) -
              (r ^ 2 / 4 + r + 2) * (Real.exp (-r / 2) * Real.exp (-r * (1 / 2)))) := by ring
      _ = _ := by rw [e1, e2]; ring
  have htail : (∫ u in (1 / 2 : ℝ)..K, u ^ 2 * laplaceBox1D r u) ≤
      (1 / (2 * r ^ 3)) * (r ^ 2 / 4 + r + 2) * (1 - Real.exp (-r)) := by
    have hcongr : (∫ u in (1 / 2 : ℝ)..K, u ^ 2 * laplaceBox1D r u) =
        ∫ u in (1 / 2 : ℝ)..K,
          u ^ 2 * ((1 / 2 : ℝ) * (Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (-r * u)) := by
      refine integral_congr fun u hu => ?_
      rw [uIcc_of_le hK] at hu
      rw [laplaceBox1D_closed_pos hr hu.1]
    rw [hcongr]
    let Ft (u : ℝ) : ℝ :=
      -((Real.exp (r / 2) - Real.exp (-r / 2)) / (2 * r ^ 3)) *
        ((r ^ 2 * u ^ 2 + 2 * r * u + 2) * Real.exp (-r * u))
    have hdt : ∀ u ∈ uIcc (1 / 2 : ℝ) K,
        HasDerivAt Ft
          (u ^ 2 * ((1 / 2 : ℝ) * (Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (-r * u))) u := by
      intro u _
      have hp : HasDerivAt (fun s : ℝ => r ^ 2 * s ^ 2 + 2 * r * s + 2) (2 * r ^ 2 * u + 2 * r) u := by
        have hd := (((hasDerivAt_pow 2 u).const_mul (r ^ 2)).add ((hasDerivAt_id' u).const_mul (2 * r))).add_const 2
        refine hd.congr_deriv ?_; ring
      have he := ((hasDerivAt_id' u).const_mul (-r)).exp
      have hd := (hp.mul he).const_mul (-((Real.exp (r / 2) - Real.exp (-r / 2)) / (2 * r ^ 3)))
      refine hd.congr_deriv ?_
      have hr_ne : r ≠ 0 := ne_of_gt hr
      field_simp [hr_ne]; try ring
    rw [integral_eq_sub_of_hasDerivAt hdt
      (((continuous_pow 2).mul (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _)]
    dsimp [Ft]
    have hK_drop : 0 ≤ ((Real.exp (r / 2) - Real.exp (-r / 2)) / (2 * r ^ 3)) *
        ((r ^ 2 * K ^ 2 + 2 * r * K + 2) * Real.exp (-r * K)) := by
      have : 0 < Real.exp (r / 2) - Real.exp (-r / 2) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
      positivity
    have ehalf : (Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (-r * (1 / 2)) =
        1 - Real.exp (-r) := by
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add,
          show r / 2 + -r * (1 / 2) = 0 by ring, Real.exp_zero,
          show -r / 2 + -r * (1 / 2) = -r by ring]
    have heval : ((Real.exp (r / 2) - Real.exp (-r / 2)) / (2 * r ^ 3)) *
        ((r ^ 2 * (1 / 2) ^ 2 + 2 * r * (1 / 2) + 2) * Real.exp (-r * (1 / 2))) =
        (1 / (2 * r ^ 3)) * (r ^ 2 / 4 + r + 2) * (1 - Real.exp (-r)) := by
      calc ((Real.exp (r / 2) - Real.exp (-r / 2)) / (2 * r ^ 3)) *
            ((r ^ 2 * (1 / 2) ^ 2 + 2 * r * (1 / 2) + 2) * Real.exp (-r * (1 / 2)))
          = (1 / (2 * r ^ 3)) * (r ^ 2 / 4 + r + 2) *
              ((Real.exp (r / 2) - Real.exp (-r / 2)) * Real.exp (-r * (1 / 2))) := by ring
        _ = _ := by rw [ehalf]
    linarith
  have hcomb : 2 * (((1 / 24 : ℝ) -
        (1 / (2 * r ^ 3)) * ((r ^ 2 / 4 - r + 2) - (r ^ 2 / 4 + r + 2) * Real.exp (-r))) +
      ((1 / (2 * r ^ 3)) * (r ^ 2 / 4 + r + 2) * (1 - Real.exp (-r)))) =
      2 / r ^ 2 + 1 / 12 := by
    have hr_ne : r ≠ 0 := ne_of_gt hr
    field_simp [hr_ne]; ring
  linarith

/-- **Integrated 1D Laplace-Box Variance Inequality**:
For every `r > 0`, `a ≤ b`, and bounded `f : ℤ → ℝ` (`∀ n, |f n| ≤ H`) with summable edge squares
`Summable (fun n : ℤ => (f (n + 1) - f n) ^ 2)`,
`∫_a^b Var_{w_r(t - ·)}(f) dt ≤ (2 / r² + 1 / 12) ∑'_{n : ℤ} (f(n+1) - f(n))²`. -/
theorem integral_laplaceBox1D_var_le {r H a b : ℝ} (hr : 0 < r) (hab : a ≤ b)
    {f : ℤ → ℝ} (hf : ∀ n : ℤ, |f n| ≤ H)
    (hsum_diff : Summable (fun n : ℤ => (f (n + 1) - f n) ^ 2)) :
    (∫ t in a..b,
      (∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) *
        (f n - ∑' m : ℤ, laplaceBox1D r (t - (m : ℝ)) * f m) ^ 2)) ≤
      (2 / r ^ 2 + 1 / 12) * ∑' n : ℤ, (f (n + 1) - f n) ^ 2 := by
  have hH : 0 ≤ H := le_trans (abs_nonneg _) (hf 0)
  let μ (t : ℝ) : ℝ := ∑' m : ℤ, laplaceBox1D r (t - (m : ℝ)) * f m
  let m2 (t : ℝ) : ℝ := ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * f n ^ 2
  have hf2_bdd : ∀ n : ℤ, |f n ^ 2| ≤ H ^ 2 := fun n => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf n) 2
  have hμ_cont : Continuous μ := continuous_tsum_laplaceBox1D_mul hr hH hf
  have hm2_cont : Continuous m2 := continuous_tsum_laplaceBox1D_mul hr (sq_nonneg H) hf2_bdd
  have hvar_eq : ∀ t : ℝ,
      (∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * (f n - μ t) ^ 2) = m2 t - μ t ^ 2 := by
    intro t
    have hw := summable_laplaceBox1D_int hr t
    have hwf : Summable (fun n : ℤ => laplaceBox1D r (t - (n : ℝ)) * f n) :=
      Summable.of_norm_bounded (hw.mul_right H) fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (laplaceBox1D_pos hr _)]
        exact mul_le_mul_of_nonneg_left (hf n) (le_of_lt (laplaceBox1D_pos hr _))
    have hwf2 : Summable (fun n : ℤ => laplaceBox1D r (t - (n : ℝ)) * f n ^ 2) :=
      Summable.of_norm_bounded (hw.mul_right (H ^ 2)) fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (laplaceBox1D_pos hr _)]
        exact mul_le_mul_of_nonneg_left (hf2_bdd n) (le_of_lt (laplaceBox1D_pos hr _))
    have hexp : (fun n : ℤ => laplaceBox1D r (t - (n : ℝ)) * (f n - μ t) ^ 2) =
        fun n : ℤ => (laplaceBox1D r (t - (n : ℝ)) * f n ^ 2 -
          (2 * μ t) * (laplaceBox1D r (t - (n : ℝ)) * f n)) +
          μ t ^ 2 * laplaceBox1D r (t - (n : ℝ)) := by funext n; ring
    rw [hexp, Summable.tsum_add (hwf2.sub (hwf.mul_left _)) (hw.mul_left _),
        Summable.tsum_sub hwf2 (hwf.mul_left _), tsum_mul_left, tsum_mul_left,
        tsum_laplaceBox1D_int hr t]
    dsimp [m2, μ]; ring
  have hcongr_var :
      (∫ t in a..b, ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * (f n - μ t) ^ 2) =
        ∫ t in a..b, (m2 t - μ t ^ 2) :=
    integral_congr fun t _ => hvar_eq t
  change (∫ t in a..b, ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * (f n - μ t) ^ 2) ≤ _
  rw [hcongr_var]
  let SN (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let varFin (N : ℕ) (t : ℝ) : ℝ :=
    ∑ m ∈ SN N, ∑ n ∈ SN N,
      (1 / 2 : ℝ) * laplaceBox1D r (t - (m : ℝ)) * laplaceBox1D r (t - (n : ℝ)) * (f n - f m) ^ 2
  have hvarFin_alg : ∀ (N : ℕ) (t : ℝ),
      varFin N t =
        (∑ m ∈ SN N, laplaceBox1D r (t - (m : ℝ))) *
          (∑ n ∈ SN N, laplaceBox1D r (t - (n : ℝ)) * f n ^ 2) -
        (∑ n ∈ SN N, laplaceBox1D r (t - (n : ℝ)) * f n) ^ 2 := by
    intro N t
    dsimp [varFin]
    have h1 : ∀ m n : ℤ,
        (1 / 2 : ℝ) * laplaceBox1D r (t - (m : ℝ)) * laplaceBox1D r (t - (n : ℝ)) * (f n - f m) ^ 2 =
        (1 / 2 : ℝ) * (laplaceBox1D r (t - (m : ℝ)) * (laplaceBox1D r (t - (n : ℝ)) * f n ^ 2)) +
        (1 / 2 : ℝ) * ((laplaceBox1D r (t - (m : ℝ)) * f m ^ 2) * laplaceBox1D r (t - (n : ℝ))) -
        (laplaceBox1D r (t - (m : ℝ)) * f m) * (laplaceBox1D r (t - (n : ℝ)) * f n) := by
      intro m n; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  have hfin_bound : ∀ N : ℕ, 1 ≤ N →
      (∫ t in a..b, varFin N t) ≤ (2 / r ^ 2 + 1 / 12) * ∑' n : ℤ, (f (n + 1) - f n) ^ 2 := by
    intro N _
    have hsym_pair : ∀ t : ℝ,
        varFin N t =
          ∑ k ∈ Finset.Icc 1 (2 * N), ∑ m ∈ SN N,
            (if m + (k : ℤ) ∈ SN N then
              laplaceBox1D r (t - (m : ℝ)) * laplaceBox1D r (t - ((m + (k : ℤ) : ℤ) : ℝ)) *
                (f (m + (k : ℤ)) - f m) ^ 2
            else 0) := by
      intro t
      dsimp [varFin]
      have h2half : (∑ m ∈ SN N, ∑ n ∈ SN N,
            (1 / 2 : ℝ) * laplaceBox1D r (t - (m : ℝ)) * laplaceBox1D r (t - (n : ℝ)) * (f n - f m) ^ 2) =
          ∑ m ∈ SN N, ∑ n ∈ SN N,
            if m < n then
              laplaceBox1D r (t - (m : ℝ)) * laplaceBox1D r (t - (n : ℝ)) * (f n - f m) ^ 2
            else 0 := by
        let G (m n : ℤ) : ℝ :=
          laplaceBox1D r (t - (m : ℝ)) * laplaceBox1D r (t - (n : ℝ)) * (f n - f m) ^ 2
        have hG_sym : ∀ m n, G n m = G m n := fun m n => by dsimp [G]; ring
        have hG_diag : ∀ m, G m m = 0 := fun m => by dsimp [G]; ring
        have hswap : (∑ m ∈ SN N, ∑ n ∈ SN N, if n < m then G m n else 0) =
            ∑ m ∈ SN N, ∑ n ∈ SN N, if m < n then G m n else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by
            by_cases h : m < n <;> simp [h, hG_sym n m]
        have htot : (∑ m ∈ SN N, ∑ n ∈ SN N, G m n) =
            (∑ m ∈ SN N, ∑ n ∈ SN N, if m < n then G m n else 0) +
              (∑ m ∈ SN N, ∑ n ∈ SN N, if n < m then G m n else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_
          rcases lt_trichotomy m n with hmn | rfl | hnm
          · simp [hmn, not_lt.mpr (le_of_lt hmn)]
          · simp [hG_diag]
          · simp [hnm, not_lt.mpr (le_of_lt hnm)]
        have hhalf : (∑ m ∈ SN N, ∑ n ∈ SN N, (1 / 2 : ℝ) * G m n) =
            (1 / 2 : ℝ) * ∑ m ∈ SN N, ∑ n ∈ SN N, G m n := by
          simp_rw [← Finset.mul_sum]
        calc (∑ m ∈ SN N, ∑ n ∈ SN N,
                (1 / 2 : ℝ) * laplaceBox1D r (t - (m : ℝ)) * laplaceBox1D r (t - (n : ℝ)) * (f n - f m) ^ 2)
            = (1 / 2 : ℝ) * ∑ m ∈ SN N, ∑ n ∈ SN N, G m n := by
                rw [← hhalf]; exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by
                  dsimp [G]; ring
          _ = ∑ m ∈ SN N, ∑ n ∈ SN N, if m < n then G m n else 0 := by linarith
      rw [h2half, Finset.sum_comm (s := Finset.Icc 1 (2 * N)) (t := SN N)]
      refine Finset.sum_congr rfl fun m hm => ?_
      dsimp [SN] at hm ⊢
      rw [Finset.mem_Icc] at hm
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun n _ => (n - m).toNat) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
      · intro n₁ hn₁ n₂ hn₂ _
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
        omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk
        refine ⟨m + (k : ℤ), ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      · intro n hn
        simp only [Finset.mem_filter] at hn
        have hmk : m + ((n - m).toNat : ℤ) = n := by omega
        rw [hmk]
    have hdiff_cs : ∀ (m : ℤ) (k : ℕ),
        (f (m + (k : ℤ)) - f m) ^ 2 ≤
          (k : ℝ) * ∑ j ∈ Finset.range k, (f (m + (j : ℤ) + 1) - f (m + (j : ℤ))) ^ 2 := by
      intro m k
      have htel : f (m + (k : ℤ)) - f m =
          ∑ j ∈ Finset.range k, (1 : ℝ) * (f (m + (j : ℤ) + 1) - f (m + (j : ℤ))) := by
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ← ih]; push_cast; ring_nf
      rw [htel]
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
        (fun _ => (1 : ℝ)) (fun j => f (m + (j : ℤ) + 1) - f (m + (j : ℤ)))
      simpa using h
    let M : ℕ := Nat.ceil (max (-a) b) + N + 1
    have hM_nn : -(M : ℝ) ≤ (M : ℝ) := by
      have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; linarith
    have h_int_shift : ∀ (m : ℤ), m ∈ SN N → ∀ (k : ℕ),
        (∫ t in a..b, laplaceBox1D r (t - (m : ℝ)) * laplaceBox1D r (t - ((m + (k : ℤ) : ℤ) : ℝ))) ≤
          ∫ s in (-(M : ℝ))..(M : ℝ), laplaceBox1D r s * laplaceBox1D r (s - (k : ℝ)) := by
      intro m hm k
      dsimp [SN] at hm; rw [Finset.mem_Icc] at hm
      have hrew : (∫ t in a..b, laplaceBox1D r (t - (m : ℝ)) * laplaceBox1D r (t - ((m + (k : ℤ) : ℤ) : ℝ))) =
          ∫ s in (a - (m : ℝ))..(b - (m : ℝ)), laplaceBox1D r s * laplaceBox1D r (s - (k : ℝ)) := by
        rw [← intervalIntegral.integral_comp_sub_right
          (fun s : ℝ => laplaceBox1D r s * laplaceBox1D r (s - (k : ℝ))) (m : ℝ) (a := a) (b := b)]
        refine integral_congr fun t _ => ?_
        congr 2; push_cast; ring
      rw [hrew]
      have hc2 : Continuous (fun s : ℝ => laplaceBox1D r s * laplaceBox1D r (s - (k : ℝ))) :=
        (continuous_laplaceBox1D r).mul ((continuous_laplaceBox1D r).comp (continuous_id.sub continuous_const))
      have haM : -(M : ℝ) ≤ a - (m : ℝ) := by
        have h1 : -a ≤ (Nat.ceil (max (-a) b) : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
        have h2 : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.2
        dsimp [M]; push_cast; linarith
      have hbM : b - (m : ℝ) ≤ (M : ℝ) := by
        have h1 : b ≤ (Nat.ceil (max (-a) b) : ℝ) := le_trans (le_max_right _ _) (Nat.le_ceil _)
        have h2 : -(N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        dsimp [M]; push_cast; linarith
      have hsp : (∫ s in (-(M : ℝ))..(M : ℝ), laplaceBox1D r s * laplaceBox1D r (s - (k : ℝ))) =
          (∫ s in (-(M : ℝ))..(a - (m : ℝ)), laplaceBox1D r s * laplaceBox1D r (s - (k : ℝ))) +
            ((∫ s in (a - (m : ℝ))..(b - (m : ℝ)), laplaceBox1D r s * laplaceBox1D r (s - (k : ℝ))) +
              (∫ s in (b - (m : ℝ))..(M : ℝ), laplaceBox1D r s * laplaceBox1D r (s - (k : ℝ)))) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
              (hc2.intervalIntegrable (-M) (a - m)) (hc2.intervalIntegrable (a - m) M),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hc2.intervalIntegrable (a - m) (b - m)) (hc2.intervalIntegrable (b - m) M)]
      have hi1 : 0 ≤ ∫ s in (-(M : ℝ))..(a - (m : ℝ)), laplaceBox1D r s * laplaceBox1D r (s - (k : ℝ)) :=
        integral_nonneg haM fun s _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (le_of_lt (laplaceBox1D_pos hr _))
      have hi2 : 0 ≤ ∫ s in (b - (m : ℝ))..(M : ℝ), laplaceBox1D r s * laplaceBox1D r (s - (k : ℝ)) :=
        integral_nonneg hbM fun s _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (le_of_lt (laplaceBox1D_pos hr _))
      linarith
    let ck (k : ℕ) : ℝ := ∫ s in (-(M : ℝ))..(M : ℝ), laplaceBox1D r s * laplaceBox1D r (s - (k : ℝ))
    have hstep1 : (∫ t in a..b, varFin N t) ≤
        (∑ k ∈ Finset.Icc 1 (2 * N), (k : ℝ) ^ 2 * ck k) *
          ∑' n : ℤ, (f (n + 1) - f n) ^ 2 := by
      simp_rw [hsym_pair]
      rw [intervalIntegral.integral_finsetSum fun k _ =>
        (continuous_finsetSum _ fun m _ => by
          by_cases h : m + (k : ℤ) ∈ SN N <;> simp only [h, ↓reduceIte]
          · exact (((continuous_laplaceBox1D r).comp (continuous_id.sub continuous_const)).mul
              ((continuous_laplaceBox1D r).comp (continuous_id.sub continuous_const))).mul continuous_const
          · exact continuous_const).intervalIntegrable _ _]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [intervalIntegral.integral_finsetSum fun m _ => by
        by_cases h : m + (k : ℤ) ∈ SN N <;> simp only [h, ↓reduceIte]
        · exact (((continuous_laplaceBox1D r).comp (continuous_id.sub continuous_const)).mul
            ((continuous_laplaceBox1D r).comp (continuous_id.sub continuous_const))).mul continuous_const
              |>.intervalIntegrable _ _
        · exact continuous_const.intervalIntegrable _ _]
      have hck_nn : 0 ≤ ck k :=
        integral_nonneg hM_nn fun s _ =>
          mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (le_of_lt (laplaceBox1D_pos hr _))
      have hm_le : ∀ m ∈ SN N,
          (∫ t in a..b,
            if m + (k : ℤ) ∈ SN N then
              laplaceBox1D r (t - (m : ℝ)) * laplaceBox1D r (t - ((m + (k : ℤ) : ℤ) : ℝ)) *
                (f (m + (k : ℤ)) - f m) ^ 2
            else 0) ≤
          ck k * ((k : ℝ) * ∑ j ∈ Finset.range k, (f (m + (j : ℤ) + 1) - f (m + (j : ℤ))) ^ 2) := by
        intro m hm
        by_cases h : m + (k : ℤ) ∈ SN N
        · simp only [h, ↓reduceIte, intervalIntegral.integral_mul_const]
          refine le_trans (mul_le_mul_of_nonneg_right (h_int_shift m hm k) (sq_nonneg _)) ?_
          exact mul_le_mul_of_nonneg_left (hdiff_cs m k) hck_nn
        · simp only [h, ↓reduceIte, intervalIntegral.integral_zero]
          exact mul_nonneg hck_nn (mul_nonneg (Nat.cast_nonneg k)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      refine le_trans (Finset.sum_le_sum hm_le) ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      have hj_le : ∀ j ∈ Finset.range k,
          (∑ m ∈ SN N, (f (m + (j : ℤ) + 1) - f (m + (j : ℤ))) ^ 2) ≤
            ∑' n : ℤ, (f (n + 1) - f n) ^ 2 := by
        intro j _
        let sh : ℤ ≃ ℤ := Equiv.addRight (j : ℤ)
        rw [← sh.tsum_eq]
        exact (hsum_diff.comp_injective sh.injective).sum_le_tsum (SN N) fun _ _ => sq_nonneg _
      have hsum_j : (∑ j ∈ Finset.range k, ∑ m ∈ SN N, (f (m + (j : ℤ) + 1) - f (m + (j : ℤ))) ^ 2) ≤
          (k : ℝ) * ∑' n : ℤ, (f (n + 1) - f n) ^ 2 := by
        calc (∑ j ∈ Finset.range k, ∑ m ∈ SN N, (f (m + (j : ℤ) + 1) - f (m + (j : ℤ))) ^ 2)
            ≤ ∑ _j ∈ Finset.range k, (∑' n : ℤ, (f (n + 1) - f n) ^ 2) := Finset.sum_le_sum hj_le
          _ = (k : ℝ) * ∑' n : ℤ, (f (n + 1) - f n) ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc ck k * ((k : ℝ) * ∑ j ∈ Finset.range k, ∑ m ∈ SN N, (f (m + (j : ℤ) + 1) - f (m + (j : ℤ))) ^ 2)
          ≤ ck k * ((k : ℝ) * ((k : ℝ) * ∑' n : ℤ, (f (n + 1) - f n) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_j (Nat.cast_nonneg k)) hck_nn
        _ = ((k : ℝ) ^ 2 * ck k) * ∑' n : ℤ, (f (n + 1) - f n) ^ 2 := by ring
    have hck_sum_le : (∑ k ∈ Finset.Icc 1 (2 * N), (k : ℝ) ^ 2 * ck k) ≤ 2 / r ^ 2 + 1 / 12 := by
      have hfold : ∀ (K₀ : ℕ) (G : ℝ → ℝ), Continuous G →
          (∫ s in (-(K₀ : ℝ))..(K₀ : ℝ), G s) =
            ∑ q ∈ Finset.Ico (-(K₀ : ℤ)) (K₀ : ℤ), ∫ t in (0 : ℝ)..(1 : ℝ), G (t + (q : ℝ)) := by
        intro K₀ G hGc
        have hnat : ∀ L : ℕ,
            (∫ s in (-(K₀ : ℝ))..(-(K₀ : ℝ) + (L : ℝ)), G s) =
              ∑ j ∈ Finset.range L, ∫ t in (0 : ℝ)..(1 : ℝ), G (t + (-(K₀ : ℤ) + (j : ℤ) : ℝ)) := by
          intro L; induction L with
          | zero => simp
          | succ L ih =>
              have hendp : -(K₀ : ℝ) + ((L + 1 : ℕ) : ℝ) = (-(K₀ : ℝ) + (L : ℝ)) + 1 := by
                push_cast; ring
              rw [Finset.sum_range_succ, ← ih, hendp,
                  ← intervalIntegral.integral_add_adjacent_intervals
                    (hGc.intervalIntegrable _ _) (hGc.intervalIntegrable _ _)]
              congr 1
              have hch := intervalIntegral.integral_comp_add_right G (-(K₀ : ℝ) + (L : ℝ))
                (a := (0 : ℝ)) (b := (1 : ℝ))
              rw [zero_add, add_comm (1 : ℝ)] at hch
              exact hch.symm.trans (integral_congr fun _ _ => rfl)
        have h2M := hnat (2 * K₀)
        rw [show -(K₀ : ℝ) + ((2 * K₀ : ℕ) : ℝ) = (K₀ : ℝ) by push_cast; ring] at h2M
        rw [h2M]
        refine Finset.sum_bij (fun j _ => -(K₀ : ℤ) + (j : ℤ)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro q hq; simp only [Finset.mem_Ico] at hq
          exact ⟨(q + (K₀ : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; refine integral_congr fun t _ => ?_; congr 1; push_cast; ring
      have hck_eq : ∀ k : ℕ, (k : ℝ) ^ 2 * ck k =
          ∫ t in (0 : ℝ)..(1 : ℝ),
            (k : ℝ) ^ 2 * ∑ q ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
              laplaceBox1D r (t + (q : ℝ)) * laplaceBox1D r (t + (q : ℝ) - (k : ℝ)) := by
        intro k
        dsimp [ck]
        rw [hfold M (fun s : ℝ => laplaceBox1D r s * laplaceBox1D r (s - (k : ℝ)))
              ((continuous_laplaceBox1D r).mul ((continuous_laplaceBox1D r).comp (continuous_id.sub continuous_const))),
            ← intervalIntegral.integral_finsetSum
              (f := fun (q : ℤ) (t : ℝ) => laplaceBox1D r (t + (q : ℝ)) * laplaceBox1D r (t + (q : ℝ) - (k : ℝ)))
              (fun _ _ =>
                (((continuous_laplaceBox1D r).comp (continuous_id.add continuous_const)).mul
                  ((continuous_laplaceBox1D r).comp ((continuous_id.add continuous_const).sub continuous_const))).intervalIntegrable _ _),
            ← intervalIntegral.integral_const_mul]
      simp_rw [hck_eq]
      rw [← intervalIntegral.integral_finsetSum
        (f := fun (k : ℕ) (t : ℝ) => (k : ℝ) ^ 2 * ∑ q ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
          laplaceBox1D r (t + (q : ℝ)) * laplaceBox1D r (t + (q : ℝ) - (k : ℝ)))
        (fun k _ =>
          (continuous_const.mul (continuous_finsetSum _
            (f := fun (q : ℤ) (t : ℝ) => laplaceBox1D r (t + (q : ℝ)) * laplaceBox1D r (t + (q : ℝ) - (k : ℝ)))
            fun _ _ =>
              (((continuous_laplaceBox1D r).comp (continuous_id.add continuous_const)).mul
                ((continuous_laplaceBox1D r).comp ((continuous_id.add continuous_const).sub continuous_const))))).intervalIntegrable _ _)]
      let L : ℕ := M + 2 * N
      let SL : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
      have hpt_t : ∀ t : ℝ,
          (∑ k ∈ Finset.Icc 1 (2 * N),
            (k : ℝ) ^ 2 * ∑ q ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
              laplaceBox1D r (t + (q : ℝ)) * laplaceBox1D r (t + (q : ℝ) - (k : ℝ))) ≤
          ∑ v ∈ SL, (t - (v : ℝ)) ^ 2 * laplaceBox1D r (t - (v : ℝ)) := by
        intro t
        have hpair_le :
            (∑ k ∈ Finset.Icc 1 (2 * N),
              (k : ℝ) ^ 2 * ∑ q ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
                laplaceBox1D r (t + (q : ℝ)) * laplaceBox1D r (t + (q : ℝ) - (k : ℝ))) ≤
            ∑ u ∈ SL, ∑ v ∈ SL,
              if u < v then
                ((v : ℝ) - (u : ℝ)) ^ 2 * laplaceBox1D r (t - (u : ℝ)) * laplaceBox1D r (t - (v : ℝ))
              else 0 := by
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product', ← Finset.sum_product']
          let φ : ℕ × ℤ → ℤ × ℤ := fun p => (-p.2, -p.2 + (p.1 : ℤ))
          have hφ_inj : Set.InjOn φ ↑(Finset.Icc 1 (2 * N) ×ˢ Finset.Ico (-(M : ℤ)) (M : ℤ)) := by
            intro ⟨k₁, q₁⟩ _ ⟨k₂, q₂⟩ _ h
            dsimp [φ] at h
            have hq : q₁ = q₂ := by linarith [(Prod.mk.inj h).1]
            subst hq
            have hk : (k₁ : ℤ) = (k₂ : ℤ) := by linarith [(Prod.mk.inj h).2]
            exact Prod.ext (Int.ofNat.inj hk) rfl
          have hφ_sub : (Finset.Icc 1 (2 * N) ×ˢ Finset.Ico (-(M : ℤ)) (M : ℤ)).image φ ⊆ SL ×ˢ SL := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨⟨k, q⟩, hkq, rfl⟩
            simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico] at hkq
            dsimp [φ, SL]
            simp only [Finset.mem_product, Finset.mem_Icc]
            dsimp [L]; omega
          calc (∑ p ∈ Finset.Icc 1 (2 * N) ×ˢ Finset.Ico (-(M : ℤ)) (M : ℤ),
                  (p.1 : ℝ) ^ 2 * (laplaceBox1D r (t + (p.2 : ℝ)) * laplaceBox1D r (t + (p.2 : ℝ) - (p.1 : ℝ))))
              = ∑ p ∈ Finset.Icc 1 (2 * N) ×ˢ Finset.Ico (-(M : ℤ)) (M : ℤ),
                  (fun z : ℤ × ℤ => if z.1 < z.2 then
                    ((z.2 : ℝ) - (z.1 : ℝ)) ^ 2 * laplaceBox1D r (t - (z.1 : ℝ)) * laplaceBox1D r (t - (z.2 : ℝ))
                  else 0) (φ p) := by
                refine Finset.sum_congr rfl fun ⟨k, q⟩ hkq => ?_
                simp only [Finset.mem_product, Finset.mem_Icc] at hkq
                dsimp [φ]
                have hlt : -q < -q + (k : ℤ) := by omega
                rw [ite_eq_left_iff.mpr fun h => absurd hlt h]; push_cast; ring_nf
            _ = ∑ z ∈ (Finset.Icc 1 (2 * N) ×ˢ Finset.Ico (-(M : ℤ)) (M : ℤ)).image φ,
                  (if z.1 < z.2 then
                    ((z.2 : ℝ) - (z.1 : ℝ)) ^ 2 * laplaceBox1D r (t - (z.1 : ℝ)) * laplaceBox1D r (t - (z.2 : ℝ))
                  else 0) :=
              (Finset.sum_image
                (f := fun z : ℤ × ℤ => if z.1 < z.2 then
                  ((z.2 : ℝ) - (z.1 : ℝ)) ^ 2 * laplaceBox1D r (t - (z.1 : ℝ)) * laplaceBox1D r (t - (z.2 : ℝ))
                else 0) hφ_inj).symm
            _ ≤ ∑ z ∈ SL ×ˢ SL,
                  (if z.1 < z.2 then
                    ((z.2 : ℝ) - (z.1 : ℝ)) ^ 2 * laplaceBox1D r (t - (z.1 : ℝ)) * laplaceBox1D r (t - (z.2 : ℝ))
                  else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun z _ _ => by
                  split_ifs
                  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (laplaceBox1D_pos hr _)))
                      (le_of_lt (laplaceBox1D_pos hr _))
                  · norm_num
        have hquad_SL :
            (∑ u ∈ SL, ∑ v ∈ SL,
              if u < v then
                ((v : ℝ) - (u : ℝ)) ^ 2 * laplaceBox1D r (t - (u : ℝ)) * laplaceBox1D r (t - (v : ℝ))
              else 0) ≤
            ∑ v ∈ SL, (t - (v : ℝ)) ^ 2 * laplaceBox1D r (t - (v : ℝ)) := by
          let Hpair (u v : ℤ) : ℝ :=
            ((v : ℝ) - (u : ℝ)) ^ 2 * laplaceBox1D r (t - (u : ℝ)) * laplaceBox1D r (t - (v : ℝ))
          have hsymH : (∑ u ∈ SL, ∑ v ∈ SL, if v < u then Hpair u v else 0) =
              ∑ u ∈ SL, ∑ v ∈ SL, if u < v then Hpair u v else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
              by_cases h : u < v <;> (simp only [h, ↓reduceIte]; try (dsimp [Hpair]; ring))
          have htotH : (∑ u ∈ SL, ∑ v ∈ SL, Hpair u v) =
              2 * ∑ u ∈ SL, ∑ v ∈ SL, if u < v then Hpair u v else 0 := by
            have h1 : (∑ u ∈ SL, ∑ v ∈ SL, Hpair u v) =
                (∑ u ∈ SL, ∑ v ∈ SL, if u < v then Hpair u v else 0) +
                  (∑ u ∈ SL, ∑ v ∈ SL, if v < u then Hpair u v else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => ?_
              rcases lt_trichotomy u v with huv | rfl | hvu
              · simp [huv, not_lt.mpr (le_of_lt huv)]
              · simp [Hpair]
              · simp [hvu, not_lt.mpr (le_of_lt hvu)]
            linarith
          have hexpH : (∑ u ∈ SL, ∑ v ∈ SL, Hpair u v) =
              2 * (∑ u ∈ SL, laplaceBox1D r (t - (u : ℝ))) *
                (∑ v ∈ SL, (t - (v : ℝ)) ^ 2 * laplaceBox1D r (t - (v : ℝ))) -
              2 * (∑ u ∈ SL, (t - (u : ℝ)) * laplaceBox1D r (t - (u : ℝ))) ^ 2 := by
            have hpt : ∀ u v : ℤ, Hpair u v =
                laplaceBox1D r (t - (u : ℝ)) * ((t - (v : ℝ)) ^ 2 * laplaceBox1D r (t - (v : ℝ))) +
                ((t - (u : ℝ)) ^ 2 * laplaceBox1D r (t - (u : ℝ))) * laplaceBox1D r (t - (v : ℝ)) -
                2 * ((t - (u : ℝ)) * laplaceBox1D r (t - (u : ℝ))) * ((t - (v : ℝ)) * laplaceBox1D r (t - (v : ℝ))) := by
              intro u v; dsimp [Hpair]; ring
            simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have hm1 : (∑ u ∈ SL, ∑ v ∈ SL,
                laplaceBox1D r (t - (u : ℝ)) * ((t - (v : ℝ)) ^ 2 * laplaceBox1D r (t - (v : ℝ)))) =
                (∑ u ∈ SL, laplaceBox1D r (t - (u : ℝ))) *
                  (∑ v ∈ SL, (t - (v : ℝ)) ^ 2 * laplaceBox1D r (t - (v : ℝ))) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            have hm2 : (∑ u ∈ SL, ∑ v ∈ SL,
                ((t - (u : ℝ)) ^ 2 * laplaceBox1D r (t - (u : ℝ))) * laplaceBox1D r (t - (v : ℝ))) =
                (∑ u ∈ SL, (t - (u : ℝ)) ^ 2 * laplaceBox1D r (t - (u : ℝ))) *
                  (∑ v ∈ SL, laplaceBox1D r (t - (v : ℝ))) := by
              simp_rw [← Finset.mul_sum]
              rw [← Finset.sum_mul]
            have hm3 : (∑ u ∈ SL, ∑ v ∈ SL,
                2 * ((t - (u : ℝ)) * laplaceBox1D r (t - (u : ℝ))) *
                  ((t - (v : ℝ)) * laplaceBox1D r (t - (v : ℝ)))) =
                2 * (∑ u ∈ SL, (t - (u : ℝ)) * laplaceBox1D r (t - (u : ℝ))) ^ 2 := by
              have hpull : ∀ u v : ℤ,
                  2 * ((t - (u : ℝ)) * laplaceBox1D r (t - (u : ℝ))) *
                    ((t - (v : ℝ)) * laplaceBox1D r (t - (v : ℝ))) =
                  2 * (((t - (u : ℝ)) * laplaceBox1D r (t - (u : ℝ))) *
                    ((t - (v : ℝ)) * laplaceBox1D r (t - (v : ℝ)))) := fun _ _ => by ring
              simp_rw [hpull, ← Finset.mul_sum]
              rw [← Finset.sum_mul, sq]
            rw [hm1, hm2, hm3]; ring
          have hw_le1 : (∑ u ∈ SL, laplaceBox1D r (t - (u : ℝ))) ≤ 1 := by
            rw [← tsum_laplaceBox1D_int hr t]
            exact (summable_laplaceBox1D_int hr t).sum_le_tsum SL fun _ _ =>
              le_of_lt (laplaceBox1D_pos hr _)
          have h2nd_nn : 0 ≤ ∑ v ∈ SL, (t - (v : ℝ)) ^ 2 * laplaceBox1D r (t - (v : ℝ)) :=
            Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (le_of_lt (laplaceBox1D_pos hr _))
          have hsq_nn : 0 ≤ (∑ u ∈ SL, (t - (u : ℝ)) * laplaceBox1D r (t - (u : ℝ))) ^ 2 := sq_nonneg _
          have hmul_le := mul_le_mul_of_nonneg_right hw_le1 h2nd_nn
          linarith
        exact le_trans hpair_le hquad_SL
      have hc_lhs01 : Continuous (fun t : ℝ => ∑ k ∈ Finset.Icc 1 (2 * N),
          (k : ℝ) ^ 2 * ∑ q ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
            laplaceBox1D r (t + (q : ℝ)) * laplaceBox1D r (t + (q : ℝ) - (k : ℝ))) :=
        continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_finsetSum _ fun _ _ =>
          (((continuous_laplaceBox1D r).comp (continuous_id.add continuous_const)).mul
            ((continuous_laplaceBox1D r).comp ((continuous_id.add continuous_const).sub continuous_const))))
      have hc_rhs01 : Continuous (fun t : ℝ => ∑ v ∈ SL, (t - (v : ℝ)) ^ 2 * laplaceBox1D r (t - (v : ℝ))) :=
        continuous_finsetSum _ fun _ _ =>
          (((continuous_id.sub continuous_const).pow 2).mul
            ((continuous_laplaceBox1D r).comp (continuous_id.sub continuous_const)))
      have hint_le : (∫ t in (0 : ℝ)..(1 : ℝ),
          ∑ k ∈ Finset.Icc 1 (2 * N),
            (k : ℝ) ^ 2 * ∑ q ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
              laplaceBox1D r (t + (q : ℝ)) * laplaceBox1D r (t + (q : ℝ) - (k : ℝ))) ≤
          ∫ t in (0 : ℝ)..(1 : ℝ),
            ∑ v ∈ SL, (t - (v : ℝ)) ^ 2 * laplaceBox1D r (t - (v : ℝ)) :=
        integral_mono_on (by norm_num) (hc_lhs01.intervalIntegrable _ _) (hc_rhs01.intervalIntegrable _ _)
          fun t _ => hpt_t t
      refine le_trans hint_le ?_
      rw [intervalIntegral.integral_finsetSum
        (f := fun (v : ℤ) (t : ℝ) => (t - (v : ℝ)) ^ 2 * laplaceBox1D r (t - (v : ℝ)))
        fun _ _ =>
          ((((continuous_id.sub continuous_const).pow 2).mul
            ((continuous_laplaceBox1D r).comp (continuous_id.sub continuous_const)))).intervalIntegrable _ _]
      have htile : (∑ v ∈ SL, ∫ t in (0 : ℝ)..(1 : ℝ), (t - (v : ℝ)) ^ 2 * laplaceBox1D r (t - (v : ℝ))) =
          ∫ u in (-(L : ℝ))..((L : ℝ) + 1), u ^ 2 * laplaceBox1D r u := by
        have hc_u : Continuous (fun u : ℝ => u ^ 2 * laplaceBox1D r u) :=
          (continuous_pow 2).mul (continuous_laplaceBox1D r)
        have hchg : ∀ v : ℤ,
            (∫ t in (0 : ℝ)..(1 : ℝ), (t - (v : ℝ)) ^ 2 * laplaceBox1D r (t - (v : ℝ))) =
              ∫ u in (-(v : ℝ))..(1 - (v : ℝ)), u ^ 2 * laplaceBox1D r u := fun v => by
          simpa using intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ 2 * laplaceBox1D r u) (v : ℝ)
            (a := (0 : ℝ)) (b := (1 : ℝ))
        simp_rw [hchg]
        dsimp [SL]
        have hbij : (∑ v ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              ∫ u in (-(v : ℝ))..(1 - (v : ℝ)), u ^ 2 * laplaceBox1D r u) =
            ∑ j ∈ Finset.range (2 * L + 1),
              ∫ u in (-(L : ℝ) + (j : ℝ))..(-(L : ℝ) + ((j + 1 : ℕ) : ℝ)), u ^ 2 * laplaceBox1D r u := by
          refine Finset.sum_bij (fun v _ => ((L : ℤ) - v).toNat) ?_ ?_ ?_ ?_
          · intro v hv; simp only [Finset.mem_Icc, Finset.mem_range] at hv ⊢; omega
          · intro v₁ hv₁ v₂ hv₂ _; simp only [Finset.mem_Icc] at hv₁ hv₂; omega
          · intro j hj; simp only [Finset.mem_range] at hj
            exact ⟨(L : ℤ) - (j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro v hv
            simp only [Finset.mem_Icc] at hv
            have hj : (((L : ℤ) - v).toNat : ℝ) = (L : ℝ) - (v : ℝ) := by
              have : (((L : ℤ) - v).toNat : ℤ) = (L : ℤ) - v := Int.toNat_of_nonneg (by omega)
              exact_mod_cast this
            push_cast; rw [hj]; ring_nf
        rw [hbij]
        have hrec : ∀ K : ℕ,
            (∑ j ∈ Finset.range K,
              ∫ u in (-(L : ℝ) + (j : ℝ))..(-(L : ℝ) + ((j + 1 : ℕ) : ℝ)), u ^ 2 * laplaceBox1D r u) =
            ∫ u in (-(L : ℝ))..(-(L : ℝ) + (K : ℝ)), u ^ 2 * laplaceBox1D r u := by
          intro K; induction K with
          | zero => simp
          | succ K ih =>
              rw [Finset.sum_range_succ, ih,
                  intervalIntegral.integral_add_adjacent_intervals
                    (hc_u.intervalIntegrable _ _) (hc_u.intervalIntegrable _ _)]
        rw [hrec (2 * L + 1)]
        congr 1; push_cast; ring
      rw [htile]
      let K : ℝ := (L : ℝ) + 1
      have hK_half : 1 / 2 ≤ K := by dsimp [K]; have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L; linarith
      have hc_u : Continuous (fun u : ℝ => u ^ 2 * laplaceBox1D r u) :=
        (continuous_pow 2).mul (continuous_laplaceBox1D r)
      have hen : (∫ u in (-(L : ℝ))..((L : ℝ) + 1), u ^ 2 * laplaceBox1D r u) ≤
          ∫ u in (-K)..K, u ^ 2 * laplaceBox1D r u := by
        have hsp : (∫ u in (-K)..K, u ^ 2 * laplaceBox1D r u) =
            (∫ u in (-K)..(-(L : ℝ)), u ^ 2 * laplaceBox1D r u) +
              (∫ u in (-(L : ℝ))..K, u ^ 2 * laplaceBox1D r u) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hc_u.intervalIntegrable _ _) (hc_u.intervalIntegrable _ _)).symm
        have h1 : 0 ≤ ∫ u in (-K)..(-(L : ℝ)), u ^ 2 * laplaceBox1D r u :=
          integral_nonneg (by dsimp [K]; linarith) fun _ _ =>
            mul_nonneg (sq_nonneg _) (le_of_lt (laplaceBox1D_pos hr _))
        dsimp [K] at hsp h1 ⊢
        linarith
      exact le_trans hen (integral_sq_mul_laplaceBox1D_le hr hK_half)
    exact le_trans hstep1 (mul_le_mul_of_nonneg_right hck_sum_le
      (tsum_nonneg fun _ => sq_nonneg _))
  let R : ℝ := max (|a|) (|b|) + 1
  have hlim_int : Tendsto (fun N : ℕ => ∫ t in a..b, varFin N t) atTop
      (𝓝 (∫ t in a..b, (m2 t - μ t ^ 2))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    let Cmaj : ℝ := (b - a + 1) * (4 * H ^ 2 * Real.exp (r * R))
    have hmaj0 : Tendsto (fun N : ℕ => Cmaj * Real.exp (-r * (N : ℝ))) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun N : ℕ => Real.exp (-r * (N : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)
      simpa using hexp0.const_mul Cmaj
    refine squeeze_zero_norm' ?_ hmaj0
    filter_upwards [eventually_ge_atTop (Nat.ceil R + 1)] with N hN
    have hNR : R ≤ (N : ℝ) := le_trans (Nat.le_ceil R) (by exact_mod_cast le_trans (Nat.le_succ _) hN)
    have hcont_fin : Continuous (varFin N) :=
      continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
        (((continuous_const.mul ((continuous_laplaceBox1D r).comp (continuous_id.sub continuous_const))).mul
          ((continuous_laplaceBox1D r).comp (continuous_id.sub continuous_const))).mul continuous_const)
    try rw [norm_norm]
    rw [norm_sub_rev,
        ← intervalIntegral.integral_sub (f := fun t => m2 t - μ t ^ 2) (g := varFin N)
          ((hm2_cont.sub (hμ_cont.pow 2)).intervalIntegrable _ _)
          (hcont_fin.intervalIntegrable _ _),
        Real.norm_eq_abs]
    have hpt_err : ∀ t ∈ Icc a b,
        |(m2 t - μ t ^ 2) - varFin N t| ≤ 4 * H ^ 2 * Real.exp (r * R) * Real.exp (-r * (N : ℝ)) := by
      intro t ht
      have htR : |t| ≤ R := by
        dsimp [R]; rw [abs_le]
        have haR : -max (|a|) (|b|) ≤ a := by
          have := neg_abs_le a; linarith [le_max_left (|a|) (|b|)]
        have hbR : b ≤ max (|a|) (|b|) := le_trans (le_abs_self b) (le_max_right _ _)
        constructor <;> linarith [ht.1, ht.2]
      rw [hvarFin_alg N t]
      let s1 := ∑ m ∈ SN N, laplaceBox1D r (t - (m : ℝ))
      let s2 := ∑ n ∈ SN N, laplaceBox1D r (t - (n : ℝ)) * f n ^ 2
      let sf := ∑ n ∈ SN N, laplaceBox1D r (t - (n : ℝ)) * f n
      have e1 := abs_tsum_sub_sum_Icc_laplaceBox1D_le hr zero_le_one (g := fun _ => (1 : ℝ))
        (fun _ => by norm_num) hNR htR
      simp only [mul_one, one_mul, tsum_laplaceBox1D_int hr t] at e1
      have e2 := abs_tsum_sub_sum_Icc_laplaceBox1D_le hr (sq_nonneg H) hf2_bdd hNR htR
      have ef := abs_tsum_sub_sum_Icc_laplaceBox1D_le hr hH hf hNR htR
      change |1 - s1| ≤ _ at e1
      change |m2 t - s2| ≤ _ at e2
      change |μ t - sf| ≤ _ at ef
      have hs2_le : |s2| ≤ H ^ 2 := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (le_of_lt (laplaceBox1D_pos hr _)) (sq_nonneg _))]
        have h1 : s2 ≤ ∑ n ∈ SN N, laplaceBox1D r (t - (n : ℝ)) * H ^ 2 :=
          Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (by
            have := hf2_bdd n; rwa [abs_of_nonneg (sq_nonneg _)] at this) (le_of_lt (laplaceBox1D_pos hr _))
        rw [← Finset.sum_mul] at h1
        have hw1 : s1 ≤ 1 := by
          rw [← tsum_laplaceBox1D_int hr t]
          exact (summable_laplaceBox1D_int hr t).sum_le_tsum (SN N) fun _ _ => le_of_lt (laplaceBox1D_pos hr _)
        nlinarith
      have hμ_sf : |μ t + sf| ≤ 2 * H := by
        have hμ_le : |μ t| ≤ H := by
          have hw := summable_laplaceBox1D_int hr t
          have hwf : Summable (fun n : ℤ => laplaceBox1D r (t - (n : ℝ)) * f n) :=
            Summable.of_norm_bounded (hw.mul_right H) fun n => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (laplaceBox1D_pos hr _)]
              exact mul_le_mul_of_nonneg_left (hf n) (le_of_lt (laplaceBox1D_pos hr _))
          have hn := norm_tsum_le_tsum_norm hwf.norm
          rw [Real.norm_eq_abs] at hn
          refine le_trans hn ?_
          have h1 : (∑' n : ℤ, ‖laplaceBox1D r (t - (n : ℝ)) * f n‖) ≤ ∑' n : ℤ, laplaceBox1D r (t - (n : ℝ)) * H :=
            hwf.norm.tsum_le_tsum (fun n => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (laplaceBox1D_pos hr _)]
              exact mul_le_mul_of_nonneg_left (hf n) (le_of_lt (laplaceBox1D_pos hr _))) (hw.mul_right H)
          rw [tsum_mul_right, tsum_laplaceBox1D_int hr t, one_mul] at h1; exact h1
        have hsf_le : |sf| ≤ H := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          have h1 : (∑ n ∈ SN N, |laplaceBox1D r (t - (n : ℝ)) * f n|) ≤
              ∑ n ∈ SN N, laplaceBox1D r (t - (n : ℝ)) * H :=
            Finset.sum_le_sum fun n _ => by
              rw [abs_mul, abs_of_pos (laplaceBox1D_pos hr _)]
              exact mul_le_mul_of_nonneg_left (hf n) (le_of_lt (laplaceBox1D_pos hr _))
          rw [← Finset.sum_mul] at h1
          have hw1 : s1 ≤ 1 := by
            rw [← tsum_laplaceBox1D_int hr t]
            exact (summable_laplaceBox1D_int hr t).sum_le_tsum (SN N) fun _ _ => le_of_lt (laplaceBox1D_pos hr _)
          nlinarith
        exact le_trans (abs_add_le _ _) (by linarith)
      have hdecomp : (m2 t - μ t ^ 2) - (s1 * s2 - sf ^ 2) =
          (m2 t - s2) + (1 - s1) * s2 - (μ t + sf) * (μ t - sf) := by ring
      rw [hdecomp]
      calc |(m2 t - s2) + (1 - s1) * s2 - (μ t + sf) * (μ t - sf)|
          ≤ |(m2 t - s2) + (1 - s1) * s2| + |(μ t + sf) * (μ t - sf)| := abs_sub _ _
        _ ≤ |m2 t - s2| + |(1 - s1) * s2| + |(μ t + sf) * (μ t - sf)| := by
            linarith [abs_add_le (m2 t - s2) ((1 - s1) * s2)]
        _ = |m2 t - s2| + |1 - s1| * |s2| + |μ t + sf| * |μ t - sf| := by rw [abs_mul, abs_mul]
        _ ≤ H ^ 2 * Real.exp (r * R) * Real.exp (-r * (N : ℝ)) +
              (Real.exp (r * R) * Real.exp (-r * (N : ℝ))) * H ^ 2 +
              (2 * H) * (H * Real.exp (r * R) * Real.exp (-r * (N : ℝ))) := by
            have p1 : |1 - s1| * |s2| ≤ (Real.exp (r * R) * Real.exp (-r * (N : ℝ))) * H ^ 2 :=
              mul_le_mul e1 hs2_le (abs_nonneg _) (by positivity)
            have p2 : |μ t + sf| * |μ t - sf| ≤ (2 * H) * (H * Real.exp (r * R) * Real.exp (-r * (N : ℝ))) :=
              mul_le_mul hμ_sf ef (abs_nonneg _) (by positivity)
            linarith
        _ = 4 * H ^ 2 * Real.exp (r * R) * Real.exp (-r * (N : ℝ)) := by ring
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs hab) ?_
    have hc_err : Continuous (fun t => |(m2 t - μ t ^ 2) - varFin N t|) :=
      ((hm2_cont.sub (hμ_cont.pow 2)).sub hcont_fin).abs
    have hint_c : (∫ t in a..b, |(m2 t - μ t ^ 2) - varFin N t|) ≤
        ∫ _ in a..b, (4 * H ^ 2 * Real.exp (r * R) * Real.exp (-r * (N : ℝ))) :=
      integral_mono_on hab
        (hc_err.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hpt_err
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_c
    refine le_trans hint_c ?_
    dsimp [Cmaj]
    have hpos : 0 ≤ 4 * H ^ 2 * Real.exp (r * R) * Real.exp (-r * (N : ℝ)) := by positivity
    nlinarith
  exact le_of_tendsto hlim_int (by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    exact hfin_bound N hN1)

/-! ### 5. Globally `C¹` Compactly Supported 1D Cutoff `cutoff1D R` -/

noncomputable def tent1D (a u : ℝ) : ℝ :=
  max 0 (1 - |u| / a)

theorem continuous_tent1D (a : ℝ) : Continuous (tent1D a) :=
  continuous_const.max (continuous_const.sub (continuous_abs.div_const a))

theorem tent1D_nonneg (a u : ℝ) : 0 ≤ tent1D a u := le_max_left _ _

theorem tent1D_le_one {a : ℝ} (ha : 0 < a) (u : ℝ) : tent1D a u ≤ 1 := by
  unfold tent1D
  exact max_le zero_le_one (by have : 0 ≤ |u| / a := div_nonneg (abs_nonneg _) (le_of_lt ha); linarith)

theorem tent1D_eq_zero_of_le {a u : ℝ} (ha : 0 < a) (hu : a ≤ |u|) : tent1D a u = 0 := by
  unfold tent1D
  have : 1 ≤ |u| / a := (one_le_div ha).mpr hu
  exact max_eq_left (by linarith)

theorem integral_tent1D_eq {a : ℝ} (ha : 0 < a) :
    (∫ u in (-a)..a, tent1D a u) = a := by
  have hc := continuous_tent1D a
  have heven : ∀ u, tent1D a (-u) = tent1D a u := fun u => by unfold tent1D; rw [abs_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-a) 0) (hc.intervalIntegrable 0 a)]
  have hneg := intervalIntegral.integral_comp_neg (tent1D a) (a := (0 : ℝ)) (b := a)
  simp only [neg_zero, heven] at hneg
  have hpos : (∫ u in (0 : ℝ)..a, tent1D a u) = a / 2 := by
    have hcongr : (∫ u in (0 : ℝ)..a, tent1D a u) = ∫ u in (0 : ℝ)..a, (1 - u / a) := by
      refine integral_congr fun u hu => ?_
      rw [uIcc_of_le (le_of_lt ha)] at hu
      unfold tent1D; rw [abs_of_nonneg hu.1]
      have : u / a ≤ 1 := (div_le_one ha).mpr hu.2
      exact max_eq_right (by linarith)
    rw [hcongr]
    let F (u : ℝ) : ℝ := u - u ^ 2 / (2 * a)
    have hd : ∀ u ∈ uIcc (0 : ℝ) a, HasDerivAt F (1 - u / a) u := fun u _ => by
      have h := (hasDerivAt_id' u).sub ((hasDerivAt_pow 2 u).div_const (2 * a))
      refine h.congr_deriv ?_; have ha_ne : a ≠ 0 := ne_of_gt ha; field_simp [ha_ne]; ring
    rw [integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub (continuous_id.div_const a)).intervalIntegrable _ _)]
    dsimp [F]; have ha_ne : a ≠ 0 := ne_of_gt ha; field_simp [ha_ne]; ring
  linarith

noncomputable def cutoffSlope1D (R u : ℝ) : ℝ :=
  (2 / R) * tent1D (R / 2) (u + 3 * R / 2) - (2 / R) * tent1D (R / 2) (u - 3 * R / 2)

theorem continuous_cutoffSlope1D (R : ℝ) : Continuous (cutoffSlope1D R) :=
  (continuous_const.mul ((continuous_tent1D (R / 2)).comp (continuous_id.add continuous_const))).sub
    (continuous_const.mul ((continuous_tent1D (R / 2)).comp (continuous_id.sub continuous_const)))

theorem abs_cutoffSlope1D_le {R : ℝ} (hR : 0 < R) (u : ℝ) :
    |cutoffSlope1D R u| ≤ 2 / R := by
  unfold cutoffSlope1D
  by_cases hu : 0 ≤ u
  · rw [tent1D_eq_zero_of_le (by linarith) (by rw [abs_of_nonneg (by linarith)]; linarith : R / 2 ≤ |u + 3 * R / 2|),
        mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 / R),
        abs_of_nonneg (tent1D_nonneg _ _)]
    exact mul_le_of_le_one_right (by positivity) (tent1D_le_one (by linarith) _)
  · rw [not_le] at hu
    rw [tent1D_eq_zero_of_le (by linarith) (by rw [abs_of_nonpos (by linarith)]; linarith : R / 2 ≤ |u - 3 * R / 2|),
        mul_zero, sub_zero, abs_mul, abs_of_pos (by positivity : 0 < 2 / R),
        abs_of_nonneg (tent1D_nonneg _ _)]
    exact mul_le_of_le_one_right (by positivity) (tent1D_le_one (by linarith) _)

noncomputable def cutoff1D (R t : ℝ) : ℝ :=
  ∫ u in (-2 * R)..t, cutoffSlope1D R u

theorem hasDerivAt_cutoff1D (R t : ℝ) :
    HasDerivAt (cutoff1D R) (cutoffSlope1D R t) t := by
  have hc := continuous_cutoffSlope1D R
  exact integral_hasDerivAt_right (hc.intervalIntegrable (-2 * R) t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

theorem continuous_cutoff1D (R : ℝ) : Continuous (cutoff1D R) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_cutoff1D R t).continuousAt

theorem cutoff1D_neg_two (R : ℝ) : cutoff1D R (-(2 * R)) = 0 := by
  unfold cutoff1D; rw [show -(2 * R) = -2 * R by ring]; exact intervalIntegral.integral_same

theorem cutoff1D_eq_one_on {R t : ℝ} (hR : 0 < R) (ht : t ∈ Icc (-R) R) :
    cutoff1D R t = 1 := by
  unfold cutoff1D
  have hc := continuous_cutoffSlope1D R
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-2 * R) (-R))
        (hc.intervalIntegrable (-R) t)]
  have hzero : (∫ u in (-R)..t, cutoffSlope1D R u) = 0 := by
    have hcongr : (∫ u in (-R)..t, cutoffSlope1D R u) = ∫ _ in (-R)..t, (0 : ℝ) := by
      refine integral_congr fun u hu => ?_
      rw [uIcc_of_le ht.1] at hu
      unfold cutoffSlope1D
      rw [tent1D_eq_zero_of_le (by linarith) (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1]),
          tent1D_eq_zero_of_le (by linarith) (by rw [abs_of_nonpos (by linarith [hu.2, ht.2])]; linarith [hu.2, ht.2])]
      ring
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hzero, add_zero]
  have hcongr : (∫ u in (-2 * R)..(-R), cutoffSlope1D R u) =
      (2 / R) * ∫ u in (-2 * R)..(-R), tent1D (R / 2) (u + 3 * R / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    unfold cutoffSlope1D
    rw [tent1D_eq_zero_of_le (u := u - 3 * R / 2) (by linarith)
      (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2])]
    ring
  rw [hcongr]
  have hchg := intervalIntegral.integral_comp_add_right (tent1D (R / 2)) (3 * R / 2)
    (a := -2 * R) (b := -R)
  rw [show -2 * R + 3 * R / 2 = -(R / 2) by ring, show -R + 3 * R / 2 = R / 2 by ring] at hchg
  rw [hchg, integral_tent1D_eq (by linarith)]
  have hR_ne : R ≠ 0 := ne_of_gt hR
  field_simp [hR_ne]

theorem cutoff1D_pos_two (R : ℝ) : cutoff1D R (2 * R) = 0 := by
  unfold cutoff1D
  have hodd : ∀ u : ℝ, cutoffSlope1D R (-u) = -cutoffSlope1D R u := by
    intro u; unfold cutoffSlope1D tent1D
    rw [show -u + 3 * R / 2 = -(u - 3 * R / 2) by ring,
        show -u - 3 * R / 2 = -(u + 3 * R / 2) by ring, abs_neg, abs_neg]
    ring
  have h := intervalIntegral.integral_comp_neg (cutoffSlope1D R) (a := -2 * R) (b := 2 * R)
  rw [show -(-2 * R) = 2 * R by ring, show -(2 * R) = -2 * R by ring] at h
  simp only [hodd, intervalIntegral.integral_neg] at h
  linarith

theorem cutoff1D_bounds_on {R t : ℝ} (hR : 0 < R) (ht : t ∈ Icc (-(2 * R)) (2 * R)) :
    0 ≤ cutoff1D R t ∧ cutoff1D R t ≤ 1 := by
  have hc := continuous_cutoffSlope1D R
  by_cases ht1 : t ≤ -R
  · have hsl_nn : ∀ u ∈ Icc (-2 * R) (-R), 0 ≤ cutoffSlope1D R u := by
      intro u hu; unfold cutoffSlope1D
      rw [tent1D_eq_zero_of_le (u := u - 3 * R / 2) (by linarith)
        (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2]),
          mul_zero, sub_zero]
      exact mul_nonneg (by positivity) (tent1D_nonneg _ _)
    have h0 : 0 ≤ cutoff1D R t := by
      unfold cutoff1D
      exact integral_nonneg (by linarith [ht.1]) fun u hu => hsl_nn u ⟨hu.1, le_trans hu.2 ht1⟩
    have h1 : cutoff1D R t ≤ 1 := by
      rw [← cutoff1D_eq_one_on hR ⟨le_rfl, by linarith⟩]
      unfold cutoff1D
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-2 * R) t)
            (hc.intervalIntegrable t (-R))]
      have hrem : 0 ≤ ∫ u in t..(-R), cutoffSlope1D R u :=
        integral_nonneg ht1 fun u hu => hsl_nn u ⟨le_trans (by linarith [ht.1]) hu.1, hu.2⟩
      linarith
    exact ⟨h0, h1⟩
  · rw [not_le] at ht1
    by_cases ht2 : t ≤ R
    · rw [cutoff1D_eq_one_on hR ⟨le_of_lt ht1, ht2⟩]; exact ⟨zero_le_one, le_rfl⟩
    · rw [not_le] at ht2
      have hsl_np : ∀ u ∈ Icc R (2 * R), cutoffSlope1D R u ≤ 0 := by
        intro u hu; unfold cutoffSlope1D
        rw [tent1D_eq_zero_of_le (u := u + 3 * R / 2) (by linarith)
          (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.1]),
            mul_zero, zero_sub, neg_nonpos]
        exact mul_nonneg (by positivity) (tent1D_nonneg _ _)
      have h1 : cutoff1D R t ≤ 1 := by
        rw [← cutoff1D_eq_one_on hR ⟨by linarith, le_rfl⟩]
        unfold cutoff1D
        rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-2 * R) R)
              (hc.intervalIntegrable R t)]
        have hrem : (∫ u in R..t, cutoffSlope1D R u) ≤ 0 := by
          have := integral_nonneg (μ := volume) (le_of_lt ht2) fun u hu => neg_nonneg.mpr (hsl_np u ⟨hu.1, le_trans hu.2 ht.2⟩)
          rwa [intervalIntegral.integral_neg, neg_nonneg] at this
        linarith
      have h0 : 0 ≤ cutoff1D R t := by
        have htop := cutoff1D_pos_two R
        unfold cutoff1D at htop ⊢
        rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-2 * R) t)
              (hc.intervalIntegrable t (2 * R))] at htop
        have hrem : (∫ u in t..(2 * R), cutoffSlope1D R u) ≤ 0 := by
          have := integral_nonneg (μ := volume) ht.2 fun u hu => neg_nonneg.mpr (hsl_np u ⟨le_trans (le_of_lt ht2) hu.1, hu.2⟩)
          rwa [intervalIntegral.integral_neg, neg_nonneg] at this
        linarith
      exact ⟨h0, h1⟩

end TruthMines.Results.YangMills4DStationaryGap
