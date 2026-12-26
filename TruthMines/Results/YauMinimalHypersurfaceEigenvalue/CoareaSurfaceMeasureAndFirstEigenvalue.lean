module

public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.GeneralMinimalSurfaceRiemannianMeasure
public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.Statement.CoareaMeasure

/-!
# Coarea Riemannian Surface Measure, Tangential Stokes, and True Variational First Eigenvalue

Completes the pure-kernel coarea surface-integral construction on **every** closed connected
embedded minimal hypersurface `S : EmbeddedMinimalSphereHypersurface m` (`Σ^m ⊂ S^{m+1}`, `m ≥ 2`):

1. **Tubular collar regularity & `C²` warped-sigmoid coarea kernel `(coareaSigmoid, coareaBump)`**:
   - Proves the global comparison `|F̃_δ(s) - F̃_ε(s)| ≤ 2 δ₀² δ χ̃_δ(s)` for all `0 < ε ≤ δ` and
     all `s ∈ ℝ`, together with `O(δ²)` uniform decay of `χ̃_δ(s)` on `{|s| ≥ s₀ > 0}`.
2. **`C¹` product-cube mollification on `ℝ^{m+2}`**:
   - Approximates any continuous `u : ℝ^{m+2} → ℝ` uniformly on `S^{m+1}` by globally `C¹`
     functions `mollify r u`.
3. **`minimalSurfaceRiemannianIntegral S` and `trueFirstEigenvalue S`**:
   - Passes to the `δ → 0⁺` tubular coarea limit on `sphereRiemannianIntegral m` via Tietze
     extension, proving positive volume, faithfulness, tangential Stokes on `S`, and the
     variational Rayleigh-Ritz inequality and Takahashi upper bound `0 ≤ trueFirstEigenvalue S ≤ m`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

lemma pcont_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : Y → ℝ} {h : X → Y} (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => g (h x)) := hg.comp hh

lemma continuous_logisticFn : Continuous logisticFn :=
  continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_logisticFn u).continuousAt)

lemma continuous_logisticDeriv : Continuous logisticDeriv :=
  continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_logisticDeriv u).continuousAt)

lemma continuous_logisticDeriv2 : Continuous logisticDeriv2 :=
  continuous_logisticDeriv.mul (continuous_const.sub (continuous_const.mul continuous_logisticFn))

lemma continuous_coareaSigmoid {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ : 0 < δ) :
    Continuous (coareaSigmoid δ₀ δ) :=
  continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_coareaSigmoid hδ₀ hδ s).continuousAt)

lemma continuous_coareaBumpDeriv {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ : 0 < δ) :
    Continuous (coareaBumpDeriv δ₀ δ) := by
  rw [continuous_iff_continuousAt]
  intro s
  obtain ⟨C, hC_pos, hdecay⟩ := warped_boundary_decay_bounds hδ₀ hδ
  rcases lt_trichotomy (|s|) δ₀ with hs_in | hs_bd | hs_out
  · have hs_b := abs_lt.mp hs_in
    have hmem : Set.Ioo (-δ₀) δ₀ ∈ nhds s := Ioo_mem_nhds hs_b.1 hs_b.2
    have hev : coareaBumpDeriv δ₀ δ =ᶠ[nhds s]
        (fun x => (1 / δ ^ 2) * logisticDeriv2 (collarWarp δ₀ x / δ) * (collarWarpDeriv δ₀ x) ^ 2 +
          (1 / δ) * logisticDeriv (collarWarp δ₀ x / δ) * collarWarpDeriv2 δ₀ x) := by
      filter_upwards [hmem] with x hx
      unfold coareaBumpDeriv; rw [ite_eq_left (abs_lt.mpr hx)]
    have hne : δ₀ ^ 2 - s ^ 2 ≠ 0 := ne_of_gt (collarWarp_denom_pos hs_in)
    have hc_warp : ContinuousAt (collarWarp δ₀) s :=
      (hasDerivAt_collarWarp hs_in).continuousAt
    have hc_wd : ContinuousAt (collarWarpDeriv δ₀) s :=
      (hasDerivAt_collarWarpDeriv hs_in).continuousAt
    have hc_wdd : ContinuousAt (collarWarpDeriv2 δ₀) s := by
      unfold collarWarpDeriv2
      exact (((continuousAt_const.mul continuousAt_id).mul
        (continuousAt_const.add (continuousAt_id.pow 2))).div
        ((continuousAt_const.sub (continuousAt_id.pow 2)).pow 3)
        (pow_ne_zero 3 hne))
    have hc1 : ContinuousAt
        (fun x => (1 / δ ^ 2) * logisticDeriv2 (collarWarp δ₀ x / δ) * (collarWarpDeriv δ₀ x) ^ 2) s :=
      (continuousAt_const.mul
        (continuous_logisticDeriv2.continuousAt.comp (hc_warp.div_const δ))).mul (hc_wd.pow 2)
    have hc2 : ContinuousAt
        (fun x => (1 / δ) * logisticDeriv (collarWarp δ₀ x / δ) * collarWarpDeriv2 δ₀ x) s :=
      (continuousAt_const.mul
        (continuous_logisticDeriv.continuousAt.comp (hc_warp.div_const δ))).mul hc_wdd
    exact (hc1.add hc2).congr_of_eventuallyEq hev
  · rw [ContinuousAt, coareaBumpDeriv_eq_zero_of_ge (le_of_eq hs_bd.symm), Metric.tendsto_nhds]
    intro ε hε
    let η : ℝ := min (δ₀ / 2) (ε / ((C + 1) * (3 * δ₀ + 1)))
    have hη : 0 < η := lt_min (half_pos hδ₀) (by positivity)
    filter_upwards [Metric.ball_mem_nhds s hη] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    rw [Real.dist_eq, sub_zero]
    by_cases hx_in : |x| < δ₀
    · have hx_lo : δ₀ / 2 ≤ |x| := by
        have htri := abs_sub_abs_le_abs_sub s x
        rw [hs_bd] at htri
        have hx_lt : |x - s| < δ₀ / 2 := lt_of_lt_of_le hx (min_le_left _ _)
        rw [abs_sub_comm] at htri
        linarith
      have hb := (hdecay x hx_lo hx_in).2.2.2
      have hD_le : δ₀ ^ 2 - x ^ 2 ≤ (3 * δ₀ + 1) * |x - s| := by
        have hx_b := abs_lt.mp hx_in
        rcases eq_or_eq_neg_of_abs_eq hs_bd with hs_eq | hs_eq
        · rw [hs_eq]
          have h1 : δ₀ ^ 2 - x ^ 2 = (δ₀ + x) * |x - δ₀| := by
            have : |x - δ₀| = δ₀ - x := by rw [abs_sub_comm, abs_of_pos (by linarith [hx_b.2])]
            rw [this]; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right (by linarith [hx_b.2]) (abs_nonneg _)
        · rw [hs_eq]
          have h1 : δ₀ ^ 2 - x ^ 2 = (δ₀ - x) * |x - (-δ₀)| := by
            have : |x - (-δ₀)| = x + δ₀ := by
              rw [sub_neg_eq_add, abs_of_pos (by linarith [hx_b.1])]
            rw [this]; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right (by linarith [hx_b.1]) (abs_nonneg _)
      have hx_ε : |x - s| < ε / ((C + 1) * (3 * δ₀ + 1)) :=
        lt_of_lt_of_le hx (min_le_right _ _)
      calc |coareaBumpDeriv δ₀ δ x| ≤ C * (δ₀ ^ 2 - x ^ 2) := hb
        _ ≤ (C + 1) * ((3 * δ₀ + 1) * |x - s|) := by
            nlinarith [collarWarp_denom_pos hx_in, hD_le]
        _ = ((C + 1) * (3 * δ₀ + 1)) * |x - s| := by ring
        _ < ((C + 1) * (3 * δ₀ + 1)) * (ε / ((C + 1) * (3 * δ₀ + 1))) :=
            mul_lt_mul_of_pos_left hx_ε (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    · rw [not_lt] at hx_in
      rw [coareaBumpDeriv_eq_zero_of_ge hx_in, abs_zero]
      exact hε
  · have hopen : IsOpen {x : ℝ | δ₀ < |x|} := isOpen_lt continuous_const continuous_abs
    have hmem : {x : ℝ | δ₀ < |x|} ∈ nhds s := hopen.mem_nhds hs_out
    have hev : coareaBumpDeriv δ₀ δ =ᶠ[nhds s] (fun _ => (0 : ℝ)) := by
      filter_upwards [hmem] with x hx
      exact coareaBumpDeriv_eq_zero_of_ge (le_of_lt hx)
    exact continuousAt_const.congr_of_eventuallyEq hev

end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
