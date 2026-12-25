module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.LinearWaveExistence
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveDataJet

/-! # Smooth Cutoff Matching and Perturbed Harmonic Coordinates

Two helper results used to glue harmonic coordinates across a past null/timelike
boundary in the Hausdorffness proof of the Choquet-Bruhat--Geroch theorem:

* `exists_cutoff_small_jets`: given a smooth map `h : Vec3 → F` on
  `Metric.ball 0 (ε + δ_max)` vanishing identically on `Metric.closedBall 0 ε`,
  for every `N : ℕ` and `μ > 0`, there is a global smooth cutoff extension `w`
  agreeing with `h` on `Metric.ball 0 (ε + δ / 2)`, supported in
  `Metric.ball 0 (ε + δ)`, and satisfying `‖iteratedFDeriv ℝ r w x‖ ≤ μ` for
  all `r ≤ N` and all `x : Vec3`.
* `exists_harmonic_coords_with_perturbed_data`: fixed `ε₀, δ₀ > 0` such that
  for every `ε ∈ (0, ε₀)` there exist `N : ℕ` and `μ > 0` such that any globally
  smooth initial-data perturbation `(w₀, w₁)` with `C^N` norm at most `μ` yields
  smooth harmonic coordinates `u : Vec4 → Vec4` on the fixed box around `0`
  matching `(splitChart.symm ((-ε), x) + w₀ x, e₀ + w₁ x)` on `{y 0 = -ε}` and satisfying
  `‖fderiv ℝ u y - id‖ ≤ η` everywhere on the box.
-/

@[expose] public section
set_option autoImplicit false

open Set Filter
open scoped Matrix Matrix.Norms.Operator ContDiff Topology BigOperators

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear (chartJet chartJet_comm)

noncomputable section

open Analysis.HyperbolicPDE.Quasilinear
open Analysis.HyperbolicPDE.Quasilinear.WaveEvolution (StateIndex splitChart)

section CutoffSmallJets

/-- Any `C^∞` map vanishing on `closedBall 0 ε` has vanishing iterated Fréchet
derivatives of all orders on `closedBall 0 ε`. -/
private theorem iteratedFDeriv_eq_zero_of_eq_zero_closedBall
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε δmax : ℝ} (hε : 0 < ε) (hδmax : 0 < δmax)
    {h : Vec3 → F} (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 (ε + δmax)))
    (hzero : ∀ x ∈ Metric.closedBall (0 : Vec3) ε, h x = 0)
    (r : ℕ) {x : Vec3} (hx : x ∈ Metric.closedBall (0 : Vec3) ε) :
    iteratedFDeriv ℝ r h x = 0 := by
  cases r with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    ext v; exact hzero x hx
  | succ k =>
    have hcl : x ∈ closure (Metric.ball (0 : Vec3) ε) := by
      rwa [closure_ball (0 : Vec3) hε.ne']
    have hcont : ContinuousAt (iteratedFDeriv ℝ (k + 1) h) x :=
      ((hh.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (by linarith) hx))).iteratedFDeriv_right
        (m := (0 : ℕ∞ω)) (by simp)).continuousAt
    have hzero_ball : ∀ y ∈ Metric.ball (0 : Vec3) ε, iteratedFDeriv ℝ (k + 1) h y = 0 := by
      intro y hy
      have hev : h =ᶠ[𝓝 y] fun _ => (0 : F) :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) fun z hz =>
          hzero z (Metric.ball_subset_closedBall hz)
      exact (hev.iteratedFDeriv ℝ (k + 1)).self_of_nhds.trans
        (by rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; rfl)
    by_contra hne
    obtain ⟨y, hyU, hyB⟩ := mem_closure_iff_nhds.1 hcl _ (hcont.eventually (isOpen_ne.mem_nhds hne))
    exact hyU (hzero_ball y hyB)

/-- Inductive MVT bound: a smooth map vanishing to all orders on `closedBall 0 ε`
satisfies `‖D^j h x‖ ≤ M * δ^m` on `closedBall 0 (ε + δ)`. -/
private theorem norm_iteratedFDeriv_le_pow_dist
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε δmax : ℝ} (hε : 0 < ε) (hδmax : 0 < δmax)
    {h : Vec3 → F} (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 (ε + δmax)))
    (hzero : ∀ x ∈ Metric.closedBall (0 : Vec3) ε, h x = 0)
    {K : ℕ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hbound : ∀ l ≤ K, ∀ x ∈ Metric.closedBall (0 : Vec3) (ε + δmax / 2),
      ‖iteratedFDeriv ℝ l h x‖ ≤ M)
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ δmax / 2) :
    ∀ m : ℕ, ∀ j : ℕ, j + m ≤ K → ∀ x ∈ Metric.closedBall (0 : Vec3) (ε + δ),
      ‖iteratedFDeriv ℝ j h x‖ ≤ M * δ ^ m := by
  intro m
  induction m with
  | zero =>
    intro j hj x hx
    simpa using hbound j (by omega) x (Metric.closedBall_subset_closedBall (by linarith) hx)
  | succ m ih =>
    intro j hj x hx
    by_cases hle : ‖x‖ ≤ ε
    · have h0 := iteratedFDeriv_eq_zero_of_eq_zero_closedBall hε hδmax hh hzero j
        (by rw [Metric.mem_closedBall, dist_zero_right]; exact hle)
      rw [h0, norm_zero]; positivity
    · push Not at hle
      have hx_norm_pos : 0 < ‖x‖ := hε.trans hle
      let x₀ : Vec3 := (ε / ‖x‖) • x
      have hx₀_mem : x₀ ∈ Metric.closedBall (0 : Vec3) ε := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hx_norm_pos.ne']
      have hseg_sub : segment ℝ x₀ x ⊆ Metric.closedBall (0 : Vec3) (ε + δ) :=
        (convex_closedBall (0 : Vec3) (ε + δ)).segment_subset
          (Metric.closedBall_subset_closedBall (by linarith) hx₀_mem) hx
      have hdiff_on : ∀ z ∈ segment ℝ x₀ x,
          DifferentiableAt ℝ (iteratedFDeriv ℝ j h) z := fun z hz =>
        ((hh.contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.closedBall_subset_ball (by linarith) (hseg_sub hz)))).iteratedFDeriv_right
          (m := ∞) (by simp)).differentiableAt (by simp)
      have hfd_bound : ∀ z ∈ segment ℝ x₀ x,
          ‖fderiv ℝ (iteratedFDeriv ℝ j h) z‖ ≤ M * δ ^ m := fun z hz => by
        rw [norm_fderiv_iteratedFDeriv]
        exact ih (j + 1) (by omega) z (hseg_sub hz)
      have hmvt := (convex_segment x₀ x).norm_image_sub_le_of_norm_fderiv_le
        (f := iteratedFDeriv ℝ j h)
        (fun z hz => hdiff_on z hz) hfd_bound (left_mem_segment ℝ x₀ x) (right_mem_segment ℝ x₀ x)
      rw [iteratedFDeriv_eq_zero_of_eq_zero_closedBall hε hδmax hh hzero j hx₀_mem, sub_zero] at hmvt
      have hdist : ‖x - x₀‖ ≤ δ := by
        have hx_le : ‖x‖ ≤ ε + δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
        have heq : x - x₀ = ((‖x‖ - ε) / ‖x‖) • x := by
          dsimp [x₀]; rw [sub_div, div_self hx_norm_pos.ne', sub_smul, one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hx_norm_pos.le)]
        field_simp [hx_norm_pos.ne']
        linarith
      calc ‖iteratedFDeriv ℝ j h x‖ ≤ (M * δ ^ m) * ‖x - x₀‖ := hmvt
        _ ≤ (M * δ ^ m) * δ := mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = M * δ ^ (m + 1) := by ring

/-- Uniform derivative bound on `Real.smoothTransition` up to order `N`. -/
private theorem smoothTransition_iteratedFDeriv_bound (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i ≤ N, ∀ t : ℝ, ‖iteratedFDeriv ℝ i Real.smoothTransition t‖ ≤ C := by
  have hb (i : ℕ) : ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ i Real.smoothTransition t‖ ≤ Ci := by
    have hcont : Continuous (iteratedFDeriv ℝ i Real.smoothTransition) :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).iteratedFDeriv_right (m := (0 : ℕ∞)) (by simp)).continuous
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1) hcont.continuousOn
    refine ⟨max M 1, by linarith [le_max_right M 1], fun t => ?_⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hM t ht).trans (le_max_left _ _)
    · cases i with
      | zero =>
        rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
        exact (Real.smoothTransition.le_one t).trans (le_max_right _ _)
      | succ k =>
        have ht' : t < 0 ∨ 1 < t := by
          by_contra h; push Not at h; exact ht ⟨h.1, h.2⟩
        have h0 : iteratedFDeriv ℝ (k + 1) Real.smoothTransition t = 0 := by
          rcases ht' with h | h
          · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
              Filter.mem_of_superset (Iio_mem_nhds h) fun s hs =>
                Real.smoothTransition.zero_of_nonpos hs.le
            rw [(hev.iteratedFDeriv ℝ (k + 1)).self_of_nhds,
              iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply]
          · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
              Filter.mem_of_superset (Ioi_mem_nhds h) fun s hs =>
                Real.smoothTransition.one_of_one_le hs.le
            rw [(hev.iteratedFDeriv ℝ (k + 1)).self_of_nhds,
              iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply]
        rw [h0, norm_zero]; linarith [le_max_right M 1]
  choose Cs hCs_nn hCs using hb
  refine ⟨1 + ∑ i ∈ Finset.range (N + 1), Cs i, by
    have hnn : 0 ≤ ∑ i ∈ Finset.range (N + 1), Cs i := Finset.sum_nonneg fun i _ => hCs_nn i
    linarith, fun i hi t => ?_⟩
  calc ‖iteratedFDeriv ℝ i Real.smoothTransition t‖ ≤ Cs i := hCs i t
    _ ≤ ∑ j ∈ Finset.range (N + 1), Cs j :=
        Finset.single_le_sum (fun j _ => hCs_nn j) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    _ ≤ 1 + ∑ j ∈ Finset.range (N + 1), Cs j := by linarith

/-- Smooth cutoff matching a smooth function `h` that vanishes on `closedBall 0 ε`,
with arbitrarily small `C^N` norm on all of `Vec3`. -/
theorem exists_cutoff_small_jets
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε δmax : ℝ} (hε : 0 < ε) (hδmax : 0 < δmax)
    {h : Vec3 → F} (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 (ε + δmax)))
    (hzero : ∀ x ∈ Metric.closedBall (0 : Vec3) ε, h x = 0)
    (N : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (δ : ℝ) (w : Vec3 → F),
      0 < δ ∧ δ ≤ δmax / 2 ∧
      ContDiff ℝ ∞ w ∧
      (∀ x ∈ Metric.ball (0 : Vec3) (ε + δ / 2), w x = h x) ∧
      (∀ x : Vec3, ε + δ ≤ ‖x‖ → w x = 0) ∧
      (∀ x ∈ Metric.closedBall (0 : Vec3) ε, w x = 0) ∧
      (∀ r ≤ N, ∀ x : Vec3, ‖iteratedFDeriv ℝ r w x‖ ≤ μ) := by
  classical
  let Kmax := Metric.closedBall (0 : Vec3) (ε + δmax / 2)
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ l ≤ 2 * N + 1, ∀ x ∈ Kmax, ‖iteratedFDeriv ℝ l h x‖ ≤ M := by
    have hl (l : ℕ) : ∃ Ml : ℝ, 0 ≤ Ml ∧ ∀ x ∈ Kmax, ‖iteratedFDeriv ℝ l h x‖ ≤ Ml := by
      have hc : ContinuousOn (iteratedFDeriv ℝ l h) Kmax := fun x hx =>
        (((hh.contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.closedBall_subset_ball (by linarith) hx))).iteratedFDeriv_right
          (m := ∞) (by simp)).continuousAt).continuousWithinAt
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec3) (ε + δmax / 2)).exists_bound_of_continuousOn hc
      exact ⟨max M 0, le_max_right _ _, fun x hx => (hM x hx).trans (le_max_left _ _)⟩
    choose Ms hMs_nn hMs using hl
    refine ⟨∑ l ∈ Finset.range (2 * N + 2), Ms l, Finset.sum_nonneg fun l _ => hMs_nn l,
      fun l hl x hx => (hMs l x hx).trans
        (Finset.single_le_sum (fun j _ => hMs_nn j) (Finset.mem_range.2 (by omega)))⟩
  obtain ⟨M, hM_nn, hM⟩ := hM_ex
  obtain ⟨Cst, hCst_pos, hCst⟩ := smoothTransition_iteratedFDeriv_bound N
  let A : ℝ := 2 * (ε + 1) / ε
  have hA_ge1 : 1 ≤ A := by
    dsimp [A]; rw [le_div_iff₀ hε]; linarith
  let Ctot : ℝ := ∑ r ∈ Finset.range (N + 1),
    ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * ((i.factorial : ℝ) * Cst * A ^ i) * M
  have hCtot_nn : 0 ≤ Ctot :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun i _ => by positivity
  let δ : ℝ := min (min (δmax / 2) 1) (μ / (Ctot + 1))
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδmax) one_pos) (by positivity)
  have hδ_le_max : δ ≤ δmax / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_mul : (Ctot + 1) * δ ≤ μ := by
    calc (Ctot + 1) * δ ≤ (Ctot + 1) * (μ / (Ctot + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = μ := by field_simp [(show (0 : ℝ) < Ctot + 1 by linarith).ne']
  let d : ℝ := (ε + δ) ^ 2 - (ε + δ / 2) ^ 2
  have hd_ge : ε * δ ≤ d := by dsimp [d]; nlinarith
  have hd_pos : 0 < d := (mul_pos hε hδ_pos).trans_le hd_ge
  let s (x : Vec3) : ℝ := ((ε + δ) ^ 2 - ‖x‖ ^ 2) / d
  let χ (x : Vec3) : ℝ := Real.smoothTransition (s x)
  have hs_sm : ContDiff ℝ ∞ s :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const d
  have hχ_sm : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hs_sm
  have hχ_one (x : Vec3) (hx : ‖x‖ ≤ ε + δ / 2) : χ x = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hd_pos).2 (by dsimp [d]; nlinarith [norm_nonneg x, hε, hδ_pos, hx]))
  have hχ_zero (x : Vec3) (hx : ε + δ ≤ ‖x‖) : χ x = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x, hε, hδ_pos, hx]) hd_pos.le)
  let w (x : Vec3) : F := if x ∈ Metric.ball (0 : Vec3) (ε + δmax) then χ x • h x else 0
  have hw_eq_on (x : Vec3) (hx : x ∈ Metric.ball (0 : Vec3) (ε + δmax)) : w x = χ x • h x :=
    ite_eq_left hx
  have hw_zero_out (x : Vec3) (hx : ε + δ ≤ ‖x‖) : w x = 0 := by
    by_cases hm : x ∈ Metric.ball (0 : Vec3) (ε + δmax)
    · rw [hw_eq_on x hm, hχ_zero x hx, zero_smul]
    · exact ite_eq_right hm
  have hw_sm : ContDiff ℝ ∞ w := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ Metric.ball (0 : Vec3) (ε + δmax)
    · exact (hχ_sm.contDiffAt.smul (hh.contDiffAt (Metric.isOpen_ball.mem_nhds hx))).congr_of_eventuallyEq
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) fun z hz => hw_eq_on z hz)
    · have hgt : ε + δ < ‖x‖ := by
        have hx' : ε + δmax ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
        linarith
      exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt)
          fun z hz => hw_zero_out z hz.le)
  have hs_bound (k : ℕ) (hk : 1 ≤ k) (x : Vec3) (hx : x ∈ Metric.closedBall (0 : Vec3) (ε + δ)) :
      ‖iteratedFDeriv ℝ k s x‖ ≤ (A / δ) ^ k := by
    have hx_le : ‖x‖ ≤ ε + 1 := by
      have : ‖x‖ ≤ ε + δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      linarith
    have hD_ge1 : 1 ≤ A / δ := by
      rw [le_div_iff₀ hδ_pos]; linarith [hA_ge1, hδ_le_1]
    have hf1 (y : Vec3) : fderiv ℝ s y = (-(2 / d)) • (innerSL ℝ y) := by
      have hns : HasFDerivAt (fun z : Vec3 => ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ y) y := by
        simpa [ContinuousLinearMap.comp_id] using (hasFDerivAt_id y).norm_sq
      have hsub : HasFDerivAt s (d⁻¹ • (0 - (2 : ℕ) • innerSL ℝ y)) y := by
        have h1 := ((hasFDerivAt_const ((ε + δ) ^ 2) y).sub hns).const_mul d⁻¹
        convert h1 using 1
        funext z; simp [s, div_eq_inv_mul]
      rw [hsub.fderiv]
      ext v
      simp only [smul_apply, sub_apply, zero_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        rw [norm_iteratedFDeriv_one, hf1, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
        have hlin : ‖innerSL ℝ x‖ ≤ ‖x‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
          fun v => by simpa [innerSL_apply_apply] using abs_real_inner_le_norm x v
        calc 2 / d * ‖innerSL ℝ x‖ ≤ 2 / (ε * δ) * (ε + 1) := by
              have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (mul_pos hε hδ_pos) hd_ge
              have h2 := hlin.trans hx_le
              exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = A / δ := by dsimp [A]; field_simp [hε.ne', hδ_pos.ne']
          _ = (A / δ) ^ 1 := (pow_one _).symm
      | succ k'' =>
        cases k'' with
        | zero =>
          rw [show (0 + 1 + 1 : ℕ) = 1 + 1 from rfl,
            ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
          let L : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ) :=
            (-(2 / d)) • (innerSL ℝ : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ))
          have hfeq : fderiv ℝ s = L := funext hf1
          rw [hfeq, L.hasFDerivAt.fderiv]
          have hLn : ‖L‖ ≤ 2 / d := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
            change ‖(-(2 / d)) • innerSL ℝ v‖ ≤ _
            rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
            have hv : ‖innerSL ℝ v‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v)
              fun u => by simpa [innerSL_apply_apply] using abs_real_inner_le_norm v u
            gcongr
          have h1 : 2 / d ≤ A / δ := by
            calc 2 / d ≤ 2 / (ε * δ) := div_le_div_of_nonneg_left (by norm_num) (mul_pos hε hδ_pos) hd_ge
              _ ≤ 2 * (ε + 1) / (ε * δ) := div_le_div_of_nonneg_right (by linarith) (mul_pos hε hδ_pos).le
              _ = A / δ := by dsimp [A]; field_simp [hε.ne', hδ_pos.ne']
          calc ‖L‖ ≤ 2 / d := hLn
            _ ≤ A / δ := h1
            _ ≤ (A / δ) ^ 2 := by nlinarith
        | succ m =>
          let L : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ) :=
            (-(2 / d)) • (innerSL ℝ : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ))
          have hfeq : fderiv ℝ s = L := funext hf1
          have h2 : fderiv ℝ (fderiv ℝ s) = fun _ => L := by
            rw [hfeq]; funext y; exact (L.hasFDerivAt (x := y)).fderiv
          rw [show m + 1 + 1 + 1 = (m + 1 + 1) + 1 from rfl,
            ← norm_iteratedFDeriv_fderiv,
            ← norm_iteratedFDeriv_fderiv, h2,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
          positivity
  refine ⟨δ, w, hδ_pos, hδ_le_max, hw_sm, ?_, hw_zero_out, ?_, ?_⟩
  · intro x hx
    rw [hw_eq_on x (Metric.ball_subset_ball (by linarith) hx),
      hχ_one x (by have := hx; rw [Metric.mem_ball, dist_zero_right] at this; exact this.le),
      one_smul]
  · intro x hx
    rw [hw_eq_on x (Metric.closedBall_subset_ball (by linarith) hx), hzero x hx, smul_zero]
  · intro r hr x
    by_cases hgt : ε + δ < ‖x‖
    · cases r with
      | zero =>
        rw [norm_iteratedFDeriv_zero, hw_zero_out x hgt.le, norm_zero]; exact hμ.le
      | succ r' =>
        have hev : w =ᶠ[𝓝 x] fun _ => (0 : F) :=
          Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt)
            fun z hz => hw_zero_out z hz.le
        rw [(hev.iteratedFDeriv ℝ (r' + 1)).self_of_nhds,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r'), Pi.zero_apply, norm_zero]
        exact hμ.le
    · push Not at hgt
      have hx_cb : x ∈ Metric.closedBall (0 : Vec3) (ε + δ) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hgt
      have hx_ball : x ∈ Metric.ball (0 : Vec3) (ε + δmax) :=
        Metric.closedBall_subset_ball (by linarith) hx_cb
      have hw_ev : w =ᶠ[𝓝 x] fun y => χ y • h y :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx_ball) fun z hz => hw_eq_on z hz
      rw [(hw_ev.iteratedFDeriv ℝ r).self_of_nhds]
      have hsmul := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (s := Metric.ball (0 : Vec3) (ε + δmax))
        hχ_sm.contDiffOn hh (Metric.isOpen_ball.uniqueDiffOn) hx_ball (n := r) (by simp)
      have heq_w (k : ℕ) {f : Vec3 → F} : iteratedFDerivWithin ℝ k f (Metric.ball 0 (ε + δmax)) x =
          iteratedFDeriv ℝ k f x := iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hx_ball
      have heq_w' (k : ℕ) {f : Vec3 → ℝ} : iteratedFDerivWithin ℝ k f (Metric.ball 0 (ε + δmax)) x =
          iteratedFDeriv ℝ k f x := iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hx_ball
      rw [heq_w r] at hsmul
      calc ‖iteratedFDeriv ℝ r (fun y => χ y • h y) x‖
          ≤ ∑ i ∈ Finset.range (r + 1),
              (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (r - i) h x‖ := by
            simpa [heq_w, heq_w'] using hsmul
        _ ≤ ∑ i ∈ Finset.range (r + 1),
              ((r.choose i : ℝ) * ((i.factorial : ℝ) * Cst * A ^ i) * M) * δ := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_le : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            have hiN : i ≤ N := hi_le.trans hr
            have hχi : ‖iteratedFDeriv ℝ i χ x‖ ≤ (i.factorial : ℝ) * Cst * (A / δ) ^ i :=
              norm_iteratedFDeriv_comp_le (g := Real.smoothTransition) (f := s)
                Real.smoothTransition.contDiff hs_sm (by simp : (i : ℕ∞ω) ≤ ∞) x
                (C := Cst) (D := A / δ) (fun k hk => hCst k (hk.trans hiN) (s x))
                (fun k hk1 _ => hs_bound k hk1 x hx_cb)
            have hhi : ‖iteratedFDeriv ℝ (r - i) h x‖ ≤ M * δ ^ (N + 1) :=
              norm_iteratedFDeriv_le_pow_dist hε hδmax hh hzero hM_nn hM hδ_pos hδ_le_max
                (N + 1) (r - i) (by omega) x hx_cb
            have hpow : (A / δ) ^ i * δ ^ (N + 1) ≤ A ^ i * δ := by
              rw [div_pow]
              have heq : A ^ i / δ ^ i * δ ^ (N + 1) = A ^ i * δ ^ (N + 1 - i) := by
                have hsplit : δ ^ (N + 1) = δ ^ i * δ ^ (N + 1 - i) := by
                  rw [← pow_add]; congr 1; omega
                rw [hsplit]; field_simp [(pow_pos hδ_pos i).ne']
              rw [heq]
              have hd_pow : δ ^ (N + 1 - i) ≤ δ := by
                calc δ ^ (N + 1 - i) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ_pos.le hδ_le_1 (by omega)
                  _ = δ := pow_one δ
              exact mul_le_mul_of_nonneg_left hd_pow (by positivity)
            calc (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (r - i) h x‖
                ≤ (r.choose i : ℝ) * ((i.factorial : ℝ) * Cst * (A / δ) ^ i) * (M * δ ^ (N + 1)) := by
                  gcongr
              _ = (r.choose i : ℝ) * ((i.factorial : ℝ) * Cst) * M * ((A / δ) ^ i * δ ^ (N + 1)) := by ring
              _ ≤ (r.choose i : ℝ) * ((i.factorial : ℝ) * Cst) * M * (A ^ i * δ) := by gcongr
              _ = ((r.choose i : ℝ) * ((i.factorial : ℝ) * Cst * A ^ i) * M) * δ := by ring
        _ = (∑ i ∈ Finset.range (r + 1),
              (r.choose i : ℝ) * ((i.factorial : ℝ) * Cst * A ^ i) * M) * δ := by
            rw [← Finset.sum_mul]
        _ ≤ Ctot * δ := by
            apply mul_le_mul_of_nonneg_right _ hδ_pos.le
            exact Finset.single_le_sum (f := fun r => ∑ i ∈ Finset.range (r + 1),
              (r.choose i : ℝ) * ((i.factorial : ℝ) * Cst * A ^ i) * M)
              (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.mem_range.2 (Nat.lt_succ_of_le hr))
        _ ≤ (Ctot + 1) * δ := by nlinarith
        _ ≤ μ := hδ_mul

end CutoffSmallJets

section PerturbedHarmonicCoords

private lemma toLp_snoc_last (v : Fin 4 → ℝ) (c : ℝ) :
    (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) v c)) (Fin.last 4) = c := by
  simp only [Fin.snoc_last]

private lemma toLp_snoc_cast (v : Fin 4 → ℝ) (c : ℝ) (i : Fin 4) :
    (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) v c)) i.castSucc = v i := by
  simp only [Fin.snoc_castSucc]

private def pad4to5 : Vec4 →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun v := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) v.ofLp 0)
  map_add' u v := by
    apply (WithLp.equiv 2 (Fin 5 → ℝ)).injective
    funext j; cases j using Fin.lastCases with
    | last =>
      change Fin.snoc (α := fun _ => ℝ) (u.ofLp + v.ofLp) 0 (Fin.last 4) =
        Fin.snoc (α := fun _ => ℝ) u.ofLp 0 (Fin.last 4) + Fin.snoc (α := fun _ => ℝ) v.ofLp 0 (Fin.last 4)
      rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last, add_zero]
    | cast i =>
      change Fin.snoc (α := fun _ => ℝ) (u.ofLp + v.ofLp) 0 i.castSucc =
        Fin.snoc (α := fun _ => ℝ) u.ofLp 0 i.castSucc + Fin.snoc (α := fun _ => ℝ) v.ofLp 0 i.castSucc
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
  map_smul' r v := by
    apply (WithLp.equiv 2 (Fin 5 → ℝ)).injective
    funext j; cases j using Fin.lastCases with
    | last =>
      change Fin.snoc (α := fun _ => ℝ) (r • v.ofLp) 0 (Fin.last 4) =
        r * Fin.snoc (α := fun _ => ℝ) v.ofLp 0 (Fin.last 4)
      rw [Fin.snoc_last, Fin.snoc_last, mul_zero]
    | cast i =>
      change Fin.snoc (α := fun _ => ℝ) (r • v.ofLp) 0 i.castSucc =
        r * Fin.snoc (α := fun _ => ℝ) v.ofLp 0 i.castSucc
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_castSucc]
    have hterm : ∑ i : Fin 4, ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) v.ofLp 0)) i.castSucc‖ ^ 2 =
        ∑ i : Fin 4, ‖v.ofLp i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [toLp_snoc_cast]
    have hlast : ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) v.ofLp 0)) (Fin.last 4)‖ ^ 2 = 0 := by
      rw [toLp_snoc_last]; norm_num
    change (∑ i : Fin 4, ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) v.ofLp 0)) i.castSucc‖ ^ 2) +
      ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) v.ofLp 0)) (Fin.last 4)‖ ^ 2 = _
    rw [hterm, hlast, add_zero]

private lemma pad4to5_last (v : Vec4) : pad4to5 v (Fin.last 4) = 0 := toLp_snoc_last v.ofLp 0
private lemma pad4to5_cast (v : Vec4) (i : Fin 4) : pad4to5 v i.castSucc = v i := toLp_snoc_cast v.ofLp 0 i

private lemma opNorm_proj_fderiv_diff_le
    {N : Set (ℝ × Vec3)} (oN : IsOpen N)
    (proj4 : EuclideanSpace ℝ (StateIndex 5) →L[ℝ] Vec4)
    {S₁ S₂ : ℝ × Vec3 → EuclideanSpace ℝ (StateIndex 5)}
    {y : Vec4} (hy : splitChart y ∈ N)
    (hS₁ : ContDiffOn ℝ ∞ S₁ N) (hS₂ : ContDiffOn ℝ ∞ S₂ N)
    {τ : ℝ}
    (hdist : dist (iteratedFDeriv ℝ 1 S₂ (splitChart y)) (iteratedFDeriv ℝ 1 S₁ (splitChart y)) ≤
      τ / (‖proj4‖ * ‖splitChart.toContinuousLinearMap‖ + 1)) :
    ‖fderiv ℝ (fun z => proj4 (S₁ (splitChart z))) y -
      fderiv ℝ (fun z => proj4 (S₂ (splitChart z))) y‖ ≤ τ := by
  let Cop := ‖proj4‖ * ‖splitChart.toContinuousLinearMap‖ + 1
  have hCop_pos : 0 < Cop := by positivity
  have hc₁ : ContDiffAt ℝ 1 S₁ (splitChart y) := (hS₁.contDiffAt (oN.mem_nhds hy)).of_le (by simp)
  have hc₂ : ContDiffAt ℝ 1 S₂ (splitChart y) := (hS₂.contDiffAt (oN.mem_nhds hy)).of_le (by simp)
  have hchain (S : ℝ × Vec3 → EuclideanSpace ℝ (StateIndex 5)) (hS : ContDiffAt ℝ 1 S (splitChart y)) :
      fderiv ℝ (fun z => proj4 (S (splitChart z))) y =
        proj4.comp ((fderiv ℝ S (splitChart y)).comp splitChart.toContinuousLinearMap) :=
    (proj4.hasFDerivAt.comp y
      ((hS.differentiableAt one_ne_zero).hasFDerivAt.comp y splitChart.toContinuousLinearMap.hasFDerivAt)).fderiv
  have hfdS : ‖fderiv ℝ S₁ (splitChart y) - fderiv ℝ S₂ (splitChart y)‖ ≤ τ / Cop := by
    rw [norm_sub_rev, ← fderiv_sub (hc₂.differentiableAt one_ne_zero) (hc₁.differentiableAt one_ne_zero),
      ← norm_iteratedFDeriv_one, iteratedFDeriv_sub_apply hc₂ hc₁, ← dist_eq_norm]
    exact hdist
  rw [hchain S₁ hc₁, hchain S₂ hc₂]
  let dS := fderiv ℝ S₁ (splitChart y) - fderiv ℝ S₂ (splitChart y)
  have hsub : proj4.comp ((fderiv ℝ S₁ (splitChart y)).comp splitChart.toContinuousLinearMap) -
      proj4.comp ((fderiv ℝ S₂ (splitChart y)).comp splitChart.toContinuousLinearMap) =
      proj4.comp (dS.comp splitChart.toContinuousLinearMap) := by ext v; simp [dS]
  rw [hsub]
  calc ‖proj4.comp (dS.comp splitChart.toContinuousLinearMap)‖
      ≤ ‖proj4‖ * (‖dS‖ * ‖splitChart.toContinuousLinearMap‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ = (‖proj4‖ * ‖splitChart.toContinuousLinearMap‖) * ‖dS‖ := by ring
    _ ≤ Cop * (τ / Cop) := mul_le_mul (by linarith) hfdS (norm_nonneg _) hCop_pos.le
    _ = τ := mul_div_cancel₀ τ hCop_pos.ne'



private theorem perturbed_solution_shift
    {gInv : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {B : Vec4 → Fin 4 → ℝ}
    {U : Set Vec4} {rU : ℝ} (hrU_pos : 0 < rU)
    (hrU_sub : ∀ y ∈ Metric.ball (0 : Vec4) rU, y ∈ U ∧ ∀ a b : Fin 4, |gInv y a b - minkowskiMat a b| ≤ 1 / 64)
    (hg_sm : ∀ a b, ContDiffOn ℝ ∞ (fun y => gInv y a b) U)
    (hg_sym : ∀ y ∈ U, (gInv y).IsSymm)
    {τ ε δ₀' η : ℝ} (hτ_pos : 0 < τ) (hε_pos : 0 < ε) (hδ₀'_pos : 0 < δ₀')
    (hδ₀'_τ : δ₀' ≤ τ / 16) (hδ₀'_rU : δ₀' ≤ rU / 16)
    (hε_τ : ε < τ / 16) (hε_rU : ε < rU / 16)
    {dom : Set Vec4} (oDom : IsOpen dom)
    (hdom_eq : ∀ y : Vec4, y ∈ dom ↔ y 0 ∈ Ioo (-τ) τ ∧ (splitChart y).2 ∈ Metric.ball (0 : Vec3) τ)
    {w : Vec4 → EuclideanSpace ℝ (Fin 5)} {u uε u0 : Vec4 → Vec4}
    {w₀ w₁ : Vec3 → Vec4}
    (hw_sm : ContDiffOn ℝ ∞ w dom)
    (hu_sm : ContDiffOn ℝ ∞ u dom)
    (hu_eq : ∀ y, u y = WithLp.toLp 2 (fun k : Fin 4 => w y k.castSucc))
    (hW : ∀ y ∈ dom, timeShift y (w y (Fin.last 4)) ∈ Metric.ball (0 : Vec4) rU)
    (hpde : ∀ y ∈ dom, WaveEquation (shiftedPrincipal 4 gInv) (shiftedSource 4 B) w y)
    (hinit : ∀ x ∈ Metric.ball (0 : Vec3) (min τ rU),
      w (initialSlice x) = WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (splitChart.symm (0, x)).ofLp ε) + pad4to5 (w₀ x) ∧
      chartJet w (initialSlice x) 0 =
        WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)).ofLp 0) + pad4to5 (w₁ x))
    (hfd_pert : ∀ y, y 0 ∈ Icc (-δ₀') (δ₀' + ε) → (splitChart y).2 ∈ Metric.closedBall (0 : Vec3) δ₀' →
      ‖fderiv ℝ u y - fderiv ℝ uε y‖ ≤ η / 4)
    (hfd_shift : ∀ y, y 0 ∈ Icc (-δ₀') (δ₀' + ε) → (splitChart y).2 ∈ Metric.closedBall (0 : Vec3) δ₀' →
      ‖fderiv ℝ uε y - fderiv ℝ u0 y‖ ≤ η / 4)
    (hfd_base : ∀ y, y 0 ∈ Icc (-δ₀') (δ₀' + ε) → (splitChart y).2 ∈ Metric.closedBall (0 : Vec3) δ₀' →
      ‖fderiv ℝ u0 y - ContinuousLinearMap.id ℝ Vec4‖ ≤ η / 2)
    (hT_le : δ₀' + ε ≤ τ / 8) :
    ∃ v : Vec4 → Vec4,
      let box := {y : Vec4 | y 0 ∈ Ioo (-ε - δ₀') δ₀' ∧ (splitChart y).2 ∈ Metric.ball 0 δ₀'}
      ContDiffOn ℝ ∞ v box ∧
      (∀ y ∈ box, ∀ k : Fin 4,
        ∑ a : Fin 4, ∑ b : Fin 4, gInv y a b * chartJet ((fun _pd_y => chartJet (fun z => v z k) _pd_y b)) y a =
          ∑ a : Fin 4, B y a * chartJet (fun z => v z k) y a) ∧
      (∀ x ∈ Metric.ball 0 δ₀',
        v (splitChart.symm ((-ε), x)) = splitChart.symm ((-ε), x) + w₀ x ∧
        ∀ k : Fin 4, chartJet (fun z => v z k) (splitChart.symm ((-ε), x)) 0 =
          (if k = 0 then 1 else 0) + w₁ x k) ∧
      (∀ y ∈ box, ‖fderiv ℝ v y - ContinuousLinearMap.id ℝ Vec4‖ ≤ η) := by
  let U₀ : Set Vec4 := Metric.ball 0 rU
  let R : ℝ := min (τ / 2) (rU * 3 / 4)
  let r₀ : ℝ := min (τ / 3) (rU / 2)
  let T : ℝ := min (τ / 8) (rU / 8)
  have hbig (t : ℝ) (ht : t ∈ Icc (-T) T) (x : Vec3) (hx : ∀ j : Fin 3, x j ∈ Icc (-R) R) :
      splitChart.symm (t, x) ∈ dom := by
    rw [hdom_eq]
    have hsp : (splitChart (splitChart.symm (t, x))).2 = x := by rw [splitChart.apply_symm_apply]
    have ht0 : (splitChart.symm (t, x)) 0 = t := by rw [← WaveEvolution.split_time, splitChart.apply_symm_apply]
    rw [ht0, hsp]
    have hTτ : T ≤ τ / 8 := min_le_left _ _
    refine ⟨⟨by linarith [ht.1, hTτ], by linarith [ht.2, hTτ]⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hR_pos : 0 < R := lt_min (half_pos hτ_pos) (by linarith)
    have hsq : ‖x‖ ^ 2 ≤ 3 * R ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
    have hRτ : R ≤ τ / 2 := min_le_left _ _
    nlinarith [norm_nonneg x, hR_pos, hRτ]
  have hinit_z (x : Vec3) (hx : (∑ i : Fin 3, (x i) ^ 2) ≤ r₀ ^ 2) :
      w (splitChart.symm (0, x)) (Fin.last 4) = ε ∧
      chartJet (fun y => w y (Fin.last 4)) (splitChart.symm (0, x)) 0 = 0 := by
    have hr0τ : r₀ ≤ τ / 3 := min_le_left _ _
    have hr0r : r₀ ≤ rU / 2 := min_le_right _ _
    have hr0_pos : 0 < r₀ := lt_min (by linarith) (by linarith)
    have hx_norm : ‖x‖ ≤ r₀ := by rw [← EuclideanSpace.real_norm_sq_eq] at hx; nlinarith [norm_nonneg x]
    have hxB : x ∈ Metric.ball (0 : Vec3) (min τ rU) := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_min (by linarith) (by linarith)
    have hpk : splitChart.symm (0, x) = initialSlice x := by apply splitChart.injective; rw [splitChart.apply_symm_apply, WaveEvolution.split_initial]
    have hmem0 : initialSlice x ∈ dom := by
      rw [hdom_eq]
      have h0 : initialSlice x 0 = 0 := by simp [initialSlice]
      have hsp : (splitChart (initialSlice x)).2 = x := by rw [WaveEvolution.split_initial]
      rw [h0, hsp]; exact ⟨⟨by linarith, hτ_pos⟩, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩
    obtain ⟨h0, h1⟩ := hinit x hxB
    rw [hpk]
    refine ⟨?_, ?_⟩
    · have h0k := congrFun (congrArg WithLp.ofLp h0) (Fin.last 4)
      refine h0k.trans ?_
      change (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (splitChart.symm (0, x)).ofLp ε)) (Fin.last 4) +
        pad4to5 (w₀ x) (Fin.last 4) = ε
      rw [pad4to5_last, add_zero]; exact toLp_snoc_last _ _
    · have h1k := congrFun (congrArg WithLp.ofLp h1) (Fin.last 4)
      have hd_last : chartJet (fun y => w y (Fin.last 4)) (initialSlice x) 0 =
          chartJet w (initialSlice x) 0 (Fin.last 4) := by
        have hd := ((EuclideanSpace.proj (Fin.last 4) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).hasFDerivAt.comp
          (initialSlice x) (((hw_sm.contDiffAt (oDom.mem_nhds hmem0)).differentiableAt (by simp)).hasFDerivAt)).fderiv
        exact congrArg (fun L => L (EuclideanSpace.single 0 1)) hd
      rw [hd_last]; refine h1k.trans ?_
      change (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)).ofLp 0)) (Fin.last 4) +
        pad4to5 (w₁ x) (Fin.last 4) = 0
      rw [pad4to5_last, add_zero]; exact toLp_snoc_last _ _
  have hT_nn : 0 ≤ T := (lt_min (by linarith) (by linarith)).le
  have hTr0 : T < r₀ / 2 := by
    dsimp only [T, r₀]
    rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hr0R : r₀ < R := by
    dsimp only [r₀, R]
    by_cases h : τ ≤ rU
    · exact (min_le_left _ _).trans_lt (lt_min (by linarith) (by linarith))
    · push Not at h; exact (min_le_right _ _).trans_lt (lt_min (by linarith) (by linarith))
  have hpos_z := dummy_shift_constant (m := 4) (gInv := gInv) (B := B) (U := U₀) (ε := ε)
    hT_nn hTr0 hr0R oDom (fun t ht x hx => hbig t ⟨by linarith [ht.1, hT_nn], ht.2⟩ x hx)
    hw_sm hW (fun a b => (hg_sm a b).mono fun y hy => (hrU_sub y hy).1)
    (fun y hy => hg_sym _ (hrU_sub y hy).1) (fun y hy => (hrU_sub y hy).2)
    hpde hinit_z
  have hneg_z := dummy_shift_constant_neg (m := 4) (gInv := gInv) (B := B) (U := U₀) (ε := ε)
    hT_nn hTr0 hr0R oDom (fun t ht x hx => hbig t ⟨ht.1, by linarith [ht.2, hT_nn]⟩ x hx)
    hw_sm hW (fun a b => (hg_sm a b).mono fun y hy => (hrU_sub y hy).1)
    (fun y hy => hg_sym _ (hrU_sub y hy).1) (fun y hy => (hrU_sub y hy).2)
    hpde hinit_z
  let box := {y : Vec4 | y 0 ∈ Ioo (-ε - δ₀') δ₀' ∧ (splitChart y).2 ∈ Metric.ball 0 δ₀'}
  have oBox : IsOpen box :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 4)).continuous).inter
      (Metric.isOpen_ball.preimage
        ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.continuous.comp
          (continuous_pi fun i => (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).continuous)))
  let shiftMap : Vec4 → Vec4 := fun z => timeShift z (-ε)
  have hshift_sm : ContDiff ℝ ∞ shiftMap := timeShift_contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hmap_dom : MapsTo shiftMap box dom := fun y hy => by
    rw [hdom_eq]
    have h0 : shiftMap y 0 = y 0 + ε := by simp [shiftMap, timeShift, EuclideanSpace.single]
    have hsp : (splitChart (shiftMap y)).2 = (splitChart y).2 := by
      ext i; simp [shiftMap, timeShift, WaveEvolution.split_space, EuclideanSpace.single]
    rw [h0, hsp]
    refine ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩,
      Metric.ball_subset_ball (by linarith) hy.2⟩
  have hz_box (y : Vec4) (hy : y ∈ box) : w (shiftMap y) (Fin.last 4) = ε := by
    have hsh_eq : shiftMap y = splitChart.symm ((y 0 + ε), (splitChart y).2) := by
      apply splitChart.injective; rw [splitChart.apply_symm_apply]
      exact Prod.ext (by simp [shiftMap, timeShift, WaveEvolution.split_time, EuclideanSpace.single])
        (by ext i; simp [shiftMap, timeShift, WaveEvolution.split_space, EuclideanSpace.single])
    rw [hsh_eq]
    have hnorm : (∑ i : Fin 3, ((splitChart y).2 i) ^ 2) < δ₀' ^ 2 := by
      rw [← EuclideanSpace.real_norm_sq_eq]
      have hsp : ‖(splitChart y).2‖ < δ₀' := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
      nlinarith [norm_nonneg ((splitChart y).2)]
    have hTτ : T ≤ τ / 8 := min_le_left _ _
    have hTrU : T ≤ rU / 8 := min_le_right _ _
    have hδ_lt_r0 : δ₀' < r₀ - 2 * T := by
      have : δ₀' + 2 * T < r₀ := lt_min (by linarith) (by linarith)
      linarith
    have ht_lo : -T ≤ y 0 + ε := by
      have : -δ₀' < y 0 + ε := by linarith [hy.1.1]
      have : δ₀' ≤ T := le_min (by linarith) (by linarith)
      linarith
    have ht_hi : y 0 + ε ≤ T := by
      have : y 0 + ε < δ₀' + ε := by linarith [hy.1.2]
      have : δ₀' + ε ≤ T := le_min hT_le (by linarith)
      linarith
    by_cases hs : 0 ≤ y 0 + ε
    · exact hpos_z (y 0 + ε) ⟨hs, ht_hi⟩ ((splitChart y).2) (by nlinarith)
    · exact hneg_z (y 0 + ε) ⟨ht_lo, le_of_not_ge hs⟩ ((splitChart y).2) (by nlinarith)
  have hw_comp_sm (k : Fin 4) : ContDiffOn ℝ ∞ (fun z => w (shiftMap z) k.castSucc) box :=
    ((EuclideanSpace.proj k.castSucc : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      hw_sm).comp hshift_sm.contDiffOn hmap_dom
  let v (y : Vec4) : Vec4 := u (shiftMap y) - ε • EuclideanSpace.single 0 1
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · exact (hu_sm.comp hshift_sm.contDiffOn hmap_dom).sub contDiffOn_const
  · intro y hy k
    have hraw := linear_wave_of_shifted_eq oDom oBox hmap_dom hz_box hpde hw_sm k hy
    let ck : ℝ := (ε • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) k
    have hd1_ev (b : Fin 4) : (fun _pd_y => chartJet (fun z => v z k) _pd_y b) =ᶠ[𝓝 y]
        (fun _pd_y => chartJet (fun z => w (shiftMap z) k.castSucc) _pd_y b) :=
      Filter.mem_of_superset (oBox.mem_nhds hy) fun r hr => by
        have hd : DifferentiableAt ℝ (fun z => w (shiftMap z) k.castSucc) r :=
          ((hw_comp_sm k).contDiffAt (oBox.mem_nhds hr)).differentiableAt (by simp)
        have hsub_fd : HasFDerivAt (fun z => w (shiftMap z) k.castSucc - ck)
            (fderiv ℝ (fun z => w (shiftMap z) k.castSucc) r) r := hd.hasFDerivAt.sub_const ck
        have hvk : (fun z => v z k) = fun z => w (shiftMap z) k.castSucc - ck := by
          funext z; simp [v, hu_eq, ck]
        change fderiv ℝ (fun z => v z k) r _ = _; rw [hvk, hsub_fd.fderiv]; rfl
    have hd1 (a : Fin 4) : chartJet (fun z => v z k) y a =
        chartJet (fun z => w (shiftMap z) k.castSucc) y a := (hd1_ev a).self_of_nhds
    have hd2 (a b : Fin 4) : chartJet ((fun _pd_y => chartJet (fun z => v z k) _pd_y b)) y a =
        chartJet ((fun _pd_y => chartJet (fun z => w (shiftMap z) k.castSucc) _pd_y b)) y a := by
      change fderiv ℝ ((fun _pd_y => chartJet (fun z => v z k) _pd_y b)) y _ = _; rw [(hd1_ev b).fderiv_eq]; rfl
    simp_rw [hd2, hd1]; exact hraw
  · intro x hx
    have hxB : x ∈ Metric.ball (0 : Vec3) (min τ rU) := Metric.ball_subset_ball (le_min (by linarith) (by linarith)) hx
    have hsh : shiftMap (splitChart.symm ((-ε), x)) = initialSlice x := by
      apply splitChart.injective; rw [WaveEvolution.split_initial]
      exact Prod.ext (by rw [WaveEvolution.split_time]; simp [shiftMap, timeShift, EuclideanSpace.single]; rw [← WaveEvolution.split_time, splitChart.apply_symm_apply]; ring)
        (by ext i; rw [WaveEvolution.split_space]; simp [shiftMap, timeShift, EuclideanSpace.single]; rw [← WaveEvolution.split_space, splitChart.apply_symm_apply])
    obtain ⟨h0, h1⟩ := hinit x hxB
    refine ⟨?_, ?_⟩
    · ext k
      have hk := congrFun (congrArg WithLp.ofLp h0) k.castSucc
      have hpk : (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (splitChart.symm (0, x)).ofLp ε)) k.castSucc +
          pad4to5 (w₀ x) k.castSucc = splitChart.symm (0, x) k + w₀ x k := by
        rw [toLp_snoc_cast, pad4to5_cast]
      change u (shiftMap (splitChart.symm ((-ε), x))) k - (ε • EuclideanSpace.single 0 1) k = splitChart.symm ((-ε), x) k + w₀ x k
      rw [hsh, hu_eq]; change w (initialSlice x) k.castSucc - _ = _
      rw [hk.trans hpk]
      cases k using Fin.cases with
      | zero =>
        have h0' : (splitChart.symm (0, x)) 0 = 0 := by rw [← WaveEvolution.split_time, splitChart.apply_symm_apply]
        have hε' : (splitChart.symm ((-ε), x)) 0 = -ε := by rw [← WaveEvolution.split_time, splitChart.apply_symm_apply]
        simp [h0', hε', EuclideanSpace.single]; ring
      | succ i =>
        have h0' : (splitChart.symm (0, x)) i.succ = x i := by rw [← WaveEvolution.split_space, splitChart.apply_symm_apply]
        have hε' : (splitChart.symm ((-ε), x)) i.succ = x i := by rw [← WaveEvolution.split_space, splitChart.apply_symm_apply]
        simp [h0', hε', EuclideanSpace.single]
    · intro k
      have hmem : splitChart.symm ((-ε), x) ∈ box :=
        ⟨⟨by rw [← WaveEvolution.split_time, splitChart.apply_symm_apply]; linarith,
          by rw [← WaveEvolution.split_time, splitChart.apply_symm_apply]; linarith⟩,
         by rw [splitChart.apply_symm_apply]; exact hx⟩
      have hdw : DifferentiableAt ℝ (fun z => w z k.castSucc) (shiftMap (splitChart.symm ((-ε), x))) :=
        (((EuclideanSpace.proj k.castSucc : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.comp_contDiffOn
          hw_sm).contDiffAt (oDom.mem_nhds (hmap_dom hmem))).differentiableAt (by simp)
      have htr : HasFDerivAt shiftMap (ContinuousLinearMap.id ℝ Vec4) (splitChart.symm ((-ε), x)) := by
        have : shiftMap = fun r => r + ε • EuclideanSpace.single 0 1 := by ext r a; simp [shiftMap, timeShift]
        rw [this]; exact (hasFDerivAt_id _).add_const _
      let wk : Vec4 → ℝ := fun z => w z k.castSucc
      let ck : ℝ := (ε • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) k
      have hvk : (fun z => v z k) = fun z => wk (shiftMap z) - ck := by funext z; simp [v, hu_eq, wk, ck]
      have hcomp_fd : HasFDerivAt (fun r => wk (shiftMap r))
          ((fderiv ℝ wk (shiftMap (splitChart.symm ((-ε), x)))).comp (ContinuousLinearMap.id ℝ Vec4)) (splitChart.symm ((-ε), x)) :=
        HasFDerivAt.comp (g := wk) (splitChart.symm ((-ε), x)) hdw.hasFDerivAt htr
      have hd_eq : chartJet (fun z => v z k) (splitChart.symm ((-ε), x)) 0 =
          chartJet w (initialSlice x) 0 k.castSucc := by
        change fderiv ℝ (fun z => v z k) (splitChart.symm ((-ε), x)) (EuclideanSpace.single 0 1) = _
        rw [hvk, (hcomp_fd.sub_const ck).fderiv, hsh]
        have hdw' := (hw_sm.contDiffAt (oDom.mem_nhds (by simpa [hsh] using hmap_dom hmem))).differentiableAt (by simp)
        have hd := ((EuclideanSpace.proj k.castSucc : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).hasFDerivAt.comp
          (initialSlice x) hdw'.hasFDerivAt).fderiv
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
        exact congrArg (fun L => L (EuclideanSpace.single 0 1)) hd
      rw [hd_eq, congrFun (congrArg WithLp.ofLp h1) k.castSucc]
      change (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)).ofLp 0)) k.castSucc +
        pad4to5 (w₁ x) k.castSucc = _
      rw [toLp_snoc_cast, pad4to5_cast]
      cases k using Fin.cases <;> simp [EuclideanSpace.single]
  · intro y hy
    have h0_mem : shiftMap y 0 ∈ Icc (-δ₀') (δ₀' + ε) := by
      have h0 : shiftMap y 0 = y 0 + ε := by simp [shiftMap, timeShift, EuclideanSpace.single]
      rw [h0]; exact ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
    have hsp_mem : (splitChart (shiftMap y)).2 ∈ Metric.closedBall (0 : Vec3) δ₀' := by
      have hsp : (splitChart (shiftMap y)).2 = (splitChart y).2 := by
        ext i; simp [shiftMap, timeShift, WaveEvolution.split_space, EuclideanSpace.single]
      rw [hsp]; exact Metric.ball_subset_closedBall hy.2
    have htr : HasFDerivAt shiftMap (ContinuousLinearMap.id ℝ Vec4) y := by
      have : shiftMap = fun r => r + ε • EuclideanSpace.single 0 1 := by ext r a; simp [shiftMap, timeShift]
      rw [this]; exact (hasFDerivAt_id _).add_const _
    have hdu := (hu_sm.contDiffAt (oDom.mem_nhds (hmap_dom hy))).differentiableAt (by simp)
    have hfd_v : fderiv ℝ v y = fderiv ℝ u (shiftMap y) := by
      have hc := (HasFDerivAt.comp (g := u) y hdu.hasFDerivAt htr).sub_const
        (ε • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
      exact hc.fderiv.trans (ContinuousLinearMap.comp_id _)
    rw [hfd_v]
    have h1 := hfd_pert (shiftMap y) h0_mem hsp_mem
    have h2 := hfd_shift (shiftMap y) h0_mem hsp_mem
    have h3 := hfd_base (shiftMap y) h0_mem hsp_mem
    have heq : fderiv ℝ u (shiftMap y) - ContinuousLinearMap.id ℝ Vec4 =
        (fderiv ℝ u (shiftMap y) - fderiv ℝ uε (shiftMap y)) +
        ((fderiv ℝ uε (shiftMap y) - fderiv ℝ u0 (shiftMap y)) +
         (fderiv ℝ u0 (shiftMap y) - ContinuousLinearMap.id ℝ Vec4)) := by abel
    rw [heq]
    linarith [norm_add_le (fderiv ℝ u (shiftMap y) - fderiv ℝ uε (shiftMap y))
        ((fderiv ℝ uε (shiftMap y) - fderiv ℝ u0 (shiftMap y)) +
         (fderiv ℝ u0 (shiftMap y) - ContinuousLinearMap.id ℝ Vec4)),
      norm_add_le (fderiv ℝ uε (shiftMap y) - fderiv ℝ u0 (shiftMap y))
        (fderiv ℝ u0 (shiftMap y) - ContinuousLinearMap.id ℝ Vec4)]

/-- Fixed-size harmonic coordinate existence allowing arbitrarily small `C^N`
perturbations of the initial values and initial time derivatives on `{y 0 = -ε}`. -/
theorem exists_harmonic_coords_with_perturbed_data
    {gInv : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {B : Vec4 → Fin 4 → ℝ}
    {U : Set Vec4} (oU : IsOpen U) (h0U : (0 : Vec4) ∈ U)
    (hg_sm : ∀ a b, ContDiffOn ℝ ∞ (fun y => gInv y a b) U)
    (hg_sym : ∀ y ∈ U, (gInv y).IsSymm)
    (hg_0 : gInv 0 = minkowskiMat)
    (hB_sm : ∀ a, ContDiffOn ℝ ∞ (fun y => B y a) U)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
      ∀ (ε : ℝ), ε ∈ Ioo 0 ε₀ →
      ∃ (N : ℕ) (μ : ℝ), 0 < μ ∧
      ∀ (w₀ w₁ : Vec3 → Vec4), ContDiff ℝ ∞ w₀ → ContDiff ℝ ∞ w₁ →
        (∀ r ≤ N, ∀ x : Vec3, ‖iteratedFDeriv ℝ r w₀ x‖ ≤ μ ∧ ‖iteratedFDeriv ℝ r w₁ x‖ ≤ μ) →
      ∃ u : Vec4 → Vec4,
        let box := {y : Vec4 | y 0 ∈ Ioo (-ε - δ₀) δ₀ ∧ (splitChart y).2 ∈ Metric.ball 0 δ₀}
        ContDiffOn ℝ ∞ u box ∧
        (∀ y ∈ box, ∀ k : Fin 4,
          ∑ a : Fin 4, ∑ b : Fin 4, gInv y a b * chartJet ((fun _pd_y => chartJet (fun z => u z k) _pd_y b)) y a =
            ∑ a : Fin 4, B y a * chartJet (fun z => u z k) y a) ∧
        (∀ x ∈ Metric.ball 0 δ₀,
          u (splitChart.symm ((-ε), x)) = splitChart.symm ((-ε), x) + w₀ x ∧
          ∀ k : Fin 4, chartJet (fun z => u z k) (splitChart.symm ((-ε), x)) 0 =
            (if k = 0 then 1 else 0) + w₁ x k) ∧
        (∀ y ∈ box, ‖fderiv ℝ u y - ContinuousLinearMap.id ℝ Vec4‖ ≤ η) := by
  classical
  have hclose_ev : ∀ᶠ y in 𝓝 (0 : Vec4), y ∈ U ∧ ∀ a b : Fin 4, |gInv y a b - minkowskiMat a b| ≤ 1 / 64 := by
    refine Filter.inter_mem (oU.mem_nhds h0U) ?_
    change ∀ᶠ x in 𝓝 (0 : Vec4), ∀ a b : Fin 4, |gInv x a b - minkowskiMat a b| ≤ 1 / 64
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    have hc := ((hg_sm a b).continuousOn.continuousAt (oU.mem_nhds h0U)).tendsto
    have hmem : ∀ᶠ r in 𝓝 (gInv 0 a b), |r - minkowskiMat a b| ≤ 1 / 64 := by
      rw [hg_0]
      exact Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 64))
        fun r hr => by have h := hr; rw [Metric.mem_ball, Real.dist_eq] at h; exact h.le
    exact hc hmem
  obtain ⟨rU, hrU_pos, hrU_sub⟩ := Metric.mem_nhds_iff.1 hclose_ev
  let U₀ : Set Vec4 := Metric.ball 0 rU
  let W : Set (Vec4 × EuclideanSpace ℝ (Fin 5)) := {q | timeShift q.1 (q.2 (Fin.last 4)) ∈ U₀}
  have oW : IsOpen W := Metric.isOpen_ball.preimage (timeShift_contDiff.continuous.comp
    (continuous_fst.prodMk ((EuclideanSpace.proj (Fin.last 4)).continuous.comp continuous_snd)))
  let Ω : Set Vec3 := Metric.ball 0 rU
  let b₀ : Vec3 → Vec4 := fun x => splitChart.symm (0, x)
  let b₁ : Vec3 → Vec4 := fun _ => EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  let pad0 (c : ℝ) (w₀ : Vec3 → Vec4) (x : Vec3) : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 (Fin.snoc (b₀ x).ofLp c) + pad4to5 (w₀ x)
  let pad1 (w₁ : Vec3 → Vec4) (x : Vec3) : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 (Fin.snoc (b₁ x).ofLp 0) + pad4to5 (w₁ x)
  have hb₀_sm : ContDiff ℝ ∞ b₀ := splitChart.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hpad0_sm (c : ℝ) {w₀ : Vec3 → Vec4} (hw : ContDiff ℝ ∞ w₀) : ContDiff ℝ ∞ (pad0 c w₀) :=
    ((WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.2 fun j => by
        cases j using Fin.lastCases with
        | last =>
          change ContDiff ℝ ∞ (fun x => Fin.snoc (α := fun _ => ℝ) (b₀ x).ofLp c (Fin.last 4))
          simpa only [Fin.snoc_last] using (contDiff_const (c := c))
        | cast k =>
          have heq : (fun x => Fin.snoc (α := fun _ => ℝ) (b₀ x).ofLp c k.castSucc) = fun x => (b₀ x).ofLp k :=
            funext fun x => Fin.snoc_castSucc _ _ _
          change ContDiff ℝ ∞ (fun x => Fin.snoc (α := fun _ => ℝ) (b₀ x).ofLp c k.castSucc)
          rw [heq]
          exact (EuclideanSpace.proj k : Vec4 →L[ℝ] ℝ).contDiff.comp hb₀_sm)).add
      (pad4to5.toContinuousLinearMap.contDiff.comp hw)
  have hpad1_sm {w₁ : Vec3 → Vec4} (hw : ContDiff ℝ ∞ w₁) : ContDiff ℝ ∞ (pad1 w₁) :=
    (contDiff_const (c := WithLp.toLp 2 (Fin.snoc (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)).ofLp (0 : ℝ)))).add
      (pad4to5.toContinuousLinearMap.contDiff.comp hw)
  have h0W : (initialSlice 0, pad0 0 (fun _ => 0) 0) ∈ W := by
    have hz : pad0 0 (fun _ => 0) 0 (Fin.last 4) = 0 := by
      change (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (b₀ 0).ofLp 0)) (Fin.last 4) + pad4to5 0 (Fin.last 4) = 0
      rw [pad4to5_last, add_zero]; exact toLp_snoc_last _ _
    change timeShift (initialSlice 0) (pad0 0 (fun _ => 0) 0 (Fin.last 4)) ∈ U₀
    rw [hz, timeShift_initialSlice_zero]; exact Metric.mem_ball_self hrU_pos
  have hsA : ∀ i j, ContDiffOn ℝ ∞ (fun q => shiftedPrincipal 4 gInv q i j) W := fun i j =>
    ((hg_sm i j).mono fun y hy => (hrU_sub hy).1).comp
      (timeShift_contDiff.comp (contDiff_fst.prodMk
        ((EuclideanSpace.proj (Fin.last 4) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.comp contDiff_snd))).contDiffOn
      (fun _ hq => hq)
  have hsF : ContDiffOn ℝ ∞ (shiftedSource 4 B) {q | (q.1, q.2.1) ∈ W} := by
    refine (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]; intro k; cases k using Fin.lastCases with
    | last => simpa [shiftedSource] using contDiffOn_const
    | cast i =>
      simp only [Fin.castSucc_ne_last, ↓reduceIte]
      refine ContDiffOn.sum fun a _ => ?_
      have hq21 : ContDiff ℝ ∞ (fun q : Vec4 × EuclideanSpace ℝ (Fin 5) ×
          (Fin 4 → EuclideanSpace ℝ (Fin 5)) => q.2.1 (Fin.last 4)) :=
        (EuclideanSpace.proj (Fin.last 4) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.comp
          (contDiff_fst.comp contDiff_snd)
      have hB' : ContDiffOn ℝ ∞ (fun q : Vec4 × EuclideanSpace ℝ (Fin 5) ×
          (Fin 4 → EuclideanSpace ℝ (Fin 5)) => B (timeShift q.1 (q.2.1 (Fin.last 4))) a)
          {q | (q.1, q.2.1) ∈ W} :=
        ((hB_sm a).mono fun y hy => (hrU_sub hy).1).comp
          (timeShift_contDiff.comp (contDiff_fst.prodMk hq21)).contDiffOn (fun _ hq => hq)
      have hJ' : ContDiffOn ℝ ∞ (fun q : Vec4 × EuclideanSpace ℝ (Fin 5) ×
          (Fin 4 → EuclideanSpace ℝ (Fin 5)) => q.2.2 a i.castSucc) {q | (q.1, q.2.1) ∈ W} :=
        (((EuclideanSpace.proj i.castSucc : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => EuclideanSpace ℝ (Fin 5)) a)).contDiff.comp
            (contDiff_snd.comp contDiff_snd)).contDiffOn
      simpa [shiftedSource] using hB'.mul hJ'
  have hsymW : ∀ q ∈ W, (shiftedPrincipal 4 gInv q).IsSymm := fun q hq => hg_sym _ (hrU_sub hq).1
  have h0eq : shiftedPrincipal 4 gInv (initialSlice 0, pad0 0 (fun _ => 0) 0) = minkowskiMat := by
    have hz : pad0 0 (fun _ => 0) 0 (Fin.last 4) = 0 := by
      change (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (b₀ 0).ofLp 0)) (Fin.last 4) + pad4to5 0 (Fin.last 4) = 0
      rw [pad4to5_last, add_zero]; exact toLp_snoc_last _ _
    change gInv (timeShift (initialSlice 0) (pad0 0 (fun _ => 0) 0 (Fin.last 4))) = minkowskiMat
    rw [hz, timeShift_initialSlice_zero, hg_0]
  obtain ⟨c⟩ := WaveEvolution.construction_exists (shiftedPrincipal 4 gInv) (shiftedSource 4 B)
    Ω W 0 (pad0 0 (fun _ => 0)) (pad1 (fun _ => 0)) Metric.isOpen_ball (Metric.mem_ball_self hrU_pos) oW h0W
    (hpad0_sm 0 contDiff_const).contDiffOn (hpad1_sm contDiff_const).contDiffOn hsA hsF hsymW
    (by rw [h0eq]; exact minkowskiMat_time) (by rw [h0eq]; exact minkowskiMat_space)
  let R : ℝ := min (c.τ / 2) (rU * 3 / 4)
  let r₀ : ℝ := min (c.τ / 3) (rU / 2)
  let T : ℝ := min (c.τ / 8) (rU / 8)
  let δ₀ : ℝ := min (c.τ / 16) (rU / 16)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith [c.positive]) (by linarith)
  let d_of (ε : ℝ) (w₀ w₁ : Vec3 → Vec4) : Vec3 → EuclideanSpace ℝ (StateIndex 5) :=
    WaveEvolution.datum c.chart.coframe (pad0 ε w₀) (pad1 w₁)
  have hd_sm (ε : ℝ) {w₀ w₁ : Vec3 → Vec4} (hw0 : ContDiff ℝ ∞ w₀) (hw1 : ContDiff ℝ ∞ w₁) :
      ContDiffOn ℝ ∞ (d_of ε w₀ w₁) Ω :=
    WaveEvolution.datum_smooth c.chart.coframe (pad0 ε w₀) (pad1 w₁) Metric.isOpen_ball
      (hpad0_sm ε hw0).contDiffOn (hpad1_sm hw1).contDiffOn (U := univ) c.chart.smooth_coframe.contDiffOn
      (fun _ _ => mem_univ _)
  have hnear_0 : JetClose c.raw.K 5 c.raw.ε (d_of 0 (fun _ => 0) (fun _ => 0))
      (d_of 0 (fun _ => 0) (fun _ => 0)) := fun _ _ _ _ => by simpa using c.raw.positive
  have hsol_0 := c.solution hsymW Metric.isOpen_ball (hpad0_sm 0 contDiff_const).contDiffOn
    (hpad1_sm contDiff_const).contDiffOn hnear_0
  let proj4 : EuclideanSpace ℝ (StateIndex 5) →L[ℝ] Vec4 :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin 4 =>
        EuclideanSpace.proj ((none, k.castSucc) : StateIndex 5))
  let u_of (ε : ℝ) (w₀ w₁ : Vec3 → Vec4) (y : Vec4) : Vec4 :=
    proj4 (c.raw.S (d_of ε w₀ w₁) (splitChart y))
  have oDom : IsOpen c.domain := (isOpen_Ioo.prod Metric.isOpen_ball).preimage splitChart.continuous
  have hdom_N (y : Vec4) (hy : y ∈ c.domain) : splitChart y ∈ c.raw.N :=
    c.tube _ ⟨hy.1.1.le, hy.1.2.le⟩ _ hy.2
  have hu_sm (ε : ℝ) (w₀ w₁ : Vec3 → Vec4) : ContDiffOn ℝ ∞ (u_of ε w₀ w₁) c.domain :=
    proj4.contDiff.comp_contDiffOn
      ((c.raw.regular (d_of ε w₀ w₁)).comp splitChart.toContinuousLinearMap.contDiff.contDiffOn hdom_N)
  have hfderiv_0 : fderiv ℝ (u_of 0 (fun _ => 0) (fun _ => 0)) 0 = ContinuousLinearMap.id ℝ Vec4 := by
    have h0_mem : (0 : Vec4) ∈ c.domain := by
      have h0i : initialSlice 0 = (0 : Vec4) := by ext a; cases a using Fin.cases <;> simp [initialSlice]
      exact Eq.mp (congrArg (· ∈ c.domain) h0i) c.mem_domain
    have hdiff := ((hu_sm 0 (fun _ => 0) (fun _ => 0)).contDiffAt (oDom.mem_nhds h0_mem)).differentiableAt (by simp)
    apply ContinuousLinearMap.ext; intro v
    have hv_eq : v = ∑ a : Fin 4, v a • EuclideanSpace.single a (1 : ℝ) := by
      ext b; simp [EuclideanSpace.single, Pi.single_apply]
    rw [hv_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul]; congr 1
    cases a using Fin.cases with
    | zero =>
      have hinit_eq : initialSlice 0 = (0 : Vec4) := by ext b; cases b using Fin.cases <;> simp [initialSlice]
      have h1 := (hsol_0.2.2.2 0 (Metric.mem_ball_self hrU_pos) (by rwa [hinit_eq])).2
      rw [hinit_eq] at h1
      ext k
      have hk := congrFun (congrArg WithLp.ofLp h1) k.castSucc
      have hfd_k : fderiv ℝ (u_of 0 (fun _ => 0) (fun _ => 0)) 0 (EuclideanSpace.single 0 1) k =
          chartJet (fun z => c.field (pad0 0 (fun _ => 0)) (pad1 (fun _ => 0)) z k.castSucc) 0 0 := by
        change (chartJet (u_of 0 (fun _ => 0) (fun _ => 0)) 0 0).ofLp k = _
        rw [← Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.coordinate_jet _ hdiff 0 k]
        rfl
      rw [hfd_k]
      have hk' : chartJet (fun z => c.field (pad0 0 (fun _ => 0)) (pad1 (fun _ => 0)) z k.castSucc) 0 0 =
          pad1 (fun _ => 0) 0 k.castSucc := by
        rw [Analysis.HyperbolicPDE.Quasilinear.WaveEvolution.coordinate_jet _
          ((hsol_0.2.1.contDiffAt (oDom.mem_nhds h0_mem)).differentiableAt (by simp)) 0 k.castSucc]
        exact hk
      simpa [pad1, pad4to5, b₁, EuclideanSpace.single, Pi.single_apply] using hk'
    | succ i =>
      have hev : (fun x : Vec3 => u_of 0 (fun _ => 0) (fun _ => 0) (splitChart.symm (0, x))) =ᶠ[𝓝 (0 : Vec3)]
          fun x => splitChart.symm (0, x) :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_min c.positive hrU_pos))) fun x hx => by
          have hpk : splitChart.symm (0, x) = initialSlice x := by apply splitChart.injective; rw [splitChart.apply_symm_apply, WaveEvolution.split_initial]
          have hmem_x : initialSlice x ∈ c.domain := by
            change splitChart (initialSlice x) ∈ Ioo (-c.τ) c.τ ×ˢ Metric.ball 0 c.τ
            rw [WaveEvolution.split_initial]
            exact ⟨⟨by linarith [c.positive], c.positive⟩, Metric.ball_subset_ball (min_le_left _ _) hx⟩
          have h0 := (hsol_0.2.2.2 x (Metric.ball_subset_ball (min_le_right _ _) hx) hmem_x).1
          ext k
          have hk := congrFun (congrArg WithLp.ofLp h0) k.castSucc
          have hpk_eq : pad0 0 (fun _ => 0) x k.castSucc = splitChart.symm (0, x) k := by
            change (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (b₀ x).ofLp 0)) k.castSucc + pad4to5 0 k.castSucc = splitChart.symm (0, x) k
            rw [pad4to5_cast, toLp_snoc_cast]; exact add_zero (splitChart.symm (0, x) k)
          change u_of 0 (fun _ => 0) (fun _ => 0) (splitChart.symm (0, x)) k = splitChart.symm (0, x) k
          rw [hpk]; exact hk.trans (hpk_eq.trans (congrFun (congrArg WithLp.ofLp hpk) k))
      let Lin : Vec3 →L[ℝ] Vec4 :=
        { toFun := fun x => splitChart.symm (0, x)
          map_add' := fun x y => by apply splitChart.injective; simp only [map_add, splitChart.apply_symm_apply, Prod.mk_add_mk, add_zero]
          map_smul' := fun r x => by apply splitChart.injective; simp only [map_smul, splitChart.apply_symm_apply, RingHom.id_apply, Prod.smul_mk, smul_zero]
          cont := splitChart.symm.continuous.comp (continuous_const.prodMk continuous_id) }
      have hL0 : Lin 0 = 0 := by apply splitChart.injective; simp [Lin]
      have hcomp := ((hL0.symm ▸ hdiff.hasFDerivAt).comp (0 : Vec3) Lin.hasFDerivAt).fderiv
      have hLin_s : Lin (EuclideanSpace.single i 1) = EuclideanSpace.single i.succ (1 : ℝ) := by
        apply splitChart.injective
        simp only [Lin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, splitChart.apply_symm_apply]
        exact Prod.ext (by simp [EuclideanSpace.single]) (by ext j; simp [EuclideanSpace.single])
      have hlhs : fderiv ℝ (fun x : Vec3 => u_of 0 (fun _ => 0) (fun _ => 0) (splitChart.symm (0, x))) 0
          (EuclideanSpace.single i 1) = EuclideanSpace.single i.succ (1 : ℝ) := by
        rw [hev.fderiv_eq]; change fderiv ℝ Lin 0 _ = _; rw [Lin.hasFDerivAt.fderiv]; exact hLin_s
      have hrhs := congrArg (fun L => L (EuclideanSpace.single i 1)) hcomp
      rw [ContinuousLinearMap.comp_apply, hL0, hLin_s] at hrhs
      exact hrhs.symm.trans hlhs
  have h0_mem : (0 : Vec4) ∈ c.domain := by
    have h0i : initialSlice 0 = (0 : Vec4) := by ext a; cases a using Fin.cases <;> simp [initialSlice]
    exact Eq.mp (congrArg (· ∈ c.domain) h0i) c.mem_domain
  have hfd0_cont : ContinuousAt (fun y : Vec4 =>
      ‖fderiv ℝ (u_of 0 (fun _ => 0) (fun _ => 0)) y - ContinuousLinearMap.id ℝ Vec4‖) 0 :=
    ((((hu_sm 0 (fun _ => 0) (fun _ => 0)).contDiffAt (oDom.mem_nhds h0_mem)).fderiv_right (m := 1) (by simp)).continuousAt.sub
      continuousAt_const).norm
  have hfd0_small : ∀ᶠ y in 𝓝 (0 : Vec4),
      ‖fderiv ℝ (u_of 0 (fun _ => 0) (fun _ => 0)) y - ContinuousLinearMap.id ℝ Vec4‖ ≤ η / 2 := by
    have hlt : ‖fderiv ℝ (u_of 0 (fun _ => 0) (fun _ => 0)) 0 - ContinuousLinearMap.id ℝ Vec4‖ < η / 2 := by
      rw [hfderiv_0, sub_self, norm_zero]; exact half_pos hη
    exact (hfd0_cont.eventually (Iio_mem_nhds hlt)).mono fun _ h => h.le
  obtain ⟨rK, hrK_pos, hrK_sub⟩ := Metric.mem_nhds_iff.1 hfd0_small
  let T' : ℝ := min T (rK / 4)
  let δ₁ : ℝ := min δ₀ (rK / 4)
  have hT'_pos : 0 < T' := lt_min (lt_min (by linarith [c.positive]) (by linarith [hrU_pos])) (by positivity)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (by positivity)
  let K' : Set Vec4 := {y : Vec4 | y 0 ∈ Icc (-T') T' ∧ (splitChart y).2 ∈ Metric.closedBall 0 δ₁}
  have hK'_cpt : IsCompact K' := by
    have heq : K' = (fun p : ℝ × Vec3 => splitChart.symm (p.1, p.2)) '' (Icc (-T') T' ×ˢ Metric.closedBall 0 δ₁) := by
      ext y; constructor
      · intro hy; refine ⟨(y 0, (splitChart y).2), ⟨hy.1, hy.2⟩, ?_⟩
        rw [← WaveEvolution.split_time y]; exact splitChart.symm_apply_apply y
      · rintro ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
        exact ⟨by rw [← WaveEvolution.split_time, splitChart.apply_symm_apply]; exact ht,
               by rw [splitChart.apply_symm_apply]; exact hx⟩
    rw [heq]; exact (isCompact_Icc.prod (isCompact_closedBall 0 δ₁)).image splitChart.symm.continuous
  have hK'_dom : K' ⊆ c.domain := fun y hy => by
    change splitChart y ∈ Ioo (-c.τ) c.τ ×ˢ Metric.ball 0 c.τ
    have hsp : splitChart y = (y 0, (splitChart y).2) := by
      apply Prod.ext
      · simp [WaveEvolution.split_time]
      · rfl
    rw [hsp]
    have h1 : T' ≤ T := min_le_left _ _
    have hTτ : T ≤ c.τ / 8 := min_le_left _ _
    have h2 : δ₁ ≤ δ₀ := min_le_left _ _
    have hδτ : δ₀ ≤ c.τ / 16 := min_le_left _ _
    refine ⟨⟨by linarith [hy.1.1, c.positive, h1, hTτ], by linarith [hy.1.2, c.positive, h1, hTτ]⟩,
      Metric.closedBall_subset_ball (by linarith [c.positive]) hy.2⟩
  have hK'_fd0 (y : Vec4) (hy : y ∈ K') :
      ‖fderiv ℝ (u_of 0 (fun _ => 0) (fun _ => 0)) y - ContinuousLinearMap.id ℝ Vec4‖ ≤ η / 2 := by
    refine hrK_sub ?_
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖y‖ ^ 2 < rK ^ 2 := by
      have hy0 : |y 0| ≤ T' := abs_le.2 hy.1
      have hs : ‖(splitChart y).2‖ ≤ δ₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy.2
      have hTle : T' ≤ rK / 4 := min_le_right _ _
      have hδle : δ₁ ≤ rK / 4 := min_le_right _ _
      have hnorm : ‖y‖ ^ 2 = (y 0) ^ 2 + ‖(splitChart y).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs, WaveEvolution.split_space]
      rw [hnorm]; nlinarith [sq_abs (y 0), abs_nonneg (y 0), norm_nonneg ((splitChart y).2)]
    nlinarith [norm_nonneg y]
  -- Pick `ε₁ > 0` so `(pad0 ε 0, pad1 0)` is strictly inside the JetClose ball and `‖fderiv - fderiv₀‖ ≤ η/4` on `K'`.
  obtain ⟨δ_j, hδj_pos, hδj⟩ :=
    Analysis.HyperbolicPDE.Quasilinear.WaveDataJet.datum_neighborhood
      c.chart.coframe c.chart.smooth_coframe Metric.isOpen_ball c.raw.compact c.raw.subset_domain
      5 (half_pos c.raw.positive) (hpad0_sm 0 contDiff_const).contDiffOn (hpad1_sm contDiff_const).contDiffOn
  let ε_j : ℝ := δ_j / 2
  have hεj_pos : 0 < ε_j := half_pos hδj_pos
  have hε_half (ε : ℝ) (hε : |ε| ≤ ε_j) :
      JetClose c.raw.K 5 (c.raw.ε / 2) (d_of 0 (fun _ => 0) (fun _ => 0)) (d_of ε (fun _ => 0) (fun _ => 0)) := by
    have hdiff_const : (pad0 0 (fun _ => 0) - pad0 ε (fun _ => 0)) =
        fun _ => -(EuclideanSpace.single (Fin.last 4) ε) := by
      ext x j
      change (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (b₀ x).ofLp 0) + pad4to5 0) j -
        (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (b₀ x).ofLp ε) + pad4to5 0) j =
        -(EuclideanSpace.single (Fin.last 4) ε j)
      fin_cases j <;> simp [EuclideanSpace.single, Fin.snoc, Fin.last]
    have hj_pad0 : JetClose c.raw.K (1 + 5) δ_j (pad0 0 (fun _ => 0)) (pad0 ε (fun _ => 0)) := by
      intro j _ x _
      have hfd_sub : iteratedFDeriv ℝ j (pad0 0 (fun _ => 0)) x - iteratedFDeriv ℝ j (pad0 ε (fun _ => 0)) x =
          iteratedFDeriv ℝ j (fun _ : Vec3 => -(EuclideanSpace.single (Fin.last 4) ε)) x := by
        rw [← iteratedFDeriv_sub_apply (i := j)
          (((hpad0_sm 0 contDiff_const).contDiffAt).of_le (by simp))
          (((hpad0_sm ε contDiff_const).contDiffAt).of_le (by simp))]
        change iteratedFDeriv ℝ j (pad0 0 (fun _ => 0) - pad0 ε (fun _ => 0)) x = _
        rw [hdiff_const]
      rw [dist_eq_norm, hfd_sub]
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero, norm_neg]
        have hnp : ‖EuclideanSpace.single (Fin.last 4) ε‖ = |ε| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_five]
          simp [EuclideanSpace.single, Fin.last, Real.sqrt_sq_eq_abs]
        rw [hnp]; dsimp only [ε_j] at hε; linarith
      | succ k =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simpa using hδj_pos
    have hj_pad1 : JetClose c.raw.K (1 + 5) δ_j (pad1 (fun _ => 0)) (pad1 (fun _ => 0)) :=
      fun _ _ _ _ => by simpa using hδj_pos
    exact hδj (pad0 ε (fun _ => 0)) (pad1 (fun _ => 0))
      (hpad0_sm ε contDiff_const).contDiffOn (hpad1_sm contDiff_const).contDiffOn hj_pad0 hj_pad1
  have hε_fd : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ min ε_j (T' / 2) ∧
      ∀ ε : ℝ, |ε| ≤ ε₁ → ∀ y ∈ K',
        ‖fderiv ℝ (u_of ε (fun _ => 0) (fun _ => 0)) y - fderiv ℝ (u_of 0 (fun _ => 0) (fun _ => 0)) y‖ ≤ η / 4 := by
    by_contra! hbad
    have hseq_ex (n : ℕ) : ∃ p : ℝ × Vec4, |p.1| ≤ min (1 / (n + 1 : ℝ)) (min ε_j (T' / 2)) ∧
        p.2 ∈ K' ∧ η / 4 < ‖fderiv ℝ (u_of p.1 (fun _ => 0) (fun _ => 0)) p.2 -
          fderiv ℝ (u_of 0 (fun _ => 0) (fun _ => 0)) p.2‖ := by
      obtain ⟨ε, hε, y, hy, hgt⟩ := hbad (min (1 / (n + 1 : ℝ)) (min ε_j (T' / 2)))
        (lt_min (by positivity) (lt_min hεj_pos (half_pos hT'_pos))) (min_le_right _ _)
      exact ⟨(ε, y), hε, hy, hgt⟩
    choose seq hε_seq hy_seq hgt_seq using hseq_ex
    have hε_lim : Tendsto (fun n => (seq n).1) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact (hε_seq n).trans (min_le_left _ _))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hconv_f : ConvergesSmoothlyOn Ω (fun n => pad0 (seq n).1 (fun _ => 0)) (pad0 0 (fun _ => 0)) := by
      intro k
      have hsm_p : ContDiffOn ℝ ∞ (fun r : ℝ × Vec3 => pad0 r.1 (fun _ => 0) r.2) (univ ×ˢ Ω) :=
        ((WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearMap.contDiff.comp
          (contDiff_pi.2 fun j => by
            cases j using Fin.lastCases with
            | last =>
              change ContDiff ℝ ∞ (fun r : ℝ × Vec3 => Fin.snoc (α := fun _ => ℝ) (b₀ r.2).ofLp r.1 (Fin.last 4))
              simpa only [Fin.snoc_last] using (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × Vec3 → ℝ))
            | cast i =>
              change ContDiff ℝ ∞ (fun r : ℝ × Vec3 => Fin.snoc (α := fun _ => ℝ) (b₀ r.2).ofLp r.1 i.castSucc)
              have heq : (fun r : ℝ × Vec3 => Fin.snoc (α := fun _ => ℝ) (b₀ r.2).ofLp r.1 i.castSucc) =
                  fun r => (b₀ r.2).ofLp i := funext fun r => Fin.snoc_castSucc _ _ _
              rw [heq]; exact (EuclideanSpace.proj i : Vec4 →L[ℝ] ℝ).contDiff.comp (hb₀_sm.comp contDiff_snd))).contDiffOn.add
          contDiffOn_const
      exact tendsto_iteratedFDeriv_of_contDiffOn_prod (f := fun ε => pad0 ε (fun _ => 0))
        Metric.isOpen_ball hsm_p hε_lim k
    have hconv_g : ConvergesSmoothlyOn Ω (fun _ => pad1 (fun _ => 0)) (pad1 (fun _ => 0)) :=
      fun k => Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x _ =>
        ⟨univ, Filter.univ_mem, Filter.Eventually.of_forall fun _ _ _ => by simpa using hε⟩
    have hconv_d : ConvergesSmoothlyOn Ω (fun n => d_of (seq n).1 (fun _ => 0) (fun _ => 0))
        (d_of 0 (fun _ => 0) (fun _ => 0)) :=
      WaveDataJet.datum_convergence c.chart.coframe c.chart.smooth_coframe Metric.isOpen_ball
        (fun n => (hpad0_sm (seq n).1 contDiff_const).contDiffOn) (fun _ => (hpad1_sm contDiff_const).contDiffOn)
        (hpad0_sm 0 contDiff_const).contDiffOn (hpad1_sm contDiff_const).contDiffOn hconv_f hconv_g
    have hconv_S : ConvergesSmoothlyOn c.raw.N
        (fun n => c.raw.S (d_of (seq n).1 (fun _ => 0) (fun _ => 0)))
        (c.raw.S (d_of 0 (fun _ => 0) (fun _ => 0))) :=
      (c.raw.solve _ (hd_sm 0 contDiff_const contDiff_const) hnear_0).2.2.2 _
        (fun n => hd_sm (seq n).1 contDiff_const contDiff_const) hconv_d
    let Cop : ℝ := ‖proj4‖ * ‖splitChart.toContinuousLinearMap‖ + 1
    have hCop_pos : 0 < Cop := by positivity
    have hS_ev := hconv_S.eventually_jetClose (hK'_cpt.image splitChart.continuous)
      (by rintro _ ⟨y, hy, rfl⟩; exact hdom_N y (hK'_dom hy)) 1 (div_pos (by linarith : 0 < η / 4) hCop_pos)
    obtain ⟨n, hn⟩ := hS_ev.exists
    have hdist := hn 1 (by simp) (splitChart (seq n).2) ⟨(seq n).2, hy_seq n, rfl⟩
    have hbound : ‖fderiv ℝ (u_of (seq n).1 (fun _ => 0) (fun _ => 0)) (seq n).2 -
        fderiv ℝ (u_of 0 (fun _ => 0) (fun _ => 0)) (seq n).2‖ ≤ η / 4 :=
      opNorm_proj_fderiv_diff_le c.raw.open_domain proj4 (hdom_N _ (hK'_dom (hy_seq n)))
        (c.raw.regular _) (c.raw.regular _) hdist.le
    linarith [hgt_seq n]
  obtain ⟨ε₁, hε₁_pos, hε₁_le, hε₁_fd⟩ := hε_fd
  let δ₀' : ℝ := min δ₁ (T' / 2)
  refine ⟨ε₁, δ₀', hε₁_pos, lt_min hδ₁_pos (half_pos hT'_pos), ?_⟩
  intro ε hε
  have hnear_base_half : JetClose c.raw.K 5 (c.raw.ε / 2) (d_of 0 (fun _ => 0) (fun _ => 0))
      (d_of ε (fun _ => 0) (fun _ => 0)) :=
    hε_half ε (by rw [abs_of_pos hε.1]; exact hε.2.le.trans (hε₁_le.trans (min_le_left _ _)))
  have hnear_base : JetClose c.raw.K 5 c.raw.ε (d_of 0 (fun _ => 0) (fun _ => 0))
      (d_of ε (fun _ => 0) (fun _ => 0)) := fun k hk x hx =>
    (hnear_base_half k hk x hx).trans (by linarith [c.raw.positive])
  -- Now find `(N, μ)` for this fixed `ε`.
  have hNμ : ∃ (N : ℕ) (μ : ℝ), 0 < μ ∧
      ∀ (w₀ w₁ : Vec3 → Vec4), ContDiff ℝ ∞ w₀ → ContDiff ℝ ∞ w₁ →
        (∀ r ≤ N, ∀ x : Vec3, ‖iteratedFDeriv ℝ r w₀ x‖ ≤ μ ∧ ‖iteratedFDeriv ℝ r w₁ x‖ ≤ μ) →
        JetClose c.raw.K 5 c.raw.ε (d_of 0 (fun _ => 0) (fun _ => 0)) (d_of ε w₀ w₁) ∧
        ∀ y ∈ K', ‖fderiv ℝ (u_of ε w₀ w₁) y - fderiv ℝ (u_of ε (fun _ => 0) (fun _ => 0)) y‖ ≤ η / 4 := by
    by_contra! hbad
    have hseq_ex (n : ℕ) : ∃ p : (Vec3 → Vec4) × (Vec3 → Vec4),
        ContDiff ℝ ∞ p.1 ∧ ContDiff ℝ ∞ p.2 ∧
        (∀ r ≤ n, ∀ x : Vec3, ‖iteratedFDeriv ℝ r p.1 x‖ ≤ 1 / (n + 1 : ℝ) ∧
          ‖iteratedFDeriv ℝ r p.2 x‖ ≤ 1 / (n + 1 : ℝ)) ∧
        (¬ JetClose c.raw.K 5 c.raw.ε (d_of 0 (fun _ => 0) (fun _ => 0)) (d_of ε p.1 p.2) ∨
         ∃ y ∈ K', η / 4 < ‖fderiv ℝ (u_of ε p.1 p.2) y -
           fderiv ℝ (u_of ε (fun _ => 0) (fun _ => 0)) y‖) := by
      obtain ⟨w₀, w₁, hw0, hw1, hbd, hfail⟩ := hbad n (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨(w₀, w₁), hw0, hw1, hbd,
        if hc : JetClose c.raw.K 5 c.raw.ε (d_of 0 (fun _ => 0) (fun _ => 0)) (d_of ε w₀ w₁)
        then Or.inr (hfail hc) else Or.inl hc⟩
    choose seq hw0 hw1 hbd hfail using hseq_ex
    have hconv_pad (g : ℕ → Vec3 → Vec4) (hg : ∀ n, ContDiff ℝ ∞ (g n))
        (hgb : ∀ n r, r ≤ n → ∀ x : Vec3, ‖iteratedFDeriv ℝ r (g n) x‖ ≤ 1 / (n + 1 : ℝ))
        {base : Vec3 → EuclideanSpace ℝ (Fin 5)} (hbase : ContDiff ℝ ∞ base) :
        ConvergesSmoothlyOn Ω (fun n x => base x + pad4to5 (g n x)) base := by
      intro k
      apply (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).2
      intro K _ _
      rw [Metric.tendstoUniformlyOn_iff]
      intro τ hτ
      obtain ⟨M₀, hM₀⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hτ)).exists_forall_of_atTop
      filter_upwards [Filter.eventually_ge_atTop (max k M₀)] with n hn x _
      have hsub_eq : iteratedFDeriv ℝ k (fun z => base z + pad4to5 (g n z)) x - iteratedFDeriv ℝ k base x =
          iteratedFDeriv ℝ k (pad4to5.toContinuousLinearMap ∘ g n) x := by
        change iteratedFDeriv ℝ k (base + (pad4to5.toContinuousLinearMap ∘ g n)) x - iteratedFDeriv ℝ k base x = _
        rw [iteratedFDeriv_add_apply (hbase.contDiffAt.of_le (by simp))
          ((pad4to5.toContinuousLinearMap.contDiff.comp (hg n)).contDiffAt.of_le (by simp)),
          add_sub_cancel_left]
      rw [dist_eq_norm, norm_sub_rev, hsub_eq]
      have hnorm_eq : ‖iteratedFDeriv ℝ k (pad4to5.toContinuousLinearMap ∘ g n) x‖ =
          ‖iteratedFDeriv ℝ k (g n) x‖ := by
        have h := pad4to5.norm_iteratedFDeriv_comp_left (f := g n) (x := x) (i := k)
          ((hg n).contDiffAt (x := x)) (by simp : (k : ℕ∞ω) ≤ ∞)
        simpa using h
      rw [hnorm_eq]
      exact (hgb n k ((le_max_left k M₀).trans hn) x).trans_lt (hM₀ n ((le_max_right k M₀).trans hn))
    have hpad0_base_sm : ContDiff ℝ ∞ (fun x : Vec3 => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (b₀ x).ofLp ε)) := by
      have heq : (fun x : Vec3 => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (b₀ x).ofLp ε)) = pad0 ε (fun _ => 0) := by
        funext x; simp [pad0, map_zero]
      rw [heq]; exact hpad0_sm ε contDiff_const
    have hpad1_base_sm : ContDiff ℝ ∞ (fun _ : Vec3 => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)).ofLp (0 : ℝ))) :=
      contDiff_const
    have hconv_f : ConvergesSmoothlyOn Ω (fun n => pad0 ε (seq n).1) (pad0 ε (fun _ => 0)) := by
      have h := hconv_pad (fun n => (seq n).1) hw0 (fun n r hr x => (hbd n r hr x).1) hpad0_base_sm
      have h0eq : (fun x : Vec3 => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (b₀ x).ofLp ε)) = pad0 ε (fun _ => 0) := by
        funext x; simp [pad0, map_zero]
      rwa [h0eq] at h
    have hconv_g : ConvergesSmoothlyOn Ω (fun n => pad1 (seq n).2) (pad1 (fun _ => 0)) := by
      have h := hconv_pad (fun n => (seq n).2) hw1 (fun n r hr x => (hbd n r hr x).2) hpad1_base_sm
      have h0eq : (fun _ : Vec3 => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)).ofLp (0 : ℝ))) = pad1 (fun _ => 0) := by
        funext x; simp [pad1, b₁, map_zero]
      rwa [h0eq] at h
    have hconv_d : ConvergesSmoothlyOn Ω (fun n => d_of ε (seq n).1 (seq n).2)
        (d_of ε (fun _ => 0) (fun _ => 0)) :=
      WaveDataJet.datum_convergence c.chart.coframe c.chart.smooth_coframe Metric.isOpen_ball
        (fun n => (hpad0_sm ε (hw0 n)).contDiffOn) (fun n => (hpad1_sm (hw1 n)).contDiffOn)
        (hpad0_sm ε contDiff_const).contDiffOn (hpad1_sm contDiff_const).contDiffOn hconv_f hconv_g
    have hjet_ev : ∀ᶠ n in atTop,
        JetClose c.raw.K 5 c.raw.ε (d_of 0 (fun _ => 0) (fun _ => 0)) (d_of ε (seq n).1 (seq n).2) := by
      filter_upwards [hconv_d.eventually_jetClose c.raw.compact c.raw.subset_domain 5 (half_pos c.raw.positive)]
        with n hn k hk x hx
      calc dist (iteratedFDeriv ℝ k (d_of 0 (fun _ => 0) (fun _ => 0)) x)
              (iteratedFDeriv ℝ k (d_of ε (seq n).1 (seq n).2) x)
          ≤ dist (iteratedFDeriv ℝ k (d_of 0 (fun _ => 0) (fun _ => 0)) x)
              (iteratedFDeriv ℝ k (d_of ε (fun _ => 0) (fun _ => 0)) x) +
            dist (iteratedFDeriv ℝ k (d_of ε (fun _ => 0) (fun _ => 0)) x)
              (iteratedFDeriv ℝ k (d_of ε (seq n).1 (seq n).2) x) := dist_triangle _ _ _
        _ < c.raw.ε / 2 + c.raw.ε / 2 := add_lt_add (hnear_base_half k hk x hx) (hn k hk x hx)
        _ = c.raw.ε := add_halves _
    have hconv_S : ConvergesSmoothlyOn c.raw.N
        (fun n => c.raw.S (d_of ε (seq n).1 (seq n).2))
        (c.raw.S (d_of ε (fun _ => 0) (fun _ => 0))) :=
      (c.raw.solve _ (hd_sm ε contDiff_const contDiff_const) hnear_base).2.2.2 _
        (fun n => hd_sm ε (hw0 n) (hw1 n)) hconv_d
    let Cop : ℝ := ‖proj4‖ * ‖splitChart.toContinuousLinearMap‖ + 1
    have hCop_pos : 0 < Cop := by positivity
    have hS_ev := hconv_S.eventually_jetClose (hK'_cpt.image splitChart.continuous)
      (by rintro _ ⟨y, hy, rfl⟩; exact hdom_N y (hK'_dom hy)) 1 (div_pos (by linarith : 0 < η / 4) hCop_pos)
    obtain ⟨n, hnj, hns⟩ := (hjet_ev.and hS_ev).exists
    rcases hfail n with hbad_j | ⟨y, hy, hbad_f⟩
    · exact hbad_j hnj
    · have hdist := hns 1 (by simp) (splitChart y) ⟨y, hy, rfl⟩
      have hbound : ‖fderiv ℝ (u_of ε (seq n).1 (seq n).2) y -
          fderiv ℝ (u_of ε (fun _ => 0) (fun _ => 0)) y‖ ≤ η / 4 :=
        opNorm_proj_fderiv_diff_le c.raw.open_domain proj4 (hdom_N y (hK'_dom hy))
        (c.raw.regular _) (c.raw.regular _) hdist.le
      linarith
  obtain ⟨N, μ, hμ_pos, hNμ_ok⟩ := hNμ
  refine ⟨N, μ, hμ_pos, fun w₀ w₁ hw0 hw1 hbd => ?_⟩
  obtain ⟨hnear, hfd_pert⟩ := hNμ_ok w₀ w₁ hw0 hw1 hbd
  have hsol := c.solution hsymW Metric.isOpen_ball (hpad0_sm ε hw0).contDiffOn (hpad1_sm hw1).contDiffOn hnear
  have hδ₀'_pos : 0 < δ₀' := lt_min hδ₁_pos (half_pos hT'_pos)
  have hδ_le_τ : δ₀' ≤ c.τ / 16 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_le_rU : δ₀' ≤ rU / 16 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_lt_half : ε < T' / 2 := hε.2.trans_le (hε₁_le.trans (min_le_right _ _))
  have hT'_τ : T' ≤ c.τ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hT'_rU : T' ≤ rU / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_half : δ₀' ≤ T' / 2 := min_le_right _ _
  refine perturbed_solution_shift hrU_pos hrU_sub hg_sm hg_sym c.positive hε.1 hδ₀'_pos
    hδ_le_τ hδ_le_rU (by linarith) (by linarith) oDom
    (fun y => by rfl) hsol.2.1 (hu_sm ε w₀ w₁) (fun y => rfl)
    (fun y hy => (hsol.2.2.1 y hy).1)
    (fun y hy => (hsol.2.2.1 y hy).2)
    (fun x hx => hsol.2.2.2 x (Metric.ball_subset_ball (min_le_right _ _) hx)
      (by
        change splitChart (initialSlice x) ∈ Ioo (-c.τ) c.τ ×ˢ Metric.ball 0 c.τ
        rw [WaveEvolution.split_initial]
        exact ⟨⟨by linarith [c.positive], c.positive⟩, Metric.ball_subset_ball (min_le_left _ _) hx⟩))
    (fun y hy0 hysp => hfd_pert y ⟨⟨by linarith [hy0.1], by linarith [hy0.2]⟩, Metric.closedBall_subset_closedBall (min_le_left _ _) hysp⟩)
    (fun y hy0 hysp => hε₁_fd ε (by rw [abs_of_pos hε.1]; exact hε.2.le) y ⟨⟨by linarith [hy0.1], by linarith [hy0.2]⟩, Metric.closedBall_subset_closedBall (min_le_left _ _) hysp⟩)
    (fun y hy0 hysp => hK'_fd0 y ⟨⟨by linarith [hy0.1], by linarith [hy0.2]⟩, Metric.closedBall_subset_closedBall (min_le_left _ _) hysp⟩)
    (by linarith)

end PerturbedHarmonicCoords

end
end TruthMines.Core.Geometry.Lorentzian.MGHD
