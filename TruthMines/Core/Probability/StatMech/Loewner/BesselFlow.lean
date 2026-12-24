module

public import TruthMines.Core.Probability.StatMech.Loewner.ExitFormula
public import TruthMines.Core.Probability.StatMech.Loewner.RealTrajectories

/-!
# The Bessel flow: one point

Let `B` be a Brownian motion and `v ≠ 0` a real number. For the driving function `-v (B_t - B_0)`
(`besselDriving`), the trajectory `u` of a real point `x > 0` for the Loewner equation gives the
solution `X_t = u_t + v (B_t - B_0)` of the Bessel equation

`dX = 2 / X dt + v dB`, `X_0 = x`,

up to the time when `X` hits `0`. This time is the lifetime of the trajectory from `x`
(equivalently, the first time `x` lies in the closure of a hull; unlike Rohde–Schramm's swallowing
time, this does not exclude points on the trace). We prove:

* if `v² ≤ 4`, then almost surely every `x > 0` survives for all times (`ae_forall_survives`);
* if `v² > 4`, then almost surely every `x > 0` fails to survive to some finite time
  (`ae_forall_exists_not_survives`).

The proofs apply the exit formula `exists_exit` to `x² - log x`, `x ^ (1 - 4 / v²)` and `-x²`.

Reference: S. Rohde, O. Schramm, *Basic properties of SLE*, Ann. of Math. 161 (2005), 883–924,
Section 6 (Lemmas 6.2 and 6.5 in the arXiv version math/0106036).
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

/-! ## Two bounds for probabilities -/

section Bounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Markov's inequality for a bounded nonnegative function, for a set which need not be
measurable. -/
theorem measure_le_div_of_forall_le [IsProbabilityMeasure μ] {φ : Ω → ℝ} {A : Set Ω} {a C M : ℝ}
    (hφ : Measurable φ) (h0 : ∀ ω, 0 ≤ φ ω) (hM : ∀ ω, φ ω ≤ M) (hC : ∫ ω, φ ω ∂μ ≤ C)
    (ha : 0 < a) (hA : ∀ ω ∈ A, a ≤ φ ω) : μ A ≤ ENNReal.ofReal (C / a) := by
  have hint : Integrable φ μ := Integrable.of_bound hφ.aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact hM ω)
  have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall h0) hint a
  calc μ A ≤ μ {ω | a ≤ φ ω} := measure_mono hA
    _ = ENNReal.ofReal (μ.real {ω | a ≤ φ ω}) := (ofReal_measureReal).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((le_div_iff₀' ha).2 (h1.trans hC))

/-- To bound the measure of `A`, it suffices to bound the measure of the part of `A` where a
property `P n` holds, for all large `n`, if every point of `A` has the property `P n` for all large
`n`. No measurability is needed. -/
theorem measure_le_of_forall_eventually {A : Set Ω} {P : ℕ → Ω → Prop} {c : ℝ≥0∞}
    (hA : ∀ ω ∈ A, ∀ᶠ n in atTop, P n ω) (h : ∀ᶠ n in atTop, μ {ω | ω ∈ A ∧ P n ω} ≤ c) :
    μ A ≤ c := by
  let S : ℕ → Set Ω := fun n ↦ {ω | ω ∈ A ∧ ∀ m ≥ n, P m ω}
  have hS : Monotone S := fun n m hnm ω hω ↦ ⟨hω.1, fun k hk ↦ hω.2 k (hnm.trans hk)⟩
  have hAS : A ⊆ ⋃ n, S n := fun ω hω ↦ by
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hA ω hω)
    exact mem_iUnion.2 ⟨n, hω, hn⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine (measure_mono hAS).trans ?_
  rw [hS.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  refine (measure_mono fun ω hω ↦ ?_).trans (hN (max n N) (le_max_right _ _))
  exact ⟨hω.1, hω.2 _ (le_max_left _ _)⟩

end Bounds

/-! ## The Bessel equation and the Loewner equation -/

/-- The driving function `-v (B_t - B_0)`. -/
noncomputable def besselDriving (v : ℝ) (B : C(ℝ≥0, ℝ)) (r : ℝ) : ℝ := -noise v B r

variable {v x : ℝ} {B : C(ℝ≥0, ℝ)}

theorem continuous_besselDriving (v : ℝ) (B : C(ℝ≥0, ℝ)) : Continuous (besselDriving v B) :=
  (continuous_noise v B).neg

@[simp]
theorem besselDriving_zero (v : ℝ) (B : C(ℝ≥0, ℝ)) : besselDriving v B 0 = 0 := by
  rw [besselDriving, noise_zero, neg_zero]

/-- A solution of the Bessel equation without zeros gives a trajectory for the Loewner equation. -/
theorem IsNoiseSolution.isLoewnerTrajectory_besselDriving {X : ℝ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (h : IsNoiseSolution (fun x : ℝ ↦ 2 / x) (noise v B) σ x X)
    (h0 : ∀ s ∈ Icc 0 σ, X s ≠ 0) :
    IsLoewnerTrajectory (besselDriving v B) σ x (fun s ↦ (X s : ℂ) + besselDriving v B s) := by
  have h1 := h.map (a := fun x : ℂ ↦ 2 / x) Complex.ofRealCLM
    (continuousOn_const.div h.continuousOn h0) (fun r _ ↦ by simp)
  refine IsNoiseSolution.isLoewnerTrajectory hσ ?_
    (fun s hs ↦ by simpa using h0 s hs)
  rw [besselDriving_zero, Complex.ofReal_zero, sub_zero]
  refine h1.congr_noise fun r _ ↦ ?_
  simp [besselDriving]

/-- A positive solution of the Bessel equation is the distance of the trajectory from the driving
function. -/
theorem IsNoiseSolution.eq_of_isLoewnerTrajectory {X : ℝ → ℝ} {σ s t : ℝ} {u : ℝ → ℂ}
    (h : IsNoiseSolution (fun x : ℝ ↦ 2 / x) (noise v B) σ x X)
    (h0 : ∀ s ∈ Icc 0 σ, X s ≠ 0) (hu : IsLoewnerTrajectory (besselDriving v B) t x u)
    (hs : s ∈ Icc 0 σ) (hst : s ≤ t) : X s = (u s).re - besselDriving v B s := by
  have h1 := (h.isLoewnerTrajectory_besselDriving (hs.1.trans hs.2) h0).mono hs.2
  rw [← h1.eqOn (hu.mono hst) (continuous_besselDriving v B) ⟨hs.1, le_rfl⟩]
  simp

/-! ## One point -/

private theorem contDiffOn_two_div : ContDiffOn ℝ 1 (fun x : ℝ ↦ 2 / x) (Ioi 0) :=
  contDiffOn_const.div contDiffOn_id fun _ hx ↦ (ne_of_gt hx)

/-- If `v² ≤ 4`, then a point `x > 0` survives up to time `t`. -/
theorem measure_not_survives_eq_zero (hv : v ^ 2 ≤ 4) (hx : 0 < x) (t : ℝ≥0) :
    wienerMeasure {B | ¬ Survives (besselDriving v B) t x} = 0 := by
  let F : ℝ → ℝ := fun x ↦ x ^ 2 - Real.log x
  let C : ℝ := F x + (4 + v ^ 2) * t
  -- the bound at the exit from `[1 / n, n]`
  have key : ∀ᶠ n : ℕ in atTop, wienerMeasure {B | ¬ Survives (besselDriving v B) t x} ≤
      ENNReal.ofReal (C / Real.log n) := by
    filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually_ge_atTop x,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop x⁻¹] with n hn2 hnx hnx'
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hn0 : (0 : ℝ) < n := by linarith
    have hKΩ : Icc (n : ℝ)⁻¹ n ⊆ Ioi 0 := fun y hy ↦ (inv_pos.2 hn0).trans_le hy.1
    have hxK : x ∈ Icc (n : ℝ)⁻¹ n := ⟨inv_le_of_inv_le₀ hx hnx', hnx⟩
    obtain ⟨σ, Z, hσ, hZm, hZ, hF⟩ :=
      exists_exit isOpen_Ioi isCompact_Icc hKΩ contDiffOn_two_div v hxK t
    have hZK (B) : Z B (σ B) ∈ Icc (n : ℝ)⁻¹ n := (hZ B).2.2.1 _ ⟨(σ B).2, le_rfl⟩
    have hFC : ContDiffOn ℝ 3 F (Ioi 0) := (contDiffOn_id.pow 2).sub
      (Real.contDiffOn_log.mono fun y hy ↦ ne_of_gt hy)
    have hLF : ∀ y ∈ Icc (n : ℝ)⁻¹ n, noiseGenerator (fun x : ℝ ↦ 2 / x) v F y ≤ 4 + v ^ 2 := by
      intro y hy
      have hy0 : 0 < y := hKΩ hy
      have h1 : ∀ᶠ w in 𝓝 y, HasDerivAt F (2 * w - w⁻¹) w := by
        filter_upwards [Ioi_mem_nhds hy0] with w hw
        simpa using (hasDerivAt_pow 2 w).fun_sub (Real.hasDerivAt_log (ne_of_gt hw))
      have h2 : HasDerivAt (fun w : ℝ ↦ 2 * w - w⁻¹) (2 + (y ^ 2)⁻¹) y := by
        simpa using ((hasDerivAt_id' y).const_mul 2).fun_sub (hasDerivAt_inv hy0.ne')
      rw [noiseGenerator_real h1 h2]
      have h3 : 2 / y * (2 * y - y⁻¹) + v ^ 2 / 2 * (2 + (y ^ 2)⁻¹) =
          4 + v ^ 2 - (2 - v ^ 2 / 2) * (y ^ 2)⁻¹ := by
        field_simp
        ring
      rw [h3]
      have h4 : 0 ≤ (2 - v ^ 2 / 2) * (y ^ 2)⁻¹ := mul_nonneg (by linarith) (by positivity)
      linarith
    have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
    have hlog {y : ℝ} (hy : 0 < y) : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy
    refine measure_le_div_of_forall_le (φ := fun B ↦ F (Z B (σ B))) (M := n ^ 2 + Real.log n)
      ((by fun_prop : Measurable F).comp hZm) (fun B ↦ ?_) (fun B ↦ ?_) ?_ hlogn fun B hB ↦ ?_
    · have h2 := hlog (hKΩ (hZK B))
      change 0 ≤ Z B (σ B) ^ 2 - Real.log (Z B (σ B))
      nlinarith [sq_nonneg (Z B (σ B) - 1)]
    · have h1 := hZK B
      have h2 := Real.log_le_log (inv_pos.2 hn0) h1.1
      rw [Real.log_inv] at h2
      have h3 := pow_le_pow_left₀ (le_of_lt (hKΩ h1)) h1.2 2
      change Z B (σ B) ^ 2 - Real.log (Z B (σ B)) ≤ _
      linarith
    · refine (hF F (4 + v ^ 2) hFC hLF).trans ?_
      have h1 : ∫ B, (σ B : ℝ) ∂wienerMeasure ≤ t := by
        have h2 := integral_mono_of_nonneg (μ := wienerMeasure)
          (Eventually.of_forall fun B ↦ (σ B).2) (integrable_const (t : ℝ))
          (Eventually.of_forall fun B ↦ NNReal.coe_le_coe.2 (hZ B).1)
        simpa using h2
      simp only [C]
      gcongr
    · have h1 : σ B ≠ t := fun h ↦ hB ⟨_, h ▸ (hZ B).2.1.isLoewnerTrajectory_besselDriving (σ B).2
        fun s hs ↦ ne_of_gt (hKΩ ((hZ B).2.2.1 s hs))⟩
      have h2 := (hZ B).2.2.2.resolve_left h1
      rw [frontier_Icc (hxK.1.trans hxK.2)] at h2
      rcases h2 with h2 | h2
      · simp only [F, h2, Real.log_inv]
        have : 0 ≤ ((n : ℝ)⁻¹) ^ 2 := by positivity
        linarith
      · simp only [F, mem_singleton_iff.1 h2]
        have := hlog hn0
        nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C / Real.log n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C)
  exact le_antisymm (ge_of_tendsto hlim key) bot_le

/-- If `v² > 4`, then a point `x > 0` fails to survive to some finite time. -/
theorem measure_forall_survives_eq_zero (hv : 4 < v ^ 2) (hx : 0 < x) :
    wienerMeasure {B | ∀ t, Survives (besselDriving v B) t x} = 0 := by
  let p : ℝ := 1 - 4 / v ^ 2
  have hv0 : 0 < v ^ 2 := by linarith
  have hvne : v ≠ 0 := by
    rintro rfl
    norm_num at hv
  have hp : 0 < p := sub_pos.2 ((div_lt_one hv0).2 hv)
  -- the bound at the exit from `[r, R]`, as `r → 0`
  have key {R : ℝ} (hR : x < R) {t : ℝ≥0} (ht : 0 < t) :
      wienerMeasure {B | Survives (besselDriving v B) t x} ≤
        ENNReal.ofReal (x ^ p / R ^ p) + ENNReal.ofReal (R ^ 2 / (4 + v ^ 2) / t) := by
    have hR0 : 0 < R := hx.trans hR
    refine measure_le_of_forall_eventually (P := fun n B ↦ ∀ u,
      IsLoewnerTrajectory (besselDriving v B) t x u → ∀ s ∈ Icc (0 : ℝ) t,
        (n : ℝ)⁻¹ < (u s).re - besselDriving v B s) ?_ ?_
    · rintro B ⟨u, hu⟩
      have hU := continuous_besselDriving v B
      have hx' : besselDriving v B 0 < x := by rwa [besselDriving_zero]
      obtain ⟨μ, hμ, hmin⟩ := hu.exists_pos_forall_le hU t.2
      filter_upwards [tendsto_inv_atTop_nhds_zero_nat.eventually_lt_const hμ] with n hn w hw s hs
      have h1 := hmin s hs
      rw [hu.norm_sub_eq hU hs, abs_of_pos (sub_pos.2 (hu.lt_re hU hx' hs)), hu.eqOn hw hU hs] at h1
      exact hn.trans_le h1
    · filter_upwards [eventually_gt_atTop 0,
        tendsto_natCast_atTop_atTop.eventually_ge_atTop x⁻¹] with n hn1 hnx'
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hKΩ : Icc (n : ℝ)⁻¹ R ⊆ Ioi 0 := fun y hy ↦ (inv_pos.2 hn0).trans_le hy.1
      have hxK : x ∈ Icc (n : ℝ)⁻¹ R := ⟨inv_le_of_inv_le₀ hx hnx', hR.le⟩
      obtain ⟨σ, Z, hσ, hZm, hZ, hF⟩ :=
        exists_exit isOpen_Ioi isCompact_Icc hKΩ contDiffOn_two_div v hxK t
      have hZK (B) : Z B (σ B) ∈ Icc (n : ℝ)⁻¹ R := (hZ B).2.2.1 _ ⟨(σ B).2, le_rfl⟩
      -- the mean of `X ^ p` does not increase
      have h1 : ∫ B, Z B (σ B) ^ p ∂wienerMeasure ≤ x ^ p := by
        refine (hF (fun y ↦ y ^ p) 0 (fun y hy ↦ (Real.contDiffAt_rpow_const_of_ne
          (ne_of_gt hy)).contDiffWithinAt) fun y hy ↦ ?_).trans (by simp)
        have hy0 : 0 < y := hKΩ hy
        have h1 : ∀ᶠ w in 𝓝 y, HasDerivAt (fun y : ℝ ↦ y ^ p) (p * w ^ (p - 1)) w := by
          filter_upwards [Ioi_mem_nhds hy0] with w hw
          exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hw))
        have h2 : HasDerivAt (fun w : ℝ ↦ p * w ^ (p - 1)) (p * ((p - 1) * y ^ (p - 1 - 1))) y :=
          (Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).const_mul p
        rw [noiseGenerator_real h1 h2, Real.rpow_sub_one hy0.ne' (p - 1)]
        have h5 : v ^ 2 * (p - 1) = -4 := by
          simp only [p]
          field_simp
          ring
        generalize y ^ (p - 1) = q
        have h6 : 2 / y * (p * q) + v ^ 2 / 2 * (p * ((p - 1) * (q / y))) =
            p * q / y * (2 + v ^ 2 * (p - 1) / 2) := by ring
        rw [h6, h5]
        apply le_of_eq
        ring
      -- the mean of the exit time
      have h2 : ∫ B, (σ B : ℝ) ∂wienerMeasure ≤ R ^ 2 / (4 + v ^ 2) := by
        have h2 := hF (fun y ↦ -y ^ 2) (-(4 + v ^ 2)) (contDiffOn_id.pow 2).neg fun y hy ↦ by
          have hy0 : 0 < y := hKΩ hy
          have h1 : ∀ᶠ w in 𝓝 y, HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-(2 * w)) w :=
            Eventually.of_forall fun w ↦ by simpa using (hasDerivAt_pow 2 w).fun_neg
          have h2 : HasDerivAt (fun w : ℝ ↦ -(2 * w)) (-2) y := by
            simpa using ((hasDerivAt_id' y).const_mul 2).fun_neg
          rw [noiseGenerator_real h1 h2]
          apply le_of_eq
          field_simp
          ring
        have h3 : ∫ B, -(R ^ 2) ∂wienerMeasure ≤ ∫ B, -(Z B (σ B)) ^ 2 ∂wienerMeasure := by
          refine integral_mono (integrable_const _) ?_ fun B ↦
            neg_le_neg (pow_le_pow_left₀ (hKΩ (hZK B)).le (hZK B).2 2)
          refine Integrable.of_bound (hZm.pow_const 2).neg.aestronglyMeasurable (R ^ 2)
            (Eventually.of_forall fun B ↦ ?_)
          rw [norm_neg, norm_pow, Real.norm_eq_abs, abs_of_pos (hKΩ (hZK B))]
          exact pow_le_pow_left₀ (hKΩ (hZK B)).le (hZK B).2 2
        rw [integral_const, probReal_univ, one_smul] at h3
        rw [le_div_iff₀' (by positivity)]
        nlinarith [sq_nonneg x]
      have h3 : {B | B ∈ {B | Survives (besselDriving v B) t x} ∧ ∀ u,
          IsLoewnerTrajectory (besselDriving v B) t x u → ∀ s ∈ Icc (0 : ℝ) t,
            (n : ℝ)⁻¹ < (u s).re - besselDriving v B s} ⊆
          {B | R ^ p ≤ Z B (σ B) ^ p} ∪ {B | (t : ℝ) ≤ σ B} := by
        rintro B ⟨⟨u, hu⟩, hB⟩
        rcases (hZ B).2.2.2 with h | h
        · exact Or.inr (by rw [mem_ofPred, h])
        · rw [frontier_Icc (hxK.1.trans hxK.2)] at h
          have h4 := (hZ B).2.1.eq_of_isLoewnerTrajectory
            (fun s hs ↦ ne_of_gt (hKΩ ((hZ B).2.2.1 s hs))) hu ⟨(σ B).2, le_rfl⟩ (hZ B).1
          have h5 := hB u hu (σ B) ⟨(σ B).2, (hZ B).1⟩
          rcases h with h | h
          · exact absurd (h4.symm.trans h) h5.ne'
          · exact Or.inl (by rw [mem_ofPred, mem_singleton_iff.1 h])
      refine (measure_mono h3).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
      · exact measure_le_div_of_forall_le (hZm.pow_const p)
          (fun B ↦ Real.rpow_nonneg (hKΩ (hZK B)).le p)
          (fun B ↦ Real.rpow_le_rpow (hKΩ (hZK B)).le (hZK B).2 hp.le) h1 (by positivity)
          fun B hB ↦ hB
      · exact measure_le_div_of_forall_le (φ := fun B ↦ (σ B : ℝ)) hσ.coe_nnreal_real
          (fun B ↦ (σ B).2) (fun B ↦ NNReal.coe_le_coe.2 (hZ B).1) h2 (by exact_mod_cast ht)
          fun B hB ↦ hB
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (x ^ p / (n : ℝ) ^ p) +
      ENNReal.ofReal ((n : ℝ) ^ 2 / (4 + v ^ 2) / ((n : ℝ≥0) ^ 3 : ℝ≥0))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ x ^ p / (n : ℝ) ^ p) atTop (𝓝 0) :=
      ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).const_div_atTop _
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / (4 + v ^ 2) / ((n : ℝ≥0) ^ 3 : ℝ≥0)) atTop
        (𝓝 0) := by
      refine (tendsto_const_div_atTop_nhds_zero_nat (4 + v ^ 2)⁻¹).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      push_cast
      field_simp
    simpa using (ENNReal.tendsto_ofReal h1).add (ENNReal.tendsto_ofReal h2)
  refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop x] with n hn
  have hn0 : (0 : ℝ) < n := hx.trans hn
  refine (measure_mono fun B hB ↦ ?_).trans (key hn (t := (n : ℝ≥0) ^ 3)
    (pow_pos (by exact_mod_cast hn0) 3))
  exact hB _

/-- If `v² ≤ 4`, then almost surely every point `x > 0` survives for all times. -/
theorem ae_forall_survives (hv : v ^ 2 ≤ 4) :
    ∀ᵐ B ∂wienerMeasure, ∀ x : ℝ, 0 < x → ∀ t : ℝ, Survives (besselDriving v B) t x := by
  have h1 : ∀ᵐ B ∂wienerMeasure, ∀ q : ℚ, 0 < q → ∀ n : ℕ,
      Survives (besselDriving v B) (n : ℝ≥0) (q : ℝ) := by
    refine ae_all_iff.2 fun q ↦ ae_all_iff.2 fun hq ↦ ae_all_iff.2 fun n ↦ ?_
    exact measure_not_survives_eq_zero hv (by exact_mod_cast hq) n
  filter_upwards [h1] with B hB x hx t
  obtain ⟨q, hq0, hqx⟩ := exists_rat_btwn hx
  obtain ⟨n, hn⟩ := exists_nat_ge t
  refine Survives.mono ?_ hn
  exact (hB q (by exact_mod_cast hq0) n).of_lt (continuous_besselDriving v B) n.cast_nonneg
    (by rwa [besselDriving_zero]) hqx

/-- If `v² > 4`, then almost surely every point `x > 0` fails to survive to some finite time. -/
theorem ae_forall_exists_not_survives (hv : 4 < v ^ 2) :
    ∀ᵐ B ∂wienerMeasure, ∀ x : ℝ, 0 < x → ∃ t : ℝ, 0 ≤ t ∧ ¬ Survives (besselDriving v B) t x := by
  have h1 : ∀ᵐ B ∂wienerMeasure, ∀ q : ℚ, 0 < q →
      ¬ ∀ t, Survives (besselDriving v B) t (q : ℝ) := by
    refine ae_all_iff.2 fun q ↦ ae_all_iff.2 fun hq ↦ ?_
    have h2 := measure_forall_survives_eq_zero hv (x := q) (by exact_mod_cast hq)
    simpa [ae_iff] using h2
  filter_upwards [h1] with B hB x hx
  obtain ⟨q, hqx⟩ := exists_rat_gt x
  have hq0 := hx.trans hqx
  obtain ⟨t, ht⟩ := not_forall.1 (hB q (by exact_mod_cast hq0))
  refine ⟨max t 0, le_max_right _ _, fun h ↦ ht ?_⟩
  exact (h.of_lt (continuous_besselDriving v B) (le_max_right _ _)
    (by rwa [besselDriving_zero]) hqx).mono (le_max_left _ _)

end TruthMines.Core.Probability.StatMech
