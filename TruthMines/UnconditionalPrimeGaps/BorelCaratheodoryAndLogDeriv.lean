import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Convex.Contractible

/-!
# Borel–Carathéodory Theorem and Landau's Logarithmic Derivative Lemma

Provides the complex-analytic backbone for the de la Vallée Poussin and Landau–Page
zero-free regions without Hadamard products or meromorphic order-of-vanishing API:
1. `borel_caratheodory_norm` & `borel_caratheodory_deriv`: explicit Schwarz-lemma bounds
   on `‖f z‖` and `‖deriv f z‖` from `f s₀ = 0` and `Re(f z) ≤ A` on `ball s₀ R`.
2. `exists_differentiableOn_log_on_ball`: holomorphic logarithm on a zero-free ball
   via `Complex.exists_continuousOn_eqOn_exp_comp`.
3. `landau_logDeriv_bound_zero_free`: `‖deriv G z / G z‖ ≤ 16 * Real.log M * R / (R - r) ^ 2`
   on a zero-free ball.
4. `landau_logDeriv_bound_with_zeros`: elementary `dslope` peeling on `closedBall s₀ (R / 3)`
   (halving `M` at each zero via Maximum Modulus Principle) yields a finite list `zeros`
   of zeros in `closedBall s₀ (R / 3)` such that for every `z ∈ closedBall s₀ (R / 6)`
   with `F z ≠ 0`,
   `‖deriv F z / F z - (zeros.map (fun ρ => (z - ρ)⁻¹)).sum‖ ≤ 192 * Real.log M / R`,
   and every zero `ρ ∈ closedBall s₀ (R / 3)` of `F` lies in `zeros`.
-/

set_option autoImplicit false

open Complex Metric Filter Topology

namespace TruthMines.UnconditionalPrimeGaps

/-! ### 1. Borel–Carathéodory Theorem -/

private lemma norm_sq_sub_norm_sq_of_re_lt {A : ℝ} (hA : 0 < A) {w : ℂ} (hw : w.re < A) :
    ‖w‖ < ‖(2 * A : ℂ) - w‖ := by
  have hsq : ‖w‖ ^ 2 < ‖(2 * A : ℂ) - w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, sub_im, mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, mul_im,
      mul_zero, sub_zero, add_zero, zero_mul, zero_sub]
    nlinarith
  nlinarith [norm_nonneg w, norm_nonneg ((2 * A : ℂ) - w)]

/-- Borel–Carathéodory norm bound: if `f` is holomorphic on `ball s₀ R`, `f s₀ = 0`,
and `(f z).re ≤ A` on `ball s₀ R` (`0 ≤ A`), then for every `z ∈ ball s₀ R`,
`‖f z‖ ≤ 2 * A * ‖z - s₀‖ / (R - ‖z - s₀‖)`. -/
theorem borel_caratheodory_norm {f : ℂ → ℂ} {s₀ : ℂ} {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (hf : DifferentiableOn ℂ f (ball s₀ R)) (hf0 : f s₀ = 0)
    (hre : ∀ z ∈ ball s₀ R, (f z).re ≤ A) {z : ℂ} (hz : z ∈ ball s₀ R) :
    ‖f z‖ ≤ 2 * A * ‖z - s₀‖ / (R - ‖z - s₀‖) := by
  have hdist_lt : ‖z - s₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hden_pos : 0 < R - ‖z - s₀‖ := sub_pos.mpr hdist_lt
  suffices hstrict : ∀ A' : ℝ, A < A' → ‖f z‖ ≤ 2 * A' * ‖z - s₀‖ / (R - ‖z - s₀‖) by
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (‖f z‖ - 2 * A * ‖z - s₀‖ / (R - ‖z - s₀‖)) * (R - ‖z - s₀‖) / (4 * R)
    have hε : 0 < ε := by
      have h1 : 0 < ‖f z‖ - 2 * A * ‖z - s₀‖ / (R - ‖z - s₀‖) := sub_pos.mpr hlt
      positivity
    have hbound := hstrict (A + ε) (by linarith)
    have hdiff : 2 * (A + ε) * ‖z - s₀‖ / (R - ‖z - s₀‖) -
        2 * A * ‖z - s₀‖ / (R - ‖z - s₀‖) = 2 * ε * ‖z - s₀‖ / (R - ‖z - s₀‖) := by ring
    have hstep : 2 * ε * ‖z - s₀‖ / (R - ‖z - s₀‖) ≤
        (‖f z‖ - 2 * A * ‖z - s₀‖ / (R - ‖z - s₀‖)) / 2 := by
      have h1 : 2 * ε * ‖z - s₀‖ / (R - ‖z - s₀‖) =
          (‖f z‖ - 2 * A * ‖z - s₀‖ / (R - ‖z - s₀‖)) * (‖z - s₀‖ / (2 * R)) := by
        dsimp [ε]; field_simp [hden_pos.ne', hR.ne']; ring
      rw [h1]
      have hfrac : ‖z - s₀‖ / (2 * R) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        linarith
      nlinarith [sub_pos.mpr hlt]
    linarith
  intro A' hA'
  have hA'_pos : 0 < A' := lt_of_le_of_lt hA hA'
  let g : ℂ → ℂ := fun w => f w / ((2 * A' : ℂ) - f w)
  have hden_ne : ∀ w ∈ ball s₀ R, (2 * A' : ℂ) - f w ≠ 0 := by
    intro w hw h0
    have h1 := congrArg Complex.re h0
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, mul_zero, sub_zero,
      zero_re] at h1
    linarith [hre w hw]
  have hg_diff : DifferentiableOn ℂ g (ball s₀ R) :=
    hf.div ((differentiableOn_const _).sub hf) hden_ne
  have hg0 : g s₀ = 0 := by simp [g, hf0]
  have hg_maps : Set.MapsTo g (ball s₀ R) (closedBall (g s₀) 1) := by
    intro w hw
    rw [hg0, Metric.mem_closedBall, dist_zero_right]
    dsimp [g]
    refine le_of_lt ?_
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hden_ne w hw))]
    exact norm_sq_sub_norm_sq_of_re_lt hA'_pos (lt_of_le_of_lt (hre w hw) hA')
  have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg_diff hg_maps hz
  rw [hg0, dist_zero_right, dist_eq_norm] at hschwarz
  have hgz_le : ‖g z‖ ≤ ‖z - s₀‖ / R := by
    linarith [show 1 / R * ‖z - s₀‖ = ‖z - s₀‖ / R by ring]
  have hgz_lt1 : ‖g z‖ < 1 := lt_of_le_of_lt hgz_le ((div_lt_one hR).mpr hdist_lt)
  have h1pg_ne : (1 : ℂ) + g z ≠ 0 := by
    intro h0
    have : ‖g z‖ = 1 := by
      have : g z = -1 := eq_neg_of_add_eq_zero_right h0
      simp [this]
    linarith
  have hfz_eq : f z = (2 * A' : ℂ) * g z / (1 + g z) := by
    have hd : (2 * A' : ℂ) - f z ≠ 0 := hden_ne z hz
    have hA'c : (A' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA'_pos.ne'
    dsimp [g] at h1pg_ne ⊢
    field_simp [hd, h1pg_ne, hA'c]; ring
  have h1pg_ge : 1 - ‖g z‖ ≤ ‖(1 : ℂ) + g z‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-g z)
    simpa [sub_neg_eq_add, norm_neg] using h1
  have h1pg_pos : 0 < 1 - ‖g z‖ := sub_pos.mpr hgz_lt1
  have hnorm_2A : ‖(2 * A' : ℂ)‖ = 2 * A' := by
    have : (2 * A' : ℂ) = ((2 * A' : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖f z‖ = ‖(2 * A' : ℂ) * g z / (1 + g z)‖ := by rw [hfz_eq]
    _ = 2 * A' * ‖g z‖ / ‖(1 : ℂ) + g z‖ := by rw [norm_div, norm_mul, hnorm_2A]
    _ ≤ 2 * A' * ‖g z‖ / (1 - ‖g z‖) :=
        div_le_div_of_nonneg_left (by positivity) h1pg_pos h1pg_ge
    _ ≤ 2 * A' * (‖z - s₀‖ / R) / (1 - ‖z - s₀‖ / R) := by
        have hnum : 2 * A' * ‖g z‖ ≤ 2 * A' * (‖z - s₀‖ / R) :=
          mul_le_mul_of_nonneg_left hgz_le (by positivity)
        have hden : 1 - ‖z - s₀‖ / R ≤ 1 - ‖g z‖ := by linarith
        have hden_p : 0 < 1 - ‖z - s₀‖ / R := sub_pos.mpr ((div_lt_one hR).mpr hdist_lt)
        exact (div_le_div_of_nonneg_right hnum h1pg_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hden_p hden)
    _ = 2 * A' * ‖z - s₀‖ / (R - ‖z - s₀‖) := by
        field_simp [hR.ne', hden_pos.ne']

/-- Borel–Carathéodory derivative bound: under the same hypotheses as `borel_caratheodory_norm`,
for every `z ∈ closedBall s₀ r` with `0 ≤ r < R`,
`‖deriv f z‖ ≤ 16 * A * R / (R - r) ^ 2`. -/
theorem borel_caratheodory_deriv {f : ℂ → ℂ} {s₀ : ℂ} {R r A : ℝ}
    (hR : 0 < R) (_hr0 : 0 ≤ r) (hrR : r < R) (hA : 0 ≤ A)
    (hf : DifferentiableOn ℂ f (ball s₀ R)) (hf0 : f s₀ = 0)
    (hre : ∀ z ∈ ball s₀ R, (f z).re ≤ A) {z : ℂ} (hz : z ∈ closedBall s₀ r) :
    ‖deriv f z‖ ≤ 16 * A * R / (R - r) ^ 2 := by
  let δ : ℝ := (R - r) / 2
  have hRr_pos : 0 < R - r := sub_pos.mpr hrR
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsub : ball z δ ⊆ ball s₀ R := by
    intro w hw
    rw [Metric.mem_ball] at hw ⊢
    rw [Metric.mem_closedBall] at hz
    calc dist w s₀ ≤ dist w z + dist z s₀ := dist_triangle w z s₀
      _ < δ + r := add_lt_add_of_lt_of_le hw hz
      _ < R := by dsimp [δ]; linarith
  have hbound : ∀ w ∈ ball z δ, ‖f w‖ ≤ 4 * A * R / (R - r) := by
    intro w hw
    have hw_ball : w ∈ ball s₀ R := hsub hw
    have hdw : ‖w - s₀‖ ≤ (R + r) / 2 := by
      rw [← dist_eq_norm]
      rw [Metric.mem_ball] at hw
      rw [Metric.mem_closedBall] at hz
      have := dist_triangle w z s₀
      dsimp [δ] at hw
      linarith
    have hden_ge : (R - r) / 2 ≤ R - ‖w - s₀‖ := by linarith
    have h1 := borel_caratheodory_norm hR hA hf hf0 hre hw_ball
    have hnum_le : 2 * A * ‖w - s₀‖ ≤ 2 * A * R := by
      have hwR : ‖w - s₀‖ ≤ R := by linarith
      exact mul_le_mul_of_nonneg_left hwR (by positivity)
    calc ‖f w‖ ≤ 2 * A * ‖w - s₀‖ / (R - ‖w - s₀‖) := h1
      _ ≤ 2 * A * R / ((R - r) / 2) :=
          div_le_div₀ (by positivity) hnum_le (by linarith) hden_ge
      _ = 4 * A * R / (R - r) := by field_simp [hRr_pos.ne']; ring
  have hfz_le : ‖f z‖ ≤ 4 * A * R / (R - r) := hbound z (Metric.mem_ball_self hδ)
  have hmaps : Set.MapsTo f (ball z δ) (closedBall (f z) (8 * A * R / (R - r))) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖f w - f z‖ ≤ ‖f w‖ + ‖f z‖ := norm_sub_le (f w) (f z)
      _ ≤ 4 * A * R / (R - r) + 4 * A * R / (R - r) := add_le_add (hbound w hw) hfz_le
      _ = 8 * A * R / (R - r) := by ring
  have hderiv_le := Complex.norm_deriv_le_div_of_mapsTo_ball (hf.mono hsub) hmaps hδ
  have heq : (8 * A * R / (R - r)) / δ = 16 * A * R / (R - r) ^ 2 := by
    dsimp [δ]; field_simp [hRr_pos.ne']; ring
  rwa [heq] at hderiv_le

/-! ### 2. Holomorphic logarithm on a zero-free ball -/

/-- If `G` is holomorphic and nowhere vanishing on `ball s₀ R` (`R > 0`), then there exists a
holomorphic function `f` on `ball s₀ R` with `f s₀ = 0`, `exp (f z) = G z / G s₀`, and
`deriv f z = deriv G z / G z` for all `z ∈ ball s₀ R`. -/
theorem exists_differentiableOn_log_on_ball {G : ℂ → ℂ} {s₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hG : DifferentiableOn ℂ G (ball s₀ R)) (hne : ∀ z ∈ ball s₀ R, G z ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball s₀ R) ∧ f s₀ = 0 ∧
      (∀ z ∈ ball s₀ R, Complex.exp (f z) = G z / G s₀) ∧
      (∀ z ∈ ball s₀ R, deriv f z = deriv G z / G z) := by
  have hGs₀ : G s₀ ≠ 0 := hne s₀ (Metric.mem_ball_self hR)
  have hsc : IsSimplyConnected (ball s₀ R) := by
    have : ContractibleSpace (ball s₀ R) :=
      (convex_ball s₀ R).contractibleSpace (Metric.nonempty_ball.mpr hR)
    exact SimplyConnectedSpace.ofContractible (ball s₀ R)
  let g : ℂ → ℂ := fun z => G z / G s₀
  have hg_diff : DifferentiableOn ℂ g (ball s₀ R) := hG.div_const (G s₀)
  have hg_ne0 : (0 : ℂ) ∉ g '' ball s₀ R := by
    rintro ⟨z, hz, h0⟩
    exact hne z hz ((div_eq_zero_iff.mp h0).resolve_right hGs₀)
  rcases Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball hg_diff.continuousOn hg_ne0 with
    ⟨f₀, hf₀_cont, hf₀_exp⟩
  let f : ℂ → ℂ := fun z => f₀ z - f₀ s₀
  have hf_cont : ContinuousOn f (ball s₀ R) := hf₀_cont.sub continuousOn_const
  have hf_exp : ∀ z ∈ ball s₀ R, Complex.exp (f z) = G z / G s₀ := by
    intro z hz
    dsimp [f]
    rw [Complex.exp_sub]
    have h1 : Complex.exp (f₀ z) = G z / G s₀ := hf₀_exp hz
    have h0 : Complex.exp (f₀ s₀) = 1 := by
      have := hf₀_exp (Metric.mem_ball_self hR)
      simpa [g, div_self hGs₀] using this
    rw [h1, h0, div_one]
  have hf_deriv : ∀ z ∈ ball s₀ R, HasDerivAt f (deriv G z / G z) z := by
    intro z hz
    have hG_at : HasDerivAt G (deriv G z) z :=
      (hG.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hg_at : HasDerivAt g (deriv G z / G s₀) z := hG_at.div_const (G s₀)
    have hf_cont_at : ContinuousAt f z := hf_cont.continuousAt (isOpen_ball.mem_nhds hz)
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope_g : Tendsto (fun t : ℂ => t⁻¹ • (g (z + t) - g z)) (𝓝[≠] 0) (𝓝 (deriv G z / G s₀)) :=
      hasDerivAt_iff_tendsto_slope_zero.mp hg_at
    have hexp_d : HasDerivAt Complex.exp (Complex.exp (f z)) (f z) := Complex.hasDerivAt_exp (f z)
    let Q : ℂ → ℂ := fun w => if w = f z then Complex.exp (f z) else (Complex.exp w - Complex.exp (f z)) / (w - f z)
    have hQ_tend : Tendsto Q (𝓝 (f z)) (𝓝 (Complex.exp (f z))) := by
      rw [Metric.tendsto_nhds_nhds]
      have hslope_e := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hexp_d)
      intro ε hε
      rcases hslope_e ε hε with ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, fun w hw => ?_⟩
      by_cases hwf : w = f z
      · subst hwf; simp [Q, hε]
      · have h1 := hball (Set.mem_compl_singleton_iff.mpr hwf) hw
        simpa [Q, hwf, slope_def_field] using h1
    have hadd_cont : ContinuousAt (fun t : ℂ => z + t) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hft_cont : ContinuousAt (fun t : ℂ => f (z + t)) 0 := by
      have h1 : ContinuousAt f ((fun t : ℂ => z + t) 0) := by simpa using hf_cont_at
      exact ContinuousAt.comp h1 hadd_cont
    have hft_tend : Tendsto (fun t : ℂ => f (z + t)) (𝓝[≠] 0) (𝓝 (f z)) := by
      have h2 : Tendsto (fun t : ℂ => f (z + t)) (𝓝 0) (𝓝 (f (z + 0))) := hft_cont.tendsto
      rw [add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hQ_comp : Tendsto (fun t : ℂ => Q (f (z + t))) (𝓝[≠] 0) (𝓝 (Complex.exp (f z))) :=
      hQ_tend.comp hft_tend
    have hev_mem : ∀ᶠ t : ℂ in 𝓝[≠] 0, z + t ∈ ball s₀ R :=
      eventually_nhdsWithin_of_eventually_nhds
        (hadd_cont.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hz))
    have hev_Qne : ∀ᶠ t : ℂ in 𝓝[≠] 0, Q (f (z + t)) ≠ 0 :=
      hQ_comp.eventually_ne (Complex.exp_ne_zero (f z))
    have hev_eq : ∀ᶠ t : ℂ in 𝓝[≠] 0,
        t⁻¹ • (f (z + t) - f z) = (t⁻¹ • (g (z + t) - g z)) / Q (f (z + t)) := by
      filter_upwards [hev_mem, hev_Qne] with t ht hQne
      have he1 : g (z + t) = Complex.exp (f (z + t)) := (hf_exp (z + t) ht).symm
      have he0 : g z = Complex.exp (f z) := (hf_exp z hz).symm
      rw [he1, he0, smul_eq_mul, smul_eq_mul]
      by_cases hft : f (z + t) = f z
      · simp [hft]
      · dsimp [Q]
        simp only [hft, ↓reduceIte]
        have hsub : f (z + t) - f z ≠ 0 := sub_ne_zero.mpr hft
        have hQne' : (Complex.exp (f (z + t)) - Complex.exp (f z)) / (f (z + t) - f z) ≠ 0 := by
          simpa [Q, hft] using hQne
        have he_ne : Complex.exp (f (z + t)) - Complex.exp (f z) ≠ 0 := fun h0 => hQne' (by simp [h0])
        by_cases ht0 : t = 0
        · subst ht0; simp
        · field_simp [hsub, he_ne, ht0]
    have hdiv_tend := hslope_g.div hQ_comp (Complex.exp_ne_zero (f z))
    have hval : (deriv G z / G s₀) / Complex.exp (f z) = deriv G z / G z := by
      rw [hf_exp z hz]
      have hGz : G z ≠ 0 := hne z hz
      field_simp [hGs₀, hGz]
    rw [hval] at hdiv_tend
    exact hdiv_tend.congr' (hev_eq.mono fun _ h => h.symm)
  refine ⟨f, fun z hz => (hf_deriv z hz).differentiableAt.differentiableWithinAt,
    by simp [f], hf_exp, fun z hz => (hf_deriv z hz).deriv⟩

/-! ### 3. Landau's logarithmic derivative bound (zero-free & with zeros via `dslope`) -/

/-- Zero-free Landau logarithmic derivative bound on `closedBall s₀ r` (`0 ≤ r < R`). -/
theorem landau_logDeriv_bound_zero_free {G : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) (hM : 1 ≤ M)
    (hG : DifferentiableOn ℂ G (ball s₀ R)) (hne : ∀ z ∈ ball s₀ R, G z ≠ 0)
    (hbound : ∀ z ∈ ball s₀ R, ‖G z / G s₀‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall s₀ r) :
    ‖deriv G z / G z‖ ≤ 16 * Real.log M * R / (R - r) ^ 2 := by
  rcases exists_differentiableOn_log_on_ball hR hG hne with ⟨f, hf_diff, hf0, hf_exp, hf_deriv⟩
  have hre : ∀ w ∈ ball s₀ R, (f w).re ≤ Real.log M := by
    intro w hw
    have hexp : Real.exp (f w).re = ‖G w / G s₀‖ := by
      rw [← Complex.norm_exp, hf_exp w hw]
    have hpos : 0 < ‖G w / G s₀‖ := by
      rw [← hexp]; exact Real.exp_pos _
    rw [← Real.log_exp (f w).re, hexp]
    exact Real.log_le_log hpos (hbound w hw)
  have hz_ball : z ∈ ball s₀ R := Metric.closedBall_subset_ball hrR hz
  rw [← hf_deriv z hz_ball]
  exact borel_caratheodory_deriv hR hr0 hrR (Real.log_nonneg hM) hf_diff hf0 hre hz

private lemma dslope_peeling_step {F : ℂ → ℂ} {s₀ ρ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F (closedBall s₀ R))
    (hFs₀ : F s₀ ≠ 0) (hbound : ∀ z ∈ closedBall s₀ R, ‖F z / F s₀‖ ≤ M)
    (hρ_mem : ρ ∈ closedBall s₀ (R / 3)) (hρ_zero : F ρ = 0) :
    DifferentiableOn ℂ (fun z => dslope F ρ z * (s₀ - ρ)) (closedBall s₀ R) ∧
    (fun z => dslope F ρ z * (s₀ - ρ)) s₀ = F s₀ ∧
    (∀ z ∈ closedBall s₀ R,
      ‖(fun w => dslope F ρ w * (s₀ - ρ)) z / (fun w => dslope F ρ w * (s₀ - ρ)) s₀‖ ≤ M / 2) ∧
    (∀ z ∈ ball s₀ R, F z ≠ 0 →
      (fun w => dslope F ρ w * (s₀ - ρ)) z ≠ 0 ∧
      deriv F z / F z =
        deriv (fun w => dslope F ρ w * (s₀ - ρ)) z / (fun w => dslope F ρ w * (s₀ - ρ)) z +
          (z - ρ)⁻¹) := by
  let F₁ : ℂ → ℂ := fun z => dslope F ρ z * (s₀ - ρ)
  have hρ_ne : s₀ ≠ ρ := fun h => by subst h; exact hFs₀ hρ_zero
  have hs₀ρ_ne : s₀ - ρ ≠ 0 := sub_ne_zero.mpr hρ_ne
  have hρ_ball : ρ ∈ ball s₀ R := Metric.closedBall_subset_ball (by linarith) hρ_mem
  have hF₁_diff : DifferentiableOn ℂ F₁ (closedBall s₀ R) := by
    have hd : DifferentiableOn ℂ (dslope F ρ) (closedBall s₀ R) :=
      (Complex.differentiableOn_dslope (Metric.closedBall_mem_nhds_of_mem hρ_ball)).mpr hF
    exact hd.mul (differentiableOn_const _)
  have hF₁_s₀ : F₁ s₀ = F s₀ := by
    dsimp [F₁]
    rw [dslope_of_ne _ hρ_ne, slope_def_field, hρ_zero, sub_zero]
    field_simp [hs₀ρ_ne]
  have hF₁_bound : ∀ z ∈ closedBall s₀ R, ‖F₁ z / F₁ s₀‖ ≤ M / 2 := by
    have hcl : closure (ball s₀ R) = closedBall s₀ R := closure_ball s₀ hR.ne'
    have hdiff_cl : DiffContOnCl ℂ (fun z => F₁ z / F₁ s₀) (ball s₀ R) := by
      have h1 : DifferentiableOn ℂ (fun z => F₁ z / F₁ s₀) (closedBall s₀ R) :=
        hF₁_diff.div_const (F₁ s₀)
      exact ⟨h1.mono Metric.ball_subset_closedBall, by rw [hcl]; exact h1.continuousOn⟩
    intro z hz
    have hz_cl : z ∈ closure (ball s₀ R) := by rwa [hcl]
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff_cl ?_ hz_cl
    intro w hw
    have hw_sph : w ∈ sphere s₀ R := Metric.frontier_ball_subset_sphere hw
    have hw_dist : ‖w - s₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hw_sph
    have hρ_dist : ‖ρ - s₀‖ ≤ R / 3 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
    have hwρ_ge : 2 * R / 3 ≤ ‖w - ρ‖ := by
      have htri2 := norm_sub_norm_le (w - s₀) (ρ - s₀)
      have heq : (w - s₀) - (ρ - s₀) = w - ρ := by ring
      rw [heq, hw_dist] at htri2
      linarith
    have hwρ_ne : w ≠ ρ := by
      intro h; subst h; rw [sub_self, norm_zero] at hwρ_ge; linarith
    have hw_cl : w ∈ closedBall s₀ R := Metric.sphere_subset_closedBall hw_sph
    have hF₁_w : F₁ w = F w * (s₀ - ρ) / (w - ρ) := by
      dsimp [F₁]
      rw [dslope_of_ne _ hwρ_ne, slope_def_field, hρ_zero, sub_zero]
      ring
    rw [hF₁_s₀, hF₁_w]
    have hrew : F w * (s₀ - ρ) / (w - ρ) / F s₀ = (F w / F s₀) * ((s₀ - ρ) / (w - ρ)) := by ring
    rw [hrew, norm_mul]
    have hfrac : ‖(s₀ - ρ) / (w - ρ)‖ ≤ 1 / 2 := by
      rw [norm_div]
      have hsρ : ‖s₀ - ρ‖ ≤ R / 3 := by rwa [norm_sub_rev]
      rw [div_le_div_iff₀ (by linarith : 0 < ‖w - ρ‖) zero_lt_two]
      linarith
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hbound w hw_cl)
    calc ‖F w / F s₀‖ * ‖(s₀ - ρ) / (w - ρ)‖
        ≤ M * (1 / 2) := mul_le_mul (hbound w hw_cl) hfrac (norm_nonneg _) hM_nn
      _ = M / 2 := by ring
  have hlogderiv : ∀ z ∈ ball s₀ R, F z ≠ 0 →
      F₁ z ≠ 0 ∧ deriv F z / F z = deriv F₁ z / F₁ z + (z - ρ)⁻¹ := by
    intro z hz hFz
    have hzρ : z ≠ ρ := fun h => by subst h; exact hFz hρ_zero
    have hzρ_sub : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
    have hF₁z_eq : F₁ z = F z * (s₀ - ρ) / (z - ρ) := by
      dsimp [F₁]; rw [dslope_of_ne _ hzρ, slope_def_field, hρ_zero, sub_zero]; ring
    have hF₁z_ne : F₁ z ≠ 0 := by
      rw [hF₁z_eq]; exact div_ne_zero (mul_ne_zero hFz hs₀ρ_ne) hzρ_sub
    refine ⟨hF₁z_ne, ?_⟩
    have hF_eq : ∀ w : ℂ, F w = F₁ w * (w - ρ) / (s₀ - ρ) := by
      intro w
      by_cases hwr : w = ρ
      · subst hwr; simp [hρ_zero]
      · dsimp [F₁]; rw [dslope_of_ne _ hwr, slope_def_field, hρ_zero, sub_zero]
        field_simp [sub_ne_zero.mpr hwr, hs₀ρ_ne]
    have hF₁_at : HasDerivAt F₁ (deriv F₁ z) z :=
      ((hF₁_diff.mono Metric.ball_subset_closedBall).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ => w - ρ) 1 z := (hasDerivAt_id z).sub_const ρ
    have hF_at : HasDerivAt F ((deriv F₁ z * (z - ρ) + F₁ z * 1) / (s₀ - ρ)) z := by
      have h1 := (hF₁_at.mul hlin).div_const (s₀ - ρ)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall hF_eq)
    rw [hF_at.deriv, hF_eq z]
    field_simp [hF₁z_ne, hzρ_sub, hs₀ρ_ne]
  exact ⟨hF₁_diff, hF₁_s₀, hF₁_bound, hlogderiv⟩

private lemma landau_peeling_aux (k : ℕ) :
    ∀ {F : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ},
      0 < R → 1 ≤ M → M < (2 : ℝ) ^ k →
      DifferentiableOn ℂ F (closedBall s₀ R) → F s₀ ≠ 0 →
      (∀ z ∈ closedBall s₀ R, ‖F z / F s₀‖ ≤ M) →
      ∃ zeros : List ℂ,
        (∀ ρ ∈ zeros, ρ ∈ closedBall s₀ (R / 3) ∧ F ρ = 0) ∧
        (∀ ρ ∈ closedBall s₀ (R / 3), F ρ = 0 → ρ ∈ zeros) ∧
        (∀ z ∈ closedBall s₀ (R / 6), F z ≠ 0 →
          ‖deriv F z / F z - (zeros.map fun ρ => (z - ρ)⁻¹).sum‖ ≤ 192 * Real.log M / R) := by
  induction k with
  | zero =>
      intro F s₀ R M _ hM hMlt
      norm_num at hMlt; linarith
  | succ k ih =>
      intro F s₀ R M hR hM hMlt hF hFs₀ hbound
      by_cases hex : ∃ ρ ∈ closedBall s₀ (R / 3), F ρ = 0
      · rcases hex with ⟨ρ, hρ_mem, hρ_zero⟩
        rcases dslope_peeling_step hR hF hFs₀ hbound hρ_mem hρ_zero with
          ⟨hF₁_diff, hF₁_s₀, hF₁_bound, hF₁_ld⟩
        have hF₁s₀_ne : (fun z => dslope F ρ z * (s₀ - ρ)) s₀ ≠ 0 := by
          rw [hF₁_s₀]; exact hFs₀
        have hM2_ge1 : 1 ≤ M / 2 := by
          have h1 := hF₁_bound s₀ (Metric.mem_closedBall_self hR.le)
          rw [div_self hF₁s₀_ne, norm_one] at h1
          exact h1
        have hM2_lt : M / 2 < (2 : ℝ) ^ k := by
          rw [pow_succ] at hMlt; linarith
        rcases ih hR hM2_ge1 hM2_lt hF₁_diff hF₁s₀_ne hF₁_bound with
          ⟨zeros', hzeros'_mem, hzeros'_all, hzeros'_ld⟩
        refine ⟨ρ :: zeros', ?_, ?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact ⟨hρ_mem, hρ_zero⟩
          · rcases hzeros'_mem r hr' with ⟨hr_ball, hr_z⟩
            refine ⟨hr_ball, ?_⟩
            by_cases hrr : r = ρ
            · subst hrr; exact hρ_zero
            · rw [dslope_of_ne _ hrr, slope_def_field, hρ_zero, sub_zero] at hr_z
              have hne1 : s₀ - ρ ≠ 0 := sub_ne_zero.mpr (fun h => by subst h; exact hFs₀ hρ_zero)
              have hne2 : r - ρ ≠ 0 := sub_ne_zero.mpr hrr
              have h1 := (mul_eq_zero.mp hr_z).resolve_right hne1
              exact (div_eq_zero_iff.mp h1).resolve_right hne2
        · intro r hr_ball hr_zero
          by_cases hrr : r = ρ
          · subst hrr; exact List.mem_cons_self
          · refine List.mem_cons_of_mem ρ (hzeros'_all r hr_ball ?_)
            show dslope F ρ r * (s₀ - ρ) = 0
            rw [dslope_of_ne _ hrr, slope_def_field, hr_zero, hρ_zero, sub_zero, zero_div, zero_mul]
        · intro z hz hFz
          have hz_ball : z ∈ ball s₀ R := Metric.closedBall_subset_ball (by linarith) hz
          rcases hF₁_ld z hz_ball hFz with ⟨hF₁z_ne, hld_eq⟩
          have hsub_eq : deriv F z / F z - ((ρ :: zeros').map fun r => (z - r)⁻¹).sum =
              deriv (fun w => dslope F ρ w * (s₀ - ρ)) z /
                (fun w => dslope F ρ w * (s₀ - ρ)) z - (zeros'.map fun r => (z - r)⁻¹).sum := by
            simp only [List.map_cons, List.sum_cons, hld_eq]
            ring
          rw [hsub_eq]
          have hlog_le : Real.log (M / 2) ≤ Real.log M :=
            Real.log_le_log (by linarith) (by linarith)
          exact (hzeros'_ld z hz hF₁z_ne).trans
            (div_le_div_of_nonneg_right (by linarith) hR.le)
      · push Not at hex
        refine ⟨[], by simp, fun r hr h0 => absurd h0 (hex r hr), ?_⟩
        intro z hz _
        simp only [List.map_nil, List.sum_nil, sub_zero]
        have hsub : ball s₀ (R / 3) ⊆ closedBall s₀ R :=
          Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
        have hne : ∀ w ∈ ball s₀ (R / 3), F w ≠ 0 :=
          fun w hw => hex w (Metric.ball_subset_closedBall hw)
        have h1 := landau_logDeriv_bound_zero_free (by linarith : 0 < R / 3)
          (by linarith : 0 ≤ R / 6) (by linarith : R / 6 < R / 3) hM
          (hF.mono hsub) hne (fun w hw => hbound w (hsub hw)) hz
        have hconst : 16 * Real.log M * (R / 3) / (R / 3 - R / 6) ^ 2 = 192 * Real.log M / R := by
          field_simp [hR.ne']; ring
        rwa [hconst] at h1

/-- **Landau's Logarithmic Derivative Lemma**: for any holomorphic `F` on `closedBall s₀ R`
(`R > 0`) with `F s₀ ≠ 0` and `‖F z / F s₀‖ ≤ M` (`1 ≤ M`) on `closedBall s₀ R`, there exists
a finite list `zeros` containing every zero of `F` in `closedBall s₀ (R / 3)` such that for
every `z ∈ closedBall s₀ (R / 6)` with `F z ≠ 0`,
`‖deriv F z / F z - (zeros.map fun ρ => (z - ρ)⁻¹).sum‖ ≤ 192 * Real.log M / R`. -/
theorem landau_logDeriv_bound_with_zeros {F : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M) (hF : DifferentiableOn ℂ F (closedBall s₀ R))
    (hFs₀ : F s₀ ≠ 0) (hbound : ∀ z ∈ closedBall s₀ R, ‖F z / F s₀‖ ≤ M) :
    ∃ zeros : List ℂ,
      (∀ ρ ∈ zeros, ρ ∈ closedBall s₀ (R / 3) ∧ F ρ = 0) ∧
      (∀ ρ ∈ closedBall s₀ (R / 3), F ρ = 0 → ρ ∈ zeros) ∧
      (∀ z ∈ closedBall s₀ (R / 6), F z ≠ 0 →
        ‖deriv F z / F z - (zeros.map fun ρ => (z - ρ)⁻¹).sum‖ ≤ 192 * Real.log M / R) := by
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have h2k : M < (2 : ℝ) ^ k := lt_of_lt_of_le hk (by
    have hnat : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self)
    exact_mod_cast hnat)
  exact landau_peeling_aux k hR hM h2k hF hFs₀ hbound

end TruthMines.UnconditionalPrimeGaps
