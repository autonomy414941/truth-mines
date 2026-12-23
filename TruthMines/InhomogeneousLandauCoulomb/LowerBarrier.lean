import TruthMines.InhomogeneousLandauCoulomb.Basic

/-!
# A lower barrier for the inhomogeneous Landau--Coulomb equation

`IsClassicalSolutionOn.lower_barrier`: a paraboloid barrier which only loses the time integral of
an upper bound for the potential `a[f]`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

/-- **Lower barrier.** A classical solution which is at least `ε` on `B_r(x₀) × B_R(0)` at time
`t₀` stays above a paraboloid which only loses the time integral of an upper bound `Λ` for the
potential `a[f]`. No bound on `f` itself, on the density or on the energy is used. -/
theorem IsClassicalSolutionOn.lower_barrier {I : Set ℝ} {f : ℝ → V → V → ℝ}
    (hf : IsClassicalSolutionOn I f) {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁) (hsub : Icc t₀ t₁ ⊆ I)
    (hsub' : Ioc t₀ t₁ ⊆ interior I) {x₀ : V} {r R ε : ℝ} (hr : 0 < r) (hR : 0 < R) (hε : 0 < ε)
    {Λ L : ℝ → ℝ} (hL : ∀ t ∈ Ioc t₀ t₁, HasDerivAt L (Λ t) t) (hLc : ContinuousOn L (Icc t₀ t₁))
    (hΛ : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ Metric.closedBall x₀ r, ∀ v ∈ Metric.closedBall (0 : V) R,
      potential (f t x) v ≤ Λ t)
    (h0 : ∀ x ∈ Metric.closedBall x₀ r, ∀ v ∈ Metric.closedBall (0 : V) R, ε ≤ f t₀ x v)
    {x v : V} (hx : x ∈ Metric.closedBall x₀ r) (hv : v ∈ Metric.closedBall (0 : V) R) :
    ε * (1 - ‖v‖ ^ 2 / R ^ 2 - ‖x - x₀‖ ^ 2 / r ^ 2 - 2 / R ^ 2 * (L t₁ - L t₀)
      - 2 * R / r * (t₁ - t₀)) ≤ f t₁ x v := by
  have hpot : ∀ t ∈ Ioc t₀ t₁, ∀ y w, 0 ≤ potential (f t y) w := fun t ht y w =>
    integral_nonneg fun u => by
      have := hf.nonneg t (hsub ⟨ht.1.le, ht.2⟩) y u
      positivity
  have hΛ0 : ∀ t ∈ Ioc t₀ t₁, 0 ≤ Λ t := fun t ht =>
    (hpot t ht x₀ 0).trans (hΛ t ht x₀ (Metric.mem_closedBall_self hr.le) 0
      (Metric.mem_closedBall_self hR.le))
  have hLmono : MonotoneOn L (Icc t₀ t₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hLc ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hL t ⟨ht.1, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hL t ⟨ht.1, ht.2.le⟩).deriv]
      exact hΛ0 t ⟨ht.1, ht.2.le⟩
  -- the comparison function with a small linear correction in time
  let G : ℝ → ℝ × V × V → ℝ := fun δ p => f p.1 p.2.1 p.2.2 - ε * (1 - ‖p.2.2‖ ^ 2 / R ^ 2
    - ‖p.2.1 - x₀‖ ^ 2 / r ^ 2 - 2 / R ^ 2 * (L p.1 - L t₀) - 2 * R / r * (p.1 - t₀))
    + δ * (p.1 - t₀)
  let K : Set (ℝ × V × V) :=
    Icc t₀ t₁ ×ˢ (Metric.closedBall x₀ r ×ˢ Metric.closedBall (0 : V) R)
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have key : ∀ δ > 0, ∀ p ∈ K, 0 ≤ G δ p := by
    intro δ hδ p hp
    have hGc : ContinuousOn (G δ) K := by
      have h1 : ContinuousOn (fun p : ℝ × V × V => f p.1 p.2.1 p.2.2) K :=
        hf.cont.mono fun q hq => ⟨hsub hq.1, mem_univ _⟩
      have h2 : ContinuousOn (fun p : ℝ × V × V => L p.1) K :=
        hLc.comp continuousOn_fst fun q hq => hq.1
      exact (h1.sub (continuousOn_const.mul ((((continuousOn_const.sub (by fun_prop)).sub
        (by fun_prop)).sub (continuousOn_const.mul (h2.sub continuousOn_const))).sub
        (by fun_prop)))).add (by fun_prop)
    obtain ⟨⟨t, y, w⟩, hq, hmin⟩ := hK.exists_isMinOn ⟨p, hp⟩ hGc
    refine le_trans ?_ (hmin hp)
    by_contra hneg
    push Not at hneg
    obtain ⟨ht, hy, hw⟩ := hq
    simp only at ht hy hw
    have hfn : 0 ≤ f t y w := hf.nonneg t (hsub ht) y w
    have hLt : 0 ≤ L t - L t₀ := sub_nonneg.mpr (hLmono (left_mem_Icc.mpr h01) ht ht.1)
    have hy' : ‖y - x₀‖ ≤ r := by simpa [dist_eq_norm] using hy
    have hw' : ‖w‖ ≤ R := by simpa using hw
    have hGe : G δ (t, y, w) = f t y w - ε * (1 - ‖w‖ ^ 2 / R ^ 2 - ‖y - x₀‖ ^ 2 / r ^ 2
        - 2 / R ^ 2 * (L t - L t₀) - 2 * R / r * (t - t₀)) + δ * (t - t₀) := rfl
    have ht0 : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
    have hA : 0 ≤ 2 / R ^ 2 * (L t - L t₀) := by positivity
    have hB : 0 ≤ 2 * R / r * (t - t₀) := by positivity
    have hC : 0 ≤ δ * (t - t₀) := by positivity
    have hD : 0 ≤ ‖w‖ ^ 2 / R ^ 2 := by positivity
    have hE : 0 ≤ ‖y - x₀‖ ^ 2 / r ^ 2 := by positivity
    -- the bracket is positive at the minimum, so the minimum is interior in `x` and `v`
    have hbr : 0 < 1 - ‖w‖ ^ 2 / R ^ 2 - ‖y - x₀‖ ^ 2 / r ^ 2
        - 2 / R ^ 2 * (L t - L t₀) - 2 * R / r * (t - t₀) := by
      by_contra hcon
      push Not at hcon
      have := mul_nonpos_of_nonneg_of_nonpos hε.le hcon
      rw [hGe] at hneg
      linarith
    have hwR : ‖w‖ < R := by
      refine lt_of_le_of_ne hw' fun h => ?_
      rw [h, div_self (by positivity)] at hbr
      linarith
    have hyr : ‖y - x₀‖ < r := by
      refine lt_of_le_of_ne hy' fun h => ?_
      rw [h, div_self (by positivity)] at hbr
      linarith
    -- the minimum is not at the initial time
    have htlt : t₀ < t := by
      refine lt_of_le_of_ne ht.1 fun h => ?_
      subst h
      have h1 := h0 y hy w hw
      rw [hGe] at hneg
      simp only [sub_self, mul_zero, sub_zero, add_zero] at hneg
      nlinarith
    have htI : t ∈ Ioc t₀ t₁ := ⟨htlt, ht.2⟩
    have hti := hsub' htI
    -- time derivative
    have hT : deriv (fun s => f s y w) t + ε * (2 / R ^ 2 * Λ t + 2 * R / r) + δ ≤ 0 := by
      have h1 := (hf.diff_t t hti y w).hasDerivAt
      have h2 : HasDerivAt (fun s => G δ (s, y, w))
          (deriv (fun s => f s y w) t + ε * (2 / R ^ 2 * Λ t + 2 * R / r) + δ) t := by
        have h3 := ((hL t htI).sub_const (L t₀)).const_mul (2 / R ^ 2)
        have h4 := ((hasDerivAt_id t).sub_const t₀).const_mul (2 * R / r)
        have h5 := ((hasDerivAt_id t).sub_const t₀).const_mul δ
        have h6 := ((h3.const_sub (1 - ‖w‖ ^ 2 / R ^ 2 - ‖y - x₀‖ ^ 2 / r ^ 2)).sub h4).const_mul ε
        have h7 := (h1.sub h6).add h5
        refine h7.congr_deriv ?_
        ring
      exact deriv_nonpos_of_left_min h2 htlt fun s hs =>
        hmin (show (s, y, w) ∈ K from ⟨⟨hs.1, hs.2.trans ht.2⟩, hy, hw⟩)
    -- transport term
    have hX : fderiv ℝ (fun z => f t z w) y w = -(ε / r ^ 2 * (2 * inner ℝ (y - x₀) w)) := by
      have h1 : IsLocalMin (fun z => f t z w + ε / r ^ 2 * ‖z - x₀‖ ^ 2) y := by
        have hU : Metric.ball x₀ r ∈ 𝓝 y :=
          Metric.isOpen_ball.mem_nhds (by simpa [dist_eq_norm] using hyr)
        filter_upwards [hU] with z hz
        have h2 : G δ (t, y, w) ≤ G δ (t, z, w) :=
          hmin (show (t, z, w) ∈ K from ⟨ht, Metric.ball_subset_closedBall hz, hw⟩)
        simp only [G] at h2
        have h3 : ε * (‖z - x₀‖ ^ 2 / r ^ 2) = ε / r ^ 2 * ‖z - x₀‖ ^ 2 := by ring
        have h4 : ε * (‖y - x₀‖ ^ 2 / r ^ 2) = ε / r ^ 2 * ‖y - x₀‖ ^ 2 := by ring
        linarith
      have h2 := (hf.diff_x t hti y w).hasFDerivAt
      have h3 : HasFDerivAt (fun z : V => ‖z - x₀‖ ^ 2)
          (2 • (innerSL ℝ (y - x₀)).comp (ContinuousLinearMap.id ℝ V)) y :=
        ((hasFDerivAt_id y).sub_const x₀).norm_sq
      have h4 := h1.hasFDerivAt_eq_zero (h2.add (h3.const_mul (ε / r ^ 2)))
      have h5 := congrArg (fun T : V →L[ℝ] ℝ => T w) h4
      simp at h5
      rw [inner_sub_left]
      linarith
    have hXb : fderiv ℝ (fun z => f t z w) y w ≤ ε * (2 * R / r) := by
      rw [hX]
      have h1 : |inner ℝ (y - x₀) w| ≤ r * R :=
        (abs_real_inner_le_norm _ _).trans (by gcongr)
      have h2 := (abs_le.mp h1).1
      have h3 : ε * (2 * R / r) = ε / r ^ 2 * (2 * (r * R)) := by field_simp
      rw [h3, ← mul_neg]
      gcongr
      linarith
    -- collision term
    have hQ : -(2 * ε / R ^ 2) * Λ t ≤ collision (f t y) w := by
      have hcd := hf.diff_v t hti y
      have h1 : IsLocalMin (fun z => f t y z + (2 * ε / R ^ 2) / 2 * ‖z‖ ^ 2) w := by
        have hU : Metric.ball (0 : V) R ∈ 𝓝 w :=
          Metric.isOpen_ball.mem_nhds (by simpa using hwR)
        filter_upwards [hU] with z hz
        have h2 : G δ (t, y, w) ≤ G δ (t, y, z) :=
          hmin (show (t, y, z) ∈ K from ⟨ht, hy, Metric.ball_subset_closedBall hz⟩)
        simp only [G] at h2
        have h3 : ε * (‖z‖ ^ 2 / R ^ 2) = 2 * ε / R ^ 2 / 2 * ‖z‖ ^ 2 := by ring
        have h4 : ε * (‖w‖ ^ 2 / R ^ 2) = 2 * ε / R ^ 2 / 2 * ‖w‖ ^ 2 := by ring
        linarith
      have h5 := diffusion_contraction_lower (hf.nonneg t (hsub ht) y)
        hcd.continuous.aestronglyMeasurable (hf.integrable t hti y w)
        (hess_lower_of_isLocalMin hcd h1)
      have h6 : 2 * ε / R ^ 2 * potential (f t y) w ≤ 2 * ε / R ^ 2 * Λ t := by
        gcongr
        exact hΛ t htI y hy w hw
      rw [collision]
      nlinarith [sq_nonneg (f t y w)]
    have hE := hf.eqn t hti y w
    have h8 : ε * (2 / R ^ 2 * Λ t + 2 * R / r) = 2 * ε / R ^ 2 * Λ t + ε * (2 * R / r) := by ring
    rw [h8] at hT
    linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hT : 0 < t₁ - t₀ + 1 := by linarith
  have h1 := key (η / (t₁ - t₀ + 1)) (by positivity) (t₁, x, v) ⟨right_mem_Icc.mpr h01, hx, hv⟩
  have h2 : η / (t₁ - t₀ + 1) * (t₁ - t₀) ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hT]
    nlinarith
  simp only [G] at h1
  linarith

end TruthMines.LandauCoulomb
