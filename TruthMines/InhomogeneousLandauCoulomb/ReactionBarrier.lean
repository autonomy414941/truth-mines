import TruthMines.InhomogeneousLandauCoulomb.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# A lower barrier which keeps the reaction term, and a bound for the lifespan

If `f` solves the Landau--Coulomb equation, then `H = f / (1 + (t - t₀) f)` is a supersolution of the
*linear* equation `∂ₜH + v·∇ₓH = Tr (A[f] D²H)`, because `s ↦ s / (1 + (t - t₀) s)` is concave and
absorbs the term `f²` exactly. So every lower barrier of the linear equation bounds `H`, and
`(t - t₀) H < 1` bounds the lifespan.

* `IsClassicalSolutionOn.reaction_barrier`: the paraboloid barrier for `H`.
* `IsClassicalSolutionOn.lifespan_bound`: if `f ≥ ε` on `B_r(x₀) × B_R(0)` at time `t₀` and the time
  integral of a bound for the potential is `J`, a classical solution on `[t₀, t₁]` satisfies
  `(t₁ - t₀) ε (1 - 2 J / R² - 2 R (t₁ - t₀) / r) < 1`.

The bound alone cannot prove blow-up: the plateau itself produces a potential of size `ε R² / 2` at
its centre, which keeps the left side below `1`. It needs a barrier adapted to the flow.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

/-- Tangent line of the concave function `s ↦ s / (1 + τ s)`. -/
lemma sub_le_of_concave_transform {τ a b : ℝ} (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (b / (1 + τ * b) - a / (1 + τ * a)) * (1 + τ * a) ^ 2 ≤ b - a := by
  have h1 : 0 < 1 + τ * a := by positivity
  have h2 : 0 < 1 + τ * b := by positivity
  have h3 : (b / (1 + τ * b) - a / (1 + τ * a)) * (1 + τ * a) ^ 2
      = (b - a) - τ * (b - a) ^ 2 / (1 + τ * b) := by
    field_simp
    ring
  rw [h3]
  have : 0 ≤ τ * (b - a) ^ 2 / (1 + τ * b) := by positivity
  linarith

/-- **Lower barrier with the reaction term.** For a classical solution which is at least `ε` on
`B_r(x₀) × B_R(0)` at time `t₀`, the function `f / (1 + (t - t₀) f)` stays above a paraboloid which
only loses the time integral of an upper bound `Λ` for the potential `a[f]`. -/
theorem IsClassicalSolutionOn.reaction_barrier {I : Set ℝ} {f : ℝ → V → V → ℝ}
    (hf : IsClassicalSolutionOn I f) {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁) (hsub : Icc t₀ t₁ ⊆ I)
    (hsub' : Ioc t₀ t₁ ⊆ interior I) {x₀ : V} {r R ε : ℝ} (hr : 0 < r) (hR : 0 < R) (hε : 0 < ε)
    {Λ L : ℝ → ℝ} (hL : ∀ t ∈ Ioc t₀ t₁, HasDerivAt L (Λ t) t) (hLc : ContinuousOn L (Icc t₀ t₁))
    (hΛ : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ Metric.closedBall x₀ r, ∀ v ∈ Metric.closedBall (0 : V) R,
      potential (f t x) v ≤ Λ t)
    (h0 : ∀ x ∈ Metric.closedBall x₀ r, ∀ v ∈ Metric.closedBall (0 : V) R, ε ≤ f t₀ x v)
    {x v : V} (hx : x ∈ Metric.closedBall x₀ r) (hv : v ∈ Metric.closedBall (0 : V) R) :
    ε * (1 - ‖v‖ ^ 2 / R ^ 2 - ‖x - x₀‖ ^ 2 / r ^ 2 - 2 / R ^ 2 * (L t₁ - L t₀)
      - 2 * R / r * (t₁ - t₀)) ≤ f t₁ x v / (1 + (t₁ - t₀) * f t₁ x v) := by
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
  let G : ℝ → ℝ × V × V → ℝ := fun δ p =>
    f p.1 p.2.1 p.2.2 / (1 + (p.1 - t₀) * f p.1 p.2.1 p.2.2) - ε * (1 - ‖p.2.2‖ ^ 2 / R ^ 2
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
      have h1' : ContinuousOn (fun p : ℝ × V × V =>
          f p.1 p.2.1 p.2.2 / (1 + (p.1 - t₀) * f p.1 p.2.1 p.2.2)) K := by
        refine h1.div (continuousOn_const.add ((by fun_prop : ContinuousOn
          (fun p : ℝ × V × V => p.1 - t₀) K).mul h1)) fun q hq => ?_
        have h3 := hf.nonneg q.1 (hsub hq.1) q.2.1 q.2.2
        have h4 : 0 ≤ q.1 - t₀ := sub_nonneg.mpr hq.1.1
        positivity
      exact (h1'.sub (continuousOn_const.mul ((((continuousOn_const.sub (by fun_prop)).sub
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
    have ht0 : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
    -- the slope of the concave transform at the minimum
    set D : ℝ := 1 + (t - t₀) * f t y w with hDdef
    have hD1 : 0 < D := by positivity
    have hHn : 0 ≤ f t y w / D := by positivity
    have hGe : G δ (t, y, w) = f t y w / D - ε * (1 - ‖w‖ ^ 2 / R ^ 2 - ‖y - x₀‖ ^ 2 / r ^ 2
        - 2 / R ^ 2 * (L t - L t₀) - 2 * R / r * (t - t₀)) + δ * (t - t₀) := rfl
    have hA : 0 ≤ 2 / R ^ 2 * (L t - L t₀) := by positivity
    have hB : 0 ≤ 2 * R / r * (t - t₀) := by positivity
    have hC : 0 ≤ δ * (t - t₀) := by positivity
    have hW : 0 ≤ ‖w‖ ^ 2 / R ^ 2 := by positivity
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
      simp only [hDdef, sub_self, mul_zero, zero_mul, sub_zero, add_zero, div_one] at hneg
      nlinarith
    have htI : t ∈ Ioc t₀ t₁ := ⟨htlt, ht.2⟩
    have hti := hsub' htI
    -- time derivative
    have hT : (deriv (fun s => f s y w) t - f t y w ^ 2) / D ^ 2
        + ε * (2 / R ^ 2 * Λ t + 2 * R / r) + δ ≤ 0 := by
      have h1 := (hf.diff_t t hti y w).hasDerivAt
      have h2 : HasDerivAt (fun s => G δ (s, y, w))
          ((deriv (fun s => f s y w) t - f t y w ^ 2) / D ^ 2
            + ε * (2 / R ^ 2 * Λ t + 2 * R / r) + δ) t := by
        have h1' : HasDerivAt (fun s => f s y w / (1 + (s - t₀) * f s y w))
            ((deriv (fun s => f s y w) t - f t y w ^ 2) / D ^ 2) t := by
          refine (h1.div ((((hasDerivAt_id t).sub_const t₀).mul h1).const_add 1)
            hD1.ne').congr_deriv ?_
          simp only [Pi.mul_apply, id_eq]
          rw [hDdef]
          ring
        have h3 := ((hL t htI).sub_const (L t₀)).const_mul (2 / R ^ 2)
        have h4 := ((hasDerivAt_id t).sub_const t₀).const_mul (2 * R / r)
        have h5 := ((hasDerivAt_id t).sub_const t₀).const_mul δ
        have h6 := ((h3.const_sub (1 - ‖w‖ ^ 2 / R ^ 2 - ‖y - x₀‖ ^ 2 / r ^ 2)).sub h4).const_mul ε
        have h7 := (h1'.sub h6).add h5
        refine h7.congr_deriv ?_
        ring
      exact deriv_nonpos_of_left_min h2 htlt fun s hs =>
        hmin (show (s, y, w) ∈ K from ⟨⟨hs.1, hs.2.trans ht.2⟩, hy, hw⟩)
    -- transport term
    have hX : fderiv ℝ (fun z => f t z w) y w
        = -(ε * D ^ 2 / r ^ 2 * (2 * inner ℝ (y - x₀) w)) := by
      have h1 : IsLocalMin (fun z => f t z w + ε * D ^ 2 / r ^ 2 * ‖z - x₀‖ ^ 2) y := by
        have hU : Metric.ball x₀ r ∈ 𝓝 y :=
          Metric.isOpen_ball.mem_nhds (by simpa [dist_eq_norm] using hyr)
        filter_upwards [hU] with z hz
        have h2 : G δ (t, y, w) ≤ G δ (t, z, w) :=
          hmin (show (t, z, w) ∈ K from ⟨ht, Metric.ball_subset_closedBall hz, hw⟩)
        simp only [G] at h2
        have h5 := sub_le_of_concave_transform ht0 hfn (hf.nonneg t (hsub ht) z w)
        have h6 : ε * (‖y - x₀‖ ^ 2 / r ^ 2 - ‖z - x₀‖ ^ 2 / r ^ 2)
            ≤ f t z w / (1 + (t - t₀) * f t z w) - f t y w / (1 + (t - t₀) * f t y w) := by
          linarith
        have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg D)
        have h8 : ε * (‖y - x₀‖ ^ 2 / r ^ 2 - ‖z - x₀‖ ^ 2 / r ^ 2) * D ^ 2
            = ε * D ^ 2 / r ^ 2 * ‖y - x₀‖ ^ 2 - ε * D ^ 2 / r ^ 2 * ‖z - x₀‖ ^ 2 := by ring
        linarith
      have h2 := (hf.diff_x t hti y w).hasFDerivAt
      have h3 : HasFDerivAt (fun z : V => ‖z - x₀‖ ^ 2)
          (2 • (innerSL ℝ (y - x₀)).comp (ContinuousLinearMap.id ℝ V)) y :=
        ((hasFDerivAt_id y).sub_const x₀).norm_sq
      have h4 := h1.hasFDerivAt_eq_zero (h2.add (h3.const_mul (ε * D ^ 2 / r ^ 2)))
      have h5 := congrArg (fun T : V →L[ℝ] ℝ => T w) h4
      simp at h5
      rw [inner_sub_left]
      linarith
    have hXb : fderiv ℝ (fun z => f t z w) y w ≤ ε * (2 * R / r) * D ^ 2 := by
      rw [hX]
      have h1 : |inner ℝ (y - x₀) w| ≤ r * R :=
        (abs_real_inner_le_norm _ _).trans (by gcongr)
      have h2 := (abs_le.mp h1).1
      have h3 : ε * (2 * R / r) * D ^ 2 = ε * D ^ 2 / r ^ 2 * (2 * (r * R)) := by field_simp
      rw [h3, ← mul_neg]
      gcongr
      linarith
    -- collision term
    have hQ : -(2 * (ε * D ^ 2) / R ^ 2) * Λ t ≤ collision (f t y) w - f t y w ^ 2 := by
      have hcd := hf.diff_v t hti y
      have h1 : IsLocalMin (fun z => f t y z + (2 * (ε * D ^ 2) / R ^ 2) / 2 * ‖z‖ ^ 2) w := by
        have hU : Metric.ball (0 : V) R ∈ 𝓝 w :=
          Metric.isOpen_ball.mem_nhds (by simpa using hwR)
        filter_upwards [hU] with z hz
        have h2 : G δ (t, y, w) ≤ G δ (t, y, z) :=
          hmin (show (t, y, z) ∈ K from ⟨ht, hy, Metric.ball_subset_closedBall hz⟩)
        simp only [G] at h2
        have h5 := sub_le_of_concave_transform ht0 hfn (hf.nonneg t (hsub ht) y z)
        have h6 : ε * (‖w‖ ^ 2 / R ^ 2 - ‖z‖ ^ 2 / R ^ 2)
            ≤ f t y z / (1 + (t - t₀) * f t y z) - f t y w / (1 + (t - t₀) * f t y w) := by
          linarith
        have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg D)
        have h8 : ε * (‖w‖ ^ 2 / R ^ 2 - ‖z‖ ^ 2 / R ^ 2) * D ^ 2
            = 2 * (ε * D ^ 2) / R ^ 2 / 2 * ‖w‖ ^ 2 - 2 * (ε * D ^ 2) / R ^ 2 / 2 * ‖z‖ ^ 2 := by
          ring
        linarith
      have h5 := diffusion_contraction_lower (hf.nonneg t (hsub ht) y)
        hcd.continuous.aestronglyMeasurable (hf.integrable t hti y w)
        (hess_lower_of_isLocalMin hcd h1)
      have h6 : 2 * (ε * D ^ 2) / R ^ 2 * potential (f t y) w
          ≤ 2 * (ε * D ^ 2) / R ^ 2 * Λ t := by
        gcongr
        exact hΛ t htI y hy w hw
      rw [collision]
      linarith
    have hE := hf.eqn t hti y w
    have h8 : 0 < D ^ 2 := by positivity
    have h9 : -(ε * (2 / R ^ 2 * Λ t + 2 * R / r))
        ≤ (deriv (fun s => f s y w) t - f t y w ^ 2) / D ^ 2 := by
      rw [le_div_iff₀ h8]
      have h10 : -(ε * (2 / R ^ 2 * Λ t + 2 * R / r)) * D ^ 2
          = -(2 * (ε * D ^ 2) / R ^ 2) * Λ t - ε * (2 * R / r) * D ^ 2 := by ring
      rw [h10]
      linarith
    linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hT : 0 < t₁ - t₀ + 1 := by linarith
  have h1 := key (η / (t₁ - t₀ + 1)) (by positivity) (t₁, x, v) ⟨right_mem_Icc.mpr h01, hx, hv⟩
  have h2 : η / (t₁ - t₀ + 1) * (t₁ - t₀) ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hT]
    nlinarith
  simp only [G] at h1
  linarith

/-- **Lifespan bound.** If a classical solution on `[t₀, t₁]` is at least `ε` on `B_r(x₀) × B_R(0)` at
time `t₀`, and `L' = Λ` bounds the potential there, then
`(t₁ - t₀) ε (1 - (2/R²) ∫ Λ - (2R/r) (t₁ - t₀)) < 1`. A solution violating this cannot stay
classical up to time `t₁`. -/
theorem IsClassicalSolutionOn.lifespan_bound {I : Set ℝ} {f : ℝ → V → V → ℝ}
    (hf : IsClassicalSolutionOn I f) {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁) (hsub : Icc t₀ t₁ ⊆ I)
    (hsub' : Ioc t₀ t₁ ⊆ interior I) {x₀ : V} {r R ε : ℝ} (hr : 0 < r) (hR : 0 < R) (hε : 0 < ε)
    {Λ L : ℝ → ℝ} (hL : ∀ t ∈ Ioc t₀ t₁, HasDerivAt L (Λ t) t) (hLc : ContinuousOn L (Icc t₀ t₁))
    (hΛ : ∀ t ∈ Ioc t₀ t₁, ∀ x ∈ Metric.closedBall x₀ r, ∀ v ∈ Metric.closedBall (0 : V) R,
      potential (f t x) v ≤ Λ t)
    (h0 : ∀ x ∈ Metric.closedBall x₀ r, ∀ v ∈ Metric.closedBall (0 : V) R, ε ≤ f t₀ x v) :
    (t₁ - t₀) * (ε * (1 - 2 / R ^ 2 * (L t₁ - L t₀) - 2 * R / r * (t₁ - t₀))) < 1 := by
  have h1 := hf.reaction_barrier h01 hsub hsub' hr hR hε hL hLc hΛ h0
    (Metric.mem_closedBall_self hr.le) (Metric.mem_closedBall_self hR.le)
  have h2 : 0 ≤ t₁ - t₀ := sub_nonneg.mpr h01
  have h3 := hf.nonneg t₁ (hsub (right_mem_Icc.mpr h01)) x₀ 0
  have h4 : 0 < 1 + (t₁ - t₀) * f t₁ x₀ 0 := by positivity
  simp only [norm_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero] at h1
  refine (mul_le_mul_of_nonneg_left h1 h2).trans_lt ?_
  rw [← mul_div_assoc, div_lt_one h4]
  linarith

end TruthMines.LandauCoulomb
