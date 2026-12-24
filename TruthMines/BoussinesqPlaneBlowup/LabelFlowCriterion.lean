import TruthMines.BoussinesqPlaneBlowup.CascadeCriterion
import TruthMines.BoussinesqPlaneBlowup.LabelFlowStability

/-!
# Blowup from a sequence of label flows

`blowup_of_labelFlows` reduces blowup on the plane to exact flows, on short time intervals, that
carry one fixed density and have velocities close to one fixed datum. The increments of the density
must be much larger than the distance between the particles that carry them.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace TruthMines.BoussinesqPlaneBlowup

/-- A square integrable function whose translates differ from it by a definite amount on a ball has
a definite `L²` norm. -/
theorem labelFlow_increment_sq_le {σ : Plane → ℝ} (hσ : Integrable fun a => σ a ^ 2)
    {c d : Plane} {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hinc : ∀ a ∈ Metric.ball c r, s ≤ |σ (a + d)| + |σ a|) :
    s ^ 2 * r ^ 2 ≤ 2 * ∫ a, σ a ^ 2 := by
  have hσ' : Integrable fun a => σ (a + d) ^ 2 := hσ.comp_add_right d
  have hpt : ∀ a ∈ Metric.ball c r, s ^ 2 ≤ 2 * σ (a + d) ^ 2 + 2 * σ a ^ 2 := fun a ha => by
    refine (pow_le_pow_left₀ hs (hinc a ha) 2).trans ?_
    rw [← sq_abs (σ (a + d)), ← sq_abs (σ a)]
    nlinarith [sq_nonneg (|σ (a + d)| - |σ a|)]
  have hvol : volume.real (Metric.ball c r) = r ^ 2 * Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hi : Integrable fun a => 2 * σ (a + d) ^ 2 + 2 * σ a ^ 2 :=
    (hσ'.const_mul 2).add (hσ.const_mul 2)
  have h1 := (setIntegral_ge_of_const_le (μ := (volume : Measure Plane)) measurableSet_ball
    measure_ball_lt_top.ne hpt hi.integrableOn).trans (setIntegral_le_integral hi
      (Eventually.of_forall fun a => by positivity))
  rw [integral_add (hσ'.const_mul 2) (hσ.const_mul 2), integral_const_mul, integral_const_mul,
    integral_add_right_eq_self (fun a => σ a ^ 2) d, hvol, smul_eq_mul] at h1
  have h2 : (0 : ℝ) ≤ ∫ a, σ a ^ 2 := integral_nonneg fun a => sq_nonneg _
  have h3 : s ^ 2 * r ^ 2 * 3 ≤ s ^ 2 * (r ^ 2 * Real.pi) := by
    rw [← mul_assoc]; gcongr; exact Real.pi_gt_three.le
  linarith

/-- **Blowup criterion for label flows.** Consider exact flows on `[0, S j]`, `S j ≤ T`, that all
carry the density `θ₀`. Suppose that at a time `t j` the density increments between the labels `a`
and `a + d j` exceed `G j` times the distance of the particles by at least `s j`, for all `a` in a
ball of radius `r j`, with `G j → ∞`. If the initial velocities converge to `u₀` in `L²`, faster
than `s j * r j`, then no regular solution on `[0, T]` starts from `(u₀, θ₀)`. -/
theorem blowup_of_labelFlows {T : ℝ} {u₀ : Plane → Plane} {θ₀ : Plane → ℝ}
    {X V A : ℕ → ℝ → Plane → Plane} {S t r s G : ℕ → ℝ} {c d : ℕ → Plane}
    (hflow : ∀ j, LabelFlow (S j) (X j) (V j) (A j) θ₀) (hST : ∀ j, S j ≤ T)
    (ht : ∀ j, t j ∈ Ioo 0 (S j)) (hr : ∀ j, 0 < r j) (hs : ∀ j, 0 < s j)
    (hG : Tendsto G atTop atTop)
    (hinc : ∀ j, ∀ a ∈ Metric.ball (c j) (r j),
      G j * ‖X j (t j) (a + d j) - X j (t j) a‖ + s j ≤ |θ₀ (a + d j) - θ₀ a|)
    (hdata : Tendsto (fun j => (∫ a, ‖V j 0 a - u₀ a‖ ^ 2) / (s j ^ 2 * r j ^ 2)) atTop (𝓝 0)) :
    ¬∃ (v : ℝ → Plane → Plane) (φ q : ℝ → Plane → ℝ),
      IsRegularSolution T v φ q ∧ v 0 = u₀ ∧ φ 0 = θ₀ := by
  rintro ⟨v, φ, q, hv, rfl, rfl⟩
  obtain ⟨M, hM⟩ := hv.bound_fderiv_u
  obtain ⟨N, hN⟩ := hv.bound_fderiv_θ
  set L := max 0 (max M N) with hLdef
  have hL : 0 ≤ L := le_max_left _ _
  have hML : M ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hNL : N ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  set E := Real.exp ((2 + 3 * L) * T) with hE
  have hkey : ∀ j, L ≤ G j →
      1 ≤ 2 * E * ((∫ a, ‖V j 0 a - v 0 a‖ ^ 2) / (s j ^ 2 * r j ^ 2)) := by
    intro j hGj
    have h₂ := hv.mono (hST j)
    have htj := Ioo_subset_Icc_self (ht j)
    have hL1 : ∀ t ∈ Ioo 0 (S j), ∀ x, ‖fderiv ℝ (v t) x‖ ≤ L := fun t ht x =>
      (hM t ⟨ht.1, ht.2.trans_le (hST j)⟩ x).trans hML
    have hL2 : ∀ t ∈ Ioo 0 (S j), ∀ x, ‖fderiv ℝ (φ t) x‖ ≤ L := fun t ht x =>
      (hN t ⟨ht.1, ht.2.trans_le (hST j)⟩ x).trans hNL
    obtain ⟨hi, hst⟩ := (hflow j).stability h₂ hL hL1 hL2 htj
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hst
    set σ : Plane → ℝ := fun a => φ 0 a - φ (t j) (X j (t j) a) with hσ
    have hφc := labelFlow_continuous_slice ((hflow j).continuousOn_comp h₂.continuousOn_θ) htj
    have hσi : Integrable fun a => σ a ^ 2 :=
      hi.mono' (((hflow j).contDiff_ϑ.continuous.sub hφc).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun a => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact le_add_of_nonneg_left (by positivity))
    have hD0 : 0 ≤ ∫ a, ‖V j 0 a - v 0 a‖ ^ 2 := integral_nonneg fun a => by positivity
    have hσE : ∫ a, σ a ^ 2 ≤ E * ∫ a, ‖V j 0 a - v 0 a‖ ^ 2 := by
      refine (integral_mono hσi hi fun a => le_add_of_nonneg_left (by positivity)).trans
        (hst.trans (mul_le_mul_of_nonneg_right ?_ hD0))
      rw [hE]; gcongr; exact htj.2.trans (hST j)
    have hinc' : ∀ a ∈ Metric.ball (c j) (r j), s j ≤ |σ (a + d j)| + |σ a| := by
      intro a ha
      have h1 := labelFlow_norm_sub_le_mul ((ht j).1.trans (ht j).2) h₂.continuousOn_θ
        h₂.contDiffOn_θ hL2 htj (X j (t j) (a + d j)) (X j (t j) a)
      have h2 : φ 0 (a + d j) - φ 0 a = σ (a + d j) - σ a +
          (φ (t j) (X j (t j) (a + d j)) - φ (t j) (X j (t j) a)) := by simp only [hσ]; ring
      have h3 := hinc j a ha
      rw [h2] at h3
      have h4 := (abs_add_le (σ (a + d j) - σ a)
        (φ (t j) (X j (t j) (a + d j)) - φ (t j) (X j (t j) a))).trans
          (add_le_add (abs_sub (σ (a + d j)) (σ a)) h1)
      have h5 : L * ‖X j (t j) (a + d j) - X j (t j) a‖ ≤
          G j * ‖X j (t j) (a + d j) - X j (t j) a‖ := by gcongr
      linarith
    have h := labelFlow_increment_sq_le hσi (hr j) (hs j).le hinc'
    have hpos : 0 < s j ^ 2 * r j ^ 2 := mul_pos (pow_pos (hs j) 2) (pow_pos (hr j) 2)
    rw [← mul_div_assoc, le_div_iff₀ hpos, one_mul]
    linarith
  have hzero := hdata.const_mul (2 * E)
  rw [mul_zero] at hzero
  obtain ⟨j, hj1, hj2⟩ :=
    ((hzero.eventually_lt_const one_pos).and (hG.eventually_ge_atTop L)).exists
  linarith [hkey j hj2]

end TruthMines.BoussinesqPlaneBlowup
