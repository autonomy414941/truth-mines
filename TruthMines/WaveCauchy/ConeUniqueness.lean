import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TruthMines.WaveComparison.TimeComparison

/-!
# Uniqueness and finite speed of propagation in three space dimensions

Two `C²` solutions of `u_tt - Δu + F(u) = 0` whose data agree on the ball of radius `R` about `x₀`
agree where `‖x - x₀‖ + t < R`. The proof is a first-contact argument with multiples of
`cosh (μ t)`, based on the positivity of spherical means.
-/

open MeasureTheory Set Filter TruthMines.Core.OrthogonalHaar TruthMines.WaveComparison
open scoped Laplacian

namespace TruthMines.WaveCauchy

variable {u v w : ℝ → E3 → ℝ}

theorem contDiffAt_time (hu : ContDiff ℝ 2 (fun z : ℝ × E3 => u z.1 z.2)) (t : ℝ) (x : E3) :
    ContDiffAt ℝ 2 (fun s => u s x) t :=
  (hu.comp (f := fun s : ℝ => ((s, x) : ℝ × E3)) (contDiff_id.prodMk contDiff_const)).contDiffAt

theorem contDiffAt_space (hu : ContDiff ℝ 2 (fun z : ℝ × E3 => u z.1 z.2)) (t : ℝ) (x : E3) :
    ContDiffAt ℝ 2 (u t) x :=
  (hu.comp (f := fun y : E3 => ((t, y) : ℝ × E3)) (contDiff_const.prodMk contDiff_id)).contDiffAt

theorem waveOp_add (hu : ContDiff ℝ 2 (fun z : ℝ × E3 => u z.1 z.2))
    (hv : ContDiff ℝ 2 (fun z : ℝ × E3 => v z.1 z.2)) (t : ℝ) (x : E3) :
    waveOp (fun s y => u s y + v s y) t x = waveOp u t x + waveOp v t x := by
  have h1 : iteratedDeriv 2 (fun s => u s x + v s x) t
      = iteratedDeriv 2 (fun s => u s x) t + iteratedDeriv 2 (fun s => v s x) t :=
    iteratedDeriv_fun_add (by exact_mod_cast contDiffAt_time hu t x)
      (by exact_mod_cast contDiffAt_time hv t x)
  have h2 : Δ (fun y => u t y + v t y) x = Δ (u t) x + Δ (v t) x :=
    (contDiffAt_space hu t x).laplacian_add (contDiffAt_space hv t x)
  rw [waveOp, waveOp, waveOp, h1, h2]
  ring

theorem waveOp_sub (hu : ContDiff ℝ 2 (fun z : ℝ × E3 => u z.1 z.2))
    (hv : ContDiff ℝ 2 (fun z : ℝ × E3 => v z.1 z.2)) (t : ℝ) (x : E3) :
    waveOp (fun s y => u s y - v s y) t x = waveOp u t x - waveOp v t x := by
  have h := waveOp_add (v := fun s y => -v s y) hu hv.neg t x
  rw [waveOp_neg] at h
  simpa only [sub_eq_add_neg] using h

theorem waveOp_zero (t : ℝ) (x : E3) : waveOp (fun _ _ => 0) t x = 0 := by
  have h1 : Δ (fun _ : E3 => (0 : ℝ)) x = 0 := by
    rw [laplacian_eq_frame _ x 1]
    simp
  simp [waveOp, h1]

/-- The cone average vanishes when the data vanish near the base of the cone. -/
theorem coneMean_eq_zero (hw : ContDiff ℝ 2 (fun z : ℝ × E3 => w z.1 z.2)) {x₀ : E3} {R : ℝ}
    (h0 : ∀ x, ‖x - x₀‖ < R → w 0 x = 0)
    (h1 : ∀ x, ‖x - x₀‖ < R → HasDerivAt (fun t => w t x) 0 0) {t : ℝ} {x : E3} (ht : 0 ≤ t)
    (hx : ‖x - x₀‖ + t < R) : coneMean w t x t = 0 := by
  have hd : ∀ z, HasFDerivAt (fun z : ℝ × E3 => w z.1 z.2)
      (fderiv ℝ (fun z : ℝ × E3 => w z.1 z.2) z) z := fun z =>
    (hw.differentiable (by norm_num) z).hasFDerivAt
  have hzero : ∀ y, ‖y - x₀‖ < R → ∀ e : E3,
      fderiv ℝ (fun z : ℝ × E3 => w z.1 z.2) (0, y) (1, e) = 0 := by
    intro y hy e
    have h2 : fderiv ℝ (fun z : ℝ × E3 => w z.1 z.2) (0, y) (1, 0) = 0 :=
      (hasDerivAt_time_slice (u := w) (J := univ) (fun z _ => hd z) (mem_univ 0) y).unique (h1 y hy)
    have h3 : fderiv ℝ (w 0) y = 0 := by
      have h4 : w 0 =ᶠ[nhds y] fun _ => 0 := by
        have hopen : IsOpen {x : E3 | ‖x - x₀‖ < R} := isOpen_lt (by fun_prop) continuous_const
        filter_upwards [hopen.mem_nhds hy] with x hx using h0 x hx
      rw [h4.fderiv_eq]
      simp
    have h5 : fderiv ℝ (fun z : ℝ × E3 => w z.1 z.2) (0, y) (0, e) = 0 := by
      rw [← fderiv_slice (u := w) (J := univ) (fun z _ => hd z) (mem_univ 0) y e, h3]
      simp
    have h6 : ((1 : ℝ), e) = ((1 : ℝ), (0 : E3)) + ((0 : ℝ), e) := by simp
    rw [h6, map_add, h2, h5, add_zero]
  rw [coneMean]
  refine (integral_congr_ae (Eventually.of_forall fun g => ?_)).trans (integral_zero _ _)
  have hy : ‖x + t • frame g 0 - x₀‖ < R := by
    have h2 : x + t • frame g 0 - x₀ = (x - x₀) + t • frame g 0 := by abel
    rw [h2]
    refine (norm_add_le _ _).trans_lt ?_
    rwa [norm_smul, norm_frame, mul_one, Real.norm_of_nonneg ht]
  simp only [coneQ, conePt, sub_self, h0 _ hy, hzero _ hy, mul_zero, add_zero]

/-- **Uniqueness in the domain of dependence, linear form.** -/
theorem eq_zero_of_abs_waveOp_le (hw : ContDiff ℝ 2 (fun z : ℝ × E3 => w z.1 z.2)) {x₀ : E3}
    {R S L : ℝ} (hL : 0 ≤ L) (h0 : ∀ x, ‖x - x₀‖ < R → w 0 x = 0)
    (h1 : ∀ x, ‖x - x₀‖ < R → HasDerivAt (fun t => w t x) 0 0)
    (hb : ∀ t ∈ Icc 0 S, ∀ x, ‖x - x₀‖ + t < R → |waveOp w t x| ≤ L * |w t x|) :
    ∀ t ∈ Icc 0 S, ∀ x, ‖x - x₀‖ + t < R → w t x = 0 := by
  set μ := √(L + 1) with hμ
  have hμ2 : μ * μ = L + 1 := Real.mul_self_sqrt (by linarith)
  -- strict bound by every multiple of `cosh (μ t)`
  have key : ∀ ε > 0, ∀ t₁ ∈ Icc 0 S, ∀ x₁, ‖x₁ - x₀‖ + t₁ < R →
      |w t₁ x₁| < ε * Real.cosh (μ * t₁) := by
    intro ε hε t₁ ht₁ x₁ hx₁
    by_contra hcon
    have hcon' : ε * Real.cosh (μ * t₁) ≤ |w t₁ x₁| := not_lt.1 hcon
    have hK1 : IsCompact (Icc 0 t₁ ×ˢ Metric.closedBall x₁ t₁) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    have hK : IsCompact ((Icc 0 t₁ ×ˢ Metric.closedBall x₁ t₁) ∩
        ({q : ℝ × E3 | ε * Real.cosh (μ * q.1) ≤ |w q.1 q.2|} ∩
          {q : ℝ × E3 | ‖q.2 - x₁‖ ≤ t₁ - q.1})) :=
      hK1.inter_right ((isClosed_le (by fun_prop) hw.continuous.abs).inter
        (isClosed_le (by fun_prop) (by fun_prop)))
    have hne : ((Icc 0 t₁ ×ˢ Metric.closedBall x₁ t₁) ∩
        ({q : ℝ × E3 | ε * Real.cosh (μ * q.1) ≤ |w q.1 q.2|} ∩
          {q : ℝ × E3 | ‖q.2 - x₁‖ ≤ t₁ - q.1})).Nonempty :=
      ⟨(t₁, x₁), ⟨⟨ht₁.1, le_rfl⟩, Metric.mem_closedBall_self ht₁.1⟩, hcon', by simp⟩
    obtain ⟨⟨t, x⟩, ⟨⟨htI, -⟩, hge, hxr⟩, hmin⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
    change t ∈ Icc 0 t₁ at htI
    change ε * Real.cosh (μ * t) ≤ |w t x| at hge
    change ‖x - x₁‖ ≤ t₁ - t at hxr
    have hxR : ‖x - x₀‖ + t < R := by
      have h2 := norm_sub_le_norm_sub_add_norm_sub x x₁ x₀
      linarith
    have hbefore : ∀ r ∈ Ioo 0 t, ∀ g : Orth 3,
        |waveOp w (t - r) (x + r • frame g 0)| ≤ ε * (μ * μ * Real.cosh (μ * (t - r))) := by
      intro r hr g
      have h2 : ‖x + r • frame g 0 - x‖ = r := by
        rw [add_sub_cancel_left, norm_smul, norm_frame, mul_one, Real.norm_of_nonneg hr.1.le]
      have h3 : ‖x + r • frame g 0 - x₁‖ ≤ t₁ - (t - r) := by
        have h4 := norm_sub_le_norm_sub_add_norm_sub (x + r • frame g 0) x x₁
        linarith
      have h5 : ‖x + r • frame g 0 - x₀‖ + (t - r) < R := by
        have h4 := norm_sub_le_norm_sub_add_norm_sub (x + r • frame g 0) x x₀
        linarith
      have hlt : |w (t - r) (x + r • frame g 0)| < ε * Real.cosh (μ * (t - r)) := by
        by_contra hcon2
        have hle : t ≤ t - r := hmin (a := (t - r, x + r • frame g 0))
          ⟨⟨⟨by linarith [hr.2], by linarith [hr.1, htI.2]⟩, by
            rw [Metric.mem_closedBall, dist_eq_norm]
            linarith [hr.2]⟩, not_lt.1 hcon2, h3⟩
        linarith [hr.1]
      have h6 := hb (t - r) ⟨by linarith [hr.2], by linarith [hr.1, htI.2, ht₁.2]⟩ _ h5
      have h7 : 0 ≤ ε * Real.cosh (μ * (t - r)) := (abs_nonneg _).trans hlt.le
      calc |waveOp w (t - r) (x + r • frame g 0)| ≤ L * |w (t - r) (x + r • frame g 0)| := h6
        _ ≤ L * (ε * Real.cosh (μ * (t - r))) := mul_le_mul_of_nonneg_left hlt.le hL
        _ ≤ (L + 1) * (ε * Real.cosh (μ * (t - r))) := mul_le_mul_of_nonneg_right (by linarith) h7
        _ = ε * (μ * μ * Real.cosh (μ * (t - r))) := by rw [hμ2]; ring
    have hlin : ∀ s : ℝ, HasDerivAt (fun s => μ * s) μ s := fun s => by
      simpa using (hasDerivAt_id s).const_mul μ
    have hz : ∀ s ∈ (univ : Set ℝ), HasDerivAt (fun s => ε * Real.cosh (μ * s))
        (ε * (μ * Real.sinh (μ * s))) s := fun s _ => by
      refine (((Real.hasDerivAt_cosh (μ * s)).comp s (hlin s)).const_mul ε).congr_deriv ?_
      ring
    have hz' : ∀ s ∈ (univ : Set ℝ), HasDerivAt (fun s => ε * (μ * Real.sinh (μ * s)))
        (ε * (μ * μ * Real.cosh (μ * s))) s := fun s _ => by
      refine ((((Real.hasDerivAt_sinh (μ * s)).comp s (hlin s)).const_mul μ).const_mul
        ε).congr_deriv ?_
      ring
    have hup := le_add_coneMean_sub (u := w) isOpen_univ hw.contDiffOn (x₀ := x) htI.1
      (fun _ _ => mem_univ _) hz hz' (fun r hr g => (le_abs_self _).trans (hbefore r hr g))
    have hdown := le_add_coneMean_sub (u := fun s y => -w s y) isOpen_univ hw.neg.contDiffOn
      (x₀ := x) htI.1 (fun _ _ => mem_univ _) hz hz' (fun r hr g => by
        rw [waveOp_neg]
        exact (neg_le_abs _).trans (hbefore r hr g))
    have hc1 := coneMean_eq_zero hw h0 h1 htI.1 hxR
    have hc2 := coneMean_eq_zero (w := fun s y => -w s y) hw.neg
      (fun y hy => by simp [h0 y hy]) (fun y hy => (h1 y hy).neg.congr_deriv neg_zero) htI.1 hxR
    simp only [hc1, hc2, sub_self, mul_zero, Real.cosh_zero, Real.sinh_zero, add_zero, mul_one]
      at hup hdown
    have habs : |w t x| < ε * Real.cosh (μ * t) := abs_lt.2 ⟨by linarith, by linarith⟩
    exact absurd hge (not_le.2 habs)
  intro t ht x hx
  by_contra hne
  have hpos : 0 < |w t x| := abs_pos.2 hne
  have hcosh : 0 < Real.cosh (μ * t) := Real.cosh_pos _
  have h2 := key (|w t x| / Real.cosh (μ * t)) (div_pos hpos hcosh) t ht x hx
  rw [div_mul_cancel₀ _ hcosh.ne'] at h2
  exact lt_irrefl _ h2

/-- **Uniqueness in the domain of dependence** for `u_tt - Δu + F(u) = 0`. -/
theorem eq_of_data_eq {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hu : ContDiff ℝ 2 (fun z : ℝ × E3 => u z.1 z.2))
    (hv : ContDiff ℝ 2 (fun z : ℝ × E3 => v z.1 z.2)) {x₀ : E3} {R S : ℝ}
    (h0 : ∀ x, ‖x - x₀‖ < R → u 0 x = v 0 x)
    (h1 : ∀ x, ‖x - x₀‖ < R →
      ∃ d, HasDerivAt (fun t => u t x) d 0 ∧ HasDerivAt (fun t => v t x) d 0)
    (hu' : ∀ t ∈ Icc 0 S, ∀ x, ‖x - x₀‖ + t < R → waveOp u t x + F (u t x) = 0)
    (hv' : ∀ t ∈ Icc 0 S, ∀ x, ‖x - x₀‖ + t < R → waveOp v t x + F (v t x) = 0) :
    ∀ t ∈ Icc 0 S, ∀ x, ‖x - x₀‖ + t < R → u t x = v t x := by
  have hK : IsCompact (Icc 0 S ×ˢ Metric.closedBall x₀ R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hv.continuous.continuousOn
  obtain ⟨L, hL⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-max M₁ M₂) (max M₁ M₂)) isCompact_Icc
  have hmem : ∀ t ∈ Icc 0 S, ∀ x, ‖x - x₀‖ + t < R →
      ((t, x) : ℝ × E3) ∈ Icc 0 S ×ˢ Metric.closedBall x₀ R := fun t ht x hx =>
    ⟨ht, by rw [Metric.mem_closedBall, dist_eq_norm]; linarith [ht.1]⟩
  have hzero := eq_zero_of_abs_waveOp_le (w := fun s y => u s y - v s y) (hu.sub hv) (S := S)
    (R := R) (x₀ := x₀) L.2 (fun x hx => by simp [h0 x hx])
    (fun x hx => by
      obtain ⟨d, hd1, hd2⟩ := h1 x hx
      exact (hd1.sub hd2).congr_deriv (sub_self d))
    (fun t ht x hx => by
      have hz := hmem t ht x hx
      have m1 : u t x ∈ Icc (-max M₁ M₂) (max M₁ M₂) :=
        abs_le.1 ((hM₁ (t, x) hz).trans (le_max_left _ _))
      have m2 : v t x ∈ Icc (-max M₁ M₂) (max M₁ M₂) :=
        abs_le.1 ((hM₂ (t, x) hz).trans (le_max_right _ _))
      have h3 := hL.dist_le_mul _ m1 _ m2
      rw [Real.dist_eq, Real.dist_eq] at h3
      rw [waveOp_sub hu hv]
      have h4 : waveOp u t x - waveOp v t x = -(F (u t x) - F (v t x)) := by
        linarith [hu' t ht x hx, hv' t ht x hx]
      rw [h4, abs_neg]
      exact h3)
  exact fun t ht x hx => sub_eq_zero.1 (hzero t ht x hx)

/-- **Finite speed of propagation.** If `F 0 = 0` and the data vanish for `‖x‖ > R`, then the
solution vanishes for `‖x‖ > R + t`. -/
theorem eq_zero_of_data_eq_zero {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    (hu : ContDiff ℝ 2 (fun z : ℝ × E3 => u z.1 z.2)) {R S : ℝ} (h0 : ∀ x, R < ‖x‖ → u 0 x = 0)
    (h1 : ∀ x, R < ‖x‖ → HasDerivAt (fun t => u t x) 0 0)
    (hu' : ∀ t ∈ Icc 0 S, ∀ x, waveOp u t x + F (u t x) = 0) :
    ∀ t ∈ Icc 0 S, ∀ x, R + t < ‖x‖ → u t x = 0 := by
  intro t ht x hx
  have hball : ∀ y, ‖y - x‖ < ‖x‖ - R → R < ‖y‖ := fun y hy => by
    have h2 := norm_sub_norm_le x y
    rw [norm_sub_rev] at h2
    linarith
  exact eq_of_data_eq (v := fun _ _ => 0) hF hu contDiff_const (x₀ := x) (R := ‖x‖ - R) (S := S)
    (fun y hy => h0 y (hball y hy))
    (fun y hy => ⟨0, h1 y (hball y hy), hasDerivAt_const _ _⟩) (fun s hs y _ => hu' s hs y)
    (fun s _ y _ => by rw [waveOp_zero, hF0, add_zero]) t ht x (by simp; linarith)

end TruthMines.WaveCauchy
