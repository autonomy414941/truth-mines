import TruthMines.WaveComparison.TwoSidedBlowup

/-!
# Comparison with functions of time

A solution of `|u_tt - Δu| ≤ q(t) |u|` in a backward light cone is bounded by a multiple of any
positive increasing supersolution `z'' ≥ q z` of the corresponding ordinary differential equation.
-/

open MeasureTheory Set TruthMines.Core.OrthogonalHaar
open scoped Laplacian

namespace TruthMines.WaveComparison

variable {u : ℝ → E3 → ℝ} {J : Set ℝ}

/-- Comparison with a function `z` of time only: if `u_tt - Δu ≤ z''` on the backward light cone,
then `u - z` at the tip is at most the cone average of `u - z` at the base. -/
theorem le_add_coneMean_sub (hJ : IsOpen J)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (J ×ˢ univ)) {t₀ ρ : ℝ} {x₀ : E3}
    (hρ : 0 ≤ ρ) (hI : ∀ r ∈ Icc 0 ρ, t₀ - r ∈ J) {z z' z'' : ℝ → ℝ}
    (hz : ∀ t ∈ J, HasDerivAt z (z' t) t) (hz' : ∀ t ∈ J, HasDerivAt z' (z'' t) t)
    (hB : ∀ r ∈ Ioo 0 ρ, ∀ g : Orth 3,
      waveOp u (t₀ - r) (x₀ + r • frame g 0) ≤ z'' (t₀ - r)) :
    u t₀ x₀ ≤ z t₀ + coneMean u t₀ x₀ ρ - (z (t₀ - ρ) + ρ * z' (t₀ - ρ)) := by
  have hder : ∀ r ∈ Icc 0 ρ, HasDerivAt
      (fun a => coneMean u t₀ x₀ a - (z (t₀ - a) + a * z' (t₀ - a)))
      (-(r * ∫ g, waveOp u (t₀ - r) (x₀ + r • frame g 0) ∂(orthHaar 3)) + r * z'' (t₀ - r)) r := by
    intro r hr
    have hs : HasDerivAt (fun a : ℝ => t₀ - a) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub t₀
    have h1 : HasDerivAt (fun a => z (t₀ - a)) (z' (t₀ - r) * -1) r :=
      HasDerivAt.comp r (h₂ := z) (h := fun a => t₀ - a) (hz _ (hI r hr)) hs
    have h2 : HasDerivAt (fun a => z' (t₀ - a)) (z'' (t₀ - r) * -1) r :=
      HasDerivAt.comp r (h₂ := z') (h := fun a => t₀ - a) (hz' _ (hI r hr)) hs
    have h3 := (hasDerivAt_coneMean hJ hu t₀ x₀ (hI r hr)).sub (h1.add ((hasDerivAt_id r).mul h2))
    refine h3.congr_deriv ?_
    simp only [id]
    ring
  have hmono : MonotoneOn (fun a => coneMean u t₀ x₀ a - (z (t₀ - a) + a * z' (t₀ - a)))
      (Icc 0 ρ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ)
      (fun r hr => (hder r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hder r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => ?_)
    have hr' := interior_subset hr
    rw [interior_Icc] at hr
    rw [(hder r hr').deriv]
    have hc : Continuous (fun g : Orth 3 => waveOp u (t₀ - r) (x₀ + r • frame g 0)) :=
      (continuous_waveOp hJ hu (hI r hr')).comp
        (continuous_const.add ((continuous_frame 0).const_smul r))
    have hint : ∫ g, waveOp u (t₀ - r) (x₀ + r • frame g 0) ∂(orthHaar 3) ≤ z'' (t₀ - r) := by
      have h := integral_mono (integrable_of_continuous hc) (integrable_const (z'' (t₀ - r)))
        (hB r hr)
      simpa using h
    nlinarith [mul_le_mul_of_nonneg_left hint hr'.1]
  have h := hmono (left_mem_Icc.2 hρ) (right_mem_Icc.2 hρ) hρ
  simp only [coneMean_zero, sub_zero, zero_mul, add_zero] at h
  linarith

theorem backwardRegion_mono {t₁ t₂ T δ : ℝ} {y : E3} (h : t₁ ≤ t₂) :
    backwardRegion t₂ T δ y ⊆ backwardRegion t₁ T δ y :=
  fun _ hz => ⟨⟨h.trans hz.1.1, hz.1.2⟩, hz.2⟩

/-- The backward light cone of a point of the region stays in the region. -/
theorem mem_backwardRegion_of_cone {t₁ T δ t₀ r : ℝ} {y x₀ : E3}
    (h₀ : (t₀, x₀) ∈ backwardRegion t₁ T δ y) (hr : 0 ≤ r) (hr₁ : t₁ ≤ t₀ - r) (g : Orth 3) :
    (t₀ - r, x₀ + r • frame g 0) ∈ backwardRegion t₁ T δ y := by
  obtain ⟨ht, hx⟩ := h₀
  simp only at ht hx
  refine ⟨⟨hr₁, by simp only; linarith [ht.2]⟩, ?_⟩
  simp only
  have h1 : x₀ + r • frame g 0 - y = (x₀ - y) + r • frame g 0 := by abel
  have h2 : ‖(x₀ - y) + r • frame g 0‖ ≤ ‖x₀ - y‖ + ‖r • frame g 0‖ := norm_add_le _ _
  rw [norm_smul, norm_frame, mul_one, Real.norm_of_nonneg hr] at h2
  rw [h1]
  linarith

/-- **Linear comparison in a backward light cone.** If `|u_tt - Δu| ≤ q |u|` in the region and `z`
is a positive function of time with `z' (t₁) > 0` and `q z ≤ z''`, then `|u|` is bounded by a
multiple of `z` in the region. -/
theorem exists_abs_le_mul {T t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 T)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (Ioo 0 T ×ˢ univ)) (y : E3) (δ : ℝ)
    {q z z' z'' : ℝ → ℝ} (hq0 : ∀ t ∈ Ico t₁ T, 0 ≤ q t)
    (hq : ∀ w ∈ backwardRegion t₁ T δ y, |waveOp u w.1 w.2| ≤ q w.1 * |u w.1 w.2|)
    (hz : ∀ t ∈ Ioo 0 T, HasDerivAt z (z' t) t) (hz' : ∀ t ∈ Ioo 0 T, HasDerivAt z' (z'' t) t)
    (hzpos : ∀ t ∈ Ico t₁ T, 0 < z t) (hz'pos : 0 < z' t₁)
    (hsuper : ∀ t ∈ Ico t₁ T, q t * z t ≤ z'' t) :
    ∃ L, 0 < L ∧ ∀ w ∈ backwardRegion t₁ T δ y, |u w.1 w.2| ≤ L * z w.1 := by
  obtain ⟨M₁, hM₁, hb₁⟩ := exists_coneMean_bound isOpen_Ioo hu ht₁ y (T - t₁ + δ)
  obtain ⟨M₂, hM₂, hb₂⟩ :=
    exists_coneMean_bound (u := fun s x => -u s x) isOpen_Ioo hu.neg ht₁ y (T - t₁ + δ)
  have hz1 : 0 < z t₁ := hzpos t₁ ⟨le_rfl, ht₁.2⟩
  have hM : 0 ≤ M₁ + M₂ := add_nonneg hM₁ hM₂
  set L := (M₁ + M₂ + 1) * (1 / z t₁ + 1 / z' t₁) with hL
  have hLpos : 0 < L := by positivity
  have hL1 : M₁ + M₂ < L * z t₁ := by
    have : L * z t₁ = (M₁ + M₂ + 1) + (M₁ + M₂ + 1) * (z t₁ / z' t₁) := by
      rw [hL]; field_simp
    rw [this]
    have : 0 < (M₁ + M₂ + 1) * (z t₁ / z' t₁) := by positivity
    linarith
  have hL2 : M₁ + M₂ ≤ L * z' t₁ := by
    have : L * z' t₁ = (M₁ + M₂ + 1) * (z' t₁ / z t₁) + (M₁ + M₂ + 1) := by
      rw [hL]; field_simp
    rw [this]
    have : 0 < (M₁ + M₂ + 1) * (z' t₁ / z t₁) := by positivity
    linarith
  refine ⟨L, hLpos, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨t₀, x₀⟩, hw₀, hlt₀⟩ := hcon
  -- the compact set of contact points up to time `t₀`
  have hcu : ContinuousOn (fun w : ℝ × E3 => |u w.1 w.2|)
      (Icc t₁ t₀ ×ˢ Metric.closedBall y (T - t₁ + δ)) := by
    refine (hu.continuousOn.mono ?_).abs
    exact prod_mono (fun s hs => ⟨ht₁.1.trans_le hs.1, hs.2.trans_lt hw₀.1.2⟩) (subset_univ _)
  have hcz : ContinuousOn (fun w : ℝ × E3 => L * z w.1)
      (Icc t₁ t₀ ×ˢ Metric.closedBall y (T - t₁ + δ)) := by
    refine continuousOn_const.mul (ContinuousOn.comp (t := Icc t₁ t₀) (fun s hs => ?_)
      continuous_fst.continuousOn (fun w hw => hw.1))
    exact (hz s ⟨ht₁.1.trans_le hs.1, hs.2.trans_lt hw₀.1.2⟩).continuousAt.continuousWithinAt
  have hbox : IsCompact (Icc t₁ t₀ ×ˢ Metric.closedBall y (T - t₁ + δ)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK1 : IsCompact ((Icc t₁ t₀ ×ˢ Metric.closedBall y (T - t₁ + δ)) ∩
      (fun w : ℝ × E3 => |u w.1 w.2| - L * z w.1) ⁻¹' Ici 0) :=
    hbox.of_isClosed_subset
      ((hcu.sub hcz).preimage_isClosed_of_isClosed hbox.isClosed isClosed_Ici) inter_subset_left
  have hcl : IsClosed {w : ℝ × E3 | ‖w.2 - y‖ ≤ T - w.1 + δ} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hK := hK1.inter_right hcl
  have hne : (((Icc t₁ t₀ ×ˢ Metric.closedBall y (T - t₁ + δ)) ∩
      (fun w : ℝ × E3 => |u w.1 w.2| - L * z w.1) ⁻¹' Ici 0) ∩
      {w : ℝ × E3 | ‖w.2 - y‖ ≤ T - w.1 + δ}).Nonempty := by
    refine ⟨(t₀, x₀), ⟨⟨⟨hw₀.1.1, le_rfl⟩, ?_⟩, ?_⟩, hw₀.2⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := hw₀.2
      have h2 := hw₀.1.1
      simp only at h1 h2 ⊢
      linarith
    · exact sub_nonneg.2 hlt₀.le
  obtain ⟨⟨t, x⟩, hmem, hmin⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
  obtain ⟨⟨⟨htI, -⟩, hge⟩, hxr'⟩ := hmem
  simp only at htI
  have hxr : ‖x - y‖ ≤ T - t + δ := hxr'
  have htT : t < T := htI.2.trans_lt hw₀.1.2
  have hwt : (t, x) ∈ backwardRegion t₁ T δ y := ⟨⟨htI.1, htT⟩, hxr⟩
  have hge' : L * z t ≤ |u t x| := sub_nonneg.1 hge
  -- before time `t` there is no contact
  have hbefore : ∀ w ∈ backwardRegion t₁ T δ y, w.1 < t → |u w.1 w.2| < L * z w.1 := by
    intro w hw hwt'
    by_contra hcon
    have hle : t ≤ w.1 := hmin (a := w) ⟨⟨⟨⟨hw.1.1, hwt'.le.trans htI.2⟩, by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [hw.2, hw.1.1]⟩, sub_nonneg.2 (not_lt.1 hcon)⟩, hw.2⟩
    exact absurd hwt' (not_lt.2 hle)
  have hρ : 0 ≤ t - t₁ := sub_nonneg.2 htI.1
  have hIn : ∀ r ∈ Icc 0 (t - t₁), t - r ∈ Ioo 0 T := fun r hr =>
    ⟨by linarith [hr.2, ht₁.1], by linarith [hr.1]⟩
  have hbd : ∀ r ∈ Ioo 0 (t - t₁), ∀ g : Orth 3,
      |waveOp u (t - r) (x + r • frame g 0)| ≤ L * z'' (t - r) := by
    intro r hr g
    have hw := mem_backwardRegion_of_cone hwt hr.1.le (by linarith [hr.2]) g
    have h1 := hq _ hw
    have h2 := hbefore _ hw (by simp only; linarith [hr.1])
    simp only at h1 h2
    have h3 := hq0 (t - r) hw.1
    have h4 := hsuper (t - r) hw.1
    calc |waveOp u (t - r) (x + r • frame g 0)|
        ≤ q (t - r) * |u (t - r) (x + r • frame g 0)| := h1
      _ ≤ q (t - r) * (L * z (t - r)) := mul_le_mul_of_nonneg_left h2.le h3
      _ = L * (q (t - r) * z (t - r)) := by ring
      _ ≤ L * z'' (t - r) := mul_le_mul_of_nonneg_left h4 hLpos.le
  have hLz : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => L * z s) (L * z' s) s := fun s hs =>
    (hz s hs).const_mul L
  have hLz' : ∀ s ∈ Ioo 0 T, HasDerivAt (fun s => L * z' s) (L * z'' s) s := fun s hs =>
    (hz' s hs).const_mul L
  have hbase : t - (t - t₁) = t₁ := by ring
  have hbase' : t₁ + (t - t₁) = t := by ring
  have hRx : ‖x - y‖ + (t - t₁) ≤ T - t₁ + δ := by linarith
  have hup := le_add_coneMean_sub isOpen_Ioo hu (x₀ := x) hρ hIn hLz hLz'
    (fun r hr g => (le_abs_self _).trans (hbd r hr g))
  have hdown := le_add_coneMean_sub (u := fun s x => -u s x) isOpen_Ioo hu.neg (x₀ := x) hρ hIn
    hLz hLz' (fun r hr g => by
      rw [waveOp_neg]
      exact (neg_le_abs _).trans (hbd r hr g))
  have hc1 := hb₁ x (t - t₁) hρ hRx
  have hc2 := hb₂ x (t - t₁) hρ hRx
  rw [hbase'] at hc1 hc2
  simp only [hbase] at hup hdown
  have hstrict : (M₁ + M₂) * (1 + (t - t₁)) < L * z t₁ + (t - t₁) * (L * z' t₁) := by
    nlinarith [mul_le_mul_of_nonneg_left hL2 hρ]
  have h1 : M₁ * (1 + (t - t₁)) ≤ (M₁ + M₂) * (1 + (t - t₁)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h2 : M₂ * (1 + (t - t₁)) ≤ (M₁ + M₂) * (1 + (t - t₁)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have habs : |u t x| < L * z t := abs_lt.2 ⟨by linarith, by linarith⟩
  exact absurd hge' (not_le.2 habs)

end TruthMines.WaveComparison
