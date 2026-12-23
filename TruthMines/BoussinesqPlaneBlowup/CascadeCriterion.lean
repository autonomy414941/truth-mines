import TruthMines.BoussinesqPlaneBlowup.EnergyStability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Uniqueness, and blowup from a cascade of approximate solutions

`cascade_blowup` reduces blowup on the plane to a family of approximate solutions with small
residuals. It needs neither an existence theory nor compactness of the family.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ T : ℝ} {u v : ℝ → Plane → Plane} {θ p φ q : ℝ → Plane → ℝ}

/-- Restriction of a regular solution to a shorter time interval. -/
theorem IsRegularSolution.mono (h : IsRegularSolution T u θ p) (hτ : τ ≤ T) :
    IsRegularSolution τ u θ p := by
  have hc : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ
  have ho : Ioo 0 τ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hτ
  exact
    { continuousOn_u := h.continuousOn_u.mono (prod_mono hc subset_rfl)
      continuousOn_θ := h.continuousOn_θ.mono (prod_mono hc subset_rfl)
      contDiffOn_u := h.contDiffOn_u.mono (prod_mono ho subset_rfl)
      contDiffOn_θ := h.contDiffOn_θ.mono (prod_mono ho subset_rfl)
      contDiff_p := fun t ht => h.contDiff_p t (ho ht)
      bound_u := h.bound_u.imp fun _ hC t ht => hC t (hc ht)
      bound_fderiv_u := h.bound_fderiv_u.imp fun _ hC t ht => hC t (ho ht)
      bound_fderiv_θ := h.bound_fderiv_θ.imp fun _ hC t ht => hC t (ho ht)
      energy := h.energy.imp fun _ hC t ht => hC t (hc ht)
      pressure := h.pressure.imp fun _ hC t ht => hC t (ho ht)
      div_free := fun t ht => h.div_free t (ho ht)
      momentum := fun t ht => h.momentum t (ho ht)
      transport := fun t ht => h.transport t (ho ht) }

/-- **Uniqueness.** Two finite-energy regular solutions with the same data agree. -/
theorem IsRegularSolution.unique (h₁ : IsRegularSolution τ u θ p)
    (h₂ : IsRegularSolution τ v φ q) (hu : u 0 = v 0) (hθ : θ 0 = φ 0) {t : ℝ}
    (ht : t ∈ Icc 0 τ) : u t = v t ∧ θ t = φ t := by
  obtain ⟨A, hA⟩ := h₂.bound_fderiv_u
  obtain ⟨B, hB⟩ := h₂.bound_fderiv_θ
  have hz : ∫ x, energyDensity u v θ φ 0 x = 0 := by simp [energyDensity, hu, hθ]
  have hr0 : ∀ s, residualDensity (0 : ℝ → Plane → Plane) (0 : ℝ → Plane → ℝ) s = fun _ => 0 :=
    fun s => funext fun x => by simp [residualDensity]
  have h := energy_stability h₁.isApproximateSolution h₂ le_rfl
    (fun s _ => by rw [hr0 s]; exact ⟨integrable_zero _ _ _, by simp⟩)
    (L := max 0 (max A B)) (le_max_left _ _)
    (fun s hs x => (hA s hs x).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun s hs x => (hB s hs x).trans ((le_max_right _ _).trans (le_max_right _ _))) ht
  rw [hz, add_zero, mul_zero] at h
  obtain ⟨M, -, hM⟩ := exists_energy_bound h₁.isApproximateSolution h₂
  have h0 : ∫ x, energyDensity u v θ φ t x = 0 :=
    le_antisymm h (integral_nonneg (energyDensity_nonneg t))
  have hae := (integral_eq_zero_iff_of_nonneg (energyDensity_nonneg t) (hM t ht).1).mp h0
  have heq : energyDensity u v θ φ t = 0 :=
    (continuous_energyDensity h₁.isApproximateSolution h₂ ht).ae_eq_iff_eq volume continuous_zero |>.mp hae
  have hx : ∀ x, u t x = v t x ∧ θ t x = φ t x := fun x => by
    have h1 : ‖u t x - v t x‖ ^ 2 + (θ t x - φ t x) ^ 2 = 0 := congrFun heq x
    have h2 : ‖u t x - v t x‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg (θ t x - φ t x), sq_nonneg ‖u t x - v t x‖]
    have h3 : (θ t x - φ t x) ^ 2 = 0 := by
      nlinarith [sq_nonneg (θ t x - φ t x), sq_nonneg ‖u t x - v t x‖]
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)),
      sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)⟩
  exact ⟨funext fun x => (hx x).1, funext fun x => (hx x).2⟩

/-- Restriction of an approximate solution to a shorter time interval. -/
theorem IsApproximateSolution.mono {f : ℝ → Plane → Plane} {g : ℝ → Plane → ℝ}
    (h : IsApproximateSolution T u θ p f g) (hτ : τ ≤ T) :
    IsApproximateSolution τ u θ p f g := by
  have hc : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ
  have ho : Ioo 0 τ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hτ
  exact
    { continuousOn_u := h.continuousOn_u.mono (prod_mono hc subset_rfl)
      continuousOn_θ := h.continuousOn_θ.mono (prod_mono hc subset_rfl)
      contDiffOn_u := h.contDiffOn_u.mono (prod_mono ho subset_rfl)
      contDiffOn_θ := h.contDiffOn_θ.mono (prod_mono ho subset_rfl)
      contDiff_p := fun t ht => h.contDiff_p t (ho ht)
      bound_u := h.bound_u.imp fun _ hC t ht => hC t (hc ht)
      energy := h.energy.imp fun _ hC t ht => hC t (hc ht)
      pressure := h.pressure.imp fun _ hC t ht => hC t (ho ht)
      div_free := fun t ht => h.div_free t (ho ht)
      momentum := fun t ht => h.momentum t (ho ht)
      transport := fun t ht => h.transport t (ho ht) }

/-- A function whose increments over a small ball are large is far in `L²` from every function with
a small Lipschitz constant. -/
theorem increment_sq_le {a b : Plane → ℝ} (hb : Differentiable ℝ b) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ b x‖ ≤ L) (hint : Integrable fun x => (a x - b x) ^ 2) {x e : Plane}
    (he : ‖e‖ ≤ 1) {r G : ℝ} (hr : 0 < r) (hG : L ≤ G)
    (hinc : ∀ y ∈ Metric.ball x r, r * G ≤ |a (y + r • e) - a y|) :
    (G - L) ^ 2 * r ^ 4 ≤ 2 * ∫ y, (a y - b y) ^ 2 := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL x)
  have hint' : Integrable fun y => (a (y + r • e) - b (y + r • e)) ^ 2 :=
    hint.comp_add_right (r • e)
  have hpt : ∀ y ∈ Metric.ball x r, (r * (G - L)) ^ 2 ≤
      2 * (a (y + r • e) - b (y + r • e)) ^ 2 + 2 * (a y - b y) ^ 2 := by
    intro y hy
    have h1 : |b (y + r • e) - b y| ≤ L * r := by
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => hb z)
        (fun z _ => hL z) convex_univ (mem_univ y) (mem_univ (y + r • e))
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, Real.norm_eq_abs] at h
      calc _ ≤ L * (r * ‖e‖) := h
        _ ≤ L * (r * 1) := by gcongr
        _ = L * r := by ring
    have h2 : r * (G - L) ≤ |a (y + r • e) - b (y + r • e)| + |a y - b y| := by
      have h3 : a (y + r • e) - a y = (a (y + r • e) - b (y + r • e)) +
        (b (y + r • e) - b y) - (a y - b y) := by ring
      have h4 := hinc y hy
      rw [h3] at h4
      have h5 := (abs_sub ((a (y + r • e) - b (y + r • e)) + (b (y + r • e) - b y))
        (a y - b y)).trans (add_le_add_left (abs_add_le _ _) _)
      nlinarith
    have h0 : 0 ≤ r * (G - L) := mul_nonneg hr.le (sub_nonneg.mpr hG)
    calc _ ≤ (|a (y + r • e) - b (y + r • e)| + |a y - b y|) ^ 2 := pow_le_pow_left₀ h0 h2 2
      _ ≤ _ := by
          rw [← sq_abs (a (y + r • e) - b (y + r • e)), ← sq_abs (a y - b y)]
          nlinarith [sq_nonneg (|a (y + r • e) - b (y + r • e)| - |a y - b y|)]
  have hvol : volume.real (Metric.ball x r) = r ^ 2 * Real.pi := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hs : Integrable fun y =>
      2 * (a (y + r • e) - b (y + r • e)) ^ 2 + 2 * (a y - b y) ^ 2 :=
    (hint'.const_mul 2).add (hint.const_mul 2)
  have h1 := setIntegral_ge_of_const_le (μ := (volume : Measure Plane)) measurableSet_ball
    measure_ball_lt_top.ne hpt hs.integrableOn
  have h2 := h1.trans (setIntegral_le_integral hs
    (Eventually.of_forall fun y => by positivity))
  rw [integral_add (hint'.const_mul 2) (hint.const_mul 2), integral_const_mul, integral_const_mul,
    integral_add_right_eq_self (fun y => (a y - b y) ^ 2) (r • e), hvol, smul_eq_mul] at h2
  have h3 : (0 : ℝ) ≤ ∫ y, (a y - b y) ^ 2 := integral_nonneg fun y => sq_nonneg _
  have h4 : (G - L) ^ 2 * r ^ 4 * 3 ≤ (r * (G - L)) ^ 2 * (r ^ 2 * Real.pi) := by
    have : (r * (G - L)) ^ 2 * (r ^ 2 * Real.pi) = (G - L) ^ 2 * r ^ 4 * Real.pi := by ring
    rw [this]; gcongr; exact Real.pi_gt_three.le
  linarith

/-- **Cascade criterion.** Consider a sequence of approximate solutions such that, at a time
`t j < T`, the density of stage `j` has increments of slope at least `G j` over a ball of radius
`r j`, with `G j → ∞`. Suppose the data converge in `L²` to `(u₀, θ₀)` and the residuals tend to
zero in `L²`, both faster than `(r j) ^ 4`. Then no regular solution on `[0, T]` starts from
`(u₀, θ₀)`. The stages need not live up to time `T`. -/
theorem cascade_blowup {u₀ : Plane → Plane} {θ₀ : Plane → ℝ}
    {U f : ℕ → ℝ → Plane → Plane} {Θ P g : ℕ → ℝ → Plane → ℝ} {S t : ℕ → ℝ} {x e : ℕ → Plane}
    {r G ρ : ℕ → ℝ} (hsol : ∀ j, IsApproximateSolution (S j) (U j) (Θ j) (P j) (f j) (g j))
    (hρ : ∀ j, 0 ≤ ρ j)
    (hres : ∀ j, ∀ s ∈ Ioo 0 (S j), Integrable (residualDensity (f j) (g j) s) ∧
      ∫ x, residualDensity (f j) (g j) s x ≤ ρ j)
    (ht : ∀ j, t j ∈ Ioo 0 (S j)) (htT : ∀ j, t j < T) (hr : ∀ j, 0 < r j) (he : ∀ j, ‖e j‖ ≤ 1)
    (hinc : ∀ j, ∀ y ∈ Metric.ball (x j) (r j),
      r j * G j ≤ |Θ j (t j) (y + r j • e j) - Θ j (t j) y|)
    (hG : Tendsto G atTop atTop)
    (hdata : Tendsto (fun j => ((r j) ^ 4)⁻¹ *
      ((∫ x, (‖U j 0 x - u₀ x‖ ^ 2 + (Θ j 0 x - θ₀ x) ^ 2)) + ρ j)) atTop (𝓝 0)) :
    ¬∃ (v : ℝ → Plane → Plane) (φ q : ℝ → Plane → ℝ),
      IsRegularSolution T v φ q ∧ v 0 = u₀ ∧ φ 0 = θ₀ := by
  rintro ⟨v, φ, q, hv, rfl, rfl⟩
  obtain ⟨A, hA⟩ := hv.bound_fderiv_u
  obtain ⟨B, hB⟩ := hv.bound_fderiv_θ
  set L := max 0 (max A B) with hLdef
  have hL : 0 ≤ L := le_max_left _ _
  have hAL : A ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hBL : B ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  set D : ℕ → ℝ := fun j => (∫ x, energyDensity (U j) v (Θ j) φ 0 x) + ρ j with hD
  set E := Real.exp ((2 + 3 * L) * T) with hE
  have hkey : ∀ j, L ≤ G j → (G j - L) ^ 2 ≤ 2 * E * (((r j) ^ 4)⁻¹ * D j) := by
    intro j hGj
    set τ := min (S j) T with hτ
    have hjτ : t j ∈ Ioo 0 τ := ⟨(ht j).1, lt_min (ht j).2 (htT j)⟩
    have h₁ := (hsol j).mono (min_le_left (S j) T)
    have h₂ := hv.mono (min_le_right (S j) T)
    have hst := energy_stability h₁ h₂ (hρ j)
      (fun s hs => hres j s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩) hL
      (fun s hs y => (hA s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩ y).trans hAL)
      (fun s hs y => (hB s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩ y).trans hBL)
      (Ioo_subset_Icc_self hjτ)
    obtain ⟨M, -, hM⟩ := exists_energy_bound h₁ h₂
    have hei := (hM (t j) (Ioo_subset_Icc_self hjτ)).1
    have hΘ := contDiff_slice h₁.contDiffOn_θ hjτ
    have hφ := contDiff_slice h₂.contDiffOn_θ hjτ
    have hle : ∀ y, (Θ j (t j) y - φ (t j) y) ^ 2 ≤ energyDensity (U j) v (Θ j) φ (t j) y :=
      fun y => le_add_of_nonneg_left (by positivity)
    have hint : Integrable fun y => (Θ j (t j) y - φ (t j) y) ^ 2 :=
      hei.mono' ((hΘ.continuous.sub hφ.continuous).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (by positivity)]; exact hle y)
    have h := increment_sq_le (hφ.differentiable one_ne_zero)
      (fun y => (hB (t j) ⟨(ht j).1, htT j⟩ y).trans hBL) hint (he j) (hr j) hGj (hinc j)
    have hD0 : 0 ≤ D j := add_nonneg (integral_nonneg (energyDensity_nonneg 0)) (hρ j)
    have h5 : ∫ y, (Θ j (t j) y - φ (t j) y) ^ 2 ≤ E * D j := by
      refine (integral_mono hint hei hle).trans (hst.trans ?_)
      have : Real.exp ((2 + 3 * L) * t j) ≤ E := by
        rw [hE]; gcongr; exact (htT j).le
      exact mul_le_mul_of_nonneg_right this hD0
    have hr4 : 0 < (r j) ^ 4 := pow_pos (hr j) 4
    calc (G j - L) ^ 2 = (G j - L) ^ 2 * (r j) ^ 4 * ((r j) ^ 4)⁻¹ :=
          (mul_inv_cancel_right₀ hr4.ne' _).symm
      _ ≤ 2 * (E * D j) * ((r j) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left h5 two_pos.le))
            (inv_nonneg.mpr hr4.le)
      _ = _ := by ring
  have hzero : Tendsto (fun j => 2 * E * (((r j) ^ 4)⁻¹ * D j)) atTop (𝓝 0) := by
    have h := hdata.const_mul (2 * E)
    rw [mul_zero] at h
    exact h
  obtain ⟨j, hj1, hj2⟩ :=
    ((hzero.eventually_lt_const one_pos).and (hG.eventually_ge_atTop (L + 1))).exists
  have h6 := (hkey j (by linarith)).trans_lt hj1
  nlinarith

end TruthMines.BoussinesqPlaneBlowup
