import TruthMines.BoussinesqPlaneBlowup.EnergyStability
import TruthMines.BoussinesqPlaneBlowup.Interpolation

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
      lipschitz_fderiv_θ := h.lipschitz_fderiv_θ.imp fun _ hC t ht => hC t (ho ht)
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

/-- **Cascade criterion.** Consider a sequence of approximate solutions whose data converge in
`L²` to `(u₀, θ₀)` and whose residuals tend to zero in `L²`, both faster than the fourth power of
the Hessian bounds of the stage densities. If the stage density gradients are unbounded at times
before `T`, then no regular solution on `[0, T]` starts from `(u₀, θ₀)`. The stages need not live
up to time `T`. -/
theorem cascade_blowup {u₀ : Plane → Plane} {θ₀ : Plane → ℝ}
    {U f : ℕ → ℝ → Plane → Plane} {Θ P g : ℕ → ℝ → Plane → ℝ} {S t : ℕ → ℝ} {x : ℕ → Plane}
    {K ρ : ℕ → ℝ} (hreg : ∀ j, IsApproximateSolution (S j) (U j) (Θ j) (P j) (f j) (g j))
    (hρ : ∀ j, 0 ≤ ρ j)
    (hres : ∀ j, ∀ s ∈ Ioo 0 (S j), Integrable (residualDensity (f j) (g j) s) ∧
      ∫ x, residualDensity (f j) (g j) s x ≤ ρ j)
    (ht : ∀ j, t j ∈ Ioo 0 (S j)) (htT : ∀ j, t j < T) (hK : ∀ j, 0 ≤ K j)
    (hLip : ∀ j x y, ‖fderiv ℝ (Θ j (t j)) x - fderiv ℝ (Θ j (t j)) y‖ ≤ K j * ‖x - y‖)
    (hdata : Tendsto (fun j => (1 + K j) ^ 4 *
      ((∫ x, (‖U j 0 x - u₀ x‖ ^ 2 + (Θ j 0 x - θ₀ x) ^ 2)) + ρ j)) atTop (𝓝 0))
    (hgrow : Tendsto (fun j => ‖fderiv ℝ (Θ j (t j)) (x j)‖) atTop atTop) :
    ¬∃ (v : ℝ → Plane → Plane) (φ q : ℝ → Plane → ℝ),
      IsRegularSolution T v φ q ∧ v 0 = u₀ ∧ φ 0 = θ₀ := by
  rintro ⟨v, φ, q, hv, rfl, rfl⟩
  obtain ⟨A, hA⟩ := hv.bound_fderiv_u
  obtain ⟨B, hB⟩ := hv.bound_fderiv_θ
  obtain ⟨N, hN⟩ := hv.lipschitz_fderiv_θ
  set L := max 0 (max A B) with hLdef
  have hL : 0 ≤ L := le_max_left _ _
  have hAL : A ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hBL : B ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  set D : ℕ → ℝ := fun j => (∫ x, energyDensity (U j) v (Θ j) φ 0 x) + ρ j with hD
  set E := Real.exp ((2 + 3 * L) * T) with hE
  -- the density gradients of the stages stay within a bounded distance of those of `φ`
  have hkey : ∀ j, ‖fderiv ℝ (Θ j (t j)) (x j) - fderiv ℝ (φ (t j)) (x j)‖ ^ 6 ≤
      1366 * (1 + (N : ℝ)) ^ 4 * E * ((1 + K j) ^ 4 * D j) := by
    intro j
    set τ := min (S j) T with hτ
    have hjτ : t j ∈ Ioo 0 τ := ⟨(ht j).1, lt_min (ht j).2 (htT j)⟩
    have hjT : t j ∈ Ioo 0 T := ⟨(ht j).1, htT j⟩
    have h₁ := (hreg j).mono (min_le_left (S j) T)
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
    have hfd : ∀ y, fderiv ℝ (fun y => Θ j (t j) y - φ (t j) y) y =
        fderiv ℝ (Θ j (t j)) y - fderiv ℝ (φ (t j)) y := fun y =>
      ((hΘ.differentiable one_ne_zero y).hasFDerivAt.sub
        (hφ.differentiable one_ne_zero y).hasFDerivAt).fderiv
    have hle : ∀ y, (Θ j (t j) y - φ (t j) y) ^ 2 ≤ energyDensity (U j) v (Θ j) φ (t j) y :=
      fun y => le_add_of_nonneg_left (by positivity)
    have hint : Integrable fun y => (Θ j (t j) y - φ (t j) y) ^ 2 :=
      hei.mono' ((hΘ.continuous.sub hφ.continuous).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (by positivity)]; exact hle y)
    have hKN : (0 : ℝ) < (1 + K j) * (1 + N) := by
      have := hK j; positivity
    have h := norm_fderiv_pow_six_le (g := fun y => Θ j (t j) y - φ (t j) y)
      (K := (1 + K j) * (1 + N))
      ((hΘ.differentiable one_ne_zero).sub (hφ.differentiable one_ne_zero)) hKN
      (fun y z => by
        rw [hfd, hfd, sub_sub_sub_comm]
        have h1 := hLip j y z
        have h2 : ‖fderiv ℝ (φ (t j)) y - fderiv ℝ (φ (t j)) z‖ ≤ N * ‖y - z‖ := by
          simpa [dist_eq_norm] using (hN (t j) hjT).dist_le_mul y z
        calc _ ≤ K j * ‖y - z‖ + N * ‖y - z‖ := (norm_sub_le _ _).trans (add_le_add h1 h2)
          _ = (K j + N) * ‖y - z‖ := by ring
          _ ≤ (1 + K j) * (1 + N) * ‖y - z‖ := by
              gcongr; nlinarith [mul_nonneg (hK j) N.coe_nonneg]) hint (x j)
    rw [hfd] at h
    have hD0 : 0 ≤ D j := add_nonneg (integral_nonneg (energyDensity_nonneg 0)) (hρ j)
    calc _ ≤ 1366 * ((1 + K j) * (1 + N)) ^ 4 * ∫ y, (Θ j (t j) y - φ (t j) y) ^ 2 := h
      _ ≤ 1366 * ((1 + K j) * (1 + N)) ^ 4 * (E * D j) := by
          gcongr
          refine (integral_mono hint hei hle).trans (hst.trans ?_)
          have : Real.exp ((2 + 3 * L) * t j) ≤ E := by
            rw [hE]; gcongr; exact (htT j).le
          exact mul_le_mul_of_nonneg_right this hD0
      _ = _ := by ring
  have hzero : Tendsto (fun j => 1366 * (1 + (N : ℝ)) ^ 4 * E * ((1 + K j) ^ 4 * D j)) atTop
      (𝓝 0) := by
    have h := hdata.const_mul (1366 * (1 + (N : ℝ)) ^ 4 * E)
    rw [mul_zero] at h
    exact h
  have hsmall : ∀ᶠ j in atTop,
      1366 * (1 + (N : ℝ)) ^ 4 * E * ((1 + K j) ^ 4 * D j) < 1 := hzero.eventually_lt_const one_pos
  obtain ⟨j, hj1, hj2⟩ := (hsmall.and (hgrow.eventually_ge_atTop (L + 2))).exists
  have h6 := (hkey j).trans_lt hj1
  have h7 : ‖fderiv ℝ (Θ j (t j)) (x j) - fderiv ℝ (φ (t j)) (x j)‖ < 1 := by
    by_contra hcon
    exact absurd (one_le_pow₀ (n := 6) (not_lt.mp hcon)) (not_le.mpr h6)
  have h8 : ‖fderiv ℝ (φ (t j)) (x j)‖ ≤ L := (hB (t j) ⟨(ht j).1, htT j⟩ (x j)).trans hBL
  have h9 := norm_sub_norm_le (fderiv ℝ (Θ j (t j)) (x j)) (fderiv ℝ (φ (t j)) (x j))
  linarith

end TruthMines.BoussinesqPlaneBlowup
