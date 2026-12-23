import TruthMines.WaveComparison.Slices

/-!
# Kirchhoff's formula in differential form and a comparison principle

For `u` of class `C²` on `J × ℝ³` the average over the sphere of radius `r` of
`u + r (u_t + ∂_e u)` on the backward light cone of `(t₀, x₀)` has derivative
`-r ⨍ (u_tt - Δu)`. Consequently an upper bound for `u_tt - Δu` on the cone gives an upper bound for
`u (t₀, x₀)` in terms of the data at an earlier time.
-/

open MeasureTheory Set TruthMines.Core.OrthogonalHaar
open scoped Laplacian

namespace TruthMines.WaveComparison

/-- The wave operator `u_tt - Δu` in three space dimensions. -/
noncomputable def waveOp (u : ℝ → E3 → ℝ) (t : ℝ) (x : E3) : ℝ :=
  iteratedDeriv 2 (fun s => u s x) t - Δ (u t) x

section Smooth

variable {u : ℝ → E3 → ℝ} {J : Set ℝ}

/-- The average over rotations of `u + r (u_t + ∂_e u)` on the backward light cone. -/
noncomputable def coneMean (u : ℝ → E3 → ℝ) (t₀ : ℝ) (x₀ : E3) (r : ℝ) : ℝ :=
  ∫ g, coneQ (fun z => u z.1 z.2) (fderiv ℝ (fun z : ℝ × E3 => u z.1 z.2)) t₀ x₀ r g ∂(orthHaar 3)

theorem coneMean_zero (u : ℝ → E3 → ℝ) (t₀ : ℝ) (x₀ : E3) : coneMean u t₀ x₀ 0 = u t₀ x₀ := by
  simp [coneMean, coneQ_zero]

theorem contDiff_slice (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (J ×ˢ univ)) {t : ℝ}
    (ht : t ∈ J) : ContDiff ℝ 2 (u t) := by
  rw [← contDiffOn_univ]
  exact hu.comp (f := fun y : E3 => (t, y)) (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun y _ => ⟨ht, mem_univ _⟩)

/-- Differentiability, continuity and symmetry of the first two space-time derivatives. -/
theorem jet_facts (hJ : IsOpen J)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (J ×ˢ univ)) :
    (∀ z ∈ J ×ˢ (univ : Set E3), HasFDerivAt (fun z : ℝ × E3 => u z.1 z.2)
      (fderiv ℝ (fun z : ℝ × E3 => u z.1 z.2) z) z) ∧
    (∀ z ∈ J ×ˢ (univ : Set E3), HasFDerivAt (fderiv ℝ (fun z : ℝ × E3 => u z.1 z.2))
      (fderiv ℝ (fderiv ℝ (fun z : ℝ × E3 => u z.1 z.2)) z) z) ∧
    ContinuousOn (fderiv ℝ (fderiv ℝ (fun z : ℝ × E3 => u z.1 z.2))) (J ×ˢ univ) ∧
    ∀ z ∈ J ×ˢ (univ : Set E3), ∀ v w,
      fderiv ℝ (fderiv ℝ (fun z : ℝ × E3 => u z.1 z.2)) z v w
        = fderiv ℝ (fderiv ℝ (fun z : ℝ × E3 => u z.1 z.2)) z w v := by
  have hΩ : IsOpen (J ×ˢ (univ : Set E3)) := hJ.prod isOpen_univ
  have hat : ∀ z ∈ J ×ˢ (univ : Set E3), ContDiffAt ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) z :=
    fun z hz => hu.contDiffAt (hΩ.mem_nhds hz)
  have hD1 : ContDiffOn ℝ 1 (fderiv ℝ (fun z : ℝ × E3 => u z.1 z.2)) (J ×ˢ univ) :=
    hu.fderiv_of_isOpen hΩ (by norm_num)
  exact ⟨fun z hz => ((hat z hz).differentiableAt (by norm_num)).hasFDerivAt,
    fun z hz => ((hD1.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt,
    hD1.continuousOn_fderiv_of_isOpen hΩ (by norm_num),
    fun z hz v w => (hat z hz).isSymmSndFDerivAt (by simp) v w⟩

/-- At a fixed time the second time derivative is continuous in space. -/
theorem continuous_iteratedDeriv_two (hJ : IsOpen J)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (J ×ˢ univ)) {t : ℝ} (ht : t ∈ J) :
    Continuous (fun y : E3 => iteratedDeriv 2 (fun s => u s y) t) := by
  obtain ⟨hU, hD, hD₂c, -⟩ := jet_facts hJ hu
  rw [funext fun y : E3 => iteratedDeriv_two_slice hJ hU hD ht y]
  have hpt : Continuous (fun y : E3 => ((t, y) : ℝ × E3)) := continuous_const.prodMk continuous_id
  exact ((hD₂c.comp_continuous hpt fun y => ⟨ht, mem_univ _⟩).clm_apply
    continuous_const).clm_apply continuous_const

/-- At a fixed time the Laplacian is continuous in space. -/
theorem continuous_laplacian_slice
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (J ×ˢ univ)) {t : ℝ} (ht : t ∈ J) :
    Continuous (Δ (u t)) := by
  have hDs : ContDiff ℝ 1 (fderiv ℝ (u t)) := (contDiff_slice hu ht).fderiv_right (by norm_num)
  have c2 : ∀ v : E3, Continuous (fun y : E3 => fderiv ℝ (fderiv ℝ (u t)) y v v) := fun v =>
    ((hDs.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply continuous_const
  rw [funext fun y : E3 => laplacian_eq_frame (u t) y 1]
  exact ((c2 _).add (c2 _)).add (c2 _)

/-- At a fixed time the wave operator is continuous in space. -/
theorem continuous_waveOp (hJ : IsOpen J)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (J ×ˢ univ)) {t : ℝ} (ht : t ∈ J) :
    Continuous (waveOp u t) :=
  (continuous_iteratedDeriv_two hJ hu ht).sub (continuous_laplacian_slice hu ht)

/-- **Kirchhoff's formula in differential form.** -/
theorem hasDerivAt_coneMean (hJ : IsOpen J)
    (hu : ContDiffOn ℝ 2 (fun z : ℝ × E3 => u z.1 z.2) (J ×ˢ univ)) (t₀ : ℝ) (x₀ : E3) {r : ℝ}
    (hr : t₀ - r ∈ J) :
    HasDerivAt (coneMean u t₀ x₀)
      (-(r * ∫ g, waveOp u (t₀ - r) (x₀ + r • frame g 0) ∂(orthHaar 3))) r := by
  obtain ⟨hU, hD, hD₂c, hsymm⟩ := jet_facts hJ hu
  have hmain := hasDerivAt_integral_coneQ hJ hU hD hsymm hD₂c t₀ x₀ hr
  refine hmain.congr_deriv ?_
  have hslice := contDiff_slice hu hr
  have key := integral_radial_eq_integral_laplacian hslice x₀ r
  -- integrability of the two parts
  have hxc : Continuous (fun g : Orth 3 => x₀ + r • frame g 0) :=
    continuous_const.add ((continuous_frame 0).const_smul r)
  have hDs : ContDiff ℝ 1 (fderiv ℝ (u (t₀ - r))) := hslice.fderiv_right (by norm_num)
  have c1 : Continuous (fun g : Orth 3 =>
      fderiv ℝ (u (t₀ - r)) (x₀ + r • frame g 0) (frame g 0)) :=
    (hDs.continuous.comp hxc).clm_apply (continuous_frame 0)
  have c2 : Continuous (fun g : Orth 3 =>
      fderiv ℝ (fderiv ℝ (u (t₀ - r))) (x₀ + r • frame g 0) (frame g 0) (frame g 0)) :=
    (((hDs.continuous_fderiv (by norm_num)).comp hxc).clm_apply
      (continuous_frame 0)).clm_apply (continuous_frame 0)
  have i1 : Integrable (fun g : Orth 3 =>
      2 * fderiv ℝ (u (t₀ - r)) (x₀ + r • frame g 0) (frame g 0)
      + r * fderiv ℝ (fderiv ℝ (u (t₀ - r))) (x₀ + r • frame g 0) (frame g 0) (frame g 0))
      (orthHaar 3) := integrable_of_continuous ((c1.const_mul 2).add (c2.const_mul r))
  have i2 : Integrable (fun g : Orth 3 =>
      r * iteratedDeriv 2 (fun s => u s (x₀ + r • frame g 0)) (t₀ - r)) (orthHaar 3) :=
    integrable_of_continuous (((continuous_iteratedDeriv_two hJ hu hr).comp hxc).const_mul r)
  have i3 : Integrable (fun g : Orth 3 => r * Δ (u (t₀ - r)) (x₀ + r • frame g 0)) (orthHaar 3) :=
    integrable_of_continuous (((continuous_laplacian_slice hu hr).comp hxc).const_mul r)
  have hQ : (fun g : Orth 3 => coneQDeriv (fderiv ℝ (fun z : ℝ × E3 => u z.1 z.2))
      (fderiv ℝ (fderiv ℝ (fun z : ℝ × E3 => u z.1 z.2))) t₀ x₀ r g) = fun g =>
      (2 * fderiv ℝ (u (t₀ - r)) (x₀ + r • frame g 0) (frame g 0)
      + r * fderiv ℝ (fderiv ℝ (u (t₀ - r))) (x₀ + r • frame g 0) (frame g 0) (frame g 0))
      - r * iteratedDeriv 2 (fun s => u s (x₀ + r • frame g 0)) (t₀ - r) := by
    funext g
    rw [fderiv_slice hU hr, fderiv_fderiv_slice hU hD hr, iteratedDeriv_two_slice hJ hU hD hr]
    simp only [coneQDeriv, conePt]
    ring
  rw [hQ, integral_sub i1 i2, key, ← integral_sub i3 i2, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [waveOp]
  ring

end Smooth

end TruthMines.WaveComparison
