import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TruthMines.InhomogeneousLandauCoulomb.LpProduction
import TruthMines.InhomogeneousLandauCoulomb.SimilarityFlow

/-!
# Growth of `∬ f^p` along solutions, and the size of a Type I core

For classical solutions of the inhomogeneous Landau--Coulomb equation with `f ≤ S(t)`,
`∬ f(t₂)^p ≤ ∬ f(t₁)^p · exp (θ ∫ S)`, `θ = (p-1)³/(p+1)²`, `p ≥ 3`.
Dropping the diffusion would give `p - 1` in place of `θ`. If `f ≤ C/(T-t)`, the phase space volume
of `{f ≥ c/(T-t)}` is at most a constant times `(T-t)^{p - θC}`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

variable {k : ℝ}

/-- Phase space measure. -/
abbrev phase : Measure (V × V) := (volume : Measure V).prod volume

/-- Derivative along a characteristic. -/
lemma IsClassicalSolutionOn.hasDerivAt_characteristic {I : Set ℝ} {f : ℝ → V → V → ℝ}
    (hf : IsClassicalSolutionOn I f)
    (hd : ∀ t ∈ interior I, ∀ x v,
      DifferentiableAt ℝ (fun q : ℝ × V × V => f q.1 q.2.1 q.2.2) (t, x, v))
    {t : ℝ} (ht : t ∈ interior I) (x v : V) :
    HasDerivAt (fun s => f s (x + s • v) v) (collision (f t (x + t • v)) v) t := by
  set F : ℝ × V × V → ℝ := fun q => f q.1 q.2.1 q.2.2 with hF
  set y := x + t • v with hy
  have hD := (hd t ht y v).hasFDerivAt
  have hcurve : HasDerivAt (fun s : ℝ => (s, x + s • v, v)) ((1 : ℝ), v, (0 : V)) t := by
    have h1 : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact (hasDerivAt_id t).prodMk (h1.prodMk (hasDerivAt_const t v))
  have h2 : HasDerivAt (fun s => f s (x + s • v) v) (fderiv ℝ F (t, y, v) (1, v, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (l := F) (f := fun s : ℝ => (s, x + s • v, v)) t hD hcurve
  have ht' : deriv (fun s => f s y v) t = fderiv ℝ F (t, y, v) (1, 0, 0) := by
    have h3 : HasDerivAt (fun s : ℝ => (s, y, v)) ((1 : ℝ), (0 : V), (0 : V)) t :=
      (hasDerivAt_id t).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_const t v))
    exact (HasFDerivAt.comp_hasDerivAt (l := F) (f := fun s : ℝ => (s, y, v)) t hD h3).deriv
  have hx' : fderiv ℝ (fun y => f t y v) y v = fderiv ℝ F (t, y, v) (0, v, 0) := by
    have h3 : HasDerivAt (fun s : ℝ => (t, y + s • v, v)) ((0 : ℝ), v, (0 : V)) 0 := by
      have h4 : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      exact (hasDerivAt_const 0 t).prodMk (h4.prodMk (hasDerivAt_const 0 v))
    have h5 : HasDerivAt (fun s : ℝ => f t (y + s • v) v) (fderiv ℝ F (t, y, v) (0, v, 0)) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (l := F) (f := fun s : ℝ => (t, y + s • v, v)) 0 ?_ h3
      simpa using hD
    have h6 : HasDerivAt (fun s : ℝ => f t (y + s • v) v) (fderiv ℝ (fun y => f t y v) y v) 0 := by
      have h7 : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      refine HasFDerivAt.comp_hasDerivAt (l := fun y => f t y v) (f := fun s : ℝ => y + s • v) 0 ?_ h7
      simpa using (hf.diff_x t ht y v).hasFDerivAt
    exact h6.unique h5
  refine h2.congr_deriv ?_
  rw [← hf.eqn t ht y v, ht', hx', ← map_add]
  simp

lemma integral_shear (c : ℝ) (H : V × V → ℝ) :
    ∫ z : V × V, H (z.1 + c • z.2, z.2) ∂phase = ∫ z, H z ∂phase := by
  have he : MeasurableEmbedding (fun z : V × V => (z.1 + c • z.2, z.2)) := by
    refine ((Homeomorph.mk (⟨fun z => (z.1 + c • z.2, z.2), fun z => (z.1 - c • z.2, z.2),
      fun z => by simp, fun z => by simp⟩ : V × V ≃ V × V) (by fun_prop)
      (by fun_prop))).measurableEmbedding
  exact (measurePreserving_shear c).integral_comp he H

lemma integrable_shear (c : ℝ) {H : V × V → ℝ} (hH : Integrable H phase) :
    Integrable (fun z : V × V => H (z.1 + c • z.2, z.2)) phase :=
  (measurePreserving_shear c).integrable_comp_of_integrable hH

/-- Data for the growth estimate on the time interval `[t₁, t₂]`. -/
structure GrowthData (k p T : ℝ) (f : ℝ → V → V → ℝ) (S : ℝ → ℝ) (t₁ t₂ : ℝ) : Prop where
  sol : IsClassicalSolutionOn (Ioo 0 T) f
  pos : ∀ t ∈ Ioo 0 T, ∀ x v, 0 < f t x v
  diff : ∀ t ∈ Ioo 0 T, ∀ x v,
    DifferentiableAt ℝ (fun q : ℝ × V × V => f q.1 q.2.1 q.2.2) (t, x, v)
  decays : ∀ t ∈ Ioo 0 T, ∀ x, Decays k (f t x)
  le_sup : ∀ t ∈ Ioo 0 T, ∀ x v, f t x v ≤ S t
  cont_sup : ContinuousOn S (Ioo 0 T)
  time : Icc t₁ t₂ ⊆ Ioo 0 T
  int_pow : ∀ t ∈ Icc t₁ t₂, Integrable (fun z : V × V => f t z.1 z.2 ^ p) phase
  int_slab : Integrable (fun q : ℝ × V × V =>
    collision (f q.1 q.2.1) q.2.2 * f q.1 q.2.1 q.2.2 ^ (p - 1))
    ((volume.restrict (Ioc t₁ t₂)).prod phase)

/-- `∬ f^p` changes by the time integral of the collision production. -/
lemma GrowthData.integral_identity {p T t₁ t₂ : ℝ} {f : ℝ → V → V → ℝ} {S : ℝ → ℝ}
    (h : GrowthData k p T f S t₁ t₂) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    ∫ z : V × V, f t z.1 z.2 ^ p ∂phase = (∫ z : V × V, f t₁ z.1 z.2 ^ p ∂phase)
      + ∫ s in t₁..t, p * ∫ z : V × V, collision (f s z.1) z.2 * f s z.1 z.2 ^ (p - 1) ∂phase := by
  set H : ℝ × V × V → ℝ := fun q =>
    collision (f q.1 q.2.1) q.2.2 * f q.1 q.2.1 q.2.2 ^ (p - 1) with hH
  have h1 : t₁ ∈ Icc t₁ t₂ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsl : Integrable H ((volume.restrict (Ioc t₁ t)).prod phase) :=
    h.int_slab.mono_measure (Measure.prod_mono (Measure.restrict_mono
      (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl)
  have mp : MeasurePreserving (fun q : ℝ × V × V => (q.1, (q.2.1 + q.1 • q.2.2, q.2.2)))
      ((volume.restrict (Ioc t₁ t)).prod phase) ((volume.restrict (Ioc t₁ t)).prod phase) :=
    (MeasurePreserving.id (volume.restrict (Ioc t₁ t))).skew_product
      (g := fun s (z : V × V) => (z.1 + s • z.2, z.2)) (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun s => (measurePreserving_shear s).map_eq)
  have hch : Integrable (fun q : ℝ × V × V => H (q.1, (q.2.1 + q.1 • q.2.2, q.2.2)))
      ((volume.restrict (Ioc t₁ t)).prod phase) := mp.integrable_comp_of_integrable hsl
  have hint : interior (Ioo (0 : ℝ) T) = Ioo 0 T := isOpen_Ioo.interior_eq
  have hmem : ∀ s ∈ uIcc t₁ t, s ∈ Ioo 0 T := by
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact h.time ⟨hs.1, hs.2.trans ht.2⟩
  have hftc : ∀ᵐ z : V × V ∂phase, ∫ s in Ioc t₁ t, H (s, (z.1 + s • z.2, z.2))
      = p⁻¹ * (f t (z.1 + t • z.2) z.2 ^ p - f t₁ (z.1 + t₁ • z.2) z.2 ^ p) ∨ p = 0 := by
    filter_upwards [hch.swap.prod_right_ae] with z hz
    rcases eq_or_ne p 0 with hp0 | hp0
    · exact Or.inr hp0
    left
    have hder : ∀ s ∈ uIcc t₁ t, HasDerivAt (fun s => p⁻¹ * f s (z.1 + s • z.2) z.2 ^ p)
        (H (s, (z.1 + s • z.2, z.2))) s := by
      intro s hs
      have h2 := h.sol.hasDerivAt_characteristic (by rw [hint]; exact h.diff)
        (by rw [hint]; exact hmem s hs) z.1 z.2
      have h3 := (h2.rpow_const (p := p)
        (Or.inl (h.pos s (hmem s hs) _ _).ne')).const_mul p⁻¹
      refine h3.congr_deriv ?_
      simp only [hH]; field_simp
    have hii : IntervalIntegrable (fun s => H (s, (z.1 + s • z.2, z.2))) volume t₁ t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hz
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hii
    rw [intervalIntegral.integral_of_le ht.1] at h4
    rw [h4]; ring
  have i0 := integrable_shear t (h.int_pow t ht)
  have i1 := integrable_shear t₁ (h.int_pow t₁ h1)
  have hswap : ∫ z : V × V, (∫ s in Ioc t₁ t, H (s, (z.1 + s • z.2, z.2))) ∂phase
      = ∫ s in Ioc t₁ t, ∫ z : V × V, H (s, z) ∂phase := by
    rw [← integral_integral_swap (f := fun (s : ℝ) (z : V × V) => H (s, (z.1 + s • z.2, z.2))) hch]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    exact integral_shear s fun z => H (s, z)
  rcases eq_or_ne p 0 with hp0 | hp0
  · subst hp0; simp
  have h5 : ∫ z : V × V, (∫ s in Ioc t₁ t, H (s, (z.1 + s • z.2, z.2))) ∂phase
      = p⁻¹ * ((∫ z : V × V, f t z.1 z.2 ^ p ∂phase) - ∫ z : V × V, f t₁ z.1 z.2 ^ p ∂phase) := by
    rw [integral_congr_ae (hftc.mono fun z hz => hz.resolve_right hp0), integral_const_mul,
      integral_sub i0 i1, integral_shear t fun z => f t z.1 z.2 ^ p,
      integral_shear t₁ fun z => f t₁ z.1 z.2 ^ p]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1, ← hswap, h5]
  field_simp
  ring

/-- **Growth of `∬ f^p`.** -/
theorem GrowthData.lp_growth (hk : 3 < k) {p T t₁ t₂ : ℝ} (hp : 3 ≤ p) (h12 : t₁ ≤ t₂)
    {f : ℝ → V → V → ℝ} {S : ℝ → ℝ} (h : GrowthData k p T f S t₁ t₂) :
    ∫ z : V × V, f t₂ z.1 z.2 ^ p ∂phase ≤ (∫ z : V × V, f t₁ z.1 z.2 ^ p ∂phase)
      * Real.exp ((p - 1) ^ 3 / (p + 1) ^ 2 * ∫ s in t₁..t₂, S s) := by
  set E : ℝ → ℝ := fun t => ∫ z : V × V, f t z.1 z.2 ^ p ∂phase with hE
  set R : ℝ → ℝ := fun s =>
    p * ∫ z : V × V, collision (f s z.1) z.2 * f s z.1 z.2 ^ (p - 1) ∂phase with hR
  set θ := (p - 1) ^ 3 / (p + 1) ^ 2 with hθ
  have hp0 : 0 < p := by linarith
  have hθ0 : 0 ≤ θ := by
    have : 0 ≤ p - 1 := by linarith
    positivity
  have hid : ∀ t ∈ Icc t₁ t₂, E t = E t₁ + ∫ s in t₁..t, R s := fun t ht => h.integral_identity ht
  have hE0 : ∀ t ∈ Icc t₁ t₂, 0 ≤ E t := fun t ht =>
    integral_nonneg fun z => Real.rpow_nonneg (h.pos t (h.time ht) _ _).le p
  have hS0 : ∀ t ∈ Icc t₁ t₂, 0 ≤ S t := fun t ht =>
    (h.pos t (h.time ht) 0 0).le.trans (h.le_sup t (h.time ht) 0 0)
  have hRi : IntegrableOn R (Ioc t₁ t₂) := h.int_slab.integral_prod_left.const_mul p
  have hRii : IntervalIntegrable R volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mpr hRi
  have hEc : ContinuousOn E (Icc t₁ t₂) := by
    have h1 : ContinuousOn (fun t => E t₁ + ∫ s in t₁..t, R s) (Icc t₁ t₂) := by
      have h2 := intervalIntegral.continuousOn_primitive_interval' hRii left_mem_uIcc
      rw [uIcc_of_le h12] at h2
      exact continuousOn_const.add h2
    exact h1.congr hid
  have hSc : ContinuousOn S (Icc t₁ t₂) := h.cont_sup.mono h.time
  -- the collision production at almost every time
  have hRle : ∀ᵐ s ∂volume.restrict (Ioc t₁ t₂), R s ≤ θ * S s * E s := by
    filter_upwards [h.int_slab.prod_right_ae, ae_restrict_mem measurableSet_Ioc] with s hs hs'
    have hsI : s ∈ Icc t₁ t₂ := ⟨hs'.1.le, hs'.2⟩
    have hsT := h.time hsI
    have hpos := h.pos s hsT
    have hi := h.int_pow s hsI
    have hle : ∀ x v, f s x v ^ (p + 1) ≤ S s * f s x v ^ p := by
      intro x v
      rw [Real.rpow_add_one (hpos x v).ne', mul_comm]
      exact mul_le_mul_of_nonneg_right (h.le_sup s hsT x v) (Real.rpow_nonneg (hpos x v).le p)
    have hi1 : Integrable (fun z : V × V => f s z.1 z.2 ^ (p + 1)) phase := by
      have hm : AEStronglyMeasurable (fun z : V × V => f s z.1 z.2 ^ (p + 1)) phase := by
        have h2 := (hi.aestronglyMeasurable.aemeasurable.pow_const ((p + 1) / p)).aestronglyMeasurable
        refine h2.congr (ae_of_all _ fun z => ?_)
        simp only
        rw [← Real.rpow_mul (hpos _ _).le]; congr 1; field_simp
      refine (hi.const_mul (S s)).mono' hm (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hpos z.1 z.2).le _)]
      exact hle z.1 z.2
    set c := (p - 1) ^ 3 / (p * (p + 1) ^ 2) with hc
    have hc0 : 0 ≤ c := by
      have : 0 ≤ p - 1 := by linarith
      positivity
    have h3 : ∫ z : V × V, collision (f s z.1) z.2 * f s z.1 z.2 ^ (p - 1) ∂phase
        ≤ c * (S s * E s) := by
      calc _ = ∫ y, ∫ w, collision (f s y) w * f s y w ^ (p - 1) := integral_prod _ hs
        _ ≤ ∫ y, c * ∫ w, f s y w ^ (p + 1) :=
            integral_mono hs.integral_prod_left (hi1.integral_prod_left.const_mul c)
              fun y => integral_collision_rpow_le hk (h.decays s hsT y) (hpos y) hp
        _ = c * ∫ z : V × V, f s z.1 z.2 ^ (p + 1) ∂phase := by
            rw [integral_const_mul, integral_prod _ hi1]
        _ ≤ c * ∫ z : V × V, S s * f s z.1 z.2 ^ p ∂phase :=
            mul_le_mul_of_nonneg_left (integral_mono hi1 (hi.const_mul _) fun z => hle z.1 z.2) hc0
        _ = _ := by rw [integral_const_mul]
    calc R s ≤ p * (c * (S s * E s)) := mul_le_mul_of_nonneg_left h3 hp0.le
      _ = _ := by rw [hc, hθ]; field_simp
  -- Gronwall
  have hgc : ContinuousOn (fun s => θ * S s * E s) (Icc t₁ t₂) :=
    (continuousOn_const.mul hSc).mul hEc
  set U : ℝ → ℝ := fun t => E t₁ + ∫ s in t₁..t, θ * S s * E s with hU
  have hEU : ∀ t ∈ Icc t₁ t₂, E t ≤ U t := by
    intro t ht
    rw [hid t ht, hU]
    refine add_le_add le_rfl ?_
    have hsub : Ioc t₁ t ⊆ Ioc t₁ t₂ := Ioc_subset_Ioc_right ht.2
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_mono_ae (hRi.mono_set hsub)
      ((hgc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_set hsub)
      (ae_mono (Measure.restrict_mono hsub le_rfl) hRle)
  set W : ℝ → ℝ := fun t => U t * Real.exp (-(θ * ∫ s in t₁..t, S s)) with hW
  have hii : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc t₁ t₂) → ∀ t ∈ Ioo t₁ t₂,
      HasDerivAt (fun t => ∫ s in t₁..t, g s) (g t) t := by
    intro g hg t ht
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_
      (hg.continuousAt (Icc_mem_nhds ht.1 ht.2))
    · exact (hg.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)
        ).intervalIntegrable
    · exact (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hWd : ∀ t ∈ Ioo t₁ t₂, HasDerivAt W ((θ * S t * E t - θ * S t * U t)
      * Real.exp (-(θ * ∫ s in t₁..t, S s))) t := by
    intro t ht
    have a1 := (hii hgc t ht).const_add (E t₁)
    have a2 := (((hii hSc t ht).const_mul θ).neg).exp
    refine (a1.mul a2).congr_deriv ?_
    simp only [hU, Pi.neg_apply]
    ring
  have hWc : ContinuousOn W (Icc t₁ t₂) := by
    have a : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc t₁ t₂) →
        ContinuousOn (fun t => ∫ s in t₁..t, g s) (Icc t₁ t₂) := by
      intro g hg
      have hg' : IntervalIntegrable g volume t₁ t₂ :=
        (by rwa [uIcc_of_le h12] : ContinuousOn g (uIcc t₁ t₂)).intervalIntegrable
      have h2 := intervalIntegral.continuousOn_primitive_interval' hg' left_mem_uIcc
      rwa [uIcc_of_le h12] at h2
    exact (continuousOn_const.add (a hgc)).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (a hSc)).neg)
  have hanti : AntitoneOn W (Icc t₁ t₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hWc ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hWd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have htI := Ioo_subset_Icc_self ht
      rw [(hWd t ht).deriv]
      have h2 := mul_le_mul_of_nonneg_left (hEU t htI) (mul_nonneg hθ0 (hS0 t htI))
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hfin := hanti (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12) h12
  have hW1 : W t₁ = E t₁ := by simp [hW, hU]
  rw [hW1] at hfin
  have h9 : U t₂ ≤ E t₁ * Real.exp (θ * ∫ s in t₁..t₂, S s) := by
    simp only [hW, Real.exp_neg] at hfin
    rwa [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hfin
  exact (hEU t₂ (right_mem_Icc.mpr h12)).trans h9

/-- **Size of a Type I core.** If `f ≤ C/(T-t)`, then the phase space volume of `{f ≥ c/(T-t)}` is
at most a constant times `(T-t)^{p - (p-1)³/(p+1)² C}`, for every `p ≥ 3`. -/
theorem GrowthData.typeOne_core (hk : 3 < k) {p T t₁ t₂ C c : ℝ} (hp : 3 ≤ p) (h12 : t₁ ≤ t₂)
    (hc : 0 < c) {f : ℝ → V → V → ℝ} (h : GrowthData k p T f (fun t => C / (T - t)) t₁ t₂) :
    phase.real {z : V × V | c / (T - t₂) ≤ f t₂ z.1 z.2}
      ≤ (∫ z : V × V, f t₁ z.1 z.2 ^ p ∂phase) * c ^ (-p)
        * (T - t₁) ^ ((p - 1) ^ 3 / (p + 1) ^ 2 * C)
        * (T - t₂) ^ (p - (p - 1) ^ 3 / (p + 1) ^ 2 * C) := by
  set θ := (p - 1) ^ 3 / (p + 1) ^ 2
  have hτ1 : 0 < T - t₁ := by have := (h.time (left_mem_Icc.mpr h12)).2; linarith
  have hτ2 : 0 < T - t₂ := by have := (h.time (right_mem_Icc.mpr h12)).2; linarith
  have hp0 : 0 < p := by linarith
  have hg := h.lp_growth hk hp h12
  set E₁ := ∫ z : V × V, f t₁ z.1 z.2 ^ p ∂phase
  have hS : ∫ s in t₁..t₂, C / (T - s) = C * (Real.log (T - t₁) - Real.log (T - t₂)) := by
    have hder : ∀ s ∈ uIcc t₁ t₂, HasDerivAt (fun s => -(C * Real.log (T - s))) (C / (T - s)) s := by
      intro s hs
      rw [uIcc_of_le h12] at hs
      have hs' : 0 < T - s := by linarith [hs.2]
      have h2 := (((hasDerivAt_id s).const_sub T).log hs'.ne').const_mul C |>.neg
      refine h2.congr_deriv ?_
      simp only [id]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((h.cont_sup.mono (by rw [uIcc_of_le h12]; exact h.time)).intervalIntegrable)]
    ring
  have hexp : Real.exp (θ * ∫ s in t₁..t₂, C / (T - s))
      = (T - t₁) ^ (θ * C) * (T - t₂) ^ (-(θ * C)) := by
    rw [hS, Real.rpow_def_of_pos hτ1, Real.rpow_def_of_pos hτ2, ← Real.exp_add]
    congr 1; ring
  rw [hexp] at hg
  have hpos := h.pos t₂ (h.time (right_mem_Icc.mpr h12))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := phase)
    (f := fun z : V × V => f t₂ z.1 z.2 ^ p)
    (ae_of_all _ fun z => Real.rpow_nonneg (hpos z.1 z.2).le p)
    (h.int_pow t₂ (right_mem_Icc.mpr h12)) ((c / (T - t₂)) ^ p)
  have hset : {z : V × V | (c / (T - t₂)) ^ p ≤ f t₂ z.1 z.2 ^ p}
      = {z : V × V | c / (T - t₂) ≤ f t₂ z.1 z.2} := by
    ext z
    exact Real.rpow_le_rpow_iff (by positivity) (hpos z.1 z.2).le hp0
  rw [hset] at hmarkov
  have hL : 0 < (c / (T - t₂)) ^ p := by positivity
  have h3 := hmarkov.trans hg
  rw [mul_comm, ← le_div_iff₀ hL] at h3
  refine h3.trans_eq ?_
  rw [Real.div_rpow hc.le hτ2.le, Real.rpow_neg hc.le, sub_eq_add_neg p, Real.rpow_add hτ2]
  field_simp

end TruthMines.LandauCoulomb
