module

public import DirectSCC.Flow.Hess

/-! # The Hessian test in the chart of a future endpoint -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma second_covector {F : E → E} {C : E → E →L[ℝ] ℝ} {H : E → ℝ} {p : E}
    (hc : DifferentiableAt ℝ C p)
    (hf : DifferentiableAt ℝ (fderiv ℝ F) p)
    (hz : C p = 0) (hm : IsLocalMax H p)
    (hh : ∀ᶠ z in 𝓝 p, HasFDerivAt H ((C z).comp (fderiv ℝ F z)) z)
    (w : E) : (fderiv ℝ C p w) (fderiv ℝ F p w) ≤ 0 := by
  let e (s : ℝ) := p + s • w
  have he (s : ℝ) : HasDerivAt e w s := by
    simpa only [e,one_smul] using ((hasDerivAt_id' s).smul_const w).const_add p
  have ep : e 0 = p := by simp [e]
  have ht : Tendsto e (𝓝 0) (𝓝 p) := ep ▸ (he 0).continuousAt
  have hm₀ : IsLocalMax (H ∘ e) 0 := by
    change ∀ᶠ s in 𝓝 (0:ℝ), H (e s) ≤ H (e 0)
    rw [ep]
    exact ht.eventually hm
  let d (s : ℝ) := C (e s) (fderiv ℝ F (e s) w)
  have hd : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (H ∘ e) (d s) s :=
    (ht.eventually hh).mono fun s hs => hs.comp_hasDerivAt s (he s)
  refine second_nonpos hm₀ hd ?_
  have h1 := hc.hasFDerivAt.comp_hasDerivAt_of_eq 0 (he 0) ep.symm
  have h2 := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (he 0) ep.symm
  simpa only [comp_apply,ep,hz, zero_apply, add_zero] using
    h1.clm_apply (h2.clm_apply (hasDerivAt_const (0:ℝ) w))

/-- At any radial degeneracy the mixed part of the covector variation
vanishes in the radial variation direction. -/
lemma mixed_zero {v w : E} {t : ℝ} {F : E → E} {C : E → E →L[ℝ] ℝ} {H : E → ℝ}
    (hc : ContDiffAt ℝ 2 C (t • v))
    (hf : ContDiffAt ℝ 2 F (t • v))
    (hz : ∀ᶠ s in 𝓝 t, C (s • v) = 0)
    (hm : ∀ᶠ s in 𝓝 t, IsLocalMax H (s • v))
    (hh : ∀ᶠ z in 𝓝 (t • v), HasFDerivAt H ((C z).comp (fderiv ℝ F z)) z)
    (hk : fderiv ℝ F (t • v) w = 0) :
    fderiv ℝ C (t • v) w (fderiv ℝ (fderiv ℝ F) (t • v) v w) = 0 := by
  let u (s : ℝ) := s • v
  have hu : HasDerivAt u v t := by simpa using (hasDerivAt_id' t).smul_const v
  have ht : Tendsto u (𝓝 t) (𝓝 (t • v)) := hu.continuousAt
  have ha : ∀ᶠ s in 𝓝 t, fderiv ℝ C (u s) w (fderiv ℝ F (u s) w) ≤ 0 := by
    filter_upwards [hz,hm, ht.eventually (hc.eventually (by simp)),
      ht.eventually (hf.eventually (by simp)), ht.eventually hh.eventually_nhds] with s hs hs' h1 h2 h3
    exact second_covector (h1.differentiableAt (by norm_num))
      ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)) hs hs' h3 w
  have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt t hu
  have h2 := hd'.hasFDerivAt.comp_hasDerivAt t hu
  have h3 := h2.clm_apply (hasDerivAt_const t w)
  rw [map_zero,add_zero] at h3
  exact stationary_pair (C := fun s => fderiv ℝ C (u s) w) (J := fun s => fderiv ℝ F (u s) w)
    ha (h1.clm_apply (hasDerivAt_const t w)).differentiableAt h3 hk

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
