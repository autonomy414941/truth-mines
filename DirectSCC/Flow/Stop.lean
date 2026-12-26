module

public import DirectSCC.Flow.NoFocal

/-! # Vanishing first derivative of the radial variation -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ} {v w : E}

lemma model_stop {F : E → E}
    (hsm : ContDiffAt ℝ ∞ F (t • v)) (h0 : fderiv ℝ F (t • v) w = 0)
    (hz : fderiv ℝ (fderiv ℝ F) (t • v) v w = 0) :
    deriv (fun s : ℝ => s • (fderiv ℝ F (s • v) w)) t = 0 := by
  let u : ℝ → E := fun a => a • v
  have hl : HasDerivAt u v t := by
    simpa using (hasDerivAt_id' t).smul_const v
  have hf := hsm.of_le (show 2 ≤ (∞ : WithTop ℕ∞) by simp)
  have hd' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 := hd'.hasFDerivAt.comp_hasDerivAt t hl
  have hb : HasDerivAt (fun s : ℝ => fderiv ℝ F (s • v) w) 0 t := by
    have hh := h2.clm_apply (hasDerivAt_const t w)
    rw [map_zero,add_zero,hz] at hh
    exact hh
  have hD := (hasDerivAt_id' t).smul hb
  rw [h0,smul_zero,smul_zero,add_zero] at hD
  exact hD.deriv

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
