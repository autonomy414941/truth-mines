module

public import TruthMines.Results.SphericalSlicing.Slice

/-!
# Turning the two axes inside their plane
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open TruthMines.PhaseOverlap.Frame

local notation "η" => NormedSpace.normalize

def lift (p : E × E) (w : ℂ) : E := w.re • p.1 + w.im • p.2

def spin (p : E × E) (w : ℂ) : E × E :=
  (lift p (η w), lift p (η w * Complex.I))

lemma inner_lift (p : E × E) (x : E) (w : ℂ) : ⟪x,lift p w⟫ = ⟪raw p x,w⟫ := by
  simp [lift, inner_add_right, real_inner_smul_right, Complex.inner]

lemma raw_lift {p : E × E} (hp : Good p) (w : ℂ) : raw p (lift p w) = w := by
  have hh : ⟪p.2,p.1⟫ = 0 := by rw [real_inner_comm, hp.2.2]
  apply Complex.ext <;> simp [lift, inner_add_left, real_inner_smul_left,
    hp.1, hp.2.1, hp.2.2, hh]

lemma norm_lift {p : E × E} (hp : Good p) (w : ℂ) : ‖lift p w‖ = ‖w‖ := by
  have h := inner_lift p (lift p w) w
  rw [raw_lift hp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma spin_good {p : E × E} (hp : Good p) {w : ℂ} (hw : w ≠ 0) : Good (spin p w) := by
  have hn := NormedSpace.norm_normalize hw
  refine ⟨(norm_lift hp _).trans hn, ?_, ?_⟩
  · rw [spin, norm_lift hp, norm_mul, Complex.norm_I, hn, mul_one]
  rw [spin, inner_lift, raw_lift hp]
  simp [Complex.inner]
  ring

lemma lift_spin (p : E × E) (w q : ℂ) : lift (spin p w) q = lift p (η w * q) := by
  simp only [spin, lift, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  module

lemma spin_act (u : E ≃ₗᵢ[ℝ] E) (p : E × E) (w : ℂ) :
    spin (act u p) w = act u (spin p w) := by
  simp [act, spin, lift]

lemma lift_smul (p : E × E) (w : ℂ) (r : ℝ) : lift p (r • w) = r • lift p w := by
  simp [lift, smul_add, smul_smul]

lemma sign_normalize (x y : E) : Real.sign ⟪η x,y⟫ = Real.sign ⟪x,y⟫ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [NormedSpace.normalize, real_inner_smul_left, sign_scale (by positivity)]

lemma hemi_lift (p : E × E) (w : ℂ) (x : sphere (0:E) 1) :
    hemi (lift p w) x = Real.sign ⟪slice p x,w⟫ := by
  rw [hemi, inner_lift, slice, sign_normalize]

lemma hemi_normalize (g : E) (x : sphere (0:E) 1) : hemi (η g) x = hemi g x := by
  rw [hemi, hemi, real_inner_comm, sign_normalize, real_inner_comm]

lemma hemi_spin (p : E × E) (w q : ℂ) (x : sphere (0:E) 1) :
    hemi (lift (spin p w) q) x = Real.sign ⟪slice p x,w*q⟫ := by
  by_cases hw : w = 0
  · simp [spin, hw, hemi, lift]
  rw [lift_spin, NormedSpace.normalize, smul_mul_assoc, lift_smul, ← hemi_lift]
  rw [hemi, real_inner_smul_right, sign_scale (by positivity)]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma spin_measurable : Measurable (Function.uncurry (spin (E := E))) := by
  unfold Function.uncurry spin NormedSpace.normalize lift
  fun_prop

end TruthMines.SphericalSlicing
