module

public import TruthMines.Results.PlanarSlicing.AnalyticField

/-!
# Comparing regularizations

The profiles are Lipschitz in the smoothing scale. Their slopes are
Lipschitz in the logarithm of the scale. Both estimates have the same
uniform constant because the two derivatives are controlled by the
same Poisson kernel.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.PlanarSlicing

variable {h : ℝ} {g : ℂ → ℝ} {z : ℂ}

open Filter Topology

private lemma scale_deriv (hg : Bounded g) (hz : ‖z‖ = 1) (t : ℝ)
    {K D : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {s : ℝ}
    (hc : ContinuousAt R s) (hr : 0 < R s)
    (hk : ∀ a, 0 < R a → Continuous (K a))
    (hd : ∀ a, 0 < R a → Continuous (D a))
    (he : ∀ a, 0 < R a → ∀ u, HasDerivAt (fun b => K b u) (D a u) a)
    (hb : ∀ a, 0 < R a → ∀ u, |D a u| ≤ poisson (R a) u) :
    ∃ B, HasDerivAt (fun a => ∫ y, g y * K a (t-⟪y,z⟫) ∂patch) B s ∧ ‖B‖ ≤ 2*(π*10) := by
  let F (a : ℝ) (y : ℂ) := g y * K a (t-⟪y,z⟫)
  let G (a : ℝ) (y : ℂ) := g y * D a (t-⟪y,z⟫)
  let P (y : ℂ) := poisson (R s) (t-⟪y,z⟫)
  have hn := hg.continuous
  have hf (a : ℝ) (ha : 0 < R a) : Continuous (F a) := by
    have := hk a ha
    unfold F
    fun_prop
  have hj : Continuous (G s) := by
    have := hd s hr
    unfold G
    fun_prop
  have hp : Integrable P patch := patch_int (by
    unfold P poisson
    fun_prop (disch := intros; positivity))
  have hbo (a : ℝ) (ha : 0 < R a) (y : ℂ) : ‖G a y‖ ≤ 2 * poisson (R a) (t-⟪y,z⟫) := by
    unfold G
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hg.bound _) (hb a ha _) (abs_nonneg _) (by norm_num)
  have h0 := half_pos hr
  have hu : {a | R s/2 < R a} ∈ 𝓝 s := hc (lt_mem_nhds (half_lt_self hr))
  have hu' (a : ℝ) (ha : a ∈ {a | R s/2 < R a}) : 0 < R a := h0.trans ha
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hu
    (mem_of_superset hu (fun a ha => (hf a (hu' a ha)).aestronglyMeasurable))
    (patch_int (hf s hr)) hj.aestronglyMeasurable
    (ae_of_all _ fun y a ha => (hbo a (hu' a ha) y).trans
      (mul_le_mul_of_nonneg_left ((poisson_le (hu' a ha) _).trans
        (inv_anti₀ h0 (le_of_lt ha))) (by norm_num)))
    (integrable_const (2 * (R s/2)⁻¹))
    (ae_of_all _ fun y a ha => (he a (hu' a ha) _).const_mul (g y))
  refine ⟨_, H.2, (norm_integral_le_of_norm_le (hp.const_mul 2)
    (ae_of_all _ (hbo s hr))).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (poisson_line hr hz _) (by norm_num)

private lemma lipschitz_on {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ}
    (hf : ∀ s ∈ S, ∃ B, HasDerivAt f B s ∧ ‖B‖ ≤ 2*(π*10))
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :
    |f b - f a| ≤ 2*(π*10)*(b-a) := by
  have hd (s : ℝ) (hs : s ∈ S) : HasDerivWithinAt f (deriv f s) S s :=
    (hf s hs).choose_spec.1.differentiableAt.hasDerivAt.hasDerivWithinAt
  have hc (s : ℝ) (hs : s ∈ S) : ‖deriv f s‖ ≤ 2*(π*10) := by
    obtain ⟨B,hB,h⟩ := hf s hs
    rwa [hB.deriv]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
    hS.norm_image_sub_le_of_norm_hasDerivWithin_le hd hc ha hb

lemma profile_scale (hh : 0 < h) {H : ℝ} (hH : h ≤ H)
    (hg : Bounded g) (hz : ‖z‖ = 1) (t : ℝ) :
    |profile H g z t - profile h g z t| ≤ 2*(π*10)*(H-h) := by
  apply lipschitz_on (f := fun a => profile a g z t) (convex_Ioi (0 : ℝ)) _ hh
    (hh.trans_le hH) hH
  intro s hs
  change 0 < s at hs
  apply scale_deriv hg hz t (R := id) (K := ridge) (D := poisson) continuousAt_id hs
    (fun a ha => ridge_continuous ha)
  · intro a ha
    change 0 < a at ha
    unfold poisson
    fun_prop (disch := intros; positivity)
  · intro a ha u
    change 0 < a at ha
    have hu := (((((hasDerivAt_id' a).pow 2).add_const (u^2)).log
      (by dsimp; positivity)).div_const 2).add_const (log 2)
    convert hu using 1
    · rfl
    simp only [Pi.pow_apply]
    unfold poisson
    ring
  · intro a ha u
    exact (abs_of_pos (poisson_pos ha u)).le

private def slopeD (a u : ℝ) := - (u * (2 * exp a * exp a))/(exp a^2+u^2)^2

lemma field_scale (hh : 0 < h) {H : ℝ} (hH : h ≤ H)
    (hg : Bounded g) (hz : ‖z‖ = 1) (t : ℝ) :
    |field H g z t - field h g z t| ≤ 2*(π*10)*log (H/h) := by
  have hp := hh.trans_le hH
  rw [log_div hp.ne' hh.ne']
  suffices hh' : |field (exp (log H)) g z t - field (exp (log h)) g z t| ≤
      2*(π*10)*(log H - log h) by
    rwa [exp_log hp, exp_log hh] at hh'
  apply lipschitz_on (f := fun a => field (exp a) g z t) (convex_univ)
    _ (mem_univ _) (mem_univ _) (log_le_log hh hH)
  intro s _
  apply scale_deriv hg hz t (R := exp) (K := fun a => slope (exp a))
    (D := slopeD) continuous_exp.continuousAt (exp_pos s)
    (fun a ha => slope_continuous ha)
  · intro a ha
    unfold slopeD
    fun_prop (disch := intros; positivity)
  · intro a ha u
    have hu := (hasDerivAt_const a u).div (((hasDerivAt_exp a).pow 2).add_const
      (u^2)) (by dsimp; positivity)
    convert hu using 1
    · rfl
    simp only [Pi.pow_apply]
    unfold slopeD
    ring
  · intro a ha u
    unfold slopeD poisson
    rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * exp a * exp a),
      abs_of_nonneg (by positivity : 0 ≤ (exp a^2 + u^2)^2)]
    field_simp
    nlinarith [sq_nonneg (exp a - |u|), sq_abs u]

end TruthMines.Results.PlanarSlicing
