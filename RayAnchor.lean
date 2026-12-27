module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Comparing an interacting three-trace contrast to its own bare ray

At each fixed depth the terminal stationary Hessians can depend on the
depth. In a linear contrast, all dependence on a common scalar or a
universal volume factor cancels. The remaining constant is pinned by
the limit on the original lattice, at that same depth.
-/

@[expose] public section
namespace RayAnchor
noncomputable section
open MeasureTheory Real Set Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem log_local {s : Set X} (hs : MeasurableSet s)
    (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x)
    (gpos : 0 < ∫ x, g x ∂μ)
    {δ r : ℝ} (hd : 0 ≤ δ) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (onLow : ∀ x ∈ s, exp (-δ) * g x ≤ f x)
    (onHigh : ∀ x ∈ s, f x ≤ exp δ * g x)
    (tailG : (∫ x in sᶜ, g x ∂μ) ≤ r * ∫ x, g x ∂μ)
    (tailF : (∫ x in sᶜ, f x ∂μ) ≤ r * ∫ x, g x ∂μ) :
    |log (∫ x, f x ∂μ) - log (∫ x, g x ∂μ)| ≤ δ + 2*r := by
  let F := ∫ x, f x ∂μ
  let G := ∫ x, g x ∂μ
  have h₁ : exp (-δ) * ∫ x in s, g x ∂μ ≤ ∫ x in s, f x ∂μ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hg.integrableOn.const_mul _) hf.integrableOn hs onLow
  have h₂ : (∫ x in s, f x ∂μ) ≤ exp δ * ∫ x in s, g x ∂μ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hf.integrableOn (hg.integrableOn.const_mul _) hs onHigh
  have ft := integral_add_compl hs hf
  have gt := integral_add_compl hs hg
  have fn : 0 ≤ ∫ x in sᶜ, f x ∂μ := integral_nonneg pf
  have gn : 0 ≤ ∫ x in sᶜ, g x ∂μ := integral_nonneg pg
  have hl : exp (-δ) * ((1-r) * G) ≤ F := by
    have h : (1-r) * G ≤ ∫ x in s, g x ∂μ := by
      unfold G
      linarith only [gt, tailG]
    exact ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans h₁).trans (by
      unfold F
      linarith only [fn, ft])
  have hu : F ≤ exp δ * ((1+r) * G) := by
    have h : (∫ x in s, g x ∂μ) ≤ G := by unfold G; linarith only [gn, gt]
    have hrG : 0 ≤ r * G := mul_nonneg hr gpos.le
    have le := mul_le_mul_of_nonneg_right (one_le_exp hd) hrG
    have le' := mul_le_mul_of_nonneg_left h (exp_pos δ).le
    change (∫ x in sᶜ, f x ∂μ) ≤ r * G at tailF
    change (∫ x in s, f x ∂μ) + (∫ x in sᶜ, f x ∂μ) = F at ft
    linarith only [ft, h₂, le, le', tailF]
  have hG : 0 < G := gpos
  have hm : 0 < 1-r := by linarith
  have hp : 0 < 1+r := by linarith
  have hF : 0 < F := lt_of_lt_of_le (by positivity) hl
  have lm := log_le_log (by positivity) hl
  have lp := log_le_log hF hu
  rw [log_mul (exp_pos _).ne' (by positivity),
    log_exp, log_mul hm.ne' hG.ne'] at lm
  rw [log_mul (exp_pos _).ne' (by positivity),
    log_exp, log_mul hp.ne' hG.ne'] at lp
  have lmin : -2*r ≤ log (1-r) := by
    have ht := log_le_sub_one_of_pos (inv_pos.mpr hm)
    rw [log_inv] at ht
    have hh : (1-r)⁻¹ ≤ 1 + 2*r := by
      rw [← one_div, div_le_iff₀ hm]
      nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr')]
    linarith only [ht, hh]
  have lmax := log_le_sub_one_of_pos hp
  change |log F - log G| ≤ _
  rw [abs_le]
  constructor <;> linarith only [lm, lp, lmin, lmax, hr]

/-- Each of the three constants can depend on depth, twists and geometry.
The function u is common and may vary arbitrarily on the ray. -/
theorem log_ray (z₁ z₂ z₃ u : ℝ → ℝ) {a c₁ c₂ c₃ ε q : ℝ}
    (h₁ : ∀ x ≥ a, |z₁ x - u x - c₁| ≤ ε)
    (h₂ : ∀ x ≥ a, |z₂ x - 2*u x - c₂| ≤ ε)
    (h₃ : ∀ x ≥ a, |z₃ x - 3*u x - c₃| ≤ ε)
    (ht : Tendsto (fun x => z₁ x - 2*z₂ x + z₃ x) atTop (nhds q))
    {x : ℝ} (hx : a ≤ x) :
    |z₁ x - 2*z₂ x + z₃ x - q| ≤ 8*ε := by
  have h (y) (hy : y ≥ a) :
      |z₁ y - 2*z₂ y + z₃ y - (c₁-2*c₂+c₃)| ≤ 4*ε := by
    have g₁ := abs_le.mp (h₁ y hy)
    have g₂ := abs_le.mp (h₂ y hy)
    have g₃ := abs_le.mp (h₃ y hy)
    rw [abs_le]
    constructor <;> linarith
  have hq : |q - (c₁-2*c₂+c₃)| ≤ 4*ε := by
    apply le_of_tendsto ((ht.sub_const _).abs)
    filter_upwards [eventually_ge_atTop a] with y hy
    exact h y hy
  have h₀ := abs_le.mp (h x hx)
  have hq' := abs_le.mp hq
  rw [abs_le]
  constructor <;> linarith

theorem criterion {Q q ε : ℝ} (hp : 0 < Q) (hq : q ≤ 384/1000000)
    (he : ε ≤ 1/1000000) (hr : |log Q - q| ≤ 8*ε) : Q ≤ 2501/2500 := by
  have h₁ := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h₁
  have h₂ : 1-392/1000000 ≤ Q⁻¹ := by linarith [(abs_le.mp hr).2]
  rw [← one_div, le_div_iff₀ hp] at h₂
  linarith

end
end RayAnchor
