module

public import Scratch15.Boundary

/-! Comparing calibrated slopes using a single prime and the first moment.
The input to the measure calculation is an ordered coupling. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology

namespace Projection.LayerShift

/-- A thin cell in a single period. The local depth is independent of the
height of the old conditions in that cell. -/
theorem recenter {p d t u r h : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hu : t ≤ u) (hv : r ≤ u) (hh : 0 ≤ h)
    (x y : ℝ) (hy : x + max (d - p*h) 0 * t ≤ y) :
    x - (d * (u-t) + p*h*u) ≤ y - d*r := by
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left (d-p*h) 0) ht
  have h₂ := mul_le_mul_of_nonneg_left hv hd
  have h₃ := mul_le_mul_of_nonneg_left hu (mul_nonneg hp hh)
  linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {f g r : X → ℝ} {a b q v w d : ℝ}

/-- Mass, comass and total slope replace all intermediate energies. -/
theorem drift (hf : Integrable f μ) (hg : Integrable g μ) (hr : Integrable r μ)
    (ef : (∫ x, f x ∂μ) = (w-q)*v + a)
    (eg : (∫ x, g x ∂μ) = (w+d-q)*v + b)
    (er : (∫ x, r x ∂μ) = v) :
    (∫ x, (g x - d*r x) - f x ∂μ) = b - a := by
  rw [integral_sub (hg.sub' (hr.const_mul d)) hf, integral_sub hg (hr.const_mul d),
      integral_const_mul, er, ef, eg]
  ring

/-- The error in comparing locations is allowed to vary with the cell. -/
theorem first_moment {e : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (he : Integrable e μ) (he₀ : 0 ≤ᵐ[μ] e)
    (h : ∀ᵐ x ∂μ, f x - e x ≤ g x) :
    (∫ x, |g x - f x| ∂μ) ≤
      (∫ x, g x - f x ∂μ) + 2 * (∫ x, e x ∂μ) := by
  rw [← integral_const_mul, ← integral_add (hg.sub' hf) (he.const_mul (2:ℝ))]
  apply integral_mono_ae (hg.sub' hf).abs ((hg.sub' hf).add (he.const_mul (2:ℝ)))
  filter_upwards [he₀, h] with x hx hh
  change 0 ≤ e x at hx
  change |g x - f x| ≤ g x - f x + 2*e x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def tail (μ : Measure X) (f : X → ℝ) (k : ℝ) :=
  ∫ x, max (-k - f x) 0 ∂μ

variable [IsFiniteMeasure μ]

theorem tail_integrable (hf : Integrable f μ) (k : ℝ) :
    Integrable (fun x => max (-k - f x) 0) μ :=
  ((integrable_const (-k)).sub hf).sup (integrable_const 0)

theorem tail_transfer {e : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (he : Integrable e μ) (he₀ : 0 ≤ᵐ[μ] e)
    (h : ∀ᵐ x ∂μ, f x - e x ≤ g x) (k : ℝ) :
    tail μ f k - ((∫ x, g x - f x ∂μ) + ∫ x, e x ∂μ) ≤ tail μ g k ∧
    tail μ g k ≤ tail μ f k + ∫ x, e x ∂μ := by
  constructor
  · unfold tail
    have hi : Integrable (fun x => g x - f x + e x) μ := (hg.sub' hf).add he
    rw [sub_le_iff_le_add, ← integral_add (hg.sub' hf) he, ← integral_add
      (tail_integrable hg k) hi]
    apply integral_mono_ae (tail_integrable hf k)
      ((tail_integrable hg k).add ((hg.sub' hf).add he))
    filter_upwards [he₀, h] with x hx hh
    change 0 ≤ e x at hx
    change max (-k - f x) 0 ≤ max (-k - g x) 0 + (g x - f x + e x)
    exact max_le (by linarith [le_max_left (-k-g x) 0])
      (by linarith [le_max_right (-k-g x) 0])
  · unfold tail
    rw [← integral_add (tail_integrable hf k) he]
    apply integral_mono_ae (tail_integrable hg k) ((tail_integrable hf k).add he)
    filter_upwards [he₀, h] with x hx hh
    change 0 ≤ e x at hx
    change max (-k-g x) 0 ≤ max (-k-f x) 0 + e x
    exact max_le (by linarith [le_max_left (-k-f x) 0])
      (by linarith [le_max_right (-k-f x) 0])

end Projection.LayerShift
