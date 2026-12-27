module

public import Scratch15.LayerShift

/-!
Using actual widths rather than effective widths makes the reference
profile cancel out of the energy increment. The two bounds below have no
factor counting either layers or cells. This file proves consequences
of the local length and ordered slope inputs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Projection.LayerShift

/-- The energy change with a fixed starting profile. -/
def gain (e : ℝ → ℝ) (w u : ℝ) := e u - e w

/-- The cost of an evaluation kernel, as a function of actual width. -/
def cost (m n : ℝ) (e : ℝ → ℝ) (u : ℝ) := (u-m)*n + e u

/-- The selected prime pays for the entire linear term on this layer. -/
theorem layer_loss {a b n v w u : ℝ} {e f : ℝ → ℝ}
    (h : (u-w)*(v-n) ≤
      (cost b v f u - cost a n e u) - (cost b v f w - cost a n e w)) :
    gain e w u ≤ gain f w u := by
  unfold cost at h
  unfold gain
  linarith

open Filter Topology
/-- Uniformity over the order interval follows from one endpoint. -/
theorem envelope {ι : Type*} {w : ℝ} (e : ι → ℝ → ℝ)
    (b : ι) (h : ∀ i u, w ≤ u → gain (e i) w u ≤ gain (e b) w u)
    (i : ι) {x y : ℝ} (hx : Tendsto (e i) atTop (𝓝 x))
    (hy : Tendsto (e b) atTop (𝓝 y)) : x - e i w ≤ y - e b w := by
  exact le_of_tendsto_of_tendsto (hx.sub_const _) (hy.sub_const _)
    ((eventually_ge_atTop w).mono fun u hu => h i u hu)

open MeasureTheory Set
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f g r : X → ℝ} {a b q v w d : ℝ}

/-- All tails in one comparison. -/
theorem calibration {e : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hr : Integrable r μ)
    (he : Integrable e μ) (he₀ : 0 ≤ᵐ[μ] e)
    (h : ∀ᵐ x ∂μ, f x - e x ≤ g x - d*r x)
    (ef : (∫ x, f x ∂μ) = (w-q)*v + a)
    (eg : (∫ x, g x ∂μ) = (w+d-q)*v + b)
    (er : (∫ x, r x ∂μ) = v) (k : ℝ) :
    let g' := fun x => g x - d*r x
    (∫ x, |g' x - f x| ∂μ) ≤ b-a + 2 * (∫ x, e x ∂μ) ∧
      tail μ f k - (b-a + ∫ x, e x ∂μ) ≤ tail μ g' k ∧
      tail μ g' k ≤ tail μ f k + ∫ x, e x ∂μ := by
  have hd := drift hf hg hr ef eg er
  exact ⟨hd ▸ first_moment hf (hg.sub' (hr.const_mul d)) he he₀ h,
    hd ▸ tail_transfer hf (hg.sub' (hr.const_mul d)) he he₀ h k⟩

/-- In a single fixed chain the tail always vanishes. -/
theorem one_chain (hf : Integrable f μ) :
    Tendsto (fun n : ℕ => tail μ f (n:ℝ)) atTop (𝓝 0) := by
  have hi := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun (n : ℕ) (x : X) => max (-(n:ℝ) - f x) 0)
    (f := fun _ => (0:ℝ)) (fun x => |f x|)
    (fun n => (tail_integrable hf n).aestronglyMeasurable) hf.abs
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [neg_le_abs (f x), Nat.cast_nonneg (α := ℝ) n])
        (abs_nonneg _))
    (Eventually.of_forall fun x => by
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-f x))]
        with n hn
      exact (max_eq_right (show -(n:ℝ) - f x ≤ 0 by linarith)).symm)
  simpa only [tail, integral_zero] using hi

end Projection.LayerShift
