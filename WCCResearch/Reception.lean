module
public import WCCResearch.ConeVolume

/-!
# Reception, angular Jacobians and the dual integral inequality

The affine duration times the square root of the normalized point area
is the variable w. All area and volume change-of-variable inputs in the
geometric application are separate from these inequalities.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow

open MeasureTheory

/-- Angular change of variables after reversing the point matrix.
Here d is the differential norm on the initial cut and E is the Doppler factor. -/
theorem reception_factors {E d j α l r : ℝ}
    (hd : E*d = 1) (hj : j = E^2*α) (hr : r = E*l) :
    d^3 * (E*j) = α ∧ r*j = l*(E*j) ∧ d^2 * j = α := by
  subst j r
  constructor
  · calc
      _ = (E*d)^3 * α := by ring
      _ = _ := by rw [hd]; ring
  constructor
  · ring
  · calc
      _ = (E*d)^2 * α := by ring
      _ = _ := by rw [hd]; ring

theorem reception_young {d w k : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w) (hk : 0 ≤ k)
    (hz : w = 0 → d = 0) :
    3*k^2*d ≤ d^3/w^2 + 2*k^3*w := by
  rcases hw.eq_or_lt with h|h
  · simp [← h, hz h.symm]
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  have h1 : 0 ≤ (d-k*w)^2*(d+2*k*w) := by positivity
  linarith

theorem reception_optimization {A L I : ℝ} (ha : 0 ≤ A) (hl : 0 ≤ L)
    (h : ∀ k : ℝ, 0 ≤ k → 3*k^2*A ≤ I+2*k^3*L) :
    A^3 ≤ I*L^2 := by
  rcases hl.eq_or_lt with he|he
  · subst L
    simp only [mul_zero, add_zero] at h
    have hn : 0 ≤ I := by simpa using h 0 le_rfl
    rcases ha.eq_or_lt with hx|hx
    · rw [← hx]; simp
    have cp := h (Real.sqrt ((I+1)/A)) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)] at cp
    field_simp at cp
    linarith
  have cp := h (A/L) (by positivity)
  field_simp at cp
  linarith

/-- Cubed integral inequality for an arbitrary measured set of starting points.
One may set w and d equal to zero off the active region. -/
theorem reception_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d w : X → ℝ} (hd : Integrable d μ) (hw : Integrable w μ)
    (hi : Integrable (fun x => d x ^ 3 / w x ^ 2) μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ d x ∧ 0 ≤ w x ∧ (w x = 0 → d x = 0)) :
    (∫ x, d x ∂μ)^3 ≤ (∫ x, d x ^ 3 / w x ^ 2 ∂μ)*(∫ x, w x ∂μ)^2 := by
  apply reception_optimization (integral_nonneg_of_ae (hp.mono fun _ hx => hx.1))
    (integral_nonneg_of_ae (hp.mono fun _ hx => hx.2.1))
  intro k hk
  have cmp : (fun x => 3*k^2*d x) ≤ᵐ[μ] fun x => d x^3/w x^2 + 2*k^3*w x := by
    filter_upwards [hp] with x hx
    exact reception_young hx.1 hx.2.1 hk hx.2.2
  have hc := integral_mono_ae (hd.const_mul (3*k^2)) (hi.add (hw.const_mul (2*k^3))) cmp
  simp only [Pi.add_apply] at hc
  rw [integral_const_mul, integral_add hi (hw.const_mul (2*k^3)), integral_const_mul] at hc
  exact hc

/-- The 4π and 3 in the angular and radial budgets give the sharp factor 36π. -/
theorem reception_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d w : X → ℝ} {L V : ℝ} (hd : Integrable d μ) (hw : Integrable w μ)
    (hi : Integrable (fun x => d x ^ 3 / w x ^ 2) μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ d x ∧ 0 ≤ w x ∧ (w x = 0 → d x = 0))
    (hL : 0 ≤ L) (hs : (∫ x, d x ^ 3 / w x ^ 2 ∂μ) ≤ 4*Real.pi*L)
    (hv : (∫ x, w x ∂μ) ≤ 3*V) :
    (∫ x, d x ∂μ)^3 ≤ 36*Real.pi*L*V^2 := by
  have hn : 0 ≤ ∫ x, w x ∂μ := integral_nonneg_of_ae (hp.mono fun _ hx => hx.2.1)
  refine (reception_integral hd hw hi hp).trans ?_
  calc
    _ ≤ (4*Real.pi*L)*(3*V)^2 :=
      mul_le_mul hs (pow_le_pow_left₀ hn hv 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
