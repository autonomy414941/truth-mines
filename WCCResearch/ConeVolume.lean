module
public import WCCResearch.TraceBudget

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Convex.Function
/-!
# From radial concavity to a sharp cone volume inequality

The direction space carries a finite measure. Each radial profile gives the
nonnegative root of a point Jacobian. The last theorem uses the full sky with
mass 4π. The identification of the integral with a volume derivative is geometric.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow

open MeasureTheory

/-- Chord bound at a fraction of a radius, with the tip at zero. -/
theorem radial_chord {q : ℝ → ℝ} {l t : ℝ}
    (hc : ConcaveOn ℝ (Icc 0 l) q) (hz : q 0 = 0) (hl : 0 < l)
    (ht : t ∈ Icc 0 l) :
    q l / l * t ≤ q t := by
  have hfrac : t / l ≤ 1 := (div_le_one hl).mpr ht.2
  have cmp := hc.2 (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le)
    (sub_nonneg.mpr hfrac) (div_nonneg ht.1 hl.le) (sub_add_cancel 1 (t / l))
  simp only [smul_eq_mul, mul_zero, zero_add, hz, div_mul_cancel₀ _ hl.ne'] at cmp
  convert cmp using 1
  ring

/-- The last fraction h of a segment toward its vertex contributes at least
h^(n+1)/(n+1) times the endpoint Jacobian times the length. -/
theorem radial_volume {q : ℝ → ℝ} {l h : ℝ} (n : ℕ)
    (hc : ConcaveOn ℝ (Icc 0 l) q) (hz : q 0 = 0)
    (hq : ContinuousOn q (Icc 0 l)) (hl : 0 < l)
    (hn : 0 ≤ q l) (hh : h ∈ Icc (0 : ℝ) 1) :
    l * q l ^ n * h ^ (n + 1) / ((n : ℝ) + 1) ≤
      ∫ t in (0 : ℝ)..h*l, q t ^ n := by
  have hr : 0 ≤ h * l := mul_nonneg hh.1 hl.le
  have hsub : Icc 0 (h*l) ⊆ Icc 0 l :=
    Icc_subset_Icc le_rfl (mul_le_of_le_one_left hl.le hh.2)
  have int1 : IntervalIntegrable (fun t : ℝ => (q l / l) ^ n * t ^ n) volume 0 (h*l) :=
    (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
  have int2 : IntervalIntegrable (fun t : ℝ => q t ^ n) volume 0 (h*l) :=
    ((hq.mono hsub).pow n).intervalIntegrable_of_Icc hr
  calc
    _ = ∫ t in (0 : ℝ)..h*l, (q l / l) ^ n * t ^ n := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero, mul_pow, pow_succ l n, div_pow]
      field_simp
    _ ≤ _ := intervalIntegral.integral_mono_on hr int1 int2 fun t ht => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (div_nonneg hn hl.le) ht.1)
        (radial_chord hc hz hl (hsub ht)) _

/-- Radial integral on a past null ray up to a chosen pre-cut radius. -/
theorem root_cube_le {q : ℝ → ℝ} {l : ℝ}
    (hc : ConcaveOn ℝ (Icc 0 l) q) (hz : q 0 = 0)
    (hq : ContinuousOn q (Icc 0 l)) (hl : 0 ≤ l)
    (hn : 0 ≤ q l) (hub : q l ≤ l) :
    q l ^ 3 ≤ 3 * ∫ t in (0 : ℝ)..l, q t ^ 2 := by
  rcases hl.eq_or_lt with rfl|h
  · simp [hz]
  have a := radial_volume 2 hc hz hq h hn (right_mem_Icc.mpr zero_le_one)
  norm_num at a
  linarith [mul_le_mul_of_nonneg_right hub (sq_nonneg (q l))]

theorem cone_young {k y : ℝ} (hk : 0 ≤ k) (hy : 0 ≤ y) :
    3*k*y^2 ≤ 2*y^3+k^3 := by
  have h : 0 ≤ (k-y)^2*(k+2*y) := by positivity
  linarith

/-- Scalar optimization including the zero-area case. -/
theorem cone_optimization {A V m : ℝ} (hm : 0 < m)
    (h : ∀ k : ℝ, 0 ≤ k → 3*k*A ≤ 6*V + m*k^3) :
    A^3 ≤ 9*m*V^2 := by
  rcases le_or_gt A 0 with ha|ha
  · exact (show A^3 ≤ 0 by nlinarith [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg A)]).trans
      (by positivity)
  let k := Real.sqrt (A/m)
  have hk : 0 < k := Real.sqrt_pos_of_pos (by positivity)
  have he : m*k^2 = A := by
    dsimp [k]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have h1 : k*A ≤ 3*V := by linarith [h k hk.le, congrArg (fun r : ℝ => r*k) he]
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) hm.le
  calc
    _ = (m*k^2)*A^2 := by rw [he]; ring
    _ = m*(k*A)^2 := by ring
    _ ≤ _ := h2.trans_eq (by ring)

/-- A measure formulation that does not require a measurable maximizer.
The value a(ω) can be the largest area, with a point on the ray attaining it. -/
theorem sky_volume {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {a v : Ω → ℝ}
    (ha : Integrable a μ) (hv : Integrable v μ) (hm : 0 < μ.real univ)
    (h : ∀ᵐ ω ∂μ, ∃ (q : ℝ → ℝ) (l : ℝ),
      0 ≤ l ∧ ConcaveOn ℝ (Icc 0 l) q ∧ q 0 = 0 ∧ ContinuousOn q (Icc 0 l) ∧
      0 ≤ q l ∧ q l ≤ l ∧ a ω = q l ^ 2 ∧ (∫ t in (0 : ℝ)..l, q t ^ 2) ≤ v ω) :
    (∫ ω, a ω ∂μ)^3 ≤ 9 * μ.real univ * (∫ ω, v ω ∂μ)^2 := by
  apply cone_optimization hm
  intro k hk
  have cmp : (fun ω => 3*k*a ω) ≤ᵐ[μ] fun ω => 6*v ω+k^3 := by
    filter_upwards [h] with ω hw
    obtain ⟨q,l,hl,hc,hz,hq,hn,hub,ha',hv'⟩ := hw
    rw [ha']
    linarith [cone_young hk hn, root_cube_le hc hz hq hl hn hub]
  have hconst : Integrable (fun _ : Ω => k^3) μ := integrable_const _
  have hcmp := integral_mono_ae (ha.const_mul (3*k)) ((hv.const_mul 6).add hconst) cmp
  simp only [Pi.add_apply] at hcmp
  rw [integral_const_mul, integral_add (hv.const_mul 6) hconst, integral_const_mul,
    integral_const, smul_eq_mul] at hcmp
  exact hcmp

/-- The sharp dimension-four coefficient in cubed form. -/
theorem cone_speed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {a v : Ω → ℝ}
    (ha : Integrable a μ) (hv : Integrable v μ) (hm : μ.real univ = 4*Real.pi)
    (h : ∀ᵐ ω ∂μ, ∃ (q : ℝ → ℝ) (l : ℝ),
      0 ≤ l ∧ ConcaveOn ℝ (Icc 0 l) q ∧ q 0 = 0 ∧ ContinuousOn q (Icc 0 l) ∧
      0 ≤ q l ∧ q l ≤ l ∧ a ω = q l ^ 2 ∧ (∫ t in (0 : ℝ)..l, q t ^ 2) ≤ v ω) :
    (∫ ω, a ω ∂μ)^3 ≤ 36 * Real.pi * (∫ ω, v ω ∂μ)^2 := by
  have h' := sky_volume ha hv (by rw [hm]; positivity) h
  rw [hm] at h'
  linarith

end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
