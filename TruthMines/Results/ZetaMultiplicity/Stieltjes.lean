module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# From logarithmic potentials to Stieltjes transforms

For positive linear functionals, convergence on a one-parameter family
of logarithms implies convergence on their derivatives. The tangent line
to the logarithm bounds the two difference quotients on the correct sides.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Real Topology

namespace TruthMines.ZetaMultiplicity.Tauberian

def potential (b t : ℝ) : ℝ := Real.log (1 + b / t ^ 2)

def kernel (b t : ℝ) : ℝ := (b + t ^ 2)⁻¹

variable {ι : Type*} {l : Filter ι} {A : ι → (ℝ → ℝ) →ₗ[ℝ] ℝ} {d : ℝ}

/-- Convergence of logarithmic potentials with the scaling of Lebesgue measure. -/
structure LogLaw (l : Filter ι) (A : ι → (ℝ → ℝ) →ₗ[ℝ] ℝ) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  mono : ∀ᶠ i in l, ∀ f g : ℝ → ℝ, (∀ t, 0 < t → f t ≤ g t) → A i f ≤ A i g
  limit : ∀ b : ℝ, 0 < b → Tendsto (fun i => A i (potential b)) l (𝓝 (d * √b))

/-- The asserted limit against one test function on the positive half-line. -/
structure Matches (l : Filter ι) (A : ι → (ℝ → ℝ) →ₗ[ℝ] ℝ) (d : ℝ) (f : ℝ → ℝ) : Prop where
  integrable : IntegrableOn f (Ioi 0)
  limit : Tendsto (fun i => A i f) l (𝓝 (d / π * ∫ t : ℝ in Ioi 0, f t))

private theorem tangent {b c t : ℝ} (hb : 0 < b) (hc : 0 < c) (ht : 0 < t) :
    potential c t - potential b t ≤ (c - b) * kernel b t := by
  unfold potential kernel
  rw [← Real.log_div (by positivity) (by positivity)]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans_eq
  field_simp
  ring

theorem kernel_pos {b : ℝ} (hb : 0 < b) (t : ℝ) : 0 < kernel b t := by
  unfold kernel
  positivity

theorem kernel_le_one {b : ℝ} (hb : 1 ≤ b) (t : ℝ) : kernel b t ≤ 1 :=
  inv_le_one_of_one_le₀ (hb.trans (le_add_of_nonneg_right (sq_nonneg _)))

theorem kernel_integral {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi 0, kernel b t = π / (2 * √b) := by
  have hs := Real.sqrt_pos.mpr hb
  have e : (fun t => kernel b (√b * t)) = fun t : ℝ => b⁻¹ * (1 + t ^ 2)⁻¹ := by
    funext t
    rw [kernel, mul_pow, Real.sq_sqrt hb.le, ← mul_inv, mul_add, mul_one]
  have h := integral_comp_mul_left_Ioi (kernel b) 0 hs
  rw [e, integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, mul_zero,
    smul_eq_mul] at h
  apply mul_left_cancel₀ (inv_ne_zero hs.ne')
  rw [← h]
  field_simp
  rw [Real.sq_sqrt hb.le]

theorem integrable_kernel {b : ℝ} (hb : 0 < b) : IntegrableOn (kernel b) (Ioi 0) := by
  by_contra h
  have e := kernel_integral hb
  rw [integral_undef h] at e
  exact (by positivity : 0 < π / (2 * √b)).ne e

namespace LogLaw

variable (h : LogLaw l A d)

include h

private theorem secant {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ i in l, A i (potential c) - A i (potential b) ≤ (c - b) * A i (kernel b) := by
  filter_upwards [h.mono] with i hi
  simpa only [map_sub, map_smul, smul_eq_mul] using
    hi (potential c - potential b) ((c - b) • kernel b) (fun _ ht => tangent hb hc ht)

theorem kernel_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun i => A i (kernel b)) l (𝓝 (d / (2 * √b))) := by
  have hs : Tendsto (slope (fun c : ℝ => d * √c) b) (𝓝[≠] b) (𝓝 (d / (2 * √b))) := by
    simpa only [mul_one_div] using ((Real.hasDerivAt_sqrt hb.ne').const_mul d).tendsto_slope
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c, hc, hca⟩ := (eventually_mem_nhdsWithin.and
      ((hs.mono_left (nhdsGT_le_nhdsNE b)).eventually (lt_mem_nhds ha))).exists
    have hbc : b < c := hc
    rw [slope_def_field] at hca
    have hn := sub_pos.mpr hbc
    filter_upwards [h.secant hb (hb.trans hbc),
      (((h.limit c (hb.trans hbc)).sub (h.limit b hb)).div_const (c - b)).eventually
        (lt_mem_nhds hca)] with i hi hlt
    exact hlt.trans_le ((div_le_iff₀' hn).mpr hi)
  · intro a ha
    obtain ⟨c, hc, hca⟩ := ((show ∀ᶠ c in 𝓝[<] b, c ∈ Ioo 0 b from Ioo_mem_nhdsLT hb).and
      ((hs.mono_left (nhdsLT_le_nhdsNE b)).eventually (gt_mem_nhds ha))).exists
    rw [slope_def_field] at hca
    have hn := sub_neg.mpr hc.2
    filter_upwards [h.secant hb hc.1,
      (((h.limit c hc.1).sub (h.limit b hb)).div_const (c - b)).eventually
        (gt_mem_nhds hca)] with i hi hlt
    exact ((le_div_iff_of_neg' hn).mpr hi).trans_lt hlt

theorem kernel_matches {b : ℝ} (hb : 0 < b) : Matches l A d (kernel b) := by
  refine ⟨integrable_kernel hb, ?_⟩
  rw [kernel_integral hb, div_mul_div_cancel₀ Real.pi_ne_zero]
  exact h.kernel_limit hb

end LogLaw

end TruthMines.ZetaMultiplicity.Tauberian
