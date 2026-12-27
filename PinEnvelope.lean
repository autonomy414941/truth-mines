module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic

/-!
# Gaussian envelopes for normalized observations

The observation parameter is extended to the ambient quaternion space.
Only the selected variables pay a volume ratio. Normalization is required
in the ambient space and thus also off the unit spheres.
-/

@[expose] public section
namespace PinEnvelope
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section

abbrev Q := EuclideanSpace ℝ (Fin 4)

def vol (k : ℝ) := (π / (k/2))^2

theorem gaussian {k : ℝ} (hk : 0 < k) :
    (∫ v : Q, exp (-(k/2) * ‖v‖^2)) = vol k := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  norm_num [Q, vol, show (4:ℝ)/2 = ↑(2:ℕ) by norm_num, Real.rpow_natCast]

theorem linear {k : ℝ} (hk : 0 < k) (t : Q) :
    (∫ v : Q, exp (⟪t,v⟫ - k/2 * ‖v‖^2)) =
      exp (‖t‖^2 / (2*k)) * vol k := by
  have he (v : Q) : ⟪t,v⟫ - k/2 * ‖v‖^2 =
      ‖t‖^2 / (2*k) + -(k/2) * ‖v - k⁻¹ • t‖^2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v t,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)]
    field_simp
    ring
  simp_rw [he, Real.exp_add]
  rw [integral_const_mul, ← gaussian hk,
    integral_sub_right_eq_self (fun a : Q => exp (-(k/2) * ‖a‖^2)) (k⁻¹ • t)]

variable {ι : Type*} [Fintype ι]

def energy (k : ι → ℝ) (x : ι → Q) := ∑ i, k i / 2 * ‖x i‖^2

theorem parallelogram (k : ι → ℝ) (w v : ι → Q) :
    energy k (w + v) + energy k (w - v) =
      2 * (energy k w + energy k v) := by
  unfold energy
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  simp only [Pi.add_apply, Pi.sub_apply, norm_add_sq_real, norm_sub_sq_real]
  ring

theorem gauss_prod (k : ι → ℝ) (hk : ∀ i, 0 < k i) :
    (∫ v : ι → Q, exp (-energy k v)) = ∏ i, vol (k i) := by
  simp_rw [energy, ← sum_neg_distrib, ← neg_mul, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod
    (E := fun _ : ι => Q) (fun i x => exp (-(k i/2) * ‖x‖^2))]
  exact prod_congr rfl (fun i _ => gaussian (hk i))

theorem linear_prod (t : ι → Q) (k : ι → ℝ) (hk : ∀ i, 0 < k i) :
    (∫ v : ι → Q, exp ((∑ i, ⟪t i,v i⟫) - energy k v)) =
      ∏ i, exp (‖t i‖^2 / (2*k i)) * vol (k i) := by
  simp_rw [energy, ← sum_sub_distrib, Real.exp_sum]
  rw [integral_fintype_prod_volume_eq_prod
    (E := fun _ : ι => Q) (fun i x => exp (⟪t i,x⟫ - k i / 2 * ‖x‖^2))]
  exact prod_congr rfl (fun i _ => linear (hk i) (t i))

theorem avg {a b c : ℝ} (h : 2*c ≤ a+b) :
    2 * exp c ≤ exp a + exp b := by
  have h1 := Real.exp_le_exp.mpr (show c ≤ (a+b)/2 by linarith)
  rw [Real.exp_half, Real.exp_add] at h1
  have hp := Real.sqrt_nonneg (exp a * exp b)
  have hh := Real.sq_sqrt (show 0 ≤ exp a * exp b by positivity)
  nlinarith [exp_pos a, exp_pos b, sq_nonneg (exp a - exp b)]

/-- A semiconvex function pays an explicit Gaussian integral at every
point, without measurability of a maximizer or strict concavity. -/
theorem peak (p : ι → ℝ) (hp : ∀ i, 0 < p i) (G : (ι → Q) → ℝ)
    (hg : Integrable fun v => exp (G v))
    (w : ι → Q) (he : ∀ v, 2*(G w - energy p v) ≤ G (w+v) + G (w-v)) :
    exp (G w) * (∏ i, vol (p i)) ≤ ∫ v, exp (G v) := by
  have hv : MeasurePreserving (fun v : ι → Q => -v) volume volume :=
    measurePreserving_pi (fun _ : ι => (volume : Measure Q)) (fun _ => (volume : Measure Q))
      (f := fun _ x => -x) (fun _ => Measure.measurePreserving_neg _)
  let _ : (volume : Measure (ι → Q)).IsNegInvariant := ⟨hv.map_eq⟩
  let f := fun v => exp (G v)
  have h (v : ι → Q) :
      (2 * exp (G w)) * exp (-energy p v) ≤ f (w+v) + f (w-v) := by
    rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
    exact avg (he v)
  have lower : (∫ v, (2 * exp (G w)) * exp (-energy p v)) ≤
      ∫ v, f (w+v) + f (w-v) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => by
      change (0:ℝ) ≤ 2 * exp (G w) * exp (-energy p v)
      positivity))
      ((hg.comp_add_left w).add (hg.comp_sub_left w)) (Filter.Eventually.of_forall h)
  have hf : (∫ v, f (w-v)) = ∫ v, f v := integral_sub_left_eq_self f volume w
  rw [integral_const_mul, gauss_prod p hp,
    integral_add (μ := volume) (f := fun v => f (w+v)) (g := fun v => f (w-v))
      (show Integrable (fun v => f (w+v)) from hg.comp_add_left w)
      (show Integrable (fun v => f (w-v)) from hg.comp_sub_left w),
    integral_add_left_eq_self, hf, mul_assoc] at lower
  change exp (G w) * (∏ i, vol (p i)) ≤ ∫ v, f v
  linarith

/-- A witness may depend on the observation. The curvature bound
only needs to hold at the witness. -/
theorem pointwise (F : (ι → Q) → ℝ) (H k : ι → ℝ)
    (hH : ∀ i, 0 ≤ H i) (hk : ∀ i, 0 < k i)
    (hF : Integrable fun v => exp (F v - energy k v))
    (w : ι → Q) (he : ∀ v, 2*(F w - energy H v) ≤ F (w+v) + F (w-v))
    {g R : ℝ} (hw : g ≤ exp (F w)) (hr : energy k w ≤ R) :
    (g * exp (-R)) * (∏ i, vol (k i + H i)) ≤
      ∫ v, exp (F v - energy k v) := by
  have hd (v) : energy (k+H) v = energy k v + energy H v := by
    unfold energy
    simp only [Pi.add_apply, add_div, add_mul, Finset.sum_add_distrib]
  have hl : g * exp (-R) ≤ exp (F w - energy k w) := by
    refine (mul_le_mul_of_nonneg_right hw (exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right hl (by unfold vol; positivity))
    (peak (k+H) (fun i => add_pos_of_pos_of_nonneg (hk i) (hH i))
      (fun v => F v - energy k v) hF w ?_)
  intro v
  rw [hd]
  linarith [he v, parallelogram k w v]

/-- An upper envelope integrated over the observations, for arbitrarily
many selected links. The witnesses may be chosen separately for each
observation. No bound on the cardinality of the observation space occurs. -/
theorem envelope {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (F : Ω → (ι → Q) → ℝ) (H k : ι → ℝ) (t : ι → Q)
    (hH : ∀ i, 0 ≤ H i) (hk : ∀ i, 0 < k i) (R : ℝ)
    (g : Ω → ℝ) (hg : ∀ z, 0 ≤ g z)
    (hF : Integrable (Function.uncurry (fun z v => exp (F z v - energy k v)))
      (μ.prod volume))
    (hn : ∀ v, (∫ z, exp (F z v) ∂μ) = exp (∑ i, ⟪t i,v i⟫))
    (he : ∀ z, ∃ w, g z ≤ exp (F z w) ∧ energy k w ≤ R ∧
      ∀ v, 2*(F z w - energy H v) ≤ F z (w+v) + F z (w-v)) :
    (∫ z, g z ∂μ) * exp (-R) * (∏ i, vol (k i + H i)) ≤
      ∏ i, exp (‖t i‖^2 / (2*k i)) * vol (k i) := by
  have hv : (∫ z, (g z * exp (-R)) * (∏ i, vol (k i + H i)) ∂μ) ≤
      ∫ z, ∫ v, exp (F z v - energy k v) ∂volume ∂μ := by
    apply integral_mono_of_nonneg
    · apply Filter.Eventually.of_forall
      intro z
      have hp := hg z
      change (0:ℝ) ≤ g z * _ * _
      unfold vol
      positivity
    · exact hF.integral_prod_left
    · filter_upwards [(integrable_prod_iff hF.aestronglyMeasurable).mp hF |>.1] with z hz
      obtain ⟨w, hw, hr, h⟩ := he z
      exact pointwise (F z) H k hH hk hz w h hw hr
  have hv' (v : ι → Q) : (∫ z, exp (F z v - energy k v) ∂μ) =
      exp ((∑ i, ⟪t i,v i⟫) - energy k v) := by
    simp_rw [Real.exp_sub, integral_div, hn]
  rw [integral_mul_const, integral_mul_const, integral_integral_swap hF] at hv
  simp_rw [hv', linear_prod t k hk] at hv
  exact hv

/-- Radius version. A selected coordinate costs a factor
$(1 + H/k)^2$ in dimension four. -/
theorem ball_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (F : Ω → (ι → Q) → ℝ) (H k : ι → ℝ) (t : ι → Q)
    (hH : ∀ i, 0 ≤ H i) (hk : ∀ i, 0 < k i) (r : ι → ℝ)
    (g : Ω → ℝ) (hg : ∀ z, 0 ≤ g z)
    (hF : Integrable (Function.uncurry (fun z v => exp (F z v - energy k v)))
      (μ.prod volume))
    (hn : ∀ v, (∫ z, exp (F z v) ∂μ) = exp (∑ i, ⟪t i,v i⟫))
    (he : ∀ z, ∃ w, g z ≤ exp (F z w) ∧ (∀ i, ‖w i‖ ≤ r i) ∧
      ∀ v, 2*(F z w - energy H v) ≤ F z (w+v) + F z (w-v)) :
    (∫ z, g z ∂μ) ≤
      ∏ i, exp (k i / 2 * r i^2 + ‖t i‖^2 / (2*k i)) * (1 + H i / k i)^2 := by
  let R := ∑ i, k i / 2 * r i^2
  have h := envelope F H k t hH hk R g hg hF hn (by
    intro z
    obtain ⟨w, hw, hr, hm⟩ := he z
    refine ⟨w, hw, sum_le_sum ?_, hm⟩
    exact fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg (w i)) (hr i) 2) (half_pos (hk i)).le)
  have hh : 0 < exp (-R) * (∏ i, vol (k i + H i)) := by
    apply mul_pos (exp_pos _)
    apply prod_pos
    intro i _
    have hi := hH i
    have hj := hk i
    unfold vol
    positivity
  apply (mul_le_mul_iff_left₀ hh).mp
  rw [← mul_assoc]
  refine h.trans ?_
  simp only [R, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply le_of_eq
  apply prod_congr rfl
  intro i _
  have hi := hk i
  have hj := add_pos_of_pos_of_nonneg hi (hH i)
  rw [mul_mul_mul_comm, ← Real.exp_add]
  simp only [add_comm (k i / 2 * r i ^ 2), add_neg_cancel_right]
  unfold vol
  field_simp

/-- Points above the smaller ball's maximum lie in its supporting
open cap. A zero supporting vector implies an empty superlevel set. -/
theorem cap {F : Q → ℝ} {p g : Q} {r : ℝ} (hr : 0 ≤ r)
    (maximal : ∀ w, ‖w‖ ≤ r → ⟪g,w⟫ ≤ ⟪g,p⟫)
    (support : ∀ x, F x - F p ≤ ⟪g,x⟫ - ⟪g,p⟫)
    (x : Q) (hx : F p < F x) :
    0 < ‖g‖ ∧ r < ⟪‖g‖⁻¹ • g, x⟫ := by
  have h : ⟪g,p⟫ < ⟪g,x⟫ := by linarith [support x]
  have hp : 0 < ‖g‖ := norm_pos_iff.mpr (by
    intro hz
    rw [hz, inner_zero_left, inner_zero_left] at h
    exact (lt_irrefl _ h))
  have hm := maximal ((r / ‖g‖) • g) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hp.le),
      div_mul_cancel₀ _ hp.ne'])
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
    ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hm
  refine ⟨hp, ?_⟩
  rw [real_inner_smul_left, lt_inv_mul_iff₀ hp, mul_comm]
  exact hm.trans_lt h

end
end PinEnvelope

