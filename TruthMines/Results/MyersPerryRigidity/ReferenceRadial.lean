module
public import TruthMines.Results.MyersPerryRigidity.ReferencePullback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Determinant, radial inverse entries and the null condition, including the axes. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
namespace Ref

open Filter Topology TruthMines.Core.Geometry.Lorentzian

theorem smooth_n (i : I) : ContDiffOn ℝ ∞ (fun x => n x i) {x | 0 < r x} := by
  by_cases hi : i = 0
  · simp only [hi, n_time]
    exact contDiffOn_const
  · simp only [n, ite_eq_right hi]
    exact ContDiffOn.div (by fun_prop) smooth_r (fun x hx => (show 0 < r x from hx).ne')

theorem smooth_omega (a b : ℝ) : ContDiffOn ℝ ∞ (omega a b) {x | 0 < r x} := by
  exact ((smooth_r.pow 2).add (contDiffOn_const.mul
    (((smooth_n 3).pow 2).add ((smooth_n 4).pow 2)))).add
      (contDiffOn_const.mul (((smooth_n 1).pow 2).add ((smooth_n 2).pow 2)))

private theorem extend {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f {x | 0 < r x})
    (hg : ContDiffOn ℝ ∞ g {x | 0 < r x}) (h : ∀ y ∈ belt, f (cart y) = g (cart y))
    {x : E} (hx : 0 < r x) : f x = g x := by
  have hm : MapsTo coords (ingoing '' belt) (cart '' belt) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y, hy, (coords_ingoing y).symm⟩
  have hdx : coords.symm x ∈ domain := by simpa [domain] using hx
  have hd : x ∈ closure (cart '' belt) := by
    simpa using hm.closure coords.continuous (dense hdx)
  have : NeBot (𝓝[cart '' belt] x) := mem_closure_iff_nhdsWithin_neBot.mp hd
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hf.continuousOn.continuousAt (open_domain.mem_nhds hx)).continuousWithinAt
      (s := cart '' belt))
    ((hg.continuousOn.continuousAt (open_domain.mem_nhds hx)).continuousWithinAt
      (s := cart '' belt)) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  obtain ⟨y,hy,rfl⟩ := hw
  exact h y hy

theorem omega_cart (a b : ℝ) {y : Vec5} (hy : y ∈ belt) :
    omega a b (cart y) = sigma a b (y 1) (y 2) := by
  rw [omega, r_cart hy, (n_squares hy).1, (n_squares hy).2, sigma]

theorem det (a b : ℝ) {x : E} (hx : 0 < r x) :
    (reference a b x).det = -(omega a b x ^ 2) / r x ^ 4 := by
  refine extend (f := fun w => (reference a b w).det)
    (g := fun w => -(omega a b w ^ 2) / r w ^ 4)
    (Coordinate.smooth_det (smooth a b))
    (((smooth_omega a b).pow 2).neg.div (smooth_r.pow 4)
      (fun w hw => pow_ne_zero _ (show 0 < r w from hw).ne')) ?_ hx
  intro y hy
  have he := congrArg Matrix.det (pullback a b y hy)
  simp only [model, pullbackSym2_5, Function.comp_apply, coords_ingoing, det_mul,
    det_transpose, ingoing_det hy, metric_det _ _ _ hy.2.1 hy.2.2] at he
  rw [omega_cart a b hy, r_cart hy]
  have hr := hy.1
  field_simp
  apply mul_left_cancel₀ (show y 1 ^ 2 ≠ 0 by positivity)
  linarith only [he]

theorem det_neg (a b : ℝ) {x : E} (hx : 0 < r x) : (reference a b x).det < 0 := by
  rw [det a b hx]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos (omega_pos hx a b) 2)) (by positivity)

theorem inverse_pullback (J G : Matrix I I ℝ) (hJ : J.det ≠ 0) (p q : E) :
    form G⁻¹ p q = form (Jᵀ * G * J)⁻¹ (Jᵀ *ᵥ p) (Jᵀ *ᵥ q) := by
  have hu := isUnit_iff_ne_zero.mpr hJ
  have ht : IsUnit Jᵀ.det := by rwa [det_transpose]
  have he : J * (Jᵀ * G * J)⁻¹ * Jᵀ = G⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_nonsing_inv_cancel_left _ _ hu,
      Matrix.mul_assoc, nonsing_inv_mul _ ht, mul_one]
  conv_lhs => rw [← he]
  rw [form_dot, form_dot, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec p,
    mulVec_transpose J p]

theorem dr_chart {y : Vec5} (hy : y ∈ belt) :
    (jacobianMat5 ingoing y)ᵀ *ᵥ n (cart y) = e 1 := by
  rw [jacobian hy]
  ext i
  exact (dotProduct_comm _ _).trans (dr_col hy.2.1 hy.2.2 (n_squares hy).1 (n_squares hy).2 i)

theorem dt_chart {y : Vec5} (hy : y ∈ belt) :
    (jacobianMat5 ingoing y)ᵀ *ᵥ e 0 = e 0 - e 1 := by
  rw [jacobian hy]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, e, jac, Fin.sum_univ_five]

theorem on_belt (a b : ℝ) {y : Vec5} (hy : y ∈ belt) (p : E) :
    form (reference a b (cart y))⁻¹ p (n (cart y)) =
      form (inverse a b (mass a b) (y 1) (y 2)) ((jacobianMat5 ingoing y)ᵀ *ᵥ p) (e 1) := by
  have he := pullback a b y hy
  rw [model, pullbackSym2_5, Function.comp_apply, coords_ingoing] at he
  have hd : (jacobianMat5 ingoing y).det ≠ 0 := by
    rw [ingoing_det hy]
    have hr := hy.1
    positivity
  rw [inverse_pullback _ _ hd, ← he, dr_chart hy, inverse_eq _ _ _ hy.1 hy.2.1 hy.2.2]

private theorem smooth_radial_form (a b : ℝ) (p : E → E)
    (hp : ∀ i : I, ContDiffOn ℝ ∞ (fun x => p x i) {x | 0 < r x}) :
    ContDiffOn ℝ ∞ (fun x => form (reference a b x)⁻¹ (p x) (n x)) {x | 0 < r x} := by
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  exact ((Coordinate.smooth_inv (smooth a b) (fun _ hx => (det_neg a b hx).ne) i j).mul
    (hp i)).mul (smooth_n j)

theorem radial (a b : ℝ) {x : E} (hx : 0 < r x) :
    form (reference a b x)⁻¹ (n x) (n x) =
      delta a b (mass a b) (r x) / (r x ^ 2 * omega a b x) := by
  refine extend (smooth_radial_form a b n smooth_n)
    (g := fun w => delta a b (mass a b) (r w) / (r w ^ 2 * omega a b w)) ?_ ?_ hx
  · refine ContDiffOn.div ?_ ((smooth_r.pow 2).mul (smooth_omega a b)) ?_
    · unfold delta
      have hr := smooth_r
      fun_prop
    · intro w hw
      exact mul_ne_zero (pow_ne_zero _ (show 0 < r w from hw).ne') (omega_pos hw a b).ne'
  intro y hy
  rw [on_belt a b hy, dr_chart hy, omega_cart a b hy, r_cart hy]
  simp [form, inverse, e, Fin.sum_univ_five, div_eq_mul_inv, mul_comm]

theorem time_radial (a b : ℝ) {x : E} (hx : 0 < r x) :
    form (reference a b x)⁻¹ (e 0) (n x) = mass a b / omega a b x := by
  refine extend (smooth_radial_form a b (fun _ => e 0) (fun _ => contDiffOn_const))
    (g := fun w => mass a b / omega a b w)
    (contDiffOn_const.div (smooth_omega a b) (fun _ hw => (omega_pos hw a b).ne')) ?_ hx
  intro y hy
  rw [on_belt a b hy, dt_chart hy, omega_cart a b hy]
  have hr := hy.1
  have hs := sigma_pos a b hr hy.2.1 hy.2.2
  simp [form, inverse, e, Fin.sum_univ_five, delta]
  field_simp
  ring

theorem null (a b : ℝ) {x : E} (hx : r x = 1) :
    form (reference a b x)⁻¹ (fun i => D i r x) (fun i => D i r x) = 0 := by
  have hr : 0 < r x := by rw [hx]; exact zero_lt_one
  rw [funext (D_r hr), radial a b hr, hx]
  simp [delta, mass]

end Ref

end TruthMines.Results.MyersPerryRigidity
