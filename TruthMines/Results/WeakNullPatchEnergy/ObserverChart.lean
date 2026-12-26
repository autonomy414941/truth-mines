module

public import TruthMines.Results.WeakNullPatchEnergy.PulseBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Finite uniform chart constants for the witness -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

namespace Concentration

open Optical

/-- Time u+v and longitudinal space u-v put the metric in an
orthogonal time gauge. -/
def axes : Event ≃L[ℝ] Event :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => (z.1 + z.2.2,z.2.1,z.2.2 - z.1)
    invFun := fun z => ((z.1-z.2.2)/2,z.2.1,(z.1+z.2.2)/2)
    map_add' := by intro x y; ext <;> simp <;> ring
    map_smul' := by intro c x; ext <;> simp <;> ring
    left_inv := by intro x; ext <;> simp <;> ring
    right_inv := by intro x; ext <;> simp <;> ring }

def chart : Chart := axes.toHomeomorph.toOpenPartialHomeomorph

def jac : Event →L[ℝ] Event := axes.toContinuousLinearMap

lemma coordinates (X : Event) : jac X = (X.1 + X.2.2,X.2.1,X.2.2 - X.1) := rfl
lemma jacobian : Chart.J chart = fun _ => jac :=
  funext (fun _ => axes.hasFDerivAt.fderiv)

lemma time_deriv (p X : Event) : Chart.dt chart p X = X.1 + X.2.2 := by
  rw [Chart.dt,jacobian,coordinates]

lemma vertical (p : Event) : Chart.vertical chart p = (1/2,0,1/2) := by
  change fderiv ℝ axes.symm (axes p) (1,0,0) = _
  rw [axes.symm.hasFDerivAt.fderiv]
  change (((1:ℝ)-0)/2,(0:Plane),((1:ℝ)+0)/2) = _
  norm_num

lemma attached : Chart.Attached chart :=
  ⟨subset_univ _,fun _ _ => axes.contDiff.contDiffAt,
    fun _ _ => axes.symm.contDiff.contDiffAt,axes.continuous.continuousOn,
    axes.injective.injOn⟩

lemma v_le (X : Event) : |X.1| ≤ ‖jac X‖ := by
  have h1 := abs_le.mp (abs_v (jac X))
  have h2 := abs_le.mp (abs_u (jac X))
  simp only [coordinates] at h1 h2
  rw [coordinates,abs_le]
  constructor <;> linarith

lemma u_le (X : Event) : |X.2.2| ≤ ‖jac X‖ := by
  have h1 := abs_le.mp (abs_v (jac X))
  have h2 := abs_le.mp (abs_u (jac X))
  simp only [coordinates] at h1 h2
  rw [coordinates,abs_le]
  constructor <;> linarith

lemma x_le (X : Event) : ‖X.2.1‖ ≤ ‖jac X‖ := norm_x (jac X)

variable {p : Event} {K : ℝ}

lemma metric_axes (p X Z : Event) :
    pulse.metric p X Z = -(jac X).1 * (jac Z).1 + (jac X).2.2 * (jac Z).2.2 +
      pulse.γ p X.2.1 Z.2.1 := by
  rw [metric_eq,gamma_eq,coordinates,coordinates]
  dsimp
  ring

lemma metric_axes_bound (hp : p ∈ slab) (hK : 10 ≤ K) (X Z : Event) :
    |pulse.metric p X Z| ≤ K * ‖jac X‖ * ‖jac Z‖ := by
  rw [metric_axes]
  have a : |-(jac X).1 * (jac Z).1| ≤ ‖jac X‖ * ‖jac Z‖ := by
    rw [abs_mul,abs_neg]
    exact mul_le_mul (abs_v _) (abs_v _) (abs_nonneg _) (norm_nonneg _)
  have b : |(jac X).2.2 * (jac Z).2.2| ≤ ‖jac X‖ * ‖jac Z‖ := by
    rw [abs_mul]
    exact mul_le_mul (abs_u _) (abs_u _) (abs_nonneg _) (norm_nonneg _)
  have c : |pulse.γ p X.2.1 Z.2.1| ≤ 5*‖jac X‖*‖jac Z‖ :=
    (gamma_major hp _ _).trans (by gcongr; exact x_le _; exact x_le _)
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add a b)) c
    ).trans ?_)
  calc
    _ = 7 * ‖jac X‖ * ‖jac Z‖ := by ring
    _ ≤ _ := by gcongr; linarith

lemma norm_sq_axes (hp : p ∈ slab) (Z : Event) :
    ‖jac Z‖ ^ 2 ≤ 2 * (pulse.metric p Z Z + (jac Z).1^2) + (jac Z).1 ^ 2 := by
  rw [metric_axes]
  have h := gamma_minor hp Z.2.1
  have h' : 0 ≤ pulse.γ p Z.2.1 Z.2.1 := by linarith [sq_nonneg ‖Z.2.1‖]
  have hz : ‖(jac Z).2.1‖ = ‖Z.2.1‖ := rfl
  rw [Prod.norm_def,Prod.norm_def (jac Z).2,hz,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |(jac Z).1| (max ‖Z.2.1‖ |(jac Z).2.2|) with hc | hc
  · rw [max_eq_right hc]
    rcases le_total ‖Z.2.1‖ |(jac Z).2.2| with hd | hd
    · rw [max_eq_right hd,sq_abs]
      nlinarith [sq_nonneg (jac Z).2.2,sq_nonneg (jac Z).1]
    rw [max_eq_left hd]
    nlinarith [sq_nonneg (jac Z).2.2,sq_nonneg (jac Z).1]
  rw [max_eq_left hc,sq_abs]
  nlinarith [sq_nonneg (jac Z).2.2]

lemma cone (hp : p ∈ slab) (hK : 10 ≤ K)
    (Z : Event) (hz : pulse.metric p Z Z = 0) :
    ‖jac Z‖ ≤ K * |(jac Z).1| := by
  have h := norm_sq_axes hp Z
  rw [hz] at h
  have hk : 0 < K := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_abs]
  apply h.trans
  nlinarith only [mul_le_mul_of_nonneg_right (show 3 ≤ K^2 by nlinarith)
    (sq_nonneg (jac Z).1)]

def factor := max 10 (max |jac.det| (1/|jac.det|))

lemma factor_min : 10 ≤ factor := le_max_left _ _

lemma uniform (hp : p ∈ slab) : Chart.UniformAt pulse chart factor p := by
  have hK := factor_min
  have hd : 0 < |jac.det| := abs_pos.mpr axes.toLinearEquiv.isUnit_det'.ne_zero
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [jacobian,div_le_iff₀ (by linarith : 0 < factor),mul_comm]
    exact (div_le_iff₀ hd).mp ((le_max_right _ _).trans (le_max_right _ _))
  · rw [jacobian]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [jacobian]
    exact metric_axes_bound hp hK
  · rw [vertical,metric_eq]
    norm_num [B]
  · rw [vertical]; norm_num
  · rw [vertical]; norm_num
  · rw [time_deriv]; norm_num [U]
  · rw [time_deriv]; norm_num [L]
  · intro Z hz
    rw [Chart.dt,jacobian] at hz
    rw [jacobian]
    have h := norm_sq_axes hp Z
    rw [hz] at h
    have h0 : 0 ≤ pulse.metric p Z Z := by nlinarith [sq_nonneg ‖jac Z‖]
    nlinarith only [h,mul_le_mul_of_nonneg_right hK h0,h0]
  · intro Z hz
    rw [Chart.dt,jacobian]
    exact cone hp hK Z hz
  intro Z hz
  rw [jacobian,vertical]
  have he : pulse.metric p (1/2,0,1/2) Z = -(jac Z).1 := by
    rw [metric_eq,coordinates]
    simp [B]
    ring
  rw [he,abs_neg]
  exact cone hp hK Z hz

end Concentration

end TruthMines.Results.WeakNullPatchEnergy

