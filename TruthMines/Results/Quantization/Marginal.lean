module

public import TruthMines.Results.Quantization.Line
public import TruthMines.Results.Quantization.Normal

/-!
# Gaussian marginals with the squared Hilbert distance gain

The correction is kept at each step of the coordinate induction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

structure UnitWeight {X : Type*} [TopologicalSpace X] (f : X → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x, 0 < f x
  le : ∀ x, f x ≤ 1

namespace UnitWeight

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → ℝ}

theorem norm_le (h : UnitWeight f) (x : X) : ‖f x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (h.pos x)]
  exact h.le x

theorem comp (h : UnitWeight f) {g : Y → X} (hg : Continuous g) :
    UnitWeight (fun y => f (g y)) := ⟨h.cont.comp hg, fun _ => h.pos _, fun _ => h.le _⟩

theorem mul (h : UnitWeight f) {g : X → ℝ} (k : UnitWeight g) :
    UnitWeight (fun x => f x * g x) :=
  ⟨h.cont.mul k.cont, fun _ => mul_pos (h.pos _) (k.pos _),
    fun _ => unit_mul (h.le _) (k.pos _).le (k.le _)⟩

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}

theorem integ [IsFiniteMeasure μ] (h : UnitWeight f) : Integrable f μ :=
  (integrable_const (1:ℝ)).mono' h.cont.aestronglyMeasurable (ae_of_all _ h.norm_le)

theorem mean_pos [IsProbabilityMeasure μ] (h : UnitWeight f) : 0 < ∫ x, f x ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (h.pos x).le) h.integ).mpr
  rw [show Function.support f = univ by ext x; simp [Function.mem_support, (h.pos x).ne']]
  simp

theorem mean_le [IsProbabilityMeasure μ] (h : UnitWeight f) : (∫ x, f x ∂μ) ≤ 1 := by
  simpa using integral_mono (h.integ (μ := μ)) (integrable_const (1:ℝ)) h.le

theorem marginal [FirstCountableTopology Y] {g : Y → X → ℝ} (μ : Measure X)
    [IsProbabilityMeasure μ] (h : ∀ y, UnitWeight (g y))
    (hc : ∀ x, Continuous (fun y => g y x)) :
    UnitWeight (fun y => ∫ x, g y x ∂μ) :=
  ⟨continuous_of_dominated (fun y => (h y).cont.aestronglyMeasurable)
    (fun y => ae_of_all _ (h y).norm_le) (integrable_const (1:ℝ)) (ae_of_all _ hc),
    fun y => (h y).mean_pos, fun y => (h y).mean_le⟩

end UnitWeight

theorem bell_weight : UnitWeight bell := ⟨continuous_bell, bell_pos, bell_le⟩


theorem quad_mix {a b : ℝ} (hab : a+b=1) (x y : ℝ) :
    (a*x+b*y)^2 = a*x^2+b*y^2-a*b*(x-y)^2 := by
  linear_combination (a*x^2 + b*y^2) * hab

theorem normal_marginal {P : Prop} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) {f g h : ℝ → ℝ} (hf : UnitWeight f) (hg : UnitWeight g)
    (hh : UnitWeight h)
    (hl : ∀ x y, Bound P (a * log (f x) + b * log (g y))
      (log (h (a*x + b*y)) + (c + a*b/2 * (x-y)^2))) :
    Bound P (a * log (∫ x, f x ∂normal) + b * log (∫ y, g y ∂normal))
      (log (∫ z, h z ∂normal) + c) := by
  have hi {p : ℝ → ℝ} (hp : UnitWeight p) : Integrable (fun x => bell x * p x) :=
    bell_int.mul_bdd hp.cont.aestronglyMeasurable (ae_of_all _ hp.norm_le)
  have he (x y : ℝ) : Bound P (a * log (bell x * f x) + b * log (bell y * g y))
      (log (exp c * (bell (a*x+b*y) * h (a*x+b*y)))) := by
    rw [log_mul (bell_pos _).ne' (hf.pos _).ne', log_mul (bell_pos _).ne' (hg.pos _).ne',
      log_mul (exp_pos _).ne' (mul_pos (bell_pos _) (hh.pos _)).ne', log_exp,
      log_mul (bell_pos _).ne' (hh.pos _).ne', log_bell, log_bell, log_bell, quad_mix hab]
    have he := (hl x y).add_left (a * (log (√(2*π))⁻¹ - x^2/2) +
      b * (log (√(2*π))⁻¹ - y^2/2))
    convert he using 1
    · ring
    · linear_combination -log (√(2*π))⁻¹ * hab
  have ht := line_marginal ha hb hab (bell_weight.mul hf).cont (bell_weight.mul hg).cont
    (continuous_const.mul (bell_weight.mul hh).cont)
    (hi hf) (hi hg) ((hi hh).const_mul (exp c))
    (bell_weight.mul hf).pos (bell_weight.mul hg).pos
    (fun x => mul_pos (exp_pos c) ((bell_weight.mul hh).pos x)) he
  simp only [Pi.mul_apply] at ht
  rw [integral_const_mul, ← normal_integral, ← normal_integral, ← normal_integral,
    log_mul (exp_pos _).ne' hh.mean_pos.ne', log_exp, add_comm c] at ht
  exact ht

end TruthMines.Results.Quantization
