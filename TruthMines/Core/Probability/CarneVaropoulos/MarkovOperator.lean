/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.SchurIntegral
public import TruthMines.Core.Probability.CarneVaropoulos.Operator
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Reversible Markov operators on countable state spaces

A Markov kernel reversible for a measure with positive finite atoms defines
the actual self-adjoint contraction on complex L² of that measure.
Its matrix coefficients on singleton indicators are the kernel powers.
The reversing measure need not be finite.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace
open TruthMines.Core.OperatorTheory

namespace TruthMines.Core.Probability.CarneVaropoulos

variable {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]

omit [MeasurableSingletonClass X] in
private theorem atom_sigmaFinite (π : Measure X)
    (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞) : SigmaFinite π := by
  apply Measure.sigmaFinite_of_countable (Set.countable_range fun x : X => ({x} : Set X))
  · rintro _ ⟨x, rfl⟩
    exact (hπ x).2
  · ext x
    simp

omit [MeasurableSingletonClass X] in
private theorem all_of_ae (π : Measure X)
    (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞) {p : X → Prop} (h : ∀ᵐ x ∂π, p x) :
    ∀ x, p x :=
  fun x => (ae_iff_of_countable.mp h) x (hπ x).1.ne'

omit [Countable X] [MeasurableSingletonClass X] in
private theorem mass_pos (π : Measure X)
    (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞) (x : X) : 0 < π.real {x} :=
  ENNReal.toReal_pos_iff.mpr (hπ x)

variable (κ : Kernel X X) [IsMarkovKernel κ] (π : Measure X)

omit [Countable X] [IsMarkovKernel κ] in
/-- Detailed balance on singleton states, obtained from native reversibility. -/
theorem singleton_balance (hrev : κ.IsReversible π) (x y : X) :
    κ x {y} * π {x} = κ y {x} * π {y} := by
  have h := hrev (measurableSet_singleton x) (measurableSet_singleton y)
  simpa only [lintegral_singleton] using h

omit [Countable X] [IsMarkovKernel κ] in
private theorem balance_real (hrev : κ.IsReversible π) (x y : X) :
    (κ x).real {y} * π.real {x} = (κ y).real {x} * π.real {y} := by
  have h := congrArg ENNReal.toReal (singleton_balance κ π hrev x y)
  simpa only [ENNReal.toReal_mul, measureReal_def] using h

/-- The transition density relative to the reversing atom measure. -/
def transitionDensity (z : X × X) : ℂ :=
  (((κ z.1).real {z.2}) / π.real {z.2} : ℝ)

omit [Countable X] [IsMarkovKernel κ] in
private theorem transitionDensity_symm
    (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞) (hrev : κ.IsReversible π) (x y : X) :
    transitionDensity κ π (x,y) = transitionDensity κ π (y,x) := by
  unfold transitionDensity
  congr 1
  apply (div_eq_div_iff (mass_pos π hπ y).ne' (mass_pos π hπ x).ne').2
  exact balance_real κ π hrev x y

omit [Countable X] [MeasurableSingletonClass X] in
private theorem density_enorm_mul
    (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞) (x y : X) :
    ‖transitionDensity κ π (x,y)‖ₑ * π {y} = κ x {y} := by
  have hm := mass_pos π hπ y
  rw [← ofReal_norm]
  unfold transitionDensity
  simp only [Complex.norm_real, Real.norm_of_nonneg (div_nonneg measureReal_nonneg hm.le)]
  rw [ENNReal.ofReal_div_of_pos hm, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (hπ y).2.ne,
    ENNReal.div_mul_cancel (hπ y).1.ne' (hπ y).2.ne]

private theorem row_integral
    (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞) (x : X) :
    (∫⁻ y, ‖transitionDensity κ π (x,y)‖ₑ ∂π) = 1 := by
  rw [lintegral_countable']
  simp_rw [density_enorm_mul κ π hπ]
  have h := lintegral_countable' (μ := κ x) (fun _ => (1 : ℝ≥0∞))
  simpa only [lintegral_const, one_mul, measure_univ] using h.symm

/-- The Schur construction of the bounded transition operator. -/
theorem exists_markovOperator
    (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞) (hrev : κ.IsReversible π) :
    ∃ T : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π, ‖T‖ ≤ 1 ∧
      IsIntegralOperator (fun z => transitionDensity κ π z • ContinuousLinearMap.id ℂ ℂ) T := by
  let : SigmaFinite π := atom_sigmaFinite π hπ
  have hmeas : AEStronglyMeasurable (transitionDensity κ π) (π.prod π) :=
    (measurable_of_countable _).stronglyMeasurable.aestronglyMeasurable
  obtain ⟨T, hT, _⟩ := schur_test_smul_unweighted (μ := π) (ν := π) (F := ℂ)
    (transitionDensity κ π) hmeas 1 1
    (ae_of_all _ fun x => by rw [row_integral κ π hπ x]; simp)
    (ae_of_all _ fun y => by
      simp_rw [transitionDensity_symm κ π hπ hrev (y := y)]
      rw [row_integral κ π hπ y]
      simp)
  exact ⟨T, by simpa using hT.1, hT.2⟩

/-- The genuine L² Markov operator, obtained from the integral Schur test. -/
def markovOperator (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞) (hrev : κ.IsReversible π) :
    Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  (exists_markovOperator κ π hπ hrev).choose

theorem norm_markovOperator_le_one (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞)
    (hrev : κ.IsReversible π) : ‖markovOperator κ π hπ hrev‖ ≤ 1 :=
  (exists_markovOperator κ π hπ hrev).choose_spec.1

private theorem markovOperator_spec (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞)
    (hrev : κ.IsReversible π) :
    IsIntegralOperator
      (fun z => transitionDensity κ π z • ContinuousLinearMap.id ℂ ℂ)
      (markovOperator κ π hπ hrev) :=
  (exists_markovOperator κ π hπ hrev).choose_spec.2

/-- The operator is the actual transition sum at every state, not merely
an abstract contraction satisfying locality assumptions. -/
theorem markovOperator_apply (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞)
    (hrev : κ.IsReversible π) (f : Lp ℂ 2 π) (x : X) :
    markovOperator κ π hπ hrev f x = ∑' y, ((κ x).real {y}) • f y := by
  let K := fun y => (transitionDensity κ π (x,y) • ContinuousLinearMap.id ℂ ℂ) (f y)
  have hh := markovOperator_spec κ π hπ hrev
  have hi : Integrable K π := all_of_ae π hπ (hh.integrable_ae f) x
  have he : markovOperator κ π hπ hrev f x = ∫ y, K y ∂π :=
    all_of_ae π hπ (hh.apply_ae f) x
  rw [he, integral_countable hi]
  congr 1
  funext y
  simp only [K, smul_apply, ContinuousLinearMap.id_apply, transitionDensity,
    Complex.real_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1
  rw [mul_comm, div_mul_cancel₀ _ (mass_pos π hπ y).ne']

/-- The actual unit-valued singleton indicator in L². -/
def stateIndicator (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞) (x : X) : Lp ℂ 2 π :=
  indicatorConstLp 2 (measurableSet_singleton x) (hπ x).2.ne (1 : ℂ)

private theorem stateIndicator_apply [DecidableEq X] (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞) (x y : X) :
    stateIndicator π hπ y x = if x = y then 1 else 0 := by
  classical
  have h := all_of_ae π hπ
    (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_singleton y)
      (hμs := (hπ y).2.ne) (c := (1:ℂ))) x
  simpa [stateIndicator, Pi.single_apply, eq_comm] using h

omit [Countable X] in
private theorem inner_stateIndicator (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞)
    (x : X) (f : Lp ℂ 2 π) :
    ⟪stateIndicator π hπ x, f⟫_ℂ = π.real {x} • f x := by
  rw [stateIndicator, L2.inner_indicatorConstLp_one, integral_singleton]

omit [Countable X] in
private theorem stateIndicator_separates (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞)
    (f g : Lp ℂ 2 π)
    (h : ∀ x, ⟪stateIndicator π hπ x, f⟫_ℂ = ⟪stateIndicator π hπ x, g⟫_ℂ) : f = g := by
  apply Lp.ext
  apply ae_of_all
  intro x
  have hx := h x
  rw [inner_stateIndicator, inner_stateIndicator] at hx
  exact (smul_right_injective ℂ (mass_pos π hπ x).ne') hx

theorem norm_stateIndicator (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞) (x : X) :
    ‖stateIndicator π hπ x‖ = Real.sqrt (π.real {x}) := by
  classical
  have hs := inner_self_eq_norm_sq (𝕜 := ℂ) (stateIndicator π hπ x)
  rw [inner_stateIndicator, stateIndicator_apply, ite_eq_left rfl, Complex.real_smul,
    mul_one] at hs
  change π.real {x} = ‖stateIndicator π hπ x‖ ^ 2 at hs
  rw [hs, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

private theorem markovOperator_indicator (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞)
    (hrev : κ.IsReversible π) (x y : X) :
    markovOperator κ π hπ hrev (stateIndicator π hπ y) x = ((κ x).real {y} : ℂ) := by
  classical
  rw [markovOperator_apply, tsum_eq_single y]
  · rw [stateIndicator_apply, ite_eq_left rfl, Complex.real_smul, mul_one]
  · intro z hz
    rw [stateIndicator_apply, ite_eq_right hz, smul_zero]

/-- Reversibility implies self-adjointness of the actual Markov operator. -/
theorem markovOperator_isSelfAdjoint (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞)
    (hrev : κ.IsReversible π) : IsSelfAdjoint (markovOperator κ π hπ hrev) := by
  let P := markovOperator κ π hπ hrev
  have hP (y : X) : P.adjoint (stateIndicator π hπ y) = P (stateIndicator π hπ y) := by
    apply stateIndicator_separates π hπ
    intro x
    rw [P.adjoint_inner_right, ← inner_conj_symm]
    dsimp only [P]
    rw [inner_stateIndicator, inner_stateIndicator, markovOperator_indicator,
      markovOperator_indicator]
    simp only [Complex.real_smul, ← Complex.ofReal_mul, Complex.conj_ofReal]
    congr 1
    simpa only [mul_comm] using (balance_real κ π hrev x y).symm
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  apply ContinuousLinearMap.ext
  intro f
  apply stateIndicator_separates π hπ
  intro x
  change ⟪stateIndicator π hπ x, P.adjoint f⟫_ℂ = ⟪stateIndicator π hπ x, P f⟫_ℂ
  rw [P.adjoint_inner_right, ← hP x, P.adjoint_inner_left]

omit [Countable X] [MeasurableSingletonClass X] in
private theorem markovKernel_pow (n : ℕ) : IsMarkovKernel (κ^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    change IsMarkovKernel Kernel.id
    infer_instance
  | succ n ih =>
    rw [pow_succ]
    change IsMarkovKernel ((κ^n) ∘ₖ κ)
    let : IsMarkovKernel (κ^n) := ih
    infer_instance

/-- Actual matrix elements of the operator powers, identified with native
kernel powers by the Chapman--Kolmogorov equation. -/
theorem markovOperator_pow_indicator (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞)
    (hrev : κ.IsReversible π) (n : ℕ) (x y : X) :
    ((markovOperator κ π hπ hrev)^n) (stateIndicator π hπ y) x =
      (((κ^n) x).real {y} : ℂ) := by
  classical
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_apply_eq_self, stateIndicator_apply, pow_zero]
    change (if x = y then (1:ℂ) else 0) = ((Kernel.id x).real {y} : ℂ)
    rw [Kernel.id_apply, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases h : x = y <;> simp [h]
  | succ n ih =>
    let : IsMarkovKernel (κ^n) := markovKernel_pow κ n
    rw [pow_succ', mul_apply_eq_comp, markovOperator_apply]
    simp_rw [ih, Complex.real_smul, ← Complex.ofReal_mul]
    rw [← Complex.ofReal_tsum, measureReal_def, show n+1 = 1+n by omega,
      κ.pow_add_apply_eq_lintegral 1 n x (measurableSet_singleton y), pow_one,
      lintegral_countable', ENNReal.tsum_toReal_eq
        (fun z => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
    congr 1
    congr 1
    funext z
    simp only [measureReal_def, ENNReal.toReal_mul, mul_comm]

/-- Native transition kernels are the singleton matrix coefficients of the
actual L² operator powers, multiplied by the reversing mass at the input. -/
theorem inner_markovOperator_pow (hπ : ∀ x, 0 < π {x} ∧ π {x} < ∞)
    (hrev : κ.IsReversible π) (n : ℕ) (x y : X) :
    ⟪stateIndicator π hπ x,
      ((markovOperator κ π hπ hrev)^n) (stateIndicator π hπ y)⟫_ℂ =
      (π.real {x} : ℂ) * (((κ^n) x).real {y} : ℂ) := by
  rw [inner_stateIndicator, markovOperator_pow_indicator, Complex.real_smul]

end TruthMines.Core.Probability.CarneVaropoulos
