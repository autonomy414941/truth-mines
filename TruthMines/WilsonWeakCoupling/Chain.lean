module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Transfer by a positive continuous symmetric kernel
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- An unnormalized symmetric transfer weight. -/
structure Weight (X : Type*) [TopologicalSpace X] where
  K : X → X → ℝ
  cont : Continuous (Function.uncurry K)
  sym : ∀ x y, K x y = K y x
  pos : ∀ x y, 0 < K x y
  bound : ∀ x y, K x y ≤ 1

variable (μ : Measure X) [IsFiniteMeasure μ]

omit [T2Space X] [SecondCountableTopology X] in
theorem intC {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Integration on continuous real functions, including functions of either sign. -/
def mass : C(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add (intC μ f.continuous) (intC μ g.continuous)
  map_smul' a f := integral_const_mul a f

omit [T2Space X] [SecondCountableTopology X] in
theorem mass_mono {f g : C(X, ℝ)} (h : ∀ x, f x ≤ g x) : mass μ f ≤ mass μ g :=
  integral_mono (intC μ f.continuous) (intC μ g.continuous) h

omit [T2Space X] [SecondCountableTopology X] in
theorem mass_pos [μ.IsOpenPosMeasure] {f : C(X, ℝ)} (h : ∀ x, 0 ≤ f x)
    {x : X} (hx : 0 < f x) : 0 < mass μ f :=
  integral_pos_of_integrable_nonneg_nonzero f.continuous (intC μ f.continuous) h hx.ne'

namespace Weight

variable (W : Weight X)

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem continuous_right (x : X) : Continuous (W.K x) :=
  W.cont.comp (continuous_const.prodMk continuous_id)

def step : Module.End ℝ C(X, ℝ) where
  toFun f := ⟨fun x => ∫ y, W.K x y * f y ∂μ, by
    have h := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x y => W.K x y * f y)
      (W.cont.mul (f.continuous.comp continuous_snd)) isCompact_univ
    simpa only [Measure.restrict_univ] using h⟩
  map_add' f g := by
    ext x
    change (∫ y, W.K x y * (f y + g y) ∂μ) = _ + _
    simp only [mul_add]
    exact integral_add (intC μ ((W.continuous_right x).mul f.continuous))
      (intC μ ((W.continuous_right x).mul g.continuous))
  map_smul' c f := by
    ext x
    change (∫ y, W.K x y * (c * f y) ∂μ) = c * ∫ y, W.K x y * f y ∂μ
    simp_rw [mul_left_comm (W.K x _) c]
    exact integral_const_mul c _

theorem step_apply (f : C(X, ℝ)) (x : X) :
    W.step μ f x = ∫ y, W.K x y * f y ∂μ := rfl

theorem step_nonneg {f : C(X, ℝ)} (hf : ∀ y, 0 ≤ f y) (x : X) :
    0 ≤ W.step μ f x :=
  integral_nonneg fun y => mul_nonneg (W.pos x y).le (hf y)

theorem paired (f g : C(X, ℝ)) :
    mass μ (f * W.step μ g) = mass μ (W.step μ f * g) := by
  have hi : Integrable (Function.uncurry fun x y => f x * (W.K x y * g y)) (μ.prod μ) :=
    intC _ ((f.continuous.comp continuous_fst).mul (W.cont.mul (g.continuous.comp continuous_snd)))
  change (∫ x, f x * (∫ y, W.K x y * g y ∂μ) ∂μ) =
    ∫ y, (∫ x, W.K y x * f x ∂μ) * g y ∂μ
  simp_rw [← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun x => ?_))
  dsimp only
  rw [W.sym x y]
  ring

theorem paired_pow (f g : C(X, ℝ)) (p : ℕ) :
    mass μ (f * (W.step μ ^ p) g) = mass μ ((W.step μ ^ p) f * g) := by
  induction p generalizing f with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, paired, ih, ← Module.End.mul_apply, ← pow_succ,
      pow_succ']

theorem eigen_pow {f : C(X, ℝ)} {r : ℝ} (hf : W.step μ f = r • f) (p : ℕ) :
    (W.step μ ^ p) f = r ^ p • f := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ, Module.End.mul_apply, hf, map_smul, ih,
      smul_smul, pow_succ']

theorem step_pos [μ.IsOpenPosMeasure] {f : C(X, ℝ)} (h : ∀ x, 0 ≤ f x)
    {y : X} (hy : 0 < f y) (x : X) : 0 < W.step μ f x :=
  integral_pos_of_integrable_nonneg_nonzero ((W.continuous_right x).mul f.continuous)
    (intC μ ((W.continuous_right x).mul f.continuous))
    (fun z => mul_nonneg (W.pos x z).le (h z)) (mul_pos (W.pos x y) hy).ne'

theorem step_pow_nonneg {f : C(X, ℝ)} (h : ∀ x, 0 ≤ f x) (p : ℕ) (x : X) :
    0 ≤ (W.step μ ^ p) f x := by
  induction p generalizing x with
  | zero => exact h x
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact W.step_nonneg μ ih x

end Weight

end TruthMines.WilsonWeakCoupling
