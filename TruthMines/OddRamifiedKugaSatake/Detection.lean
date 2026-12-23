module

public import TruthMines.OddRamifiedKugaSatake.SimplePeriod

/-!
# Detecting rational endomorphisms from the distinguished component

Every rational functional takes the projected vectors to the image
of the real quadratic field. A slope outside this field separates the
two rational inputs, including their translates by real multiplication.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM
open scoped TensorProduct QuadraticAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Extend a rational functional to the real scalar extension. -/
def evaluateReal (f : V →ₗ[ℚ] ℚ) : Space V →ₗ[ℝ] ℝ :=
  (TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ).toLinearMap.comp (f.baseChange ℝ)

theorem evaluate_inc (f : V →ₗ[ℚ] ℚ) (x : V) :
    evaluateReal f (inc x) = (f x : ℝ) := by
  change TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ
    (f.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℚ] x)) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
    Rat.smul_def, mul_one]

theorem real_linear_inc (L : Module.End ℚ V) (x : V) :
    L.baseChange ℝ (inc x) = inc (L x) :=
  LinearMap.baseChange_tmul _ _ _

theorem dual_zero {x : V} (h : ∀ f : V →ₗ[ℚ] ℚ, f x = 0) : x = 0 := by
  by_contra hn
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  exact zero_ne_one ((h f).symm.trans hf)

variable [Module (E ℚ) V] [IsScalarTower ℚ (E ℚ) V]

/-- Record the two rational coordinates of the value of a functional. -/
def value (f : V →ₗ[ℚ] ℚ) (L : Module.End ℚ V) (x : V) : E ℚ :=
  ⟨f (L x), f (L (act V x)) / 2⟩

theorem evaluate_plus (f : V →ₗ[ℚ] ℚ) (L : Module.End ℚ V) (x : V) :
    evaluateReal f (L.baseChange ℝ (plus x)) = sigma (value f L x) := by
  rw [plus, map_add, map_smul, real_linear_inc, real_linear_inc, map_add, map_smul,
    evaluate_inc, evaluate_inc, smul_eq_mul, sigma_apply]
  simp [value]
  ring

theorem vanish_from_values (L : Module.End ℚ V) (x : V)
    (h : ∀ f : V →ₗ[ℚ] ℚ, value f L x = 0) :
    L x = 0 ∧ L (act V x) = 0 := by
  constructor
  · exact dual_zero (fun f => congrArg QuadraticAlgebra.re (h f))
  · apply dual_zero
    intro f
    have hv : f (L (act V x)) / 2 = 0 := congrArg QuadraticAlgebra.im (h f)
    linarith only [hv]

theorem vanish_plus (L : Module.End ℚ V) (x : V)
    (h : L.baseChange ℝ (plus x) = 0) : L x = 0 ∧ L (act V x) = 0 := by
  apply vanish_from_values
  intro f
  have he := congrArg (evaluateReal f) h
  rw [evaluate_plus, map_zero] at he
  exact (map_eq_zero_iff sigma sigma.injective).mp he

theorem vanish_slope {t : ℝ} (ht : t ∉ Set.range sigma) (L : Module.End ℚ V) (x y : V)
    (h : L.baseChange ℝ (plus x + t • plus y) = 0) :
    (L x = 0 ∧ L (act V x) = 0) ∧ (L y = 0 ∧ L (act V y) = 0) := by
  have hv (f : V →ₗ[ℚ] ℚ) : value f L x = 0 ∧ value f L y = 0 := by
    have he := congrArg (evaluateReal f) h
    rw [map_add, map_smul, map_add, map_smul, evaluate_plus, evaluate_plus,
      smul_eq_mul, map_zero] at he
    exact slope_split ht _ _ he
  exact ⟨vanish_from_values _ _ (fun f => (hv f).1),
    vanish_from_values _ _ (fun f => (hv f).2)⟩

/-- A rational functional on each real coordinate of the six-space. -/
def component (i : Fin 3) : Six →ₗ[ℚ] ℚ where
  toFun x := (x i).re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem component_plus (i : Fin 3) (x : Six) :
    evaluateReal (component i) (plus x) = sigma (x i) := by
  rw [plus, map_add, map_smul, evaluate_inc, evaluate_inc, smul_eq_mul, sigma_apply]
  simp [component, act_apply, root]
  ring

end KS

end TruthMines.OddRamifiedKugaSatake
