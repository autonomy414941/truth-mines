module

public import TruthMines.KugaSatakeContractions.Rotation
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Simplicity for periods without rational (1,1) classes

Rational maps are determined on the period plane. Between two such Hodge
structures every nonzero Hodge morphism is bijective.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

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

theorem dual_zero {x : V} (h : ∀ f : V →ₗ[ℚ] ℚ, f x = 0) : x = 0 := by
  by_contra hn
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  exact zero_ne_one ((h f).symm.trans hf)

theorem evaluate_polar (q : QuadraticForm ℚ V) (v : V) (x : Space V) :
    evaluateReal (q.polarBilin v) x = QuadraticMap.polar (realForm q) x (inc v) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, QuadraticMap.polar_add_left, hx, hy]
  | tmul c y =>
    rw [← smul_inc, map_smul, QuadraticMap.polar_smul_left, evaluate_inc, polar_inc]
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm _ v y]

theorem evaluateReal_zero (x : Space V) : evaluateReal (0 : V →ₗ[ℚ] ℚ) x = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | tmul c y => rw [← smul_inc, map_smul, evaluate_inc]; simp

theorem evaluateReal_sub (f g : V →ₗ[ℚ] ℚ) (x : Space V) :
    evaluateReal (f - g) x = evaluateReal f x - evaluateReal g x := by
  simp only [evaluateReal, LinearMap.comp_apply, LinearMap.baseChange_sub,
    LinearMap.sub_apply, map_sub]

theorem evaluateReal_comp {W : Type*} [AddCommGroup W] [Module ℚ W]
    (f : W →ₗ[ℚ] ℚ) (L : V →ₗ[ℚ] W) (x : Space V) :
    evaluateReal (f.comp L) x = evaluateReal f (L.baseChange ℝ x) := by
  simp only [evaluateReal, LinearMap.comp_apply, LinearMap.baseChange_comp]

namespace Frame

variable {q : QuadraticForm ℚ V} {D : Frame (realForm q)}

/-- The rational quadratic space has no nonzero class orthogonal to
the period plane. -/
def Full (D : Frame (realForm q)) : Prop :=
  ∀ v : V, QuadraticMap.polar (realForm q) D.x (inc v) = 0 →
    QuadraticMap.polar (realForm q) D.y (inc v) = 0 → v = 0

theorem Full.nondegenerate (h : D.Full) : Function.Injective q.polarBilin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  apply h
  · rw [← evaluate_polar, hv, evaluateReal_zero]
  · rw [← evaluate_polar, hv, evaluateReal_zero]

variable [FiniteDimensional ℚ V]

theorem Full.functionals (h : D.Full) {f : V →ₗ[ℚ] ℚ} (hx : evaluateReal f D.x = 0)
    (hy : evaluateReal f D.y = 0) : f = 0 := by
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp h.nondegenerate
  obtain ⟨v, rfl⟩ := sur f
  rw [evaluate_polar] at hx hy
  rw [h v hx hy, map_zero]

/-- Rational linear maps out of the transcendental space are detected
by the period plane, even when the target has no Hodge decomposition. -/
theorem Full.maps {W : Type*} [AddCommGroup W] [Module ℚ W]
    (h : D.Full) {L M : V →ₗ[ℚ] W} (hx : L.baseChange ℝ D.x = M.baseChange ℝ D.x)
    (hy : L.baseChange ℝ D.y = M.baseChange ℝ D.y) : L = M := by
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply dual_zero
  intro f
  have he : f.comp L - f.comp M = 0 := by
    apply h.functionals
    · rw [evaluateReal_sub, evaluateReal_comp, evaluateReal_comp, hx, sub_self]
    · rw [evaluateReal_sub, evaluateReal_comp, evaluateReal_comp, hy, sub_self]
  rw [map_sub]
  exact DFunLike.congr_fun he v

end Frame

end KS

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

/-- Weight-two Hodge morphism on the rational vector spaces. -/
def HodgeMap (P : Frame (realForm q)) (T : Frame (realForm r)) (f : V →ₗ[ℚ] W) : Prop :=
  P.Morphism T (f.baseChange ℝ)

variable {f : V →ₗ[ℚ] W}

theorem invert_pair {a b x y : ℝ} (h : 0 < a ^ 2 + b ^ 2)
    (hx : a * x - b * y = 0) (hy : b * x + a * y = 0) : x = 0 ∧ y = 0 := by
  have ex : (a ^ 2 + b ^ 2) * x = 0 := by linear_combination a * hx + b * hy
  have ey : (a ^ 2 + b ^ 2) * y = 0 := by linear_combination a * hy - b * hx
  exact ⟨(mul_eq_zero.mp ex).resolve_left h.ne', (mul_eq_zero.mp ey).resolve_left h.ne'⟩

namespace HodgeMap

theorem nonzero_axes [FiniteDimensional ℚ V] (h : HodgeMap P T f)
    (hp : P.Full) (hf : f ≠ 0) :
    ∃ a b : ℝ, 0 < a ^ 2 + b ^ 2 ∧ f.baseChange ℝ P.x = a • T.x + b • T.y ∧
      f.baseChange ℝ P.y = (-b) • T.x + a • T.y := by
  obtain ⟨a, b, hx, hy⟩ := h.1
  refine ⟨a, b, ?_, hx, hy⟩
  by_contra! hn
  have ha : a = 0 := by nlinarith [sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a]
  apply hf
  apply hp.maps
  · rw [hx, ha, hb, zero_smul, zero_smul, add_zero]
    simp
  · rw [hy, ha, hb, neg_zero, zero_smul, zero_smul, add_zero]
    simp

theorem injective [FiniteDimensional ℚ V] (h : HodgeMap P T f)
    (hp : P.Full) (hf : f ≠ 0) : Function.Injective f := by
  obtain ⟨a, b, hpos, hx, hy⟩ := h.nonzero_axes hp hf
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hc := Frame.Morphism.coordinates h hx hy (inc v)
  rw [show f.baseChange ℝ (inc v) = inc (f v) from LinearMap.baseChange_tmul _ _ _,
    hv, map_zero, QuadraticMap.polar_zero_right, QuadraticMap.polar_zero_right] at hc
  obtain ⟨hx', hy'⟩ := invert_pair hpos hc.1.symm hc.2.symm
  exact hp v hx' hy'

theorem surjective [FiniteDimensional ℚ V] [FiniteDimensional ℚ W] (h : HodgeMap P T f)
    (hp : P.Full) (ht : T.Full) (hf : f ≠ 0) : Function.Surjective f := by
  obtain ⟨a, b, hpos, hx, hy⟩ := h.nonzero_axes hp hf
  rw [← LinearMap.dualMap_injective_iff, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  change g.comp f = 0 at hg
  have he (z : Space V) : evaluateReal g (f.baseChange ℝ z) = 0 := by
    rw [← evaluateReal_comp, hg, evaluateReal_zero]
  have ex := he P.x
  have ey := he P.y
  rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at ex
  rw [hy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at ey
  obtain ⟨hx', hy'⟩ := invert_pair (a := a) (b := -b)
    (x := evaluateReal g T.x) (y := evaluateReal g T.y) (by rwa [neg_sq])
    (by rw [neg_mul, sub_neg_eq_add, ex]) ey
  exact ht.functionals hx' hy'

theorem bijective [FiniteDimensional ℚ V] [FiniteDimensional ℚ W] (h : HodgeMap P T f)
    (hp : P.Full) (ht : T.Full) (hf : f ≠ 0) : Function.Bijective f :=
  ⟨h.injective hp hf, h.surjective hp ht hf⟩

end HodgeMap

end Descent

end KS

end TruthMines.KugaSatakeContractions
