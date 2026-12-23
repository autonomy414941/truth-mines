module

public import TruthMines.OddRamifiedKugaSatake.ExactEnd
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Recovering rational maps from their values on the period

A rational form is determined by its polar pairings with the two real
period vectors. This uses only the absence of rational classes of type
(1,1) in the given quadratic space. No Hodge condition on a candidate
map or polarization is imposed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]


open RM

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

/-- The same detection for a rational change of polarization. -/
theorem Full.forms (h : D.Full) {r r' : QuadraticForm ℚ V}
    (hx : ∀ v, QuadraticMap.polar (realForm r) D.x (inc v) =
      QuadraticMap.polar (realForm r') D.x (inc v))
    (hy : ∀ v, QuadraticMap.polar (realForm r) D.y (inc v) =
      QuadraticMap.polar (realForm r') D.y (inc v)) : r = r' := by
  apply QuadraticMap.ext
  intro v
  have he : r.polarBilin v - r'.polarBilin v = 0 := by
    apply h.functionals
    · rw [evaluateReal_sub, evaluate_polar, evaluate_polar, hx, sub_self]
    · rw [evaluateReal_sub, evaluate_polar, evaluate_polar, hy, sub_self]
  have e := DFunLike.congr_fun (sub_eq_zero.mp he) v
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_self, QuadraticMap.polar_self, two_smul, two_smul] at e
  linarith only [e]

end Frame

end KS

end TruthMines.OddRamifiedKugaSatake
