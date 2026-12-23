module

public import TruthMines.KugaSatakeContractions.EvenCoefficients
public import Mathlib.LinearAlgebra.Trace

/-!
# Conjugation and trace over the two coefficient fields

Use the canonical base change isomorphism to compute the rational
trace of the conjugate tensor in the real Clifford model.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {q r : QuadraticForm ℚ V}

/-- Contract after conjugating the entire prescribed tensor by U. -/
def single {W : Type*} [AddCommGroup W] [Module ℚ W] {s : QuadraticForm ℚ W}
    (U : even q ≃ₗ[ℚ] even s) (e : V) (d : W) (x : V) (y : W) : ℚ :=
  LinearMap.trace ℚ (even s) (U.conj (Spin.kappa q e x) * Spin.kappa s d y)

theorem trace_real [FiniteDimensional ℚ V]
    (f : Module.End ℚ (even r)) (g : Module.End ℝ (even (realForm r)))
    (h : ∀ c, g (realize r c) = realize r (f c)) :
    LinearMap.trace ℝ (even (realForm r)) g =
      ((LinearMap.trace ℚ (even r) f : ℚ) : ℝ) := by
  let : FiniteDimensional ℚ (even r) := even_finite r
  let E := (scalarEquiv r).toLinearEquiv
  have he : g = E.conj (f.baseChange ℝ) := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := E.surjective x
    change g (E z) = E (f.baseChange ℝ (E.symm (E z)))
    rw [E.symm_apply_apply]
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add, map_add, map_add, map_add, hz, hw]
    | tmul a c =>
      change g (scalarEquiv r (a ⊗ₜ[ℚ] c)) = scalarEquiv r (f.baseChange ℝ (a ⊗ₜ[ℚ] c))
      rw [LinearMap.baseChange_tmul, scalar_tmul, map_smul, h, scalar_tmul]
  rw [he, LinearMap.trace_conj', LinearMap.trace_baseChange, eq_ratCast]

/-- Real trace, with independent maps in the forward and backward positions. -/
def realTrace (L : even (realForm q) →ₗ[ℝ] even (realForm r))
    (R : even (realForm r) →ₗ[ℝ] even (realForm q)) (e d x y : Space V) : ℝ :=
  LinearMap.trace ℝ (even (realForm r))
    (((L.comp (Spin.kappa (realForm q) e x)).comp R) * Spin.kappa (realForm r) d y)

theorem real_single [FiniteDimensional ℚ V] (U : even q ≃ₗ[ℚ] even r)
    (L : even (realForm q) →ₗ[ℝ] even (realForm r))
    (R : even (realForm r) →ₗ[ℝ] even (realForm q))
    (hL : ∀ c, L (realize q c) = realize r (U c))
    (hR : ∀ c, R (realize r c) = realize q (U.symm c))
    (e d x y : V) :
    realTrace L R (inc e) (inc d) (inc x) (inc y) = (single U e d x y : ℝ) := by
  apply trace_real
  intro c
  change L (Spin.kappa (realForm q) (inc e) (inc x)
      (R (Spin.kappa (realForm r) (inc d) (inc y) (realize r c)))) =
    realize r (U (Spin.kappa q e x (U.symm (Spin.kappa r d y c))))
  rw [← realize_kappa, hR, ← realize_kappa, hL]
end Descent

end KS

end TruthMines.KugaSatakeContractions
