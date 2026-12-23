module

public import TruthMines.KugaSatakeContractions.Orbit

/-!
# Descent of the prescribed tensor

Each real comparison isometry sends the target tensor to an admissible
tensor for the transported auxiliary vector. Its right translates supply
all other auxiliaries. The real operator span on the vector input can
then be used without changing any rational auxiliary.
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
  {P : Frame (realForm q)} {T : Frame (realForm r)}

/-- Real operators which recover rational coefficients from the target
tensor with unchanged vector input. -/
def recovers (P : Frame (realForm q)) (T : Frame (realForm r)) (d : V) :
    Submodule ℝ (Module.End ℝ (Space V)) where
  carrier := {b | ∀ (ψ : Coeff) (e : V),
    (fun x c => project q ψ (Spin.kappa (realForm q) (inc e) (b (inc x)) (realize q c))) ∈
      fixed P T d}
  zero_mem' := by
    intro ψ e
    simp
    exact (fixed P T d).zero_mem
  add_mem' := by
    intro b b' hb hb' ψ e
    simp only [LinearMap.add_apply, map_add]
    exact (fixed P T d).add_mem (hb ψ e) (hb' ψ e)
  smul_mem' := by
    intro t b hb ψ e
    simp only [LinearMap.smul_apply, map_smul (Spin.kappa (realForm q) (inc e)), project_scale]
    exact hb (ψ.comp (LinearMap.mulLeft ℚ t)) e

theorem recover_isometry [FiniteDimensional ℚ V]
    (g : (realForm r).IsometryEquiv (realForm q))
    (h : Matches T P (Spin.evenEquiv g)) {d : V} (hd : r d ≠ 0) :
    g.toLinearEquiv.toLinearMap ∈ recovers P T d := by
  let : FiniteDimensional ℝ (even (realForm q)) := even_real_finite q
  have hv : realForm q (g (inc d)) ≠ 0 := by
    rw [g.map_app, realForm_inc]
    exact_mod_cast hd
  intro ψ e
  suffices hmem : (Spin.kappa (realForm q) (inc e)).comp g.toLinearEquiv.toLinearMap ∈
      admissible P T d from hmem ψ
  refine Spin.all_auxiliaries hv _ _ (fun R hz => ?_) _
  have hR := admissible_right h.symm R hz d
  convert hR using 1
  refine LinearMap.ext fun x => LinearMap.ext fun c => ?_
  rw [conjugates_apply, conjugates_apply]
  change R.symm (Spin.kappa (realForm q) (g (inc d)) (g x) (R c)) =
    R.symm (Spin.evenEquiv g (Spin.kappa (realForm r) (inc d) x
      (Spin.evenEquiv g.symm (R c))))
  have he := Spin.natural g.symm (g (inc d)) (g x) (R c)
  rw [g.symm_apply_apply, g.symm_apply_apply] at he
  exact congrArg R.symm he.symm

theorem recover_id {d : V} (h : (LinearMap.id : Module.End ℝ (Space V)) ∈ recovers P T d)
    (e : V) : (fun x c => Spin.kappa q e x c) ∈ fixed P T d := by
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hh := h ψ e
  simpa only [LinearMap.id_apply, ← realize_kappa, project_realize, hψ, one_smul] using hh

end Descent

end KS

end TruthMines.KugaSatakeContractions
