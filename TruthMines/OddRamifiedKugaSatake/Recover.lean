module

public import TruthMines.OddRamifiedKugaSatake.FixedTensor

/-!
# Rational compatibility from a real span of isometries

Work with a fixed rational tensor on the target. The generating maps
act only on the two weight-one factors. In particular an identity on
the original vector input can be recovered by taking rational
coefficients of a real linear combination of isometries.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]


namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

theorem project_scale (q : QuadraticForm ℚ V) (ψ : Coeff) (t : ℝ)
    (x : even (realForm q)) :
    project q ψ (t • x) = project q (ψ.comp (LinearMap.mulLeft ℚ t)) x := by
  induction x using induction_even with
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy]
  | pure a v => rw [smul_smul, project_pure, project_pure]; rfl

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
  intro ψ e
  have hd' : realForm r (inc d) ≠ 0 := by rw [realForm_inc]; exact_mod_cast hd
  have hm := real_auxiliary h.symm ψ (Spin.correction g.symm (inc e) (inc d)) d
  convert hm using 1
  funext x c
  change project q ψ (Spin.kappa (realForm q) (inc e) (g (inc x)) (realize q c)) = _
  rw [Spin.transport g.symm _ _ (inc d) hd', QuadraticMap.IsometryEquiv.symm_apply_apply,
    Spin.evenEquiv_symm]

theorem recover_id {d : V} (h : (LinearMap.id : Module.End ℝ (Space V)) ∈ recovers P T d)
    (e : V) : (fun x c => Spin.kappa q e x c) ∈ fixed P T d := by
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  have hh := h ψ e
  simpa only [LinearMap.id_apply, ← realize_kappa, project_realize, hψ, one_smul] using hh

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
