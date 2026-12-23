module

public import TruthMines.KugaSatakeContractions.Matching

/-!
# Descent of the prescribed tensor

The right correction can be absorbed in a rational Hodge map after taking
coefficients. The resulting span acts only on the two weight-one factors
and keeps the vector input fixed.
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

variable {G : even (realForm q) ≃ₐ[ℝ] even (realForm r)}

/-- Take a coefficient after an arbitrary real right multiplication. -/
def corrected (G : even (realForm q) ≃ₐ[ℝ] even (realForm r)) (ψ : Coeff) (t : ℝ)
    (z : even (realForm q)) : even q →ₗ[ℚ] even r :=
  (project r ψ).comp ((((t • G.toLinearMap).comp
    (LinearMap.mulRight ℝ z)).restrictScalars ℚ).comp (realize q).toLinearMap)

theorem corrected_apply (ψ : Coeff) (t : ℝ) (z : even (realForm q)) (c : even q) :
    corrected G ψ t z c = project r ψ (t • G (realize q c * z)) := rfl

theorem Matches.corrected_commutes (h : Matches P T G) (ψ : Coeff) (t : ℝ)
    (z : even (realForm q)) : Commutes P T (corrected G ψ t z) := by
  intro φ c
  rw [corrected_apply, corrected_apply, map_mul (realize q), mul_assoc, map_mul G, h φ,
    ← mul_smul_comm, project_left]

def Matches.afterRight (h : Matches P T G) (ψ : Coeff) (t : ℝ)
    (z : even (realForm q)) : HodgeHom P T := (h.corrected_commutes ψ t z).hodge

/-- The span of a single prescribed tensor under rational Hodge
morphisms on the weight-one factors only. -/
def fixed (P : Frame (realForm q)) (T : Frame (realForm r)) (d : V) :
    Submodule ℚ (V → even q → even q) :=
  Submodule.span ℚ {k | ∃ F : HodgeHom P T, ∃ L : HodgeHom T P,
    k = fun x c => L.rational (Spin.kappa r d x (F.rational c))}

theorem fixed_term (h : Matches P T G) (ψ : Coeff) (a : ℝ)
    (z : even (realForm r)) (d : V) (F : HodgeHom P T) :
    (fun x c => project q ψ (G.symm
      (Spin.kappa (realForm r) (inc d) (inc x) (a • realize r (F.rational c)) * z))) ∈
      fixed P T d := by
  apply Submodule.subset_span
  refine ⟨F, h.symm.afterRight ψ a z, ?_⟩
  funext x c
  rw [map_smul, smul_mul_assoc, map_smul, ← realize_kappa]
  rfl

theorem real_auxiliary [FiniteDimensional ℚ V] (h : Matches P T G)
    (ψ : Coeff) (z : even (realForm r)) (d : V) :
    (fun x c => project q ψ (G.symm
      (Spin.kappa (realForm r) (inc d) (inc x) (G (realize q c)) * z))) ∈ fixed P T d := by
  obtain ⟨S, he⟩ := h.expansion
  have ha := Submodule.sum_mem (fixed P T d) (t := S)
    (fun j _ => fixed_term h ψ (basis j) z d (h.hom (basis.coord j) 1))
  convert ha using 1
  funext x c
  rw [← he c, map_sum, Finset.sum_mul, map_sum, map_sum]
  simp only [Finset.sum_apply]

end Descent

end KS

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

end TruthMines.KugaSatakeContractions
