module

public import TruthMines.KugaSatakeContractions.Expansion
public import TruthMines.KugaSatakeContractions.Auxiliaries

/-!
# Rational conjugation span

Project every real output by an arbitrary rational coefficient functional.
This defines a real subspace of the finite-dimensional space of tensors.
The closedness argument applies to this subspace. It needs no continuity
from the coefficient functionals themselves.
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

/-- The span of a single prescribed tensor under conjugation by
rational weight-one Hodge isomorphisms. -/
def fixed (P : Frame (realForm q)) (T : Frame (realForm r)) (d : V) :
    Submodule ℚ (V → even q → even q) :=
  Submodule.span ℚ {k | ∃ F : HodgeHom P T, ∃ L : HodgeHom T P,
    InversePair F L ∧ k = fun x c => L.rational (Spin.kappa r d x (F.rational c))}

theorem project_scale (q : QuadraticForm ℚ V) (ψ : Coeff) (t : ℝ)
    (x : even (realForm q)) :
    project q ψ (t • x) = project q (ψ.comp (LinearMap.mulLeft ℚ t)) x := by
  induction x using induction_even with
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy]
  | pure a v => rw [smul_smul, project_pure, project_pure]; rfl

/-- A real tensor is admissible if every rational coefficient belongs
to the prescribed rational conjugation span. -/
def admissible (P : Frame (realForm q)) (T : Frame (realForm r)) (d : V) :
    Submodule ℝ (Space V →ₗ[ℝ] Module.End ℝ (even (realForm q))) where
  carrier := {K | ∀ ψ : Coeff,
    (fun x c => project q ψ (K (inc x) (realize q c))) ∈ fixed P T d}
  zero_mem' := by
    intro ψ
    simp only [LinearMap.zero_apply, map_zero]
    exact (fixed P T d).zero_mem
  add_mem' := by
    intro K K' h h' ψ
    simp only [LinearMap.add_apply, map_add]
    exact (fixed P T d).add_mem (h ψ) (h' ψ)
  smul_mem' := by
    intro a K h ψ
    simp only [LinearMap.smul_apply, project_scale]
    exact h (ψ.comp (LinearMap.mulLeft ℚ a))

theorem admissible_rational (F : HodgeHom P T) (L : HodgeHom T P) (h : InversePair F L)
    (U : even (realForm q) ≃ₗ[ℝ] even (realForm r))
    (hF : F.realMap = U.toLinearMap) (hL : L.realMap = U.symm.toLinearMap) (d : V) :
    conjugates (Spin.kappa (realForm r) (inc d)) U ∈ admissible P T d := by
  intro ψ
  let k : V → even q → even q := fun x c => L.rational (Spin.kappa r d x (F.rational c))
  have hk : k ∈ fixed P T d := Submodule.subset_span ⟨F, L, h, rfl⟩
  convert (fixed P T d).smul_mem (ψ 1) hk using 1
  funext x c
  have ha (c : even q) : U (realize q c) = realize r (F.rational c) :=
    (DFunLike.congr_fun hF _).symm.trans (F.agrees c)
  have hb (c : even r) : U.symm (realize r c) = realize q (L.rational c) :=
    (DFunLike.congr_fun hL _).symm.trans (L.agrees c)
  rw [conjugates_apply, ha, ← realize_kappa, hb, project_realize]
  rfl

theorem even_real_finite [FiniteDimensional ℚ V] (q : QuadraticForm ℚ V) :
    FiniteDimensional ℝ (even (realForm q)) := by
  let : FiniteDimensional ℚ (even q) := even_finite q
  exact Module.Finite.equiv (scalarEquiv q).toLinearEquiv

/-- A matching isometry, composed with any invertible right multiplication,
descends as a simultaneous conjugation on the fixed tensor. -/
theorem admissible_right [FiniteDimensional ℚ V]
    {G : even (realForm q) ≃ₐ[ℝ] even (realForm r)}
    (h : Matches P T G) (R : even (realForm q) ≃ₗ[ℝ] even (realForm q))
    (hz : ∃ z, ∀ c, R c = c * z) (d : V) :
    conjugates (Spin.kappa (realForm r) (inc d)) (R.trans G.toLinearEquiv) ∈
      admissible P T d := by
  let : FiniteDimensional ℝ (even (realForm q)) := even_real_finite q
  let : FiniteDimensional ℝ (even (realForm r)) := even_real_finite r
  obtain ⟨z, hz⟩ := hz
  obtain ⟨s, u, hu⟩ := h.expansion z
  apply conjugates_mem _ _ _ s (fun i => (u i).realMap) basis
  · rw [hu]
    refine LinearMap.ext fun c => ?_
    change G (c * z) = G (R c)
    rw [hz]
  intro a e he
  obtain ⟨L, hL, hreal⟩ := descends_inverse (combination s a u) e he
  exact admissible_rational _ _ hL e he hreal d

end Descent

end KS

end TruthMines.KugaSatakeContractions
