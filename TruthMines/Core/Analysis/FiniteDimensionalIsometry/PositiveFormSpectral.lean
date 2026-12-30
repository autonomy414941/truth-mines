module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Positive definite bilinear forms and their spectral theory

The intrinsic real scalar product associated to a positive definite
form and the self-adjoint eigenvector theorem, without measure-theoretic
hypotheses.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FiniteDimensionalIsometry

/-- The inner-product core of a positive definite symmetric real bilinear form. -/
@[instance_reducible] noncomputable def innerProductCoreOfBilinForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) : InnerProductSpace.Core ℝ V :=
  { inner := fun x y => B x y
    conj_inner_symm := fun x y => by simp [hs x y]
    re_inner_nonneg := fun x => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · simpa using (hp x hx).le
    add_left := fun x y z => by simp
    smul_left := fun x y r => by simp
    definite := fun x hx => by
      by_contra h
      exact (hp x h).ne' hx }

/-- A symmetric operator for a positive definite form on a nonzero finite-dimensional real vector
space has a real eigenvector. -/
theorem exists_eigenvector_of_symm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) (a : V →ₗ[ℝ] V) (ha : ∀ x y, B (a x) y = B x (a y)) :
    ∃ r : ℝ, ∃ v : V, v ≠ 0 ∧ a v = r • v := by
  let c := innerProductCoreOfBilinForm B hs hp
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  have hsymm : a.IsSymmetric := fun x y => ha x y
  obtain ⟨v, hv⟩ := hsymm.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  exact ⟨_, v, hv.2, hv.apply_eq_smul⟩

end TruthMines.Core.Analysis.FiniteDimensionalIsometry
