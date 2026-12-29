module

public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Invariant forms on a compact simple real Lie algebra

The hypotheses are the native simple Lie algebra and a positive definite
inner product invariant under its adjoint action (compact type). Every
invariant real linear functional vanishes, and every invariant symmetric
bilinear form is a scalar multiple of the given inner product.
The latter is proved by the real self-adjoint form of Schur's argument:
The positive form identifies the space with its dual, producing a symmetric operator commuting with ad,
and any of its nonzero eigenspaces is a Lie ideal.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace TruthMines.Core.Algebra.Lie

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieAlgebra.IsSimple ℝ L]

/-- Invariant linear functions on a simple real Lie algebra are zero. -/
theorem invariant_linearMap_eq_zero (f : L →ₗ[ℝ] ℝ)
    (hf : ∀ x y : L, f ⁅x, y⁆ = 0) : f = 0 := by
  let I : LieIdeal ℝ L :=
    { toSubmodule := f.ker
      lie_mem := fun {x y} _ ↦ LinearMap.mem_ker.mpr (hf x y) }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with hI | hI
  · exfalso
    apply LieAlgebra.IsSimple.non_abelian ℝ (L := L)
    constructor
    intro x y
    have hmem : ⁅x, y⁆ ∈ I := LinearMap.mem_ker.mpr (hf x y)
    rw [hI] at hmem
    simpa using hmem
  · ext x
    have hmem : x ∈ I := by rw [hI]; exact LieSubmodule.mem_top x
    exact LinearMap.mem_ker.mp hmem

variable [FiniteDimensional ℝ L]

/-- Every invariant symmetric bilinear form on a finite-dimensional
simple Lie algebra of compact type is a scalar multiple of a given
invariant positive definite symmetric bilinear form. The positive form
induces its usual real inner product, using the same algebraic structure. -/
theorem invariant_symmetric_bilinForm_eq_smul_inner
    (G : LinearMap.BilinForm ℝ L)
    (hGsym : ∀ x y : L, G x y = G y x)
    (hGpos : ∀ x : L, x ≠ 0 → 0 < G x x)
    (hG : G.lieInvariant L)
    (B : LinearMap.BilinForm ℝ L)
    (hsym : ∀ x y : L, B x y = B y x)
    (hB : B.lieInvariant L) :
    ∃ c : ℝ, ∀ x y : L, B x y = c * G x y := by
  change (∀ x y z : L, G ⁅x,y⁆ z = -G y ⁅x,z⁆) at hG
  change (∀ x y z : L, B ⁅x,y⁆ z = -B y ⁅x,z⁆) at hB
  let : Nontrivial L := LieAlgebra.IsSimple.nontrivial ℝ L
  have hnondeg : G.Nondegenerate := by
    constructor
    · intro x hx
      by_contra h
      exact (hGpos x h).ne' (hx x)
    · intro x hx
      by_contra h
      exact (hGpos x h).ne' (hx x)
  let A : Module.End ℝ L := (G.toDual hnondeg).symm.toLinearMap.comp B
  have hA (x y : L) : G (A x) y = B x y :=
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnondeg) (B x) y
  let cd : InnerProductSpace.Core ℝ L :=
    { inner := fun x y ↦ G x y
      conj_inner_symm := fun x y ↦ hGsym y x
      re_inner_nonneg := by
        intro x
        change 0 ≤ G x x
        by_cases hx : x = 0
        · simp [hx]
        · exact (hGpos x hx).le
      add_left := by intro x y z; simp
      smul_left := by intro x y r; simp
      definite := by
        intro x hx
        by_contra h
        exact (hGpos x h).ne' hx }
  let : NormedAddCommGroup L := cd.toNormedAddCommGroup
  let : InnerProductSpace ℝ L := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
  have hInner (x y : L) : ⟪x, y⟫ = G x y := rfl
  have hAsym : A.IsSymmetric := by
    intro x y
    rw [hInner, hInner, hA, hGsym x (A y), hA, hsym]
  have hcomm (x y : L) : A ⁅x, y⁆ = ⁅x, A y⁆ := by
    apply ext_inner_right ℝ
    intro z
    rw [hInner, hInner, hA, hB, hG, hA]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, A.HasEigenvalue c :=
    ⟨_, hAsym.hasEigenvalue_iSup_of_finiteDimensional⟩
  let I : LieIdeal ℝ L :=
    { toSubmodule := A.eigenspace c
      lie_mem := by
        intro x y hy
        change ⁅x, y⁆ ∈ A.eigenspace c
        rw [Module.End.mem_eigenspace_iff]
        rw [hcomm, Module.End.mem_eigenspace_iff.mp hy, lie_smul] }
  have hIne : I ≠ ⊥ := by
    intro hi
    apply Module.End.hasEigenvalue_iff.mp hc
    have h := congrArg LieSubmodule.toSubmodule hi
    simpa [I] using h
  have hI : I = ⊤ := (LieAlgebra.IsSimple.eq_bot_or_eq_top I).resolve_left hIne
  refine ⟨c, ?_⟩
  intro x y
  have hxI : x ∈ I := by rw [hI]; exact LieSubmodule.mem_top x
  have hx : A x = c • x := Module.End.mem_eigenspace_iff.mp hxI
  rw [← hA, hx]; simp

end TruthMines.Core.Algebra.Lie

end
