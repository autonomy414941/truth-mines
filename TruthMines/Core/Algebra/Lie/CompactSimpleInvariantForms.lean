module

public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TruthMines.Core.Analysis.FiniteDimensionalIsometry.PositiveFormSpectral
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Real Schur theorem for invariant forms and its compact-simple specialization

Every invariant symmetric bilinear form on a finite-dimensional real
irreducible Lie module with an invariant positive definite reference
form is proportional to that form. The positive form identifies the
module with its dual, producing a symmetric operator commuting with
the action; its nonzero eigenspace is a Lie submodule.

For the native simple adjoint representation this gives uniqueness
of the invariant symmetric form in compact type. Invariant real
linear functionals on a simple real Lie algebra also vanish.
-/

@[expose] public section

noncomputable section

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

section Irreducible

variable {K V : Type*} [LieRing K] [LieAlgebra ℝ K] [AddCommGroup V] [Module ℝ V]
    [LieRingModule K V] [LieModule ℝ K V] [LieModule.IsIrreducible ℝ K V]
    [FiniteDimensional ℝ V]

/-- Real Schur's theorem for invariant symmetric bilinear forms:
on any finite-dimensional irreducible real Lie module, every invariant
symmetric form is proportional to an invariant positive scalar product.
The reference form is allowed to have any normalization. -/
theorem irreducible_invariant_symmetric_bilinForm_eq_smul
    (G : LinearMap.BilinForm ℝ V)
    (hGsym : ∀ x y : V, G x y = G y x)
    (hGpos : ∀ x : V, x ≠ 0 → 0 < G x x)
    (hG : G.lieInvariant K)
    (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y : V, B x y = B y x)
    (hB : B.lieInvariant K) :
    ∃ c : ℝ, ∀ x y : V, B x y = c * G x y := by
  let : Nontrivial V := (LieSubmodule.nontrivial_iff ℝ K V).mp inferInstance
  change (∀ (x : K) (y z : V), G ⁅x,y⁆ z = -G y ⁅x,z⁆) at hG
  change (∀ (x : K) (y z : V), B ⁅x,y⁆ z = -B y ⁅x,z⁆) at hB
  have hnondeg : G.Nondegenerate := by
    constructor
    · intro x hx
      by_contra h
      exact (hGpos x h).ne' (hx x)
    · intro x hx
      by_contra h
      exact (hGpos x h).ne' (hx x)
  let A : Module.End ℝ V := (G.toDual hnondeg).symm.toLinearMap.comp B
  have hA (x y : V) : G (A x) y = B x y :=
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hnondeg) (B x) y
  have hAsym (x y : V) : G (A x) y = G x (A y) := by
    rw [hA, hGsym x (A y), hA, hsym]
  have hcomm (x : K) (y : V) : A ⁅x, y⁆ = ⁅x, A y⁆ := by
    have h : G (A ⁅x,y⁆ - ⁅x,A y⁆) = 0 := by
      ext z
      simp only [map_sub, LinearMap.sub_apply, LinearMap.zero_apply]
      rw [hA, hB, hG, hA, sub_self]
    apply sub_eq_zero.mp
    by_contra hn
    exact (hGpos _ hn).ne' (LinearMap.congr_fun h _)
  obtain ⟨c,v,hv,hAv⟩ :=
    TruthMines.Core.Analysis.FiniteDimensionalIsometry.exists_eigenvector_of_symm
      G hGsym hGpos A hAsym
  let I : LieSubmodule ℝ K V :=
    { toSubmodule := A.eigenspace c
      lie_mem := by
        intro x y hy
        change ⁅x, y⁆ ∈ A.eigenspace c
        rw [Module.End.mem_eigenspace_iff]
        rw [hcomm, Module.End.mem_eigenspace_iff.mp hy, lie_smul] }
  have hIne : I ≠ ⊥ := by
    intro hi
    have hm : v ∈ I := Module.End.mem_eigenspace_iff.mpr hAv
    rw [hi] at hm
    exact hv (by simpa using hm)
  have hI : I = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top I).resolve_left hIne
  refine ⟨c, ?_⟩
  intro x y
  have hxI : x ∈ I := by rw [hI]; exact LieSubmodule.mem_top x
  have hx : A x = c • x := Module.End.mem_eigenspace_iff.mp hxI
  rw [← hA, hx]; simp

end Irreducible

variable [FiniteDimensional ℝ L]

/-- The adjoint representation of a simple compact-type real Lie
algebra is irreducible; the invariant-form uniqueness is real Schur. -/
theorem invariant_symmetric_bilinForm_eq_smul_inner
    (G : LinearMap.BilinForm ℝ L)
    (hGsym : ∀ x y : L, G x y = G y x)
    (hGpos : ∀ x : L, x ≠ 0 → 0 < G x x)
    (hG : G.lieInvariant L)
    (B : LinearMap.BilinForm ℝ L)
    (hsym : ∀ x y : L, B x y = B y x)
    (hB : B.lieInvariant L) :
    ∃ c : ℝ, ∀ x y : L, B x y = c * G x y := by
  exact irreducible_invariant_symmetric_bilinForm_eq_smul G hGsym hGpos hG B hsym hB

end TruthMines.Core.Algebra.Lie

end
