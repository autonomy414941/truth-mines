/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.FiniteNormalization.FractionCover
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The finite separable compositum after a Frobenius change of coordinates
Only finitely many coefficients need lifts, even when the ground field has infinite p-rank.
-/
@[expose] public noncomputable section
open Algebra Function Polynomial Module
namespace TruthMines.Core.Algebra.FiniteNormalization

/-- Finitely many separable basis vectors generate a finite separable compositum
containing the entire image of the original field. -/
theorem exists_finite_separable_compositum {K L K' Ω ι : Type*}
    [Field K] [Field L] [Field K'] [Field Ω] [Algebra K L] [Algebra K K']
    [Algebra K' Ω] [Algebra K Ω] [IsScalarTower K K' Ω] [Algebra.IsAlgebraic K' Ω]
    [Finite ι] (b : Basis ι K L) (f : L →ₐ[K] Ω)
    (hb : ∀ i, IsSeparable K' (f (b i))) :
    ∃ E : IntermediateField K' Ω, FiniteDimensional K' E ∧ Algebra.IsSeparable K' E ∧
      ∀ z, f z ∈ E := by
  classical
  letI := Fintype.ofFinite ι
  let S := Set.range (fun i ↦ f (b i))
  let E := IntermediateField.adjoin K' S
  refine ⟨E, IntermediateField.finiteDimensional_adjoin (fun z _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := K') z).isIntegral), ?_, ?_⟩
  · exact (IntermediateField.isSeparable_adjoin_iff_isSeparable K' Ω).mpr
      (fun _ ⟨i, hi⟩ ↦ hi ▸ hb i)
  · intro z
    rw [← b.sum_repr z, map_sum]
    apply E.sum_mem
    intro i _
    rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply K K' Ω]
    exact E.mul_mem (E.algebraMap_mem _) (IntermediateField.subset_adjoin K' S ⟨i, rfl⟩)

/-- A single polynomial, with coefficients moved to the larger base, gives
a separable equation for the image of the original (not necessarily separable) element. -/
theorem isSeparable_image_of_roots {K L K' Ω : Type*}
    [Field K] [Field L] [Field K'] [Field Ω] [Algebra K L] [Algebra K K']
    [Algebra K' Ω] [Algebra K Ω] [IsScalarTower K K' Ω]
    (p e : ℕ) [ExpChar K' p] [ExpChar Ω p] (f : L →ₐ[K] Ω) (x : L)
    (hx : IsSeparable K (x^(p^e)))
    (hcoeff : ∀ i, ∃ y : K', y^(p^e) = algebraMap K K' ((minpoly K (x^(p^e))).coeff i)) :
    IsSeparable K' (f x) := by
  let g := minpoly K (x^(p^e))
  apply separable_of_frobenius_coefficients p e (f x) (g.map (algebraMap K K'))
  · exact (Polynomial.separable_map _).mpr hx
  · intro i
    obtain ⟨y, hy⟩ := hcoeff i
    exact ⟨y,by simpa [iterateFrobenius_def, g] using hy⟩
  · rw [Polynomial.aeval_map_algebraMap, ← map_pow, Polynomial.aeval_algHom_apply]
    simp [g]

end TruthMines.Core.Algebra.FiniteNormalization
