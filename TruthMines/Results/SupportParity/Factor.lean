module

public import TruthMines.Results.SupportParity.Statement
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Linear factorization between actual images and detection by any section. -/

public section

namespace TruthMines.Results.SupportParity

open LinearMap Module

variable {X Y B : Type*}
variable [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
variable [AddCommGroup B] [Module ℝ B]

/-- All choices of section of the second image map detect that image
in the first target when the first kernel is contained in the second. -/
theorem section_injective (e : Y →ₗ[ℝ] B) (p : Y →ₗ[ℝ] X)
    (h : e.ker ≤ p.ker) (s : p.range →ₗ[ℝ] Y)
    (hs : p.rangeRestrict.comp s = LinearMap.id) :
    Function.Injective (e.comp s) := by
  intro a b hab
  have h0 : s a - s b ∈ e.ker := by
    rw [LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr hab
  have he : p (s a) = p (s b) := by
    have h1 := LinearMap.mem_ker.mp (h h0)
    rwa [map_sub, sub_eq_zero] at h1
  have hr : p.rangeRestrict.comp s a = p.rangeRestrict.comp s b :=
    Subtype.ext he
  rwa [hs] at hr

/-- The quotient by the first kernel maps onto the second image.
The factor is canonical although its splitting can vary. -/
theorem factor_unique (e : Y →ₗ[ℝ] B) (p : Y →ₗ[ℝ] X)
    (h : e.ker ≤ p.ker) :
    ∃! f : e.range →ₗ[ℝ] p.range,
      f.comp e.rangeRestrict = p.rangeRestrict ∧
      ∃ s : p.range →ₗ[ℝ] e.range, f.comp s = LinearMap.id := by
  obtain ⟨t, ht⟩ := e.rangeRestrict.exists_rightInverse_of_surjective
    e.range_rangeRestrict
  let f := p.rangeRestrict.comp t
  have fac : f.comp e.rangeRestrict = p.rangeRestrict := by
    apply LinearMap.ext
    intro y
    have h0 : t (e.rangeRestrict y) - y ∈ e.rangeRestrict.ker := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact LinearMap.congr_fun ht (e.rangeRestrict y)
    rw [LinearMap.ker_rangeRestrict] at h0
    have h1 := LinearMap.mem_ker.mp (h h0)
    rw [map_sub, sub_eq_zero] at h1
    exact Subtype.ext h1
  obtain ⟨u, hu⟩ := p.rangeRestrict.exists_rightInverse_of_surjective
    p.range_rangeRestrict
  refine ⟨f, ⟨fac, e.rangeRestrict.comp u, ?_⟩, ?_⟩
  · rw [← LinearMap.comp_assoc, fac, hu]
  · rintro g ⟨hg, _⟩
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective_rangeRestrict x
    exact LinearMap.congr_fun (hg.trans fac.symm) y


end TruthMines.Results.SupportParity
