module

public import TruthMines.OddRamifiedKugaSatake.ComplexStructure

/-!
# Rational coefficients in a real scalar extension

Taking all rational coefficient maps on the real scalars detects
equalities of tensors. For any fixed linear map out of a finite
dimensional rational space only finitely many coefficients are needed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]


namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- A scalar coefficient, with no continuity requirement. -/
abbrev Coeff := ℝ →ₗ[ℚ] ℚ

/-- Apply a rational functional only to the real scalar. -/
def cut (φ : Coeff) : Space V →ₗ[ℚ] V :=
  (TensorProduct.lid ℚ V).toLinearMap.comp (φ.rTensor V)

@[simp] theorem cut_tmul (φ : Coeff) (a : ℝ) (v : V) :
    cut φ (a ⊗ₜ[ℚ] v) = φ a • v := by
  simp [cut]

theorem cut_smul_inc (φ : Coeff) (a : ℝ) (v : V) :
    cut φ (a • inc v) = φ a • v := by
  rw [smul_inc, cut_tmul]

theorem cut_natural (φ : Coeff) (f : V →ₗ[ℚ] W) (x : Space V) :
    cut φ (f.baseChange ℝ x) = f (cut φ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a v => rw [LinearMap.baseChange_tmul, cut_tmul, cut_tmul, map_smul]

/-- Index type for a rational basis of the field of real numbers. -/
abbrev I := Module.Free.ChooseBasisIndex ℚ ℝ

def basis : Module.Basis I ℚ ℝ := Module.Free.chooseBasis ℚ ℝ

theorem scalar_expansion (a : ℝ) (s : Finset I) (hs : (basis.repr a).support ⊆ s) :
    ∑ i ∈ s, basis.coord i a • basis i = a := by
  simp only [Module.Basis.coord_apply]
  rw [← Finsupp.sum_of_support_subset _ hs (fun i r => r • basis i) (by simp)]
  exact basis.linearCombination_repr a

theorem finite_support (x : Space V) :
    ∃ S : Finset I, ∀ t : Finset I, S ⊆ t →
      ∑ i ∈ t, basis i • inc (cut (basis.coord i) x) = x := by
  classical
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨u, hu⟩ := hy
    refine ⟨s ∪ u, fun t ht => ?_⟩
    simp only [map_add, smul_add, Finset.sum_add_distrib,
      hs t (Finset.union_subset_iff.mp ht).1, hu t (Finset.union_subset_iff.mp ht).2]
  | tmul a v =>
    refine ⟨(basis.repr a).support, fun t ht => ?_⟩
    have e := congrArg (fun c : ℝ => c ⊗ₜ[ℚ] v) (scalar_expansion a t ht)
    simp only [smul_inc, cut_tmul, TensorProduct.tmul_smul, TensorProduct.sum_tmul,
      ← TensorProduct.smul_tmul'] at e ⊢
    exact e

theorem cut_ext {x y : Space V} (h : ∀ φ : Coeff, cut φ x = cut φ y) : x = y := by
  obtain ⟨S, hS⟩ := finite_support (x - y)
  apply sub_eq_zero.mp
  rw [← hS S (Finset.Subset.refl _)]
  simp [map_sub, h]

/-- The reconstruction is simultaneous on every input of a map with
finite dimensional domain. -/
theorem finite_expansion [FiniteDimensional ℚ V] (L : V →ₗ[ℚ] Space W) :
    ∃ S : Finset I, ∀ v, ∑ i ∈ S, basis i • inc (cut (basis.coord i) (L v)) = L v := by
  classical
  let b := Module.finBasis ℚ V
  choose s hs using fun j => finite_support (L (b j))
  let S := Finset.univ.biUnion s
  let f : V →ₗ[ℚ] Space W := ∑ i ∈ S,
    basis i • (inc.comp ((cut (basis.coord i)).comp L))
  have e : f = L := by
    apply b.ext
    intro j
    simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    exact hs j S (Finset.subset_biUnion_of_mem s (Finset.mem_univ j))
  refine ⟨S, fun v => ?_⟩
  simpa only [f, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply] using
    DFunLike.congr_fun e v

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
