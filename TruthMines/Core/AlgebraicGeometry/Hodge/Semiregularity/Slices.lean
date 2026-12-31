module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Scalar components of tensors

The obstruction takes values in J ⊗ H². These elementary facts let
us identify it from all its scalar components, also for an infinite
basis of J.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

open TensorProduct Module

variable {K R M : Type*} [Field K] [AddCommGroup R] [Module K R]
  [AddCommGroup M] [Module K M] (B : Type*) [AddCommGroup B] [Module K B]

/-- Extract a coefficient along a K-linear functional on B. -/
def extract (l : B →ₗ[K] K) : B ⊗[K] R →ₗ[K] R :=
  (TensorProduct.lid K R).toLinearMap.comp (l.rTensor R)

@[simp] theorem extract_tmul (l : B →ₗ[K] K) (b : B) (x : R) :
    extract B l (b ⊗ₜ[K] x) = l b • x := by
  simp [extract]

theorem extract_map (l : M →ₗ[K] K) (f : B →ₗ[K] M) {N : Type*}
    [AddCommGroup N] [Module K N] (g : R →ₗ[K] N) (x : B ⊗[K] R) :
    extract M l (TensorProduct.map f g x) = g (extract B (l.comp f) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b r => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

theorem extract_lTensor (l : B →ₗ[K] K) (g : R →ₗ[K] M) (x : B ⊗[K] R) :
    extract B l (g.lTensor B x) = g (extract B l x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b r => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

variable {B}

/-- A common finite support for the reconstruction by coordinate slices. -/
theorem sum_extract {ι : Type*} (b : Basis ι K B) (x : B ⊗[K] R) :
    ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
      ∑ i ∈ t, b i ⊗ₜ[K] extract B (b.coord i) x = x := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul v r =>
    refine ⟨(b.repr v).support, fun t ht => ?_⟩
    have h : ∑ i ∈ t, (b.repr v) i • b i = v := by
      have h₀ := b.linearCombination_repr v
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h₀
      refine (Finset.sum_subset ht ?_).symm.trans h₀
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    simp only [extract_tmul, Basis.coord_apply, ← smul_tmul, ← sum_tmul, h]
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t,fun u hu => ?_⟩
    obtain ⟨h₁,h₂⟩ := Finset.union_subset_iff.mp hu
    simp only [map_add,tmul_add,Finset.sum_add_distrib,hs u h₁,ht u h₂]

theorem tensor_ext {x y : B ⊗[K] R} (h : ∀ l : B →ₗ[K] K, extract B l x = extract B l y) :
    x = y := by
  let b := Module.Free.chooseBasis K B
  obtain ⟨s,hs⟩ := sum_extract b (x-y)
  have e := hs s (Finset.Subset.refl s)
  exact sub_eq_zero.mp (e.symm.trans (Finset.sum_eq_zero fun i _ => by
    rw [map_sub, h, sub_self, tmul_zero]))

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity
