module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TruthMines.Core.NumberTheory.Transcendence.Shared.Rank

/-!
# Adding one measurement

Linear perturbations can keep a surjection over an infinite field.
A slice of rank greater than twice the side length still has a nonzero
pairing after imposing that many linear constraints on its two arguments.
-/

@[expose] public section

open Module LinearMap

namespace TruthMines.Results.PlaneRank

variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem perturb [Infinite K] (f g : V →ₗ[K] Y) (hf : Function.Surjective f) :
    ∃ t : K, Function.Surjective ⇑(t • f + g) := by
  obtain ⟨r, hr⟩ := f.exists_rightInverse_of_surjective (range_eq_top.mpr hf)
  obtain ⟨t, ht⟩ := (End.finite_hasEigenvalue (-(g.comp r))).exists_notMem
  let L : Y →ₗ[K] Y := (t • f + g).comp r
  have hi : Function.Injective L := by
    rw [← ker_eq_bot, ker_eq_bot']
    intro y hy
    by_contra hn
    apply ht
    apply End.hasEigenvalue_iff.mpr
    intro he
    have hm : y ∈ End.eigenspace (-(g.comp r)) t := by
      rw [End.mem_eigenspace_iff]
      have heq : f (r y) = y := DFunLike.congr_fun hr y
      change t • f (r y) + g (r y) = 0 at hy
      rw [heq] at hy
      exact (eq_neg_of_add_eq_zero_left hy).symm
    exact hn ((Submodule.mem_bot K).mp (he ▸ hm))
  refine ⟨t, fun y => ?_⟩
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi y
  exact ⟨r x,hx⟩

variable [FiniteDimensional K V]

theorem escape {W : Type*} [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] Y) (g : V →ₗ[K] W) (h : finrank K Y < finrank K g.range) :
    ∃ x, f x = 0 ∧ g x ≠ 0 := by
  by_contra! hno
  have hk : f.ker ≤ g.ker := fun x hx => hno x hx
  have := Submodule.finrank_mono hk
  have := f.range.finrank_le
  have := f.finrank_range_add_finrank_ker
  have := g.finrank_range_add_finrank_ker
  omega

theorem transverse {I : Type*} [Fintype I] (B : V →ₗ[K] V →ₗ[K] K)
    (h : 2 * Fintype.card I < finrank K B.range) (a b : I → V) :
    ∃ d e, (∀ j, B d (b j) = 0) ∧ (∀ i, B (a i) e = 0) ∧ B d e ≠ 0 := by
  let f : V →ₗ[K] (I → K) := LinearMap.pi fun j => B.flip (b j)
  let g : V →ₗ[K] (I → K) := LinearMap.pi fun i => B (a i)
  by_contra! hno
  have hi : f.ker.map B ≤ g.ker.dualAnnihilator := by
    rintro _ ⟨d,hd,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    exact fun e he => hno d e (fun j => congrFun (show f d = 0 from hd) j)
      (fun i => congrFun (show g e = 0 from he) i)
  have hhi : finrank K (f.ker.map B) ≤ finrank K g.ker.dualAnnihilator :=
    Submodule.finrank_mono hi
  have := B.finrank_map_add_finrank_inf_ker f.ker
  have := Submodule.finrank_mono (inf_le_right (a := f.ker) (b := B.ker))
  have := B.finrank_range_add_finrank_ker
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq g.ker
  have := f.finrank_range_add_finrank_ker
  have := g.finrank_range_add_finrank_ker
  have hf := f.range.finrank_le
  have hg := g.range.finrank_le
  rw [finrank_pi] at hf hg
  omega

end TruthMines.Results.PlaneRank
