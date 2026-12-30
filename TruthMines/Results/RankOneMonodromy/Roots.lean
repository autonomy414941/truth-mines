module

public import TruthMines.Results.RankOneMonodromy.Statement
import TruthMines.Results.RankOneMonodromy.Moving
import TruthMines.Results.RankOneMonodromy.Separation
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Polynomial.Splits

/-! Cancellation of common roots with multiplicities. -/

public section

namespace TruthMines.Results.RankOneMonodromy

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {f g : V →ₗ[K] V} {S T : Submodule K V}

variable [FiniteDimensional K V]

theorem roots_complement (hc : IsCompl S T)
    (h : ∀ x ∈ S, f x ∈ S) (l : ∀ x ∈ T, f x ∈ T) :
    f.charpoly.roots = (f.restrict h).charpoly.roots + (f.restrict l).charpoly.roots := by
  let e := S.prodEquivOfIsCompl T hc
  let d := (f.restrict h).prodMap (f.restrict l)
  have hex : e.conj d = f := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨s, t⟩, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    change f s + f t = f (s.val + t.val)
    rw [map_add]
  have hf : f.charpoly = (f.restrict h).charpoly * (f.restrict l).charpoly := by
    calc
      f.charpoly = (e.conj d).charpoly := congrArg LinearMap.charpoly hex.symm
      _ = d.charpoly := e.charpoly_conj d
      _ = _ := LinearMap.charpoly_prodMap _ _
  rw [hf, Polynomial.roots_mul (mul_ne_zero
    (f.restrict h).charpoly_monic.ne_zero (f.restrict l).charpoly_monic.ne_zero)]

theorem Separate.roots (h : Separate f g) : Disjoint f.charpoly.roots g.charpoly.roots := by
  apply Multiset.disjoint_left.mpr
  intro a ha hb
  apply h a
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact ⟨(Polynomial.mem_roots f.charpoly_monic.ne_zero).mp ha,
    (Polynomial.mem_roots g.charpoly_monic.ne_zero).mp hb⟩

theorem multiset_cancel {α : Type*} [DecidableEq α] {a b : Multiset α}
    (d : Disjoint a b) (c : Multiset α) :
    a = a + c - (b + c) := by
  apply Multiset.ext.mpr
  intro x
  rw [Multiset.count_sub, Multiset.count_add, Multiset.count_add]
  by_cases hx : x ∈ a
  · rw [Multiset.count_eq_zero.mpr (Multiset.disjoint_left.mp d hx)]
    omega
  · rw [Multiset.count_eq_zero.mpr hx]
    omega

variable [DecidableEq K]

theorem roots_moving (hr : finrank K (range (g - f)) ≤ 1) (hs : Split f g)
    (h : Stable f g (moving f g)) :
    (f.restrict h.left).charpoly.roots = f.charpoly.roots - g.charpoly.roots ∧
    (g.restrict h.right).charpoly.roots = g.charpoly.roots - f.charpoly.roots := by
  obtain ⟨T, ht, hc⟩ := hs _ h
  have he : g.restrict ht.right = f.restrict ht.left := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (ht.stationary_complement hc.disjoint x x.property)
  have d := (moving_separate hs hr h).roots
  rw [roots_complement hc h.left ht.left, roots_complement hc h.right ht.right, he]
  exact ⟨multiset_cancel d _, multiset_cancel d.symm _⟩

theorem moving_size [IsAlgClosed K] (hr : finrank K (range (g - f)) ≤ 1) (hs : Split f g) :
    finrank K (moving f g) = (f.charpoly.roots - g.charpoly.roots).card := by
  have hh := moving_stable f g
  rw [← (roots_moving hr hs hh).1,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, LinearMap.charpoly_natDegree]

end TruthMines.Results.RankOneMonodromy
