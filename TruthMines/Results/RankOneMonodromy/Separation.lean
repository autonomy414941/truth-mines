module

public import TruthMines.Results.RankOneMonodromy.Statement
import TruthMines.Results.RankOneMonodromy.Moving

/-! The restrictions to the moving summand have disjoint spectra. -/

public section

namespace TruthMines.Results.RankOneMonodromy

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {f g : V →ₗ[K] V} {S T : Submodule K V}

/-- The image of f-a on the chosen subspace is f-stable. -/
theorem shifted_stable_left (hS : Stable f g S) (a : K) :
    ∀ x ∈ S.map (f - a • (LinearMap.id : V →ₗ[K] V)),
      f x ∈ S.map (f - a • (LinearMap.id : V →ₗ[K] V)) := by
  rintro x ⟨y, hy, rfl⟩
  refine ⟨f y, hS.left y hy, ?_⟩
  change f (f y) - a • f y = f (f y - a • y)
  rw [map_sub, map_smul]

/-- The moving summand contains no common eigenvector for the same eigenvalue. -/
theorem no_common_vector (hs : Split f g) {a : K} {x : V} (hx : x ∈ moving f g)
    (hf : f x = a • x) (hg : g x = a • x) : x = 0 := by
  let S := Submodule.span K {x}
  have sm : ∀ y ∈ S, f y = a • y ∧ g y = a • y := by
    intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, map_smul, hf, hg, smul_comm]
    exact ⟨rfl, rfl⟩
  have st : Stable f g S := by
    constructor
    · intro y hy
      rw [(sm y hy).1]
      exact S.smul_mem a hy
    · intro y hy
      rw [(sm y hy).2]
      exact S.smul_mem a hy
  have hle : S ≤ moving f g := by
    intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact (moving f g).smul_mem c hx
  have hz := stationary_zero hs st hle
    (fun y hy => (sm y hy).2.trans (sm y hy).1.symm)
  exact S.eq_bot_iff.mp hz x (Submodule.mem_span_singleton_self x)

variable [FiniteDimensional K V]

/-- A g-eigenvector forces f-a onto the moving summand. -/
theorem shifted_onto (hs : Split f g) (hr : finrank K (range (g - f)) ≤ 1)
    {a : K} {y : V} (hy : y ∈ moving f g) (hn : y ≠ 0) (hg : g y = a • y) :
    moving f g ≤ (moving f g).map (f - a • (LinearMap.id : V →ₗ[K] V)) := by
  let T := (moving f g).map (f - a • (LinearMap.id : V →ₗ[K] V))
  have hne : g y - f y ≠ 0 := by
    intro hz
    exact hn (no_common_vector hs hy ((sub_eq_zero.mp hz).symm.trans hg) hg)
  have hmem : g y - f y ∈ T := by
    have hv : f y - a • y ∈ T := ⟨y, hy, rfl⟩
    rw [hg, ← neg_sub]
    exact T.neg_mem hv
  have hd := variation_le hr hmem hne
  have hleft := shifted_stable_left (moving_stable f g) a
  apply moving_le _ hd
  refine ⟨hleft, ?_⟩
  intro x hx
  have hv : g x - f x ∈ T := hd (mem_range_self (g - f) x)
  exact sub_add_cancel (g x) (f x) ▸ T.add_mem hv (hleft x hx)

theorem moving_separate (hs : Split f g) (hr : finrank K (range (g - f)) ≤ 1)
    (h : Stable f g (moving f g)) :
    Separate (f.restrict h.left) (g.restrict h.right) := by
  rintro a ⟨ha, hb⟩
  obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
  obtain ⟨y, hy⟩ := hb.exists_hasEigenvector
  have hy' : (y : V) ≠ 0 := fun e => hy.2 (Subtype.ext e)
  have hg : g y = a • (y : V) := congrArg Subtype.val hy.apply_eq_smul
  have ho := shifted_onto hs hr y.property hy' hg
  have surj : Function.Surjective
      (f.restrict h.left - a • (LinearMap.id : moving f g →ₗ[K] moving f g)) := by
    intro v
    obtain ⟨w, hw, he⟩ := ho v.property
    exact ⟨⟨w, hw⟩, Subtype.ext he⟩
  apply hx.2
  apply LinearMap.injective_iff_surjective.mpr surj
  rw [map_zero]
  exact sub_eq_zero.mpr hx.apply_eq_smul

end TruthMines.Results.RankOneMonodromy
