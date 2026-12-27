/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.OrbitComplement
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# A maximal orthogonal collection of real cyclic representations is total
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open scoped Classical InnerProductSpace

namespace Fourier

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type}

variable {G D : Type} [Group G]
  {R : G →* (E ≃ₗᵢ[ℂ] E)} {K : D → G} {J : E → E}
  {s : Set E}

private lemma vanish_real (hm : Maximal (compatible R K J) s) {x : E}
    (hx : x ∈ remaining R s) (hk : FixedBy R K x) (hj : J x = x) : x = 0 := by
  have he : compatible R K J (insert x s) := by
    constructor
    · rintro y (rfl | hy)
      · exact ⟨hk,hj⟩
      · exact hm.1.1 y hy
    · apply hm.1.2.insert
      intro y hy _
      have h := remaining_iff.mp hx y hy
      exact ⟨h.symm,h⟩
  have hs : x ∈ s := hm.le_of_ge he (Set.subset_insert _ _) (Set.mem_insert _ _)
  have h := remaining_iff.mp hx x hs 1
  rwa [unitary_one,inner_self_eq_zero] at h

private lemma vanish_part (hJ : RealForm R J) (hm : Maximal (compatible R K J) s)
    {x : E} (hx : x ∈ remaining R s) (hk : FixedBy R K x) : x + J x = 0 := by
  refine vanish_real hm ((remaining R s).add_mem hx (remaining_real hJ hm.1 hx)) ?_ ?_
  · intro k
    rw [map_add,← hJ.comm,hk k]
  · rw [hJ.add,hJ.twice,add_comm]

private lemma vanish_fixed (hJ : RealForm R J) (hm : Maximal (compatible R K J) s)
    {x : E} (hx : x ∈ remaining R s) (hk : FixedBy R K x) : x = 0 := by
  have h₁ := vanish_part hJ hm hx hk
  have h₂ := vanish_part hJ hm ((remaining R s).smul_mem Complex.I hx)
    (fun k => by rw [map_smul,hk k])
  rw [hJ.smul,Complex.star_def,Complex.conj_I,neg_smul,← sub_eq_add_neg,← smul_sub] at h₂
  have he := sub_eq_zero.mp ((smul_eq_zero.mp h₂).resolve_left Complex.I_ne_zero)
  rw [← he,← two_smul ℂ] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left two_ne_zero

public lemma maximal_total [CompleteSpace E] (hJ : RealForm R J)
    (hg : Generated R K) (hm : Maximal (compatible R K J) s) : Total (orbits R s) := by
  rw [Total,Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  apply hg x
  intro y hy g
  let N := remaining R s
  have hp : N.starProjection y = 0 := vanish_fixed hJ hm (N.starProjection_apply_mem y)
    (project_fixed (fun _ h a => remaining_action h a) hy)
  have ho := N.sub_starProjection_mem_orthogonal y
  rw [hp,sub_zero] at ho
  rw [pairing]
  exact (N.mem_orthogonal' y).mp ho _ (remaining_action hx _)

end Fourier

end TruthMines.Results.TripleProductBasic
