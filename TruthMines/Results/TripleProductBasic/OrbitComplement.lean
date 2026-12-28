/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.RealOrbits

/-!
# Projection onto the unused part of the representation
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open scoped Classical InnerProductSpace

namespace Fourier

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type}

variable {G D : Type} [Group G]
  {R : G →* (E ≃ₗᵢ[ℂ] E)} {K : D → G} {J : E → E}

@[expose] public def orbits (R : G →* (E ≃ₗᵢ[ℂ] E)) (s : Set E) (a : s × G) : E :=
  R a.2 a.1.val

public abbrev remaining (R : G →* (E ≃ₗᵢ[ℂ] E)) (s : Set E) :=
  (Submodule.span ℂ (Set.range (orbits R s)))ᗮ

variable {s : Set E} {x : E}

public lemma orthogonal_range {X : I → E} :
    x ∈ (Submodule.span ℂ (Set.range X))ᗮ ↔ ∀ i, ⟪X i, x⟫_ℂ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h i => h _ (Submodule.subset_span (Set.mem_range_self i)),fun h y hy => ?_⟩
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
  | zero => exact inner_zero_left _
  | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
  | smul _ _ _ ha => rw [inner_smul_left,ha,mul_zero]

public lemma remaining_iff : x ∈ remaining R s ↔ ∀ y ∈ s, separated R y x := by
  rw [remaining,orthogonal_range]
  exact ⟨fun h y hy g => h (⟨y,hy⟩,g),fun h a => h _ a.1.property a.2⟩

public lemma remaining_action (hx : x ∈ remaining R s) (g : G) :
    R g x ∈ remaining R s := by
  apply remaining_iff.mpr
  intro y hy a
  rw [← (R g⁻¹).inner_map_map,← unitary_mul,← unitary_mul,inv_mul_cancel,unitary_one]
  exact remaining_iff.mp hx _ hy (g⁻¹*a)

public lemma remaining_real (hJ : RealForm R J) (hs : compatible R K J s)
    (hx : x ∈ remaining R s) : J x ∈ remaining R s := by
  apply remaining_iff.mpr
  intro y hy a
  have h := hJ.inner (R a y) x
  rw [hJ.comm,(hs.1 _ hy).2] at h
  rw [h,inner_eq_zero_symm]
  exact remaining_iff.mp hx _ hy a

public lemma project_fixed {P : Submodule ℂ E} [P.HasOrthogonalProjection]
    (hp : ∀ y ∈ P, ∀ g, R g y ∈ P) (hx : FixedBy R K x) :
    FixedBy R K (P.starProjection x) := by
  intro k
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal (hp _ (P.starProjection_apply_mem x) _) ?_
  have he : x - R (K k) (P.starProjection x) = R (K k) (x - P.starProjection x) := by
    rw [map_sub,hx k]
  rw [he]
  apply (P.mem_orthogonal _).mpr
  intro y hy
  rw [← (R (K k)⁻¹).inner_map_map,← unitary_mul,inv_mul_cancel,unitary_one]
  exact (P.mem_orthogonal _).mp (P.sub_starProjection_mem_orthogonal x) _ (hp y hy _)

end Fourier

end TruthMines.Results.TripleProductBasic
