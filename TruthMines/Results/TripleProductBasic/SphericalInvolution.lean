/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.OrbitGram

/-!
# Existence of a twisted involution fixing one prescribed spherical vector
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open scoped Classical InnerProductSpace

namespace Fourier

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type}

variable {G D : Type} [Group G]
  {R : G →* (E ≃ₗᵢ[ℂ] E)} {K : D → G} {J : E → E}
  {θ : G →* G}

/-- A unitary twisted involution prescribed on a chosen cyclic
orbit. The remaining cyclic summands need no multiplicity-one
hypothesis and the choice on them need not be canonical. -/
public theorem spherical_involution [CompleteSpace E] (hJ : RealForm R J)
    (hg : Generated R K) (hθ : reverses K θ) (ht : Function.Involutive θ)
    {b : E} (hb : FixedBy R K b) (hj : J b = b) :
    ∃ L : E ≃ₗᵢ[ℂ] E, Function.Involutive L ∧
      (∀ g, L * R g = R (θ g) * L) ∧ L b = b := by
  obtain ⟨s,hs,hm⟩ := maximal_family hb hj
  have hd := maximal_total hJ hg hm
  obtain ⟨L,hL⟩ := orbit_unitary hJ hθ ht hm.1 hd
  refine ⟨L,?_,?_,?_⟩
  · have h : L * L = 1 := by
      apply hd.ext
      intro a
      change L (L (R a.2 a.1.val)) = R a.2 a.1.val
      rw [hL _ a.1.property,hL _ a.1.property,ht a.2]
    exact fun x => DFunLike.congr_fun h x
  · intro g
    apply hd.ext
    intro a
    change L (R g (R a.2 a.1.val)) = R (θ g) (L (R a.2 a.1.val))
    rw [← unitary_mul,hL _ a.1.property,hL _ a.1.property,map_mul,unitary_mul]
  · have h := hL b hs 1
    rw [map_one θ,unitary_one] at h
    exact h

end Fourier

end TruthMines.Results.TripleProductBasic
