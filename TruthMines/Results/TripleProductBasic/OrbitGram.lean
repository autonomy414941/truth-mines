/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.OrbitGeneration

/-!
# The inverse double coset identity and real matrix coefficients
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open scoped Classical InnerProductSpace

namespace Fourier

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type}

variable {G D : Type} [Group G]
  {R : G →* (E ≃ₗᵢ[ℂ] E)} {K : D → G} {J : E → E}
  {θ : G →* G} {s : Set E}

@[expose] public def reverses (K : D → G) (θ : G →* G) : Prop :=
  ∀ g, ∃ k k', θ g = K k * g⁻¹ * K k'

public lemma pairing_fixed {x : E} (hx : FixedBy R K x) (k : D) (y : E) :
    ⟪R (K k) y, x⟫_ℂ = ⟪y, x⟫_ℂ := by
  simpa only [hx k] using (R (K k)).inner_map_map y x

private lemma coefficient (hJ : RealForm R J) (hθ : reverses K θ)
    {x : E} (hx : FixedBy R K x) (hj : J x = x) (g : G) :
    ⟪R (θ g) x, x⟫_ℂ = ⟪R g x,x⟫_ℂ := by
  obtain ⟨k,l,h⟩ := hθ g
  rw [h,unitary_mul,hx l,unitary_mul,pairing_fixed hx,pairing,inv_inv]
  have he := hJ.inner x (R g x)
  rwa [hJ.comm,hj] at he

private lemma crossed (hJ : RealForm R J) (hθ : reverses K θ)
    (hs : compatible R K J s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) (g : G) :
    ⟪R (θ g) x, y⟫_ℂ = ⟪R g x,y⟫_ℂ := by
  by_cases h : x = y
  · subst y
    exact coefficient hJ hθ (hs.1 x hx).1 (hs.1 x hx).2 g
  · rw [hs.2 hx hy h,hs.2 hx hy h]

public lemma orbit_gram (hJ : RealForm R J) (hθ : reverses K θ)
    (hs : compatible R K J s) (x y : s × G) :
    ⟪R (θ x.2) x.1.val,R (θ y.2) y.1.val⟫_ℂ =
      ⟪orbits R s x,orbits R s y⟫_ℂ := by
  have move (a b : E) (g h : G) : ⟪R g a,R h b⟫_ℂ = ⟪R (h⁻¹*g) a,b⟫_ℂ := by
    rw [unitary_mul,pairing R h⁻¹,inv_inv]
  rw [orbits,orbits,move,move,← map_inv,← map_mul]
  exact crossed hJ hθ hs x.1.property y.1.property _

public lemma orbit_unitary [CompleteSpace E] (hJ : RealForm R J)
    (hθ : reverses K θ) (ht : Function.Involutive θ)
    (hs : compatible R K J s) (hd : Total (orbits R s)) :
    ∃ L : E ≃ₗᵢ[ℂ] E, ∀ x ∈ s, ∀ g, L (R g x) = R (θ g) x := by
  let Y (a : s × G) := R (θ a.2) a.1.val
  have hy : Total Y := by
    apply hd.congr_range
    rintro _ ⟨⟨x,g⟩,rfl⟩
    exact ⟨(x,θ g),by simp only [Y,ht g,orbits]⟩
  obtain ⟨L,hL⟩ := hd.unitary hy (orbit_gram hJ hθ hs)
  exact ⟨L,fun x hx g => hL (⟨x,hx⟩,g)⟩

end Fourier

end TruthMines.Results.TripleProductBasic
