/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.GramExtension
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Maximal families of real fixed vectors with orthogonal cyclic spans
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open scoped Classical InnerProductSpace

namespace Fourier

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type}

variable {G D : Type} [Group G]

public lemma unitary_mul (R : G →* (E ≃ₗᵢ[ℂ] E)) (g h : G) (x : E) :
    R (g*h) x = R g (R h x) := by rw [map_mul]; rfl

public lemma unitary_one (R : G →* (E ≃ₗᵢ[ℂ] E)) (x : E) :
    R 1 x = x := by rw [map_one]; rfl

public lemma pairing (R : G →* (E ≃ₗᵢ[ℂ] E)) (g : G) (x y : E) :
    ⟪R g x, y⟫_ℂ = ⟪x, R g⁻¹ y⟫_ℂ := by
  rw [LinearIsometryEquiv.inner_map_eq_flip,map_inv]
  rfl

/-- A real structure compatible with the unitary action. -/
public structure RealForm (R : G →* (E ≃ₗᵢ[ℂ] E)) (J : E → E) : Prop where
  twice : Function.Involutive J
  add : ∀ x y, J (x+y) = J x + J y
  smul : ∀ c : ℂ, ∀ x, J (c • x) = star c • J x
  inner : ∀ x y, ⟪J x,J y⟫_ℂ = ⟪y,x⟫_ℂ
  comm : ∀ g x, J (R g x) = R g (J x)

@[expose] public def FixedBy (R : G →* (E ≃ₗᵢ[ℂ] E)) (K : D → G) (x : E) : Prop :=
  ∀ k, R (K k) x = x

/-- The translates of the fixed vectors generate. -/
@[expose] public def Generated (R : G →* (E ≃ₗᵢ[ℂ] E)) (K : D → G) : Prop :=
  ∀ x : E, (∀ y, FixedBy R K y → ∀ g, ⟪R g y, x⟫_ℂ = 0) → x = 0

@[expose] public def separated (R : G →* (E ≃ₗᵢ[ℂ] E)) (x y : E) : Prop :=
  ∀ g, ⟪R g x, y⟫_ℂ = 0

@[expose] public def compatible (R : G →* (E ≃ₗᵢ[ℂ] E)) (K : D → G)
    (J : E → E) (s : Set E) : Prop :=
  (∀ x ∈ s, FixedBy R K x ∧ J x = x) ∧ s.Pairwise (separated R)

variable {R : G →* (E ≃ₗᵢ[ℂ] E)} {K : D → G} {J : E → E}

public lemma separated.symm {x y : E} (h : separated R x y) : separated R y x := by
  intro g
  rw [pairing,inner_eq_zero_symm]
  exact h g⁻¹

public lemma maximal_family {b : E} (hb : FixedBy R K b) (hj : J b = b) :
    ∃ s, b ∈ s ∧ Maximal (compatible R K J) s := by
  have he : compatible R K J {b} := by
    refine ⟨?_,Set.pairwise_singleton _ _⟩
    rintro _ rfl
    exact ⟨hb,hj⟩
  refine (zorn_subset_nonempty {s | compatible R K J s} ?_ {b} he).imp
    fun _ hs => ⟨hs.1 rfl,hs.2⟩
  intro c h hc _
  refine ⟨⋃₀ c,⟨?_,(Set.pairwise_sUnion hc.directedOn).mpr fun a ha => (h ha).2⟩,?_⟩
  · intro x hx
    obtain ⟨t,ht,hx⟩ := Set.mem_sUnion.mp hx
    exact (h ht).1 x hx
  · exact fun _ ht => Set.subset_sUnion_of_mem ht

end Fourier

end TruthMines.Results.TripleProductBasic
