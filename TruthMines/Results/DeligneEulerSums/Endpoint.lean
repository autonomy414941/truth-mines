module

public import TruthMines.Results.DeligneEulerSums.Constants

/-!
# The level-two endpoint criterion

A single specialization family gives algebraic independence on Lyndon
indices. Specializations fixing arbitrarily many algebraic coefficients
give simultaneous linear independence on *all* odd strings over the
rational function field in the Tate period.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence Curves Series
open MixedTate.Hoffman Actor Arithmetic

variable {A B : Series₂}

/-- Arithmetic and analytic data at an ordinary endpoint at level two.
The restriction to `H` is used only for the linear independence claim. -/
structure EndpointData (A B : Series₂) : Prop where
  shuffle : IsShuffle B
  distribution : Distribution A B
  rational : ∃ q : ℚ, B [false] = q * period
  specialize (T : Finset qbar) :
    ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ)
      (r : Actor A Γ) (k : Shift r) (I : Type) (u v : Γ → I → ℂ) (H : Subgroup Γ),
      Joint k B u v ∧
      (∃ s i, r.χ s = 1 ∧ u s i = B [true] ∧ v s i ≠ u s i) ∧
      (∀ s ∈ H, r.χ s = 1) ∧
      (∀ s, r.χ s = 1 → ∃ n : ℕ, 0 < n ∧ s^n ∈ H) ∧
      ∀ s ∈ H, ∀ a ∈ T, ∃ i, u s i = a.val ∧ v s i = a.val

namespace EndpointData

variable (h : EndpointData A B)
include h

theorem algebraic :
    AlgebraicIndependent qbar (values B indexWord period) := by
  obtain ⟨Γ, _, _, r, k, I, u, v, H, hj, hy, -⟩ := h.specialize ∅
  exact hj.deligne h.shuffle h.distribution h.rational hy

theorem linear :
    LinearIndependent tateField fun i => B (oddWord i) := by
  apply independent_of_separation _ tate
  intro T U
  obtain ⟨Γ, _, _, r, k, I, u, v, H, hj, hy, hk, hp, hf⟩ := h.specialize T
  have g := hj.generators h.shuffle h.distribution h.rational hy
  refine ⟨↥H, fun s i => k.point B s.val (oddWord i), ?_, ?_⟩
  · intro s
    obtain ⟨G, ht, -, hb, he⟩ := hj s.val
    rw [hk _ s.property, map_one, one_mul] at ht
    refine ⟨G, ?_, fun _ _ => ht, fun _ => hb _⟩
    intro a ha
    obtain ⟨i,hi,hi'⟩ := hf _ s.property a ha
    simpa only [hi, hi'] using he i
  · intro S l hl
    exact g.separate hp (fun s hs => hl ⟨s,hs⟩)

theorem powers :
    LinearIndependent qbar fun p : ℕ × OddIndex =>
      (Real.pi : ℂ)^p.1 * B (oddWord p.2) :=
  times_pi (v := fun i => B (oddWord i)) h.linear
    (show Transcendental qbar period from h.algebraic.transcendental none)

end EndpointData

end TruthMines.Results.DeligneEulerSums
