-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to group interface lemmas with their definitions.
module
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Spec.Main
import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Log.Exp

/-!
# A specialization principle, in universal form

This also handles specialization on a subgroup of algebraic numbers
and specialization to algebras with nilpotents.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms

variable {p : ℕ} [Fact p.Prime]

/-- The algebra of polynomial expressions in logarithms of algebraic numbers. -/
abbrev logRing (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [Algebra k ℂ_[p]] :
    Subalgebra k ℂ_[p] :=
  Algebra.adjoin k (logs p)

/-- Universal specialization on logarithms.

Given elements `g x` that are logarithms, suppose we have desired images
`h x` in `A` respecting additive relations (`g`, `h` additive, kernels
nested). There exists a specialization realizing all these images.
Even if not every `g x` is a logarithm, we can still realize all the
requests for logarithms. -/
def Specialization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra k ℂ_[p]],
    (∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x)) →
    ∀ {G : Type} [AddCommGroup G] {A : Type} [CommRing A] [Algebra k A]
      (g : G →+ ℂ_[p]) (h : G →+ A), (∀ x, g x = 0 → h x = 0) →
      ∃ φ : logRing p k →ₐ[k] A, ∀ x (hx : g x ∈ logs p),
        φ ⟨g x, Algebra.subset_adjoin hx⟩ = h x

open PadicComplex

/-- A nonzero algebraic-number logarithm to avoid empty/dimension-zero edge cases
in applying the local law. -/
lemma exists_nonzero_log (p : ℕ) [hp : Fact p.Prime] :
    ∃ z ∈ logs p, z ≠ 0 := by
  let n := 1 + p^2
  have hn : ‖(n : ℂ_[p])-1‖ = ((p : ℝ)⁻¹)^2 := by
    simp only [n, Nat.cast_add, Nat.cast_one, Nat.cast_pow, add_sub_cancel_left, norm_pow]
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have h : ‖(n : ℂ_[p])-1‖ < expRadius p := by
    rw [hn]
    apply lt_of_lt_of_le _ (inv_p_le_expRadius _)
    rw [sq]
    exact mul_lt_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨_, ⟨n, Nat.cast_ne_zero.mpr (by unfold n; omega), ?_, rfl⟩, ?_⟩
  · exact mem_algebraicClosure_iff.mp (natCast_mem _ _)
  · rw [← norm_pos_iff, norm_log h, hn]
    positivity

end TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms
