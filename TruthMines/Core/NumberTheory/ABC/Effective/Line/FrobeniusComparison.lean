-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group the definitions and proofs from
-- Effective.Line.FrobeniusEstimate, Effective.Line.FrobeniusComparison.
module

public import TruthMines.Core.NumberTheory.ABC.Zero.Tangent
public import TruthMines.Core.RingTheory.LogValuation.Basic
import TruthMines.Core.NumberTheory.ABC.Effective.Line.FrobeniusExtraction
import TruthMines.Core.NumberTheory.ABC.Witt.Determinant

/-!
# Frobenius extraction with two valuations (statement)

Interface used in the valued zero estimate.
-/

@[expose] public section
namespace TruthMines.Core.NumberTheory.ABC.Effective.Line.Root

open ABC.Witt ABC.Zero TruthMines.Core.RingTheory MvPolynomial

/-- Extract a Frobenius coefficient with simultaneous valuation estimates.
`v` is the valuation to keep large. The reversed estimate on `w` expresses
that the coefficient was obtained by cheap differentiation.

Killing every level-`k` tangent saves work on that level and above, leading
to costs at scale `p ^ k`. -/
def Compare : Prop :=
  ∀ {σ K Γ : Type} [Fintype σ] [Field K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {p s : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p] [NeZero s]
    (k : Fin s)
    (v w : LogValuation (WP σ s K) Γ) {t u : WithBot Γ} (_ : 0 ≤ t) (_ : 0 ≤ u)
    (_ : ∀ j, v (X j) ≤ (p ^ j.2.val) • t)
    (_ : ∀ j, w (X j) ≤ (p ^ j.2.val) • t)
    (_ : ∀ i j f, w (D p i j f) ≤ w f + (p ^ j.val) • u)
    {f : WP σ s K} (_ : ∀ i, D p i k f = 0)
    {d : ℝ} (_ : Deg (wt p) (p * d) f),
    ∃ g, Deg (wt p) d g ∧
      v f ≤ p • v g + (Fintype.card σ * p ^ k.val) • t ∧
      p • w g ≤ w f + (Fintype.card σ * p ^ k.val) • (t + u)

end TruthMines.Core.NumberTheory.ABC.Effective.Line.Root
end

/-!
# Cost in a second valuation

This proves `Compare` (`FrobeniusEstimate`) by greedy extraction
(`FrobeniusExtraction`, which contains an overview). In addition to preserving one
chosen valuation as guaranteed there, bound the cost in a second valuation
using that all steps are inexpensive multiplications and differentiation.
-/

namespace TruthMines.Core.NumberTheory.ABC.Effective.Line.Root
open ABC.Zero ABC.Witt MvPolynomial TruthMines.Core.RingTheory

section
variable {σ K Γ : Type} [Field K]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {p s : ℕ} [Fact p.Prime]
    {w : LogValuation (WP σ s K) Γ} {t u : WithBot Γ}

private lemma iter_bound
    (h : ∀ i j f, w (D p i j f) ≤ w f + p ^ j.val • u)
    (i : σ) (j : Fin s) (n : ℕ) (f) :
    w ((D p i j)^[n] f) ≤ w f + n • (p ^ j.val • u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', succ_nsmul, ← add_assoc]
    exact (h i j _).trans (add_le_add_left ih _)

private lemma Reach.bound {c : ℕ} {f g} (r : Reach p c f g)
    (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hx : ∀ j, w (X j) ≤ p ^ j.2.val • t)
    (h : ∀ i j f, w (D p i j f) ≤ w f + p ^ j.val • u) :
    w g ≤ w f + c • (t + u) := by
  induction r with
  | refl => exact le_add_of_nonneg_right (nsmul_nonneg (add_nonneg ht hu) _)
  | trans _ _ hab hbc =>
    rw [add_smul, ← add_assoc]
    exact hbc.trans (add_le_add_left hab _)
  | op f i j n a ha =>
    refine (iter_bound h i j n _).trans ?_
    rw [w.map_mul, w.map_pow, smul_add, mul_smul, mul_smul, ← add_assoc]
    refine add_le_add_left (add_le_add_right ?_ _) _
    exact (nsmul_le_nsmul_right (hx (i, j)) a).trans
      (nsmul_le_nsmul_left (nsmul_nonneg ht _) ha)

end

public theorem comparison : Compare := by
  intro σ K Γ _ _ _ _ _ p s _ _ _ _ k v w t u ht hu hv hw hd f hf d hdeg
  obtain ⟨g, r, h⟩ := greedy p v ht hv k.val k.isLt.le f
    (fun i _ hj => by rw [Fin.ext hj]; exact hf i)
  refine ⟨g, (r.degree hdeg).of_frobenius, ?_, ?_⟩
  · rw [← v.map_pow]
    exact h
  · rw [← w.map_pow]
    exact r.bound ht hu hw hd

end TruthMines.Core.NumberTheory.ABC.Effective.Line.Root
