module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.Growth
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rational germs and exceptional subspaces

Linear independence of the rational germs rules out every fixed proper
rational subspace, even after clearing arbitrary common denominators.
Consequently the Archimedean subspace theorem gives a product
lower bound on a set belonging to the ultrafilter.
-/

public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions

open TruthMines.Core.Combinatorics.Words (Sampling along)
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables (atScale escapes)

open Filter Core.NumberTheory.Transcendence

variable [Sampling]

variable {ι : Type} [Fintype ι] {x : ι → ℕ → ℚ}

variable {p : ℕ → ι → ℤ} {d : ℕ → ℤ}

theorem avoids_integer (hx : LinearIndependent ℚ (atScale ∘ x))
    (hp : ∀ᶠ n in along, d n ≠ 0 ∧ ∀ i, (p n i : ℚ) = d n * x i n) :
    CurvePeriods.Escapes ℚ (fun n i => (p n i : ℚ)) along := by
  have hd : ∀ᶠ n in along, (d n : ℚ) ≠ 0 := hp.mono fun n hn => by exact_mod_cast hn.1
  refine ((escapes hx).smul hd).congr ?_
  filter_upwards [hp] with n hn
  funext i
  exact (hn.2 i).symm

/-- The product lower bound needed at the sampling filter. The
coefficient field can be given with any choice of base field. -/
theorem productBound_of_integer {L : Type} [Field L] [Algebra L ℂ]
    {E : IntermediateField ℚ ℂ} {P : (∅ : Finset Nat.Primes) → Type}
    [∀ p, NormedField (P p)] [∀ p, CharZero (P p)] {D : ∀ p, IntermediateField ℚ (P p)}
    (hsub : CurvePeriods.IntegerProduct ∅ E D) (hL : ∀ z : L, algebraMap L ℂ z ∈ E) :
    ProductBound L := by
  intro ι _ x p d hdim hx hp A ha hA
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S, hS, h⟩ := hsub ι hdim A (fun _ => 0) ha (fun i => isEmptyElim i)
    (fun i j => by obtain ⟨z, he⟩ := hA i j; rw [← he]; exact hL z)
    (fun i => isEmptyElim i) 1 zero_lt_one
  have hout := (avoids_integer hx hp).avoids S hS
  filter_upwards [hout, avoids_integer hx hp ⊥ bot_ne_top] with n hn hne
  have hnz : p n ≠ 0 := fun he => hne (by simp [he]; rfl)
  by_contra! hsmall
  have hb : (∏ i, ‖A.mulVec (fun j => (p n j : ℂ)) i‖) ≤ ‖p n‖⁻¹ :=
    by simpa only [one_div] using (le_div_iff₀ (norm_pos_iff.mpr hnz)).mpr hsmall
  obtain ⟨W, hW, hw⟩ := h (p n) hnz (by simpa [Real.rpow_neg_one] using hb)
  exact hn W hW hw

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
