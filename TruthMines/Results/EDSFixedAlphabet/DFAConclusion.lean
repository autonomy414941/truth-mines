module

public import TruthMines.Results.EDSFixedAlphabet.RankTransfer

/-!
# Fixed-alphabet target reduced to an irreducible EDS representation theorem

The block theorem is supplied as an argument, to keep the analytic and
rank-transfer proofs independent of a particular algebraic construction.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.DFAConclusion

open TruthMines.Core.Automata
open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSFixedAlphabet.MortalityTransfer
open TruthMines.Results.EDSFixedAlphabet.PartialBound
open TruthMines.Results.EDSFixedAlphabet.RankTransfer

universe u v
variable {Q : Type u} {α : Type v}

def namedLetter (A : Automaton Q α) (a : α) : transitionMonoid A :=
  ⟨fun q => A.step q a, Submonoid.subset_closure ⟨a,rfl⟩⟩

@[simp] theorem named_eval (A : Automaton Q α) (w : List α) (q : Q) :
    (wordValue (namedLetter A) w).val q = A.eval q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    change (wordValue (namedLetter A) w).val (A.step q a) = A.eval (A.step q a) w
    exact ih _

theorem wordValue_surj (A : Automaton Q α) :
    Function.Surjective (wordValue (namedLetter A)) := by
  intro s
  have reach (t : transitionMonoid A) : ∃ w, (wordValue (namedLetter A) w).val = t.val := by
    obtain ⟨t,ht⟩ := t
    unfold transitionMonoid at ht
    induction ht using Submonoid.closure_induction with
    | mem t ht =>
      obtain ⟨a,rfl⟩ := ht
      refine ⟨[a], ?_⟩
      change (1 : Function.End Q) * (namedLetter A a).val = (namedLetter A a).val
      exact one_mul _
    | one => exact ⟨[],rfl⟩
    | mul s t hs ht is it =>
      obtain ⟨w,hw⟩ := is
      obtain ⟨v,hv⟩ := it
      exact ⟨v++w,by rw [wordValue_append]; change _ * _ = s*t; rw [hw,hv]⟩
  obtain ⟨w,hw⟩ := reach s
  exact ⟨w,Subtype.ext hw⟩

theorem word_fullImage [Fintype Q] [DecidableEq Q] (A : Automaton Q α) (w : List α) :
    fullImage (transitionMonoid A).subtype (wordValue (namedLetter A) w) =
      A.image Finset.univ w := by
  unfold fullImage Automaton.image
  apply congrArg (Finset.univ.image)
  funext q
  exact named_eval A w q

/-- Exact algebraic input. Its proof should supply block data, not word bounds. -/
def EDSBlockAvailability : Prop :=
  ∀ (S : Type u) [Monoid S] [Finite S], IsEDS S →
  ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [Nontrivial V] (R : S →* Module.End ℚ V), Irreducible R → Nonempty (BlockModel R)

theorem rank_bound_forty_of_blocks (hBlocks : EDSBlockAvailability.{u}) :
    ∀ (Q : Type u) (α : Type v) [Fintype Q] [DecidableEq Q] [Fintype α]
      (A : Automaton Q α) (r : ℕ), IsEDS ↥(transitionMonoid A) → HasMinimumRank A r →
      ∃ w : List α, (A.image Finset.univ w).card = r ∧
        w.length ≤ 40 * budget (Fintype.card α) (Fintype.card Q-r) := by
  let C := 40
  have hC := partialInjectionBoundForty.{u,v}
  intro Q α _ _ _ A r hEDS hRank
  let S := ↥(transitionMonoid A)
  let _ : Finite S := Finite.of_injective (β := Q → Q) (fun t : S => t.val) Subtype.val_injective
  let φ : S →* Function.End Q := (transitionMonoid A).subtype
  let letters := namedLetter A
  have lo (s : S) : r ≤ (fullImage φ s).card := by
    obtain ⟨w,rfl⟩ := wordValue_surj A s
    change r ≤ (fullImage (transitionMonoid A).subtype (wordValue (namedLetter A) w)).card
    rw [word_fullImage]
    exact hRank.2 w
  obtain ⟨w₀,h₀⟩ := hRank.1
  have h₀' : (fullImage φ (wordValue letters w₀)).card = r := by
    change (fullImage (transitionMonoid A).subtype (wordValue (namedLetter A) w₀)).card = r
    rw [word_fullImage]
    exact h₀
  have mortality (X : Type u) [AddCommGroup X] [Module ℚ X] [FiniteDimensional ℚ X]
      (R : S →* Module.End ℚ X) (h0 : R (wordValue letters w₀) = 0) :
      ∃ w : List α, R (wordValue letters w) = 0 ∧
        w.length ≤ C * budget (Fintype.card α) (Module.finrank ℚ X) := by
    apply word_of_irreducibles letters C _ R ⟨w₀,h0⟩
    intro Y _ _ _ _ T hT hM
    obtain ⟨D⟩ := hBlocks S hEDS Y T hT
    exact word_of_block T D letters hM C (fun P _ F hF hM => hC P α F hF hM)
  obtain ⟨w,hw,hlen⟩ := min_rank_of_mortality φ r letters C lo w₀ h₀' mortality
  refine ⟨w,?_,hlen⟩
  change (fullImage (transitionMonoid A).subtype (wordValue (namedLetter A) w)).card = r at hw
  rw [word_fullImage] at hw
  exact hw

theorem rank_bound_of_blocks (hBlocks : EDSBlockAvailability.{u}) :
    FixedAlphabetRankBound.{u,v} := ⟨40,rank_bound_forty_of_blocks hBlocks⟩

end TruthMines.Results.EDSFixedAlphabet.DFAConclusion
