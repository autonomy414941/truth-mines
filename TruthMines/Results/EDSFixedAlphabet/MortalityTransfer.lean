module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TruthMines.Results.EDSFixedAlphabet.PartialBound
public import TruthMines.Results.EDSFixedAlphabet.Blocks.Irreducible

/-!
# Mortality transfer across invariant subspaces

This module records the named-letter reduction underlying the general
rank bound. The irreducible block decomposition is a separate input
and is not replaced by a statement about anonymous monoid products.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.MortalityTransfer

open TruthMines.Results.EDSFixedAlphabet
open TruthMines.Results.EDSFixedAlphabet.Costs

universe u v w z

variable {K : Type u} {V : Type v} {S : Type w} {α : Type z}
variable [Field K] [AddCommGroup V] [Module K V] [Monoid S]

/-- Word products use endomorphism composition, so later letters multiply on the left. -/
def wordValue (letters : α → S) : List α → S
  | [] => 1
  | a::w => wordValue letters w * letters a

@[simp] theorem wordValue_append (letters : α → S) (u v : List α) :
    wordValue letters (u ++ v) = wordValue letters v * wordValue letters u := by
  induction u with
  | nil => simp [wordValue]
  | cons a u ih => simp [wordValue, ih, mul_assoc]

theorem budget_mono (k : ℕ) : Monotone (budget k) := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h : budget k a ≤ budget k a + budget k d := by omega
  exact h.trans (budget_superadditive k a d)

def Invariant (R : S →* Module.End K V) (P : Submodule K V) : Prop :=
  ∀ s : S, ∀ x ∈ P, R s x ∈ P

def Irreducible (R : S →* Module.End K V) : Prop :=
  ∀ P : Submodule K V, Invariant R P → P = ⊥ ∨ P = ⊤

/-- The checked EDS block action, retaining the dimension bound. -/
abbrev BlockModel (R : S →* Module.End K V) :=
  TruthMines.EDS.IrreducibleBlockData.{u,v,w,v} R

theorem run_block (R : S →* Module.End K V) (D : BlockModel R)
    (letters : α → S) (w : List α) (i : D.I) :
    runPartial (fun a => D.step (letters a)) w (some i) =
      D.step (wordValue letters w) i := by
  induction w generalizing i with
  | nil => exact (D.unit i).symm
  | cons a w ih =>
      change runPartial (fun b => D.step (letters b)) w (D.step (letters a) i) =
        D.step (wordValue letters w * letters a) i
      rw [D.multiply]
      cases h : D.step (letters a) i with
      | none => simp
      | some j => exact ih j

theorem word_of_block [Fintype α] (R : S →* Module.End K V)
    (D : BlockModel R) (letters : α → S)
    (hm : ∃ w : List α, R (wordValue letters w) = 0)
    (C : ℕ) (hC : ∀ (Q : Type v) [Fintype Q] (F : α → Q → Option Q),
      (∀ a, IsPartialInjection (F a)) →
      (∃ w : List α, ∀ q : Q, runPartial F w (some q) = none) →
      ∃ w : List α, (∀ q : Q, runPartial F w (some q) = none) ∧
        w.length ≤ C * budget (Fintype.card α) (Fintype.card Q)) :
    ∃ w : List α, R (wordValue letters w) = 0 ∧
      w.length ≤ C * budget (Fintype.card α) (Module.finrank K V) := by
  let _ : Fintype D.I := D.fin
  obtain ⟨p, hp⟩ := hm
  obtain ⟨w, hw, hlen⟩ := hC D.I (fun a => D.step (letters a))
    (fun a => D.partial_inj _) ⟨p, fun i => (run_block R D letters p i).trans
      (D.zero_step _ hp i)⟩
  have hall : (⨆ i, D.U i) ≤ LinearMap.ker (R (wordValue letters w)) := by
    apply iSup_le
    intro i
    exact D.kills _ i ((run_block R D letters w i).symm.trans (hw i))
  rw [D.span] at hall
  exact ⟨w, LinearMap.ker_eq_top.mp (top_le_iff.mp hall),
    hlen.trans (Nat.mul_le_mul_left C (budget_mono _ D.width))⟩

def onInvariant (R : S →* Module.End K V) (P : Submodule K V)
    (hP : Invariant R P) : S →* Module.End K P where
  toFun s := (R s).restrict (hP s)
  map_one' := by
    ext x
    change R 1 x = x
    simp
  map_mul' s t := by
    ext x
    change R (s*t) x = R s (R t x)
    simp

def onQuotient (R : S →* Module.End K V) (P : Submodule K V)
    (hP : Invariant R P) : S →* Module.End K (V ⧸ P) where
  toFun s := P.mapQ P (R s) (hP s)
  map_one' := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := P.mkQ_surjective y
    change P.mkQ (R 1 x) = P.mkQ x
    simp
  map_mul' s t := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := P.mkQ_surjective y
    change P.mkQ (R (s*t) x) = P.mkQ (R s (R t x))
    simp

theorem quotient_zero_iff (R : S →* Module.End K V) (P : Submodule K V)
    (hP : Invariant R P) (s : S) :
    onQuotient R P hP s = 0 ↔ ∀ x, R s x ∈ P := by
  constructor
  · intro hs x
    have hx := LinearMap.congr_fun hs (P.mkQ x)
    have h : R s x ∈ LinearMap.ker P.mkQ := hx
    rwa [Submodule.ker_mkQ] at h
  · intro hs
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := P.mkQ_surjective y
    change P.mkQ (R s x) = 0
    have h : R s x ∈ LinearMap.ker P.mkQ := by simpa only [Submodule.ker_mkQ] using hs x
    exact h

/-- Dimension induction needs only an arbitrary proper nonzero invariant subspace. -/
theorem word_of_irreducibles [Fintype α] (letters : α → S) (C : ℕ)
    (hIrr : ∀ (X : Type v) [AddCommGroup X] [Module K X] [FiniteDimensional K X]
      [Nontrivial X] (T : S →* Module.End K X), Irreducible T →
      (∃ w : List α, T (wordValue letters w) = 0) →
      ∃ w : List α, T (wordValue letters w) = 0 ∧
        w.length ≤ C * budget (Fintype.card α) (Module.finrank K X))
    [FiniteDimensional K V] (R : S →* Module.End K V)
    (hm : ∃ w : List α, R (wordValue letters w) = 0) :
    ∃ w : List α, R (wordValue letters w) = 0 ∧
      w.length ≤ C * budget (Fintype.card α) (Module.finrank K V) := by
  let Goal (n : ℕ) := ∀ (X : Type v) [AddCommGroup X] [Module K X]
    [FiniteDimensional K X], Module.finrank K X = n →
    ∀ T : S →* Module.End K X, (∃ w : List α, T (wordValue letters w) = 0) →
      ∃ w : List α, T (wordValue letters w) = 0 ∧
        w.length ≤ C * budget (Fintype.card α) (Module.finrank K X)
  have proof (n : ℕ) : Goal n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X _ _ _ hn T hm
      rcases subsingleton_or_nontrivial X with hX | hX
      · let _ : Subsingleton X := hX
        exact ⟨[], LinearMap.ext fun _ => Subsingleton.elim _ _, by simp⟩
      · let _ : Nontrivial X := hX
        by_cases hIr : Irreducible T
        · exact hIrr X T hIr hm
        unfold Irreducible at hIr
        push Not at hIr
        obtain ⟨P,hP,hbot,htop⟩ := hIr
        let U := onInvariant T P hP
        let W := onQuotient T P hP
        have hdim := P.finrank_quotient_add_finrank
        have hdU : Module.finrank K P < n := hn ▸ Submodule.finrank_lt htop
        have hp0 : 0 < Module.finrank K P := by
          let _ : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hbot
          exact Module.finrank_pos
        have hdW : Module.finrank K (X ⧸ P) < n := by omega
        obtain ⟨p,hzero⟩ := hm
        have hpW : W (wordValue letters p) = 0 :=
          (quotient_zero_iff T P hP _).mpr (by simp [hzero])
        have hpU : U (wordValue letters p) = 0 := by
          apply LinearMap.ext
          intro x
          apply Subtype.ext
          change T (wordValue letters p) x = 0
          simp [hzero]
        obtain ⟨a,ha,hda⟩ := ih _ hdW (X ⧸ P) rfl W ⟨p,hpW⟩
        obtain ⟨b,hb,hdb⟩ := ih _ hdU P rfl U ⟨p,hpU⟩
        have hmem := (quotient_zero_iff T P hP _).mp ha
        refine ⟨a ++ b, ?_, ?_⟩
        · apply LinearMap.ext
          intro x
          rw [wordValue_append, map_mul]
          change T (wordValue letters b) (T (wordValue letters a) x) = 0
          have hz := LinearMap.congr_fun hb ⟨T (wordValue letters a) x, hmem x⟩
          exact congrArg Subtype.val hz
        · rw [List.length_append, ← hdim]
          have hlen := Nat.add_le_add hda hdb
          rw [← Nat.mul_add] at hlen
          exact hlen.trans (Nat.mul_le_mul_left C (budget_superadditive _ _ _))
  exact proof _ V rfl R hm

end TruthMines.Results.EDSFixedAlphabet.MortalityTransfer
