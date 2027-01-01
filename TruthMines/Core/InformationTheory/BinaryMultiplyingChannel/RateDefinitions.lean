module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Operational rates for the binary multiplying channel, with the original
finite independent uniform message alphabets and fixed block-length feedback
protocols. Symmetric vanishing-error, perfect-decoding and nonadaptive
rates use bits; the unequal-rate region uses nats. -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

open Finset Filter Real
open scoped Classical

abbrev mass (Ω : Type) [Fintype Ω] : ℝ := Fintype.card Ω

structure Labels where
  type : Type
  finite : Fintype type
  inhabited : Nonempty type

attribute [instance] Labels.finite Labels.inhabited

/-- The common bit-rate quantifier, with a mode-specific code witness. -/
def SymmetricRate (P : ℝ → ℕ → ℕ → ℕ → Prop) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n a b : ℕ, N ≤ n ∧ 0 < a ∧ 0 < b ∧
    (r - ε) * n * log 2 ≤ log a ∧ (r - ε) * n * log 2 ≤ log b ∧ P ε n a b

/-- Equal rates in the closure, permitting arbitrarily large block lengths.
The two finite message sets are independent and uniform. -/
def SymmetricAchievable (r : ℝ) : Prop :=
  SymmetricRate (fun ε n a b => ∃ (f : Fin a → Fin b → Fin b) (g : Fin a → Fin b → Fin a),
    Talk n f g ∧ error f g ≤ ε) r

def symmetricCapacity : ℝ := sSup {r | SymmetricAchievable r}

/-- Symmetric rates in the closure with zero error at each block
length in the witnessing sequence. -/
def ZeroErrorAchievable (r : ℝ) : Prop :=
  SymmetricRate (fun _ n a b => ∃ (f : Fin a → Fin b → Fin b) (g : Fin a → Fin b → Fin a),
    Talk n f g ∧ ∀ i j, f i j = j ∧ g i j = i) r

def zeroErrorCapacity : ℝ := sSup {r | ZeroErrorAchievable r}

/-- Closure of fixed-length zero-error rate pairs, with downward closure. -/
def ZeroErrorPair (r s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n a b : ℕ, 0 < n ∧ 0 < a ∧ 0 < b ∧
    n * (r-ε) ≤ log a ∧ n * (s-ε) ≤ log b ∧
    ∃ (f : Fin a → Fin b → Fin b) (g : Fin a → Fin b → Fin a),
      Talk n f g ∧ ∀ i j, f i j = j ∧ g i j = i

namespace Feedback

variable {A B : Type} {n : ℕ}

def output (a b : Word Bool n) : Word Bool n := fun i ↦ a i && b i

def silent (w : Word Bool n) := univ.filter (fun i ↦ w i = false)

def NoFeedback (u : A → Word Bool n) (v : B → Word Bool n) : Prop :=
  (∀ a, Function.Injective (fun b ↦ output (u a) (v b))) ∧
  (∀ b, Function.Injective (fun a ↦ output (u a) (v b)))

def NoFeedbackAchievable (r : ℝ) : Prop :=
  SymmetricRate (fun _ n a b => ∃ (u : Fin a → Word Bool n) (v : Fin b → Word Bool n), NoFeedback u v) r

def noFeedbackCapacity : ℝ := sSup {r | NoFeedbackAchievable r}

end Feedback

namespace Corner

def size (L : Labels) := log (mass L.type)

/-- Two independent, uniform messages, both recovered with vanishing
joint error. For each block size the number of uses is fixed in advance. -/
def Rates (a b t : ℝ) : Prop :=
  ∀ u : ℝ, t < u → ∀ l : ℝ, l < a → ∀ r : ℝ, r < b → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∃ (L R : Labels) (k : ℕ)
      (f : L.type → R.type → R.type) (g : L.type → R.type → L.type),
      (n : ℝ) * l ≤ size L ∧ (n : ℝ) * r ≤ size R ∧ (k : ℝ) ≤ n * u ∧
        Talk k f g ∧ error f g ≤ ε

end Corner

end TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
