module

public import TruthMines.Results.ContinuedFractions.TraceScale

/-!
# Boxes of signed sums

One coordinate for the period length, one for each selected exponent.
At step r allow coefficients of absolute value at most 2r+1 and keep the
linear combinations that belong to the period interval on the sampling
filter. The number of indices grows polynomially in r even when the
number of selected exponents is large.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.ContinuedFractions.TraceScale
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter Finset
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling along)

variable {κ : Type} [Fintype κ] (P : TraceScale) (f : κ → ℕ → ℕ)

abbrev Coeff (κ : Type) := Option κ → ℤ

def eval (a : Coeff κ) (n : ℕ) : ℤ :=
  a none * P.length n + ∑ j, a (some j) * f j n

def expnt (a : Coeff κ) (n : ℕ) := (P.eval f a n).toNat

variable [Sampling]

def InBox (r : ℕ) (a : Coeff κ) : Prop :=
  (∀ j, |a j| ≤ 2 * (r : ℤ) + 1) ∧ ∀ᶠ n in along,
    0 ≤ P.eval f a n ∧ P.eval f a n ≤ P.length n

abbrev Index (r : ℕ) := {a // P.InBox f r a}

variable {P f} {r l : ℕ}

theorem InBox.mono {a : Coeff κ} (ha : P.InBox f r a) (h : r ≤ l) :
    P.InBox f l a :=
  ⟨fun j => (ha.1 j).trans (by omega), ha.2⟩

theorem InBox.le {a : Coeff κ} (ha : P.InBox f r a) :
    ∀ᶠ n in along, P.expnt f a n ≤ P.length n := by
  filter_upwards [ha.2] with n hn
  unfold expnt
  omega

def encode (a : P.Index f r) : Option κ → Fin (4 * (r+1)) :=
  fun i => ⟨(a.val i + (2 * (r : ℤ) + 1)).toNat, by
    have := abs_le.mp (a.property.1 i)
    omega⟩

theorem encode_inj : Function.Injective (encode (P := P) (f := f) (r := r)) := by
  intro a b h
  apply Subtype.ext
  funext i
  have ha := abs_le.mp (a.property.1 i)
  have hb := abs_le.mp (b.property.1 i)
  have he := congrArg Fin.val (congrFun h i)
  simp only [encode] at he
  omega

open scoped Classical in
instance instIndex : Fintype (P.Index f r) :=
  Fintype.ofInjective encode encode_inj

variable (P f)

theorem first (r : ℕ) : ∃ a : P.Index f r, P.expnt f a.val = P.length := by
  let a : Coeff κ := fun j => Option.elim j 1 (fun _ => 0)
  have he (n) : P.eval f a n = P.length n := by simp [eval, a]
  refine ⟨⟨a, fun j => ?_, Eventually.of_forall fun n => by simp [he]⟩, ?_⟩
  · cases j <;> simp [a]
    omega
  · funext n
    simp [expnt, he]

def family : ResidueFamily P.cost where
  I := P.Index f
  ft _ := inferInstance
  v _ a := P.entry (P.expnt f a.val)
  nonneg := P.nonneg
  one r := by
    obtain ⟨a, ha⟩ := P.first f r
    refine ⟨a, ?_⟩
    change P.entry (P.expnt f a.val) = 1
    rw [ha]
    funext n
    exact (P.period n).ratio_self
  mono := by
    intro r l h
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨a.val, a.property.mono h⟩, rfl⟩
  bounded _ a := P.bounded a.property.le
  height _ := P.height _ (fun a => a.property.le)
  poly := by
    classical
    refine ⟨4 ^ Fintype.card (Option κ), Fintype.card (Option κ), fun r => ?_⟩
    refine (Fintype.card_le_of_injective encode encode_inj).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, mul_pow]

variable {P f} {a : Coeff κ}

theorem InBox.mem (ha : P.InBox f r a) (F : IntermediateField ℚ ℂ) :
    complexify (P.entry (P.expnt f a)) ∈ (P.family f).span F r :=
  (P.family f).mem F r (show P.Index f r from ⟨a, ha⟩)

end TruthMines.ContinuedFractions.TraceScale
