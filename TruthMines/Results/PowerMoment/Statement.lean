module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Statements for the Sixth Moment of Weyl Sums

Defines positive triples, power sums, additive energy, and the four headline claims:

* `Claim.energy_bound`
* `Claim.sixth_moment`
* `Claim.diagonal`
* `Claim.three_powers`
-/

@[expose] public section

open Finset Filter Real
open scoped Classical

noncomputable section

namespace PowerMoment

abbrev J := Fin 3
abbrev Triple := J → ℕ

def Box (B : ℕ) (x : Triple) := ∀ i, 0 < x i ∧ x i ≤ B

def sumPow (k : ℕ) (x : Triple) := ∑ i, x i ^ k

def pairSet {α β γ : Type} [DecidableEq γ] (f : α → γ) (s : Finset α) (g : β → γ) (t : Finset β) :=
  (s ×ˢ t).filter fun z => f z.1 = g z.2

def energy {α γ : Type} [DecidableEq γ] (f : α → γ) (s : Finset α) : ℝ := #(pairSet f s f s)

def triples (B : ℕ) : Finset Triple := Fintype.piFinset (fun _ => Icc 1 B)

def represented (ℓ N : ℕ) := (Icc 1 N).filter fun n =>
  ∃ x : Triple, (∀ i, 0 < x i) ∧ sumPow ℓ x = n

end PowerMoment

namespace TruthMines.Results.PowerMoment

open _root_.PowerMoment

def Claim.energy_bound : Prop :=
  ∀ {ℓ : ℕ}, 3 ≤ ℓ → ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Triple,
      (∀ x ∈ s, Box B x) → energy (sumPow ℓ) s ≤ C * (B:ℝ)^(3+ε)

/-- The number of ordered positive solutions of
`x₁^ℓ+x₂^ℓ+x₃^ℓ = y₁^ℓ+y₂^ℓ+y₃^ℓ` in the box of side `B` is `O_{ℓ,ε}(B^(3+ε))`. -/
def Claim.sixth_moment : Prop :=
  ∀ {ℓ : ℕ}, 3 ≤ ℓ → ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B →
      (#{z ∈ triples B ×ˢ triples B | sumPow ℓ z.1 = sumPow ℓ z.2} : ℝ) ≤ C * (B:ℝ)^(3+ε)

/-- All six coefficients are arbitrary nonzero integers. The constant is
independent of them and of the right-hand side. Zero and negative inputs
and all of the linear spaces on the hypersurface are included. -/
def Claim.diagonal : Prop :=
  ∀ {ℓ : ℕ}, 3 ≤ ℓ → ∀ {ε : ℝ}, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ c : Fin 6 → ℤ, (∀ i, c i ≠ 0) →
      ∀ r : ℤ, ∀ s : Finset (Fin 6 → ℤ),
      (∀ x ∈ s, (∀ i, (x i).natAbs ≤ B) ∧ (∑ i, c i * (x i)^ℓ) = r) →
      (#s : ℝ) ≤ C * (B:ℝ)^(3+ε)

/-- At least `c N^(3/ℓ-ε)` distinct integers in `[1,N]` are sums of three positive powers. -/
def Claim.three_powers : Prop :=
  ∀ {ℓ : ℕ}, 3 ≤ ℓ → ∀ {ε : ℝ}, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 3 ≤ N → c * (N:ℝ)^(3/(ℓ:ℝ)-ε) ≤ #(represented ℓ N)

end TruthMines.Results.PowerMoment
