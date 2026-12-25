/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Finset.Max
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Definitions and Claims for the Mixed Inhomogeneous Littlewood Conjecture

Declares `distInt`, `IsDividingSeq`, `divIndices`, `maxDivisor`, `pseudoAbs`, and the two
settled headline claims resolving Conjecture 3.1 of Sam Chow and Owen Jones (`arXiv:2610.15809v1`,
Section 3.2) and establishing the exact `1 / 4` supremum for the two-sided mixed inhomogeneous
Littlewood constant.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MixedInhomogeneousLittlewood

/-- Distance from a real number `x` to the nearest integer `‖x‖ = min_{m ∈ ℤ} |x - m|`. -/
noncomputable def distInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

/-- A sequence `d : ℕ → ℕ` is a **dividing sequence** (`𝒟 = (d_ℓ)` in Chow and Jones,
`arXiv:2610.15809v1`, Section 3.2) if it consists of strictly increasing positive integers
with `d ℓ ∣ d (ℓ + 1)` for every `ℓ : ℕ`. -/
def IsDividingSeq (d : ℕ → ℕ) : Prop :=
  (∀ ℓ : ℕ, 0 < d ℓ) ∧ StrictMono d ∧ (∀ ℓ : ℕ, d ℓ ∣ d (ℓ + 1))

/-- Finite candidate index set `{ℓ ≤ |m| : d ℓ ∣ m}` capturing all dividing levels when `m ≠ 0`. -/
def divIndices (d : ℕ → ℕ) (m : ℤ) : Finset ℕ :=
  (Finset.range (m.natAbs + 1)).filter (fun ℓ => ((d ℓ : ℤ) ∣ m))

/-- Maximal divisor `d_ℓ` of `m` from `d` (returning `1` if `m ≠ 0` and no `d_ℓ` divides `m`,
and `0` if `m = 0`). -/
def maxDivisor (d : ℕ → ℕ) (m : ℤ) : ℕ :=
  if m = 0 then 0
  else if h : (divIndices d m).Nonempty then d ((divIndices d m).max' h)
  else 1

/-- The `𝒟`-adic pseudo-absolute value `|m|_𝒟 = min ({1} ∪ {d_ℓ⁻¹ : d_ℓ ∣ m})` for `m ≠ 0`,
with `|0|_𝒟 = 0` (Chow and Jones, `arXiv:2610.15809v1`, Section 3.2). -/
noncomputable def pseudoAbs (d : ℕ → ℕ) (m : ℤ) : ℝ :=
  if m = 0 then 0 else ((maxDivisor d m : ℝ))⁻¹


/-- **Negative Resolution of Chow–Jones Conjecture 3.1 (Mixed Inhomogeneous Littlewood,
`arXiv:2610.15809v1`, Section 3.2)**. -/
def ChowJonesMixedInhomogeneousLittlewoodDisproof : Prop :=
  ¬ (∀ (α : ℝ), Irrational α →
      ∀ (d : ℕ → ℕ), (∀ ℓ : ℕ, 0 < d ℓ) → StrictMono d → (∀ ℓ : ℕ, d ℓ ∣ d (ℓ + 1)) →
        ∀ (n₀ : ℤ) (γ : ℝ),
          Filter.liminf
            (fun n : ℕ =>
              (n : ℝ) *
                sInf { x : ℝ | ∃ ℓ : ℕ, ((d ℓ : ℤ) ∣ ((n : ℤ) - n₀)) ∧ x = (d ℓ : ℝ)⁻¹ } *
                sInf (Set.range fun m : ℤ => |(n : ℝ) * α - γ - (m : ℝ)|))
            Filter.atTop = 0) ∧
  ¬ (∀ (α : ℝ), Irrational α →
      ∀ (d : ℕ → ℕ), (∀ ℓ : ℕ, 0 < d ℓ) → StrictMono d → (∀ ℓ : ℕ, d ℓ ∣ d (ℓ + 1)) →
        ∀ (n₀ : ℤ) (γ : ℝ),
          Filter.liminf
            (fun n : ℕ =>
              (n : ℝ) *
                sInf (insert (1 : ℝ)
                  { x : ℝ | ∃ ℓ : ℕ, ((d ℓ : ℤ) ∣ ((n : ℤ) - n₀)) ∧ x = (d ℓ : ℝ)⁻¹ }) *
                sInf (Set.range fun m : ℤ => |(n : ℝ) * α - γ - (m : ℝ)|))
            Filter.atTop = 0)

/-- **Sharp `1 / 4` Supremum for the Two-Sided Mixed Inhomogeneous Littlewood Constant**. -/
def MixedInhomogeneousLittlewoodSharpSupremum : Prop :=
  sSup
    { c : ℝ |
      ∃ (α : ℝ) (d : ℕ → ℕ) (n₀ : ℤ) (γ : ℝ),
        Irrational α ∧ IsDividingSeq d ∧ (∀ a b : ℤ, γ ≠ (a : ℝ) * α + (b : ℝ)) ∧
        c = Filter.liminf
          (fun n : ℤ => |(n : ℝ)| * pseudoAbs d (n - n₀) * distInt ((n : ℝ) * α - γ))
          (Filter.comap Int.natAbs Filter.atTop) } =
    (1 / 4 : ℝ)

/-! ## Claims -/

def Claim.chowJonesMixedInhomogeneousLittlewoodDisproof : Prop :=
  ChowJonesMixedInhomogeneousLittlewoodDisproof

def Claim.mixedInhomogeneousLittlewoodSharpSupremum : Prop :=
  MixedInhomogeneousLittlewoodSharpSupremum

end TruthMines.Results.MixedInhomogeneousLittlewood
