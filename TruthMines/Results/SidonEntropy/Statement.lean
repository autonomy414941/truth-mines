module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Prod

/-!
# Statements for the Sharp Entropy Order Range on Sidon Sets

Declares the allowed Rényi order range (`Allowed`), probability simplex (`simplex`,
`uniform`), Sidon indexing and sum distributions (`Sidon`, `out`, `outputs`, `mass`,
`moment`), Shannon and Rényi entropies (`entropy`, `renyi`), and the four main results
(`Claim.ajjanagadde`, `Claim.renyi_le`, `Claim.binary_witness`, `Claim.sharp`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonEntropy

open Finset Real
open scoped Classical

/-- The order range up to the second root of 2^a = 4a−2. -/
def Allowed (a : ℝ) : Prop := 0 < a ∧ (a ≤ 1 ∨ (2 : ℝ) ^ a ≤ 4 * a - 2)

def simplex (I : Type) [Fintype I] : Set (I → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

def uniform (I : Type) [Fintype I] : I → ℝ := fun _ ↦ (Fintype.card I : ℝ)⁻¹

def Sidon {I G : Type} [AddCommGroup G] (v : I → G) : Prop :=
  ∀ i j k l, v i + v j = v k + v l → (i = k ∧ j = l) ∨ (i = l ∧ j = k)

def out {I G : Type} [AddCommGroup G] (v : I → G) (z : I × I) := v z.1 + v z.2

def outputs {I G : Type} [AddCommGroup G] [Fintype I] (v : I → G) := univ.image (out v)

/-- Output probabilities for independent inputs of laws p and q. -/
def mass {I G : Type} [AddCommGroup G] [Fintype I] (v : I → G) (p q : I → ℝ) (s : G) :=
  ∑ z : I × I with out v z = s, p z.1 * q z.2

def moment {I G : Type} [AddCommGroup G] [Fintype I] (a : ℝ) (v : I → G) (p q : I → ℝ) :=
  ∑ s ∈ outputs v, (mass v p q s) ^ a

def entropy {I G : Type} [Fintype I] [AddCommGroup G] (v : I → G) (p q : I → ℝ) :=
  ∑ s ∈ outputs v, negMulLog (mass v p q s)

def renyi {I G : Type} [Fintype I] [AddCommGroup G] (a : ℝ) (v : I → G) (p q : I → ℝ) :=
  if a = 1 then entropy v p q else log (moment a v p q) / (1 - a)

/-- Ajjanagadde's conjecture, stated as Conjecture 5.8 in Gu (2018).
The two independent input laws need not be the same. -/
def Claim.ajjanagadde : Prop :=
  ∀ {I G : Type} [Fintype I] [AddCommGroup G] [Nonempty I] {v : I → G},
    Sidon v → ∀ {p q : I → ℝ}, p ∈ simplex I → q ∈ simplex I →
      entropy v p q ≤ entropy v (uniform I) (uniform I)

/-- The extension to positive Rényi orders through the larger root of `2^a = 4a - 2`,
including Shannon entropy at `a = 1`. -/
def Claim.renyi_le : Prop :=
  ∀ {I G : Type} [Fintype I] [AddCommGroup G] [Nonempty I] {v : I → G} {a : ℝ},
    Allowed a → Sidon v → ∀ {p q : I → ℝ}, p ∈ simplex I → q ∈ simplex I →
      renyi a v p q ≤ renyi a v (uniform I) (uniform I)

/-- At every excluded order, an identical pair of biased inputs on a two-element Sidon
set gives strictly higher Rényi entropy. -/
def Claim.binary_witness : Prop :=
  ∀ {a : ℝ}, 1 < a → 4 * a - 2 < (2 : ℝ) ^ a →
    ∃ (v : Bool → ℤ) (p : Bool → ℝ), Sidon v ∧ p ∈ simplex Bool ∧
      renyi a v (uniform Bool) (uniform Bool) < renyi a v p p

/-- Uniform optimality on every nonempty finite Sidon set, for arbitrary independent
input laws, holds exactly in the stated range. -/
def Claim.sharp : Prop :=
  ∀ {a : ℝ}, 0 < a →
    ((∀ {I G : Type} [Fintype I] [Nonempty I] [AddCommGroup G]
      (v : I → G) (p q : I → ℝ), Sidon v → p ∈ simplex I → q ∈ simplex I →
      renyi a v p q ≤ renyi a v (uniform I) (uniform I)) ↔
      a ≤ 1 ∨ (2 : ℝ) ^ a ≤ 4 * a - 2)

end TruthMines.Results.SidonEntropy

end
