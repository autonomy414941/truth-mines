module
public import TruthMines.Results.JointParityBarrier.Statement.Ensemble

/-! # Two tagged strings

The first tag belongs only to Z and the second only to X. The source energy
is evaluated in the computational basis, once per orbit of the X string.
The output tests act on the entire physical space E. -/

@[expose] public section

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

abbrev Wire (n : ℕ) := Label n × Bool × Bool

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E

def toggle (t r : Label n) : Label n := fun i => xor (t i) (r i)

def signZ (s r : Label n) (d : Bool) : ℝ :=
  bit s r * (if d then -1 else 1)

def tag (s r : Label n) : Bool := decide (bit s r = -1)

def pairCost (p q : ℝ) (x y : ℂ) : ℝ :=
  ((2 - p) * ‖x‖^2 + (2 - q) * ‖y‖^2 - 2 * (star x * y).re) / 4

def sourceCost (s t : Label n) (v : Wire n → ℂ) : ℝ :=
  ∑ r, ∑ d : Bool,
    pairCost (signZ s r d) (signZ s (toggle t r) d) (v (r,d,false)) (v (toggle t r,d,true))

def sizeSq (v : Wire n → ℂ) : ℝ := ∑ i, ‖v i‖^2

def sourceGap : ℝ := (2 - Real.sqrt 2) / 4

def endpoint₀ (s r : Label n) : Wire n := (r, tag s r, false)
def endpoint₁ (s t r : Label n) : Wire n := (toggle t r, tag s r, true)

/-- A unit joint +1 vector for each r when the pair is even. -/
def idealVector (s t r : Label n) (i : Wire n) : ℂ :=
  if i = endpoint₀ s r ∨ i = endpoint₁ s t r then ↑(Real.sqrt 2 / 2) else 0

def basisEncoding (X : Wire n → E) : Prop :=
  (∀ i, ‖X i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪X i, X j⟫_ℂ = 0

def encoded (X : Wire n → E) (s t r : Label n) : E :=
  (Real.sqrt 2 / 2) • (X (endpoint₀ s r) + X (endpoint₁ s t r))

def normalized (H : Label n → Label n → E →L[ℂ] E) : Prop :=
  ∀ s t, star (H s t) = H s t ∧ ∀ v, 0 ≤ ray (H s t) v ∧ ray (H s t) v ≤ ‖v‖^2

def Claim.source : Prop :=
  ∀ (n : ℕ) (s t : Label n),
    (∀ v : Wire n → ℂ, 0 ≤ sourceCost s t v ∧ sourceCost s t v ≤ sizeSq v) ∧
    (bit s t = 1 → ∀ r, sizeSq (idealVector s t r) = 1 ∧
      sourceCost s t (idealVector s t r) = 0) ∧
    (bit s t = -1 → (∀ v, sourceGap * sizeSq v ≤ sourceCost s t v) ∧
      ∃ v, 0 < sizeSq v ∧ sourceCost s t v = sourceGap * sizeSq v)

def Claim.localization : Prop :=
  ∀ (n k w j : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : Label n → Label n → E →L[ℂ] E) (X : Wire n → E) (c a b : ℝ),
    0 ≤ c → c+2 ≤ 2^w → 0 ≤ a → a ≤ b → b ≤ 1 → normalized H → presented H k c →
    basisEncoding X → totalCost H (encoded X) ≤ a * totalMass (encoded X) →
    8 < 4^(j+1) * (b-a) → 2^(j+2) * (w+2+(j+1)*k) ≤ n →
    ∃ (s t : Label n) (u : E), bit s t = -1 ∧ ‖u‖ = 1 ∧ ray (H s t) u < b

end
end TruthMines.Results.JointParityBarrier
