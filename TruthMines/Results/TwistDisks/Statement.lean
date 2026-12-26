module

public import TruthMines.Results.HybridDensity.Statement
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Disks without zeros for a positive proportion of degree-three twists

Two arithmetic conditions enter in addition to the analytic class.
The shifted sum involves only the untwisted coefficients and ordinary
divisibility. The second is cancellation of the finite Fourier transform
of the root numbers, separately in each parity. Neither contains an
L-value. For a full-level cuspidal base the manuscript derives the former
from Blomer–Li, Theorem 2, and describes the hyper-Kloosterman estimate
giving the latter. These arithmetic inputs are explicit hypotheses here.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Finset
open scoped Classical ComplexConjugate

/-- All primitive characters at their exact conductor. -/
def level (q : ℕ) : Finset Twist :=
  if h : 0 < q then
    letI : NeZero q := ⟨h.ne'⟩
    univ.image (fun χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive} =>
      (⟨q, h, χ.val, χ.property⟩ : Twist))
  else ∅

/-- Exclude the diagonal. For u positive this tests q ∣ u - 1 ≠ 0. -/
def hit (q u : ℕ) : ℂ := if u ≠ 1 ∧ (u : ZMod q) = 1 then 1 else 0

/-- A sharp partial sum version of the shifted divisor correlation.
Each inner count counts factorizations m n - 1 = ℓ d r, with r positive. -/
def ShiftedDivisor (a : ArithmeticFunction ℂ) : Prop :=
  ∃ δ B : ℝ, 0 < δ ∧ δ < 1/4 ∧ 0 < B ∧
    ∀ m ℓ X D : ℕ, 0 < m → 0 < ℓ → 0 < X →
      ‖∑ n ∈ Icc 1 X, a n * ∑ d ∈ Icc 1 D, hit (ℓ*d) (m*n)‖ ≤
        B * (m:ℝ)^(1/2-δ) * (X:ℝ)^(1-δ)

/-- Square-root cancellation up to an arbitrarily small power in the
root number transform on each parity at a given modulus. -/
def RootCancellation (ω : Twist → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ b : Bool, ∀ m n : ℕ,
    ‖∑ x ∈ (level q).filter (fun x => decide x.χ.Even = b),
      ω x * x.χ m * conj (x.χ n)‖ ≤ C * (q:ℝ)^(1/2+ε)

/-- One plus the squared norm of the Dirichlet inverse up to Q on
the critical line. For the full-level cuspidal examples this is
O(log Q) by Rankin–Selberg theory. -/
def inverseEnergy (F : Family 3) (Q : ℝ) : ℝ :=
  1 + ∑ n ∈ Icc 1 ⌊Q⌋₊, ‖F.b n‖^2 / (n:ℝ)

/-- A fixed positive proportion, uniformly at all centers up to a small
power of Q. The selected twists may depend on the center. -/
def Claim.manyClearDisks : Prop :=
  ∀ F : Family 3, F.Admissible → (∃ A : ℝ, 1 ≤ A ∧ PrimeBound F A) →
    (∀ x : Twist, x ∈ F.twists) →
    (∀ x y : Twist, x.q = y.q → (x.χ.Even ↔ y.χ.Even) →
      F.conductor x = F.conductor y ∧ F.shift x = F.shift y) →
    ShiftedDivisor F.a → RootCancellation F.root →
    ∃ τ c η b₀ Q₀ : ℝ, 0 < τ ∧ 0 < c ∧ 0 < η ∧ 0 < b₀ ∧ 2 ≤ Q₀ ∧
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ t : ℝ, |t| ≤ Q^τ →
        ∃ S : Finset Twist, η * Q^2 ≤ (S.card:ℝ) ∧
          ∀ x ∈ S, x ∈ F.twists ∧ (x.q:ℝ) ≤ Q ∧
            ∀ z : ℂ, ‖z - (1/2 + t * Complex.I)‖ ≤ c / Real.log Q →
              F.Λ x z ≠ 0 ∧ b₀ ≤ ‖F.L x z‖ * Real.sqrt (inverseEnergy F Q)

end TruthMines.Results.TwistDisks
