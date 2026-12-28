module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! # Twisting tests with both squares, an exact real pair and arbitrary countable exclusions -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

/-- All primitive twists of positive conductor prime to the specified prime. -/
structure Twist (ℓ : Nat.Primes) where
  q : ℕ
  nz : NeZero q
  η : DirichletCharacter ℂ q
  prim : η.IsPrimitive
  cop : Nat.Coprime q ℓ.val

attribute [instance] Twist.nz

variable {ℓ : Nat.Primes}

def Twist.dual (w : Twist ℓ) : Twist ℓ :=
  ⟨w.q, w.nz, w.η⁻¹, by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact w.prim, w.cop⟩

inductive Test
  | std
  | sym
  | alt
  deriving DecidableEq

/-- The parameters at infinity are b copies each of iU and -iU.
In a square, same counts the pairs of each equal sign. -/
def Test.same (t : Test) (b : ℕ) : ℕ :=
  match t with
  | .std => b
  | .sym => b * (b+1) / 2
  | .alt => b * (b-1) / 2

def Test.mixed (t : Test) (b : ℕ) : ℕ :=
  match t with
  | .std => 0
  | _ => b*b

def Test.shift (t : Test) (U : ℝ) : ℝ :=
  match t with
  | .std => U
  | _ => 2*U

def Test.degree (t : Test) (b : ℕ) := 2 * t.same b + t.mixed b

/-- Conductor q^N with N real gamma factors and the parity of the twist. -/
def Test.arch (t : Test) (b : ℕ) (U : ℝ) (w : Twist ℓ) (s : ℂ) :=
  ((w.q : ℂ) ^ (s/2)) ^ t.degree b *
    (w.η.gammaFactor (s + t.shift U * I) *
     w.η.gammaFactor (s - t.shift U * I)) ^ t.same b *
    w.η.gammaFactor s ^ t.mixed b

def powerTrace (V : Multiset ℂ) (k : ℕ) : ℂ := (V.map (· ^ k)).sum

/-- The two usual square characters. They take products with and
without repetition, respectively, of the same standard eigenvalues. -/
def Test.trace (t : Test) (V : Multiset ℂ) (k : ℕ) : ℂ :=
  match t with
  | .std => powerTrace V k
  | .sym => (powerTrace V k ^ 2 + powerTrace V (2*k)) / 2
  | .alt => (powerTrace V k ^ 2 - powerTrace V (2*k)) / 2

/-- At each prime the index n starts at zero for the first power.
The factor is trivial at primes dividing q. The prime ℓ is included. -/
def Test.term (t : Test) (V : Nat.Primes → Multiset ℂ) (w : Twist ℓ)
    (s : ℂ) (p : Nat.Primes) (n : ℕ) : ℂ :=
  w.η p.val ^ (n+1) * t.trace (V p) (n+1) / ((n+1 : ℕ) : ℂ) *
    ((p.val : ℂ) ^ (-s)) ^ (n+1)

def Test.clear (t : Test) (w : Twist ℓ) (s : ℂ) : ℂ :=
  if t = .sym ∧ w.q = 1 then s*(1-s) else 1

/-- Entire after the indicated pole clearing. Nonvanishing off the critical line
at 0 and 1 entails that the two poles in the exceptional row are simple.
The horizontal bound gives order at most one and boundedness in vertical strips. -/
def Passes (b : ℕ) (U a : ℝ) (move : Bool) (V : Nat.Primes → Multiset ℂ)
    (F : Test → Twist ℓ → ℂ → ℂ) : Prop :=
  ∀ t w,
    (∀ s : ℂ, 1 < s.re →
      (∀ p, Summable (t.term V w s p)) ∧
      Summable (fun p => ∑' n, ‖t.term V w s p n‖) ∧
      F t w s = t.clear w s * t.arch b U w s *
        exp (∑' p, ∑' n, t.term V w s p n)) ∧
    Differentiable ℂ (F t w) ∧
    (∀ s, F t w s = w.η.rootNumber ^ t.degree b * F t w.dual (1-s)) ∧
    (∃ K : ℝ, ∀ s, ‖F t w s‖ ≤ Real.exp
      (K * (1 + |s.re|) * (1 + Real.log (1 + |s.re|)))) ∧
    (∀ s : ℂ, s.re ≠ 1/2 →
      (F t w s = 0 ↔ move = true ∧ t = .std ∧ w.q = 1 ∧
        (s = 1/2 + a ∨ s = 1/2 - a))) ∧
    (∀ s : ℂ, s.re ≠ 1/2 → F t w s = 0 → deriv (F t w) s ≠ 0)

/-- All finite parameters are simple, self-dual, unitary and of determinant
one. The final equality records the standard trace identity for the
self Rankin–Selberg product. Nonnegativity follows from self-duality
and gives no independent constraint. -/
def Parameters (b : ℕ) (Z : Nat.Primes → Set ℂ) (V : Nat.Primes → Multiset ℂ) : Prop :=
  ∀ p, (V p).card = 2*b ∧ (V p).Nodup ∧
    (∀ u ∈ V p, ‖u‖ = 1 ∧ u ∉ Z p) ∧ (V p).map conj = V p ∧ (V p).prod = 1 ∧
    (∀ k, Test.sym.trace (V p) k + Test.alt.trace (V p) k =
      ((‖powerTrace (V p) k‖ ^ 2 : ℝ) : ℂ))

/-- The rank threshold is absolute, before choosing the excluded prime for
twists. The height threshold is uniform even in the location of the pair and
in the arbitrary countable sets of forbidden eigenvalues at all primes.
The same local parameters in each system must serve every test. -/
def Claim.positiveTwists : Prop :=
  ∀ᶠ b : ℕ in atTop, ∀ ℓ : Nat.Primes, 2 < ℓ.val →
    ∀ᶠ U : ℝ in atTop, ∀ a : ℝ, 0 < a → a ≤ 1/10 →
    ∀ Z : Nat.Primes → Set ℂ, (∀ p, (Z p).Countable) →
    ∀ move : Bool, ∃ (V : Nat.Primes → Multiset ℂ) (F : Test → Twist ℓ → ℂ → ℂ),
      Parameters b Z V ∧ Passes b U a move V F

end TruthMines.Results.PositiveTwists
