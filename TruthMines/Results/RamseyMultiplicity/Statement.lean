module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Statements for Ramsey Multiplicity of Cliques

Declares the Ramsey multiplicity constant `multiplicity`, binary quadratic sign constructions
(`Quadratic`, `quadraticRatio`, `quadraticFactors`, `blowupLimits`), punctured neighbourhood
constructions (`puncturedRed`, `neighbourhoodRatio`, `combinedRatio`), exact recursions
(`red`, `blue`, `optimum`, `quadraticLimit`), and all 17 headline claims (`Claim.*`).
-/

@[expose] public section

open Finset Filter Topology

namespace TruthMines.Results.RamseyMultiplicity

variable {V : Type} [AddCommGroup V] {N : ℕ}

structure Quadratic (V : Type) [AddCommGroup V] where
  q : V → ℚ
  b : V → V → ℚ
  double : ∀ x : V, x + x = 0
  sign : ∀ x, q x = 1 ∨ q x = -1
  polar : ∀ x y, q (x+y) = q x * q y * b x y
  symm : ∀ x y, b x y = b y x
  add : ∀ x y z, b x (y+z) = b x y * b x z
  alt : ∀ x, b x x = 1
  bsign : ∀ x y, b x y = 1 ∨ b x y = -1

/-- Only the colours of unordered pairs of distinct vertices matter. -/
def Monochromatic (E : Fin N → Fin N → Bool) (s : Finset (Fin N)) : Prop :=
  ∃ b : Bool, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → E i j = b

/-- Count each monochromatic vertex set exactly once. -/
noncomputable def monoCount (E : Fin N → Fin N → Bool) (t : ℕ) : ℕ := by
  classical
  exact ((univ.powersetCard t).filter (Monochromatic E)).card

def colour (Q : Quadratic V) (f : Fin N → V) (i j : Fin N) : Bool :=
  decide (Q.q (f i + f j) = 1)

abbrev Colouring (N : ℕ) :=
  {E : Fin N → Fin N → Bool // ∀ i j, E i j = E j i}

noncomputable def minimum (t N : ℕ) : ℕ := ⨅ E : Colouring N, monoCount E.val t

noncomputable def minDensity (t N : ℕ) : ℝ := (minimum t N : ℝ) / N.choose t

noncomputable def multiplicity (t : ℕ) : ℝ := ⨆ N, minDensity t N

def red : ℕ → ℚ → ℚ
  | 0, _ => 1
  | n+1, g => 2^(n+1)*g*g * red n g + (1+g-2*g*g) * red n (2*g)

def pairs (h g : ℚ) : ℚ := (1+h*g)*(1+(h-1)*g) - (1+h)*g*g

def blue : ℕ → ℚ → ℚ → ℚ
  | 0, _, _ => 1
  | 1, h, g => 1+h*g
  | n+2, h, g => pairs h g * blue n (-h) (2*h*g)

/-- Here u is the mass of zero in the ambient law, before marking. -/
def puncturedRed : ℕ → ℚ → ℚ → ℚ
  | 0, _, _ => 1
  | n+1, g, u =>
      2^(n+1)*(g*g-u) * puncturedRed n g u +
      (1+g-2*g*g) * puncturedRed n (2*g) (2*u)

def d (n : ℕ) : ℚ := (1/2:ℚ)^n

/-- Expected monochromatic density divided by the random benchmark for t = n+1. -/
def ratio (n : ℕ) : ℚ := (red n (-d n) + blue n (-1) (-d n)) / 2

/-- Twice the density relative to the random benchmark in the elliptic case. -/
def ellipticSum (n m : ℕ) := red n (-d m) + blue n (-1) (-d m)

/-- The exponent giving the minimum at order n + 1. -/
def bestExponent (n : ℕ) := if n ≤ 6 then 5 else n

def uniform (V : Type) [Fintype V] (_ : V) : ℚ := (Fintype.card V : ℚ)⁻¹

/-- Twice the proportion of nonzero singular vectors. -/
def neighbourhoodMass (k : ℕ) : ℚ := 1 - d k - 2 * (d k * d k)

/-- Ratio to the independent fair-colouring benchmark on t vertices. -/
def neighbourhoodRatio (t k : ℕ) : ℚ :=
  (puncturedRed t (-d k) (d k * d k) + blue t 1 (-d k)) / (2 * neighbourhoodMass k ^ t)

/-- Use whichever of the two label distributions has the smaller count. -/
def combinedRatio (t : ℕ) : ℚ := min (ratio (t-1)) (neighbourhoodRatio t t)

section QuadraticDefs
variable [Fintype V]
/-- Mean quadratic sign under uniform sampling. -/
def bias (Q : Quadratic V) := ∑ x, uniform V x * Q.q x

/-- Probability that all edges on t vertices have the same colour, divided by
the random benchmark. All label assignments, including collisions, count. -/
noncomputable def quadraticRatio (Q : Quadratic V) (t : ℕ) : ℚ :=
  (∑ f : Fin t → V, (2:ℚ)^(t.choose 2) * monoCount (colour Q f) t) /
    (2 * Fintype.card (Fin t → V))

/-- Indexed by the number n of vertices left after rooting a clique. -/
def optimum (n : ℕ) := ellipticSum n (bestExponent n) / 2

/-- All factors attainable in the uniform binary quadratic family at order t. -/
def quadraticFactors (t : ℕ) : Set ℚ :=
  {r | ∃ (W : Type) (_ : AddCommGroup W) (_ : Fintype W) (Q : Quadratic W),
    quadraticRatio Q t = r}

noncomputable def tupleScore {t : ℕ} (Q : Quadratic V) (f : Fin t → V) : ℝ :=
  (2:ℝ)^(t.choose 2) * monoCount (colour Q f) t / 2

/-- A finite balanced blow-up. Each ordered tuple consists of distinct
vertices, which can still have equal first coordinates. -/
noncomputable def blowupRatio (Q : Quadratic V) (t m : ℕ) : ℝ := by
  classical
  exact (∑ z : Fin t → V × Fin m with Function.Injective z, tupleScore Q (Prod.fst ∘ z)) /
    (Fintype.card V * m).descFactorial t

/-- Limits at a fixed clique size, allowing different quadratic spaces
at every stage. Only the total number of vertices must go to infinity. -/
def blowupLimits (t : ℕ) : Set ℝ :=
  {r | ∃ (W : ℕ → Type) (_ : ∀ i, AddCommGroup (W i)) (_ : ∀ i, Fintype (W i))
    (Q : ∀ i, Quadratic (W i)) (m : ℕ → ℕ),
      Tendsto (fun i => Fintype.card (W i) * m i) atTop atTop ∧
      Tendsto (fun i => blowupRatio (Q i) t (m i)) atTop (𝓝 r)}

end QuadraticDefs
def redEnvelope (n : ℕ) := red n (-d n) + d n

noncomputable def redLimit : ℝ := ⨅ n, (redEnvelope n : ℝ)

noncomputable def quadraticLimit : ℝ := (redLimit + 1)/2

/-! ## Claims -/

/-- The minimum monochromatic `t`-set density converges to `multiplicity t` as `N → ∞`. -/
def Claim.tendsto_minDensity : Prop :=
  ∀ t : ℕ, Tendsto (minDensity t) atTop (𝓝 (multiplicity t))

/-- Uniform full-space two-colour Ramsey multiplicity bound for `t ≥ 6`. -/
def Claim.multiplicity_uniform : Prop :=
  ∀ t : ℕ, 6 ≤ t → multiplicity t < 776365 / 1000000 * (2 / 2^(t.choose 2))

/-- Sharper uniform bound for all cliques of size `t ≥ 64`. -/
def Claim.multiplicity_large : Prop :=
  ∀ t : ℕ, 64 ≤ t → multiplicity t < 760438372 / 1000000000 * (2 / 2^(t.choose 2))

/-- Uniform punctured-neighbourhood upper bound `c_t < 0.76962364 p_t` for all `t ≥ 6`. -/
def Claim.multiplicity_uniform_neighbourhood : Prop :=
  ∀ t : ℕ, 6 ≤ t → multiplicity t < 76962364 / 100000000 * (2 / 2^(t.choose 2))

/-- Exact peak value of the combined construction at `t = 12`. -/
def Claim.combined_peak : Prop :=
  combinedRatio 12 = neighbourhoodRatio 12 12 ∧
  769 / 1000 < combinedRatio 12 ∧ combinedRatio 12 < 76962364 / 100000000

/-- The worst combined ratio for `t ≥ 6` is attained uniquely at `t = 12`. -/
def Claim.combined_lt_peak : Prop :=
  ∀ t : ℕ, 6 ≤ t → t ≠ 12 → combinedRatio t < combinedRatio 12

/-- Quantitative saving of the punctured neighbourhood construction for `t ≥ 10`, `t % 8 ∈ {2,3,4}`. -/
def Claim.neighbourhood_gain : Prop :=
  ∀ t : ℕ, 10 ≤ t → (2 ≤ t%8 ∧ t%8 ≤ 4) →
    neighbourhoodRatio t t + d (t/2)/3 < ratio (t-1)

/-- Exact minimum factor over all uniform binary quadratic labellings at order `n + 1` (`n ≥ 3`). -/
def Claim.quadratic_minimum : Prop :=
  ∀ n : ℕ, 3 ≤ n → IsLeast (quadraticFactors (n+1)) (optimum n)

/-- Equality holds in the uniform quadratic minimum iff the mean sign equals `-2^(-bestExponent n)`. -/
def Claim.quadratic_equality_iff : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Fintype W] (Q : Quadratic W) (n : ℕ), 3 ≤ n →
    (quadraticRatio Q (n+1) = optimum n ↔ bias Q = -d (bestExponent n))

/-- The worst whole-space quadratic optimum for `t ≥ 6` occurs at `t = 12` (`n = 11`). -/
def Claim.quadratic_uniform_optimum : Prop :=
  IsGreatest (optimum '' {n | 5 ≤ n}) (ratio 11)

/-- Exact minimum factor over all limits of balanced quadratic blow-ups at order `n + 1` (`n ≥ 3`). -/
def Claim.blowup_minimum : Prop :=
  ∀ n : ℕ, 3 ≤ n → IsLeast (blowupLimits (n+1)) (optimum n : ℝ)

/-- Convergence of the whole-space quadratic optima to `quadraticLimit`. -/
def Claim.optimum_tendsto : Prop :=
  Tendsto (fun n => (optimum n : ℝ)) atTop (𝓝 quadraticLimit)

/-- Certified twelve-digit enclosure of `quadraticLimit`. -/
def Claim.quadraticLimit_bounds : Prop :=
  760438370746/1000000000000 < quadraticLimit ∧
  quadraticLimit < 760438370747/1000000000000

/-- Rigidity for `t ≥ 64`: any uniform quadratic factor `≤ 0.823589` already equals `optimum n`. -/
def Claim.quadratic_isolation : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Fintype W] (Q : Quadratic W) (n : ℕ), 63 ≤ n →
    (quadraticRatio Q (n+1) ≤ 823589/1000000 ↔ quadraticRatio Q (n+1) = optimum n)

/-- Least label alphabet size achieving factor `≤ 0.823589` at order `n + 1` (`n ≥ 63`) is `4^n`. -/
def Claim.least_alphabet : Prop :=
  ∀ n : ℕ, 63 ≤ n →
    IsLeast {k | ∃ (W : Type) (_ : AddCommGroup W) (_ : Fintype W) (Q : Quadratic W),
      Fintype.card W = k ∧ quadraticRatio Q (n+1) ≤ 823589/1000000} (4^n)

/-- Exact characterization of clique sizes `t ≥ 4` where the punctured neighbourhood beats the
whole-space quadratic optimum. -/
def Claim.neighbourhood_improves_iff : Prop :=
  ∀ t : ℕ, 4 ≤ t → (neighbourhoodRatio t t < optimum (t-1) ↔ 10 ≤ t ∧ 2 ≤ t%8 ∧ t%8 ≤ 4)

/-- Strict separation of `multiplicity t` below every balanced quadratic blow-up limit for
`t ≥ 10`, `t % 8 ∈ {2,3,4}`. -/
def Claim.multiplicity_below_blowups : Prop :=
  ∀ t : ℕ, 10 ≤ t → (2 ≤ t%8 ∧ t%8 ≤ 4) →
    ∀ {r : ℝ}, r ∈ blowupLimits t →
      multiplicity t < (r - (d (t/2) : ℝ)/3) * (2 / 2^(t.choose 2))

end TruthMines.Results.RamseyMultiplicity
