-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Include Switch.DominationCriterion and Switch.Interpolation.
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TruthMines.Core.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Alternating.Basic
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.ProjectiveLineSpecialization

/-! A grammar for generated chart expressions (Main lines 3262ff).

We work in an ambient field, on a tuple of elements algebraically independent over
the rationals. Regard the tuple as generic affine coordinates. Instead of formal syntax
for composites of maps on the affine space, we can track the allowed transformations
of tuples within the field itself.

The quantity tracked by `Generated` stands for the logarithmic Jacobian. We generate it by
recipes implementing the chain rule. There is no need in the switches argument itself
to identify it as a Jacobian of some actual map: we can just prove the desired estimate
on the generated expressions, then show that actual Jacobians of interest admit
valuation-wise domination by these. -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch

open Polynomial Function

def extend {I K : Type} (x : I → K) (t : K) : Option I → K :=
  fun z => z.elim t x

variable {I K : Type} [Field K] [CharZero K] [DecidableEq I]

/-- Polynomial functions in the other variables. -/
def others (x : I → K) (i : I) : Subalgebra ℚ K :=
  Algebra.adjoin ℚ (x '' {k | k ≠ i})

/-- Transformation of a tuple tracking output tuple, ordinary determinant
factor and complexity level. At level one we restrict homotheties to reflections,
coordinate changes to one or two variables. -/
inductive Move (x : I → K) : (I → K) → K → ℕ → Prop
 | reflect (i : I) (a : ℚ) : Move x (update x i ((2 : K) * a - x i)) (-1) 1
 | invert (i : I) : Move x (update x i (x i)⁻¹) (-1 / x i ^ 2) 1
 | pair (i j : I) (h : i ≠ j) :
    Move x (update (update x i (x i)⁻¹) j (x j / x i)) (-1 / x i ^ 3) 1
 | monic (i : I) (p : K[X]) (hm : p.Monic) (hd : 2 ≤ p.natDegree)
      (hc : ∀ n, p.coeff n ∈ others x i) :
    Move x (update x i (p.eval (x i))) ((derivative p).eval (x i)) p.natDegree

variable [Fintype I]

/-- Our separated expressions use just translations. -/
def Separated (x : I → K) (j : K) : Prop :=
  ∃ c : I → ℚ, j = ∏ i, (x i - c i)⁻¹

/-- A generated expression of specified costs. Each occurrence of a transformation
contributes its level to the multiset. -/
inductive Generated : (I → K) → K → Multiset ℕ → Prop
 | sep {x : I → K} {j : K} (h : Separated x j) : Generated x j 0
 | step {x y : I → K} {d j : K} {n : ℕ} {l : Multiset ℕ}
     (move : Move x y d n) (tail : Generated y j l) : Generated x (d * j) (n ::ₘ l)

end TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch

end
end

/-!
# Valuative domination lemma (statement)

Cf. Main lines 3763–3848 on dominating rational charts by generated ones.
Here we need a statement one valuation at a time, also with a strictness
clause. Our proof will eliminate one variable at a time as in Main (including
the general rational linear change of variables), but using the dlog isometry
instead of splitting the monic polynomials and using partial fractions.

Informal reading: work in a field `K` of characteristic zero with a tuple
`x` algebraically independent over ℚ and a volume functional `ℓ` on
differentials, normalized so `dx` has volume one. Given a valuation
(trivial on ℚ) and a finite set `S` of tests in ℚ(`x`), there is a generated
expression `j` dominating all logarithmic Jacobians (`ℓ` applied to the
tuple of logarithmic differentials) of tuples `f` of elements of `S`.
The comparison is by the multiplicative valuation. And it is strict if
every entry of `f` is a unit but some nonzero test is not.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch

open KaehlerDifferential TruthMines.Core.NumberTheory.Vojta.Geometry

def ValuativeDominationCriterion : Prop :=
  ∀ {K I : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
    (O : ValuationSubring K) (_ : ∀ q, algebraMap ℚ K q ∈ O)
    (x : I → K) (ℓ : Ω[K⁄ℚ] [⋀^I]→ₗ[K] K) (_ : ℓ (D ℚ K ∘ x) = 1)
    (S : Finset K) (_ : ∀ t ∈ S, t ∈ IntermediateField.adjoin ℚ (Set.range x)),
    ∃ (j : K) (l : Multiset ℕ), Generated x j l ∧
      ∀ f : I → K, (∀ i, f i ∈ S) →
        O.valuation (ℓ (dlog ℚ ∘ f)) ≤ O.valuation j ∧
        ((∀ i, O.valuation (f i) = 1) → (∃ t ∈ S, t ≠ 0 ∧ O.valuation t ≠ 1) →
          O.valuation (ℓ (dlog ℚ ∘ f)) < O.valuation j)

end TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch

end

/-! The interpolation-family condition for a single move, to be used
for switching as in Main lines 3370–3483.

For each of the two choices `a`, we ask for a tuple and a scalar depending
on `t`. They stand for $y=g_t(x)$ and $\Delta$. They have the prescribed
specializations at 0, 1 and infinity. At "new places", an extra generated
chart needs to overpay the pulling-back cost. For this condition we may work
purely valuatively; it suffices to produce a chart with a valuation-strict
inequality for one valuation at a time (see analytic transfer).
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch

open Filter

variable {I K : Type} [Field K] [CharZero K]

/-- Condition covering new places. `y` is the full target tuple (including the
parameter). A valuation merits attention when some entry acquires a pole,
or $\Delta$ is not a unit. `t` is assumed integral along with `x`. -/
def Pays (x : I → K) (t : K) (y : Option I → K) (Δ : K) (helpers : Set K) : Prop :=
  ∀ O : ValuationSubring K, (∀ q, algebraMap ℚ K q ∈ O) →
  (∀ i, x i ∈ O) → t ∈ O →
  (O.valuation Δ ≠ 1 ∨ ∃ i, y i ∉ O) →
  ∃ j ∈ helpers, 1 < O.valuation (Δ * j)

/-- Requested specializations. -/
def Endpoints (a : Bool) (f : K → K) (x y : K) : Prop :=
  Specializes (some 0) f x ∧ Specializes (some 1) f y ∧
    Specializes none f (if a then y else x)

variable [DecidableEq I] [Fintype I]

/-- All expressions generated strictly below the current level. -/
def helpers (n : ℕ) (y : I → K) : Set K :=
  {j | ∃ l, Generated y j l ∧ ∀ m ∈ l, m < n}

/-- Interpolating families for a move of level `n`, from tuple `x` to tuple
`z` with factor `d`. Generic here means cocountable. When checking payment
we allow the target tuple including the parameter to be assumed algebraically
independent; this is possible thanks to the specialization at zero. -/
def Interpolation (x z : I → K) (d : K) (n : ℕ) : Prop :=
  ∀ a : Bool, ∃ (y : K → I → K) (Δ : K → K),
    (∀ i, Endpoints a (fun t => y t i) (x i) (z i)) ∧
    Endpoints a Δ 1 d ∧
    ∀ᶠ t in cocountable, AlgebraicIndependent ℚ (extend x t) →
      AlgebraicIndependent ℚ (extend (y t) t) → Δ t ≠ 0 →
      Pays x t (extend (y t) t) (Δ t) (helpers n (extend (y t) t))

end TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch
