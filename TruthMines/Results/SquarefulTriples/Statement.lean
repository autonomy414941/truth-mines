module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import TruthMines.Core.NumberTheory.AbcCounting.Triples
public import TruthMines.Core.NumberTheory.Campana.EllipseSieve
public import TruthMines.Core.NumberTheory.Campana.Powerful

/-!
# Statements for a Two-Term Asymptotic for Squareful Triples

Defines the counting function `SquarefulTriples.triples`, the Browning–Van
Valckenborgh predicted leading summand `SquarefulTriples.Form.predicted`, the
secondary coefficient `SquarefulTriples.secondaryConstant`, and the headline
claims:

* `Claim.secondaryConstant_neg`
* `Claim.signed_secondary`
* `Claim.secondary_limit`
* `Claim.eventually_below`
* `Claim.browning_van_valckenborgh`
-/

@[expose] public noncomputable section

open Finset Filter Real Topology ArithmeticFunction
open TruthMines.Core.NumberTheory ABC.Effective TruthMines.Core.NumberTheory.AbcCounting

namespace SquarefulTriples

/-- Coefficients of a diagonal conic `a X² + b Y² = c Z²`. -/
abbrev Form := TruthMines.Core.NumberTheory.Campana.Form

/-- Every prime divisor occurs with multiplicity at least two (`Campana.Full 2`). -/
abbrev Squareful (n : ℕ) : Prop := TruthMines.Core.NumberTheory.Campana.Full 2 n

def Good (t : RawTriple) : Prop :=
  Admissible t ∧ Squareful t.1 ∧ Squareful t.2.1 ∧ Squareful t.2.2

def triples (B : ℝ) : Finset RawTriple := by
  classical
  let s := range (⌊B⌋₊+1)
  exact (s ×ˢ s ×ˢ s).filter fun t => Good t ∧ (t.2.2 : ℝ) ≤ B

def legendre (p : ℕ) (n : ℤ) : ℤ := if h : p.Prime then @legendreSym p ⟨h⟩ n else 0

namespace Form

def Obstruction (f : Form) :=
  (f.a : ZMod 4) = f.b ∧ (f.b : ZMod 4) = -f.c

def rawTwo (f : Form) : ℝ :=
  if 2 ∣ f.a then if (f.b : ZMod 8) = f.c then 2 else 0
  else if 2 ∣ f.b then if (f.a : ZMod 8) = f.c then 2 else 0
  else if 2 ∣ f.c then if (f.a : ZMod 8) = -f.b then 2 else 0
  else 1

def sigmaTwo (f : Form) : ℝ := by
  classical
  exact if (¬2 ∣ f.weight) ∧ f.Obstruction then 0 else f.rawTwo

def oddFactors (m : ℕ) (n : ℤ) : ℝ :=
  ∏ p ∈ m.primeFactors.erase 2, (1+(legendre p n : ℝ)) / (1+1/(p:ℝ))

/-- The summand of equation (13), including the factor 1/π. -/
def predicted (f : Form) : ℝ := by
  classical
  exact if Squarefree f.weight then
    1 / (π * √((f.weight : ℝ)^3)) * f.sigmaTwo *
      oddFactors f.a ((f.b:ℤ)*f.c) * oddFactors f.b ((f.a:ℤ)*f.c) *
      oddFactors f.c (-(f.a:ℤ)*f.b) else 0

end Form

namespace Hyperbola

def area (r z : ℝ) := z^(1-r)/(1-r)

def upper (r : ℝ) (n : ℕ) := (∑ i ∈ Icc 1 n, (i:ℝ)^(-r)) - area r n

def term (r : ℝ) := sInf (upper r '' Set.Ioi 0)

def factor (s : ℝ) (d : ℕ) := (moebius d : ℝ) / (d:ℝ)^s

def multiplier (s : ℝ) := ∑' d, factor s d

def leading := term (3/2) * multiplier 3

def second := term (2/3) * multiplier 2

def decay (r : ℝ) (p : ℕ) := 1/(p:ℝ)^r

def localMass (r : ℝ) (p : ℕ) :=
  (decay (2*r) p + decay (3*r) p) / (1 + decay (3*r) p)

def weight (a : ℕ → ℝ) (d : ℕ) := ∏ p ∈ d.primeFactors, a p

def firstCoeff (d : ℕ) := leading * weight (localMass (1/2)) d

def nextCoeff (d : ℕ) := second * weight (localMass (1/3)) d

def parity (e : Bool) (r : ℝ) :=
  if e then (2:ℝ)^r * localMass r 2 else 1 - localMass r 2

def lead (e : Bool) (d : ℕ) := firstCoeff d * parity e (1/2)

def nextTerm (e : Bool) (d : ℕ) := nextCoeff d * parity e (1/3)

def kernel (p : ℕ) (r : ℝ) := ∫ u in (0:ℝ)..1, (1-u^p)^r

def secondary (a b c d : ℝ) := c*b*kernel 2 (1/3) + d*a*kernel 3 (1/2)

def oddMu (d : ℕ) := if 2 ∣ d then (0:ℝ) else (moebius d:ℝ)

def secondaryAt (e : Bool) (d : ℕ) :=
  oddMu d * secondary (lead e d) (nextTerm e d) (lead false d) (nextTerm false d)

def correction (e : Bool) := ∑' d, secondaryAt e d

end Hyperbola

def secondaryConstant :=
  (2:ℝ)^((5:ℝ)/6)*Hyperbola.correction false + 2*Hyperbola.correction true

end SquarefulTriples

namespace TruthMines.Results.SquarefulTriples

open _root_.SquarefulTriples

def Claim.secondaryConstant_neg : Prop := secondaryConstant < 0

def Claim.signed_secondary : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
    |(#(triples B):ℝ) - (∑' f : Form, f.predicted) * √B -
      secondaryConstant * B^((5:ℝ)/12)| ≤ C * B^((7:ℝ)/20)

def Claim.secondary_limit : Prop :=
  Tendsto (fun B : ℝ =>
    ((#(triples B):ℝ) - (∑' f : Form, f.predicted) * √B)/B^((5:ℝ)/12))
    atTop (𝓝 secondaryConstant)

def Claim.eventually_below : Prop :=
  ∀ᶠ B : ℝ in atTop, (#(triples B):ℝ) < (∑' f : Form, f.predicted) * √B

def Claim.browning_van_valckenborgh : Prop :=
  0 < (∑' f : Form, f.predicted) ∧
  Tendsto (fun B : ℝ => (#(triples B) : ℝ) / √B) atTop (𝓝 (∑' f : Form, f.predicted)) ∧
  ∀ δ : ℝ, 0 < δ → δ < 1/288 → ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
    |(#(triples B) : ℝ) - (∑' f : Form, f.predicted) * √B| ≤ K * B^(1/2-δ)

end TruthMines.Results.SquarefulTriples
