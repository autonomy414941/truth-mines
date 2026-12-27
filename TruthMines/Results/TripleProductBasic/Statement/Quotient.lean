/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Bundle

/-!
# The integral on the unipotent quotient

In the second integral in (5.2.5) keep all three GL₃ factors.
Integrate over the quotient by the top radical in stages, first
along the remaining root y and then along the genuine full
unipotent quotient with its Core Weil measure. Use the torus and
last-coordinate variables of (6.2.2)–(6.2.4), before Fourier
inversion. The inverse central character is the rank-one input.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

abbrev Flags := B → LeftUnipotentQuotient 3 v

def flagHaar : Measure (Flags v) :=
  Measure.pi fun _ => leftUnipotentQuotientMeasure 3 v

/-- No regularity of the choice of representatives is required. -/
def representatives (L : Flags v → Groups v) : Prop :=
  ∀ b i, leftUnipotentProjection v (L b i) = b i

structure Shell where
  T : Orders
  κ : Orders
  p : ℤ

def twistUnits (T κ : ℕ) (p : ℤ) (z w : Angular v) : B → (LocalField v)ˣ :=
  ![v.uniformizer ^ (T : ℤ), 1, (v.uniformizer ^ p * z.val *
    (v.uniformizer ^ (κ : ℤ) * w.val))⁻¹]

def twist (T κ : ℕ) (p : ℤ) (z w : Angular v) : FinitePlaceGL 3 v :=
  Gn.diag (twistUnits v T κ p z w)

def translateRows (y : Triple v) (g : Groups v) : Groups v :=
  fun i => shear v (y i) * g i

abbrev Variables := Angular v × Domain v

def localMeasures : Measure (Variables v) := (angles v).prod (volume v)

def kernel (χ : Scale v) (F : Bundle v) (P : Parameters) (α : Satake)
    (W : Functions v) (t : Shell) (g : Groups v) (a : Variables v) : ℂ :=
  let z := a.1
  let w := a.2.1
  let d := a.2.2.2
  let h := translateRows v a.2.2.1 g
  P.X ^ t.p *
    (∏ i, P.Y i ^ t.κ i * P.Z (rootQ v) i ^ t.T i *
      (q v ^ ((t.T i : ℤ) + t.p + t.κ i) * centralMonomial (α i) (-(t.T i : ℤ)) *
        W i (twist v (t.T i) (t.κ i) t.p z (w i) * h i))) *
    (F t.T t.κ w d h * phase v χ (entry v t.p z * d))

abbrev Test := Shell → Groups v → Variables v → ℂ

def shellIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℂ → E) (L : Flags v → Groups v) (H : Test v) (t : Shell) : E :=
  ∫ b, ∫ a, φ (H t (L b) a) ∂localMeasures v ∂flagHaar v

/-- Convergence on each shell includes inner integrability for every
representative and integrability of both outer integrals. -/
def regular (H : Test v) : Prop :=
  (∀ t g, Integrable (H t g) (localMeasures v)) ∧
    ∀ L, representatives v L → ∀ t,
      Integrable (fun b => ∫ a, H t (L b) a ∂localMeasures v) (flagHaar v) ∧
      Integrable (fun b => ∫ a, ‖H t (L b) a‖ ∂localMeasures v) (flagHaar v)

/-- Both functions being integrated on the quotient are intrinsic. -/
def descends (H : Test v) : Prop :=
  ∀ L L', representatives v L → representatives v L' → ∀ t b,
    (∫ a, H t (L b) a ∂localMeasures v) = (∫ a, H t (L' b) a ∂localMeasures v) ∧
    (∫ a, ‖H t (L b) a‖ ∂localMeasures v) = (∫ a, ‖H t (L' b) a‖ ∂localMeasures v)

end TruthMines.Results.TripleProductBasic
