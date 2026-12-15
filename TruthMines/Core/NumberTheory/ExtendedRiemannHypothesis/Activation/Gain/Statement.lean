-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Include the definitions from Gain.Thermal.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Window
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.VTag
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Law
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Dirichlet

/-!
# The activation bound

This interface plays the role of r:activation, r:consequence and r:budgetB in
the proof of ERH's main theorem.

We bound the cost of adding a family `T` of new sensors. The hypothesis is a
local availability of gains at finite places (weighted by place weights and
the local lowering unit without the thermal factor). The willing places needn't
be the same across a sensor's positive window. Instead of stating an intermediary
derivative bound at every differentiability point as in r:activation, we assume
a robust gain condition and perform both the bend and differentiation internally.
Unlike the general form of r:budgetB we only need to compare to the zero profile.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open NumberField TruthMines.Core.NumberTheory.Transcendence Tensor Arith Primes

/-- Available gain at each horizontal coordinate in the window of a sensor.

The virtual tag required for any willing place must work on a small horizontal
neighborhood and with some slack. Both the radius and slack are positive and
uniform for the sensor. -/
def Gains {K L : Type} [Field K] [NumberField K]
    (S : Sensors (𝓞 K) L) (V : View Plane L) (z : L → 𝓞 K) (t : Tent)
    (d u goal : ℝ) : Prop :=
  ∃ ρ, 0 < ρ ∧ ∃ δ, 0 < δ ∧
    ∀ s ∈ Set.Icc d u,
    ∃ (D : Finset (FinPlace K)) (n : FinPlace K → ℕ),
      goal ≤ (∑ v ∈ D, v.place.weight * (n v * dLog v.resPrime)) ∧
      ∀ v ∈ D, n v ≤ v.resPrime.val ∧
        ((S.map v.toWhole).bose V).VTag v.resPrime.val (n v) (v.toWhole ∘ z)
          (fun g => ∀ P : Plane, P 0 ∈ Set.Icc d u → |Real.log (P 0) - Real.log s| ≤ ρ →
            t.W (P 0) + δ ≤ g P)

/-- Activation bound from uniform surplus over an archimedean height bound `h`. -/
class Law : Prop where
  activation {K A L : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
      [Finite L] [Nonempty L] {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
      {V : View Plane L} {S T : Sensors (𝓞 K) L} {U h r peak : ℝ} {d u : T.I → ℝ}
      (old : S.Charged V (H.global i) U)
      (hU : 0 ≤ U) (hh : 0 ≤ h) (hr : 0 < r) (hp : 0 < peak)
      (hw : ∀ j l, WidthLE (T.z j l) h)
      (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
      (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) (h + r)) :
    (r / 2) * ((S ++ T).bar V (H.global i) - S.bar V (H.global i)) ≤
      peak * (U + 4 * Real.exp (-(r / 2)) * ∑ j, 1 / d j)

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

/-!
# Thermal-vs-cold step: interface in the proof of activation

We isolate this statement to keep the differentiation argument independent
of the virtual-path and local comparison machinery.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open NumberField TruthMines.Core.NumberTheory.Transcendence Tensor Arith Primes Filter

/-- A cover of the strict loss by virtual tags.

The choices are a finite family, each promising a tag profile satisfying a
requirement. At each point of strict loss there must be a choice whose profile
will cover the plus profile with a positive margin, and whose tag pays for the
loss at the `c` in question. -/
def Covered {K L : Type} [Field K] [NumberField K] (S : Sensors (𝓞 K) L)
    (V : View Plane L) (v : FinPlace K) (c : ℝ)
    (z : L → 𝓞 K) (plus minus : Tent) : Prop :=
  ∃ α : Type, Finite α ∧
    ∃ (n : α → ℕ) (req : α → PL → Prop) (δ : ℝ), 0 < δ ∧
      (∀ a, n a ≤ v.resPrime.val ∧
        ((S.map v.toWhole).bose V).VTag v.resPrime.val (n a) (v.toWhole ∘ z) (req a)) ∧
      ∀ P : Plane, max 0 (minus.W (P 0)) < plus.W (P 0) → ∃ a,
        plus.W (P 0) ≤ max 0 (minus.W (P 0)) + c * (n a * dLog v.resPrime) ∧
        ∀ g, req a g → plus.W (P 0) + δ ≤ g P

/-- If changes in all new sensors can be funded, compare thermal cost of the
originals to cold cost of the modified family, including previous sensors `S`. -/
def Thermal : Prop :=
  ∀ {K A L : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
    [Finite L] [Nonempty L] (H : ColdPrice A) (i : K →+* A) (V : View Plane L)
    (S T : Sensors (𝓞 K) L) (minus : T.I → Tent) (v : FinPlace K) {c : ℝ} (_ : 0 < c),
    (∀ j, Covered S V v c (T.z j) (T.tent j) (minus j)) →
    ∀ ε > 0, ∀ᶠ t in barFilter, ∀ (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
      (S ++ T).price V (p.pricing ht) t ≤
        (S ++ { T with tent := minus }).bar V (H.global i) + ε

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
