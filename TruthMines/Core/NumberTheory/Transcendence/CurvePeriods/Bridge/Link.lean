-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Combine with CurvePeriods/Bridge/Spec and adapt imports for Lean 4.35.0.
module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge.Exchange
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Seed.ShapePrice
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Core.Pump
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Boost.Approx
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Boost.Spec

/-!
## Bridge interface on raw stock

The stock here consists of a single scalar register with one dormant
bundle, not yet restricted and not tensored with other resources.
`BridgeStep` deforms it and requests arithmetic approximations on
the unit circle. For low models of the approximations:

* part of the stock is "cashed in", retaining only a passive resource,
  with a large saving on the price;
* part remains active, realized using the next scalar register and a
  budgeted passive resource.

Everything is stated in base variables. Thus on either side of the
bridge the scalar register must be transformed by its chart.

This is our variant of the Bridge Lemma (§i12, i17–18) adapted to
the dual obstruction approach and our descent organization.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge

open Filter Pace Seed Shape

variable {L : ℕ} {n τ : Type} [Fintype n]

section
variable (p : Pace L) (s : ℕ) (Y : Type) [Fintype Y] (b : Bundle)

abbrev stockShape : Shape := (scalarShape p s).prod (b.shape p Y)

def stock : (stockShape p s Y b).Idx → MvPolynomial (Vars L) ℂ :=
  tmul (scalar p s) (MvPolynomial.C ∘ b.tensor p Y)

def regularCost : ℝ :=
  (b.shape p Y).gather + (L : ℝ) ^ 10

def thinCost : ℝ :=
  (b.shape p Y).gather + (scalarShape p s).gather - R L

variable (e : n ↪ Lane L)

/-- Low model after spending the dormant bundle. Both restrictions are
over the polynomial ring. -/
def LowModel (T : Matrix n n ℂ)
    (X : (stockShape p s Y b).Idx → MvPolynomial (Vars L) ℂ) : Prop :=
  ∃ reg thin, X = reg + thin ∧
    (∃ (S : Shape) (f : S.Idx → ℂ), Passive L f p.light (regularCost p Y b) ∧
      Res (tmul (pump e (fun _ ↦ T) ∘ scalar p (s + 1)) (MvPolynomial.C ∘ f)) reg) ∧
    (∃ (S : Shape) (f : S.Idx → ℂ), Passive L f p.light (thinCost p s Y b) ∧
      Res (MvPolynomial.C ∘ f) thin)

def BridgeStep (views : (qbar →+* ℂ) → τ → Prop)
    (hi : Matrix n n ℂ) (lo : τ → Matrix n n ℂ) : Prop :=
  Boost.Deform views (fun v ↦ LowModel p s Y b e (lo v))
    (lam L ^ 4 * p.N) ((m L : ℝ) ^ 20 * p.N)
    (pump e (fun _ ↦ hi) ∘ stock p s Y b)

end

/-- Bridge steps available throughout the descent. -/
def AdmitsBridge (Y : Type) [Fintype Y] (views : (qbar →+* ℂ) → τ → Prop)
    (hi : Matrix n n ℂ) (lo : τ → Matrix n n ℂ) : Prop :=
  ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ s < depth L,
    ∃ b : Bundle, b.Small p ∧
      ∀ e : n ↪ Lane L, BridgeStep p s Y b e views hi lo

/-- The exchange-to-bridge theorem. -/
def SwapToBridge : Prop :=
  ∀ {n τ Y : Type} [Fintype n] [Fintype Y] [DecidableEq Y]
    {views : (qbar →+* ℂ) → τ → Prop} {hi : Matrix n n ℂ} {lo : τ → Matrix n n ℂ},
    AdmitsSwap Y views hi lo → AdmitsBridge Y views hi lo

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge

end
end

/-!
# Bridge links in the assembly

The key obstruction given raw bridges will be proved by the descent.
To complete the obstruction, it remains to construct exchanges; this is
where the curve-specific inputs will enter.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge

open Arith

def KeyFromBridge : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
    {i : RootI K} {cmp : Comparison K n} {S : Marks K}
    (D : KeyData i cmp S) {H L : ℕ}, 0 < H → 0 < L →
    ∀ {Y : Type} [Fintype Y],
      AdmitsBridge Y D.views (D.High H) (D.Low L) → ¬D.Unbounded

def KeyFromSwap : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
    {i : RootI K} {cmp : Comparison K n} {S : Marks K}
    (D : KeyData i cmp S) {H L : ℕ}, 0 < H → 0 < L →
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y],
      AdmitsSwap Y D.views (D.High H) (D.Low L) → ¬D.Unbounded

theorem KeyFromSwap.assemblyStep (down : KeyFromBridge) (bridge : SwapToBridge) :
    KeyFromSwap := by
  intro K _ _ n _ _ i cmp S D H L hH hL Y _ _ swap
  exact down D hH hL (bridge swap)

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Bridge
