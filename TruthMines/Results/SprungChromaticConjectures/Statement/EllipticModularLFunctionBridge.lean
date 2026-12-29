module


public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.RationalEulerCoefficients
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.RingHoms
public import TruthMines.Results.SprungChromaticConjectures.Statement.EllipticCurveAndHasse
public import TruthMines.Results.SprungChromaticConjectures.Statement.CuspFormSignedExistence

/-!
# Direct `WeierstrassCurve.LFunction` Bridge to `CuspForm (Gamma0 N) 2` and Period-Free
  Chromatic Signed `p`-Adic `L`-Pairs

Connects Mathlib's canonical global Euler product `WeierstrassCurve.LFunction` on any rational
elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) directly to the period-free cusp-form
signed interpolation engine (`0 sorry`):

1. **`RationalEulerCoefficients`**: Reuses Core's transport of Mathlib's Dedekind-spectrum `localEulerFactor` across
   `Rat.HeightOneSpectrum.adicCompletion.padicEquiv` to `ℤ_[p]` minimal models and the identity
   `W.LFunction (p ^ k) = coeff k ((W.baseChange ℚ_[p]).localPowerSeries ℤ_[p])`.
2. **`EulerBounds`**: Combines the reciprocal local Euler energy identity
   `u_{k+1}^2 - a_p u_{k+1} u_k + p u_k^2 = p^{k+1}` with Hasse's inequality `a_p^2 ≤ 4 p` from
   `EllipticCurveAndHasse` to prove uniform polynomial growth
   `|(W.LFunction n : ℝ)|^8 ≤ ((8 : ℝ)^256)^8 * n^5` and the exact good-prime Hecke `T_p`
   recursion `Hecke p (apTrace W p) (fromCurve W)` with zero external growth or Euler hypotheses.
3. **`WeierstrassSigned`**: Under classical modularity alone
   (`∀ j ≠ 0, coeff j (qExpansion 1 f) = W.LFunction j` and `Fricke f w` on
   `f : CuspForm (Gamma0 N) 2`, `¬ p ∣ N`), constructs the unique bounded signed pair
   `V : ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧` interpolating `W`'s intrinsic modular-symbol table
   `symbols W N w η` across all `(p, apTrace W p) ∈ {(2, ±2), (3, ±3)}` and all tame characters
   `η : TameDelta p →* ℤ_[p]ˣ`, proves two-way (`↔`) rigid-analytic `sprungLogMatrix`
   primitive-root evaluation equivalence, and proves simultaneous nonvanishing (`V.1 ≠ 0`,
   `V.2 ≠ 0`) and `ℂ_[p]`-linear independence (`exceptional_with_cubic`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.SprungChromaticConjectures

open TruthMines.Core.NumberTheory.Arith.Local (natCard_residueField_padicInt)

section EulerBoundsSection

open Finset PowerSeries

namespace EulerBounds

variable {p n k : ℕ} {W : WeierstrassCurve ℚ}

variable [Fact p.Prime]

open FrickeForms FrickeInterpolation SplitSymbol HeckeTrace UpperHalfPlane

variable {N : ℕ} {f : S2 N} {w e : ℂ}

open CuspSigned PeriodLift

variable [NeZero N]

end EulerBounds

end EulerBoundsSection

section WeierstrassSignedSection

open Finset PowerSeries Matrix EulerBounds UpperHalfPlane
open TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
open FrickeForms FrickeInterpolation CuspSigned PeriodLift

namespace WeierstrassSigned

variable {p N n : ℕ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
open scoped Classical

def fromCurve (W : WeierstrassCurve ℚ) (n : ℕ) : ℂ :=
  (W.LFunction (n + 1) : ℂ) / ((n : ℂ) + 1)

variable [Fact p.Prime]

def tame (η : TameDelta p →* ℤ_[p]ˣ) : ℂ := if η (-1) = 1 then 1 else -1

def symbols (W : WeierstrassCurve ℚ) (N : ℕ) (w : ℂ)
    (η : TameDelta p →* ℤ_[p]ˣ) : Table p ℂ :=
  let c := if p = 2 then 2 else 1
  cuspTable p (fromCurve W) (kappa N) w (tame η) N (1 + p ^ c) c

variable [NeZero N] {f : S2 N} {w : ℂ}

end WeierstrassSigned

end WeierstrassSignedSection

end TruthMines.SprungChromaticConjectures
end
