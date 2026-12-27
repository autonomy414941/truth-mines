/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ShellValue
public import TruthMines.Results.TripleProductBasic.Matching
public import TruthMines.Results.TripleProductBasic.Absolute

/-!
# Evaluation and absolute convergence on the full matrix quotient

Regroup the unconditionally convergent chart sums by torus shells.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open Whittaker.Spherical Whittaker.StandardCharacter

variable {χ : Scale v} {A : Weights} {F : Bundle v} {α : Satake}
  {W : Functions v} (h : Lifts χ (basic v A) F) (hw : unramified v χ α W)

private def regroup : Shell × Shell.Pair ≃ Base × ℤ where
  toFun r := (r.1.point r.2,r.1.p)
  invFun t := (⟨t.1.T,t.1.κ,t.2⟩,t.1.a,t.1.b)
  left_inv _ := rfl
  right_inv _ := rfl

namespace Lifts

include h hw

public lemma regularity (P : Parameters) : regular v (kernel v χ F P α W) :=
  ⟨h.integrable hw P,fun _ hL t => ⟨(h.shell hw P hL t).1,(h.shell_norm hw P hL t).1⟩⟩

variable {P : Parameters} (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹)
  {L : Flags v → Groups v} (hL : representatives v L)

include hD hL

public lemma evaluate (hc : P.cone (rootQ v)) :
    HasSum (shellIntegral v id L (kernel v χ F P α W))
      (P.euler (rootQ v) A * ∏ i, W i 1) :=
  (regroup.hasSum_iff.mpr (zeta_sum v A hc hD hw)).prod_fiberwise fun t =>
    (h.shell hw P hL t).2

public lemma absolute_sum (hc : P.integralCone (rootQ v)) :
    Summable (shellIntegral v norm L (kernel v χ F P α W)) :=
  ((regroup.hasSum_iff.mpr (basic_absolute v A hc hD hw).hasSum).prod_fiberwise
    (g := shellIntegral v norm L (kernel v χ F P α W))
    (fun t => (h.shell_norm hw P hL t).2)).summable

end Lifts

end TruthMines.Results.TripleProductBasic
