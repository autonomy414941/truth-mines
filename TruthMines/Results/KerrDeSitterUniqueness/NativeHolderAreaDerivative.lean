/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderBorderRows
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAngularHelpers
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # The horizon area differential on actual even Holder profiles -/

@[expose] public noncomputable section
open scoped NNReal ContDiff Topology Interval
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Schauder
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {n:ℕ}{α:ℝ≥0}
local notation "H" => EvenPeriodic2 n α

/-- The actual area derivative is the weighted integral of the sum of
the two profile rates. -/
theorem holderHorizonArea_hasDerivAt (ha:α≤1)(x:ℝ)(a b:ℝ→H)
    (da db:H){t:ℝ}(hA:HasDerivAt a da t)(hB:HasDerivAt b db t):
    HasDerivAt (fun τ=>holderHorizonArea ha x (a τ) (b τ))
      (2*Real.pi*∫y in (0:ℝ)..Real.pi,
        Real.sin y*Real.exp (a t (x,y)+b t (x,y))*(da (x,y)+db (x,y))) t:=by
  let v:H:=a t+b t
  let E:H→H:=evenExp ha
  let L:H→L[ℝ]H:=evenMulCLM ha (E v)
  let W:H→L[ℝ]ℝ:=weightedMeridianCLM x
  have heq:fderiv ℝ E v=L:=evenExp_derivative ha v
  have hExp:HasFDerivAt E (fderiv ℝ E v) v:=
    ((evenExp_smooth ha).differentiable (by simp) v).hasFDerivAt
  rw [heq] at hExp
  have hAB:HasDerivAt (fun τ=>a τ+b τ) (da+db) t:=hA.add hB
  have hS:HasDerivAt (fun τ=>E (a τ+b τ)) (L (da+db)) t:=
    hExp.comp_hasDerivAt t hAB
  have hI:HasDerivAt (fun τ=>W (E (a τ+b τ))) (W (L (da+db))) t:=
    W.hasFDerivAt.comp_hasDerivAt t hS
  have hC:HasDerivAt (fun τ=>2*Real.pi*W (E (a τ+b τ)))
      (2*Real.pi*W (L (da+db))) t:=hI.const_mul (2*Real.pi)
  have e:W (L (da+db))=
      ∫y in (0:ℝ)..Real.pi,
        Real.sin y*Real.exp (a t (x,y)+b t (x,y))*(da (x,y)+db (x,y)):=by
    change weightedMeridianCLM x (L (da+db))=_
    rw [weightedMeridianCLM_apply]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [L,E,evenMulCLM_apply,evenExp_apply,v,EvenPeriodic2.add_apply]
    ring
  rw [e] at hC
  exact hC

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
