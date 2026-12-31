module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Data.Set.Function
import Mathlib.Tactic

/-! # The genuine inverse of a smooth coordinate on open sets -/

@[expose] public noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

theorem smooth_inverse_on_open_real {f:ℝ→ℝ}{s t:Set ℝ}
    (hs:IsOpen s)(ht:IsOpen t)(hf:ContDiff ℝ ∞ f)(bij:BijOn f s t)
    (nz:∀x∈s,deriv f x≠0):
    ContDiffOn ℝ ∞ (Function.invFunOn f s) t:=by
  intro y hy
  let g:=Function.invFunOn f s
  let x:=g y
  have hx:x∈s:=bij.surjOn.mapsTo_invFunOn hy
  have fx:f x=y:=bij.surjOn.rightInvOn_invFunOn hy
  have d:HasDerivAt f (deriv f x) x:=(hf.differentiable (by simp) x).hasDerivAt
  have cd:ContDiffAt ℝ ∞ f x:=hf.contDiffAt
  have fd:=d.hasFDerivAt_equiv (nz x hx)
  let l:=cd.localInverse fd (by simp)
  have lx:l (f x)=x:=cd.localInverse_apply_image fd (by simp)
  have lc:ContDiffAt ℝ ∞ l (f x):=cd.to_localInverse fd (by simp)
  have er:∀ᶠ z in 𝓝 (f x), f (l z)=z:=
    (cd.hasStrictFDerivAt' fd (by simp)).eventually_right_inverse
  rw [fx] at lx lc er
  have lm:∀ᶠ z in 𝓝 y,l z∈s:=by
    have e:Tendsto l (𝓝 y) (𝓝 (l y)):=lc.continuousAt
    rw [lx] at e
    exact e (hs.mem_nhds hx)
  have eq:l=ᶠ[𝓝 y] g:=by
    filter_upwards [lm,ht.mem_nhds hy,er] with z hz hz' e
    exact bij.injOn hz (bij.surjOn.mapsTo_invFunOn hz') (e.trans (bij.surjOn.rightInvOn_invFunOn hz').symm)
  exact (lc.congr_of_eventuallyEq eq.symm).contDiffWithinAt

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
