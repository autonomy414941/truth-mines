module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.RodTrace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic

/-! # Zero Lipschitz traces from smooth extensions -/
@[expose] public section
noncomputable section
open Complex Set Filter
open scoped Topology NNReal
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

/-- On a finite closed rectangle any C¹ extension vanishing on the rods
gives the zero Lipschitz trace. Only the values on and near that rectangle
are used; no globally bounded derivative is required. -/
theorem hasRodTrace_of_smooth_extension {a b c d : ℝ} {f F:ℂ→ℂ}
    (smooth : ∀z∈equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc c d), ContDiffAt ℝ 1 F z)
    (agree : ∀p∈Ioo a b ×ˢ Ioo c d,F (equivRealProdCLM.symm p)=f (equivRealProdCLM.symm p))
    (edge : ∀p∈Icc a b ×ˢ Icc c d,p.1=a ∨ p.1=b ∨ p.2=c ∨ p.2=d → F (equivRealProdCLM.symm p)=0) :
    HasRodTrace f a b c d := by
  let S:=equivRealProdCLM ⁻¹' (Icc a b ×ˢ Icc c d)
  have cp:IsCompact S:=equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have cv:Convex ℝ S:=((convex_Icc a b).prod (convex_Icc c d)).linear_preimage equivRealProdCLM.toLinearEquiv.toLinearMap
  obtain ⟨K,hK⟩:=cp.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ F) S from fun x hx=>((smooth x hx).continuousAt_fderiv (by decide)).continuousWithinAt)
  let C:ℝ≥0:=⟨max 0 K,le_max_left _ _⟩
  exact ⟨C,F,cv.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x hx=>(smooth x hx).differentiableAt (by decide))
    (fun x hx=>by exact_mod_cast (hK x hx).trans (le_max_right 0 K)),agree,edge⟩

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
