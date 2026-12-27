module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NullConstraintSystem

/-!
# Translations along the stationary null generators
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


/-- An advance by τ in Killing time rescales the transverse affine parameter. -/
def boostL (κ τ : ℝ) : Vec4 →L[ℝ] Vec4 :=
  projH4CLM + (coordCLM4 0).smulRight (Real.exp (-κ*τ) • basisVec4 0)

def boost (κ τ : ℝ) (z : Vec4) : Vec4 := boostL κ τ z + τ • basisVec4 1

def rate (κ : ℝ) (i : Fin 4) : ℝ := if i = 0 then κ else 0

lemma boost_smooth (κ : ℝ) : ContDiff ℝ ∞ (fun p : Vec4 × ℝ => boost κ p.2 p.1) := by
  change ContDiff ℝ ∞ (fun p : Vec4 × ℝ =>
    projH4CLM p.1 + (coordCLM4 0 p.1) • (Real.exp (-κ*p.2) • basisVec4 0) + p.2 • basisVec4 1)
  fun_prop

lemma boost_apply (κ τ : ℝ) (z : Vec4) :
    boost κ τ z = mkVec4 (Real.exp (-κ*τ) * z 0) (z 1 + τ) (z 2) (z 3) := by
  change projH4 z + (z 0) • (Real.exp (-κ*τ) • basisVec4 0) + τ • basisVec4 1 = _
  ext i
  fin_cases i <;> simp [basisVec4_apply,mul_comm]

@[simp] lemma boost_zero (κ : ℝ) (z : Vec4) : boost κ 0 z = z := by
  rw [boost_apply]
  ext i
  fin_cases i <;> simp

lemma boost_proj (κ τ : ℝ) (z : Vec4) :
    projH4 (boost κ τ z) = boost κ τ (projH4 z) := by
  simp [boost_apply,projH4_eq_mkVec4]

lemma boostL_basis (κ τ : ℝ) (i : Fin 4) :
    boostL κ τ (basisVec4 i) = Real.exp (-rate κ i * τ) • basisVec4 i := by
  change projH4CLM (basisVec4 i) + (basisVec4 i 0) •
    (Real.exp (-κ*τ) • basisVec4 0) = _
  by_cases hi : i = 0
  · subst i
    simp [projH4CLM_basisVec4_zero,rate,basisVec4_apply]
  · simp [projH4CLM_basisVec4_ne_zero hi,rate,hi,basisVec4_apply,Ne.symm hi]

lemma boost_deriv (κ τ : ℝ) (z : Vec4) : HasFDerivAt (boost κ τ) (boostL κ τ) z :=
  (boostL κ τ).hasFDerivAt.add_const _

lemma partial_boost (κ τ : ℝ) (z : Vec4) (i : Fin 4) {F : Vec4 → ℝ}
    (hf : DifferentiableAt ℝ F (boost κ τ z)) :
    pderiv4 i (fun w => F (boost κ τ w)) z =
      Real.exp (-rate κ i * τ) * pderiv4 i F (boost κ τ z) := by
  have h := (hf.hasFDerivAt.comp z (boost_deriv κ τ z)).fderiv
  unfold pderiv4
  rw [show (fun w => F (boost κ τ w)) = F ∘ boost κ τ from rfl,h,
    ContinuousLinearMap.comp_apply,boostL_basis,map_smul,smul_eq_mul]

end TruthMines.SubextremalKerrHorizonGluing.Pulse
