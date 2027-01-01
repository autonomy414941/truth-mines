/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderCornerCorrectionMatrix
import Mathlib.Tactic

/-! # The actual smoothly varying corner complement

On the open unit domain the guarded Cramer formula is a smooth
map into the actual lower-order reflected Hölder space. Its two
literal source equations hold at every point, including the axes,
and it agrees with the preceding smooth corner construction at
the background field. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open Set Filter
open scoped NNReal ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "Z" => (Fin 4→X)×ℝ

variable {F₀:RegularTrialFields}{μ₀:ℝ}{i:Fin 4}(D:HolderCornerFixedData F₀ μ₀ i)

def holderCornerNumeratorG (ha:α≤1)(z:Z):Y:=
  evenMul (m:=m) ha (evenMul (m:=m) ha (holderCornerRHSx (m:=m) D ha z) (holderCornerMatrix (m:=m) ha z 1 1)-
    evenMul (m:=m) ha (holderCornerMatrix (m:=m) ha z 0 1) (holderCornerRHSy (m:=m) D ha z)) (holderCornerDet (m:=m) ha z)

def holderCornerNumeratorE (ha:α≤1)(z:Z):Y:=
  evenMul (m:=m) ha (evenMul (m:=m) ha (holderCornerMatrix (m:=m) ha z 0 0) (holderCornerRHSy (m:=m) D ha z)-
    evenMul (m:=m) ha (holderCornerRHSx (m:=m) D ha z) (holderCornerMatrix (m:=m) ha z 1 0)) (holderCornerDet (m:=m) ha z)

def holderCornerCorrectionG (ha:α≤1)(z:Z):Y:=
  evenMul (m:=m) ha (holderCornerNumeratorG (m:=m) D ha z) (evenInverse (m:=m) ha (holderCornerDen (m:=m) D ha z))

def holderCornerCorrectionE (ha:α≤1)(z:Z):Y:=
  evenMul (m:=m) ha (holderCornerNumeratorE (m:=m) D ha z) (evenInverse (m:=m) ha (holderCornerDen (m:=m) D ha z))

theorem holderCornerNumeratorG_smooth (ha:α≤1):ContDiff ℝ ∞ (holderCornerNumeratorG (m:=m) D ha):=
  holderCornerMul_smooth (m:=m) ha
    ((holderCornerMul_smooth (m:=m) ha (holderCornerRHSx_smooth (m:=m) D ha) (holderCornerMatrix_smooth (m:=m) ha 1 1)).sub
      (holderCornerMul_smooth (m:=m) ha (holderCornerMatrix_smooth (m:=m) ha 0 1) (holderCornerRHSy_smooth (m:=m) D ha)))
    (holderCornerDet_smooth (m:=m) ha)

theorem holderCornerNumeratorE_smooth (ha:α≤1):ContDiff ℝ ∞ (holderCornerNumeratorE (m:=m) D ha):=
  holderCornerMul_smooth (m:=m) ha
    ((holderCornerMul_smooth (m:=m) ha (holderCornerMatrix_smooth (m:=m) ha 0 0) (holderCornerRHSy_smooth (m:=m) D ha)).sub
      (holderCornerMul_smooth (m:=m) ha (holderCornerRHSx_smooth (m:=m) D ha) (holderCornerMatrix_smooth (m:=m) ha 1 0)))
    (holderCornerDet_smooth (m:=m) ha)

private theorem correctionMul_smoothAt (ha:α≤1){f g:Z→Y}{z:Z}
    (hf:ContDiffAt ℝ ∞ f z)(hg:ContDiffAt ℝ ∞ g z):
    ContDiffAt ℝ ∞ (fun w:Z=>evenMul (m:=m) ha (f w) (g w)) z:=by
  have hM:ContDiffAt ℝ ∞ (fun p:Y×Y=>evenMul (m:=m) ha p.1 p.2) (f z,g z):=
    (evenMul_smooth (m:=m) ha).contDiffAt
  exact hM.comp z (hf.prodMk hg)

private theorem cornerDenInverse_smoothAt (ha:α≤1){z:Z}
    (hz:z∈holderCornerDomain (m:=m) D ha):
    ContDiffAt ℝ ∞ (fun w:Z=>evenInverse (m:=m) ha (holderCornerDen (m:=m) D ha w)) z:=by
  have h:holderCornerDen (m:=m) D ha z∈evenInverseDomain (m:=m) ha:=hz
  have hi:ContDiffAt ℝ ∞ (evenInverse (m:=m) ha) (holderCornerDen (m:=m) D ha z):=
    evenInverse_smoothAt (m:=m) ha h
  have hd:ContDiffAt ℝ ∞ (holderCornerDen (m:=m) D ha) z:=
    (holderCornerDen_smooth (m:=m) D ha).contDiffAt
  exact hi.comp z hd

private theorem cornerCorrectionE_smoothAt (ha:α≤1){z:Z}
    (hz:z∈holderCornerDomain (m:=m) D ha):
    ContDiffAt ℝ ∞ (holderCornerCorrectionE (m:=m) D ha) z:=by
  have hE:ContDiffAt ℝ ∞ (holderCornerNumeratorE (m:=m) D ha) z:=
    (holderCornerNumeratorE_smooth (m:=m) D ha).contDiffAt
  exact correctionMul_smoothAt (m:=m) ha hE (cornerDenInverse_smoothAt (m:=m) D ha hz)

private theorem cornerCorrectionG_smoothAt (ha:α≤1){z:Z}
    (hz:z∈holderCornerDomain (m:=m) D ha):
    ContDiffAt ℝ ∞ (holderCornerCorrectionG (m:=m) D ha) z:=by
  have hG:ContDiffAt ℝ ∞ (holderCornerNumeratorG (m:=m) D ha) z:=
    (holderCornerNumeratorG_smooth (m:=m) D ha).contDiffAt
  exact correctionMul_smoothAt (m:=m) ha hG (cornerDenInverse_smoothAt (m:=m) D ha hz)

theorem holderCornerCorrection_smoothAt (ha:α≤1){z:Z}(hz:z∈holderCornerDomain (m:=m) D ha):
    ContDiffAt ℝ ∞ (holderCornerCorrectionE (m:=m) D ha) z∧
      ContDiffAt ℝ ∞ (holderCornerCorrectionG (m:=m) D ha) z:=
  ⟨cornerCorrectionE_smoothAt (m:=m) D ha hz,cornerCorrectionG_smoothAt (m:=m) D ha hz⟩

theorem holderCornerCorrection_smoothOn (ha:α≤1):
    ContDiffOn ℝ ∞ (fun z:Z=>(holderCornerCorrectionE (m:=m) D ha z,holderCornerCorrectionG (m:=m) D ha z))
      (holderCornerDomain (m:=m) D ha):=
  fun _ hz=>((holderCornerCorrection_smoothAt (m:=m) D ha hz).1.prodMk
    (holderCornerCorrection_smoothAt (m:=m) D ha hz).2).contDiffWithinAt

theorem holderCornerCorrection_apply (ha:α≤1){z:Z}(hz:z∈holderCornerDomain (m:=m) D ha)(p:OrbitPlane):
    holderCornerCorrectionG (m:=m) D ha z p=
      (holderCornerRHSx (m:=m) D ha z p*holderCornerMatrix (m:=m) ha z 1 1 p-
        holderCornerMatrix (m:=m) ha z 0 1 p*holderCornerRHSy (m:=m) D ha z p)*
        holderCornerDet (m:=m) ha z p/holderCornerDen (m:=m) D ha z p∧
    holderCornerCorrectionE (m:=m) D ha z p=
      (holderCornerMatrix (m:=m) ha z 0 0 p*holderCornerRHSy (m:=m) D ha z p-
        holderCornerRHSx (m:=m) D ha z p*holderCornerMatrix (m:=m) ha z 1 0 p)*
        holderCornerDet (m:=m) ha z p/holderCornerDen (m:=m) D ha z p:=by
  have h:holderCornerDen (m:=m) D ha z∈evenInverseDomain (m:=m) ha:=hz
  simp only [holderCornerCorrectionG,holderCornerCorrectionE,holderCornerNumeratorG,
    holderCornerNumeratorE,evenMul_apply,EvenPeriodic2.sub_apply,evenInverse_apply ha h,div_eq_mul_inv,and_self]

/-- The literal real rows, with the original fixed source profiles.
The guarded denominator is a genuine unit, not a global determinant
assumption. Outside the cutoff the exact numerators vanish. -/
theorem holderCornerCorrection_rows (ha:α≤1){z:Z}(hz:z∈holderCornerDomain (m:=m) D ha)(p:OrbitPlane):
    holderCornerMatrix (m:=m) ha z 0 0 p*holderCornerCorrectionG (m:=m) D ha z p+
      holderCornerMatrix (m:=m) ha z 0 1 p*holderCornerCorrectionE (m:=m) D ha z p=holderCornerRHSx (m:=m) D ha z p∧
    holderCornerMatrix (m:=m) ha z 1 0 p*holderCornerCorrectionG (m:=m) D ha z p+
      holderCornerMatrix (m:=m) ha z 1 1 p*holderCornerCorrectionE (m:=m) D ha z p=holderCornerRHSy (m:=m) D ha z p:=by
  obtain ⟨g,e⟩:=holderCornerCorrection_apply (m:=m) D ha hz p
  rw [g,e]
  by_cases h:cornerCosDistance i p≤D.ε
  · have G:cornerGuard i D.ε p=1:=by
      unfold cornerGuard
      apply Real.smoothTransition.one_of_one_le
      have e:cornerCosDistance i p/D.ε≤1:=(div_le_iff₀ D.ε_pos).2 (by simpa using h)
      linarith
    have dn:holderCornerDen (m:=m) D ha z p≠0:=evenInverseDomain_eval_ne_zero (m:=m) ha (show holderCornerDen (m:=m) D ha z∈evenInverseDomain (m:=m) ha from hz) p
    have d:holderCornerDen (m:=m) D ha z p=holderCornerDet (m:=m) ha z p^2:=by simp [holderCornerDen_apply,G]
    have nz:holderCornerDet (m:=m) ha z p≠0:=by
      intro hh;rw [d,hh,zero_pow (by decide : (2:ℕ)≠0)] at dn
      exact dn rfl
    rw [d]
    constructor <;> field_simp [nz] <;> rw [holderCornerDet_apply] <;> ring
  · have harg:cornerCutoffArgument i D.ε p<0:=by
      unfold cornerCutoffArgument
      have e:1<cornerCosDistance i p/D.ε:=(lt_div_iff₀ D.ε_pos).2 (by simpa using lt_of_not_ge h)
      rw [mul_div_assoc]
      linarith
    have hX:holderCornerRHSx (m:=m) D ha z p=0:=by
      simp [holderCornerRHSx_apply,D.rhsXCore_literal,transition_deriv_zero harg]
    have hY:holderCornerRHSy (m:=m) D ha z p=0:=by
      simp [holderCornerRHSy_apply,D.rhsYCore_literal,transition_deriv_zero harg]
    simp [hX,hY]

/-- The variable sources are the literal background sources at the
actual high-order reflected field and its inverse modulus. -/
theorem holderCornerRHS_background (ha:α≤1){z:Z}
    (hr:∀p:OrbitPlane,z.1 0 p=F₀.r p)(hk:z.2=μ₀⁻¹)(p:OrbitPlane):
    holderCornerRHSx (m:=m) D ha z p=F₀.actualCorrectionRHSx i D.ε p∧
    holderCornerRHSy (m:=m) D ha z p=F₀.actualCorrectionRHSy μ₀ i D.ε p:=by
  rw [holderCornerRHSx_apply,holderCornerRHSy_apply,D.rhsXCore_apply,D.rhsYCore_apply,hr,hk,Real.exp_neg]
  constructor
  · field_simp [Real.exp_ne_zero _]
  · unfold actualCorrectionRHSy
    norm_num
    field_simp [Real.exp_ne_zero _]

theorem holderCornerCorrection_background (ha:α≤1){z:Z}
    (hr:∀p:OrbitPlane,z.1 0 p=F₀.r p)(ha0:∀p:OrbitPlane,z.1 1 p=F₀.a p)
    (hk:z.2=μ₀⁻¹)(p:OrbitPlane):
    holderCornerCorrectionG (m:=m) D ha z p=F₀.cornerCorrectionG μ₀ i D.ε p∧
    holderCornerCorrectionE (m:=m) D ha z p=F₀.cornerCorrectionE μ₀ i D.ε p:=by
  have hz:=holderCornerDomain_background (m:=m) D ha hr ha0 hk
  obtain ⟨g,e⟩:=holderCornerCorrection_apply (m:=m) D ha hz p
  obtain ⟨a,b,c,d⟩:=holderCornerMatrix_background (m:=m) (F₀:=F₀) (μ₀:=μ₀) ha hr ha0 hk p
  obtain ⟨hX,hY⟩:=holderCornerRHS_background (m:=m) D ha hr hk p
  rw [g,e,hX,hY,holderCornerDen_apply,holderCornerDet_apply,a,b,c,d]
  exact ⟨rfl,rfl⟩

/-- The same three fixed cutoff sizes work on a common true open
neighborhood of the background in the actual high-order/modulus
space. Each lower-order correction map is smooth there. -/
theorem exists_holderCornerCorrectionFamily (ha:α≤1)(F₀:RegularTrialFields){μ₀:ℝ}
    (hμ:μ₀≠0){z₀:Z}(hr:∀p:OrbitPlane,z₀.1 0 p=F₀.r p)
    (ha0:∀p:OrbitPlane,z₀.1 1 p=F₀.a p)(hk:z₀.2=μ₀⁻¹):
    ∃ D:(j:Fin 3)→HolderCornerFixedData F₀ μ₀ j.succ,∃ U:Set Z,
      IsOpen U∧z₀∈U∧
      ∀j:Fin 3,U⊆holderCornerDomain (m:=m) (D j) ha∧
        ContDiffOn ℝ ∞ (fun z:Z=>(holderCornerCorrectionE (m:=m) (D j) ha z,
          holderCornerCorrectionG (m:=m) (D j) ha z)) U:=by
  let D: (j:Fin 3)→HolderCornerFixedData F₀ μ₀ j.succ:=
    fun j=>Classical.choice (holderCornerFixedData_exists F₀ hμ j.succ)
  let U:=⋂j:Fin 3,holderCornerDomain (m:=m) (D j) ha
  have Uo:IsOpen U:=isOpen_iInter_of_finite fun j=>holderCornerDomain_open (m:=m) (D j) ha
  have z0:z₀∈U:=mem_iInter.mpr fun j=>holderCornerDomain_background (m:=m) (D j) ha hr ha0 hk
  refine ⟨D,U,Uo,z0,fun j=>⟨iInter_subset _ j,?_⟩⟩
  exact (holderCornerCorrection_smoothOn (m:=m) (D j) ha).mono (iInter_subset _ j)

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
