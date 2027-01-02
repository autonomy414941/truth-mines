/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeNariaiHorizonData
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The ambient cylindrical metric's actual connection coefficients -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped ContDiff Manifold RealInnerProductSpace Topology
open ContinuousLinearMap

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

/-- Symmetric Christoffel symbol of the unit round cylinder in the ambient
shell coordinates. The first slot is the differentiated vector. -/
def nariaiAmbientGamma (x : Euc3) : Euc3 →L[ℝ] Euc3 →L[ℝ] Euc3 :=
  let q := (‖x‖^2)⁻¹
  let L := innerSL ℝ x
  let B := (compL ℝ Euc3 ℝ Euc3 ((ContinuousLinearMap.id ℝ ℝ).smulRight x)).comp realEuclideanBilin
  let C := L.smulRight (ContinuousLinearMap.id ℝ Euc3)
  q • (B-C-C.flip+q • L.smulRight (L.smulRight x))

theorem nariaiAmbientGamma_apply (x u w : Euc3) :
    nariaiAmbientGamma x u w =
      (‖x‖^2)⁻¹ • (inner ℝ u w • x - inner ℝ x u • w - inner ℝ x w • u +
        ((‖x‖^2)⁻¹ * inner ℝ x u * inner ℝ x w) • x) := by
  simp only [nariaiAmbientGamma,smul_apply,comp_apply,compL_apply,
    realEuclideanBilin_apply,smulRight_apply,id_apply,sub_apply,flip_apply,
    add_apply,innerSL_apply_apply,smul_smul]

theorem nariaiAmbientGamma_symm (x u w : Euc3) :
    nariaiAmbientGamma x u w = nariaiAmbientGamma x w u := by
  simp only [nariaiAmbientGamma_apply, real_inner_comm u w]
  rw [show (‖x‖^2)⁻¹*inner ℝ x u*inner ℝ x w =
    (‖x‖^2)⁻¹*inner ℝ x w*inner ℝ x u by ring]
  abel_nf

theorem nariaiAmbientGamma_smoothOn :
    ContDiffOn ℝ ∞ nariaiAmbientGamma ({0}ᶜ : Set Euc3) := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro w x hx
  have hx' : x ≠ 0 := hx
  have hq : ContDiffAt ℝ ∞ (fun y : Euc3 => (‖y‖^2)⁻¹) x :=
    ((contDiffAt_norm ℝ hx').pow 2).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx'))
  have hu : ContDiffAt ℝ ∞ (fun y : Euc3 => inner ℝ y u) x :=
    ((innerSL ℝ u).contDiff.contDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (real_inner_comm y u).symm)
  have hw : ContDiffAt ℝ ∞ (fun y : Euc3 => inner ℝ y w) x :=
    ((innerSL ℝ w).contDiff.contDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (real_inner_comm y w).symm)
  simp only [nariaiAmbientGamma_apply]
  exact (hq.smul (((((contDiffAt_const (c := inner ℝ u w)).smul contDiffAt_id).sub
    (hu.smul contDiffAt_const)).sub (hw.smul contDiffAt_const)).add
    (((hq.mul hu).mul hw).smul contDiffAt_id))).contDiffWithinAt

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
