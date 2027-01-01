/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder.AngularDivision
import Mathlib.Analysis.Normed.Operator.Prod

/-! # The actual weighted angular operator between Hölder Banach spaces -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set
open scoped NNReal ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

local notation "Plane" => ℝ × ℝ

variable {m : ℕ} {α : ℝ≥0}

private theorem ex_add_apply {n : ℕ} (u v : EvenPeriodic2 n α) (z : Plane) :
    (u+v) z = u z + v z := BoundedHolder.add_apply u.val v.val z

private theorem ex_smul_apply {n : ℕ} (c : ℝ) (u : EvenPeriodic2 n α) (z : Plane) :
    (c • u) z = c*u z := BoundedHolder.smul_apply c u.val z

private theorem partialX_even_data (u : EvenPeriodic2 (m+2) α) :
    (∀ x y, partialX u (x+2*Real.pi,y) = partialX u (x,y)) ∧
    (∀ x y, partialX u (x,y+2*Real.pi) = partialX u (x,y)) ∧
    (∀ x y, partialX u (-x,y) = -partialX u (x,y)) ∧
    (∀ x y, partialX u (x,-y) = partialX u (x,y)) := by
  have hu := u.contDiff.differentiable (by simp)
  refine ⟨partialX_period_x hu u.period_x, partialX_period_y hu u.period_y, ?_, ?_⟩
  · intro x y
    simpa using partialX_reflect_x hu (a := 0) (s := 1)
      (fun x y => by simpa using u.even_x x y) x y
  · intro x y
    simpa using partialX_reflect_y hu (a := 0) (fun x y => by simpa using u.even_y x y) x y

private theorem partialXX_even_data (u : EvenPeriodic2 (m+2) α) :
    (∀ x y, partialX (partialX u) (x+2*Real.pi,y) = partialX (partialX u) (x,y)) ∧
    (∀ x y, partialX (partialX u) (x,y+2*Real.pi) = partialX (partialX u) (x,y)) ∧
    (∀ x y, partialX (partialX u) (-x,y) = partialX (partialX u) (x,y)) ∧
    (∀ x y, partialX (partialX u) (x,-y) = partialX (partialX u) (x,y)) := by
  have hu : Differentiable ℝ (partialX u) := by
    have h := (BoundedHolder.directionalCLM (1,0) u.val).contDiff.differentiable (by simp)
    rw [partialX_directionalCLM] at h
    exact h
  obtain ⟨hp,hq,he,hf⟩ := partialX_even_data u
  refine ⟨partialX_period_x hu hp, partialX_period_y hu hq, ?_, ?_⟩
  · intro x y
    simpa using partialX_reflect_x hu (a := 0) (s := -1)
      (fun x y => by simpa using he x y) x y
  · intro x y
    simpa using partialX_reflect_y hu (a := 0) (fun x y => by simpa using hf x y) x y

private theorem sinDivisionX_even_data (u : EvenPeriodic2 (m+2) α) :
    (∀ x y, sinDivisionX u (x+2*Real.pi,y) = sinDivisionX u (x,y)) ∧
    (∀ x y, sinDivisionX u (x,y+2*Real.pi) = sinDivisionX u (x,y)) ∧
    (∀ x y, sinDivisionX u (-x,y) = sinDivisionX u (x,y)) ∧
    (∀ x y, sinDivisionX u (x,-y) = sinDivisionX u (x,y)) := by
  obtain ⟨hp,hq,he,hf⟩ := partialX_even_data u
  obtain ⟨hp',hq',he',hf'⟩ := partialXX_even_data u
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [sinDivisionX, Real.sin_add_two_pi, Real.cos_add_two_pi, hp, hp']
  · intro x y
    simp only [sinDivisionX, hq, hq']
  · intro x y
    simp only [sinDivisionX, Real.sin_neg, Real.cos_neg, he, he', neg_eq_zero, neg_div_neg_eq]
  · intro x y
    simp only [sinDivisionX, hf, hf']

/-- The actual removable polar quotient, as an even periodic Hölder member. -/
@[no_expose] def sinDivisionXHolder (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : EvenPeriodic2 (m+2) α) : EvenPeriodic2 m α := by
  refine ⟨ofJetBounds (sinDivisionX_bounds hα hα₁ u) ?_, ?_⟩
  · unfold sinDivisionBound
    positivity
  · apply (mem_evenPeriodicSubmodule2_iff _ _).2
    simpa only [coe_ofJetBounds] using sinDivisionX_even_data u

@[simp] theorem sinDivisionXHolder_apply (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : EvenPeriodic2 (m+2) α) (z : Plane) :
    sinDivisionXHolder hα hα₁ u z = sinDivisionX u z :=
  congrFun (coe_ofJetBounds _ _) z

theorem norm_sinDivisionXHolder_le (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : EvenPeriodic2 (m+2) α) :
    ‖sinDivisionXHolder hα hα₁ u‖ ≤ sinDivisionBound m α hα₁ * ‖u‖ :=
  norm_ofJetBounds_le _ _

private theorem partialX_add (u v : EvenPeriodic2 (m+2) α) (z : Plane) :
    partialX (u+v : EvenPeriodic2 (m+2) α) z = partialX u z + partialX v z := by
  let D : BoundedHolder Plane ℝ (m+2) α →L[ℝ] BoundedHolder Plane ℝ (m+1) α :=
    BoundedHolder.directionalCLM (1,0)
  have h := congrArg (fun w : BoundedHolder Plane ℝ (m+1) α => w z) (D.map_add u.val v.val)
  change partialX ((u+v).val : Plane → ℝ) z = partialX (u.val : Plane → ℝ) z + partialX (v.val : Plane → ℝ) z
  rw [EvenPeriodic2.val_add]
  simpa only [D, partialX_directionalCLM, BoundedHolder.add_apply] using h

private theorem partialX_smul (u : EvenPeriodic2 (m+2) α) (c : ℝ) (z : Plane) :
    partialX (c • u : EvenPeriodic2 (m+2) α) z = c * partialX u z := by
  let D : BoundedHolder Plane ℝ (m+2) α →L[ℝ] BoundedHolder Plane ℝ (m+1) α :=
    BoundedHolder.directionalCLM (1,0)
  have h := congrArg (fun w : BoundedHolder Plane ℝ (m+1) α => w z) (D.map_smul c u.val)
  change partialX ((c • u).val : Plane → ℝ) z = c*partialX (u.val : Plane → ℝ) z
  rw [EvenPeriodic2.val_smul]
  simpa only [D, partialX_directionalCLM, BoundedHolder.smul_apply, smul_eq_mul] using h

private theorem partialXX_add (u v : EvenPeriodic2 (m+2) α) (z : Plane) :
    partialX (partialX (u+v : EvenPeriodic2 (m+2) α)) z =
      partialX (partialX u) z + partialX (partialX v) z := by
  change partialX (partialX ((u+v).val : Plane → ℝ)) z =
    partialX (partialX (u.val : Plane → ℝ)) z + partialX (partialX (v.val : Plane → ℝ)) z
  rw [EvenPeriodic2.val_add]
  simpa only [partialXXCLM_apply, BoundedHolder.add_apply] using
    congrArg (fun w : BoundedHolder Plane ℝ m α => w z) (partialXXCLM.map_add u.val v.val)

private theorem partialXX_smul (u : EvenPeriodic2 (m+2) α) (c : ℝ) (z : Plane) :
    partialX (partialX (c • u : EvenPeriodic2 (m+2) α)) z =
      c * partialX (partialX u) z := by
  change partialX (partialX ((c • u).val : Plane → ℝ)) z =
    c * partialX (partialX (u.val : Plane → ℝ)) z
  rw [EvenPeriodic2.val_smul]
  simpa only [partialXXCLM_apply, BoundedHolder.smul_apply, smul_eq_mul] using
    congrArg (fun w : BoundedHolder Plane ℝ m α => w z) (partialXXCLM.map_smul c u.val)

/-- The bounded operator `∂ₓ/sin x` with the genuine polar extension. -/
@[no_expose] def sinDivisionXCLM (hα : 0 < α) (hα₁ : α ≤ 1) :
    EvenPeriodic2 (m+2) α →L[ℝ] EvenPeriodic2 m α :=
  ({ toFun := sinDivisionXHolder hα hα₁
     map_add' := by
       intro u v
       ext z
       simp only [sinDivisionXHolder_apply, ex_add_apply, sinDivisionX, partialX_add, partialXX_add]
       split <;> ring
     map_smul' := by
       intro c u
       ext z
       simp only [sinDivisionXHolder_apply, ex_smul_apply, sinDivisionX, partialX_smul, partialXX_smul,
         RingHom.id_apply]
       split <;> ring } : EvenPeriodic2 (m+2) α →ₗ[ℝ] EvenPeriodic2 m α).mkContinuous
    (sinDivisionBound m α hα₁) (norm_sinDivisionXHolder_le hα hα₁)

@[simp] theorem sinDivisionXCLM_apply (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : EvenPeriodic2 (m+2) α) (z : Plane) :
    sinDivisionXCLM hα hα₁ u z = sinDivisionX u z := sinDivisionXHolder_apply hα hα₁ u z

/-- The ordinary second partial derivative on the even periodic spaces. -/
@[no_expose] def secondXCLM : EvenPeriodic2 (m+2) α →L[ℝ] EvenPeriodic2 m α :=
  (partialXXCLM.comp (evenPeriodicSubmodule2 (m+2) α (2*Real.pi)).subtypeL).codRestrict
    (evenPeriodicSubmodule2 m α (2*Real.pi)) fun u => by
      apply (mem_evenPeriodicSubmodule2_iff _ _).2
      simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, partialXXCLM_apply, EvenPeriodic2.coe_val]
        using partialXX_even_data u

@[simp] theorem secondXCLM_apply (u : EvenPeriodic2 (m+2) α) (z : Plane) :
    secondXCLM u z = partialX (partialX u) z := by
  change partialXXCLM u.val z = _
  rw [partialXXCLM_apply, EvenPeriodic2.coe_val]

private def swapPlane : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem swapPlane_norm_le : ‖swapPlane‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp [swapPlane, Prod.norm_def, max_comm]

/-- Exchange the two angular variables, an actual bounded linear pullback. -/
@[no_expose] def swapCLM (hα₁ : α ≤ 1) : EvenPeriodic2 m α →L[ℝ] EvenPeriodic2 m α :=
  ((BoundedHolder.affineCLM swapPlane 0 swapPlane_norm_le hα₁).comp
    (evenPeriodicSubmodule2 m α (2*Real.pi)).subtypeL).codRestrict
    (evenPeriodicSubmodule2 m α (2*Real.pi)) fun u => by
      apply (mem_evenPeriodicSubmodule2_iff _ _).2
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, BoundedHolder.affineCLM_apply,
        add_zero]
      have he : ∀ z : Plane, swapPlane z = (z.2,z.1) := fun _ => rfl
      simp only [he]
      let U : EvenPeriodic2 m α := u
      exact ⟨fun x y => U.period_y y x, fun x y => U.period_x y x,
        fun x y => U.even_y y x, fun x y => U.even_x y x⟩

@[simp] theorem swapCLM_apply (hα₁ : α ≤ 1) (u : EvenPeriodic2 m α) (x y : ℝ) :
    swapCLM hα₁ u (x,y) = u (y,x) := by
  change BoundedHolder.affineCLM swapPlane 0 swapPlane_norm_le hα₁ u.val (x,y) = _
  simp [swapPlane]

/-- The literal second-coordinate removable quotient, obtained by the
coordinate isometry of the even periodic plane. -/
def sinDivisionYCLM (hα : 0 < α) (hα₁ : α ≤ 1) :
    EvenPeriodic2 (m+2) α →L[ℝ] EvenPeriodic2 m α :=
  (swapCLM hα₁).comp ((sinDivisionXCLM hα hα₁).comp (swapCLM hα₁))

/-- The actual second derivative in the second variable. -/
def secondYCLM (hα₁ : α ≤ 1) : EvenPeriodic2 (m+2) α →L[ℝ] EvenPeriodic2 m α :=
  (swapCLM hα₁).comp (secondXCLM.comp (swapCLM hα₁))

theorem partialX_swap {f : Plane → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    partialX (fun z => f (z.2,z.1)) (x,y) = partialY f (y,x) := by
  have hs : Differentiable ℝ (fun z : Plane => f (z.2,z.1)) :=
    hf.comp (differentiable_snd.prodMk differentiable_fst)
  rw [partialX_eq_deriv _ _ (hs _), partialY_eq_deriv _ _ (hf _)]

private theorem partialXX_swap (hα₁ : α ≤ 1) (u : EvenPeriodic2 (m+2) α) (x y : ℝ) :
    partialX (partialX (swapCLM hα₁ u)) (x,y) = partialY (partialY u) (y,x) := by
  have hu := u.contDiff.differentiable (by simp)
  have hfun : (swapCLM hα₁ u : Plane → ℝ) = fun z => u (z.2,z.1) :=
    funext (fun z => swapCLM_apply hα₁ u z.1 z.2)
  have hp : partialX (swapCLM hα₁ u) = fun z => partialY u (z.2,z.1) :=
    funext (fun z => hfun ▸ partialX_swap hu z.1 z.2)
  rw [hp]
  have hd := (BoundedHolder.directionalCLM (0,1) u.val).contDiff.differentiable (by simp)
  rw [partialY_directionalCLM] at hd
  exact partialX_swap hd x y

@[simp] theorem secondYCLM_apply (hα₁ : α ≤ 1) (u : EvenPeriodic2 (m+2) α) (x y : ℝ) :
    secondYCLM hα₁ u (x,y) = partialY (partialY u) (x,y) := by
  simp only [secondYCLM, ContinuousLinearMap.comp_apply, swapCLM_apply, secondXCLM_apply]
  exact partialXX_swap hα₁ u y x

@[simp] theorem sinDivisionYCLM_apply (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : EvenPeriodic2 (m+2) α) (x y : ℝ) :
    sinDivisionYCLM hα hα₁ u (x,y) =
      if Real.sin y = 0 then Real.cos y * partialY (partialY u) (x,y)
      else partialY u (x,y) / Real.sin y := by
  simp only [sinDivisionYCLM, ContinuousLinearMap.comp_apply, swapCLM_apply, sinDivisionXCLM_apply,
    sinDivisionX, partialXX_swap]
  have hu := u.contDiff.differentiable (by simp)
  have hfun : (swapCLM hα₁ u : Plane → ℝ) = fun z => u (z.2,z.1) :=
    funext (fun z => swapCLM_apply hα₁ u z.1 z.2)
  rw [hfun, partialX_swap hu y x]

@[no_expose] def evenCosX (m : ℕ) (α : ℝ≥0) (hα₁ : α ≤ 1) : EvenPeriodic2 m α := by
  refine ⟨BoundedHolder.affineHolder (ContinuousLinearMap.fst ℝ ℝ ℝ) 0
    (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hα₁ (cosHolder m α hα₁), ?_⟩
  apply (mem_evenPeriodicSubmodule2_iff _ _).2
  simp [Real.cos_add_two_pi]

@[simp] theorem evenCosX_apply (m : ℕ) (α : ℝ≥0) (hα₁ : α ≤ 1) (x y : ℝ) :
    evenCosX m α hα₁ (x,y) = Real.cos x := by
  change BoundedHolder.affineHolder (ContinuousLinearMap.fst ℝ ℝ ℝ) 0
    (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hα₁ (cosHolder m α hα₁) (x,y) = _
  simp

def evenMulCLM (hα₁ : α ≤ 1) (a : EvenPeriodic2 m α) :
    EvenPeriodic2 m α →L[ℝ] EvenPeriodic2 m α :=
  ((BoundedHolder.mulCLM hα₁ a.val).comp
    (evenPeriodicSubmodule2 m α (2*Real.pi)).subtypeL).codRestrict
    (evenPeriodicSubmodule2 m α (2*Real.pi)) fun u => by
      apply (mem_evenPeriodicSubmodule2_iff _ _).2
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, BoundedHolder.mulCLM_apply]
      let U : EvenPeriodic2 m α := u
      exact ⟨fun x y => by change a (x+2*Real.pi,y)*U (x+2*Real.pi,y) = a (x,y)*U (x,y); rw [a.period_x,U.period_x],
        fun x y => by change a (x,y+2*Real.pi)*U (x,y+2*Real.pi) = a (x,y)*U (x,y); rw [a.period_y,U.period_y],
        fun x y => by change a (-x,y)*U (-x,y) = a (x,y)*U (x,y); rw [a.even_x,U.even_x],
        fun x y => by change a (x,-y)*U (x,-y) = a (x,y)*U (x,y); rw [a.even_y,U.even_y]⟩

/-- Actual regularized cotangent derivative in the first coordinate. -/
@[no_expose] def cotDerivativeXCLM (hα : 0 < α) (hα₁ : α ≤ 1) :
    EvenPeriodic2 (m+2) α →L[ℝ] EvenPeriodic2 m α :=
  (evenMulCLM hα₁ (evenCosX m α hα₁)).comp (sinDivisionXCLM hα hα₁)

@[simp] theorem cotDerivativeXCLM_apply (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : EvenPeriodic2 (m+2) α) (x y : ℝ) :
    cotDerivativeXCLM hα hα₁ u (x,y) = Real.cos x * sinDivisionX u (x,y) := by
  change (BoundedHolder.mulCLM hα₁ (evenCosX m α hα₁).val)
    (sinDivisionXCLM hα hα₁ u).val (x,y) = _
  simp [evenCosX, sinDivisionXCLM_apply]

/-- Actual regularized cotangent derivative in the second coordinate. -/
def cotDerivativeYCLM (hα : 0 < α) (hα₁ : α ≤ 1) :
    EvenPeriodic2 (m+2) α →L[ℝ] EvenPeriodic2 m α :=
  (swapCLM hα₁).comp ((cotDerivativeXCLM hα hα₁).comp (swapCLM hα₁))

theorem cotDerivativeYCLM_apply (hα : 0 < α) (hα₁ : α ≤ 1)
    (u : EvenPeriodic2 (m+2) α) (x y : ℝ) :
    cotDerivativeYCLM hα hα₁ u (x,y) = Real.cos y * sinDivisionYCLM hα hα₁ u (x,y) := by
  simp only [cotDerivativeYCLM, ContinuousLinearMap.comp_apply, swapCLM_apply, cotDerivativeXCLM_apply,
    sinDivisionYCLM, sinDivisionXCLM_apply]

/-- Inclusion across the two derivative orders. -/
@[no_expose] def angularInclusionCLM (hα₁ : α ≤ 1) : EvenPeriodic2 (m+2) α →L[ℝ] EvenPeriodic2 m α :=
  ((BoundedHolder.lowerCLM (show m ≤ m+2 by omega) hα₁).comp
    (evenPeriodicSubmodule2 (m+2) α (2*Real.pi)).subtypeL).codRestrict
    (evenPeriodicSubmodule2 m α (2*Real.pi)) fun u => by
      apply (mem_evenPeriodicSubmodule2_iff _ _).2
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, BoundedHolder.lowerCLM_apply]
      let U : EvenPeriodic2 (m+2) α := u
      exact ⟨U.period_x,U.period_y,U.even_x,U.even_y⟩

@[simp] theorem angularInclusionCLM_apply (hα₁ : α ≤ 1)
    (u : EvenPeriodic2 (m+2) α) (z : Plane) :
    angularInclusionCLM hα₁ u z = u z := BoundedHolder.lowerCLM_apply _ _ _ _

set_option synthInstance.maxHeartbeats 350000 in
/-- The genuine product-sphere zonal Laplacian, including regular values
at the poles. The first round factor has radius 1/k. -/
def weightedAngularLaplacian (hα : 0 < α) (hα₁ : α ≤ 1) (i j : ℕ) (k : ℝ) :
    EvenPeriodic2 (m+2) α →L[ℝ] EvenPeriodic2 m α :=
  k^2 • (secondXCLM (m := m) (α := α) + (i:ℝ) • cotDerivativeXCLM (m := m) hα hα₁) +
    secondYCLM (m := m) hα₁ + (j:ℝ) • cotDerivativeYCLM (m := m) hα hα₁

set_option synthInstance.maxHeartbeats 350000 in
/-- The same operator shifted by a constant. -/
def weightedAngularOperator (hα : 0 < α) (hα₁ : α ≤ 1) (i j : ℕ) (k ν : ℝ) :
    EvenPeriodic2 (m+2) α →L[ℝ] EvenPeriodic2 m α :=
  weightedAngularLaplacian (m := m) hα hα₁ i j k - ν • angularInclusionCLM (m := m) hα₁

/-- On the ordinary nonpolar rectangle this is exactly the classical
weighted second-order operator, with no extra boundary data. -/
theorem weightedAngularOperator_apply_of_nonpolar (hα : 0 < α) (hα₁ : α ≤ 1)
    (i j : ℕ) (k ν : ℝ) (u : EvenPeriodic2 (m+2) α) (x y : ℝ)
    (hx : Real.sin x ≠ 0) (hy : Real.sin y ≠ 0) :
    weightedAngularOperator hα hα₁ i j k ν u (x,y) =
      k^2 * (partialX (partialX u) (x,y) + i * (Real.cos x / Real.sin x) * partialX u (x,y)) +
        partialY (partialY u) (x,y) + j * (Real.cos y / Real.sin y) * partialY u (x,y) -
        ν*u (x,y) := by
  simp only [weightedAngularOperator, weightedAngularLaplacian, sub_apply,
    add_apply, smul_apply, EvenPeriodic2.sub_apply, EvenPeriodic2.add_apply, EvenPeriodic2.smul_apply,
    secondXCLM_apply, secondYCLM_apply, cotDerivativeXCLM_apply, cotDerivativeYCLM_apply,
    sinDivisionX, sinDivisionYCLM_apply, ite_eq_right hx, ite_eq_right hy, angularInclusionCLM_apply]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
end
