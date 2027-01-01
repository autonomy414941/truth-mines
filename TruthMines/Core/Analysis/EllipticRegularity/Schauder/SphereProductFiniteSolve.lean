/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductModeLifts
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Exact finite-dimensional positive-shift solutions

The finite power spaces are invariant under the actual sphere operator.
At a positive shift the maximum principle gives injectivity, so each
finite-dimensional restricted operator is surjective.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1300000

open Set Function Submodule
open scoped NNReal ContDiff Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {k : ℝ} {α : ℝ≥0}
local notation "S" => sphereProduct (i:=i) (j:=j) k
local notation "PS" => spherePowerSpace (i:=i) (j:=j) (k:=k)

namespace SphereProductHolder

variable {χ : SphereProductCutoff i j k}

theorem lift_powerMode_eq (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (m N : ℕ)
    (a : ZonalSpace (ZonalRadialSpace i)) (b : ZonalSpace (ZonalRadialSpace j))
    (ha : ‖a‖=1) (hb : ‖b‖=1) {p q : ℕ} (h : p+q≤N) :
    liftPowerSpace hk hα χ m N
      ⟨spherePowerMode a b p q,spherePowerMode_mem a b ha hb h⟩ =
      powerModeHolder hk hα χ m a b p q := by
  apply restrictLinear_injective hk
  rw [restrict_liftPowerSpace,restrictLinear_powerMode]

theorem powerSpace_invariant (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (m N : ℕ) (ν : ℝ) (v : PS N) :
    restrictLinear χ m α (laplaceCLM hk hα χ ν (liftPowerSpace hk hα χ (m+2) N v))∈PS N := by
  let F : PS N→ₗ[ℝ] C(S,ℝ) := (restrictLinear χ m α).comp
    ((laplaceCLM hk hα χ ν).toLinearMap.comp (liftPowerSpace hk hα χ (m+2) N))
  let Q := (PS N).comap F
  have hsub : PS N≤Q.map (PS N).subtype := by
    apply span_le.mpr
    rintro x ⟨a,b,p,q,ha,hb,h,rfl⟩
    let v₀ : PS N := ⟨spherePowerMode a b p q,spherePowerMode_mem a b ha hb h⟩
    refine ⟨v₀,?_,rfl⟩
    change F v₀∈PS N
    change restrictLinear χ m α (laplaceCLM hk hα χ ν (liftPowerSpace hk hα χ (m+2) N v₀))∈PS N
    rw [show liftPowerSpace hk hα χ (m+2) N v₀=powerModeHolder hk hα χ (m+2) a b p q
      from lift_powerMode_eq hk hα χ _ _ a b ha hb h,restrictLinear_laplaceMode hk hα χ m ν a b ha hb p q]
    exact sub_mem (add_mem (smul_mem _ _ (spherePowerMode_mem a b ha hb (by omega)))
      (smul_mem _ _ (spherePowerMode_mem a b ha hb (by omega)))) (smul_mem _ _ (spherePowerMode_mem a b ha hb h))
  obtain ⟨w,hw,he⟩ := hsub v.property
  have h : w=v := Subtype.ext he
  exact h ▸ hw

def finitePowerOperator (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (m N : ℕ) (ν : ℝ) : PS N→ₗ[ℝ] PS N :=
  ((restrictLinear χ m α).comp ((laplaceCLM hk hα χ ν).toLinearMap.comp
    (liftPowerSpace hk hα χ (m+2) N))).codRestrict _ (powerSpace_invariant hk hα χ m N ν)

theorem finitePowerOperator_apply (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (m N : ℕ) (ν : ℝ) (v : PS N) :
    (finitePowerOperator hk hα χ m N ν v).val =
      restrictLinear χ m α (laplaceCLM hk hα χ ν (liftPowerSpace hk hα χ (m+2) N v)) := rfl

theorem positiveShift_injective (hα : 0<α) (hα₁ : α<1) (hk : 0<k)
    (χ : SphereProductCutoff i j k) {ν : ℝ} (hν : 0<ν) :
    Injective (laplaceCLM (m:=m) hk hα₁.le χ ν) := by
  obtain ⟨C,hC,hC'⟩ := exists_positiveShift_coercive m α hα hα₁ hk χ hν
  intro u v h
  have hnorm := hC' (u-v)
  rw [map_sub,h,sub_self,norm_zero,mul_zero] at hnorm
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

theorem positiveShift_solve_powerSpace (hα : 0<α) (hα₁ : α<1) (hk : 0<k)
    (χ : SphereProductCutoff i j k) (N : ℕ) {ν : ℝ} (hν : 0<ν)
    (f : SphereProductHolder χ m α) (hf : restrictLinear χ m α f∈PS N) :
    ∃ u : SphereProductHolder χ (m+2) α,laplaceCLM hk hα₁.le χ ν u=f := by
  let T := finitePowerOperator hk hα₁.le χ m N ν
  have hT : Injective T := by
    intro v w h
    have he : restrictLinear χ m α
        (laplaceCLM hk hα₁.le χ ν (liftPowerSpace hk hα₁.le χ (m+2) N v)) =
      restrictLinear χ m α
        (laplaceCLM hk hα₁.le χ ν (liftPowerSpace hk hα₁.le χ (m+2) N w)) :=
          congrArg Subtype.val h
    have hl := (positiveShift_injective hα hα₁ hk χ hν) (restrictLinear_injective hk he)
    apply Subtype.ext
    exact (restrict_liftPowerSpace hk hα₁.le χ _ _ v).symm.trans
      ((congrArg (restrictLinear χ (m+2) α) hl).trans (restrict_liftPowerSpace hk hα₁.le χ _ _ w))
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hT ⟨restrictLinear χ m α f,hf⟩
  refine ⟨liftPowerSpace hk hα₁.le χ (m+2) N v,restrictLinear_injective hk ?_⟩
  exact congrArg Subtype.val hv

end SphereProductHolder

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
