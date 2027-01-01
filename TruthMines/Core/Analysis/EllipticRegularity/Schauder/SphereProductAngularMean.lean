/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductZeroShift
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.AngularFredholm

/-! # Agreement of the actual sphere and angular means

The two normalized means agree on the full zonal Hölder space. The
proof uses the literal operator conjugacy and the two already proved
zero-shift range characterizations, together with normalization on
constants.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open scoped NNReal Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

namespace SphereProductHolder

variable {i j m : ℕ} {k : ℝ} {α : ℝ≥0}

theorem zonalLift_one_eq_sphereConstant (hk : 0<k) (hα : 0<α) (hα₁ : α≤1)
    (χ : SphereProductCutoff i j k) :
    (zonalLiftCLM χ hk hα hα₁ (angularOne m α hα₁)).val =
      sphereConstant hk hα₁ χ m := by
  apply restrict_injective hk
  funext z
  change (zonalLiftCLM χ hk hα hα₁ (angularOne m α hα₁)).val.val z.val =
    (sphereConstant hk hα₁ χ m).val z.val
  have hs := congrArg (fun f : C(sphereProduct (i:=i) (j:=j) k,ℝ)=>f z)
    (restrictLinear_constant hk hα₁ χ m)
  change (sphereConstant hk hα₁ χ m).val z.val=1 at hs
  rw [zonalLiftCLM_apply,χ.one z.property,one_mul,zonalLift,angularOne_apply,hs]

/-- The ordinary product-surface mean equals the weighted angular mean
of the same actual zonal function. -/
theorem zonalLift_surfaceMean (hk : 0<k) (hα : 0<α) (hα₁ : α<1)
    (χ : SphereProductCutoff i j k) (u : EvenPeriodic2 m α) :
    surfaceMeanCLM hk χ m α (zonalLiftCLM χ hk hα hα₁.le u).val =
      angularMeanCLM i j u := by
  let F : EvenPeriodic2 m α→L[ℝ] ℝ :=
    (surfaceMeanCLM hk χ m α).comp
      ((zonalSubmodule χ m α).subtypeL.comp (zonalLiftCLM χ hk hα hα₁.le))
  let v := angularCenter hα₁.le i j 0 u
  have hv : v∈(angularMeanCLM i j).ker := angularCenter_mean hα₁.le i j 0 u rfl
  rw [← weightedAngular_range_zero hα hα₁ i j hk] at hv
  obtain ⟨w,hw⟩ := hv
  change weightedAngularOperator hα hα₁.le i j k 0 w=v at hw
  have he := zonalLaplace_conjugacy χ hk hα hα₁.le 0 w
  rw [hw] at he
  have hr : (zonalLiftCLM χ hk hα hα₁.le v).val∈(laplaceCLM hk hα₁.le χ 0).range :=
    ⟨_,he⟩
  rw [zeroShift_range_eq_mean_ker hk hα hα₁ χ] at hr
  change surfaceMeanCLM hk χ m α (zonalLiftCLM χ hk hα hα₁.le v).val=0 at hr
  have hFv : F v=0 := hr
  have hFone : F (angularOne m α hα₁.le)=1 := by
    change surfaceMeanCLM hk χ m α (zonalLiftCLM χ hk hα hα₁.le
      (angularOne m α hα₁.le)).val=1
    rw [zonalLift_one_eq_sphereConstant hk hα hα₁.le χ,surfaceMeanCLM_constant]
  have hv' : v=u-angularMeanCLM i j u • angularOne m α hα₁.le := by
    rw [show v=angularCenter hα₁.le i j 0 u from rfl,angularCenter_apply,ite_eq_left rfl]
  rw [hv',map_sub,map_smul,hFone,smul_eq_mul,mul_one] at hFv
  change F u=angularMeanCLM i j u
  exact sub_eq_zero.mp hFv

end SphereProductHolder
end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
