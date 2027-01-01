/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductZonalOperator
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductIntrinsicNorm

/-! # The weighted angular Schauder inequality as a corollary

The weighted operator is the restriction of the full round-product
Laplacian to the genuine zonal Hölder subspace. The resulting estimate
is valid for every member of the big Hölder domain and every real
constant shift.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1800000

open Set Filter
open scoped NNReal ContDiff Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0} {k : ℝ}

private theorem angularSchauder_scalar {A B D U W F G : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hD : 0≤D) (hF : 0≤F) (hG : 0≤G)
    (hU : U≤A*W) (hW : W≤D*(B*F+G)) :
    U≤(1+A*D*(1+B))*(F+G) := by
  have hcoef : B*F+G≤(1+B)*(F+G) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hF)
      (by nlinarith)
  calc
    _ ≤ A*(D*((1+B)*(F+G))) :=
      hU.trans (mul_le_mul_of_nonneg_left (hW.trans (mul_le_mul_of_nonneg_left hcoef hD)) hA)
    _ = (A*D*(1+B))*(F+G) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hF hG)

theorem exists_weightedAngular_schauder_allShifts (m : ℕ) (α : ℝ≥0) (hα : 0<α)
    (hα₁ : α<1) (hk : 0<k) (ν : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ u : EvenPeriodic2 (m+2) α,
      ‖u‖≤C*(‖weightedAngularOperator hα hα₁.le i j k ν u‖+u.uniformNorm) := by
  obtain ⟨χ⟩ := exists_sphereProductCutoff i j hk
  obtain ⟨D,hD,hD'⟩ :=
    SphereProductHolder.exists_intrinsicSphereProductSchauder m α hα hα₁ hk χ ν
  let A := SphereProductHolder.zonalLiftCLM (m:=m+2) χ hk hα hα₁.le
  let B := SphereProductHolder.zonalLiftCLM (m:=m) χ hk hα hα₁.le
  let S := SphereProductHolder.zonalRestrictCLM (m:=m+2) χ hk hα₁.le
  let L := weightedAngularOperator (m:=m) hα hα₁.le i j k ν
  refine ⟨1+‖S‖*D*(1+‖B‖),by positivity,?_⟩
  intro u
  let v : SphereProductHolder χ (m+2) α := (A u).val
  let w : SphereProductHolder χ m α := (B (L u)).val
  have hS : ‖u‖≤‖S‖*‖v‖ := by
    have h := S.le_opNorm (A u)
    rw [show S (A u)=u from SphereProductHolder.zonalRestrict_zonalLift χ hk hα hα₁.le u] at h
    exact h
  have he : SphereProductHolder.laplaceCLM hk hα₁.le χ ν v=w :=
    SphereProductHolder.zonalLaplace_conjugacy χ hk hα hα₁.le ν u
  have hSup : SphereProductHolder.intrinsicUniformNorm v≤u.uniformNorm := by
    apply SphereProductHolder.intrinsicUniformNorm_le hk
    intro z
    change ‖(A u).val.val z.val‖≤_
    rw [SphereProductHolder.zonalLiftCLM_apply,χ.one z.property,one_mul]
    exact u.norm_apply_le_uniformNorm _
  have hB : ‖w‖≤‖B‖*‖L u‖ := B.le_opNorm _
  clear_value v w
  have h := hD' v
  rw [he] at h
  have hu : ‖v‖≤D*(‖B‖*‖L u‖+u.uniformNorm) :=
    h.trans (mul_le_mul_of_nonneg_left (add_le_add hB hSup) hD.le)
  change ‖u‖≤(1+‖S‖*D*(1+‖B‖))*(‖L u‖+u.uniformNorm)
  exact angularSchauder_scalar (norm_nonneg S) (norm_nonneg B) hD.le
    (norm_nonneg (L u)) u.uniformNorm_nonneg hS hu

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
