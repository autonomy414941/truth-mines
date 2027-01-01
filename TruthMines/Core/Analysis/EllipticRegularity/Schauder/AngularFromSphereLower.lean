/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.AngularFromSphere
public import TruthMines.Core.Analysis.HolderSpaces.PeriodicCompactInclusion

/-! # The one-order-lower angular estimate from the round-product estimate -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2200000

open Set Filter
open scoped NNReal ContDiff Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0} {k : ℝ}
local notation "P" => AngularAmbient i j

private theorem zonalLift_lower (hk : 0<k) (hα : 0<α) (hα₁ : α≤1)
    (χ : SphereProductCutoff i j k) (u : EvenPeriodic2 (m+2) α) :
    (SphereProductHolder.zonalLiftCLM χ hk hα hα₁ u).val.val.lowerHolder (Nat.le_succ (m+1)) hα₁ =
      (SphereProductHolder.zonalLiftCLM χ hk hα hα₁
        (evenPeriodicLowerCLM (Nat.le_succ (m+1)) hα₁ u)).val.val := by
  apply BoundedHolder.ext
  intro z
  rw [BoundedHolder.coe_lowerHolder,SphereProductHolder.zonalLiftCLM_apply,
    SphereProductHolder.zonalLiftCLM_apply]
  simp only [zonalLift,evenPeriodicLowerCLM_apply]

private theorem evenPeriodicLower_val (hα₁ : α≤1) (u : EvenPeriodic2 (m+2) α) :
    (evenPeriodicLowerCLM (Nat.le_succ (m+1)) hα₁ u).val =
      u.val.lowerHolder (Nat.le_succ (m+1)) hα₁ := by
  apply BoundedHolder.ext
  intro z
  rw [BoundedHolder.coe_lowerHolder,EvenPeriodic2.coe_val,evenPeriodicLowerCLM_apply]
  rfl

/-- The lower-order version also follows by genuine conjugacy, with
no polynomial hypothesis. -/
theorem exists_weightedAngular_schauder_lower_all (m : ℕ) (α : ℝ≥0) (hα : 0<α)
    (hα₁ : α<1) (hk : 0<k) (ν : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ u : EvenPeriodic2 (m+2) α,
      ‖u‖≤C*(‖weightedAngularOperator hα hα₁.le i j k ν u‖+
        ‖u.val.lowerHolder (Nat.le_succ (m+1)) hα₁.le‖) := by
  obtain ⟨χ⟩ := exists_sphereProductCutoff i j hk
  obtain ⟨D,hD,hD'⟩ := exists_sphereProductSchauder_lower m α hα hα₁ hk χ ν
  let A := SphereProductHolder.zonalLiftCLM (m:=m+2) χ hk hα hα₁.le
  let B := SphereProductHolder.zonalLiftCLM (m:=m) χ hk hα hα₁.le
  let M := SphereProductHolder.zonalLiftCLM (m:=m+1) χ hk hα hα₁.le
  let S := SphereProductHolder.zonalRestrictCLM (m:=m+2) χ hk hα₁.le
  let L := weightedAngularOperator (m:=m) hα hα₁.le i j k ν
  let J := evenPeriodicLowerCLM (Nat.le_succ (m+1)) hα₁.le
  refine ⟨1+‖S‖*D*(‖B‖+‖M‖),by positivity,?_⟩
  intro u
  let v : SphereProductHolder χ (m+2) α := (A u).val
  let w : SphereProductHolder χ m α := (B (L u)).val
  let wlow : BoundedHolder (AngularAmbient i j) ℝ (m+1) α := (M (J u)).val.val
  have hS : ‖u‖≤‖S‖*‖v‖ := by
    have h := S.le_opNorm (A u)
    rw [show S (A u)=u from SphereProductHolder.zonalRestrict_zonalLift χ hk hα hα₁.le u] at h
    exact h
  have he : SphereProductHolder.laplaceCLM hk hα₁.le χ ν v=w :=
    SphereProductHolder.zonalLaplace_conjugacy χ hk hα hα₁.le ν u
  have hlow : v.val.lowerHolder (Nat.le_succ (m+1)) hα₁.le=wlow :=
    zonalLift_lower hk hα hα₁.le χ u
  let ul := u.val.lowerHolder (Nat.le_succ (m+1)) hα₁.le
  have hJ : (J u).val=ul := evenPeriodicLower_val hα₁.le u
  have hB : ‖w‖≤‖B‖*‖L u‖ := B.le_opNorm _
  have hM : ‖wlow‖≤‖M‖*‖ul‖ := by
    have h' := M.le_opNorm (J u)
    change ‖(M (J u)).val.val‖≤‖M‖*‖(J u).val‖ at h'
    have heM : ‖M‖*‖(J u).val‖=‖M‖*‖ul‖ :=
      congrArg (fun v : BoundedHolder (ℝ×ℝ) ℝ (m+1) α => ‖M‖*‖v‖) hJ
    exact h'.trans_eq heM
  clear_value v w wlow
  have h := hD' v
  rw [he,hlow] at h
  have hu : ‖v‖≤D*(‖B‖*‖L u‖+‖M‖*‖ul‖) :=
    h.trans (mul_le_mul_of_nonneg_left (add_le_add hB hM) hD.le)
  have hc : ‖B‖*‖L u‖+‖M‖*‖ul‖≤(‖B‖+‖M‖)*(‖L u‖+‖ul‖) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg M)) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg B)) (norm_nonneg _))
  change ‖u‖≤(1+‖S‖*D*(‖B‖+‖M‖))*(‖L u‖+‖ul‖)
  calc
    _ ≤ ‖S‖*(D*((‖B‖+‖M‖)*(‖L u‖+‖ul‖))) :=
      hS.trans (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hc hD.le)) (norm_nonneg S))
    _ = (‖S‖*D*(‖B‖+‖M‖))*(‖L u‖+‖ul‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _))

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
