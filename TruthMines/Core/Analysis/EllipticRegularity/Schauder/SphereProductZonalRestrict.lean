/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductZonal

/-! # The bounded inverse of genuine zonal lifting -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Set Filter Function
open scoped NNReal ContDiff Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0} {k : ℝ}

/-- The actual circle restriction of every ambient Hölder function
belongs to the bounded Hölder space on the plane. -/
theorem exists_circleRestrictionHolder (m : ℕ) (α : ℝ≥0) (hα : α≤1) (r s : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ (v : BoundedHolder (AngularAmbient i j) ℝ m α),
      ∃ u : BoundedHolder (ℝ×ℝ) ℝ m α,
        (u : ℝ×ℝ→ℝ)=(v : AngularAmbient i j→ℝ) ∘ angularCircle i j r s ∧ ‖u‖≤C*‖v‖ := by
  obtain ⟨F,hF⟩ := exists_angularCircleHolder (i:=i) (j:=j) (m+1) α hα r s
  let f := F.lowerHolder (Nat.le_succ m) hα
  have hf : (f : ℝ×ℝ→AngularAmbient i j)=angularCircle i j r s :=
    (BoundedHolder.coe_lowerHolder _ _ _).trans hF
  let D := max 1 (2*‖f‖)
  have hd : 1≤D := le_max_left _ _
  have hD0 : 0≤D := by linarith
  have hjets : HolderJetBoundsOn m α D (angularCircle i j r s) univ := by
    rw [← hf]
    have h := HolderJetBoundsOn.ofBoundedHolder f hα
    exact ⟨h.smooth,fun n hn x hx => (h.norm_le n hn x hx).trans (le_max_right _ _),
      fun n hn x hx y hy => (h.norm_sub_le n hn x hx y hy).trans
       (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))⟩
  have hLip : LipschitzWith ‖F‖₊ (angularCircle i j r s) := by
    rw [← hF]
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜:=ℝ) (F.contDiff.differentiable (by simp))
    intro x
    rw [← NNReal.coe_le_coe,coe_nnnorm,← norm_iteratedFDeriv_one]
    exact ((F.norm_le_iff ‖F‖₊).1 le_rfl).1 1 (by omega) x
  obtain ⟨K,hK,h⟩ := HolderJetBoundsOn.exists_comp_bound (E:=ℝ×ℝ) (F:=AngularAmbient i j)
    (G:=ℝ) m α D ‖F‖₊ hd
  refine ⟨2*K,by positivity,?_⟩
  intro v
  have hh := h hjets hLip.lipschitzOnWith (mapsTo_univ _ _) (show 0≤2*‖v‖ by positivity)
    (HolderJetBoundsOn.ofBoundedHolder v hα)
  exact ⟨ofJetBounds hh (by positivity),coe_ofJetBounds _ _,
    (norm_ofJetBounds_le _ _).trans_eq (by ring)⟩

namespace SphereProductHolder

variable (χ : SphereProductCutoff i j k)

theorem exists_zonalRestrict (hk : 0<k) (hα : α≤1) :
    ∃ C : ℝ,0≤C ∧ ∀ v : zonalSubmodule χ m α,
      ∃ u : EvenPeriodic2 m α, (∀ x : ℝ×ℝ,u x=v.val.val (angularCircle i j k⁻¹ 1 x)) ∧ ‖u‖≤C*‖v‖ := by
  obtain ⟨C,hC,h⟩ := exists_circleRestrictionHolder (i:=i) (j:=j) m α hα k⁻¹ 1
  refine ⟨C,hC,?_⟩
  intro v
  obtain ⟨u,hu,hun⟩ := h v.val.val
  have hlat (x y : ℝ×ℝ) (hx : Real.cos x.1=Real.cos y.1) (hy : Real.cos x.2=Real.cos y.2) :
      u x=u y := by
    rw [congrFun hu x,congrFun hu y]
    apply v.property ⟨angularCircle i j k⁻¹ 1 x,angularCircle_mem_sphereProduct hk x⟩
      ⟨angularCircle i j k⁻¹ 1 y,angularCircle_mem_sphereProduct hk y⟩
    · change zonalCos (zonalCircle i k⁻¹ x.1)=zonalCos (zonalCircle i k⁻¹ y.1)
      rw [zonalCircle_cos i (inv_pos.mpr hk),zonalCircle_cos i (inv_pos.mpr hk),hx]
    · change zonalCos (zonalCircle j 1 x.2)=zonalCos (zonalCircle j 1 y.2)
      rw [zonalCircle_cos j zero_lt_one,zonalCircle_cos j zero_lt_one,hy]
  have hmem : u∈evenPeriodicSubmodule2 m α (2*Real.pi) := by
    apply (mem_evenPeriodicSubmodule2_iff _ _).2
    refine ⟨?_,?_,?_,?_⟩ <;> intro x y
    · exact hlat _ _ (by simp [Real.cos_add_two_pi]) rfl
    · exact hlat _ _ rfl (by simp [Real.cos_add_two_pi])
    · exact hlat _ _ (Real.cos_neg x) rfl
    · exact hlat _ _ rfl (Real.cos_neg y)
  exact ⟨⟨u,hmem⟩,congrFun hu,hun⟩

private theorem zonalRestrict_add_of_formula
    (F : zonalSubmodule χ m α→EvenPeriodic2 m α)
    (hF : ∀ v (z : ℝ×ℝ), F v z=v.val.val (angularCircle i j k⁻¹ 1 z))
    (v w : zonalSubmodule χ m α) : F (v+w)=F v+F w := by
  apply EvenPeriodic2.ext
  intro z
  rw [hF (v+w) z,EvenPeriodic2.add_apply,hF v z,hF w z]
  exact BoundedHolder.add_apply _ _ _

private theorem zonalRestrict_smul_of_formula
    (F : zonalSubmodule χ m α→EvenPeriodic2 m α)
    (hF : ∀ v (z : ℝ×ℝ), F v z=v.val.val (angularCircle i j k⁻¹ 1 z))
    (a : ℝ) (v : zonalSubmodule χ m α) : F (a • v)=a • F v := by
  apply EvenPeriodic2.ext
  intro z
  rw [hF (a • v) z,EvenPeriodic2.smul_apply,hF v z]
  exact BoundedHolder.smul_apply _ _ _

@[no_expose] def zonalRestrictCLM (hk : 0<k) (hα : α≤1) :
    zonalSubmodule χ m α →L[ℝ] EvenPeriodic2 m α := by
  classical
  let d := exists_zonalRestrict (m:=m) χ hk hα
  let C := d.choose
  let u : zonalSubmodule χ m α→EvenPeriodic2 m α := fun v=>(d.choose_spec.2 v).choose
  have hu (v : zonalSubmodule χ m α) (z : ℝ×ℝ) : u v z=v.val.val (angularCircle i j k⁻¹ 1 z) :=
    (d.choose_spec.2 v).choose_spec.1 z
  let f : zonalSubmodule χ m α→ₗ[ℝ] EvenPeriodic2 m α :=
    { toFun := u
      map_add' := zonalRestrict_add_of_formula χ u hu
      map_smul' := fun a v=>zonalRestrict_smul_of_formula χ u hu a v }
  have hn : ∀ v : zonalSubmodule χ m α,‖f v‖≤C*‖v‖ := by
    intro v
    change ‖u v‖≤C*‖v‖
    exact (d.choose_spec.2 v).choose_spec.2
  exact LinearMap.mkContinuous (𝕜:=ℝ) (𝕜₂:=ℝ) (E:=zonalSubmodule χ m α)
    (F:=EvenPeriodic2 m α) (σ:=RingHom.id ℝ) f C hn

theorem zonalRestrictCLM_apply (hk : 0<k) (hα : α≤1)
    (v : zonalSubmodule χ m α) (x : ℝ×ℝ) :
    zonalRestrictCLM χ hk hα v x=v.val.val (angularCircle i j k⁻¹ 1 x) :=
  ((exists_zonalRestrict (m:=m) χ hk hα).choose_spec.2 v).choose_spec.1 x

theorem zonalRestrict_zonalLift (hk : 0<k) (hα : 0<α) (hα₁ : α≤1)
    (u : EvenPeriodic2 m α) : zonalRestrictCLM χ hk hα₁ (zonalLiftCLM χ hk hα hα₁ u)=u := by
  apply EvenPeriodic2.ext
  intro z
  rw [zonalRestrictCLM_apply,zonalLiftCLM_apply,χ.one (angularCircle_mem_sphereProduct hk z),one_mul,
    angularCircle_restrict_all hα hα₁ (inv_pos.mpr hk) zero_lt_one]

theorem zonalLift_zonalRestrict (hk : 0<k) (hα : 0<α) (hα₁ : α≤1)
    (v : zonalSubmodule χ m α) : zonalLiftCLM χ hk hα hα₁ (zonalRestrictCLM χ hk hα₁ v)=v := by
  apply Subtype.ext
  apply restrict_injective hk
  funext z
  change (zonalLiftCLM χ hk hα hα₁ (zonalRestrictCLM χ hk hα₁ v)).val.val z.val=v.val.val z.val
  rw [zonalLiftCLM_apply,χ.one z.property,one_mul]
  let x := (Real.arccos (zonalCos z.val.fst),Real.arccos (zonalCos z.val.snd))
  change zonalRestrictCLM χ hk hα₁ v x=v.val.val z.val
  rw [zonalRestrictCLM_apply]
  apply v.property ⟨angularCircle i j k⁻¹ 1 x,angularCircle_mem_sphereProduct hk x⟩ z
  · change zonalCos (zonalCircle i k⁻¹ x.1)=zonalCos z.val.fst
    rw [zonalCircle_cos i (inv_pos.mpr hk),zonalCos_arccos]
  · change zonalCos (zonalCircle j 1 x.2)=zonalCos z.val.snd
    rw [zonalCircle_cos j zero_lt_one,zonalCos_arccos]

/-- The actual angular coordinate description is exactly the genuine
zonal Hölder subspace, as an isomorphism of Banach spaces. -/
def zonalHolderEquiv (hk : 0<k) (hα : 0<α) (hα₁ : α≤1) :
    EvenPeriodic2 m α ≃L[ℝ] zonalSubmodule χ m α :=
  { toLinearEquiv :=
      { (zonalLiftCLM (m:=m) χ hk hα hα₁).toLinearMap with
        invFun := zonalRestrictCLM χ hk hα₁
        left_inv := zonalRestrict_zonalLift χ hk hα hα₁
        right_inv := zonalLift_zonalRestrict χ hk hα hα₁ }
    continuous_toFun := (zonalLiftCLM χ hk hα hα₁).continuous
    continuous_invFun := (zonalRestrictCLM χ hk hα₁).continuous }

end SphereProductHolder

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
