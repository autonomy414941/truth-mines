/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductSchauder
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.ZonalHolderLift

/-! # Zonal Hölder functions and even periodic angular coordinates

The zonal subspace consists of the actual sphere-product functions
constant on the two fixed latitudes. It is closed. The angular
parametrization and the true homogeneous lift are inverse bounded maps.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Filter Set Function InnerProductSpace
open scoped NNReal ContDiff Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0} {k : ℝ}
local notation "P" => AngularAmbient i j

theorem angularCircle_restrict_all (hα : 0<α) (hα₁ : α≤1) {r s : ℝ}
    (hr : 0<r) (hs : 0<s) (u : EvenPeriodic2 m α) (z : ℝ×ℝ) :
    zonalLift u (angularCircle i j r s z)=u z := by
  apply evenPeriodic_eq_of_cos_eq hα hα₁ u
  · rw [zonalCos_arccos]
    exact zonalCircle_cos i hr z.1
  · rw [zonalCos_arccos]
    exact zonalCircle_cos j hs z.2

theorem zonalCos_smul_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : ℝ} (ha : 0<a) (z : ZonalSpace V) :
    zonalCos (a • z)=zonalCos z := by
  rw [zonalCos,zonalCos,norm_smul,Real.norm_of_nonneg ha.le]
  change (a*z.fst)/(a*‖z‖)=z.fst/‖z‖
  rw [mul_div_mul_left _ _ ha.ne']

theorem zonalLift_projection (hk : 0<k) (f : ℝ×ℝ→ℝ) {z : P}
    (hz : z∈nonzeroProduct) : zonalLift f (sphereRadialProjection k z)=zonalLift f z := by
  simp only [zonalLift,sphereRadialProjection,WithLp.toLp_fst,WithLp.toLp_snd]
  rw [zonalCos_smul_pos (mul_pos (inv_pos.mpr hk) (inv_pos.mpr (norm_pos_iff.mpr hz.1))),
    zonalCos_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hz.2))]

namespace SphereProductHolder

variable (χ : SphereProductCutoff i j k)

/-- Zonal functions: the same value at points having the same two
latitudes on the actual sphere product. -/
def zonalSubmodule (m : ℕ) (α : ℝ≥0) :
    Submodule ℝ (SphereProductHolder χ m α) where
  carrier := {u | ∀ z w : sphereProduct (i:=i) (j:=j) k,
    zonalCos z.val.fst=zonalCos w.val.fst → zonalCos z.val.snd=zonalCos w.val.snd →
      u.val z.val=u.val w.val}
  zero_mem' := by intro z w hz hw; rfl
  add_mem' := by
    intro u v hu hv z w hz hw
    change u.val z.val+v.val z.val=u.val w.val+v.val w.val
    rw [hu z w hz hw,hv z w hz hw]
  smul_mem' := by
    intro a u hu z w hz hw
    change a*u.val z.val=a*u.val w.val
    rw [hu z w hz hw]

theorem zonalSubmodule_closed (m : ℕ) (α : ℝ≥0) :
    IsClosed (zonalSubmodule χ m α : Set (SphereProductHolder χ m α)) := by
  change IsClosed {u : SphereProductHolder χ m α | ∀ z w : sphereProduct (i:=i) (j:=j) k,
    zonalCos z.val.fst=zonalCos w.val.fst → zonalCos z.val.snd=zonalCos w.val.snd →
    u.val z.val=u.val w.val}
  rw [show {u : SphereProductHolder χ m α | ∀ z w : sphereProduct (i:=i) (j:=j) k,
    zonalCos z.val.fst=zonalCos w.val.fst → zonalCos z.val.snd=zonalCos w.val.snd →
    u.val z.val=u.val w.val} =
      ⋂ (z : sphereProduct (i:=i) (j:=j) k), ⋂ (w : sphereProduct (i:=i) (j:=j) k),
      ⋂ (_ : zonalCos z.val.fst=zonalCos w.val.fst),
      ⋂ (_ : zonalCos z.val.snd=zonalCos w.val.snd),{u | u.val z.val=u.val w.val} from by
        ext u; simp]
  apply isClosed_iInter
  intro z
  apply isClosed_iInter
  intro w
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro _
  exact isClosed_eq ((BoundedHolder.evalCLM z.val).continuous.comp continuous_subtype_val)
    ((BoundedHolder.evalCLM w.val).continuous.comp continuous_subtype_val)

instance : NormedAddCommGroup (zonalSubmodule χ m α) :=
  Submodule.normedAddCommGroup (𝕜:=ℝ) (zonalSubmodule χ m α)

instance : NormedSpace ℝ (zonalSubmodule χ m α) :=
  Submodule.normedSpace (𝕜:=ℝ) (R:=ℝ) (zonalSubmodule χ m α)

instance : CompleteSpace (zonalSubmodule χ m α) :=
  (zonalSubmodule_closed χ m α).completeSpace_coe

/-- Every genuine even periodic Hölder function lifts to the zonal
subspace of the sphere-product Hölder space. -/
theorem exists_zonalLiftHolder (hk : 0<k) (hα : 0<α) (hα₁ : α≤1) :
    ∃ C : ℝ,0≤C ∧ ∀ u : EvenPeriodic2 m α,
      ∃ v : zonalSubmodule χ m α, (∀ z : P,v.val.val z=χ.toFun z*zonalLift u z) ∧ ‖v‖≤C*‖u‖ := by
  obtain ⟨C,hC,h⟩ := exists_zonalLift_cutoff_bound_all m α hα hα₁ χ.smooth χ.compact χ.nonzero
  refine ⟨C,hC,?_⟩
  intro u
  obtain ⟨v,hv,hvn⟩ := h u
  have hm : v∈χ.holderSubmodule m α := by
    intro z
    rw [congrFun hv z,congrFun hv (sphereRadialProjection k z)]
    by_cases hz : z∈tsupport χ.toFun
    · have hp := sphereRadialProjection_mem hk (χ.nonzero hz)
      rw [χ.one hp,one_mul,zonalLift_projection hk _ (χ.nonzero hz)]
    · rw [χ.zero_off hz,zero_mul,zero_mul]
  have hzonal : (⟨v,hm⟩ : SphereProductHolder χ m α)∈zonalSubmodule χ m α := by
    intro z w hz hw
    change v z.val=v w.val
    rw [congrFun hv z.val,congrFun hv w.val,χ.one z.property,χ.one w.property,one_mul,one_mul]
    simp only [zonalLift,hz,hw]
  exact ⟨⟨⟨v,hm⟩,hzonal⟩,congrFun hv,hvn⟩

def zonalLiftCLM (hk : 0<k) (hα : 0<α) (hα₁ : α≤1) :
    EvenPeriodic2 m α →L[ℝ] zonalSubmodule χ m α := by
  classical
  let d := exists_zonalLiftHolder (m:=m) χ hk hα hα₁
  let C := d.choose
  let v := fun u=>(d.choose_spec.2 u).choose
  have hv (u z) := (d.choose_spec.2 u).choose_spec.1 z
  let f : EvenPeriodic2 m α→ₗ[ℝ] zonalSubmodule χ m α :=
    { toFun := v
      map_add' := by
             intro u w
             apply Subtype.ext
             apply Subtype.ext
             apply BoundedHolder.ext
             intro z
             change (v (u+w)).val.val z=(v u).val.val z+(v w).val.val z
             rw [hv,hv,hv]
             simp only [zonalLift,EvenPeriodic2.add_apply,mul_add]
      map_smul' := by
             intro a u
             apply Subtype.ext
             apply Subtype.ext
             apply BoundedHolder.ext
             intro z
             change (v (a • u)).val.val z=a*(v u).val.val z
             rw [hv,hv]
             simp only [zonalLift,EvenPeriodic2.smul_apply]
             ring }
  have hn : ∀ u : EvenPeriodic2 m α,‖f u‖≤C*‖u‖ := by
    intro u
    change ‖v u‖≤C*‖u‖
    exact (d.choose_spec.2 u).choose_spec.2
  exact LinearMap.mkContinuous (𝕜:=ℝ) (𝕜₂:=ℝ) (E:=EvenPeriodic2 m α)
    (F:=zonalSubmodule χ m α) (σ:=RingHom.id ℝ) f C hn

theorem zonalLiftCLM_apply (hk : 0<k) (hα : 0<α) (hα₁ : α≤1)
    (u : EvenPeriodic2 m α) (z : P) :
    (zonalLiftCLM χ hk hα hα₁ u).val.val z=χ.toFun z*zonalLift u z :=
  ((exists_zonalLiftHolder (m:=m) χ hk hα hα₁).choose_spec.2 u).choose_spec.1 z

theorem zonalLiftCLM_injective (hk : 0<k) (hα : 0<α) (hα₁ : α≤1) :
    Function.Injective (zonalLiftCLM (m:=m) χ hk hα hα₁) := by
  intro u v h
  apply EvenPeriodic2.ext
  intro z
  have he := congrArg (fun w : zonalSubmodule χ m α=>w.val.val (angularCircle i j k⁻¹ 1 z)) h
  rw [zonalLiftCLM_apply χ,zonalLiftCLM_apply χ,χ.one (angularCircle_mem_sphereProduct hk z),one_mul,one_mul,
    angularCircle_restrict_all hα hα₁ (inv_pos.mpr hk) zero_lt_one,
    angularCircle_restrict_all hα hα₁ (inv_pos.mpr hk) zero_lt_one] at he
  exact he

end SphereProductHolder

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
