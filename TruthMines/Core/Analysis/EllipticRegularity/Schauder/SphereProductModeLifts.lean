/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductModeSpace
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductMaximum
import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductZonalOperator

/-! # Lifting the finite power spaces and their invariant operator

All modes possess genuine smooth radial extensions in every Hölder
order. On the actual sphere their shifted Laplacian is the computed
finite combination of modes of no larger total degree.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

open Set Filter Function InnerProductSpace Submodule
open scoped NNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {k : ℝ} {α : ℝ≥0}
local notation "P" => AngularAmbient i j
local notation "X" => ZonalSpace (ZonalRadialSpace i)
local notation "Y" => ZonalSpace (ZonalRadialSpace j)
local notation "S" => sphereProduct (i:=i) (j:=j) k
local notation "PS" => spherePowerSpace (i:=i) (j:=j) (k:=k)

private theorem unitPower_scale {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a x : ZonalSpace V) (n : ℕ) {t : ℝ} (ht : 0<t) :
    unitPower a n (t • x)=unitPower a n x := by
  by_cases hx : x=0
  · simp [hx]
  · unfold unitPower
    rw [real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht.le]
    congr 1
    field_simp [ht.ne',norm_ne_zero_iff.mpr hx]

private theorem roundPowerMode_projection (hk : 0<k) (a : X) (b : Y) (p q : ℕ)
    (z : P) (hz : z∈nonzeroProduct) :
    roundPowerMode a b p q (sphereRadialProjection k z)=roundPowerMode a b p q z := by
  unfold roundPowerMode sphereRadialProjection
  simp only [WithLp.toLp_fst,WithLp.toLp_snd]
  rw [unitPower_scale _ _ _ (mul_pos (inv_pos.mpr hk) (inv_pos.mpr (norm_pos_iff.mpr hz.1))),
    unitPower_scale _ _ _ (inv_pos.mpr (norm_pos_iff.mpr hz.2))]

namespace SphereProductHolder

variable {χ : SphereProductCutoff i j k}

/-- Restriction as a linear map into the actual algebra of continuous
sphere functions. -/
def restrictLinear (χ : SphereProductCutoff i j k) (m : ℕ) (α : ℝ≥0) :
    SphereProductHolder χ m α→ₗ[ℝ] C(S,ℝ) where
  toFun u := ⟨restrict u,u.val.contDiff.continuous.comp continuous_subtype_val⟩
  map_add' u v := by ext z; rfl
  map_smul' r u := by ext z; rfl

theorem restrictLinear_injective (hk : 0<k) :
    Injective (restrictLinear χ m α) := by
  intro u v h
  apply restrict_injective hk
  funext z
  exact congrArg (fun f : C(S,ℝ)=>f z) h

private theorem modeCutoff_smooth (χ : SphereProductCutoff i j k)
    (a : X) (b : Y) (p q : ℕ) :
    ContDiff ℝ ∞ (fun z=>χ.toFun z*roundPowerMode a b p q z) := by
  apply contDiff_iff_contDiffAt.2
  intro z
  by_cases hz : z∈nonzeroProduct
  · exact χ.smooth.contDiffAt.mul (roundPowerMode_smooth a b p q hz)
  · have hn : (tsupport χ.toFun)ᶜ∈𝓝 z :=
      isClosed_closure.isOpen_compl.mem_nhds (fun h=>hz (χ.nonzero h))
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hn] with w hw
    rw [χ.zero_off hw,zero_mul]

/-- The cutoff radial extension of a single arbitrary-direction mode
is a genuine element of the sphere Hölder space at every finite order. -/
@[no_expose] def powerModeHolder (hk : 0<k) (hα : α≤1) (χ : SphereProductCutoff i j k)
    (m : ℕ) (a : X) (b : Y) (p q : ℕ) : SphereProductHolder χ m α := by
  let f : P→ℝ := fun z=>χ.toFun z*roundPowerMode a b p q z
  let v : BoundedHolder P ℝ m α := BoundedHolder.ofFun f (hasBoundedHolder_of_compactSupport hα
    (modeCutoff_smooth χ a b p q) χ.compact.mul_right)
  have hv (z : P) : v z=f z := congrFun (BoundedHolder.coe_ofFun _ _) z
  refine ⟨v,?_⟩
  intro z
  rw [hv,hv]
  by_cases hz : z∈nonzeroProduct
  · change χ.toFun z*roundPowerMode a b p q z =
      χ.toFun z*(χ.toFun (sphereRadialProjection k z)*roundPowerMode a b p q (sphereRadialProjection k z))
    rw [χ.one (sphereRadialProjection_mem hk hz),one_mul,roundPowerMode_projection hk a b p q z hz]
  · have hn : χ.toFun z=0 := χ.zero_off (fun h=>hz (χ.nonzero h))
    dsimp only [f]
    rw [hn,zero_mul,zero_mul]

theorem powerModeHolder_apply (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (m : ℕ) (a : X) (b : Y) (p q : ℕ) (z : P) :
    (powerModeHolder hk hα χ m a b p q).val z=χ.toFun z*roundPowerMode a b p q z :=
  by
    unfold powerModeHolder
    exact congrFun (BoundedHolder.coe_ofFun _ (hasBoundedHolder_of_compactSupport (m:=m) hα
      (modeCutoff_smooth χ a b p q) χ.compact.mul_right)) z

theorem restrictLinear_powerMode (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (m : ℕ) (a : X) (b : Y) (p q : ℕ) :
    restrictLinear χ m α (powerModeHolder hk hα χ m a b p q)=spherePowerMode a b p q := by
  ext z
  change (powerModeHolder hk hα χ m a b p q).val z.val=spherePowerMode a b p q z
  rw [powerModeHolder_apply,χ.one z.property,one_mul,spherePowerMode_apply hk]

theorem restrictLinear_laplaceMode (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (m : ℕ) (ν : ℝ) (a : X) (b : Y)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (p q : ℕ) :
    restrictLinear χ m α (laplaceCLM hk hα χ ν (powerModeHolder hk hα χ (m+2) a b p q)) =
      (k^2*(p:ℝ)*((p:ℝ)-1)) • spherePowerMode a b (p-2) q +
      ((q:ℝ)*((q:ℝ)-1)) • spherePowerMode a b p (q-2) -
      (k^2*(p:ℝ)*((p:ℝ)+i)+(q:ℝ)*((q:ℝ)+j)+ν) • spherePowerMode a b p q := by
  ext z
  let u : SphereProductHolder χ (m+2) α := powerModeHolder hk hα χ (m+2) a b p q
  change (laplaceCLM hk hα χ ν u).val z.val =
    (k^2*(p:ℝ)*((p:ℝ)-1))*spherePowerMode a b (p-2) q z +
    ((q:ℝ)*((q:ℝ)-1))*spherePowerMode a b p (q-2) z -
    (k^2*(p:ℝ)*((p:ℝ)+i)+(q:ℝ)*((q:ℝ)+j)+ν)*spherePowerMode a b p q z
  have he : (u.val:P→ℝ)=ᶠ[𝓝 z.val] roundPowerMode a b p q := by
    filter_upwards [χ.one_near z.val z.property] with w hw
    rw [show u.val w=χ.toFun w*roundPowerMode a b p q w from powerModeHolder_apply hk hα χ _ _ _ _ _ _,hw,one_mul]
  have h2 := (he.iteratedFDeriv ℝ 2).eq_of_nhds
  rw [laplaceCLM_at_sphere χ hk hα ν u z.property]
  have hA : ambientAngular k ν u.val z.val=ambientAngular k ν (roundPowerMode a b p q) z.val := by
    unfold ambientAngular angularLapX angularLapY
    rw [h2,he.eq_of_nhds]
  rw [hA,roundPowerMode_operator k ν a b ha hb p q (sphereProduct_subset_nonzero hk z.property)]
  simp only [spherePowerMode_apply hk]

/-- Every finite power space is in the range of the actual restriction
at every order. -/
theorem powerSpace_le_range (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (m N : ℕ) : PS N≤(restrictLinear χ m α).range := by
  apply span_le.mpr
  rintro v ⟨a,b,p,q,ha,hb,h,rfl⟩
  exact ⟨powerModeHolder hk hα χ m a b p q,restrictLinear_powerMode hk hα χ m a b p q⟩

/-- The unique genuine Hölder lift on the finite power space. -/
@[no_expose] def liftPowerSpace (hk : 0<k) (hα : α≤1) (χ : SphereProductCutoff i j k)
    (m N : ℕ) : PS N→ₗ[ℝ] SphereProductHolder χ m α :=
  (LinearEquiv.ofInjective (restrictLinear χ m α) (restrictLinear_injective hk)).symm.toLinearMap.comp
    (Submodule.inclusion (powerSpace_le_range hk hα χ m N))

theorem restrict_liftPowerSpace (hk : 0<k) (hα : α≤1)
    (χ : SphereProductCutoff i j k) (m N : ℕ) (v : PS N) :
    restrictLinear χ m α (liftPowerSpace hk hα χ m N v)=v.val := by
  let e := LinearEquiv.ofInjective (restrictLinear χ m α) (restrictLinear_injective hk)
  exact congrArg Subtype.val (e.apply_symm_apply (Submodule.inclusion (powerSpace_le_range hk hα χ m N) v))

end SphereProductHolder

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
