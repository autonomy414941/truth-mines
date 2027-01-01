/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductHolder

/-! # Restriction, radial extension and equivalent Hölder norms -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Function
open scoped NNReal ContDiff Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0} {k : ℝ}

/-- Bounded smooth composition with the radial projection localized
away from the two origins. The input need not be radial or zonal. -/
theorem exists_radialCutoffBound (m : ℕ) (α : ℝ≥0) (hα : α≤1)
    (k : ℝ) {χ : AngularAmbient i j→ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ⊆nonzeroProduct) :
    ∃ C : ℝ,0≤C ∧ ∀ u : BoundedHolder (AngularAmbient i j) ℝ m α,
      ∃ v : BoundedHolder (AngularAmbient i j) ℝ m α,
        (∀ z,v z=χ z*u (sphereRadialProjection k z)) ∧ ‖v‖≤C*‖u‖ := by
  obtain ⟨φ,hφ,hφc,hφeq⟩ := exists_compact_smooth_extension hc nonzeroProduct_open hs
    (fun _ hz=>sphereRadialProjection_smooth k hz)
  obtain ⟨B,hB,hB'⟩ := exists_compactMap_Holder_bound (G:=ℝ) m α hα hφ hφc
  let b : BoundedHolder (AngularAmbient i j) ℝ m α :=
    BoundedHolder.ofFun χ (hasBoundedHolder_of_compactSupport hα hχ hc)
  have hb : ∀ z,b z=χ z := fun z=>congrFun (BoundedHolder.coe_ofFun _ _) z
  refine ⟨4*2^m*‖b‖*B,by positivity,?_⟩
  intro u
  obtain ⟨w,hw,hwn⟩ := hB' u
  refine ⟨BoundedHolder.mulHolder hα b w,?_ ,?_⟩
  · intro z
    rw [BoundedHolder.mulHolder_apply,hb,congrFun hw z,Function.comp_apply]
    by_cases hz : z∈tsupport χ
    · rw [(hφeq z hz).eq_of_nhds]
    · rw [notMem_support.mp fun h=>hz (subset_closure h),zero_mul,zero_mul]
  · exact (BoundedHolder.norm_mulHolder_le hα b w).trans
      ((mul_le_mul_of_nonneg_left hwn (by positivity)).trans_eq (by ring))

/-- Continuous linear cutoff radialization of ambient Hölder functions. -/
def radialCutoffCLM (hα : α≤1) (k : ℝ) {χ : AngularAmbient i j→ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆nonzeroProduct) :
    BoundedHolder (AngularAmbient i j) ℝ m α →L[ℝ] BoundedHolder (AngularAmbient i j) ℝ m α := by
  classical
  let d := exists_radialCutoffBound m α hα k hχ hc hs
  let C := d.choose
  have hC := d.choose_spec.2
  let v := fun u=>(hC u).choose
  have hv (u z) : v u z=χ z*u (sphereRadialProjection k z) :=
    (hC u).choose_spec.1 z
  exact ({ toFun := v
           map_add' := by intro u w; ext z; simp only [hv,BoundedHolder.add_apply,mul_add]
           map_smul' := by intro r u; ext z; simp only [hv,BoundedHolder.smul_apply,smul_eq_mul,RingHom.id_apply]; ring
         } : BoundedHolder (AngularAmbient i j) ℝ m α →ₗ[ℝ] _).mkContinuous C
    (fun u=>(hC u).choose_spec.2)

@[simp] theorem radialCutoffCLM_apply (hα : α≤1) (k : ℝ) {χ : AngularAmbient i j→ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ⊆nonzeroProduct)
    (u : BoundedHolder (AngularAmbient i j) ℝ m α) (z : AngularAmbient i j) :
    radialCutoffCLM hα k hχ hc hs u z=χ z*u (sphereRadialProjection k z) :=
  ((exists_radialCutoffBound m α hα k hχ hc hs).choose_spec.2 u).choose_spec.1 z

namespace SphereProductHolder

variable {χ ψ : SphereProductCutoff i j k}

/-- The actual function on the compact sphere product. -/
def restrict (u : SphereProductHolder χ m α) : sphereProduct (i:=i) (j:=j) k→ℝ :=
  fun z=>u.val z.val

theorem radial_formula (u : SphereProductHolder χ m α) (z : AngularAmbient i j) :
    u.val z=χ.toFun z*u.val (sphereRadialProjection k z) := u.property z

theorem restrict_injective (hk : 0<k) :
    Injective (restrict : SphereProductHolder χ m α→_) := by
  intro u v h
  apply Subtype.ext
  ext z
  rw [radial_formula u z,radial_formula v z]
  by_cases hz : z∈tsupport χ.toFun
  · congr 1
    exact congrFun h (⟨sphereRadialProjection k z,sphereRadialProjection_mem hk (χ.nonzero hz)⟩ :
      sphereProduct k)
  · rw [χ.zero_off hz,zero_mul,zero_mul]

/-- The cutoff radial extension of an actual function on the sphere
product. Its values at the two excluded origins are identically zero. -/
def extend (hk : 0<k) (χ : SphereProductCutoff i j k) (f : sphereProduct (i:=i) (j:=j) k→ℝ) :
    AngularAmbient i j→ℝ := by
  classical
  exact fun z=>if hz : z∈nonzeroProduct then χ.toFun z*f ⟨sphereRadialProjection k z,
    sphereRadialProjection_mem hk hz⟩ else 0

theorem extend_on (hk : 0<k) (χ : SphereProductCutoff i j k)
    (f : sphereProduct (i:=i) (j:=j) k→ℝ) (z : sphereProduct (i:=i) (j:=j) k) :
    extend hk χ f z.val=f z := by
  rw [extend,dite_eq_left (sphereProduct_subset_nonzero hk z.property),χ.one z.property,one_mul]
  congr 1
  exact Subtype.ext (sphereRadialProjection_fixed hk z.property)

theorem extend_restrict (hk : 0<k) (u : SphereProductHolder χ m α) :
    extend hk χ (restrict u)=(u.val : AngularAmbient i j→ℝ) := by
  funext z
  by_cases h : z∈nonzeroProduct
  · rw [extend,dite_eq_left h,radial_formula u z]
    rfl
  · rw [extend,dite_eq_right h,radial_formula u z,χ.zero_off (fun hz=>h (χ.nonzero hz)),zero_mul]

/-- Characterization using the actual function on the sphere product,
with no differentiability assumed in the restriction direction. -/
theorem exists_restrict_iff (hk : 0<k) (χ : SphereProductCutoff i j k)
    (f : sphereProduct (i:=i) (j:=j) k→ℝ) :
    (∃ u : SphereProductHolder χ m α,restrict u=f) ↔
    HasBoundedHolder m α (extend hk χ f) := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [extend_restrict hk]
    exact u.val.hasBoundedHolder
  · intro h
    let u := BoundedHolder.ofFun (extend hk χ f) h
    have hu (z) : u z=extend hk χ f z := congrFun (BoundedHolder.coe_ofFun _ _) z
    have hm : u∈χ.holderSubmodule m α := by
      intro z
      rw [hu,hu]
      by_cases hz : z∈nonzeroProduct
      · rw [extend,dite_eq_left hz]
        rw [extend_on hk χ f ⟨sphereRadialProjection k z,sphereRadialProjection_mem hk hz⟩]
      · rw [extend,dite_eq_right hz,χ.zero_off (fun hs=>hz (χ.nonzero hs)),zero_mul]
    exact ⟨⟨u,hm⟩,funext fun z=>(hu z).trans (extend_on hk χ f z)⟩

/-- Change of cutoff for the same actual sphere-product function. -/
def changeCutoffCLM (hk : 0<k) (hα : α≤1) (χ ψ : SphereProductCutoff i j k) :
    SphereProductHolder χ m α →L[ℝ] SphereProductHolder ψ m α := by
  let R := radialCutoffCLM (m:=m) hα k ψ.smooth ψ.compact ψ.nonzero
  apply (R.comp (χ.holderSubmodule m α).subtypeL).codRestrict
  intro u z
  change R u.val z=ψ.toFun z*R u.val (sphereRadialProjection k z)
  dsimp only [R]
  simp only [radialCutoffCLM_apply]
  by_cases hz : z∈nonzeroProduct
  · have hp := sphereRadialProjection_mem hk hz
    rw [sphereRadialProjection_fixed hk hp,ψ.one hp,one_mul]
  · rw [ψ.zero_off (fun hs=>hz (ψ.nonzero hs)),zero_mul,zero_mul]

theorem changeCutoffCLM_restrict (hk : 0<k) (hα : α≤1)
    (u : SphereProductHolder χ m α) :
    restrict (changeCutoffCLM hk hα χ ψ u)=restrict u := by
  funext z
  change radialCutoffCLM hα k ψ.smooth ψ.compact ψ.nonzero u.val z.val=u.val z.val
  rw [radialCutoffCLM_apply,ψ.one z.property,sphereRadialProjection_fixed hk z.property,one_mul]

theorem changeCutoffCLM_inverse (hk : 0<k) (hα : α≤1)
    (χ ψ : SphereProductCutoff i j k) (u : SphereProductHolder χ m α) :
    changeCutoffCLM hk hα ψ χ (changeCutoffCLM hk hα χ ψ u)=u := by
  apply restrict_injective hk
  rw [changeCutoffCLM_restrict,changeCutoffCLM_restrict]

/-- Independence of cutoff as a genuine continuous linear equivalence
fixing the underlying sphere-product functions. -/
def changeCutoffEquiv (hk : 0<k) (hα : α≤1) (χ ψ : SphereProductCutoff i j k) :
    SphereProductHolder χ m α ≃L[ℝ] SphereProductHolder ψ m α :=
  { toLinearEquiv :=
      { (changeCutoffCLM (m:=m) (α:=α) hk hα χ ψ).toLinearMap with
        invFun := changeCutoffCLM hk hα ψ χ
        left_inv := changeCutoffCLM_inverse hk hα χ ψ
        right_inv := changeCutoffCLM_inverse hk hα ψ χ }
    continuous_toFun := (changeCutoffCLM hk hα χ ψ).continuous
    continuous_invFun := (changeCutoffCLM hk hα ψ χ).continuous }

end SphereProductHolder

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
