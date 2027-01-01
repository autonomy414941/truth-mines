/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.ZonalCutoffs
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
public import TruthMines.Core.Analysis.HolderSpaces.Product
public import TruthMines.Core.Analysis.HolderSpaces.LocalBounds

/-! # Big Hölder functions on the actual product of round spheres

An embedded realization by the degree-zero radial extension, localized
by a smooth cutoff equal to one near the sphere product. The underlying
functions are arbitrary functions on the sphere product, not zonal
functions. Different such choices give equivalent complete norms.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Function
open scoped NNReal ContDiff Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0} {k : ℝ}

theorem sphereProduct_norms (hk : 0<k) {z : AngularAmbient i j}
    (hz : z∈sphereProduct k) : ‖z.fst‖=k⁻¹ ∧ ‖z.snd‖=1 := by
  have hx : k^2*‖z.fst‖^2=1 := hz.1
  have hy : ‖z.snd‖^2=1 := hz.2
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hk.le)).1
    rw [inv_pow,← one_div]
    exact (eq_div_iff (pow_ne_zero _ hk.ne')).2 (by simpa [mul_comm] using hx)
  · exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hy)

theorem sphereProduct_subset_nonzero (hk : 0<k) :
    sphereProduct (i:=i) (j:=j) k⊆nonzeroProduct := by
  intro z hz
  have h := sphereProduct_norms hk hz
  exact ⟨norm_ne_zero_iff.mp (h.1.trans_ne (inv_ne_zero hk.ne')),
    norm_ne_zero_iff.mp (h.2.trans_ne one_ne_zero)⟩

/-- Radial projection onto the two actual spheres. -/
def sphereRadialProjection (k : ℝ) (z : AngularAmbient i j) : AngularAmbient i j :=
  WithLp.toLp 2 ((k⁻¹ * ‖z.fst‖⁻¹) • z.fst, ‖z.snd‖⁻¹ • z.snd)

theorem sphereRadialProjection_mem (hk : 0<k) {z : AngularAmbient i j}
    (hz : z∈nonzeroProduct) : sphereRadialProjection k z∈sphereProduct k := by
  have hx : ‖z.fst‖≠0 := norm_ne_zero_iff.mpr hz.1
  have hy : ‖z.snd‖≠0 := norm_ne_zero_iff.mpr hz.2
  constructor
  · simp only [radialQX,sphereRadialProjection,WithLp.toLp_fst,norm_smul,
      Real.norm_of_nonneg (show 0≤k⁻¹*‖z.fst‖⁻¹ by positivity)]
    field_simp
  · simp only [radialQY,sphereRadialProjection,WithLp.toLp_snd,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z.snd))]
    field_simp

theorem sphereRadialProjection_fixed (hk : 0<k) {z : AngularAmbient i j}
    (hz : z∈sphereProduct k) : sphereRadialProjection k z=z := by
  have h := sphereProduct_norms hk hz
  have h₁ : k⁻¹*‖z.fst‖⁻¹=1 := by rw [h.1,inv_inv]; exact inv_mul_cancel₀ hk.ne'
  have h₂ : ‖z.snd‖⁻¹=1 := by rw [h.2,inv_one]
  simp only [sphereRadialProjection,h₁,h₂,one_smul]
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  exact Prod.ext rfl rfl

theorem sphereRadialProjection_smooth (k : ℝ) {z : AngularAmbient i j}
    (hz : z∈nonzeroProduct) : ContDiffAt ℝ ∞ (sphereRadialProjection k) z := by
  let A := WithLp.fstL 2 ℝ (ZonalSpace (ZonalRadialSpace i)) (ZonalSpace (ZonalRadialSpace j))
  let B := WithLp.sndL 2 ℝ (ZonalSpace (ZonalRadialSpace i)) (ZonalSpace (ZonalRadialSpace j))
  have hA : ContDiffAt ℝ ∞ (fun w : AngularAmbient i j=>‖w.fst‖) z :=
    (contDiffAt_norm ℝ hz.1).comp z A.contDiff.contDiffAt
  have hB : ContDiffAt ℝ ∞ (fun w : AngularAmbient i j=>‖w.snd‖) z :=
    (contDiffAt_norm ℝ hz.2).comp z B.contDiff.contDiffAt
  have h₁ : ContDiffAt ℝ ∞ (fun w : AngularAmbient i j=>(k⁻¹*‖w.fst‖⁻¹) • w.fst) z :=
    (contDiffAt_const.mul (hA.inv (norm_ne_zero_iff.mpr hz.1))).smul A.contDiff.contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun w : AngularAmbient i j=>‖w.snd‖⁻¹ • w.snd) z :=
    (hB.inv (norm_ne_zero_iff.mpr hz.2)).smul B.contDiff.contDiffAt
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.contDiff.contDiffAt.comp z (h₁.prodMk h₂)

/-- A genuine compactly supported smooth cutoff, fixed to one in a full
neighborhood of the sphere product. -/
structure SphereProductCutoff (i j : ℕ) (k : ℝ) where
  toFun : AngularAmbient i j→ℝ
  smooth : ContDiff ℝ ∞ toFun
  compact : HasCompactSupport toFun
  nonzero : tsupport toFun⊆nonzeroProduct
  one_near : ∀ z∈sphereProduct k,toFun=ᶠ[𝓝 z] fun _=>1

theorem exists_sphereProductCutoff (i j : ℕ) {k : ℝ} (hk : 0<k) :
    Nonempty (SphereProductCutoff i j k) := by
  obtain ⟨χ,hχ,hc,hs,ho⟩ := exists_compact_neighborhood_cutoff
    (sphereProduct_compact (i:=i) (j:=j) hk) nonzeroProduct_open (sphereProduct_subset_nonzero hk)
  exact ⟨⟨χ,hχ,hc,hs,ho⟩⟩

namespace SphereProductCutoff

theorem one (χ : SphereProductCutoff i j k) {z : AngularAmbient i j}
    (hz : z∈sphereProduct k) : χ.toFun z=1 := (χ.one_near z hz).eq_of_nhds

theorem zero_off (χ : SphereProductCutoff i j k) {z : AngularAmbient i j}
    (hz : z∉tsupport χ.toFun) : χ.toFun z=0 :=
  notMem_support.mp fun h=>hz (subset_closure h)

/-- Closed subspace of genuine ambient big Hölder functions satisfying
the exact radial extension formula. -/
def holderSubmodule (χ : SphereProductCutoff i j k) (m : ℕ) (α : ℝ≥0) :
    Submodule ℝ (BoundedHolder (AngularAmbient i j) ℝ m α) where
  carrier := {u | ∀ z,u z=χ.toFun z*u (sphereRadialProjection k z)}
  zero_mem' := by intro z; simp
  add_mem' := by
    intro u v hu hv z
    simp only [BoundedHolder.add_apply]
    rw [hu z,hv z,mul_add]
  smul_mem' := by
    intro r u hu z
    simp only [BoundedHolder.smul_apply,smul_eq_mul]
    rw [hu z]
    ring

theorem mem_holderSubmodule (χ : SphereProductCutoff i j k)
    (u : BoundedHolder (AngularAmbient i j) ℝ m α) :
    u∈χ.holderSubmodule m α ↔ ∀ z,u z=χ.toFun z*u (sphereRadialProjection k z) := Iff.rfl

theorem holderSubmodule_closed (χ : SphereProductCutoff i j k) (m : ℕ) (α : ℝ≥0) :
    IsClosed (χ.holderSubmodule m α : Set (BoundedHolder (AngularAmbient i j) ℝ m α)) := by
  change IsClosed {u : BoundedHolder (AngularAmbient i j) ℝ m α |
    ∀ z,u z=χ.toFun z*u (sphereRadialProjection k z)}
  rw [show {u : BoundedHolder (AngularAmbient i j) ℝ m α |
    ∀ z,u z=χ.toFun z*u (sphereRadialProjection k z)} =
    ⋂ z : AngularAmbient i j,{u | u z=χ.toFun z*u (sphereRadialProjection k z)} from by ext u; simp]
  exact isClosed_iInter fun z=>isClosed_eq (BoundedHolder.evalCLM z).continuous
    (continuous_const.mul (BoundedHolder.evalCLM (sphereRadialProjection k z)).continuous)

end SphereProductCutoff

abbrev SphereProductHolder (χ : SphereProductCutoff i j k) (m : ℕ) (α : ℝ≥0) :=
  χ.holderSubmodule m α

instance (χ : SphereProductCutoff i j k) : NormedAddCommGroup (SphereProductHolder χ m α) :=
  Submodule.normedAddCommGroup (𝕜:=ℝ) (χ.holderSubmodule m α)

instance (χ : SphereProductCutoff i j k) : NormedSpace ℝ (SphereProductHolder χ m α) :=
  Submodule.normedSpace (𝕜:=ℝ) (R:=ℝ) (χ.holderSubmodule m α)

instance (χ : SphereProductCutoff i j k) : CompleteSpace (SphereProductHolder χ m α) :=
  (χ.holderSubmodule_closed m α).completeSpace_coe

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
