/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductLaplace

/-! # Intrinsic tangent trace of the homogeneous sphere extension

The two radial directions contribute zero to the Euclidean Hessian
trace. The other directions in an adapted orthonormal basis are the
tangent directions of the actual round product.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Filter Set InnerProductSpace
attribute [local instance] Classical.propDecidable
open scoped NNReal ContDiff Laplacian Topology InnerProductSpace

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0} {k : ℝ}
local notation "P" => AngularAmbient i j

def sphereNormalX (k : ℝ) (z : P) : P := WithLp.toLp 2 (k • z.fst,0)

def sphereNormalY (z : P) : P := WithLp.toLp 2 (0,z.snd)

theorem sphereNormalX_norm (hk : 0<k) {z : P} (hz : z∈sphereProduct k) :
    ‖sphereNormalX k z‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [sphereNormalX,WithLp.toLp_fst,WithLp.toLp_snd,norm_smul,Real.norm_of_nonneg hk.le,
    (sphereProduct_norms hk hz).1,mul_inv_cancel₀ hk.ne',norm_zero,zero_pow (by decide : 2≠0),add_zero]

theorem sphereNormalY_norm (hk : 0<k) {z : P} (hz : z∈sphereProduct k) :
    ‖sphereNormalY z‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [sphereNormalY,(sphereProduct_norms hk hz).2]

theorem sphereNormals_orthogonal (k : ℝ) (z : P) :
    ⟪sphereNormalX k z,sphereNormalY z⟫_ℝ=0 := by
  simp [sphereNormalX,sphereNormalY,WithLp.prod_inner_apply]

theorem exists_sphereAdaptedBasis (hk : 0<k) {z : P} (hz : z∈sphereProduct k) :
    ∃ (s : Finset P) (b : OrthonormalBasis s ℝ P),
      sphereNormalX k z ∈ s ∧ sphereNormalY z ∈ s ∧ ⇑b=((↑) : s→P) := by
  classical
  let U : Set P := {sphereNormalX k z,sphereNormalY z}
  have hU : Orthonormal ℝ ((↑) : U→P) := by
    rw [orthonormal_iff_ite]
    intro a b
    by_cases hab : a=b
    · subst b
      rw [ite_eq_left rfl,real_inner_self_eq_norm_sq]
      rcases a.property with he | he
      · rw [he,sphereNormalX_norm hk hz,one_pow]
      · rw [mem_singleton_iff] at he
        rw [he,sphereNormalY_norm hk hz,one_pow]
    · rw [ite_eq_right hab]
      have hval : a.val≠b.val := fun h=>hab (Subtype.ext h)
      rcases a.property with ha | ha <;> rcases b.property with hb | hb
      · exact False.elim (hval (ha.trans hb.symm))
      · rw [mem_singleton_iff] at hb
        rw [ha,hb,sphereNormals_orthogonal]
      · rw [mem_singleton_iff] at ha
        rw [ha,hb,real_inner_comm,sphereNormals_orthogonal]
      · rw [mem_singleton_iff] at ha hb
        exact False.elim (hval (ha.trans hb.symm))
  obtain ⟨s,b,hs,hb⟩ := hU.exists_orthonormalBasis_extension
  exact ⟨s,b,hs (by simp [U]),hs (by simp [U]),hb⟩

/-- Every basis vector of an adapted basis other than the two radial
vectors is orthogonal to both radial normals, hence tangent. -/
theorem sphereAdaptedBasis_tangent {z : P} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ P) (sx sy s : ι)
    (hx : b sx=sphereNormalX k z) (hy : b sy=sphereNormalY z)
    (hsx : s≠sx) (hsy : s≠sy) :
    ⟪b s,sphereNormalX k z⟫_ℝ=0 ∧ ⟪b s,sphereNormalY z⟫_ℝ=0 := by
  rw [← hx,← hy]
  exact ⟨(orthonormal_iff_ite.mp b.orthonormal s sx).trans (ite_eq_right hsx),
    (orthonormal_iff_ite.mp b.orthonormal s sy).trans (ite_eq_right hsy)⟩

namespace SphereProductHolder

variable {χ : SphereProductCutoff i j k}

theorem homogeneous_normalX_second_zero (hk : 0<k)
    (u : SphereProductHolder χ (m+2) α) {z : P} (hz : z∈sphereProduct k) :
    iteratedFDeriv ℝ 2 (homogeneous u) z (fun _=>sphereNormalX k z)=0 := by
  have hs : ∀ t : ℝ,ambientLine z (sphereNormalX k z) t=productScaleCLM (1+k*t) 1 z := by
    intro t
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    apply Prod.ext
    · change z.fst+t • (k • z.fst)=(1+k*t) • z.fst
      rw [add_smul,one_smul,smul_smul,mul_comm t k]
    · change (ambientLine z (sphereNormalX k z) t).snd=(productScaleCLM (1+k*t) 1 z).snd
      rw [productScaleCLM_snd]
      simp [ambientLine,sphereNormalX]
  have hp : ∀ᶠ t : ℝ in 𝓝 0,0<1+k*t := by
    have h : ContinuousAt (fun t : ℝ=>1+k*t) 0 := continuous_const.add (continuous_const.mul continuous_id) |>.continuousAt
    apply h.preimage_mem_nhds
    exact Ioi_mem_nhds (by simp)
  have hEq : homogeneous u ∘ ambientLine z (sphereNormalX k z) =ᶠ[𝓝 0] fun _=>homogeneous u z := by
    filter_upwards [hp] with t ht
    rw [Function.comp_apply,hs]
    change u.val (sphereRadialProjection k (productScaleCLM (1+k*t) 1 z))=u.val (sphereRadialProjection k z)
    rw [sphereRadialProjection_scale k ht zero_lt_one]
  rw [← ambientLine_second ((homogeneous_smoothAt u (sphereProduct_subset_nonzero hk hz)).of_le (by simp))]
  rw [(hEq.iteratedDeriv 2).eq_of_nhds,iteratedDeriv_const]
  simp

theorem homogeneous_normalY_second_zero (hk : 0<k)
    (u : SphereProductHolder χ (m+2) α) {z : P} (hz : z∈sphereProduct k) :
    iteratedFDeriv ℝ 2 (homogeneous u) z (fun _=>sphereNormalY z)=0 := by
  have hs : ∀ t : ℝ,ambientLine z (sphereNormalY z) t=productScaleCLM 1 (1+t) z := by
    intro t
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    apply Prod.ext
    · change (ambientLine z (sphereNormalY z) t).fst=(productScaleCLM 1 (1+t) z).fst
      rw [productScaleCLM_fst]
      simp [ambientLine,sphereNormalY]
    · change z.snd+t • z.snd=(1+t) • z.snd
      rw [add_smul,one_smul]
  have hp : ∀ᶠ t : ℝ in 𝓝 0,0<1+t := by
    have h : ContinuousAt (fun t : ℝ=>1+t) 0 := (continuous_const.add continuous_id).continuousAt
    apply h.preimage_mem_nhds
    exact Ioi_mem_nhds (by simp)
  have hEq : homogeneous u ∘ ambientLine z (sphereNormalY z) =ᶠ[𝓝 0] fun _=>homogeneous u z := by
    filter_upwards [hp] with t ht
    rw [Function.comp_apply,hs]
    change u.val (sphereRadialProjection k (productScaleCLM 1 (1+t) z))=u.val (sphereRadialProjection k z)
    rw [sphereRadialProjection_scale k zero_lt_one ht]
  rw [← ambientLine_second ((homogeneous_smoothAt u (sphereProduct_subset_nonzero hk hz)).of_le (by simp))]
  rw [(hEq.iteratedDeriv 2).eq_of_nhds,iteratedDeriv_const]
  simp

/-- The ambient trace of the degree-zero extension is independent of
the basis. Any basis vectors that are radial normals contribute zero.
For an adapted tangent-only sum, see `laplaceCLM_adaptedTangentTrace`. -/
theorem laplaceCLM_tangentTrace (hk : 0<k) (hα : α≤1) (ν : ℝ)
    (u : SphereProductHolder χ (m+2) α) {z : P} (hz : z∈sphereProduct k)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ P) :
    (laplaceCLM hk hα χ ν u).val z =
      (∑ s, if (b s=sphereNormalX k z ∨ b s=sphereNormalY z) then 0
        else iteratedFDeriv ℝ 2 (homogeneous u) z (fun _=>b s)) - ν*u.val z := by
  classical
  have hhom := laplaceCLM_homogeneous hk hα ν u (sphereProduct_subset_nonzero hk hz)
  rw [show homogeneous (laplaceCLM hk hα χ ν u) z=(laplaceCLM hk hα χ ν u).val z by
    change (laplaceCLM hk hα χ ν u).val (sphereRadialProjection k z)=(laplaceCLM hk hα χ ν u).val z
    rw [sphereRadialProjection_fixed hk hz]] at hhom
  rw [← hhom,ambientAngular,show k^2*‖z.fst‖^2=1 from hz.1,show ‖z.snd‖^2=1 from hz.2,one_mul,one_mul,← angularLap_sum]
  have htrace := laplacian_eq_iteratedFDeriv_orthonormalBasis (homogeneous u) b
  rw [htrace]
  have hval : homogeneous u z=u.val z := by
    change u.val (sphereRadialProjection k z)=u.val z
    rw [sphereRadialProjection_fixed hk hz]
  rw [hval]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  have heFun : (![b s,b s] : Fin 2→P)=fun _=>b s := by funext t; fin_cases t <;> rfl
  rw [heFun]
  split
  · rename_i he
    rcases he with hx | hy
    · rw [hx,homogeneous_normalX_second_zero hk u hz]
    · rw [hy,homogeneous_normalY_second_zero hk u hz]
  · rfl

/-- In an adapted basis the sum runs exactly over tangent directions:
each summand is orthogonal to both radial normals. Such bases exist by
`exists_sphereAdaptedBasis`. -/
theorem laplaceCLM_adaptedTangentTrace (hk : 0<k) (hα : α≤1) (ν : ℝ)
    (u : SphereProductHolder χ (m+2) α) {z : P} (hz : z∈sphereProduct k)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ P) (sx sy : ι)
    (hx : b sx=sphereNormalX k z) (hy : b sy=sphereNormalY z) :
    (∀ s∈Finset.univ.filter (fun s=>s≠sx ∧ s≠sy),
      ⟪b s,sphereNormalX k z⟫_ℝ=0 ∧ ⟪b s,sphereNormalY z⟫_ℝ=0) ∧
      (laplaceCLM hk hα χ ν u).val z =
      (∑ s ∈ Finset.univ.filter (fun s=>s≠sx ∧ s≠sy),
        iteratedFDeriv ℝ 2 (homogeneous u) z (fun _=>b s)) - ν*u.val z := by
  classical
  refine ⟨?_,?_⟩
  · intro s hs
    have he := (Finset.mem_filter.mp hs).2
    exact sphereAdaptedBasis_tangent b sx sy s hx hy he.1 he.2
  · rw [laplaceCLM_tangentTrace hk hα ν u hz b, Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    have hbi : Function.Injective b := b.orthonormal.linearIndependent.injective
    by_cases hsx : s=sx
    · subst s
      simp [hx]
    · by_cases hsy : s=sy
      · subst s
        simp [hy]
      · have hX : b s≠sphereNormalX k z := fun h=>hsx (hbi (h.trans hx.symm))
        have hY : b s≠sphereNormalY z := fun h=>hsy (hbi (h.trans hy.symm))
        simp [hsx,hsy,hX,hY]

end SphereProductHolder
end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
