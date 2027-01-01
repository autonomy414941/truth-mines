/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductExtension
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.ZonalCutoffEquation
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # The true Laplace operator on a product of round spheres

On the sphere product the Euclidean Laplacian of a separate degree-zero
radial extension equals the sphere-product Laplace--Beltrami operator.
We implement the homogeneous extension formula and verify its value
on the entire regular radial region by the actual second derivatives.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

open Set Filter Function InnerProductSpace
open scoped NNReal ContDiff Topology Laplacian

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0} {k : ℝ}
local notation "P" => AngularAmbient i j
local notation "X" => ZonalSpace (ZonalRadialSpace i)
local notation "Y" => ZonalSpace (ZonalRadialSpace j)

def productScaleCLM (a b : ℝ) : P→L[ℝ] P :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
    ((a • WithLp.fstL 2 ℝ X Y).prod (b • WithLp.sndL 2 ℝ X Y))

@[simp] theorem productScaleCLM_fst (a b : ℝ) (z : P) :
    (productScaleCLM a b z).fst=a • z.fst := rfl

@[simp] theorem productScaleCLM_snd (a b : ℝ) (z : P) :
    (productScaleCLM a b z).snd=b • z.snd := rfl

theorem sphereRadialProjection_scale (k : ℝ) {a b : ℝ} (ha : 0<a) (hb : 0<b) (z : P) :
    sphereRadialProjection k (productScaleCLM a b z)=sphereRadialProjection k z := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).injective
  apply Prod.ext
  · change (k⁻¹ * ‖(productScaleCLM a b z).fst‖⁻¹) • (productScaleCLM a b z).fst =
      (k⁻¹*‖z.fst‖⁻¹) • z.fst
    rw [productScaleCLM_fst,norm_smul,Real.norm_of_nonneg ha.le,mul_inv,smul_smul]
    congr 1
    field_simp [ha.ne']
  · change ‖(productScaleCLM a b z).snd‖⁻¹ • (productScaleCLM a b z).snd=‖z.snd‖⁻¹ • z.snd
    rw [productScaleCLM_snd,norm_smul,Real.norm_of_nonneg hb.le,mul_inv,smul_smul]
    congr 1
    field_simp [hb.ne']

theorem productScaleCLM_leftBasis (a b : ℝ) (s : Unit ⊕ Fin (i+1)) :
    productScaleCLM a b (angularLeftBasis i j s)=a • angularLeftBasis i j s := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).injective
  exact Prod.ext rfl (by change b • (0:Y)=a • (0:Y); simp)

theorem productScaleCLM_rightBasis (a b : ℝ) (s : Unit ⊕ Fin (j+1)) :
    productScaleCLM a b (angularRightBasis i j s)=b • angularRightBasis i j s := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).injective
  exact Prod.ext (by change a • (0:X)=b • (0:X); simp) rfl

private theorem angularLapX_scale (u : BoundedHolder P ℝ (m+2) α) (a b : ℝ) (z : P) :
    angularLapX ((u:P→ℝ) ∘ productScaleCLM a b) z =
      a^2*angularLapX u (productScaleCLM a b z) := by
  rw [angularLapX,angularLapX,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [(productScaleCLM (i:=i) (j:=j) a b).iteratedFDeriv_comp_right u.contDiff z (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,productScaleCLM_leftBasis,
    ContinuousMultilinearMap.map_smul_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

private theorem angularLapY_scale (u : BoundedHolder P ℝ (m+2) α) (a b : ℝ) (z : P) :
    angularLapY ((u:P→ℝ) ∘ productScaleCLM a b) z =
      b^2*angularLapY u (productScaleCLM a b z) := by
  rw [angularLapY,angularLapY,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [(productScaleCLM (i:=i) (j:=j) a b).iteratedFDeriv_comp_right u.contDiff z (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,productScaleCLM_rightBasis,
    ContinuousMultilinearMap.map_smul_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

namespace SphereProductHolder

variable {χ : SphereProductCutoff i j k}

/-- Actual separate homogeneous extension of the sphere function. -/
def homogeneous (u : SphereProductHolder χ m α) : P→ℝ :=
  (u.val:P→ℝ) ∘ sphereRadialProjection k

theorem homogeneous_smoothAt (u : SphereProductHolder χ m α) {z : P}
    (hz : z∈nonzeroProduct) : ContDiffAt ℝ m (homogeneous u) z :=
  u.val.contDiff.contDiffAt.comp z ((sphereRadialProjection_smooth k hz).of_le (by simp))

theorem homogeneous_germ_scale (hk : 0<k) (u : SphereProductHolder χ m α)
    {z : P} (hz : z∈nonzeroProduct) :
    homogeneous u =ᶠ[𝓝 z] (u.val:P→ℝ) ∘
      productScaleCLM (k⁻¹*‖z.fst‖⁻¹) ‖z.snd‖⁻¹ := by
  let a := k⁻¹*‖z.fst‖⁻¹
  let b := ‖z.snd‖⁻¹
  have ha : 0<a := mul_pos (inv_pos.mpr hk) (inv_pos.mpr (norm_pos_iff.mpr hz.1))
  have hb : 0<b := inv_pos.mpr (norm_pos_iff.mpr hz.2)
  let A : P→L[ℝ] P := productScaleCLM a b
  have hAz : A z=sphereRadialProjection k z := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).injective
    exact Prod.ext rfl rfl
  have hp : A z∈sphereProduct k := hAz ▸ sphereRadialProjection_mem hk hz
  have he := A.continuous.continuousAt.tendsto.eventually (χ.one_near _ hp)
  filter_upwards [he] with w hw
  change u.val (sphereRadialProjection k w)=u.val (A w)
  rw [radial_formula u (A w),show χ.toFun (A w)=1 from hw,one_mul,
    show sphereRadialProjection k (A w)=sphereRadialProjection k w from sphereRadialProjection_scale k ha hb w]

/-- The actual ambient shifted Laplacian on the regular radial region,
expressed as the genuine Laplacian at the radial projection point. -/
theorem homogeneous_angularLaplace (hk : 0<k) (hα : α≤1) (ν : ℝ)
    (u : SphereProductHolder χ (m+2) α) {z : P} (hz : z∈nonzeroProduct) :
    ambientAngular k ν (homogeneous u) z =
      -(shiftedLaplaceCLM ν hα u.val (sphereRadialProjection k z)) := by
  let a := k⁻¹*‖z.fst‖⁻¹
  let b := ‖z.snd‖⁻¹
  let A : P→L[ℝ] P := productScaleCLM a b
  have hAz : A z=sphereRadialProjection k z := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).injective
    exact Prod.ext rfl rfl
  have hd := ((homogeneous_germ_scale hk u hz).iteratedFDeriv ℝ 2).eq_of_nhds
  have hx : angularLapX (homogeneous u) z=a^2*angularLapX u.val (A z) := by
    unfold angularLapX
    rw [hd]
    exact angularLapX_scale u.val a b z
  have hy : angularLapY (homogeneous u) z=b^2*angularLapY u.val (A z) := by
    unfold angularLapY
    rw [hd]
    exact angularLapY_scale u.val a b z
  have ha : k^2*‖z.fst‖^2*a^2=1 := by
    dsimp [a]
    field_simp [hk.ne',norm_ne_zero_iff.mpr hz.1]
  have hb : ‖z.snd‖^2*b^2=1 := by
    dsimp [b]
    field_simp [norm_ne_zero_iff.mpr hz.2]
  rw [ambientAngular,hx,hy,shiftedLaplaceCLM_apply,angularLap_sum,hAz]
  change k^2*‖z.fst‖^2*(a^2*angularLapX u.val _)+‖z.snd‖^2*(b^2*angularLapY u.val _)-
    ν*u.val (sphereRadialProjection k z)=_
  rw [← mul_assoc,ha,one_mul,← mul_assoc,hb,one_mul]
  simp [smul_eq_mul]

/-- Shifted Laplace--Beltrami on the actual round sphere product. Its
output is again the exact cutoff radial extension of a sphere function. -/
def laplaceCLM (hk : 0<k) (hα : α≤1) (χ : SphereProductCutoff i j k) (ν : ℝ) :
    SphereProductHolder χ (m+2) α →L[ℝ] SphereProductHolder χ m α := by
  let R := radialCutoffCLM (m:=m) hα k χ.smooth χ.compact χ.nonzero
  let S : BoundedHolder P ℝ (m+2) α →L[ℝ] BoundedHolder P ℝ m α := shiftedLaplaceCLM ν hα
  let L := -S
  apply (R.comp (L.comp (χ.holderSubmodule (m+2) α).subtypeL)).codRestrict
  intro u z
  change R (L u.val) z =
    χ.toFun z*R (L u.val) (sphereRadialProjection k z)
  dsimp only [R]
  simp only [radialCutoffCLM_apply]
  by_cases hz : z∈nonzeroProduct
  · have hp := sphereRadialProjection_mem hk hz
    rw [sphereRadialProjection_fixed hk hp,χ.one hp,one_mul]
  · rw [χ.zero_off (fun hs=>hz (χ.nonzero hs)),zero_mul,zero_mul]

theorem laplaceCLM_value (hk : 0<k) (hα : α≤1) (ν : ℝ)
    (u : SphereProductHolder χ (m+2) α) (z : P) :
    (laplaceCLM hk hα χ ν u).val z =
      χ.toFun z*(-shiftedLaplaceCLM ν hα u.val) (sphereRadialProjection k z) :=
  radialCutoffCLM_apply hα k χ.smooth χ.compact χ.nonzero _ z

theorem laplaceCLM_homogeneous (hk : 0<k) (hα : α≤1) (ν : ℝ)
    (u : SphereProductHolder χ (m+2) α) {z : P} (hz : z∈nonzeroProduct) :
    ambientAngular k ν (homogeneous u) z=homogeneous (laplaceCLM hk hα χ ν u) z := by
  rw [homogeneous_angularLaplace hk hα ν u hz]
  change _=(laplaceCLM hk hα χ ν u).val (sphereRadialProjection k z)
  have hp := sphereRadialProjection_mem hk hz
  rw [laplaceCLM_value,χ.one hp,one_mul,sphereRadialProjection_fixed hk hp]
  change -((shiftedLaplaceCLM ν hα) u.val (sphereRadialProjection k z))=
    BoundedHolder.evalCLM (sphereRadialProjection k z) (-shiftedLaplaceCLM ν hα u.val)
  rw [map_neg,BoundedHolder.evalCLM_apply]

end SphereProductHolder

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
