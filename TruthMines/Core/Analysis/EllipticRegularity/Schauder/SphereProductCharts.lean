/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.SphereProductExtension
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # The native stereographic atlas on the actual round product

The charts are Mathlib's genuine sphere stereographic maps, with the
first sphere rescaled to radius 1/k. The chart values on the radial
region are smooth and their inverse is the actual radial projection.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 300000

open Set Filter Metric InnerProductSpace
open scoped NNReal ContDiff Topology InnerProductSpace

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

variable {i j : ℕ} {k : ℝ}
local notation "P" => AngularAmbient i j
local notation "X" => ZonalSpace (ZonalRadialSpace i)
local notation "Y" => ZonalSpace (ZonalRadialSpace j)

def chartPole (i : ℕ) (s : Bool) : ZonalSpace (ZonalRadialSpace i) :=
  if s then axisUnit else -axisUnit

theorem chartPole_norm (i : ℕ) (s : Bool) : ‖chartPole i s‖=1 := by
  cases s <;> simp [chartPole]

abbrev chartModel (i : ℕ) (s : Bool) := (ℝ ∙ chartPole i s)ᗮ

def chartUnitX (k : ℝ) (z : P) : X := k • (sphereRadialProjection k z).fst

def chartUnitY (k : ℝ) (z : P) : Y := (sphereRadialProjection k z).snd

theorem chartUnitX_norm (hk : 0<k) {z : P} (hz : z∈nonzeroProduct) :
    ‖chartUnitX k z‖=1 := by
  rw [chartUnitX,norm_smul,Real.norm_of_nonneg hk.le,
    (sphereProduct_norms hk (sphereRadialProjection_mem hk hz)).1,mul_inv_cancel₀ hk.ne']

theorem chartUnitY_norm (hk : 0<k) {z : P} (hz : z∈nonzeroProduct) :
    ‖chartUnitY k z‖=1 :=
  (sphereProduct_norms hk (sphereRadialProjection_mem hk hz)).2

theorem chartUnitX_smooth (k : ℝ) {z : P} (hz : z∈nonzeroProduct) :
    ContDiffAt ℝ ∞ (chartUnitX k) z :=
  ((WithLp.fstL 2 ℝ X Y).contDiff.contDiffAt.comp z (sphereRadialProjection_smooth k hz)).const_smul k

theorem chartUnitY_smooth (k : ℝ) {z : P} (hz : z∈nonzeroProduct) :
    ContDiffAt ℝ ∞ (chartUnitY k) z :=
  (WithLp.sndL 2 ℝ X Y).contDiff.contDiffAt.comp z (sphereRadialProjection_smooth k hz)

def chartOpenX (k : ℝ) (s : Bool) : Set P :=
  {z | z∈nonzeroProduct ∧ innerSL ℝ (chartPole i s) (chartUnitX k z)≠1}

def chartOpenY (k : ℝ) (t : Bool) : Set P :=
  {z | z∈nonzeroProduct ∧ innerSL ℝ (chartPole j t) (chartUnitY k z)≠1}

theorem chartOpenX_open (k : ℝ) (s : Bool) : IsOpen (chartOpenX (i:=i) (j:=j) k s) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hh := (innerSL ℝ (chartPole i s)).continuous.continuousAt.comp
    (chartUnitX_smooth k hz.1).continuousAt
  have hne := (isOpen_ne : IsOpen {x : ℝ | x≠1}).mem_nhds hz.2
  exact inter_mem (nonzeroProduct_open.mem_nhds hz.1) (hh.preimage_mem_nhds hne)

theorem chartOpenY_open (k : ℝ) (t : Bool) : IsOpen (chartOpenY (i:=i) (j:=j) k t) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hh := (innerSL ℝ (chartPole j t)).continuous.continuousAt.comp
    (chartUnitY_smooth k hz.1).continuousAt
  have hne := (isOpen_ne : IsOpen {x : ℝ | x≠1}).mem_nhds hz.2
  exact inter_mem (nonzeroProduct_open.mem_nhds hz.1) (hh.preimage_mem_nhds hne)

theorem chartOpenX_cover (k : ℝ) : (nonzeroProduct : Set P)⊆chartOpenX k false∪chartOpenX k true := by
  intro z hz
  by_cases h : innerSL ℝ (chartPole i false) (chartUnitX k z)=1
  · right
    refine ⟨hz,?_⟩
    intro h'
    change ⟪-(axisUnit : X),chartUnitX k z⟫_ℝ=1 at h
    change ⟪(axisUnit : X),chartUnitX k z⟫_ℝ=1 at h'
    rw [inner_neg_left] at h
    linarith
  · exact Or.inl ⟨hz,h⟩

theorem chartOpenY_cover (k : ℝ) : (nonzeroProduct : Set P)⊆chartOpenY k false∪chartOpenY k true := by
  intro z hz
  by_cases h : innerSL ℝ (chartPole j false) (chartUnitY k z)=1
  · right
    refine ⟨hz,?_⟩
    intro h'
    change ⟪-(axisUnit : Y),chartUnitY k z⟫_ℝ=1 at h
    change ⟪(axisUnit : Y),chartUnitY k z⟫_ℝ=1 at h'
    rw [inner_neg_left] at h
    linarith
  · exact Or.inl ⟨hz,h⟩

/-- Actual native stereographic coordinates after radial projection. -/
def sphereProductChart (k : ℝ) (s t : Bool) (z : P) : chartModel i s × chartModel j t :=
  (stereoToFun (chartPole i s) (chartUnitX k z),stereoToFun (chartPole j t) (chartUnitY k z))

theorem sphereProductChart_smooth (k : ℝ) (s t : Bool) {z : P}
    (hz : z∈chartOpenX k s ∩ chartOpenY k t) :
    ContDiffAt ℝ ∞ (sphereProductChart k s t) z := by
  apply ContDiffAt.prodMk
  · have h := (contDiffOn_stereoToFun (v:=chartPole i s) (n:=∞)).contDiffAt
      ((isOpen_ne.preimage (innerSL ℝ (chartPole i s)).continuous).mem_nhds hz.1.2)
    exact h.comp z (chartUnitX_smooth k hz.1.1)
  · have h := (contDiffOn_stereoToFun (v:=chartPole j t) (n:=∞)).contDiffAt
      ((isOpen_ne.preimage (innerSL ℝ (chartPole j t)).continuous).mem_nhds hz.2.2)
    exact h.comp z (chartUnitY_smooth k hz.2.1)

/-- The actual inverse chart with codomain the actual sphere product. -/
def sphereProductChartInv (hk : 0<k) (s t : Bool)
    (w : chartModel i s × chartModel j t) : sphereProduct (i:=i) (j:=j) k := by
  let x : sphere (0:X) 1 := stereoInvFun (chartPole_norm i s) w.1
  let y : sphere (0:Y) 1 := stereoInvFun (chartPole_norm j t) w.2
  refine ⟨WithLp.toLp 2 (k⁻¹ • x.val,y.val),?_⟩
  have hx : ‖x.val‖=1 := by simp
  have hy : ‖y.val‖=1 := by simp
  constructor
  · simp only [radialQX,WithLp.toLp_fst,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hk.le),hx,mul_one]
    field_simp
  · simp only [radialQY,WithLp.toLp_snd,hy,one_pow]

theorem sphereProductChartInv_smooth (hk : 0<k) (s t : Bool) :
    ContDiff ℝ ∞ (fun w : chartModel i s × chartModel j t=>(sphereProductChartInv hk s t w).val) := by
  have hX : ContDiff ℝ ∞ (fun w : chartModel i s × chartModel j t=>
      stereoInvFunAux (chartPole i s) w.1.val) :=
    contDiff_stereoInvFunAux.comp ((ℝ ∙ chartPole i s)ᗮ.subtypeL.contDiff.comp contDiff_fst)
  have hY : ContDiff ℝ ∞ (fun w : chartModel i s × chartModel j t=>
      stereoInvFunAux (chartPole j t) w.2.val) :=
    contDiff_stereoInvFunAux.comp ((ℝ ∙ chartPole j t)ᗮ.subtypeL.contDiff.comp contDiff_snd)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.contDiff.comp
    ((hX.const_smul k⁻¹).prodMk hY)

theorem sphereProductChartInv_chart (hk : 0<k) (s t : Bool) {z : P}
    (hz : z∈chartOpenX k s ∩ chartOpenY k t) :
    (sphereProductChartInv hk s t (sphereProductChart k s t z)).val=sphereRadialProjection k z := by
  let x : sphere (0:X) 1 := ⟨chartUnitX k z,by simpa [mem_sphere,dist_zero_right] using chartUnitX_norm hk hz.1.1⟩
  let y : sphere (0:Y) 1 := ⟨chartUnitY k z,by simpa [mem_sphere,dist_zero_right] using chartUnitY_norm hk hz.2.1⟩
  have hx : x.val≠chartPole i s := by
    intro he
    apply hz.1.2
    change innerSL ℝ (chartPole i s) x.val=1
    change ⟪chartPole _ _,_⟫_ℝ=1
    rw [he,real_inner_self_eq_norm_sq,chartPole_norm,one_pow]
  have hy : y.val≠chartPole j t := by
    intro he
    apply hz.2.2
    change innerSL ℝ (chartPole j t) y.val=1
    change ⟪chartPole _ _,_⟫_ℝ=1
    rw [he,real_inner_self_eq_norm_sq,chartPole_norm,one_pow]
  have h₁ := congrArg Subtype.val (stereo_left_inv (chartPole_norm i s) hx)
  have h₂ := congrArg Subtype.val (stereo_left_inv (chartPole_norm j t) hy)
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).injective
  apply Prod.ext
  · change k⁻¹ • (stereoInvFun (chartPole_norm i s) (stereoToFun (chartPole i s) x.val)).val =
      (sphereRadialProjection k z).fst
    rw [h₁]
    change k⁻¹ • (k • (sphereRadialProjection k z).fst) = _
    rw [smul_smul,inv_mul_cancel₀ hk.ne',one_smul]
  · exact h₂

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
