/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingFullGauge5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingHorizonTangent5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {C : AffineClockChart S g Ω₁ Ω₂} {T : ReslicingGeodesicTube C}

lemma old_horizon_spatialMetric_time (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {v w : Vec4}
    (hv : @inner ℝ Vec4 _ (S.gradR4 q) v=0)
    (hw : @inner ℝ Vec4 _ (S.gradR4 q) w=0) (t : ℝ) :
    bilinForm5 (g (embed4_5 t q)) (embed4_5 0 v) (embed4_5 0 w)=
      bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 v) (embed4_5 0 w) := by
  let f := fun z => bilinForm5 (g z) (embed4_5 0 v) (embed4_5 0 w)
  let γ := fun t : ℝ => embed4_5 t q
  have hγH (t : ℝ) : γ t∈S.horizonSet5 := by
    change proj4 (embed4_5 t q)∈S.crossSectionSet3
    rw [proj4_embed4_5]
    exact hq
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5 :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((D.vacuum.smooth i j).mul contDiffOn_const).mul contDiffOn_const
  have hd (t : ℝ) : HasDerivAt (fun t => f (γ t)) 0 t := by
    have hγ : HasDerivAt γ (basisVec5 0) t := by
      have he : γ=fun s => embed4_5 0 q+s • basisVec5 0 := by
        funext s
        ext i; fin_cases i <;> simp [γ,embed4_5,mkVec5,basisVec5,EuclideanSpace.single]
      rw [he]
      have h := (hasDerivAt_id t).smul_const (basisVec5 0)
      rw [one_smul] at h
      exact h.const_add (embed4_5 0 q)
    have hf := ((hfs.contDiffAt (S.isOpen_collarDomain5.mem_nhds (hγH t).1)).differentiableAt (by simp)).hasFDerivAt
    have h := hf.comp_hasDerivAt t hγ
    have hzero : fderiv ℝ f (γ t) (basisVec5 0)=0 := D.non_expanding _ (hγH t) v w
      (by simpa [γ] using hv) (by simpa [γ] using hw)
    rw [hzero] at h
    exact h
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

namespace ReslicingOrbitChart

variable (B : ReslicingOrbitChart T)

lemma adapted_horizon_spatialMetric_eq (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec5} (hx : x∈S.horizonSet5) {v w : Vec4}
    (hv : @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) v=0)
    (hw : @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) w=0) :
    bilinForm5 (B.adaptedMetric x) (embed4_5 0 v) (embed4_5 0 w)=
      bilinForm5 (g (embed4_5 0 (proj4 x))) (embed4_5 0 v) (embed4_5 0 w) := by
  have hv' : radialCovector5 S x (embed4_5 0 v)=0 := by rw [radialCovector5_eval hx.1,proj4_embed4_5]; exact hv
  have hw' : radialCovector5 S x (embed4_5 0 w)=0 := by rw [radialCovector5_eval hx.1,proj4_embed4_5]; exact hw
  rw [B.forward_tangent_metric D hx hv' hw',proj4_embed4_5,proj4_embed4_5]
  rw [←embed4_5_proj4 (B.forward x),B.forward_horizon_proj hx]
  exact old_horizon_spatialMetric_time D hx hv hw _

lemma adapted_generator_null (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    quadForm5 (B.adaptedMetric x) (horizonNullGen5 x)=0 := by
  have hK : radialCovector5 S x (horizonNullGen5 x)=0 := by
    rw [←horizon_null_covector D hx]
    exact D.horizon_generator_null x hx
  unfold quadForm5
  rw [B.forward_tangent_metric D hx hK hK]
  have hzero : embed4_5 0 (proj4 (horizonNullGen5 x))=0 := by
    ext i; fin_cases i <;> simp [horizonNullGen5,basisVec5,EuclideanSpace.single,embed4_5,mkVec5,proj4]
  rw [hzero]
  simp [bilinForm5]

lemma adapted_null_normal (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x v : Vec5} (hx : x∈S.horizonSet5) (_hv0 : v 0=0)
    (hv : @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) (proj4 v)=0) :
    bilinForm5 (B.adaptedMetric x) (horizonNullGen5 x) v=0 := by
  have hv' : radialCovector5 S x v=0 := by rw [radialCovector5_eval hx.1]; exact hv
  have hK : radialCovector5 S x (horizonNullGen5 x)=0 := by
    rw [←horizon_null_covector D hx]
    exact D.horizon_generator_null x hx
  rw [B.forward_tangent_metric D hx hK hv']
  have hzero : embed4_5 0 (proj4 (horizonNullGen5 x))=0 := by
    ext i; fin_cases i <;> simp [horizonNullGen5,basisVec5,EuclideanSpace.single,embed4_5,mkVec5,proj4]
  rw [hzero]
  simp [bilinForm5]

lemma adapted_section_spacelike (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q∈S.crossSectionSet3) {w : Vec4}
    (hw : @inner ℝ Vec4 _ (S.gradR4 q) w=0) (hw' : w≠0) :
    0<quadForm5 (B.adaptedMetric (embed4_5 0 q)) (embed4_5 0 w) := by
  have hx : embed4_5 0 q∈S.horizonSet5 := by simpa [CompactT2HorizonShell3.horizonSet5,CompactT2HorizonShell3.crossSectionSet3] using hq
  have h : @inner ℝ Vec4 _ (S.gradR4 (proj4 (embed4_5 0 q))) w=0 := by rw [proj4_embed4_5]; exact hw
  unfold quadForm5
  rw [B.adapted_horizon_spatialMetric_eq D hx h h,proj4_embed4_5]
  exact D.section_spacelike q hq w hw hw'

lemma adapted_nonexpanding (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec5} (hx : x∈S.horizonSet5) {v w : Vec4}
    (hv : @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) v=0)
    (hw : @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) w=0) :
    pderiv5 0 (fun z => bilinForm5 (B.adaptedMetric z) (embed4_5 0 v) (embed4_5 0 w)) x=0 := by
  let f := fun z => bilinForm5 (B.adaptedMetric z) (embed4_5 0 v) (embed4_5 0 w)
  let γ := fun t : ℝ => x+t • basisVec5 0
  have hγ : HasDerivAt γ (basisVec5 0) 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const (basisVec5 0)
    rw [one_smul] at h
    exact h.const_add x
  have hγ0 : γ 0=x := by simp [γ]
  have hproj (t : ℝ) : proj4 (γ t)=proj4 x := by
    unfold γ
    rw [←spatialProj45CLM_apply,map_add,map_smul,spatialProj45CLM_apply,spatialProj45CLM_apply]
    have h : proj4 (basisVec5 0)=0 := by ext i; fin_cases i <;> simp [basisVec5,EuclideanSpace.single,proj4]
    rw [h,smul_zero,add_zero]
  have hγH (t : ℝ) : γ t∈S.horizonSet5 := by change proj4 (γ t)∈S.crossSectionSet3; rw [hproj]; exact hx
  have he : (fun t => f (γ t))=fun _ => f x := by
    funext t
    have hvt : @inner ℝ Vec4 _ (S.gradR4 (proj4 (γ t))) v=0 := by rw [hproj]; exact hv
    have hwt : @inner ℝ Vec4 _ (S.gradR4 (proj4 (γ t))) w=0 := by rw [hproj]; exact hw
    unfold f
    rw [B.adapted_horizon_spatialMetric_eq D (hγH t) hvt hwt,B.adapted_horizon_spatialMetric_eq D hx hv hw,hproj]
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) f B.source :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (((B.adaptedVacuum D).smooth i j).mul contDiffOn_const).mul contDiffOn_const
  have hf : DifferentiableAt ℝ f (γ 0) := by
    rw [hγ0]
    exact ((hs.contDiffAt (B.source_open.mem_nhds (B.horizon_subset_source hx))).differentiableAt (by simp))
  have hh := hf.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [hγ0] at hh
  change HasDerivAt (fun t => f (γ t)) _ 0 at hh
  rw [he] at hh
  exact hh.unique (hasDerivAt_const _ _)

end ReslicingOrbitChart
end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
