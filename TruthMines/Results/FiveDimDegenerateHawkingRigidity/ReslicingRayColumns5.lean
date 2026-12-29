/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAmbientNormalized5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def sectionChartPoint (S : CompactT2HorizonShell3) (x : Vec3) : Vec4 :=
  S.chart (x 0) (x 1) (x 2)

def sectionChartTangent (S : CompactT2HorizonShell3) (x : Vec3) (a : Fin 3) : Vec4 :=
  fderiv ℝ (sectionChartPoint S) x (basisVec3 a)

lemma sectionChartPoint_smooth (S : CompactT2HorizonShell3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sectionChartPoint S) beltDomain3 :=
  S.smooth_chart_belt

lemma sectionChartPoint_mem (S : CompactT2HorizonShell3) {x : Vec3} (hx : x∈beltDomain3) :
    sectionChartPoint S x ∈ S.crossSectionSet3 := by
  have hy : x 0∈Ioo (-1:ℝ) 1 := hx
  exact S.chart_mem_section _ ⟨hy.1.le,hy.2.le⟩ _ _

lemma sectionChartTangent_coord (S : CompactT2HorizonShell3)
    {x : Vec3} (hx : x∈beltDomain3) (a : Fin 3) (i : Fin 4) :
    sectionChartTangent S x a i=pderiv3 a (fun y => sectionChartPoint S y i) x := by
  have h := ((EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp x
    (((sectionChartPoint_smooth S).contDiffAt (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
  change HasFDerivAt (fun y => sectionChartPoint S y i) _ x at h
  unfold sectionChartTangent pderiv3 Coordinate.partialAlong
  rw [h.fderiv]
  rfl

def radialRay (S : CompactT2HorizonShell3) (r : ℝ) (q : Vec4) : Vec4 :=
  q+r • S.gradR4 q

def radialRayTangent (S : CompactT2HorizonShell3) (r : ℝ) (q v : Vec4) : Vec4 :=
  v+r • fderiv ℝ S.gradR4 q v

lemma colJ5_collarBeltChart5_ray_spatial (S : CompactT2HorizonShell3)
    {w : Vec5} (hw : w∈collarBeltBox5 S) (a : Fin 3) :
    colJ5 (collarBeltChart5 S) w (spatialIdx5 a)=
      embed4_5 0 (radialRayTangent S (w 1) (sectionChartPoint S (projBelt5_3 w))
        (sectionChartTangent S (projBelt5_3 w) a)) := by
  let x := projBelt5_3 w
  let q := sectionChartPoint S x
  let V := sectionChartTangent S x a
  let γ : ℝ→Vec3 := fun t => x+t • basisVec3 a
  have hx : x∈beltDomain3 := hw.2
  have hq := sectionChartPoint_mem S hx
  have hγ : HasDerivAt γ (basisVec3 a) 0 := by
    have h := (hasDerivAt_id (0:ℝ)).smul_const (basisVec3 a)
    rw [one_smul] at h
    exact h.const_add x
  have hds : DifferentiableAt ℝ (sectionChartPoint S) (γ 0) := by
    change DifferentiableAt ℝ (sectionChartPoint S) (x+(0:ℝ) • basisVec3 a)
    rw [zero_smul,add_zero]
    exact ((sectionChartPoint_smooth S).contDiffAt (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  have hcurve := hds.hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  have hcurve' : HasDerivAt (fun t => sectionChartPoint S (γ t)) V 0 := by
    change HasDerivAt (fun t => sectionChartPoint S (γ t)) (fderiv ℝ (sectionChartPoint S) (γ 0) (basisVec3 a)) 0 at hcurve
    simpa [γ,V,sectionChartTangent] using hcurve
  have hdn : DifferentiableAt ℝ S.gradR4 q :=
    ((S.contDiffOn_gradR4.contDiffAt (S.isOpen_shell.mem_nhds hq.1))).differentiableAt (by simp)
  have hdn' : DifferentiableAt ℝ S.gradR4 (sectionChartPoint S (γ 0)) := by
    simpa [γ,q] using hdn
  have hn := hdn'.hasFDerivAt.comp_hasDerivAt (0:ℝ) hcurve'
  have hn' : HasDerivAt (fun t => S.gradR4 (sectionChartPoint S (γ t))) (fderiv ℝ S.gradR4 q V) 0 := by
    change HasDerivAt (fun t => S.gradR4 (sectionChartPoint S (γ t))) _ 0 at hn
    simpa [γ,q] using hn
  have hsp : HasDerivAt (fun t => radialRay S (w 1) (sectionChartPoint S (γ t)))
      (radialRayTangent S (w 1) q V) 0 := by
    unfold radialRay radialRayTangent
    exact hcurve'.add (hn'.const_smul (w 1))
  have hfun : (fun t : ℝ => collarBeltChart5 S (w+t • basisVec5 (spatialIdx5 a))) =
      fun t => embed4_5 (w 0) (radialRay S (w 1) (sectionChartPoint S (γ t))) := by
    funext t
    have heq : projBelt5_3 (w+t • basisVec5 (spatialIdx5 a))=γ t := by
      ext i
      fin_cases a <;> fin_cases i <;>
        simp [γ,x,projBelt5_3,mkVec3,spatialIdx5,basisVec5,basisVec3,EuclideanSpace.single]
    have h0 : (w+t • basisVec5 (spatialIdx5 a)) 0=w 0 := by
      fin_cases a <;> simp [basisVec5,EuclideanSpace.single,spatialIdx5]
    have h1 : (w+t • basisVec5 (spatialIdx5 a)) 1=w 1 := by
      fin_cases a <;> simp [basisVec5,EuclideanSpace.single,spatialIdx5]
    rw [←heq]
    simp [collarBeltChart5,radialRay,sectionChartPoint,projBelt5_3,mkVec3,h0,h1]
  have hcurve5 (i : Fin 5) :
      HasDerivAt (fun t => embed4_5 (w 0) (radialRay S (w 1) (sectionChartPoint S (γ t))) i)
        (embed4_5 0 (radialRayTangent S (w 1) q V) i) 0 := by
    have hproj (j : Fin 4) :
        HasDerivAt (fun t => radialRay S (w 1) (sectionChartPoint S (γ t)) j)
          (radialRayTangent S (w 1) q V j) 0 :=
      (EuclideanSpace.proj (𝕜:=ℝ) j).hasFDerivAt.comp_hasDerivAt (0:ℝ) hsp
    fin_cases i
    · exact hasDerivAt_const (0:ℝ) (w 0)
    · exact hproj 0
    · exact hproj 1
    · exact hproj 2
    · exact hproj 3
  ext i
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => proj5CLM i (collarBeltChart5 S w)) (collarBeltBox5 S) :=
    (proj5CLM i).contDiff.comp_contDiffOn (contDiffOn_collarBeltChart5 S)
  have hd := hasDerivAt_along_basis5 (isOpen_collarBeltBox5 S) hsm hw (spatialIdx5 a)
  change HasDerivAt (fun t : ℝ => collarBeltChart5 S (w+t • basisVec5 (spatialIdx5 a)) i)
    (colJ5 (collarBeltChart5 S) w (spatialIdx5 a) i) 0 at hd
  have hh : (fun t : ℝ => collarBeltChart5 S (w+t • basisVec5 (spatialIdx5 a)) i)=
      fun t => embed4_5 (w 0) (radialRay S (w 1) (sectionChartPoint S (γ t))) i :=
    funext fun t => congr_arg (fun v : Vec5 => v i) (congr_fun hfun t)
  rw [hh] at hd
  exact hd.unique (hcurve5 i)

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
