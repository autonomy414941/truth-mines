/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianShearHorizonData5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

namespace MeridianShear5

variable {S : CompactT2HorizonShell3} (Q : MeridianShear5 S)

lemma rotT2_5_path_deriv_zero (a b : ℝ) (x : Vec5) :
    HasDerivAt (fun t : ℝ => rotT2_5 (t*a) (t*b) x)
      (embed4_5 0 (stationaryTorusGen4 a b (proj4 x))) 0 := by
  have h := hasDerivAt_rotT2_4_at_zero a b (proj4 x)
  apply hasDerivAt_vec5_of_coords
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  · change HasDerivAt (fun t=>rotT2_4 (t*a) (t*b) (proj4 x) 0) (stationaryTorusGen4 a b (proj4 x) 0) 0
    exact (proj4CLM 0).hasFDerivAt.comp_hasDerivAt 0 h
  · change HasDerivAt (fun t=>rotT2_4 (t*a) (t*b) (proj4 x) 1) (stationaryTorusGen4 a b (proj4 x) 1) 0
    exact (proj4CLM 1).hasFDerivAt.comp_hasDerivAt 0 h
  · change HasDerivAt (fun t=>rotT2_4 (t*a) (t*b) (proj4 x) 2) (stationaryTorusGen4 a b (proj4 x) 2) 0
    exact (proj4CLM 2).hasFDerivAt.comp_hasDerivAt 0 h
  · change HasDerivAt (fun t=>rotT2_4 (t*a) (t*b) (proj4 x) 3) (stationaryTorusGen4 a b (proj4 x) 3) 0
    exact (proj4CLM 3).hasFDerivAt.comp_hasDerivAt 0 h

lemma forward_deriv_torusLin (a b : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) :
    fderiv ℝ Q.forward x (embed4_5 0 (stationaryTorusGen4 a b (proj4 x)))=
      embed4_5 0 (stationaryTorusGen4 a b (proj4 (Q.forward x))) := by
  let γ := fun t : ℝ => rotT2_5 (t*a) (t*b) x
  have hγ0 : γ 0=x := by simp [γ,rotT2_5,rotT2_4_zero,embed4_5_proj4]
  have hd : DifferentiableAt ℝ Q.forward (γ 0) := by
    rw [hγ0]
    exact ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))
  have hl := hd.hasFDerivAt.comp_hasDerivAt (0:ℝ) (rotT2_5_path_deriv_zero a b x)
  have he : (Q.forward ∘ γ)=fun t => rotT2_5 (t*a) (t*b) (Q.forward x) :=
    funext fun t => Q.forward_commutes_rot (t*a) (t*b) hx
  rw [he,hγ0] at hl
  exact hl.unique (rotT2_5_path_deriv_zero a b (Q.forward x))

lemma forward_deriv_orbitGenerator (i : Fin 2) {x : Vec5} (hx : x∈S.collarDomain5) :
    fderiv ℝ Q.forward x (embed4_5 0 (orbitGenerator4 i (proj4 x)))=
      embed4_5 0 (orbitGenerator4 i (proj4 (Q.forward x))) :=
  Q.forward_deriv_torusLin _ _ hx

lemma chartTorus_tangent_eq (S : CompactT2HorizonShell3) {y : ℝ}
    (hy : y∈Ioo (-1:ℝ) 1) (a b : ℝ) (i : Fin 2) :
    sectionChartTangent S (mkVec3 y a b) i.succ=orbitGenerator4 i (S.chart y a b) := by
  have he := chartTorus_derivative_eq S hy a b i
  rw [←he]
  ext k
  exact sectionChartTangent_coord S hy i.succ k

/-- The meridian derivative of the actual shear has the two genuine
angular corrections, with coefficient equal to the prescribed angle
derivative. -/
lemma forward_deriv_chartDy {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1) (a b : ℝ)
    {c d : ℝ} (hc : HasDerivAt Q.χ₁ c y) (hd : HasDerivAt Q.χ₂ d y) :
    let q := S.chart y a b
    let q' := S.chart y (a+Q.χ₁ y) (b+Q.χ₂ y)
    fderiv ℝ Q.forward (embed4_5 0 q) (embed4_5 0 (S.chartDy y a b))=
      embed4_5 0 (S.chartDy y (a+Q.χ₁ y) (b+Q.χ₂ y)+c • orbitGenerator4 0 q'+d • orbitGenerator4 1 q') := by
  let q := S.chart y a b
  let q' := S.chart y (a+Q.χ₁ y) (b+Q.χ₂ y)
  let γ := fun t => embed4_5 0 (S.chart t a b)
  let δ := fun t => embed4_5 0 (S.chart t (a+Q.χ₁ t) (b+Q.χ₂ t))
  have hparam : HasDerivAt (fun t : ℝ => mkVec3 t a b) (basisVec3 0) y := by
    have he : (fun t : ℝ => mkVec3 t a b)=fun t => mkVec3 0 a b+t • basisVec3 0 := by
      funext t; ext i; fin_cases i <;> simp [mkVec3,basisVec3,EuclideanSpace.single]
    rw [he]
    simpa using ((hasDerivAt_id y).smul_const (basisVec3 0)).const_add (mkVec3 0 a b)
  have hchart := ((sectionChartPoint_smooth S).contDiffAt
    (isOpen_beltDomain3.mem_nhds (show mkVec3 y a b∈beltDomain3 from hy))).differentiableAt (by simp)
  have hγsp := hchart.hasFDerivAt.comp_hasDerivAt y hparam
  have hγsp' : HasDerivAt (fun t => S.chart t a b) (S.chartDy y a b) y := by
    change HasDerivAt (fun t=>S.chart t a b) (sectionChartTangent S (mkVec3 y a b) 0) y at hγsp
    rwa [sectionChartTangent_meridian_eq S hy] at hγsp
  have hγ : HasDerivAt γ (embed4_5 0 (S.chartDy y a b)) y := by
    apply hasDerivAt_vec5_of_coords
    intro i; fin_cases i
    · exact hasDerivAt_const _ _
    · change HasDerivAt (fun t=>S.chart t a b 0) (S.chartDy y a b 0) y
      exact (proj4CLM 0).hasFDerivAt.comp_hasDerivAt y hγsp'
    · change HasDerivAt (fun t=>S.chart t a b 1) (S.chartDy y a b 1) y
      exact (proj4CLM 1).hasFDerivAt.comp_hasDerivAt y hγsp'
    · change HasDerivAt (fun t=>S.chart t a b 2) (S.chartDy y a b 2) y
      exact (proj4CLM 2).hasFDerivAt.comp_hasDerivAt y hγsp'
    · change HasDerivAt (fun t=>S.chart t a b 3) (S.chartDy y a b 3) y
      exact (proj4CLM 3).hasFDerivAt.comp_hasDerivAt y hγsp'
  let z := mkVec3 y (a+Q.χ₁ y) (b+Q.χ₂ y)
  have hP : HasDerivAt (fun t : ℝ => mkVec3 t (a+Q.χ₁ t) (b+Q.χ₂ t))
      (basisVec3 0+c • basisVec3 1+d • basisVec3 2) y := by
    have he : (fun t : ℝ => mkVec3 t (a+Q.χ₁ t) (b+Q.χ₂ t))=
        fun t => t • basisVec3 0+(a+Q.χ₁ t) • basisVec3 1+(b+Q.χ₂ t) • basisVec3 2 := by
      funext t; ext i; fin_cases i <;> simp [mkVec3,basisVec3,EuclideanSpace.single]
    rw [he]
    have hh := (((hasDerivAt_id y).smul_const (basisVec3 0)).add
      ((hc.const_add a).smul_const (basisVec3 1))).add ((hd.const_add b).smul_const (basisVec3 2))
    change HasDerivAt (fun t=>t • basisVec3 0+(a+Q.χ₁ t) • basisVec3 1+(b+Q.χ₂ t) • basisVec3 2) _ y at hh
    rwa [one_smul] at hh
  have hD := ((sectionChartPoint_smooth S).contDiffAt
    (isOpen_beltDomain3.mem_nhds (show z∈beltDomain3 from hy))).differentiableAt (by simp)
  have hδsp := hD.hasFDerivAt.comp_hasDerivAt y hP
  have hδsp' :
      HasDerivAt (fun t => S.chart t (a+Q.χ₁ t) (b+Q.χ₂ t))
        (S.chartDy y (a+Q.χ₁ y) (b+Q.χ₂ y)+c • orbitGenerator4 0 q'+d • orbitGenerator4 1 q') y := by
    have hd₀ : fderiv ℝ (sectionChartPoint S) z (basisVec3 0)=S.chartDy y (a+Q.χ₁ y) (b+Q.χ₂ y) :=
      sectionChartTangent_meridian_eq S hy _ _
    have hd₁ : fderiv ℝ (sectionChartPoint S) z (basisVec3 1)=orbitGenerator4 0 q' :=
      chartTorus_tangent_eq S hy _ _ 0
    have hd₂ : fderiv ℝ (sectionChartPoint S) z (basisVec3 2)=orbitGenerator4 1 q' :=
      chartTorus_tangent_eq S hy _ _ 1
    change HasDerivAt (fun t=>S.chart t (a+Q.χ₁ t) (b+Q.χ₂ t))
      ((fderiv ℝ (sectionChartPoint S) z) (basisVec3 0+c • basisVec3 1+d • basisVec3 2)) y at hδsp
    rwa [map_add,map_add,map_smul,map_smul,hd₀,hd₁,hd₂] at hδsp
  have hδ : HasDerivAt δ
      (embed4_5 0 (S.chartDy y (a+Q.χ₁ y) (b+Q.χ₂ y)+c • orbitGenerator4 0 q'+d • orbitGenerator4 1 q')) y := by
    apply hasDerivAt_vec5_of_coords
    intro i; fin_cases i
    · exact hasDerivAt_const _ _
    · change HasDerivAt (fun t=>S.chart t (a+Q.χ₁ t) (b+Q.χ₂ t) 0)
        ((S.chartDy y (a+Q.χ₁ y) (b+Q.χ₂ y)+c • orbitGenerator4 0 q'+d • orbitGenerator4 1 q') 0) y
      exact (proj4CLM 0).hasFDerivAt.comp_hasDerivAt y hδsp'
    · change HasDerivAt (fun t=>S.chart t (a+Q.χ₁ t) (b+Q.χ₂ t) 1)
        ((S.chartDy y (a+Q.χ₁ y) (b+Q.χ₂ y)+c • orbitGenerator4 0 q'+d • orbitGenerator4 1 q') 1) y
      exact (proj4CLM 1).hasFDerivAt.comp_hasDerivAt y hδsp'
    · change HasDerivAt (fun t=>S.chart t (a+Q.χ₁ t) (b+Q.χ₂ t) 2)
        ((S.chartDy y (a+Q.χ₁ y) (b+Q.χ₂ y)+c • orbitGenerator4 0 q'+d • orbitGenerator4 1 q') 2) y
      exact (proj4CLM 2).hasFDerivAt.comp_hasDerivAt y hδsp'
    · change HasDerivAt (fun t=>S.chart t (a+Q.χ₁ t) (b+Q.χ₂ t) 3)
        ((S.chartDy y (a+Q.χ₁ y) (b+Q.χ₂ y)+c • orbitGenerator4 0 q'+d • orbitGenerator4 1 q') 3) y
      exact (proj4CLM 3).hasFDerivAt.comp_hasDerivAt y hδsp'
  have hq := S.chart_mem_section y ⟨hy.1.le,hy.2.le⟩ a b
  have hγy : γ y∈S.collarDomain5 := embedSection_maps S hq.1
  have hdiff := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hγy)).differentiableAt (by simp))
  have hl := hdiff.hasFDerivAt.comp_hasDerivAt y hγ
  have he : Q.forward ∘ γ=ᶠ[𝓝 y] δ := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    change Q.forward (γ t)=δ t
    unfold γ δ forward
    rw [proj4_embed4_5,S.chart_y_fn t ⟨ht.1.le,ht.2.le⟩ a b,S.chart_equivariant]
    simp [embed4_5,mkVec5]
  exact (hl.congr_of_eventuallyEq he.symm).unique hδ

end MeridianShear5
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
