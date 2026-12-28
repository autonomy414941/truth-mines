/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianShearPrimitive5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma sectionChartTangent_meridian_eq (S : CompactT2HorizonShell3) {y : ℝ}
    (hy : y∈Ioo (-1:ℝ) 1) (a b : ℝ) :
    sectionChartTangent S (mkVec3 y a b) 0=S.chartDy y a b := by
  ext j
  exact sectionChartTangent_coord S hy 0 j

lemma meridianArc_deriv_eq_chartDy (S : CompactT2HorizonShell3) {α : ℝ}
    (hα : α∈Ioo (0:ℝ) Real.pi) :
    deriv S.meridianArc α=(-Real.sin α) • S.chartDy (Real.cos α) 0 0 := by
  let z := mkVec3 (Real.cos α) 0 0
  have hy : Real.cos α∈Ioo (-1:ℝ) 1 := by
    constructor
    · simpa using Real.strictAntiOn_cos ⟨hα.1.le,hα.2.le⟩ ⟨Real.pi_pos.le,le_rfl⟩ hα.2
    · simpa using Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨hα.1.le,hα.2.le⟩ hα.1
  have hγ : HasDerivAt (fun t : ℝ => mkVec3 (Real.cos t) 0 0)
      ((-Real.sin α) • basisVec3 0) α := by
    have he : (fun t : ℝ => mkVec3 (Real.cos t) 0 0)=fun t => Real.cos t • basisVec3 0 := by
      funext t; ext j; fin_cases j <;> simp [mkVec3,basisVec3,EuclideanSpace.single]
    rw [he]
    exact (Real.hasDerivAt_cos α).smul_const (basisVec3 0)
  have hd := ((sectionChartPoint_smooth S).contDiffAt
    (isOpen_beltDomain3.mem_nhds (show z∈beltDomain3 from hy))).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp_hasDerivAt α hγ
  have hcomp : HasDerivAt (fun t => S.chart (Real.cos t) 0 0)
      ((-Real.sin α) • sectionChartTangent S z 0) α := by
    change HasDerivAt (fun t=>S.chart (Real.cos t) 0 0)
      ((fderiv ℝ (sectionChartPoint S) z) ((-Real.sin α) • basisVec3 0)) α at hh
    rw [map_smul] at hh
    exact hh
  have hev : S.meridianArc=ᶠ[𝓝 α] fun t => S.chart (Real.cos t) 0 0 := by
    filter_upwards [Ioo_mem_nhds hα.1 hα.2] with t ht
    exact S.meridianArc_eq_chart t ⟨ht.1.le,ht.2.le⟩
  rw [hev.deriv_eq,hcomp.deriv,sectionChartTangent_meridian_eq S hy]

/-- The smooth belt coefficient is the exact negative inverse
orbit-Gram-times-mixed vector, in the original metric. -/
theorem meridianShear_orthogonal_at_zeroAngles
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1)
    (j : Fin 2) :
    let q := S.chart y 0 0
    bilinForm5 (g (embed4_5 0 q))
      (embed4_5 0 (S.chartDy y 0 0+meridianShearBelt S g y 0 • orbitGenerator4 0 q+
        meridianShearBelt S g y 1 • orbitGenerator4 1 q))
      (embed4_5 0 (orbitGenerator4 j q))=0 := by
  let α := Real.arccos y
  have hα : α∈Ioo (0:ℝ) Real.pi := ⟨Real.arccos_pos.mpr hy.2,Real.arccos_lt_pi.mpr hy.1⟩
  have hs : 0<Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  let q := S.chart y 0 0
  let M := g (embed4_5 0 q)
  let C := fun i : Fin 2 => bilinForm5 M (embed4_5 0 (S.chartDy y 0 0))
    (embed4_5 0 (orbitGenerator4 i q))
  let H := meridianOrbitGram5 S g α
  let L := meridianShearBelt S g y
  have hq : S.meridianArc α=q := by
    rw [S.meridianArc_eq_chart α ⟨hα.1.le,hα.2.le⟩,Real.cos_arccos hy.1.le hy.2.le]
  have hC (i : Fin 2) : meridianOrbitMixed5 S g α i= -Real.sin α*C i := by
    unfold meridianOrbitMixed5
    rw [meridianArc_deriv_eq_chartDy S hα,Real.cos_arccos hy.1.le hy.2.le,hq]
    have he : embed4_5 0 ((-Real.sin α) • S.chartDy y 0 0)=
        (-Real.sin α) • embed4_5 0 (S.chartDy y 0 0) := by ext j; fin_cases j <;> simp [embed4_5,mkVec5]
    rw [he,bilinForm5_smul_left]
  have hH (i j : Fin 2) : H i j=bilinForm5 M (embed4_5 0 (orbitGenerator4 i q))
      (embed4_5 0 (orbitGenerator4 j q)) := by unfold H meridianOrbitGram5; rw [hq]
  have hSym : H 1 0=H 0 1 := by
    rw [hH,hH]
    exact bilinForm5_symm (D.vacuum.lorentzian _ (embedSection_maps S
      (S.chart_mem_section y ⟨hy.1.le,hy.2.le⟩ 0 0).1)).isSymm _ _
  obtain ⟨c,hc,hb⟩ := sectionMetric_uniform_lower D
  have hdet : 0<H.det := by
    apply lt_of_lt_of_le _ (angular_det_lower D hc hb α)
    rw [orbitNormProduct_meridian S ⟨hα.1.le,hα.2.le⟩,Real.cos_arccos hy.1.le hy.2.le]
    have hcm := S.hc_mer
    have hp := S.surfJac_pos y ⟨hy.1.le,hy.2.le⟩
    positivity
  have hdetEq : H.det=H 0 0*H 1 1-H 0 1*H 1 0 := Matrix.det_fin_two _
  have hL₀ : L 0=-(H 1 1*C 0-H 0 1*C 1)/H.det := by
    unfold L meridianShearBelt
    rw [(meridianHorizontalNumerator_formula S g α).1,hC,hC]
    change (H 1 1*(-Real.sin α*C 0)-H 0 1*(-Real.sin α*C 1))/(Real.sin α*H.det)=_
    field_simp [hs.ne',hdet.ne']; ring
  have hL₁ : L 1=-(H 0 0*C 1-H 1 0*C 0)/H.det := by
    unfold L meridianShearBelt
    rw [(meridianHorizontalNumerator_formula S g α).2,hC,hC]
    change (H 0 0*(-Real.sin α*C 1)-H 1 0*(-Real.sin α*C 0))/(Real.sin α*H.det)=_
    field_simp [hs.ne',hdet.ne']; ring
  have he : embed4_5 0 (S.chartDy y 0 0+L 0 • orbitGenerator4 0 q+L 1 • orbitGenerator4 1 q)=
      embed4_5 0 (S.chartDy y 0 0)+L 0 • embed4_5 0 (orbitGenerator4 0 q)+
        L 1 • embed4_5 0 (orbitGenerator4 1 q) := by
    ext j; fin_cases j <;> simp [embed4_5,mkVec5]
  change bilinForm5 M _ (embed4_5 0 (orbitGenerator4 j q))=0
  rw [he,bilinForm5_add_left,bilinForm5_add_left,bilinForm5_smul_left,bilinForm5_smul_left,
    ←hH,←hH]
  change C j+L 0*H 0 j+L 1*H 1 j=0
  rw [hL₀,hL₁]
  fin_cases j
  · change C 0+(-(H 1 1*C 0-H 0 1*C 1)/H.det)*H 0 0+
      (-(H 0 0*C 1-H 1 0*C 0)/H.det)*H 1 0=0
    field_simp [hdet.ne']
    rw [hdetEq,hSym]
    ring
  · change C 1+(-(H 1 1*C 0-H 0 1*C 1)/H.det)*H 0 1+
      (-(H 0 0*C 1-H 1 0*C 0)/H.det)*H 1 1=0
    field_simp [hdet.ne']
    rw [hdetEq,hSym]
    ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
