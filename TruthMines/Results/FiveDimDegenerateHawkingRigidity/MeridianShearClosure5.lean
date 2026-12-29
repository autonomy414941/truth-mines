/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianShearTwist5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma chartDy_rot (S : CompactT2HorizonShell3) {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1)
    (a b : ℝ) :
    S.chartDy y a b=rotT2_4 a b (S.chartDy y 0 0) := by
  have h := sectionChartTangent_rot S (x:=mkVec3 y 0 0) (show mkVec3 y 0 0∈beltDomain3 from hy) a b 0
  have he : shiftBelt (mkVec3 y 0 0) a b=mkVec3 y a b := by
    rw [shiftBelt_eq]; simp
  rw [he,sectionChartTangent_meridian_eq S hy,sectionChartTangent_meridian_eq S hy] at h
  exact h.symm

lemma chartDy_tangent (S : CompactT2HorizonShell3) {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1)
    (a b : ℝ) :
    @inner ℝ Vec4 _ (S.gradR4 (S.chart y a b)) (S.chartDy y a b)=0 := by
  rw [←sectionChartTangent_meridian_eq S hy a b]
  exact sectionChartTangent_orth S (x:=mkVec3 y a b) hy 0

lemma meridianShear_orthogonal_allAngles
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1)
    (a b : ℝ) (j : Fin 2) :
    let q := S.chart y a b
    bilinForm5 (g (embed4_5 0 q))
      (embed4_5 0 (S.chartDy y a b+meridianShearBelt S g y 0 • orbitGenerator4 0 q+
        meridianShearBelt S g y 1 • orbitGenerator4 1 q))
      (embed4_5 0 (orbitGenerator4 j q))=0 := by
  let q := S.chart y 0 0
  let L := meridianShearBelt S g y
  let v := S.chartDy y 0 0+L 0 • orbitGenerator4 0 q+L 1 • orbitGenerator4 1 q
  have hq := S.chart_mem_section y ⟨hy.1.le,hy.2.le⟩ 0 0
  have hv : @inner ℝ Vec4 _ (S.gradR4 q) v=0 := by
    unfold v
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    change @inner ℝ Vec4 _ (S.gradR4 (S.chart y 0 0)) (S.chartDy y 0 0)+
      L 0*⟪S.gradR4 (S.chart y 0 0),orbitGenerator4 0 (S.chart y 0 0)⟫_ℝ+
      L 1*⟪S.gradR4 (S.chart y 0 0),orbitGenerator4 1 (S.chart y 0 0)⟫_ℝ=0
    rw [chartDy_tangent S hy 0 0,orbitGenerator4_tangent S hq 0,orbitGenerator4_tangent S hq 1]
    ring
  have he := D.section_metric_torus_invariant q hq a b v (orbitGenerator4 j q) hv
    (orbitGenerator4_tangent S hq j)
  have hzero : bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 v) (embed4_5 0 (orbitGenerator4 j q))=0 :=
    meridianShear_orthogonal_at_zeroAngles D hy j
  rw [hzero] at he
  have hq' : rotT2_4 a b q=S.chart y a b := by simp [q,S.chart_equivariant]
  have hv' : rotT2_4 a b v=S.chartDy y a b+L 0 • orbitGenerator4 0 (S.chart y a b)+
      L 1 • orbitGenerator4 1 (S.chart y a b) := by
    unfold v
    rw [rotT2_4_linear_add,rotT2_4_linear_add,rotT2_4_linear_smul,rotT2_4_linear_smul,
      ←chartDy_rot S hy a b,←orbitGenerator4_rot,←orbitGenerator4_rot,hq']
  rw [hv',←orbitGenerator4_rot,hq'] at he
  exact he

namespace MeridianShear5

variable {S : CompactT2HorizonShell3} (Q : MeridianShear5 S)

/-- The metric pulled back by the actual smooth shear has orthogonal
meridians in the original fixed shell coordinates. -/
theorem metric_meridian_orthogonal
    {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    (hχ : ∀ y∈Ioo (-1:ℝ) 1,
      HasDerivAt Q.χ₁ (meridianShearBelt S g y 0) y ∧
      HasDerivAt Q.χ₂ (meridianShearBelt S g y 1) y) :
    ∀ y∈Ioo (-1:ℝ) 1,∀ a b : ℝ,
      let x := embed4_5 0 (S.chart y a b)
      let dy := embed4_5 0 (S.chartDy y a b)
      bilinForm5 (Q.metric g x) dy (torusGen1_5 x)=0 ∧
      bilinForm5 (Q.metric g x) dy (torusGen2_5 x)=0 := by
  intro y hy a b
  let x := embed4_5 0 (S.chart y a b)
  let a' := a+Q.χ₁ y
  let b' := b+Q.χ₂ y
  let q' := S.chart y a' b'
  have hx := embedSection_maps S (S.chart_mem_section y ⟨hy.1.le,hy.2.le⟩ a b).1
  have hd := ((Q.forward_smooth.contDiffAt (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp))
  have he : Q.forward x=embed4_5 0 q' := by
    unfold MeridianShear5.forward x q' a' b'
    rw [proj4_embed4_5,S.chart_y_fn y ⟨hy.1.le,hy.2.le⟩,
      S.chart_equivariant]
    simp [embed4_5,mkVec5]
  have hdy := Q.forward_deriv_chartDy hy a b (hχ y hy).1 (hχ y hy).2
  change fderiv ℝ Q.forward x (embed4_5 0 (S.chartDy y a b))=
    embed4_5 0 (S.chartDy y a' b'+meridianShearBelt S g y 0 • orbitGenerator4 0 q'+
      meridianShearBelt S g y 1 • orbitGenerator4 1 q') at hdy
  have hZ₁ : torusGen1_5 x=embed4_5 0 (orbitGenerator4 0 (proj4 x)) := by
    rw [orbitGenerator4_coord]
    ext i; fin_cases i <;> simp [x,torusGen1_5,embed4_5,proj4,mkVec4,mkVec5]
  have hZ₂ : torusGen2_5 x=embed4_5 0 (orbitGenerator4 1 (proj4 x)) := by
    rw [orbitGenerator4_coord]
    ext i; fin_cases i <;> simp [x,torusGen2_5,embed4_5,proj4,mkVec4,mkVec5]
  change bilinForm5 (Q.metric g x) (embed4_5 0 (S.chartDy y a b)) (torusGen1_5 x)=0 ∧
    bilinForm5 (Q.metric g x) (embed4_5 0 (S.chartDy y a b)) (torusGen2_5 x)=0
  constructor
  · rw [metric,bilinForm5_pullback hd,hdy,hZ₁,Q.forward_deriv_orbitGenerator 0 hx,he,proj4_embed4_5]
    exact meridianShear_orthogonal_allAngles D hy a' b' 0
  · rw [metric,bilinForm5_pullback hd,hdy,hZ₂,Q.forward_deriv_orbitGenerator 1 hx,he,proj4_embed4_5]
    exact meridianShear_orthogonal_allAngles D hy a' b' 1

end MeridianShear5

/-- Existence of an actual collar shear preserving the given strict
subcritical inequality and all adapted geometric data while placing
the meridian orthogonally to the two genuine circle generators. -/
theorem exists_meridian_orthogonal_shear
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) (hΩ₁ : Ω₁≠0) (hIrr : Irrational (Ω₂/Ω₁))
    (hκ : ∀ x∈S.horizonSet5,S.horizonSurfaceGravity5 g x=0)
    (hsub : IsSubcriticalTwistHorizon5 S g Ω₁ Ω₂) :
    ∃ Q : MeridianShear5 S,
      FiveDimJetHorizonCollarData S (Q.metric g) Ω₁ Ω₂ ∧
      IsSubcriticalTwistHorizon5 S (Q.metric g) Ω₁ Ω₂ ∧
      ∀ y∈Ioo (-1:ℝ) 1,∀ a b : ℝ,
        let x := embed4_5 0 (S.chart y a b)
        let dy := embed4_5 0 (S.chartDy y a b)
        bilinForm5 (Q.metric g x) dy (torusGen1_5 x)=0 ∧
        bilinForm5 (Q.metric g x) dy (torusGen2_5 x)=0 := by
  obtain ⟨χ₁,χ₂,hχ₁,hχ₂,hdχ⟩ := exists_meridianShearAngles D
  let Q : MeridianShear5 S := ⟨χ₁,χ₂,hχ₁,hχ₂⟩
  exact ⟨Q,Q.metric_jet_data D hΩ₁ hIrr hκ,Q.metric_subcritical D hΩ₁ hIrr hκ hsub,
    Q.metric_meridian_orthogonal D hdχ⟩

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
