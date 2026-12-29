/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostDilation5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeBoostDilation5_deriv (S : CompactT2HorizonShell3) (h : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) (w : Vec5) :
    fderiv ℝ (nativeBoostDilation5 S h) x w=
      embed4_5 (w 0/h) (fderiv ℝ (nativeDilation4 S h) (proj4 x) (proj4 w)) := by
  have hd := ((nativeBoostDilation5_smooth S h).contDiffAt
    (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp)
  have hds := ((nativeDilation4_smooth S h).contDiffAt
    (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)
  have hp : proj4=(spatialProj45CLM : Vec5→Vec4) :=
    funext fun z => (spatialProj45CLM_apply z).symm
  rw [hp] at hds
  have hf := hds.hasFDerivAt.comp x spatialProj45CLM.hasFDerivAt
  ext i
  have hp' := DFunLike.congr_fun ((proj5CLM i).hasFDerivAt.comp x hd.hasFDerivAt).fderiv w
  change (fderiv ℝ (fun z=>nativeBoostDilation5 S h z i) x) w=
    (fderiv ℝ (nativeBoostDilation5 S h) x w) i at hp'
  rw [←hp']
  fin_cases i
  · change (fderiv ℝ (fun z : Vec5=>z 0/h) x) w=w 0/h
    have h0 := ((proj5CLM 0).hasFDerivAt (x:=x)).mul_const h⁻¹
    simpa [div_eq_mul_inv,proj5CLM,mul_comm] using DFunLike.congr_fun h0.fderiv w
  · change (fderiv ℝ (fun z=>nativeDilation4 S h (proj4 z) 0) x) w=
      (fderiv ℝ (nativeDilation4 S h) (proj4 x) (proj4 w)) 0
    have hh := DFunLike.congr_fun ((proj4CLM 0).hasFDerivAt.comp x hf).fderiv w
    change (fderiv ℝ (fun z=>(nativeDilation4 S h (spatialProj45CLM z)) 0) x) w=
      (fderiv ℝ (nativeDilation4 S h) (spatialProj45CLM x) (spatialProj45CLM w)) 0 at hh
    simp_rw [spatialProj45CLM_apply] at hh
    exact hh
  · change (fderiv ℝ (fun z=>nativeDilation4 S h (proj4 z) 1) x) w=
      (fderiv ℝ (nativeDilation4 S h) (proj4 x) (proj4 w)) 1
    have hh := DFunLike.congr_fun ((proj4CLM 1).hasFDerivAt.comp x hf).fderiv w
    change (fderiv ℝ (fun z=>(nativeDilation4 S h (spatialProj45CLM z)) 1) x) w=
      (fderiv ℝ (nativeDilation4 S h) (spatialProj45CLM x) (spatialProj45CLM w)) 1 at hh
    simp_rw [spatialProj45CLM_apply] at hh
    exact hh
  · change (fderiv ℝ (fun z=>nativeDilation4 S h (proj4 z) 2) x) w=
      (fderiv ℝ (nativeDilation4 S h) (proj4 x) (proj4 w)) 2
    have hh := DFunLike.congr_fun ((proj4CLM 2).hasFDerivAt.comp x hf).fderiv w
    change (fderiv ℝ (fun z=>(nativeDilation4 S h (spatialProj45CLM z)) 2) x) w=
      (fderiv ℝ (nativeDilation4 S h) (spatialProj45CLM x) (spatialProj45CLM w)) 2 at hh
    simp_rw [spatialProj45CLM_apply] at hh
    exact hh
  · change (fderiv ℝ (fun z=>nativeDilation4 S h (proj4 z) 3) x) w=
      (fderiv ℝ (nativeDilation4 S h) (proj4 x) (proj4 w)) 3
    have hh := DFunLike.congr_fun ((proj4CLM 3).hasFDerivAt.comp x hf).fderiv w
    change (fderiv ℝ (fun z=>(nativeDilation4 S h (spatialProj45CLM z)) 3) x) w=
      (fderiv ℝ (nativeDilation4 S h) (spatialProj45CLM x) (spatialProj45CLM w)) 3 at hh
    simp_rw [spatialProj45CLM_apply] at hh
    exact hh


lemma nativeBoostDilation5_calibrated_radius (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {h : ℝ} (hh : |h|≤1) {x : Vec5} (hx : x∈S.collarDomain5) :
    calR5 S g (nativeBoostDilation5 S h x)=h*calR5 S g x := by
  unfold nativeBoostDilation5 calR5 calR4 collingFactor4
  rw [proj4_embed4_5,nativeDilation4_radius S hh hx,nativeDilation4_meridian S hh hx]
  ring

def nativeDilationSpatialDerivative5 (S : CompactT2HorizonShell3) (h : ℝ) (x w : Vec5) : Vec4 :=
  fderiv ℝ (nativeDilation4 S h) (proj4 x) (proj4 w)

def nativeDilationTangent5 (S : CompactT2HorizonShell3) (h : ℝ) (x w : Vec5) : Vec4 :=
  S.tangentProj4 (nativeDilation4 S h (proj4 x)) (nativeDilationSpatialDerivative5 S h x w)

lemma nativeBoostDilation5_deriv_split (S : CompactT2HorizonShell3) {h : ℝ} (hh : |h|≤1)
    {x : Vec5} (hx : x∈S.collarDomain5) (w : Vec5) :
    fderiv ℝ (nativeBoostDilation5 S h) x w=
      (w 0/h) • horizonNullGen5 (nativeBoostDilation5 S h x)+
      embed4_5 0 (nativeDilationTangent5 S h x w)+
      (h*⟪S.gradR4 (proj4 x),proj4 w⟫_ℝ) • S.radialDir5 (nativeBoostDilation5 S h x) := by
  rw [nativeBoostDilation5_deriv S h hx]
  let V := nativeDilationSpatialDerivative5 S h x w
  let q := nativeDilation4 S h (proj4 x)
  have he : V=S.tangentProj4 q V+
      (h*⟪S.gradR4 (proj4 x),proj4 w⟫_ℝ) • S.gradR4 q := by
    unfold CompactT2HorizonShell3.tangentProj4
    rw [←nativeDilation4_deriv_normal S hh hx]
    change V=V-⟪S.gradR4 q,V⟫_ℝ • S.gradR4 q+⟪S.gradR4 q,V⟫_ℝ • S.gradR4 q
    abel
  change embed4_5 (w 0/h) V=_
  rw [he]
  change _=(w 0/h) • horizonNullGen5 (nativeBoostDilation5 S h x)+
    embed4_5 0 (S.tangentProj4 q V)+(h*⟪S.gradR4 (proj4 x),proj4 w⟫_ℝ) • S.radialDir5 (nativeBoostDilation5 S h x)
  unfold horizonNullGen5 CompactT2HorizonShell3.radialDir5 nativeBoostDilation5
  rw [proj4_embed4_5]
  ext i; fin_cases i <;> simp [embed4_5,mkVec5,basisVec5,EuclideanSpace.single,q]

/-- Actual dilation-chart metric pairing: all singular powers of
h cancel algebraically by the Gaussian-null gauge and the native
first/second lapse quotients. This identity is the starting point
for uniform curvature/connection estimates in the ambient shell. -/
theorem nativeBoostDilation5_metric_eq
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {h : ℝ} (hh : |h|≤1) (hn : h≠0) {x : Vec5} (hx : x∈S.collarDomain5) (u v : Vec5) :
    let y := nativeBoostDilation5 S h x
    let U := nativeDilationTangent5 S h x u
    let V := nativeDilationTangent5 S h x v
    bilinForm5 (pullbackSym2_5 (nativeBoostDilation5 S h) g x) u v=
      u 0*v 0*(calR5 S g x)^2*A y+
      u 0*(calR5 S g x*boostMixedCoeff5 B y (embed4_5 0 (nativeDilationSpatialDerivative5 S h x v))+
        ⟪S.gradR4 (proj4 x),proj4 v⟫_ℝ)+
      v 0*(calR5 S g x*boostMixedCoeff5 B y (embed4_5 0 (nativeDilationSpatialDerivative5 S h x u))+
        ⟪S.gradR4 (proj4 x),proj4 u⟫_ℝ)+
      bilinForm5 (g y) (embed4_5 0 U) (embed4_5 0 V) := by
  intro y U V
  have hy : y∈S.collarDomain5 := nativeBoostDilation5_maps S hh hx
  let K := horizonNullGen5 y
  let L := S.radialDir5 y
  have hsym := (D.vacuum.lorentzian y hy).isSymm
  have hr := nativeBoostDilation5_calibrated_radius S g hh hx
  change calR5 S g y=h*calR5 S g x at hr
  have hKK : bilinForm5 (g y) K K=(h*calR5 S g x)^2*A y := by
    have he := hA y hy
    rw [hr] at he
    simpa [K,bilinForm5,horizonNullGen5,basisVec5,EuclideanSpace.single,Fin.sum_univ_five] using he
  have hT (w : Vec5) :
      boostTangent4 S y (embed4_5 0 (nativeDilationSpatialDerivative5 S h x w))=
        nativeDilationTangent5 S h x w := by
    unfold boostTangent4 nativeDilationTangent5 y nativeBoostDilation5
    rw [proj4_embed4_5,proj4_embed4_5]
  have hKV : bilinForm5 (g y) K (embed4_5 0 V)=
      h*calR5 S g x*boostMixedCoeff5 B y (embed4_5 0 (nativeDilationSpatialDerivative5 S h x v)) := by
    change bilinForm5 (g y) (horizonNullGen5 y) (embed4_5 0 (nativeDilationTangent5 S h x v))=_
    rw [←hT v,boostMetric_mixed_eval hB hy,hr]
  have hUK : bilinForm5 (g y) (embed4_5 0 U) K=
      h*calR5 S g x*boostMixedCoeff5 B y (embed4_5 0 (nativeDilationSpatialDerivative5 S h x u)) := by
    rw [bilinForm5_symm hsym]
    change bilinForm5 (g y) (horizonNullGen5 y) (embed4_5 0 (nativeDilationTangent5 S h x u))=_
    rw [←hT u,boostMetric_mixed_eval hB hy,hr]
  have hKL : bilinForm5 (g y) K L=1 := by
    rw [bilinForm5_symm hsym,D.gaussian_null_gauge y hy]
    simp [K,horizonNullGen5,basisVec5,EuclideanSpace.single]
  have hLK : bilinForm5 (g y) L K=1 := by rw [bilinForm5_symm hsym,hKL]
  have hLL : bilinForm5 (g y) L L=0 := by rw [D.gaussian_null_gauge y hy]; rfl
  have hLV : bilinForm5 (g y) L (embed4_5 0 V)=0 := D.gaussian_null_gauge y hy _
  have hUL : bilinForm5 (g y) (embed4_5 0 U) L=0 := by rw [bilinForm5_symm hsym,D.gaussian_null_gauge y hy]; rfl
  have hd := ((nativeBoostDilation5_smooth S h).contDiffAt
    (S.isOpen_collarDomain5.mem_nhds hx)).differentiableAt (by simp)
  rw [bilinForm5_pullback hd,nativeBoostDilation5_deriv_split S hh hx,nativeBoostDilation5_deriv_split S hh hx]
  change bilinForm5 (g y) ((u 0/h) • K+embed4_5 0 U+(h*⟪S.gradR4 (proj4 x),proj4 u⟫_ℝ) • L)
    ((v 0/h) • K+embed4_5 0 V+(h*⟪S.gradR4 (proj4 x),proj4 v⟫_ℝ) • L)=_
  simp only [bilinForm5_add_left,bilinForm5_add_right,bilinForm5_smul_left,bilinForm5_smul_right,
    hKK,hKV,hKL,hLK,hLL,hLV,hUL,hUK,mul_zero,add_zero,mul_one]
  field_simp [hn]
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
