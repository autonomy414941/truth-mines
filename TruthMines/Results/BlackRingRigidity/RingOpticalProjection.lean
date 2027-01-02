/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingLevelVector
public import TruthMines.Results.MyersPerryRigidity.OpticalTrace
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! Tangent differentiation on the actual toroidal level, using its
jointly smooth band chart instead of homogeneous spherical dilation. -/

@[expose] public noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open TruthMines.Results.MyersPerryRigidity (coords coords_basis partial_coords)
open TruthMines.Results.MyersPerryRigidity.Multiplier (evaluate Scalar)
open TruthMines.Results.MyersPerryRigidity.Optics (cov)
namespace TruthMines.Results.BlackRingRigidity.RingOptics
open TruthMines.Results.BlackRingRigidity.RingModel
open TruthMines.Results.BlackRingRigidity.RingComparison
open TruthMines.Results.BlackRingRigidity.Toroidal

def level (ν : ℝ) : Scalar := rho ν ∘ coords
def domain (ν : ℝ) : Set Vec5 := coords ⁻¹' levelDomain ν

def project (ν b : ℝ) (x : Vec5) : Vec5 := coords.symm (bandTransport ν b (coords x))

def ray (ν : ℝ) (x : Vec5) : Vec5 := coords.symm (RingComparison.radial ν (coords x))

theorem domain_open (ν : ℝ) : IsOpen (domain ν) :=
  (levelDomain_open ν).preimage coords.continuous

theorem level_cd {ν : ℝ} (hν : 0<ν) : ContDiffOn ℝ ∞ (level ν) (domain ν) :=
  (contDiffOn_rho hν).comp coords.contDiff.contDiffOn (fun _ hx=>hx.1)

theorem horizon_mem {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : Vec5}
    (hx : level ν x=1) : x∈domain ν := by
  apply (levelDomain_iff hν (coords x)).mpr
  change validLevel ν (level ν x)
  rw [hx]
  exact ⟨zero_lt_one,by simpa using hν1⟩

theorem cov_level (ν : ℝ) (x : Vec5) : cov (level ν) x=rhoCov ν (coords x) := by
  ext i
  exact partial_coords i (rho ν) x

theorem ray_cd {ν : ℝ} (hν : 0<ν) : ContDiffOn ℝ ∞ (ray ν) (domain ν) :=
  coords.symm.contDiff.comp_contDiffOn ((radial_cd hν).comp coords.contDiff.contDiffOn
    (fun _ hx=>hx))

theorem ray_level {ν : ℝ} (hν : 0<ν) {x : Vec5} (hx : x∈domain ν) :
    fderiv ℝ (level ν) x (ray ν x)=1 := by
  rw [evaluate]
  have he (i : I) : pderiv5 i (level ν) x=rhoCov ν (coords x) i :=
    congrFun (cov_level ν x) i
  simp only [he,ray]
  change ∑ i, RingComparison.radial ν (coords x) i * rhoCov ν (coords x) i=1
  simpa only [mul_comm] using radial_level hν hx

theorem ray_cov {ν : ℝ} (hν : 0<ν) {x : Vec5} (hx : x∈domain ν) :
    cov (level ν) x ⬝ᵥ coords (ray ν x)=1 := by
  rw [dotProduct,← ray_level hν hx,evaluate]
  exact Finset.sum_congr rfl fun i _=>mul_comm _ _

theorem project_level {ν b : ℝ} (hν : 0<ν) (hb : validLevel ν b)
    {x : Vec5} (hx : x∈domain ν) : level ν (project ν b x)=b := by
  unfold level project
  rw [Function.comp_apply,coords.apply_symm_apply]
  exact bandTransport_level hν hb _ ((levelDomain_iff hν _).mp hx)

theorem project_identity {ν : ℝ} (hν : 0<ν) {x : Vec5} (hx : x∈domain ν) :
    project ν (level ν x) x=x := by
  unfold project
  change coords.symm (bandTransport ν (rho ν (coords x)) (coords x))=x
  rw [bandTransport_identity hν _ ((levelDomain_iff hν _).mp hx),coords.symm_apply_apply]

theorem joint_cd {ν b : ℝ} (hν : 0<ν) (hb : validLevel ν b)
    {x : Vec5} (hx : x∈domain ν) :
    ContDiffAt ℝ ∞ (fun z : ℝ×Vec5=>project ν z.1 z.2) (b,x) := by
  have hd : ContDiffAt ℝ ∞ (fun z : ℝ×Vec5=>(z.1,coords z.2)) (b,x) :=
    (contDiff_fst.prodMk (coords.contDiff.comp contDiff_snd)).contDiffAt
  have hB : ContDiffAt ℝ ∞ (fun z : ℝ×E=>bandTransport ν z.1 z.2) (b,coords x) :=
    bandTransport_contDiffAt hν hb (coords x) ((levelDomain_iff hν _).mp hx)
  have hBc : ContDiffAt ℝ ∞ ((fun z : ℝ×E=>bandTransport ν z.1 z.2) ∘
      (fun z : ℝ×Vec5=>(z.1,coords z.2))) (b,x) := hB.comp (b,x) hd
  change ContDiffAt ℝ ∞ (coords.symm ∘ ((fun z : ℝ×E=>bandTransport ν z.1 z.2) ∘
      (fun z : ℝ×Vec5=>(z.1,coords z.2)))) (b,x)
  exact coords.symm.contDiff.contDiffAt.comp (b,x) hBc

theorem project_cd {ν b : ℝ} (hν : 0<ν) (hb : validLevel ν b)
    {x : Vec5} (hx : x∈domain ν) : ContDiffAt ℝ ∞ (project ν b) x := by
  have hc : ContDiffAt ℝ ∞ (fun y : Vec5=>(b,y)) x :=
    (contDiff_const.prodMk contDiff_id).contDiffAt
  change ContDiffAt ℝ ∞ ((fun z : ℝ×Vec5=>project ν z.1 z.2) ∘ (fun y : Vec5=>(b,y))) x
  exact (joint_cd hν hb hx).comp x hc

theorem project_tangent {ν : ℝ} (hν : 0<ν) {x X : Vec5} (hx : x∈domain ν)
    (ht : fderiv ℝ (level ν) x X=0) :
    fderiv ℝ (project ν (level ν x)) x X=X := by
  let P : ℝ×Vec5→Vec5 := fun z=>project ν z.1 z.2
  have hv : validLevel ν (level ν x) := (levelDomain_iff hν _).mp hx
  have hP := (joint_cd hν hv hx).differentiableAt (by simp)
  have hR := ((level_cd hν).contDiffAt ((domain_open ν).mem_nhds hx)).differentiableAt (by simp)
  have hl : HasFDerivAt (fun y : Vec5=>(level ν y,y))
      ((fderiv ℝ (level ν) x).prod (ContinuousLinearMap.id ℝ Vec5)) x :=
    hR.hasFDerivAt.prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
  have hc : HasFDerivAt (fun y : Vec5=>(level ν x,y))
      ((0 : Vec5 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec5)) x :=
    (hasFDerivAt_const (𝕜:=ℝ) (level ν x) x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
  have he : (fun y=>P (level ν y,y))=ᶠ[𝓝 x] id := by
    filter_upwards [(domain_open ν).mem_nhds hx] with y hy
    exact project_identity hν hy
  have hi := ((HasFDerivAt.comp (f:=fun y : Vec5=>(level ν y,y)) x hP.hasFDerivAt hl).congr_of_eventuallyEq
    he.symm).fderiv
  rw [fderiv_id] at hi
  have hd := (HasFDerivAt.comp (f:=fun y : Vec5=>(level ν x,y)) x hP.hasFDerivAt hc).fderiv
  change fderiv ℝ (project ν (level ν x)) x =
    (fderiv ℝ P (level ν x,x)).comp _ at hd
  rw [hd,ContinuousLinearMap.comp_apply]
  have hh := DFunLike.congr_fun hi X
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply,_root_.zero_apply,ht] at hh ⊢
  exact hh.symm

theorem min_tangent {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x X : Vec5} {u : Scalar}
    (hx : level ν x=1) (hu : DifferentiableAt ℝ u x)
    (hmin : ∀ z,level ν z=1→u x≤u z) (ht : fderiv ℝ (level ν) x X=0) :
    fderiv ℝ u x X=0 := by
  have hr := horizon_mem hν hν1 hx
  have hb : validLevel ν 1 := ⟨zero_lt_one,by simpa using hν1⟩
  have hp : project ν 1 x=x := by simpa only [hx] using project_identity hν hr
  have hm : IsLocalMin (u ∘ project ν 1) x := by
    filter_upwards [(domain_open ν).mem_nhds hr] with y hy
    simpa only [Function.comp_apply,hp] using hmin _ (project_level hν hb hy)
  have hd := hm.fderiv_eq_zero
  rw [fderiv_comp x (show DifferentiableAt ℝ u (project ν 1 x) by rwa [hp])
    ((project_cd hν hb hr).differentiableAt (by simp))] at hd
  have ht' : fderiv ℝ (project ν 1) x X=X := by
    simpa only [hx] using project_tangent hν hr ht
  simpa only [ContinuousLinearMap.comp_apply,hp,ht',_root_.zero_apply]
    using DFunLike.congr_fun hd X

def rate (ν : ℝ) (u : Scalar) (x : Vec5) : ℝ := fderiv ℝ u x (ray ν x)

theorem proportional {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : Vec5} {u : Scalar}
    (hx : level ν x=1) (hu : DifferentiableAt ℝ u x)
    (hz : ∀ y,level ν y=1→u y=0) (i : I) :
    pderiv5 i u x=rate ν u x*cov (level ν) x i := by
  have hn := ray_level hν (horizon_mem hν hν1 hx)
  have ht : fderiv ℝ (level ν) x (basisVec5 i-cov (level ν) x i • ray ν x)=0 := by
    rw [map_sub,map_smul,hn,smul_eq_mul,mul_one]
    exact sub_self _
  have he := min_tangent hν hν1 hx hu (fun y hy=>by rw [hz _ hy,hz _ hx]) ht
  rw [map_sub,map_smul,smul_eq_mul,mul_comm,sub_eq_zero] at he
  exact he

end TruthMines.Results.BlackRingRigidity.RingOptics
