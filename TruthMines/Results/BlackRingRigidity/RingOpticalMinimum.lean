/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingOpticalRaychaudhuri
import Mathlib.Tactic.Linarith

/-! The minimum of the expansion on the genuine compact toroidal section. -/

@[expose] public noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open TruthMines.Results.MyersPerryRigidity (scalarBox coords translate)
open TruthMines.Results.MyersPerryRigidity.Multiplier
open TruthMines.Results.MyersPerryRigidity.Optics (cov)
namespace TruthMines.Results.BlackRingRigidity.RingOptics
open TruthMines.Results.BlackRingRigidity.RingModel
open TruthMines.Results.BlackRingRigidity.RingComparison (radial_shift levelDomain_iff)

variable {ν : ℝ} {g : MetricField} {U : Set E} {x : Vec5}

theorem coords_translate (s : ℝ) (x : Vec5) : coords (translate s x)=shift s (coords x) :=
  TruthMines.Results.MyersPerryRigidity.coords_translate s x

theorem level_translate (ν s : ℝ) (x : Vec5) : level ν (translate s x)=level ν x := by
  unfold level
  rw [Function.comp_apply,coords_translate,rho_shift]
  rfl

theorem translate_mem (hν : 0<ν) (h : StationaryVacuum ν g U) (s : ℝ) :
    MapsTo (translate s) (region ν U) (region ν U) := by
  intro y hy
  constructor
  · change coords (translate s y)∈U
    rw [coords_translate]
    exact h.invariant s hy.1
  · change coords (translate s y)∈RingComparison.levelDomain ν
    rw [levelDomain_iff hν,coords_translate,rho_shift]
    exact (levelDomain_iff hν _).mp hy.2

theorem invariant_deriv (hν : 0<ν) (h : StationaryVacuum ν g U) {u : Scalar}
    (hu : ContDiffOn ℝ ∞ u (region ν U)) (s : ℝ)
    (he : ∀ y∈region ν U,u (translate s y)=u y) (hx : x∈region ν U) (i : I) :
    pderiv5 i u (translate s x)=pderiv5 i u x := by
  have hp := region_patch h
  have hf : u=ᶠ[𝓝 x] u ∘ translate s := by
    filter_upwards [hp.ho.mem_nhds hx] with y hy
    exact (he y hy).symm
  have ht := (hasFDerivAt_id (𝕜:=ℝ) x).add_const (s • basisVec5 0)
  have hd := (diff hp (translate_mem hν h s hx) hu).hasFDerivAt.comp x ht
  exact DFunLike.congr_fun (hd.congr_of_eventuallyEq hf).fderiv.symm _

theorem invariant_metric (h : StationaryVacuum ν g U) (hx : x∈region ν U) (s : ℝ) :
    (g ∘ coords) (translate s x)=(g ∘ coords) x := by
  simp only [Function.comp_apply,coords_translate,h.stationary s _ hx.1]

theorem invariant_dr (hν : 0<ν) (h : StationaryVacuum ν g U) (hx : x∈region ν U)
    (s : ℝ) (i : I) :
    pderiv5 i (level ν) (translate s x)=pderiv5 i (level ν) x :=
  invariant_deriv hν h (region_level hν _) s (fun _ _=>level_translate ν s _) hx i

theorem invariant_ray (hν : 0<ν) (hx : x∈domain ν) (s : ℝ) :
    ray ν (translate s x)=ray ν x := by
  unfold ray
  rw [coords_translate,radial_shift hν hx]

theorem invariant_norm (hν : 0<ν) (h : StationaryVacuum ν g U) (hx : x∈region ν U)
    (s : ℝ) : normSq ν (g ∘ coords) (translate s x)=normSq ν (g ∘ coords) x := by
  simp only [normSq,pair,grad,invariant_dr hν h hx s,invariant_metric h hx s]

theorem invariant_expansion (hν : 0<ν) (h : StationaryVacuum ν g U)
    (hx : x∈region ν U) (s : ℝ) :
    expansion ν (g ∘ coords) (translate s x)=expansion ν (g ∘ coords) x := by
  have hp := region_patch h
  have hf := invariant_deriv hν h (cd_norm hν h) s (fun _ hy=>invariant_norm hν h hy s) hx
  have hd (i : I) := invariant_deriv hν h (cd_deriv hp (region_level hν _) i) s
    (fun _ hy=>invariant_dr hν h hy s i) hx
  have hg (i j : I) := invariant_deriv hν h (hp.hg i j) s (fun z hz=>
    congrFun (congrFun (invariant_metric h hz s) i) j) hx
  simp only [expansion,scalarBox,speed,rate,evaluate,invariant_ray hν hx.2 s,cov,
    christoffel5,TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel,
    hf,hd,hg,invariant_dr hν h hx s,invariant_metric h hx s]

theorem level_min (hν : 0<ν) (hν1 : ν<1) (h : StationaryVacuum ν g U)
    (hx : level ν x=1) : ∃ y : Vec5,level ν y=1 ∧
      ∀ z : Vec5,level ν z=1→expansion ν (g ∘ coords) y≤expansion ν (g ∘ coords) z := by
  let K₀ : Set E := {z | z 0=0 ∧ 1≤rho ν z ∧ rho ν z≤1}
  let K := coords.symm '' K₀
  have hc : IsCompact K := (timeZero_shell_compact hν (by norm_num : (0:ℝ)≤1)
    (by simpa using hν1)).image coords.symm.continuous
  have hk : ∀ z∈K,level ν z=1 := by
    rintro _ ⟨z,hz,rfl⟩
    change rho ν (coords (coords.symm z))=1
    rw [coords.apply_symm_apply]
    exact le_antisymm hz.2.2 hz.2.1
  have hm (z : Vec5) (hz : level ν z=1) : translate (-(coords z) 0) z∈K := by
    refine ⟨shift (-(coords z) 0) (coords z),?_,?_⟩
    · change (shift (-(coords z) 0) (coords z)) 0=0 ∧
        1≤rho ν (shift (-(coords z) 0) (coords z)) ∧
        rho ν (shift (-(coords z) 0) (coords z))≤1
      rw [rho_shift]
      refine ⟨?_,(show rho ν (coords z)=1 from hz).ge,(show rho ν (coords z)=1 from hz).le⟩
      simp [shift,e]
    · rw [← coords_translate,coords.symm_apply_apply]
  obtain ⟨y,hy,he⟩ := hc.exists_isMinOn ⟨_,hm x hx⟩
    ((cd_expansion hν h).continuousOn.mono (fun z hz=>covers hν hν1 h (hk z hz)))
  refine ⟨y,hk y hy,fun z hz=>?_⟩
  exact (he (hm z hz)).trans_eq (invariant_expansion hν h (covers hν hν1 h hz) _)

theorem critical (hν : 0<ν) (hν1 : ν<1) (h : StationaryVacuum ν g U)
    (hx : level ν x=1) (hm : ∀ y,level ν y=1→
      expansion ν (g ∘ coords) x≤expansion ν (g ∘ coords) y) :
    speed ν (g ∘ coords) x/2*expansion ν (g ∘ coords) x=screenSquare ν (g ∘ coords) x := by
  have ht := min_tangent hν hν1 hx
    (diff (region_patch h) (covers hν hν1 h hx) (cd_expansion hν h)) hm
    (X:=vector (g ∘ coords) (level ν) x) (by rw [pair_vector]; exact null h hx)
  rw [pair_vector,raychaudhuri hν hν1 h hx] at ht
  exact sub_eq_zero.mp ht

theorem nonneg (hν : 0<ν) (hν1 : ν<1) (h : StationaryVacuum ν g U)
    (hi : ∀ y,level ν y=1→0<speed ν (g ∘ coords) y)
    (hx : level ν x=1) : 0≤expansion ν (g ∘ coords) x := by
  obtain ⟨y,hy,hm⟩ := level_min hν hν1 h hx
  have he := critical hν hν1 h hy hm
  apply le_trans _ (hm _ hx)
  exact nonneg_of_mul_nonneg_right (he.symm ▸ (optical_bound hν hν1 h hy).1) (half_pos (hi _ hy))

end TruthMines.Results.BlackRingRigidity.RingOptics
