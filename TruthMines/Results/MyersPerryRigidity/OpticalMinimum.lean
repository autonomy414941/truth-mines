module
public import TruthMines.Results.MyersPerryRigidity.OpticalRaychaudhuri
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The expansion cannot have a negative minimum on the compact space of stationary orbits. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Multiplier
open Filter Topology
namespace Optics

variable {g : MetricField} {U : Set E} {x : Vec5}

theorem radius_translate (s : ℝ) (x : Vec5) : radius (translate s x) = radius x := by
  rw [radius,coords_translate,Ref.r_shift]
  rfl

theorem translate_mem (h : StationaryVacuum g U) (s : ℝ) : MapsTo (translate s) (region U) (region U) := by
  intro y hy
  constructor
  · change coords (translate s y) ∈ U
    rw [coords_translate]
    exact h.invariant s hy.1
  · change 0 < radius (translate s y)
    rw [radius_translate]
    exact hy.2

theorem invariant_deriv (h : StationaryVacuum g U) {u : Scalar}
    (hu : ContDiffOn ℝ ∞ u (region U)) (s : ℝ)
    (he : ∀ y ∈ region U, u (translate s y) = u y)
    (hx : x ∈ region U) (i : I) :
    pderiv5 i u (translate s x) = pderiv5 i u x := by
  have hp := region_patch h
  have hf : u =ᶠ[𝓝 x] u ∘ translate s := by
    filter_upwards [hp.ho.mem_nhds hx] with y hy
    exact (he y hy).symm
  have ht := (hasFDerivAt_id (𝕜 := ℝ) x).add_const (s • basisVec5 0)
  have hd := (diff hp (translate_mem h s hx) hu).hasFDerivAt.comp x ht
  exact DFunLike.congr_fun (hd.congr_of_eventuallyEq hf).fderiv.symm _

theorem invariant_metric (h : StationaryVacuum g U) (hx : x ∈ region U) (s : ℝ) :
    (g ∘ coords) (translate s x) = (g ∘ coords) x := by
  simp only [Function.comp_apply,coords_translate,h.stationary s _ hx.1]

theorem invariant_dr (h : StationaryVacuum g U) (hx : x ∈ region U) (s : ℝ) (i : I) :
    pderiv5 i radius (translate s x) = pderiv5 i radius x :=
  invariant_deriv h (region_radius _) s (fun _ _ => radius_translate s _) hx i

theorem invariant_norm (h : StationaryVacuum g U) (hx : x ∈ region U) (s : ℝ) :
    normSq (g ∘ coords) (translate s x) = normSq (g ∘ coords) x := by
  simp only [normSq,pair,grad,invariant_dr h hx s,invariant_metric h hx s]

theorem invariant_expansion (h : StationaryVacuum g U) (hx : x ∈ region U) (s : ℝ) :
    expansion (g ∘ coords) (translate s x) = expansion (g ∘ coords) x := by
  have hp := region_patch h
  have hf := invariant_deriv h (cd_norm h) s (fun _ hy => invariant_norm h hy s) hx
  have hd (i : I) := invariant_deriv h (cd_deriv hp (region_radius _) i) s
    (fun _ hy => invariant_dr h hy s i) hx
  have hg (i j : I) := invariant_deriv h (hp.hg i j) s (fun z hz =>
    congrFun (congrFun (invariant_metric h hz s) i) j) hx
  simp only [expansion,scalarBox,speed,radial,dotProduct,cov,christoffel5,Coordinate.christoffel,
    hf,hd,hg,invariant_dr h hx s,invariant_metric h hx s]

theorem level_min (h : StationaryVacuum g U) (hx : radius x = 1) :
    ∃ y : Vec5, radius y = 1 ∧ ∀ z : Vec5, radius z = 1 →
      expansion (g ∘ coords) y ≤ expansion (g ∘ coords) z := by
  let K := coords.symm '' Comparison.slice 1
  have hc : IsCompact K := (Comparison.compact_slice 1).image coords.symm.continuous
  have hk : K ⊆ horizon := by
    rintro _ ⟨y,hy,rfl⟩
    change r (coords (coords.symm y)) = 1
    rw [coords.apply_symm_apply]
    exact le_antisymm hy.2.2 hy.2.1
  have hm (z : Vec5) (hz : radius z = 1) : translate (-(coords z) 0) z ∈ K := by
    refine ⟨_,Comparison.shifted_mem (x := coords z) hz.ge hz.le,?_⟩
    rw [← coords_translate,coords.symm_apply_apply]
  obtain ⟨y,hy,he⟩ := hc.exists_isMinOn ⟨_,hm x hx⟩
    ((cd_expansion h).continuousOn.mono (hk.trans (covers h)))
  refine ⟨y,hk hy,fun z hz => ?_⟩
  exact (he (hm z hz)).trans_eq (invariant_expansion h (covers h hz) _)

theorem critical (h : StationaryVacuum g U) (hx : radius x = 1)
    (hm : ∀ y, radius y = 1 → expansion (g ∘ coords) x ≤ expansion (g ∘ coords) y) :
    speed (g ∘ coords) x/2 * expansion (g ∘ coords) x = screenSquare (g ∘ coords) x := by
  have ht := min_tangent hx (diff (region_patch h) (covers h hx) (cd_expansion h)) hm
    (vector (g ∘ coords) radius x) (by rw [pair_vector]; exact null h hx)
  rw [pair_vector,raychaudhuri h hx] at ht
  exact sub_eq_zero.mp ht

theorem nonneg (h : StationaryVacuum g U) (hi : Comparison.horizonInput (g ∘ coords))
    (hx : radius x = 1) : 0 ≤ expansion (g ∘ coords) x := by
  obtain ⟨y,hy,hm⟩ := level_min h hx
  have he := critical h hy hm
  apply le_trans _ (hm _ hx)
  exact nonneg_of_mul_nonneg_right (he.symm ▸ (optical_bound h hy).1) (half_pos (speed_pos h hi hy))

end Optics

end TruthMines.Results.MyersPerryRigidity
