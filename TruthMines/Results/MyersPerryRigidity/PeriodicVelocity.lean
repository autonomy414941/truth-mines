module
public import TruthMines.Results.MyersPerryRigidity.TubeGenerators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover exterior Killing, stationarity, tangency and effective motion from a complete central flow. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Returns

variable {D : Tube} {X : VecField5} {Φ : ℝ → VecField5} (d : generates D X Φ)

namespace generates

include d

theorem stationary (ht : generates D timeField translate) : stationaryOn X D.region := by
  intro x hx t
  rw [← d.natural (ht.2 t).toMotion hx,HorizonTube.translate_rate]
  rfl

theorem tangent (x : Vec5) (hx : x ∈ horizon) : fderiv ℝ radius x (X x) = 0 := by
  have hm := D.contains hx
  have he : radius ∘ (fun s => Φ s x) = fun _ => (1:ℝ) :=
    funext fun s => (D.face ((d.2 s).maps hm)).mp
      (((d.2 s).param _ hm).trans (D.param_zero hx))
  have hd := d.1.ode _ hm 0
  have hr : 0 < radius (Φ 0 x) := by
    rw [d.1.initial _ hm,show radius x = 1 from hx]
    exact one_pos
  have hh := (radius_diff hr).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [he,d.1.initial _ hm] at hh
  exact hh.unique (hasDerivAt_const _ _)

theorem killing (x : Vec5) (hx : x ∈ D.region) (hp : 1 < radius x) (i j : I) :
    lieDerivMetric5 X D.physical x i j = 0 := by
  have hr (u v : Vec5) := d.1.rate D.regular_phys hx 0 u v
  have h := hr (basisVec5 i) (basisVec5 j)
  have hd : fderiv ℝ (Φ 0) x = ContinuousLinearMap.id ℝ Vec5 := (d.1.variational hx 0).1
  have hk (s : ℝ) := (d.2 s).isometry _ hx ((D.side hx).mp hp)
  simp only [hd,d.1.initial _ hx,ContinuousLinearMap.id_apply,hk] at h
  simpa [basisVec5,Pi.single_apply] using h.unique (hasDerivAt_const _ _)

theorem nontrivial {p : Vec5} (hp : p ∈ horizon) {i : I} (hi : X p i ≠ 0) {U : Set Vec5}
    (hu : U ⊆ D.region) (hc : ∃ r : ℝ, 0 < r ∧ band 1 (1+r) ⊆ U) :
    ∃ t, ∃ x ∈ U, Φ t x ≠ x := by
  obtain ⟨r,hr,hb⟩ := hc
  have ht : Tendsto (fun s : ℝ => s • p) (𝓝[>] 1) (𝓝 p) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun s : ℝ => s • p) (𝓝 1) (𝓝 ((1:ℝ) • p)) from
        (continuous_id.smul continuous_const).continuousAt.tendsto) (s := Ioi 1))
  have he := ((d.1.smooth.continuousOn.continuousAt
    (D.open_region.mem_nhds (D.contains hp))).eventually_ne
      (show X p ≠ 0 from fun h => hi (by rw [h];rfl)))
  have hs : Ioo 1 (1+r) ∈ 𝓝[>] (1:ℝ) := Ioo_mem_nhdsGT (lt_add_of_pos_right _ hr)
  obtain ⟨s,hx,h₀⟩ := ((ht.eventually he).and (eventually_mem_set.mpr hs)).exists
  have hm : s • p ∈ U := hb (by
    have hw := radius_mul (zero_lt_one.trans h₀.1) p
    rw [show radius p = 1 from hp,mul_one] at hw
    exact ⟨h₀.1.trans_eq hw.symm,hw.trans_lt h₀.2⟩)
  by_contra! h
  have heq : (fun t => Φ t (s • p)) = (fun _ => s • p) := funext fun t => h t _ hm
  have hd := d.1.ode _ (hu hm) 0
  rw [heq,d.1.initial _ (hu hm)] at hd
  exact hx (hd.unique (hasDerivAt_const _ _))

end generates

end Returns

end TruthMines.Results.MyersPerryRigidity
