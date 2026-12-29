module
public import TruthMines.Results.MyersPerryRigidity.IsometryVariation
public import TruthMines.Results.MyersPerryRigidity.RadialTravel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Complete tangent flows and the infinitesimal centralizer on the time cover. -/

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

open Flow

variable {D : Tube} {X : VecField5} {x : Vec5}

namespace Infinitesimal

theorem stationary (d : Infinitesimal D X) (ht : ∀ t, Motion D (translate t)) :
    stationaryOn X D.region := by
  intro y hy s
  rw [← d.natural _ (ht s) y hy,HorizonTube.translate_rate]
  rfl

theorem level (d : Infinitesimal D X) {a b t u : ℝ} {f : ℝ → Vec5}
    (hf : solution X D.region f (Ioo a b)) (ht : t ∈ Ioo a b) (hu : u ∈ Ioo a b) :
    D.param (f t) = D.param (f u) := by
  refine Crossing.constant (f := D.param ∘ f) ?_ ht hu
  intro s hs
  obtain ⟨h₁,h₂⟩ := hf _ hs
  exact ((D.diff_param h₂).hasFDerivAt.comp_hasDerivAt s h₁).congr_deriv (d.tangent _ h₂)

theorem spans_time (d : Infinitesimal D X) (ht : ∀ t, Motion D (translate t))
    (hx : x ∈ D.region) {T : ℝ} (hT : 0 ≤ T) : spans X D.region x T := by
  obtain ⟨K,hk,hi,hk'⟩ := D.compact_level (D.valid hx)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (d.smooth.continuousOn.mono hi)
  have hb (y) (hy : y ∈ D.region) (he : D.param y = D.param x) : ‖X y‖ ≤ C := by
    rw [← d.stationary ht y hy (-(y 0))]
    exact hC _ (hk' y hy he)
  have hc := (norm_nonneg _).trans (hb x hx rfl)
  let R := ‖x‖ + C*T
  let H := fun z : ℝ × Vec5 => translate z.1 z.2
  have hh : Continuous H := by unfold H translate; fun_prop
  have hm (y) (hy : y ∈ D.region) (he : D.param y = D.param x) (hv : ‖y‖ ≤ R) :
      y ∈ H '' (Icc (-R) R ×ˢ K) := by
    have hr : |y 0| ≤ R := (PiLp.norm_apply_le y 0).trans hv
    exact ⟨(y 0,zeroTime y),⟨abs_le.mp hr,hk' y hy he⟩,undo y⟩
  have ds : System X D.region := ⟨D.open_region,d.smooth⟩
  apply ds.spans_of_confined hT ((isCompact_Icc.prod hk).image hh)
  · rintro _ ⟨w,hw,rfl⟩
    exact D.stable _ (hi hw.2)
  refine ⟨hm x hx rfl (le_add_of_nonneg_right (mul_nonneg hc hT)),?_⟩
  intro a f hf h₀ t ht' hT'
  have hz : (0:ℝ) ∈ Ioo (-a) a := ⟨by linarith [ht'.1,ht'.2],by linarith [ht'.1,ht'.2]⟩
  have he (s) (hs : s ∈ Ioo (-a) a) : D.param (f s) = D.param x :=
    (d.level hf hs hz).trans (congrArg D.param h₀)
  apply hm _ (hf t ht').2 (he t ht')
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun s => X (f s)) (fun _ hs => (hf _ hs).1.hasDerivWithinAt)
    (fun s hs => hb _ (hf _ hs).2 (he s hs)) (convex_Ioo _ _) hz ht'
  rw [h₀,sub_zero,Real.norm_eq_abs] at hv
  unfold R
  linarith only [norm_le_norm_sub_add (f t) x,hv,mul_le_mul_of_nonneg_left hT' hc]

theorem complete (d : Infinitesimal D X) (ht : ∀ t, Motion D (translate t)) :
    Solves X D.region (run X D.region) := by
  have ds : System X D.region := ⟨D.open_region,d.smooth⟩
  have ha (x) (hx : x ∈ D.region) := ds.canonical (x := x) (fun _ => d.spans_time ht hx)
  exact ⟨D.open_region,d.smooth,fun t y hy => ((ha y hy).1 _ (mem_univ t)).2,
    fun y hy => (ha _ hy).2,fun y hy t => ((ha y hy).1 _ (mem_univ t)).1⟩

theorem direction_of_tangent (d : Infinitesimal D X) (ht : ∀ t, Motion D (translate t))
    (hv : ∀ t, Motion D (D.orbit t)) : direction D X := by
  let F := run X D.region
  have h : Solves X D.region F := d.complete ht
  have he (s) (y) (hy : y ∈ D.region) : D.param (F s y) = D.param y := by
    have hf : solution X D.region (fun t => F t y) (Ioo (min 0 s - 1) (max 0 s + 1)) :=
      fun _ _ => ⟨h.ode _ hy _,h.maps _ hy⟩
    have h₀ := h.initial _ hy
    exact (d.level hf ⟨(sub_lt_self _ one_pos).trans_le (min_le_right _ _),
      (le_max_right _ _).trans_lt (lt_add_of_pos_right _ one_pos)⟩
      ⟨(sub_lt_self _ one_pos).trans_le (min_le_left _ _),
      (le_max_left _ _).trans_lt (lt_add_of_pos_right _ one_pos)⟩).trans (congrArg D.param h₀)
  have hc (s) (G) (hg : Motion D G) : commute D (F s) G := by
    intro y hy
    apply h.agree (f := fun t => G (F t y)) (hg.maps hy) _ (by rw [h.initial _ hy])
    intro t _
    have hm := h.maps t hy
    exact ⟨((hg.diff hm).hasFDerivAt.comp_hasDerivAt t (h.ode y hy t)).congr_deriv
      (d.natural _ hg _ hm),hg.maps hm⟩
  refine ⟨F,h,fun s => ⟨⟨⟨h.joint.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hy => ⟨mem_univ s,hy⟩),h.maps s,?_⟩,he s,?_,fun t => hc s _ (ht t),
      fun t => hc s _ (hv t)⟩,hc s⟩⟩
  · intro y hy
    exact h.isometry D.regular hy (fun t => d.killing _ (h.maps t hy)) s
  · intro y hy hp
    exact h.isometry D.regular_phys hy
      (fun t => d.exterior _ (h.maps t hy) (hp.trans_eq (he _ _ hy).symm)) s

end Infinitesimal

end Returns

end TruthMines.Results.MyersPerryRigidity
