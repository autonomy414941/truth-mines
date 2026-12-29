module
public import TruthMines.Results.MyersPerryRigidity.RadialTravel
public import TruthMines.Results.MyersPerryRigidity.FlowAction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Completeness of stationary fields tangent to levels compact modulo time. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace Flow

variable {U : Set Vec5} {X : VecField5} {x : Vec5} {r : Scalar}

structure Conserved (U : Set Vec5) (X : VecField5) (r : Scalar) : Prop where
  diff : ∀ x ∈ U, DifferentiableAt ℝ r x
  tangent : ∀ x ∈ U, fderiv ℝ r x (X x) = 0

theorem Conserved.level (d : Conserved U X r) {a b t u : ℝ} {f : ℝ → Vec5}
    (hf : solution X U f (Ioo a b)) (ht : t ∈ Ioo a b) (hu : u ∈ Ioo a b) :
    r (f t) = r (f u) := by
  refine Crossing.constant (f := r ∘ f) ?_ ht hu
  intro s hs
  obtain ⟨h₁,h₂⟩ := hf _ hs
  exact ((d.diff _ h₂).hasFDerivAt.comp_hasDerivAt s h₁).congr_deriv (d.tangent _ h₂)

theorem Conserved.on_orbit (d : Conserved U X r) {F : ℝ → VecField5}
    (h : Solves X U F) (hx : x ∈ U) (t : ℝ) : r (F t x) = r x := by
  have hd (s) : HasDerivAt (fun u => r (F u x)) 0 s :=
    ((d.diff _ (h.maps s hx)).hasFDerivAt.comp_hasDerivAt s (h.ode x hx s)).congr_deriv
      (d.tangent _ (h.maps s hx))
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  exact he.trans (congrArg r (h.initial _ hx))

theorem Conserved.spans_time (d : Conserved U X r)
    (ds : System X U) (hu : ∀ t, MapsTo (translate t) U U) (ht : stationaryOn X U)
    (hx : x ∈ U) (hp : ∃ K, IsCompact K ∧ K ⊆ U ∧
      ∀ y ∈ U, r y = r x → zeroTime y ∈ K)
    {T : ℝ} (hT : 0 ≤ T) : spans X U x T := by
  obtain ⟨K,hk,hi,hk'⟩ := hp
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (ds.hv.continuousOn.mono hi)
  have hb (y) (hy : y ∈ U) (he : r y = r x) : ‖X y‖ ≤ C := by
    rw [← ht y hy (-(y 0))]
    exact hC _ (hk' y hy he)
  have hc := (norm_nonneg _).trans (hb x hx rfl)
  let R := ‖x‖ + C*T
  let H := fun z : ℝ × Vec5 => translate z.1 z.2
  have hh : Continuous H := by unfold H translate; fun_prop
  have hm (y) (hy : y ∈ U) (he : r y = r x) (hv : ‖y‖ ≤ R) :
      y ∈ H '' (Icc (-R) R ×ˢ K) := by
    have hr : |y 0| ≤ R := (PiLp.norm_apply_le y 0).trans hv
    exact ⟨(y 0,zeroTime y),⟨abs_le.mp hr,hk' y hy he⟩,undo y⟩
  apply ds.spans_of_confined hT ((isCompact_Icc.prod hk).image hh)
  · rintro _ ⟨w,hw,rfl⟩
    exact hu _ (hi hw.2)
  refine ⟨hm x hx rfl (le_add_of_nonneg_right (mul_nonneg hc hT)),?_⟩
  intro a f hf h₀ t ht' hT'
  have hz : (0:ℝ) ∈ Ioo (-a) a := ⟨by linarith [ht'.1,ht'.2],by linarith [ht'.1,ht'.2]⟩
  have he (s) (hs : s ∈ Ioo (-a) a) : r (f s) = r x :=
    (d.level hf hs hz).trans (congrArg r h₀)
  apply hm _ (hf t ht').2 (he t ht')
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun s => X (f s)) (fun _ hs => (hf _ hs).1.hasDerivWithinAt)
    (fun s hs => hb _ (hf _ hs).2 (he s hs)) (convex_Ioo _ _) hz ht'
  rw [h₀,sub_zero,Real.norm_eq_abs] at hv
  unfold R
  linarith only [norm_le_norm_sub_add (f t) x,hv,mul_le_mul_of_nonneg_left hT' hc]

theorem Conserved.complete (d : Conserved U X r)
    (ds : System X U) (hu : ∀ t, MapsTo (translate t) U U) (ht : stationaryOn X U)
    (hp : ∀ x ∈ U, ∃ K, IsCompact K ∧ K ⊆ U ∧
      ∀ y ∈ U, r y = r x → zeroTime y ∈ K) :
    Solves X U (run X U) := by
  have ha (x) (hx : x ∈ U) := ds.canonical (x := x) (fun _ => d.spans_time ds hu ht hx (hp x hx))
  exact ⟨ds.ho,ds.hv,fun t y hy => ((ha y hy).1 _ (mem_univ t)).2,
    fun y hy => (ha _ hy).2,fun y hy t => ((ha y hy).1 _ (mem_univ t)).1⟩

end Flow

end TruthMines.Results.MyersPerryRigidity
