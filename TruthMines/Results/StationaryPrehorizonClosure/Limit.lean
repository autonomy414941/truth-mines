module

public import TruthMines.Results.StationaryPrehorizonClosure.Propagation
public import TruthMines.Results.StationaryPrehorizonClosure.DiskBounds

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # Passing to the limiting prehorizon germ -/

theorem eq_zero_of_frequent {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [T1Space F] [Zero F] {x : E} {f : E → F} (hc : ContinuousAt f x)
    (hz : ∃ᶠ y in 𝓝 x, f y = 0) : f x = 0 := by
  by_contra hn
  exact hz (hc.eventually_ne hn)

theorem Disk.germ_closed {D : Disk} {x : Base} {K : ℝ}
    (hs : ∀ᶠ y in 𝓝 (x,(0 : Plane)), D.SmoothAt y)
    (ht : ∀ᶠ y in 𝓝 (x,(0 : Plane)), D.Tests K y)
    (hg : ∃ᶠ b in 𝓝 x, D.Germ b) : D.Germ x := by
  have he := hs.and (Disk.uniform_propagation hs ht)
  rw [nhds_prod_eq] at he
  obtain ⟨P,hP,Q,hQ,hh⟩ := eventually_prod_iff.mp he
  filter_upwards [hQ] with w hw
  have hz : ∃ᶠ b in 𝓝 x, D.Zero (b,w) :=
    (hg.and_eventually hP).mono fun _ hb => (hh hb.2 hw).2 hb.1
  have hv : D.SmoothAt (x,w) := (hh hP.self_of_nhds hw).1
  have hc : ContinuousAt (fun b : Base => (b,w)) x := continuousAt_id.prodMk continuousAt_const
  exact ⟨eq_zero_of_frequent (x := x) (f := fun b => D.u (b,w)) (hv.u.continuousAt.comp (f := fun b => (b,w)) hc) (hz.mono fun _ hy => hy.1),
    eq_zero_of_frequent (x := x) (f := fun b => D.z (b,w)) (hv.z.continuousAt.comp (f := fun b => (b,w)) hc) (hz.mono fun _ hy => hy.2)⟩

variable {g : Sym2Field4} {U : Set Vec4} {p : Vec4} {Z : Height}

namespace Stationary
variable (h : Stationary g U)
include h

theorem regular_lift (hr : Regular g U p) :
    ∃ Z, IsLift (A g 1) (A g 2) p Z := by
  let V := {q | Regular g U q}
  have ho : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ hx => h.regular_nhds hx
  have hd (i : Ix) : ContDiffOn ℝ ∞ (A g i) V :=
    fun _ hx => (h.smoothA hx i).contDiffWithinAt
  exact exists_lift ho (hd 1) (hd 2) hr

theorem prehorizon_of_germ (hr : Regular g U p) (hz : IsLift (A g 1) (A g 2) p Z)
    (k : ℝ) (hg : (onDisk g Z).Germ (k,p)) : PrehorizonAt g U p := by
  have hc := (disk_point_smooth hz.smooth.self_of_nhds).continuousAt
  have he : diskPoint Z (p,0) = p := by simp [diskPoint, hz.initial.self_of_nhds, pt_zero]
  have hm : ∀ᶠ s in 𝓝 (p,(0 : Plane)), Regular g U (diskPoint Z s) :=
    hc.eventually (by rw [he]; exact h.regular_nhds hr)
  apply h.prehorizon_of_leaf (f := heightAt Z p)
  refine ⟨hz.initial.self_of_nhds, ?_⟩
  filter_upwards [near_slice hz.smooth, near_slice hm, hg] with w hw hr' hg'
  obtain ⟨hu,hx,hy⟩ := Disk.zero_onDisk.mp hg'
  exact ⟨slice_smooth (f := Z) hw, hr', ((pack_zero_iff _ _ _).mp hu).1, hx, hy⟩

theorem limit_germ (hr : Regular g U p) (hz : IsLift (A g 1) (A g 2) p Z)
    (hp : ∃ᶠ q in 𝓝 p, PrehorizonAt g U q) : (onDisk g Z).Germ (gravity g p,p) := by
  obtain ⟨K,_,ht⟩ := h.disk_tests hz hr (gravity g p)
  apply Disk.germ_closed (h.smooth_disks hz hr _) ht
  have hc : ContinuousAt (fun q => (gravity g q,q)) p :=
    (h.smoothGravity hr).continuousAt.prodMk continuousAt_id
  have hh : ∃ᶠ q in 𝓝 p, (onDisk g Z).Germ (gravity g q,q) := by
    refine (hp.and_eventually (h.seed hz hr)).mono ?_
    intro q hq
    exact (hq.2 hq.1).mono fun _ hw => Disk.zero_onDisk.mpr hw
  exact fun hn => hh (hc.eventually hn)

theorem closed_prehorizon (hp : p ∈ U) (hc : 0 < g p 0 3)
    (hlim : p ∈ closure {q | PrehorizonAt g U q}) : PrehorizonAt g U p := by
  have he : ∃ᶠ q in 𝓝 p, PrehorizonAt g U q := mem_closure_iff_frequently.mp hlim
  have hx : X g p = 0 := eq_zero_of_frequent (h.smoothα hp 0).continuousAt
    (he.mono fun _ hq => hq.null)
  rw [h.sym hp 0 3] at hc
  have hr := h.regular_of_null hp hx hc
  obtain ⟨Z,hz⟩ := h.regular_lift hr
  exact h.prehorizon_of_germ hr hz _ (h.limit_germ hr hz he)

end Stationary

end TruthMines.Results.StationaryPrehorizonClosure
