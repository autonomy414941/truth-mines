module

public import TruthMines.Results.OpenErnstMap.Graph
public import TruthMines.Results.OpenErnstMap.Winding
public import TruthMines.Results.OpenErnstMap.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.OpenErnstMap

/-! # Pull the winding conclusion back to a spatial ball -/

variable {g : Sym2Field4} {U : Set Vec4} {ψ : Scalar} {p : Vec4} {Z : Height}

theorem Lifted.image_radius (h : Lifted g U ψ p Z)
    (ha : EitherDisk (symb g p) (restriction g ψ p Z) (normal g p Z)) :
    Radius g U ψ p := by
  obtain ⟨u,hu,hg⟩ := h.choose_disk ha
  obtain ⟨L,hL,hb⟩ := h.disk_bounds (a := symb g p) hu
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hb
  obtain ⟨N,c,R,hN,hc,hR,hf⟩ := hg.fills (hb.mono fun _ hx => hx.2.2.2)
  have hh : 0 < 2*L := by positivity
  refine ⟨N,c/(2*L)^N,min R (δ/2)*(2*L),hN,by positivity,by positivity,?_⟩
  intro r hr hr' b a ha
  have ht := lt_min_iff.mp ((div_lt_iff₀ hh).mpr hr')
  let y := complexify b (a - ψ p)
  have hy : ‖y‖ < c * (r / (2*L)) ^ N := by
    apply (Complex.norm_le_abs_re_add_abs_im y).trans_lt
    rw [div_pow, ← mul_div_assoc, mul_comm c, mul_div_assoc, mul_comm]
    exact ha
  obtain ⟨z,hz,he⟩ := hf _ (div_pos hr hh) ht.1 y hy
  rw [Metric.mem_ball,dist_zero_right] at hz
  have hq := hs (show z ∈ Metric.ball (0:ℂ) δ from by
    rw [Metric.mem_ball,dist_zero_right]; linarith only [hz,ht.2])
  refine ⟨_,hq.1,hq.2.1,hq.2.2.1.trans_lt ?_,congrArg Complex.re he,?_⟩
  · apply (mul_lt_mul_of_pos_left hz hL).trans_le
    rw [← mul_assoc, mul_comm L, mul_div_cancel₀ _ hh.ne']
  · have hv := congrArg Complex.im he
    change ψ _ - ψ p = a - ψ p at hv
    exact sub_left_inj.mp hv

theorem Pole.radius (h : Pole g U ψ p Z) (hp : ¬ PrehorizonAt g U p) :
    Radius g U ψ p := by
  obtain ⟨k,hk,hl,hh⟩ := h.finite hp
  by_cases he : Order (k+2) (restriction g ψ p Z)
  · have late : Late g U ψ p Z k := ⟨h,hk,hl,hh,he⟩
    by_cases ht : Xd g 3 p = 0
    · apply h.image_radius
      by_cases hf : Order (2*k+1) (restriction g ψ p Z)
      · right
        refine ⟨k,hk,hf,?_⟩
        rw [Pole.no_normal ht]
        exact late.vertical_term
      · have hv : Order k (normal g p Z) := by
          rw [Pole.no_normal ht]
          exact mapped hl (Frozen.proj 3)
        exact Or.inl (h.first_term hl hv (fun hb => hf (order_weaken hb (by omega))))
    exact late.radius ht
  exact h.image_radius (Or.inl (h.first_term hl
    (order_zero h.normal_smooth.self_of_nhds.continuousAt) he))

end TruthMines.Results.OpenErnstMap
end
