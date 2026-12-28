module

public import TruthMines.Results.WeylBlackLens.Reconstruction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Directions adjacent to each turning point
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace VacuumExterior

variable {w : Weyl} {e : Pattern} {x i j : ℝ} {d : End}

theorem before_site {A : Chain} {h X : ℝ} (hi : i ∈ A.sites) (hb : h ≤ i)
    (hx : i < X) (hm : ∀ j ∈ A.sites, j < X → j ≤ i) : A.previous h X = i := by
  unfold Chain.previous
  apply le_antisymm
  · apply Finset.max'_le
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hb
    obtain ⟨hg,hg'⟩ := Finset.mem_filter.mp hj
    exact hm _ hg hg'
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hi,hx⟩))

theorem on_axis (h : VacuumExterior w e) (d : End) (hx : e.h < x) :
    e.n (d.height e.h x) = (e.chain d).direction e.h x := by
  cases d
  · simp [Pattern.n,Pattern.chain,End.height,sub_neg.mpr hx]
  · simp [Pattern.n,Pattern.chain,End.height,(h.length.trans hx.le).not_gt,hx]

theorem outside_n (h : VacuumExterior w e) (d : End) {x : ℝ}
    (hx : (e.chain d).tip < x) :
    e.n (d.height e.h x) = d.unit := by
  have ha := h.ends d
  have hh := (ha.bounds _ ha.last).1
  rw [h.on_axis d (hh.trans_lt hx),Chain.direction,
    before_site ha.last hh hx (fun j hj _ => (ha.bounds j hj).2),ha.far]
  cases d <;> ext i <;> fin_cases i <;>
    norm_num [rotation,End.standard,End.unit,End.index,Pi.single_apply]

theorem at_infinity (h : VacuumExterior w e) (d : End) :
    ∀ᶠ x in d.far, e.n x = d.unit := by
  cases d
  · filter_upwards [eventually_lt_atBot (e.h-e.left.tip)] with x hx
    have hh := h.outside_n .left (x := e.h-x) (by change e.left.tip < _; linarith)
    simpa [End.height] using! hh
  · exact (eventually_gt_atTop e.right.tip).mono fun _ hx => h.outside_n .right hx

theorem site_mem (hi : i ∈ (e.chain d).sites) : d.height e.h i ∈ e.endpoints := by
  cases d
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_,hi,rfl⟩))
  · exact Finset.mem_union.mpr (Or.inl hi)

theorem outward (h : VacuumExterior w e) (hi : i ∈ (e.chain d).sites) :
    e.face d (d.height e.h i) = rotation ((e.chain d).rod i) := by
  have hf := (d.to_out e.h i).eventually (h.face_n d (site_mem hi))
  have hc := End.right.nearby hi
  obtain ⟨z,hz,⟨_,he⟩,_,_,ht⟩ := ((show ∀ᶠ z in 𝓝[>] i, i < z from
    self_mem_nhdsWithin).and (hf.and hc)).exists
  have hb := ((h.ends d).bounds i hi).1
  rw [← he,h.on_axis d (hb.trans_lt hz),Chain.direction,before_site hi hb hz]
  intro j hj hjz
  have hg : j ∈ End.left.side (e.chain d).sites z := End.mem_side.mpr ⟨hj,hjz⟩
  change End.left.side _ _ = insert i (End.left.side _ _) at ht
  rw [ht,Finset.mem_insert,End.mem_side] at hg
  exact hg.elim (fun h => h.le) (fun h => le_of_lt h.2)

theorem inward (h : VacuumExterior w e) (hi : i ∈ (e.chain d).sites)
    (hj : j ∈ (e.chain d).sites) (ha : adjacent (e.chain d).sites i j) :
    e.face d.other (d.height e.h j) = rotation ((e.chain d).rod i) := by
  have hf := (d.to_in e.h j).eventually (h.face_n d.other (site_mem hj))
  obtain ⟨z,⟨_,he⟩,hz,hz'⟩ := (hf.and ((show ∀ᶠ z in 𝓝[<] j, z < j from
    self_mem_nhdsWithin).and ((eventually_gt_nhds ha.1).filter_mono nhdsWithin_le_nhds))).exists
  have hb := ((h.ends d).bounds i hi).1
  rw [← he,h.on_axis d (hb.trans_lt hz'),Chain.direction,before_site hi hb hz']
  exact fun t ht th => (ha.2 t ht).resolve_right (th.trans hz).not_ge

end VacuumExterior

end

end TruthMines.Results.WeylBlackLens
