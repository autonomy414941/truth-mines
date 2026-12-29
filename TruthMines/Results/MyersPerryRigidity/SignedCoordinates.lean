module
public import TruthMines.Results.MyersPerryRigidity.RadialSection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass between full radial bands and invariant subtubes. The width
is uniform modulo time translations, with no requirement that a radial
band itself be invariant under the horizon flow. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open Optics
namespace SignedTube

variable (T : SignedTube)

def param (x : Vec5) : ℝ := (T.inverse x).1
def foot (x : Vec5) : Vec5 := (T.inverse x).2

theorem param_smooth : ContDiffOn ℝ ∞ T.param T.region := T.smooth_inverse.fst

theorem foot_smooth : ContDiffOn ℝ ∞ T.foot T.region := T.smooth_inverse.snd

theorem valid {x : Vec5} (hx : x ∈ T.region) : T.param x ∈ Ioo (-T.width) T.width :=
  (T.inverse_mem hx).1

theorem base {x : Vec5} (hx : x ∈ T.region) : T.foot x ∈ horizon :=
  (T.inverse_mem hx).2

theorem recover_point {x : Vec5} (hx : x ∈ T.region) :
    T.chart (T.param x,T.foot x) = x := T.right hx

theorem contains : horizon ⊆ T.region := by
  intro p hp
  rw [← T.zero p hp]
  exact T.coordinates ⟨⟨neg_lt_zero.mpr T.pos,T.pos⟩,hp⟩

theorem read {s : ℝ} {y : Vec5} (hs : s ∈ Ioo (-T.width) T.width) (hy : y ∈ horizon) :
    T.param (T.chart (s,y)) = s :=
  congrArg Prod.fst (T.left (show (s,y) ∈ Ioo (-T.width) T.width ×ˢ horizon from ⟨hs,hy⟩))

theorem param_zero {x : Vec5} (hx : x ∈ horizon) : T.param x = 0 := by
  simpa only [T.zero _ hx] using T.read ⟨neg_lt_zero.mpr T.pos,T.pos⟩ hx

theorem face {x : Vec5} (hx : x ∈ T.region) : T.param x = 0 ↔ radius x = 1 := by
  refine ⟨fun h => ?_,fun h => T.param_zero h⟩
  have he := T.recover_point hx
  rw [h,T.zero _ (T.base hx)] at he
  exact (congrArg radius he.symm).trans (T.base hx)

theorem side {x : Vec5} (hx : x ∈ T.region) : 1 < radius x ↔ 0 < T.param x := by
  simpa only [T.recover_point hx] using T.exterior _ (T.valid hx) _ (T.base hx)

theorem time {x : Vec5} (hx : x ∈ T.region) (t : ℝ) :
    translate t x = T.chart (T.param x, translate t (T.foot x)) := by
  have he := T.time_chart t _ (T.valid hx) _ (T.base hx)
  rwa [T.recover_point hx] at he

theorem stable (t : ℝ) : MapsTo (translate t) T.region T.region := by
  intro x hx
  rw [T.time hx t]
  exact T.coordinates ⟨T.valid hx,translate_horizon t (T.base hx)⟩

def part (a : ℝ) : Set Vec5 := {x | x ∈ T.region ∧ |T.param x| < a}

theorem open_part (a : ℝ) : IsOpen (T.part a) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hn := T.open_region.mem_nhds hx.1
  exact inter_mem hn (((T.param_smooth.continuousOn.continuousAt hn).abs).eventually
    (gt_mem_nhds hx.2))

theorem time_param {x : Vec5} (hx : x ∈ T.region) (t : ℝ) :
    T.param (translate t x) = T.param x := by
  rw [T.time hx t,T.read (T.valid hx) (translate_horizon t (T.base hx))]

theorem covers_part {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ band (1-δ) (1+δ) ⊆ T.part a := by
  have hi : Section.level 1 ⊆ T.part a := by
    intro x hx
    exact ⟨T.contains hx.2,by rw [T.param_zero hx.2,abs_zero]; exact ha⟩
  obtain ⟨δ,hδ,h⟩ := Section.thicken (T.open_part a) hi
  refine ⟨δ,hδ,fun x hx => ?_⟩
  let y := translate (-(x 0)) x
  have ht : y 0 = 0 := by simp [y,translate,basisVec5]
  have hy : y ∈ T.part a := h y ht (by
    rw [show radius y = radius x from radius_translate _ _]
    exact abs_le.mpr (by constructor <;> linarith [hx.1,hx.2]))
  have he : translate (x 0) y = x := by simp [y,translate,add_assoc]
  rw [← he]
  exact ⟨T.stable _ hy.1,by rw [T.time_param hy.1]; exact hy.2⟩

theorem compact_part :
    ∃ K : Set Vec5, IsCompact K ∧ K.Nonempty ∧ K ⊆ T.region ∧
      ∃ t : ℝ, 0 < t ∧ ∀ x ∈ T.part t, x 0 = 0 → x ∈ K := by
  let a := T.width / 2
  have ha : 0 < a := half_pos T.pos
  have hw : a < T.width := half_lt_self T.pos
  let S := Icc (-a) a ×ˢ Section.level 1
  have hk : IsCompact S := isCompact_Icc.prod (Section.compact_level _)
  have hn : S.Nonempty :=
    (show (Icc (-a) a).Nonempty from ⟨0,neg_nonpos.mpr ha.le,ha.le⟩).prod
      (Section.nonempty one_pos)
  have hi : S ⊆ Ioo (-T.width) T.width ×ˢ horizon :=
    fun _ hx => ⟨⟨(neg_lt_neg hw).trans_le hx.1.1,hx.1.2.trans_lt hw⟩,hx.2.2⟩
  let P := fun x : Vec5 => translate (-(x 0)) x
  have hc : Continuous P := by unfold P translate; fun_prop
  refine ⟨(P ∘ T.chart) '' S,hk.image_of_continuousOn
    (hc.comp_continuousOn (T.smooth_chart.continuousOn.mono hi)),hn.image _,?_,a,ha,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact T.stable _ (T.coordinates (hi hx))
  · intro x hx ht
    let p := T.foot x
    let t := -(p 0)
    have hp : p ∈ horizon := T.base hx.1
    refine ⟨(T.param x,translate t p),
      ⟨Ioo_subset_Icc_self (abs_lt.mp hx.2),?_,translate_horizon _ hp⟩,?_⟩
    · simp [t,translate,basisVec5]
    · change P (T.chart (T.param x,translate t (T.foot x))) = x
      rw [← T.time hx.1]
      simp [P,translate,basisVec5,ht,add_assoc]

theorem inside_band {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ T.width ∧ T.part a ⊆ band (1-δ) (1+δ) := by
  let B := band (1-δ) (1+δ)
  obtain ⟨U,ho,he⟩ := continuousOn_iff'.mp T.smooth_chart.continuousOn B (Sweep.open_band _ _)
  have hU : ({0} : Set ℝ) ×ˢ Section.level 1 ⊆ U := by
    rintro ⟨_,p⟩ ⟨(rfl : _ = (0:ℝ)),hp⟩
    have hy : p ∈ horizon := hp.2
    have hb : T.chart (0,p) ∈ B := by
      rw [T.zero p hy]
      exact ⟨(sub_lt_self _ hδ).trans_eq hp.2.symm,hp.2.trans_lt (lt_add_of_pos_right _ hδ)⟩
    exact (he ▸ (show (0,p) ∈ T.chart ⁻¹' B ∩ (Ioo (-T.width) T.width ×ˢ horizon) from
      ⟨hb,⟨neg_lt_zero.mpr T.pos,T.pos⟩,hy⟩) :
      (0,p) ∈ U ∩ (Ioo (-T.width) T.width ×ˢ horizon)).1
  obtain ⟨J,V,hJ,_,hj,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton
    (Section.compact_level _) ho hU
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds (hj (mem_singleton 0)))
  refine ⟨min a T.width,lt_min ha T.pos,min_le_right _ _,fun x hx => ?_⟩
  let t := -(T.foot x 0)
  let y := translate t (T.foot x)
  have hy : y ∈ horizon := translate_horizon t (T.base hx.1)
  have hy' : y ∈ Section.level 1 := ⟨by simp [y,t,translate,basisVec5],hy⟩
  have hs : T.param x ∈ J := hball (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact hx.2.trans_le (min_le_left _ _))
  have hh : (T.param x,y) ∈ U ∩ (Ioo (-T.width) T.width ×ˢ horizon) :=
    ⟨hsub ⟨hs,hv hy'⟩,T.valid hx.1,hy⟩
  rw [← he] at hh
  have hb : T.chart (T.param x,y) ∈ B := hh.1
  rw [show T.chart (T.param x,y) = translate t x from (T.time hx.1 t).symm] at hb
  simpa only [B,band,mem_ofPred_eq,radius_translate] using hb

end SignedTube

end TruthMines.Results.MyersPerryRigidity
