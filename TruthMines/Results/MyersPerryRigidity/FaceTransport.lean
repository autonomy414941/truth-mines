module
public import TruthMines.Results.MyersPerryRigidity.AffineTube
public import TruthMines.Results.MyersPerryRigidity.SkewTransport
public import TruthMines.Results.MyersPerryRigidity.ProductDifferential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth stationary transport with zero data on the compact horizon section. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
open Congruence
open Crossing
namespace Tube.Affine
variable {m : Sym2Field5} {G : Set E} {N : VecField5} (T : Affine m G N)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : Vec5 × Y → Y}

theorem invariant (hF : Coeff F T.region) :
    Flow.Invariant (Crossing.system T.L F) (T.region ×ˢ univ) := by
  refine ⟨⟨T.open_region.prod isOpen_univ,
    (T.smooth.comp contDiffOn_fst (fun _ hz => hz.1)).prodMk hF.smooth⟩,
    fun s _ hz => ⟨T.stable s hz.1,mem_univ _⟩,?_⟩
  intro z hz t
  simp only [Crossing.system,Flow.shiftPhase,T.stationary _ hz.1 t,hF.stable _ hz.1 t]

theorem orbit {b : ℝ} (hb : b ≤ T.width) {p : Vec5} (hp : p ∈ horizon) :
    Flow.solution T.L T.region (fun s => T.chart (s,p)) (Ioo (-b) b) :=
  fun s hs => ⟨T.travels p hp s (T.sub_interval hb hs),T.coordinates ⟨T.sub_interval hb hs,hp⟩⟩

theorem zero_data [CompleteSpace Y] (hF : Coeff F T.region) :
    ∃ a : ℝ, 0 < a ∧ a ≤ T.width ∧ ∃ A : Vec5 → Y, Data A (T.part a) ∧
      Crossing.solves T.L F A (T.part a) ∧ ∀ p ∈ horizon, A p = 0 := by
  have hk := (Section.compact_level 1).prod (isCompact_singleton (x := (0:Y)))
  have hi : Section.level 1 ×ˢ ({0} : Set Y) ⊆ T.region ×ˢ (univ : Set Y) :=
    fun _ hy => ⟨T.contains hy.1.2,mem_univ _⟩
  obtain ⟨b,W,hb,_,hw,⟨D⟩⟩ := (T.invariant hF).near hk hi
  let a := min b T.width
  have ha : 0 < a := lt_min hb T.pos
  have hin : a ≤ T.width := min_le_right _ _
  have ht : Ioo (-a) a ⊆ Ioo (-b) b := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
    (min_le_left _ _)
  have h₀ : (0:ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha,ha⟩
  have hm {p : Vec5} (hp : p ∈ horizon) : (p,(0:Y)) ∈ Flow.resetPhase ⁻¹' W :=
    hw ⟨⟨time_zero _,(zero_radius p).trans hp⟩,rfl⟩
  let A := fun x => (D.flow (T.param x) (T.foot x,(0:Y))).2
  have hA : ContDiffOn ℝ ∞ A (T.part a) :=
    (D.smooth.comp (((T.param_smooth.mono (fun _ h => h.1)).prodMk
      ((T.foot_smooth.mono (fun _ h => h.1)).prodMk contDiffOn_const)) :
        ContDiffOn ℝ ∞ (fun x => (T.param x,T.foot x,(0:Y))) (T.part a))
      (fun _ hy => ⟨ht (abs_lt.mp hy.2),hm (T.base hy.1)⟩)).snd
  have he {p : Vec5} (hp : p ∈ horizon) {s : ℝ} (hs : s ∈ Ioo (-a) a) :
      A (T.chart (s,p)) = (D.flow s (p,(0:Y))).2 := by
    simp only [A,SignedTube.param,SignedTube.foot,T.left
      (show (s,p) ∈ Ioo (-T.width) T.width ×ˢ horizon from ⟨T.sub_interval hin hs,hp⟩)]
  refine ⟨a,ha,hin,A,⟨hA,?_⟩,?_,?_⟩
  · intro y hy t
    unfold A
    rw [T.time_param hy.1,T.time_foot hy.1,
      show (translate t (T.foot y),(0:Y)) = Flow.shiftPhase t (T.foot y,(0:Y)) from rfl,
      D.equivariant]
    rfl
  · intro y hy
    have hp := T.base hy.1
    have hs := abs_lt.mp hy.2
    have H : Flow.System T.L T.region := ⟨T.open_region,T.smooth⟩
    have h₁ := H.unique h₀ (base_solution (X := T.L) (F := F)
      (fun s ht' => D.ode _ (hm hp) s (ht ht'))) (T.orbit hin hp)
      (by rw [D.initial _ (hm hp),T.zero _ hp]) hs
    change (D.flow (T.param y) (T.foot y,(0:Y))).1 = T.chart (T.param y,T.foot y) at h₁
    rw [T.recover_point hy.1] at h₁
    have hd : DifferentiableAt ℝ A (T.chart (T.param y,T.foot y)) := by
      rw [T.recover_point hy.1]
      exact (hA.contDiffAt ((T.open_part a).mem_nhds hy)).differentiableAt (by simp)
    have h₂ := hd.hasFDerivAt.comp_hasDerivAt (T.param y)
      (T.travels _ hp _ (T.valid hy.1))
    have h₃ := (ContinuousLinearMap.snd ℝ Vec5 Y).hasFDerivAt.comp_hasDerivAt _
      (D.ode _ (hm hp) _ (ht hs)).1
    have hc : A ∘ (fun s => T.chart (s,T.foot y)) =ᶠ[𝓝 (T.param y)]
        fun t => (D.flow t (T.foot y,(0:Y))).2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht'
      exact he hp ht'
    have hh := h₂.unique (h₃.congr_of_eventuallyEq hc)
    rw [T.recover_point hy.1] at hh
    refine hh.trans (congrArg F ?_)
    exact Prod.ext h₁ rfl
  · intro y hy
    have hh := he hy h₀
    rw [T.zero _ hy,D.initial _ (hm hy)] at hh
    exact hh

end Tube.Affine

end TruthMines.Results.MyersPerryRigidity
