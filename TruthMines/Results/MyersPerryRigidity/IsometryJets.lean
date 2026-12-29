module
public import TruthMines.Results.MyersPerryRigidity.ModerateJets
public import TruthMines.Results.MyersPerryRigidity.FrameBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Uniform bounds of every order along isometries on a compact invariant set. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
namespace Discount

open Returns Rigid

variable {U K : Set Vec5} {m : Sym2Field5}

def along (l : List Vec5) (F : Query → ℝ) (q : Query) :=
  jets l (fun y => F (q.1,y)) q.2

theorem smooth_along {S : Set Query} (ho : IsOpen S) {F : Query → ℝ}
    (hf : ContDiffOn ℝ ∞ F S) (l : List Vec5) : ContDiffOn ℝ ∞ (along l F) S := by
  induction l generalizing F with
  | nil => exact hf
  | cons v l ih =>
    let H := fun q => fderiv ℝ F q (0,v)
    have hh : ContDiffOn ℝ ∞ H S :=
      (hf.fderiv_of_isOpen ho (by simp : ∞ + 1 ≤ ∞)).clm_apply contDiffOn_const
    refine (ih hh).congr fun q hq => ?_
    unfold along
    rw [jets]
    let P := fun y : Vec5 => (q.1,y)
    refine jets_congr (ho.preimage (show Continuous P from continuous_const.prodMk continuous_id))
      ?_ l (show q.2 ∈ P ⁻¹' S from hq)
    intro y hy
    have h := (hf.contDiffAt (ho.mem_nhds (show (q.1,y) ∈ S from hy))).differentiableAt
      (by simp)
    exact DFunLike.congr_fun (h.hasFDerivAt.comp y ((hasFDerivAt_const q.1 y).prodMk
      (hasFDerivAt_id y))).fderiv v

theorem jet_limit {x : ℕ → Vec5} {F : ℕ → VecField5} {y : Vec5} {j : Frame}
    (h : Patch m U) (hF : ∀ n, Preserves m U (F n)) (hy : y ∈ U) (hj : j.1 ∈ U)
    (hx : Tendsto x atTop (𝓝 y)) (hv : Tendsto (fun n => jet (F n) (x n)) atTop (𝓝 j))
    {u : Scalar} (hu : ContDiffOn ℝ ∞ u U) (l : List Vec5) :
    ∃ a, Tendsto (fun n => jets l (u ∘ F n) (x n)) atTop (𝓝 a) := by
  obtain ⟨H,hH⟩ := model h hy hj
  let b : Query := ((y,j),y)
  let q (n) : Query := ((x n,jet (F n) (x n)),x n)
  have ht : Tendsto q atTop (𝓝 b) := (hx.prodMk_nhds hv).prodMk_nhds hx
  have hc : ContinuousAt H b := hH.self_of_nhds.1.continuousAt
  have hb : H b = j := by
    apply tendsto_nhds_unique (hc.tendsto.comp ht)
    apply hv.congr'
    filter_upwards [ht.eventually hH] with n hn
    exact (hn.2 _ (hF n) rfl).symm
  have hU := hc.fst.preimage_mem_nhds (h.ho.mem_nhds
    (show (H b).1 ∈ U by rwa [hb]))
  obtain ⟨S,hS,ho,hb'⟩ := mem_nhds_iff.mp (inter_mem hH hU)
  let G := fun z => u (H z).1
  have hg : ContDiffOn ℝ ∞ G S := by
    intro z hz
    exact ((hu.contDiffAt (h.ho.mem_nhds (hS hz).2)).comp z
      (hS hz).1.1.fst).contDiffWithinAt
  have hh := (smooth_along ho hg l).continuousOn.continuousAt (ho.mem_nhds hb')
  refine ⟨_,(hh.tendsto.comp ht).congr' ?_⟩
  filter_upwards [ht.eventually (ho.mem_nhds hb')] with n hn
  have hp : Continuous (fun z : Vec5 => ((q n).1,z)) := continuous_const.prodMk continuous_id
  refine jets_congr (ho.preimage hp) ?_ l (show x n ∈ (fun z => ((q n).1,z)) ⁻¹' S from hn)
  intro z hz
  exact congrArg (fun w : Frame => u w.1) ((hS hz).1.2 (F n) (hF n) rfl)

theorem pullback_bounds (h : Patch m U)
    (hpos : ∀ z ∈ U, ∀ v : Vec5, v ≠ 0 → 0 < bilinForm5 (m z) v v)
    (hk : IsCompact K) (hi : K ⊆ U) {F : ℕ → VecField5} (hF : ∀ n, Preserves m U (F n))
    (hm : ∀ n, MapsTo (F n) K K) {u : Scalar} (hu : ContDiffOn ℝ ∞ u U) :
    UniformJets (interior K) (fun n => u ∘ F n) := by
  refine ⟨fun n => (hu.comp (hF n).smooth (hF n).maps).mono (interior_subset.trans hi),
    fun l => ?_⟩
  by_contra! hn
  choose r x hx hr using fun n : ℕ => hn n (Nat.cast_nonneg n)
  have hx' (n) : x n ∈ K := interior_subset (hx n)
  obtain ⟨C,hC⟩ := frame_bound h hpos hk hi ⟨_,hx' 0⟩
  let S := K ×ˢ Metric.closedBall (0 : Vec5 →L[ℝ] Vec5) C
  have hs : IsCompact S := hk.prod (isCompact_closedBall _ _)
  have ha (n) : (x n,jet (F (r n)) (x n)) ∈ K ×ˢ S := by
    have hf := hm (r n) (hx' n)
    refine ⟨hx' n,hf,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hC _ (hF _) _ (hx' n) hf
  obtain ⟨⟨y,j⟩,hj,φ,hφ,ht⟩ := (hk.prod hs).tendsto_subseq ha
  obtain ⟨a,hh⟩ := jet_limit h (fun n => hF (r (φ n))) (hi hj.1) (hi hj.2.1)
    (x := x ∘ φ) (continuousAt_fst.tendsto.comp ht) (continuousAt_snd.tendsto.comp ht) hu l
  have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop
  obtain ⟨n,hn₁,hn₂⟩ := ((hl.eventually (eventually_gt_atTop (|a|+1))).and
    (hh.abs.eventually (gt_mem_nhds (lt_add_of_pos_right _ one_pos)))).exists
  exact (hr (φ n)).not_ge (hn₂.le.trans hn₁.le)

end Discount

end TruthMines.Results.MyersPerryRigidity
