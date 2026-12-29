module
public import WCCResearch.JetConvergence
public import WCCResearch.PositiveJets

/-!
# Recovering the native metric and second form

The connection and the two constraints are treated separately.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship


namespace Weighted

local notation "I" => 𝓘(ℝ,Space)
local notation "TS" => TangentSpace I
local notation "Pairing" => (fun x : Space => TS x →L[ℝ] TS x →L[ℝ] ℝ)

theorem read_first_jet (a : Data) : readFirst (jet a) = firstField a.datum := by
  funext x
  have h := convergence (a := fun _ => a) (j := jet a) tendsto_const_nhds x
  exact tendsto_nhds_unique h.1.val tendsto_const_nhds

theorem read_second_jet (a : Data) : readSecond (jet a) = secondField a.datum := by
  funext x
  have h := convergence (a := fun _ => a) (j := jet a) tendsto_const_nhds x
  exact tendsto_nhds_unique h.2.val tendsto_const_nhds

theorem positive_jet (a : Data) : positive (jet a) := by
  unfold positive
  rw [read_first_jet]
  exact a.datum.positive

theorem symmetric_limit {g : ℕ → Form} {b : Form}
    (hg : Tendsto g atTop (𝓝 b)) (hs : ∀ i u v, g i u v = g i v u)
    (u v : Space) : b u v = b v u :=
  tendsto_nhds_unique_of_eventuallyEq
    (eval_tendsto_const (eval_tendsto_const hg u) v)
    (eval_tendsto_const (eval_tendsto_const hg v) u) (Eventually.of_forall fun i => hs i u v)

theorem symmetric_first {j : Jets} (h : j ∈ closure (range jet)) (x u v : Space) :
    readFirst j x u v = readFirst j x v u := by
  obtain ⟨a,ha⟩ := sequence_in_range h
  exact symmetric_limit (convergence ha x).1.val
    (fun i => (a i).datum.metric.symmetric x) u v

theorem symmetric_second {j : Jets} (h : j ∈ closure (range jet)) (x u v : Space) :
    readSecond j x u v = readSecond j x v u := by
  obtain ⟨a,ha⟩ := sequence_in_range h
  exact symmetric_limit (convergence ha x).2.val
    (fun i => (a i).datum.second_symmetric x) u v

theorem injective_first {j : Jets} (hp : positive j) (x : Space) :
    Function.Injective (readFirst j x) := by
  intro u v h
  by_contra he
  have ht := hp x (u-v) (sub_ne_zero.mpr he)
  have hz : readFirst j x (u-v) = 0 := by
    rw [map_sub,h,sub_self]
  rw [hz] at ht
  exact lt_irrefl (0 : ℝ) ht

def readMetric {j : Jets} (h : j ∈ closure (range jet)) (hp : positive j) :
    PseudoRiemannianMetric I Space where
  form := fun x => readFirst j x
  smooth_form := (form_smooth_iff _).mpr (realizes_of_mem_closure h).smooth_first
  symmetric := symmetric_first h
  nondegenerate := injective_first hp

def readK (j : Jets) : ∀ x : Space, TS x →L[ℝ] TS x →L[ℝ] ℝ := fun x => readSecond j x

theorem readK_smooth {j : Jets} (h : j ∈ closure (range jet)) :
    ContMDiff I (ModelWithCorners.prod I 𝓘(ℝ, Form)) ∞
      (fun x => TotalSpace.mk' Form (E := Pairing) x (readK j x)) :=
  (form_smooth_iff (readK j)).mpr (realizes_of_mem_closure h).second

theorem mem_of_constraints {j : Jets} (h : j ∈ closure (range jet)) (hp : positive j)
    (hc : (readMetric h hp).SatisfiesVacuumConstraints (readK j)) : j ∈ range jet := by
  let a : Data := ⟨⟨readMetric h hp,hp,readK j,readK_smooth h,symmetric_second h,hc⟩,
    (realizes_of_mem_closure h).decay⟩
  have hd : deviation a = readDev j := by
    change readDev j + flatField - flatField = _
    abel
  refine ⟨a,?_⟩
  funext n
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro x
    rw [jet_fst,hd]
    exact ((realizes_of_mem_closure h).fst n x).symm
  · apply BoundedContinuousFunction.ext
    intro x
    rw [jet_snd]
    exact ((realizes_of_mem_closure h).snd n x).symm

end Weighted
end TruthMines.Results.WeakCosmicCensorship
