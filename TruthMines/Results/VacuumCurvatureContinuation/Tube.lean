module

public import TruthMines.Results.VacuumCurvatureContinuation.Barrier
public import TruthMines.Results.VacuumCurvatureContinuation.Stationary

/-! # Propagating a compact family strictly inside an open tube -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Radial

variable {g : Tensor} {E : Tetrad} {R b : ℝ} {f : Family g E} {u : V}

def pass (f : Family g E) (S : Set Cart) : Set V :=
  {u | ∀ s ∈ Icc (0:ℝ) 1, (f.Z (s,u),shot u) ∈ S}

theorem pass_open (f : Family g E) {S : Set Cart} (ho : IsOpen S) : IsOpen (pass f S) := by
  apply isOpen_iff_mem_nhds.mpr
  intro v h
  have he := ho.preimage (f.smooth.continuous.prodMk (shot.continuous.comp continuous_snd))
  obtain ⟨U,W,_,hw,hs,hu,hh⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0:ℝ)) (b := 1)) (isCompact_singleton (x := v)) he
    (by rintro ⟨s,w⟩ ⟨ht,hv⟩; obtain rfl : w = v := hv; exact h s ht)
  exact mem_of_superset (hw.mem_nhds (hu rfl : v ∈ W))
    (fun w h' s ht => @hh (s,w) ⟨hs ht,h'⟩)

theorem pass_closed (f : Family g E) {S : Set Cart} (hc : IsClosed S) :
    IsClosed (pass f S) := by
  have he : pass f S = ⋂ s ∈ Icc (0:ℝ) 1, (fun u => (f.Z (s,u),shot u)) ⁻¹' S := by
    ext
    simp only [pass,mem_ofPred_eq,mem_iInter,mem_preimage]
  rw [he]
  exact isClosed_biInter fun _ _ => hc.preimage
    ((f.smooth.continuous.comp (continuous_const.prodMk continuous_id)).prodMk shot.continuous)

def core (R b : ℝ) : Set Cart := (deeper R b ×ˢ Metric.ball 1 1) ×ˢ Metric.ball 0 1

theorem core_open (R b : ℝ) : IsOpen (core R b) :=
  ((deeper_open _ _).prod Metric.isOpen_ball).prod Metric.isOpen_ball

theorem box_closed (R : ℝ) (hb : b < 0) : IsClosed (box R b) :=
  ((strip_compact R hb).isClosed.prod Metric.isClosed_closedBall).prod Metric.isClosed_closedBall

theorem core_box (R : ℝ) (hb : b < 0) : core R b ⊆ box R b :=
  Set.prod_mono (Set.prod_mono (deeper_strip R hb) Metric.ball_subset_closedBall)
    Metric.ball_subset_closedBall

theorem pass_holds (hf : box R b ⊆ f.D) (h : u ∈ pass f (box R b)) :
    Holds f R u := by
  refine ⟨fun s hs => hf (h s hs),fun s hs => (h s hs).1.1.1,?_⟩
  intro s hs
  rw [← dist_eq_norm]
  exact (h s hs).1.2

theorem backwards {a b : ℝ} {S U : Set V} (ho : IsOpen U) (hc : IsClosed S)
    (hu : U ⊆ S) {y : ℝ → V} (hy : ∀ t ∈ Icc a b, ContinuousAt y t)
    (hb : y b ∈ U)
    (step : ∀ t ∈ Ico a b, (∀ v ∈ Icc t b, y v ∈ S) → y t ∈ U) :
    ∀ t ∈ Icc a b, y t ∈ U := by
  have hcl : IsClosed ((y ⁻¹' S) ∩ Icc a b) := by
    rw [inter_comm]
    exact (show ContinuousOn y (Icc a b) from
      fun t ht => (hy t ht).continuousWithinAt).preimage_isClosed_of_isClosed isClosed_Icc hc
  have hs : Icc (α := ℝᵒᵈ) b a ⊆ y ⁻¹' S := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      (α := ℝᵒᵈ) (a := b) (b := a) (s := y ⁻¹' S) ?_ (hu hb) ?_
    · have he : Icc (α := ℝᵒᵈ) b a = Icc a b := Set.ext fun _ => and_comm
      rw [he]
      exact hcl
    intro t ht hv
    have he : t ∈ Icc a b := ⟨(show a < (t : ℝ) from ht.2).le,ht.1⟩
    have hh : y t ∈ U := by
      rcases he.2.eq_or_lt with h|h
      · rw [h]; exact hb
      exact step t ⟨he.1,h⟩ fun w hw => hv ⟨hw.2,hw.1⟩
    exact mem_nhdsWithin_of_mem_nhds ((hy t he).preimage_mem_nhds
      (mem_of_superset (ho.mem_nhds hh) hu))
  intro t ht
  rcases ht.2.eq_or_lt with rfl|h
  · exact hb
  exact step t ⟨ht.1,h⟩ fun v hv => hs ⟨hv.2,ht.1.trans hv.1⟩

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
