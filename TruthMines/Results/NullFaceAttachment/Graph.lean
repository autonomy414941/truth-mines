module

public import TruthMines.Results.NullFaceAttachment.Transition
public import TruthMines.Results.NullFaceAttachment.LocalChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The transition has relatively closed graph and its attachment gives an actual exit chart -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open scoped Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "Iₑ" => 𝓘(ℝ, Event)

namespace Atlas

open Chart
attribute [local instance] Chart.formSpace Chart.formGroup

variable {M N : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N] [ConnectedSpace N]
  {G : LorentzianMetric I₄ M} {G' : ContinuousLorentzianMetric4 N} {ι : M → N}
  {g : Optical} {Φ : OpenPartialHomeomorph Event M} {γ : ℝ → N}
  (H : IsProperC0Extension4 G G' ι) {c : OpenPartialHomeomorph N Vec4}
  (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ N) {k : Event ≃L[ℝ] Vec4}
  (hk : MapsTo k (closedBall (0:Event) 1) c.target)

local notation "e₀" => pullbackChart4 H c hc (Φ 0)
local notation "Y₀" => change Φ e₀ k

lemma original {p : Event} (hp : p ∈ (Y₀).source) :
    c.symm (k (Y₀ p)) = ι (Φ p) := by
  rw [coord]
  exact c.left_inv (src.mp hp).2.1

include hk in
lemma closed_graph (h : OpticalPatch g G Φ) {p y : Event} (hp : p ∈ interiorBox)
    (hy : y ∈ ball (0 : Event) 1)
    (hpy : (p,y) ∈ closure {z : Event × Event | z.1 ∈ (Y₀).source ∧ Y₀ z.1 = z.2}) :
    p ∈ (Y₀).source ∧ Y₀ p = y := by
  have hp' : p ∈ Φ.source := h.domain.symm ▸ hp
  have hy' := hk (ball_subset_closedBall hy)
  have hl : ContinuousAt (fun z : Event × Event => ι (Φ z.1)) (p,y) :=
    H.smooth_emb.continuous.continuousAt.comp
      ((Φ.continuousAt hp').comp continuous_fst.continuousAt)
  have hr : ContinuousAt (fun z : Event × Event => c.symm (k z.2)) (p,y) :=
    (c.symm.continuousAt hy').comp (f := fun z : Event × Event => k z.2)
      (k.continuous.comp continuous_snd).continuousAt
  have he : c.symm (k y) = ι (Φ p) := by
    apply tendsto_nhds_unique_of_frequently_eq hr.tendsto hl.tendsto
    apply (mem_closure_iff_frequently.mp hpy).mono
    rintro ⟨q,v⟩ ⟨hq,hv⟩
    change Y₀ q = v at hv
    subst v
    exact original H hc hq
  have hh : e₀ (Φ p) = k y := by
    change c (ι (Φ p)) = _
    rw [← he,c.right_inv hy']
  have eq : Y₀ p = y := k.injective ((coord p).trans hh)
  refine ⟨src.mpr ⟨hp',?_,show Y₀ p ∈ ball 0 1 from eq.symm ▸ hy⟩,eq⟩
  change ι (Φ p) ∈ c.source
  rw [← he]
  exact c.map_target hy'

include hk in
lemma join_chart {z : N} (hz : z ∈ c.source) (hz' : c z = 0) (h : attaches Y₀) :
    joins Φ ι z := by
  obtain ⟨A⟩ := h.collar zero_lt_one
  have hr := half_lt_self A.hr.1
  have hs : side (A.r/2) ⊆ side A.r := fun _ h => ⟨h.1.trans hr.le,h.2⟩
  have ht : closedSide (A.r/2) ⊆ closedSide A.r := fun _ h => ⟨h.1.trans hr.le,h.2⟩
  have he : MapsTo (k ∘ A.label) (closedSide A.r) c.target :=
    fun _ hp => hk (ball_subset_closedBall (A.small hp))
  refine ⟨A.r/2,⟨half_pos A.hr.1,hr.trans_le A.hr.2⟩,c.symm ∘ k ∘ A.label,?_,?_,
    (c.continuousOn_symm.comp (k.continuous.comp_continuousOn A.cont) he).mono ht,
    (c.symm.injOn.comp (k.injective.injOn.comp A.inj (mapsTo_univ _ _)) ?_).mono ht⟩
  · intro p hp
    simp only [comp_apply,A.eqn (hs hp)]
    exact original H hc (A.src (hs hp))
  · simp only [comp_apply,A.zero,map_zero,← hz',c.left_inv hz]
  · exact he

end Atlas

end TruthMines.Results.NullFaceAttachment
