module
public import WCCResearch.JetLimits

/-!
# Strict positivity and a nondegenerate metric at a positive limit
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship


namespace Weighted

open TopologicalSpace

instance block_complete (n : ℕ) : IsCompletelyMetrizableSpace (Block n) :=
  inferInstance

instance jets_complete : IsCompletelyMetrizableSpace Jets :=
  IsCompletelyMetrizableSpace.pi_countable (X := Block)

variable {X : Type} [TopologicalSpace X]

theorem continuous_readField {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : X → JetFamily F} (hj : Continuous (fun p => j p 0))
    {x : X → Space} (hx : Continuous x) (d : ℕ) :
    Continuous (fun p => readField d (j p) (x p)) := by
  have h := (((weight_cont.comp hx).pow (d+0)).inv₀
    (fun p => ne_of_gt (pow_pos (weight_pos (x p)) _))).smul (hj.eval hx)
  exact (continuousMultilinearCurryFin0 ℝ Space F).continuous.comp h

private theorem cont_add {E : Type} [NormedAddCommGroup E]
    {u : X → E} (hu : Continuous u) (v : E) :
    Continuous (fun p => u p + v) :=
  hu.add continuous_const

private theorem cont_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → E →L[ℝ] E →L[ℝ] ℝ} {v w : X → E} (hu : Continuous u) (hv : Continuous v)
    (hw : Continuous w) : Continuous (fun p => u p (v p) (w p)) :=
  (hu.clm_apply hv).clm_apply hw

theorem continuous_readFirst {j : X → Jets} (hj : Continuous j)
    {x : X → Space} (hx : Continuous x) :
    Continuous (fun p => readFirst (j p) (x p)) := by
  have hc := continuous_readField (j := fun p => firstPart (j p))
    (continuous_fst.comp ((continuous_apply 0).comp hj)) hx 1
  exact cont_add (E := Form) hc (innerSL ℝ)

theorem continuous_readSecond {j : X → Jets} (hj : Continuous j)
    {x : X → Space} (hx : Continuous x) :
    Continuous (fun p => readSecond (j p) (x p)) :=
  continuous_readField (j := fun p => secondPart (j p))
    (continuous_snd.comp ((continuous_apply 0).comp hj)) hx 2

def positive (j : Jets) : Prop := ∀ x v : Space, v ≠ 0 → 0 < readFirst j x v v

def testSet (n : ℕ) : Set (Space × Space) :=
  Metric.closedBall 0 (n : ℝ) ∩ {p | 1 ≤ (n:ℝ) * ‖p.2‖}

theorem testSet_compact (n : ℕ) : IsCompact (testSet n) :=
  (isCompact_closedBall ..).inter_right
    (isClosed_le continuous_const (continuous_const.mul continuous_snd.norm))

def positiveOn (n : ℕ) : Set Jets :=
  {j | ∀ p ∈ testSet n, 0 < readFirst j p.1 p.2 p.2}

private theorem pos_test_open (G : X → Space → Form)
    (hc : Continuous (fun p : X × Space => G p.1 p.2)) (n : ℕ) :
    IsOpen {x | ∀ p ∈ testSet n, 0 < G x p.1 p.2 p.2} := by
  let S : Set (X × Space × Space) := {p | 0 < G p.1 p.2.1 p.2.2 p.2.2}
  have hq : Continuous (fun p : X × Space × Space => G p.1 p.2.1 p.2.2 p.2.2) :=
    cont_pair (E := Space) (X := X × Space × Space) (u := fun p => G p.1 p.2.1)
      (v := fun p => p.2.2) (w := fun p => p.2.2)
      (hc.comp (continuous_fst.prodMk continuous_snd.fst)) continuous_snd.snd continuous_snd.snd
  have ho : IsOpen S := isOpen_lt continuous_const hq
  apply isOpen_iff_mem_nhds.mpr
  intro j hj
  have inc : {j} ×ˢ testSet n ⊆ S := by
    rintro ⟨k,p⟩ ⟨hk,hp⟩
    change k = j at hk
    subst k
    exact hj p hp
  obtain ⟨U,V,hu,_,hU,hV,hs⟩ := generalized_tube_lemma isCompact_singleton
    (testSet_compact n) ho inc
  exact mem_of_superset (hu.mem_nhds (hU (mem_singleton j)))
    (fun k hk p hp => hs (show (k,p) ∈ U ×ˢ V from ⟨hk,hV hp⟩))

theorem positiveOn_open (n : ℕ) : IsOpen (positiveOn n) :=
  pos_test_open readFirst (continuous_readFirst (X := Jets × Space)
    (j := Prod.fst) (x := Prod.snd) continuous_fst continuous_snd) n

theorem positive_iff (j : Jets) : positive j ↔ ∀ n, j ∈ positiveOn n := by
  constructor
  · intro h n p hp
    apply h
    intro hz
    have he : 1 ≤ (n:ℝ) * ‖p.2‖ := hp.2
    simp [hz] at he
    exact (not_le_of_gt zero_lt_one) he
  · intro h x v hv
    obtain ⟨n,hn⟩ := exists_nat_gt (max ‖(x,v)‖ ‖v‖⁻¹)
    apply h n (x,v)
    refine ⟨?_,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right]
      exact (le_max_left ..).trans hn.le
    · exact (div_le_iff₀ (norm_pos_iff.mpr hv)).mp
        (by rw [one_div]; exact (le_max_right ..).trans hn.le)

theorem positive_gdelta : IsGδ {j | positive j} := by
  rw [show {j | positive j} = ⋂ n, positiveOn n by
    ext j
    exact (positive_iff j).trans mem_iInter.symm]
  exact IsGδ.iInter (fun n => (positiveOn_open n).isGδ)

end Weighted
end TruthMines.Results.WeakCosmicCensorship
