module
public import WCCResearch.AffineGame
public import WCCResearch.RectangleTrials

/-!
# Exact obstruction for a joint spacetime certificate

This version need not assume that a successful reference persists for
any finite length. The dependence on the datum can factor through any
continuous readout, e.g. unweighted components on compact boxes.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

open Slices TopologicalSpace

variable {U : Set Data} {Y X : Type} [MetricSpace Y] [TopologicalSpace X]
    {read : Data → X} {d : Atlas U} {m : Marks U} {a : Models U}
    {b : ℕ → Set Y} {T : ℕ → ℕ → Set X} {L : ℕ → Set (X × Y)}

def solvable (read : Data → X) (d : Atlas U) (m : Marks U)
    (b : ℕ → Set Y) (T : ℕ → ℕ → Set X) : Prop :=
  ∀ᶠ t in residual (TailRange U), ¬Blocked (d t) b
    (letterTable (fun w => read (m t w).val.val) T)

variable [CompleteSpace Y] [SecondCountableTopology Y]

theorem solvable_iff (hu : IsOpen U) (glue : ExactLift U)
    (hdm : TestAtlas d m a) (hc : Continuous read)
    (hl : ∀ n, IsOpen (L n)) (ht : Labels L b T) :
    solvable read d m b T ↔
      {p : U | read p.val ∈ meetsAll L} ∈ residual U := by
  let E := {p : U | read p.val ∈ meetsAll L}
  have he : BaireMeasurableSet E := by
    let r (p : U × Y) := (read p.1.val,p.2)
    have hr : Continuous r :=
      (hc.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
    exact meetsAll_baire (U := fun n => r ⁻¹' L n) (fun n => (hl n).preimage hr)
  let _ := tailRange_baire hu glue
  have hf (t : TailRange U) : SeparableSpace (ClassData U t) := by
    let _ := classMap_fiber_second t
    infer_instance
  have hb (t : TailRange U) : BaireSpace (ClassData U t) := by
    let _ := classMap_fiber_polish hu.isGδ t
    infer_instance
  have eq (t : TailRange U) :
      (¬Blocked (d t) b (letterTable (fun w => read (m t w).val.val) T)) ↔
        {p : ClassData U t | p.val ∈ E} ∈ residual (ClassData U t) := by
    let _ := classMap_fiber_polish hu.isGδ t
    have hr : Continuous (fun p : ClassData U t => read p.val.val) :=
      hc.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (ht.pullback hr).play_iff_residual (hdm t).1 (hdm t).2.1
  apply Iff.trans _ (residual_iff_fibers (continuous_classMap U)
    (classMap_open glue) hf hb he).symm
  exact eventually_congr (Eventually.of_forall eq)

theorem claim_iff_labels (hu : IsOpen U) (hd : Dense U) (glue : ExactLift U)
    (hdm : TestAtlas d m a) (hc : Continuous read)
    (hl : ∀ n, IsOpen (L n)) (ht : Labels L b T)
    (hrep : ∀ p : U, censored p.val ↔ read p.val ∈ meetsAll L) :
    Claim.weakCosmicCensorship ↔ solvable read d m b T := by
  rw [solvable_iff hu glue hdm hc hl ht,claim_iff_residual]
  have e : Subtype.val ⁻¹' {p : Data | censored p} =
      {p : U | read p.val ∈ meetsAll L} := Set.ext hrep
  rw [← e]
  exact residual_iff_patch hu hd _

theorem claim_iff_rectangles (hu : IsOpen U) (hd : Dense U) (glue : ExactLift U)
    (hdm : TestAtlas d m a) (hc : Continuous read)
    {V : ℕ → ℕ → Set X} {W : ℕ → ℕ → Set Y}
    (hv : ∀ n r, IsOpen (V n r)) (hw : ∀ n r, IsOpen (W n r))
    (hb : IsTopologicalBasis (range b))
    (hrep : ∀ p : U, censored p.val ↔
      ∃ y : Y, ∀ n, ∃ r, read p.val ∈ V n r ∧ y ∈ W n r) :
    Claim.weakCosmicCensorship ↔ solvable read d m (labelPatch b) (gate V W b) := by
  apply claim_iff_labels hu hd glue hdm hc (rectangles_open hv hw)
    (rectangle_labels hv hw hb)
  intro p
  rw [hrep]
  simp [meetsAll,rectangles]


end Weighted
end TruthMines.Results.WeakCosmicCensorship
