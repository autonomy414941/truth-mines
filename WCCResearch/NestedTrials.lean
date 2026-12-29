module
public import WCCResearch.TailCategory
public import WCCResearch.ReferencePatches
public import WCCResearch.ReferenceRule

/-!
# A countable system of patch tests inside each leading class

The sufficient direction only uses the proposed open patches and exact
exterior lifting. The converse for a specified parameter space separates
the geometric representation and finite stability hypotheses.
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

open TopologicalSpace Slices

variable {U : Set Data} {Y : Type} [MetricSpace Y]

abbrev Menu (U : Set Data) (Y : Type) := ∀ a : U, Y → Profile a.val

/-- Openness is built into this test and concerns both data and parameter. -/
def menuTrial (R : Menu U Y) (n : ℕ) : Set (U × Y) :=
  interior {p | fulfills p.1.val (R p.1 p.2) n}

/-- Only complete choices must be represented. -/
def Represents (R : Menu U Y) : Prop :=
  ∀ a : U, ∀ q : Profile a.val, (∀ n, fulfills a.val q n) →
    ∃ y, ∀ n, fulfills a.val (R a y) n

/-- Each finite test near a complete choice survives jointly in the
parameter and datum. The neighborhood may depend on n. -/
def StableAtComplete (R : Menu U Y) : Prop :=
  ∀ a : U, ∀ y, (∀ n, fulfills a.val (R a y) n) →
    ∀ n, ∀ᶠ p : U × Y in 𝓝 (a,y), fulfills p.1.val (R p.1 p.2) n

theorem meetsAll_censored (R : Menu U Y) :
    meetsAll (menuTrial R) ⊆ {a : U | censored a.val} := by
  rintro a ⟨y,hy⟩
  exact (censored_iff_profile a.val).mpr ⟨R a y,fun n =>
    interior_subset (s := {p : U × Y | fulfills p.1.val (R p.1 p.2) n})
      (a := (a, y)) (hy n)⟩

theorem meetsAll_eq_censored {R : Menu U Y} (hr : Represents R)
    (hs : StableAtComplete R) :
    meetsAll (menuTrial R) = {a : U | censored a.val} := by
  apply Subset.antisymm (meetsAll_censored R)
  intro a ha
  obtain ⟨q,hq⟩ := (censored_iff_profile a.val).mp ha
  obtain ⟨y,hy⟩ := hr a q hq
  exact ⟨y,fun n => mem_interior_iff_mem_nhds.mpr (hs a y hy n)⟩

theorem menuTrial_open (R : Menu U Y) (n : ℕ) : IsOpen (menuTrial R n) :=
  isOpen_interior

def classTrial (R : Menu U Y) (t : TailRange U) (n : ℕ) : Set (ClassData U t × Y) :=
  (fun p => (p.1.val,p.2)) ⁻¹' menuTrial R n

theorem classTrial_open (R : Menu U Y) (t : TailRange U) (n : ℕ) :
    IsOpen (classTrial R t n) :=
  (menuTrial_open R n).preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

variable [CompleteSpace Y] [SecondCountableTopology Y]

theorem censored_baire_of_menu {R : Menu U Y} (hr : Represents R)
    (hs : StableAtComplete R) : BaireMeasurableSet {a : U | censored a.val} := by
  rw [← meetsAll_eq_censored hr hs]
  exact meetsAll_baire (menuTrial_open R)

theorem allTests_by_class (hu : IsOpen U) (glue : ExactLift U) (R : Menu U Y) :
    meetsAll (menuTrial R) ∈ residual U ↔
     ∀ᶠ t in residual (TailRange U), meetsAll (classTrial R t) ∈ residual (ClassData U t) := by
  let _ := tailRange_baire hu glue
  have hf (t : TailRange U) : SeparableSpace (ClassData U t) := by
    let _ := classMap_fiber_second t
    infer_instance
  have hb (t : TailRange U) : BaireSpace (ClassData U t) := by
    let _ := classMap_fiber_polish hu.isGδ t
    infer_instance
  exact residual_iff_fibers (continuous_classMap U) (classMap_open glue)
    hf hb (meetsAll_baire (menuTrial_open R))

omit [CompleteSpace Y] [SecondCountableTopology Y] in
/-- The datum supplying the exact exterior can be chosen independently for
each class. Each finite density test can use only compact changes of it. -/
def NestedOnClasses (R : Menu U Y) (b : ℕ → Set Y) : Prop :=
  ∀ᶠ t in residual (TailRange U), ∀ a : ClassData U t,
    OpenPatches {z : ClassData U t | SameEnd z.val.val a.val.val} b (classTrial R t)

theorem nested_iff_allTests (hu : IsOpen U) (glue : ExactLift U) (R : Menu U Y)
    {b : ℕ → Set Y} (hb : IsTopologicalBasis (range b)) :
    NestedOnClasses R b ↔ meetsAll (menuTrial R) ∈ residual U := by
  rw [allTests_by_class hu glue]
  constructor
  · intro h
    filter_upwards [h] with t ht
    obtain ⟨a,ha⟩ := classMap_surjective U t
    exact meetsAll_of_patches (ht ⟨a,ha⟩)
  · intro h
    filter_upwards [h] with t ht
    intro a
    let _ := classMap_fiber_polish hu.isGδ t
    exact patches_of_meetsAll (dense_sameEnd_in_class glue t a) hb (classTrial_open R t) ht

theorem claim_of_nested_classes (hu : IsOpen U) (hd : Dense U) (glue : ExactLift U)
    (R : Menu U Y) {b : ℕ → Set Y} (hb : IsTopologicalBasis (range b))
    (h : NestedOnClasses R b) : Claim.weakCosmicCensorship := by
  apply claim_iff_residual.mpr
  apply (residual_iff_patch hu hd _).mpr
  exact mem_of_superset ((nested_iff_allTests hu glue R hb).mp h) (meetsAll_censored R)

theorem claim_iff_nested_classes (hu : IsOpen U) (hd : Dense U) (glue : ExactLift U)
    {R : Menu U Y} (hr : Represents R) (hs : StableAtComplete R)
    {b : ℕ → Set Y} (hb : IsTopologicalBasis (range b)) :
    Claim.weakCosmicCensorship ↔ NestedOnClasses R b := by
  rw [nested_iff_allTests hu glue R hb, meetsAll_eq_censored hr hs, claim_iff_residual]
  exact residual_iff_patch hu hd _


end Weighted
end TruthMines.Results.WeakCosmicCensorship
