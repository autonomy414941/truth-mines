module
public import WCCResearch.SparseTrials
public import WCCResearch.TrialGame

/-!
# The countable obstruction for the marked vacuum claim

On a leading class, the table tests one fixed compact change per basic patch.
If generic censorship fails, a whole open patch obstructs every initial
reference index. The patch can depend on the selected reference menu.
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

abbrev Atlas (U : Set Data) := ∀ t : TailRange U, ℕ → Set (ClassData U t)
abbrev Marks (U : Set Data) := ∀ t : TailRange U, ℕ → ClassData U t

def TestAtlas (d : Atlas U) (m : Marks U) (a : Models U) : Prop :=
  ∀ t, IsTopologicalBasis (range (d t)) ∧ marked (d t) (m t) ∧
    ∀ w, SameEnd (m t w).val.val (a t).val.val

theorem atlas_exists (glue : ExactLift U) (a : Models U) :
    ∃ d m, TestAtlas d m a := by
  classical
  obtain ⟨D,hD⟩ := samples_exist glue a
  have aux (t : TailRange U) : ∃ d : ℕ → Set (ClassData U t),
      ∃ m : ℕ → ClassData U t, IsTopologicalBasis (range d) ∧ marked d m ∧
        ∀ w, SameEnd (m w).val.val (a t).val.val := by
    let _ := classMap_fiber_second t
    obtain ⟨d,hd⟩ := exists_seq_basis (ClassData U t)
    have h (w : ℕ) : ∃ z ∈ D t, (d w).Nonempty → z ∈ d w := by
      by_cases hw : (d w).Nonempty
      · obtain ⟨z,hz,hD'⟩ := (hD t).2.1.inter_open_nonempty _
          (hd.isOpen (mem_range_self w)) hw
        exact ⟨z,hD',fun _ => hz⟩
      · obtain ⟨z,_,hz⟩ := (hD t).2.1.inter_open_nonempty univ isOpen_univ
          ⟨a t,mem_univ _⟩
        exact ⟨z,hz,fun h' => (hw h').elim⟩
    choose m hm hm' using h
    exact ⟨d,m,hd,hm',fun w => (hD t).2.2 _ (hm w)⟩
  choose d m h using aux
  exact ⟨d,m,h⟩

def AffineTable (R : Menu U Y) (m : Marks U) (b : ℕ → Set Y) (t : TailRange U) :
    Table := pointTable (m t) b (classTrial R t)

def Playable (R : Menu U Y) (d : Atlas U) (m : Marks U) (b : ℕ → Set Y) : Prop :=
  ∀ᶠ t in residual (TailRange U), ¬Blocked (d t) b (AffineTable R m b t)

variable [CompleteSpace Y] [SecondCountableTopology Y]

theorem playable_iff_allTests (hu : IsOpen U) (glue : ExactLift U)
    {d : Atlas U} {m : Marks U} {a : Models U} (hdm : TestAtlas d m a) (R : Menu U Y)
    {b : ℕ → Set Y} (hb : IsTopologicalBasis (range b)) :
    Playable R d m b ↔ meetsAll (menuTrial R) ∈ residual U := by
  rw [allTests_by_class hu glue]
  have e (t : TailRange U) : (¬Blocked (d t) b (AffineTable R m b t)) ↔
      meetsAll (classTrial R t) ∈ residual (ClassData U t) := by
    let _ := classMap_fiber_polish hu.isGδ t
    exact pointTable_iff (hdm t).1 hb (classTrial_open R t) (hdm t).2.1
  unfold Playable
  simp_rw [e]

theorem claim_of_playable (hu : IsOpen U) (hd : Dense U) (glue : ExactLift U)
    {d : Atlas U} {m : Marks U} {a : Models U} (hdm : TestAtlas d m a) (R : Menu U Y)
    {b : ℕ → Set Y} (hb : IsTopologicalBasis (range b))
    (h : Playable R d m b) : Claim.weakCosmicCensorship := by
  apply claim_iff_residual.mpr
  apply (residual_iff_patch hu hd _).mpr
  exact mem_of_superset ((playable_iff_allTests hu glue hdm R hb).mp h) (meetsAll_censored R)

theorem claim_iff_playable (hu : IsOpen U) (hd : Dense U) (glue : ExactLift U)
    {d : Atlas U} {m : Marks U} {a : Models U} (hdm : TestAtlas d m a)
    {R : Menu U Y} (hr : Represents R) (hs : StableAtComplete R)
    {b : ℕ → Set Y} (hb : IsTopologicalBasis (range b)) :
    Claim.weakCosmicCensorship ↔ Playable R d m b := by
  rw [playable_iff_allTests hu glue hdm R hb, meetsAll_eq_censored hr hs, claim_iff_residual]
  exact residual_iff_patch hu hd _

theorem losing_patch (hu : IsOpen U) (hd : Dense U) (hop : IsOpenMap (classMap U))
    (R : Menu U Y) (h : ¬Claim.weakCosmicCensorship) :
    ∃ V : Set U, IsOpen V ∧ V.Nonempty ∧
      ∀ᶠ t in residual (TailRange U), ∀ d : ℕ → Set (ClassData U t),
        IsTopologicalBasis (range d) → ∀ m, marked d m → ∀ b : ℕ → Set Y,
        ∀ k, (d k ∩ (Subtype.val ⁻¹' V)).Nonempty →
          ∀ i, Loses d b (pointTable m b (classTrial R t)) k i := by
  have hs : meetsAll (menuTrial R) ∉ residual U := by
    intro hs
    exact h (claim_iff_residual.mpr ((residual_iff_patch hu hd _).mpr
      (mem_of_superset hs (meetsAll_censored R))))
  obtain ⟨W,hw,he⟩ := (meetsAll_baire (menuTrial_open R)).residualEq_isOpen
  have hn : ¬Dense W := by
    intro hw'
    apply hs
    filter_upwards [residual_of_dense_open hw hw',he] with x hx he'
    exact he'.symm ▸ hx
  have hx : ∃ x, x ∉ closure W := not_forall.mp hn
  obtain ⟨x,hx⟩ := hx
  let V := (closure W)ᶜ
  have hv : IsOpen V := isClosed_closure.isOpen_compl
  refine ⟨V,hv,⟨x,hx⟩,?_⟩
  have hf (t : TailRange U) : SeparableSpace (ClassData U t) := by
    let _ := classMap_fiber_second t
    infer_instance
  have hf' : ∀ᶠ x in residual U, x ∈ V → x ∉ meetsAll (menuTrial R) := by
    filter_upwards [he] with x hx
    exact fun hv' hs' => hv' (subset_closure (hx ▸ hs'))
  filter_upwards [residual_on_fibers (continuous_classMap U) hop hf hf'] with t ht
  intro d hD m hm b k hk i
  let _ := classMap_fiber_polish hu.isGδ t
  exact loses_in_failure (U := classTrial R t) hD
    (fun _ w _ hw hc => ⟨m w,hm w hw,hc⟩) (hv.preimage continuous_subtype_val) ht hk i


end Weighted
end TruthMines.Results.WeakCosmicCensorship
