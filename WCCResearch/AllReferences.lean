module
public import WCCResearch.ShapeCuts
public import WCCResearch.NativeWitness
public import WCCResearch.AffineGame

/-!
# One Polish menu for the original marked claim

Every successful reference has a parameter in this menu. No continuity of
the evolution, stability of the fronts, or density of exact ends is required
for this representation.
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

namespace Domains

open TopologicalSpace Metric

open TruthMines.Core.Geometry.Lorentzian.MGHD
open Slices

variable {U : Set Data}

def fixedMenu (U : Set Data) : Menu U Shape :=
  fun a y _ => cut a.val y

def observed (a : Data) (y : Shape) (n : ℕ) : Prop :=
  ∃ D : Development a, trial D (cut a y) n

theorem observed_iff (a : U) (y : Shape) (n : ℕ) :
    observed a.val y n ↔ fulfills a.val (fixedMenu U a y) n :=
  (verified_iff_witness _ _ _).symm

theorem censored_iff_observed (a : Data) :
    censored a ↔ ∃ y : Shape, ∀ n : ℕ, observed a y n := by
  rw [censored_iff_oneReference]
  constructor
  · rintro ⟨R,hR⟩
    obtain ⟨y,hy⟩ := shape_represents R
    refine ⟨y,fun n => ?_⟩
    obtain ⟨D,hd⟩ := hR n
    exact ⟨D,transfer_reference hy hd⟩
  · rintro ⟨y,hy⟩
    exact ⟨cut a y,hy⟩

theorem fixed_represents (U : Set Data) : Represents (fixedMenu U) := by
  intro a p hp
  obtain ⟨y,hy⟩ := (censored_iff_observed a.val).mp
    ((censored_iff_profile a.val).mpr ⟨p,hp⟩)
  exact ⟨y,fun n => (observed_iff a y n).mp (hy n)⟩

/-- The same one physical domain works at all lengths and in all
representatives. The witnesses on the right need not be maximal. -/
theorem claim_iff_observed :
    Claim.weakCosmicCensorship ↔
      ∀ᶠ a in residual Data, ∃ y : Shape, ∀ n, observed a y n := by
  rw [claim_iff_residual]
  exact eventually_congr (Eventually.of_forall censored_iff_observed)

def robust (U : Set Data) (n : ℕ) : Set (U × Shape) :=
  interior {p | observed p.1.val p.2 n}

def finitePersistence (U : Set Data) : Prop :=
  ∀ a : U, ∀ y : Shape, (∀ n, observed a.val y n) →
      ∀ n : ℕ, (a,y) ∈ robust U n

theorem robust_censored (U : Set Data) :
    meetsAll (robust U) ⊆ {a : U | censored a.val} := by
  rintro a ⟨y,hy⟩
  exact (censored_iff_observed a.val).mpr ⟨y,fun n =>
    interior_subset (s := {p : U × Shape | observed p.1.val p.2 n}) (a := (a,y)) (hy n)⟩

theorem robust_eq (h : finitePersistence U) :
    meetsAll (robust U) = {a : U | censored a.val} := by
  apply Subset.antisymm (robust_censored U)
  intro a ha
  obtain ⟨y,hy⟩ := (censored_iff_observed a.val).mp ha
  exact ⟨y,h a y hy⟩

theorem censored_baire (h : finitePersistence U) :
    BaireMeasurableSet {a : U | censored a.val} := by
  rw [← robust_eq h]
  let _ := shape_polish
  let _ := upgradeIsCompletelyMetrizable Shape
  exact meetsAll_baire (U := robust U) (fun _ => isOpen_interior)

/-- This criterion is valid for all open dense parts with the stated
geometric lifting and finite persistence properties. -/
theorem claim_iff_fixed_table (hu : IsOpen U) (hd : Dense U) (glue : ExactLift U)
    {d : Atlas U} {m : Marks U} {a : Models U} (hdm : TestAtlas d m a)
    (hs : finitePersistence U) {b : ℕ → Set Shape} (hb : IsTopologicalBasis (range b)) :
    let _ := shape_polish
    let _ := upgradeIsCompletelyMetrizable Shape
    Claim.weakCosmicCensorship ↔ Playable (fixedMenu U) d m b := by
  intro _ _
  have e : menuTrial (fixedMenu U) = robust U := by
    funext n
    unfold menuTrial robust
    exact congrArg interior (Set.ext fun p => (observed_iff p.1 p.2 n).symm)
  rw [playable_iff_allTests hu glue hdm _ hb,e,robust_eq hs,claim_iff_residual]
  exact residual_iff_patch hu hd _

end Domains

end Weighted
end TruthMines.Results.WeakCosmicCensorship
