module
public import WCCResearch.StrictEntry

/-!
# Continuous evaluations up to finite clock budgets

At every nonnegative requested affine time, evaluating at the smaller
of that time and a finite clock time gives a continuous map on the full
label space. Closed inequalities require the budget to suffice, so every
successful observation is at the exact requested time.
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

open TruthMines.Core.Geometry.Lorentzian.MGHD
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TopologicalSpace

namespace Rays

variable {a : Data} {D : Development a} (c : Exhaustion (phaseDomain D))

def observe (k : ℕ) (t : ℝ) (z : Label) : D.M :=
  affine D z.1 z.2 (min t (c.time k z))

theorem observe_eq {k : ℕ} {t : ℝ} {z : Label} (h : t ≤ c.time k z) :
    observe c k t z = affine D z.1 z.2 t := by
  rw [observe,min_eq_left h]

attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

theorem observe_continuous (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : Continuous (observe c k t) := by
  let F := maximalGeodesicFlow (Transfer.conn D) (Transfer.reg D)
  let f (z : Label) := (min t (c.time k z),phase D z.1 z.2)
  have hf : Continuous f :=
    (continuous_const.min (c.continuous k)).prodMk (phase_continuous D)
  have hr : ∀ z, f z ∈ F.domain := fun z =>
    time_valid c k z ⟨le_min ht (c.nonneg k z),min_le_right _ _⟩
  have hg : Continuous (fun z => F.flow (f z).1 (f z).2) :=
    continuous_iff_continuousAt.mpr
      (fun z => (F.smooth.continuousOn.continuousAt
        (F.open_domain.mem_nhds (hr z))).comp hf.continuousAt)
  exact (FiberBundle.continuous_proj Model (TangentSpace 𝓘(ℝ,Model) : D.M → Type)).comp hg

/-- The requested endpoint must be both available and without a timelike competitor. -/
def endSet (U : Set Space) (t : ℝ) (k : ℕ) : Set Label :=
  {z | t ≤ c.time k z ∧ affine D z.1 z.2 t ∉ earlier D U}

theorem endSet_closed (U : Set Space) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    IsClosed (endSet c U t k) := by
  have h : endSet c U t k = {z | t ≤ c.time k z} ∩
      (observe c k t ⁻¹' (earlier D U)ᶜ) := by
    ext z
    constructor
    · rintro ⟨hm,he⟩
      exact ⟨hm,show observe c k t z ∉ earlier D U by rwa [observe_eq c hm]⟩
    · rintro ⟨hm,he⟩
      change observe c k t z ∉ earlier D U at he
      exact ⟨hm,by rwa [observe_eq c hm] at he⟩
  rw [h]
  exact (isClosed_le continuous_const (c.continuous k)).inter
    ((D.orient.isOpen_chronologicalFuture _).isClosed_compl.preimage
      (observe_continuous c k ht))

def crossingSet (U : Set Space) (j k : ℕ) : Set Label :=
  {z | (j : ℝ) ≤ c.time k z ∧ affine D z.1 z.2 j ∈ closure (zone D U)}

theorem crossingSet_closed (U : Set Space) (j k : ℕ) :
    IsClosed (crossingSet c U j k) := by
  have h : crossingSet c U j k = {z | (j : ℝ) ≤ c.time k z} ∩
      (observe c k j ⁻¹' closure (zone D U)) := by
    ext z
    constructor
    · rintro ⟨hm,he⟩
      exact ⟨hm,show observe c k j z ∈ closure (zone D U) by rwa [observe_eq c hm]⟩
    · rintro ⟨hm,he⟩
      change observe c k j z ∈ closure (zone D U) at he
      exact ⟨hm,by rwa [observe_eq c hm] at he⟩
  rw [h]
  exact (isClosed_le continuous_const (c.continuous k)).inter
    (isClosed_closure.preimage (observe_continuous c k (Nat.cast_nonneg j)))

end Rays


end Weighted
end TruthMines.Results.WeakCosmicCensorship
