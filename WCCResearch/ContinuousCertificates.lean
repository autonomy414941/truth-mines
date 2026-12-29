module
public import WCCResearch.ContinuousReports
public import WCCResearch.AllReferences
public import WCCResearch.SingleSample
public import WCCResearch.FlatDatum

/-!
# The marked claim and continuous choice of certificates

No modification of exact tails enters this equivalence. The geometric
representation is explicit as a hypothesis. In the reference version
finite persistence is needed only in the joint topology at complete
solutions.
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

section Relations

variable {Y : Type} [TopologicalSpace Y]
    [IsCompletelyMetrizableSpace Y] [SecondCountableTopology Y]

theorem claim_iff_section {R : Set (Data × Y)} (hr : IsGδ R)
    (he : ∀ a : Data, censored a ↔ a ∈ owners R) :
    Claim.weakCosmicCensorship ↔
    ∃ G : Set Data, IsGδ G ∧ Dense G ∧ ∃ f : Data → Y,
      ContinuousOn f G ∧ ∀ a ∈ G, (a,f a) ∈ R := by
  constructor
  · intro h
    obtain ⟨H,hh,hs⟩ := sections_gdelta hr
    obtain ⟨G,hg,hd,hi⟩ := (residual_iff _).mp (inter_mem hh (claim_iff_residual.mp h))
    have hn : Nonempty Data := data_nonempty
    obtain ⟨x,hx⟩ := hd.nonempty
    obtain ⟨y,hy⟩ := (he x).mp (hi _ hx).2
    obtain ⟨f,_,hc,ht⟩ := hs.2 x (hi _ hx).1 y hy
    have inc : G ⊆ H ∩ owners R :=
      fun z hz => ⟨(hi _ hz).1,(he z).mp (hi _ hz).2⟩
    exact ⟨G,hg,hd,f,hc.mono inc,fun z hz => ht _ (inc hz)⟩
  · rintro ⟨G,hg,hd,f,_,ht⟩
    exact ⟨G,hg,hd,fun a ha => (he a).mpr ⟨f a,ht a ha⟩⟩

def witnessSet (feet : ℕ → Space) (O : ℕ → Set Y) (p : Y → Record) :=
  {v : Data × Y | v.2 ∈ ⋂ n, O n ∧ record feet v.1 = p v.2}

omit [SecondCountableTopology Y] in
theorem witnessSet_gdelta (feet : ℕ → Space) {O : ℕ → Set Y} {p : Y → Record}
    (ho : ∀ n, IsOpen (O n)) (hp : Continuous p) : IsGδ (witnessSet feet O p) := by
  have he : IsClosed {v : Data × Y | record feet v.1 = p v.2} :=
    isClosed_eq ((record_continuous feet).comp continuous_fst) (hp.comp continuous_snd)
  exact ((IsGδ.iInter fun n => (ho n).isGδ).preimage continuous_snd).inter he.isGδ

theorem claim_iff_continuous_samples (feet : ℕ → Space) {O : ℕ → Set Y} {p : Y → Record}
    (ho : ∀ n, IsOpen (O n)) (hp : Continuous p)
    (he : ∀ a : Data, censored a ↔ ∃ y ∈ ⋂ n, O n, record feet a = p y) :
    Claim.weakCosmicCensorship ↔
    ∃ G : Set Data, IsGδ G ∧ Dense G ∧ ∃ f : Data → Y,
      ContinuousOn f G ∧ ∀ a ∈ G, f a ∈ ⋂ n, O n ∧ record feet a = p (f a) :=
  claim_iff_section (witnessSet_gdelta feet ho hp) he

end Relations

namespace Domains

def completed : Set (Data × Shape) :=
  {v | ∀ n, observed v.1 v.2 n}

theorem completed_gdelta (h : ∀ v ∈ completed, ∀ n,
    v ∈ interior {p : Data × Shape | observed p.1 p.2 n}) : IsGδ completed := by
  have e : completed = ⋂ n, interior {p : Data × Shape | observed p.1 p.2 n} := by
    ext v
    exact ⟨fun hv => mem_iInter.mpr (h v hv),fun hv n => interior_subset
      (s := {p : Data × Shape | observed p.1 p.2 n}) (mem_iInter.mp hv n)⟩
  rw [e]
  exact IsGδ.iInter fun _ => isOpen_interior.isGδ

theorem claim_iff_continuous_references (h : IsGδ completed) :
    Claim.weakCosmicCensorship ↔
    ∃ G : Set Data, IsGδ G ∧ Dense G ∧ ∃ f : Data → Shape,
      ContinuousOn f G ∧ ∀ a ∈ G, ∀ n, observed a (f a) n := by
  let _ := shape_polish
  exact claim_iff_section h censored_iff_observed

end Domains

end Weighted
end TruthMines.Results.WeakCosmicCensorship
