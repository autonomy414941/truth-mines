module
public import WCCResearch.DurationLimits

/-!
# Terminal tests with two levels of persistence

One countable family of tests can be closed on its open domains.
A second family can have this closure property only at generic centers.
Only the latter requires restricting the approaching data.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow

open TopologicalSpace

variable {X I : Type*} [TopologicalSpace X] [Countable I]

/-- Passing a test places generic data in the interior of the test's closure. -/
theorem simultaneous_interiors (A : I → Set X) :
    ∀ᶠ x in residual X, ∀ i, x ∈ A i → closure (A i) ∈ 𝓝 x := by
  refine eventually_countable_forall.mpr fun i => ?_
  have h : ∀ᶠ x in residual X, (x ∈ closure (closure (A i))ᶜ) =
      (x ∈ (closure (A i))ᶜ) :=
    closure_residualEq isClosed_closure.isOpen_compl.isLocallyClosed
  filter_upwards [h] with x hx hxa
  have hc : x ∈ (closure (closure (A i))ᶜ)ᶜ := by
    rw [mem_compl_iff,hx,notMem_compl_iff]
    exact subset_closure hxa
  exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hc)
    (fun _ hy => not_not.mp fun hn => hy (subset_closure hn))

theorem moving_tests {A U B V : I → Set X} {G : Set X} (hg : G ∈ residual X)
    (hu : ∀ i, IsOpen (U i)) (hv : ∀ i, IsOpen (V i))
    (ha : ∀ i, A i ⊆ U i) (hb : ∀ i, B i ⊆ V i)
    (hA : ∀ i, U i ∩ closure (A i) ⊆ A i)
    (hB : ∀ i, G ∩ V i ∩ closure (B i) ⊆ B i) :
    ∀ᶠ x in residual X, x ∈ G ∧
      (∀ i, x ∈ A i → A i ∈ 𝓝 x) ∧ (∀ i, x ∈ B i → B i ∈ 𝓝[G] x) := by
  filter_upwards [hg, simultaneous_interiors A, simultaneous_interiors B] with x hx ha' hb'
  refine ⟨hx,fun i hi => ?_,fun i hi => ?_⟩
  · exact mem_of_superset (inter_mem ((hu i).mem_nhds (ha i hi)) (ha' i hi)) (hA i)
  · exact mem_of_superset (inter_mem
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ((hv i).mem_nhds (hb i hi))))
      (mem_nhdsWithin_of_mem_nhds (hb' i hi))) (hB i)

/-- On a generic subset of the upper semicontinuity points the same
function is relatively continuous. An ambient upper bound survives. -/
theorem moving_upper_limits {f : X → ℝ} {G : Set X} (hg : G ∈ residual X)
    (h : ∀ x ∈ G, ∀ a, f x < a → ∀ᶠ y in 𝓝 x, f y < a) :
    ∃ H ∈ residual X, H ⊆ G ∧ ContinuousOn f H ∧
      ∀ x ∈ H, ∀ a, f x < a → ∀ᶠ y in 𝓝 x, f y < a := by
  let A (q : ℚ) := f ⁻¹' Ici (q : ℝ)
  let H := {x | x ∈ G ∧ ∀ q, x ∈ A q → closure (A q) ∈ 𝓝 x}
  have hH : H ∈ residual X := inter_mem hg (simultaneous_interiors A)
  refine ⟨H,hH,fun _ hx => hx.1,?_,fun x hx => h x hx.1⟩
  intro x hx
  refine tendsto_order.mpr ⟨?_,fun a ha => (h x hx.1 a ha).filter_mono nhdsWithin_le_nhds⟩
  intro a ha
  obtain ⟨q,hq,hqa⟩ := exists_rat_btwn ha
  have ht : ∀ᶠ y in 𝓝[H] x, y ∈ closure (A q) :=
    mem_nhdsWithin_of_mem_nhds (hx.2 q hqa.le)
  filter_upwards [eventually_mem_nhdsWithin,ht] with y hy hy'
  refine hq.trans_le (le_of_not_gt fun hn => ?_)
  have hz : (A q)ᶜ ∈ 𝓝 y := (h y hy.1 q hn).mono fun z hz => not_le.mpr hz
  obtain ⟨W,hw,ho,hyW⟩ := mem_nhds_iff.mp hz
  obtain ⟨z,hzW,hzA⟩ := mem_closure_iff.mp hy' W ho hyW
  exact hw hzW hzA


end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
