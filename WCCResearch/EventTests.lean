module
public import WCCResearch.PastProducts

/-!
Compact families of finite event tests.
If a budget sublevel cannot accumulate on a finite missing endpoint,
there is a positive affine gap uniform on compact label families.
Jointly open late tests have a density criterion on the actual data space.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [CompactSpace Z]

/-- Compact labels can be quantified before taking data interiors. -/
theorem all_labels_open {U : Set (X × Z)} (ho : IsOpen U) :
    IsOpen {x : X | ∀ z : Z, (x,z) ∈ U} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have ht : ({x} : Set X) ×ˢ (univ : Set Z) ⊆ U := by
    rintro ⟨x',z⟩ ⟨hx',_⟩
    change x' = x at hx'
    subst x'
    exact hx z
  obtain ⟨u, v, hu, _, hux, hv, h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho ht
  exact ⟨u, fun y hy z => h ⟨hy, hv (mem_univ z)⟩, hu, hux rfl⟩

/-- Uniformity in both the datum and the affine parameter. The closure
assumption is the independent moving-history input. -/
theorem uniform_budget_gap (P E : Set ((X × ℝ) × Z)) (h : closure P ⊆ E)
    (x : X) (D : ℝ) (he : ∀ z : Z, ((x,D),z) ∉ E) :
    ∃ U ∈ 𝓝 x, ∃ δ > (0 : ℝ), ∀ y ∈ U, ∀ s : ℝ, |s-D| < δ →
      ∀ z : Z, ((y,s),z) ∉ P := by
  have ho := all_labels_open (U := (closure P)ᶜ) isClosed_closure.isOpen_compl
  have hn := ho.mem_nhds (x := (x,D)) (fun z hz => he z (h hz))
  rw [nhds_prod_eq] at hn
  obtain ⟨U, hu, V, hv, hi⟩ := mem_prod_iff.mp hn
  obtain ⟨δ, hd, hV⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨U, hu, δ, hd, ?_⟩
  intro y hy s hs z hz
  have hv' : s ∈ V := hV (show s ∈ Metric.ball D δ by
    rwa [Metric.mem_ball, Real.dist_eq])
  exact hi (show (y,s) ∈ U ×ˢ V from ⟨hy,hv'⟩) z (subset_closure hz)

/-- Arbitrarily late simultaneous success on one compact parameter space. -/
def lateEvents (U : ℕ → Set (X × Z)) (x : X) : Prop :=
  ∀ n : ℕ, ∃ j ≥ n, ∀ z : Z, (x,z) ∈ U j

theorem residual_late_iff [BaireSpace X] (U : ℕ → Set (X × Z))
    (ho : ∀ j, IsOpen (U j)) :
    (∀ᶠ x in residual X, lateEvents U x) ↔
      ∀ n : ℕ, Dense {x : X | ∃ j ≥ n, ∀ z : Z, (x,z) ∈ U j} := by
  have ht (n : ℕ) : IsOpen {x : X | ∃ j ≥ n, ∀ z : Z, (x,z) ∈ U j} := by
    simp only [ofPred_exists, ofPred_and]
    apply isOpen_iUnion
    intro j
    by_cases hj : j ≥ n
    · simp only [hj, ofPred_true, univ_inter]
      exact all_labels_open (ho j)
    · simp [hj]
  unfold lateEvents
  rw [eventually_countable_forall]
  exact ⟨fun h n => dense_of_mem_residual (h n),
         fun hd n => residual_of_dense_open (ht n) (hd n)⟩

/-- Apply the density test to the original conjecture. The implication
from late tests may itself be available just at residual data. -/
theorem claim_of_late_events (U : ℕ → Set (Data × Z)) (ho : ∀ j, IsOpen (U j))
    (hd : ∀ n : ℕ, Dense {x : Data | ∃ j ≥ n, ∀ z : Z, (x,z) ∈ U j})
    (link : ∀ᶠ d in residual Data, lateEvents U d → censored d) :
    Claim.weakCosmicCensorship := by
  apply claim_iff_residual.mpr
  have h := (residual_late_iff U ho).mpr hd
  filter_upwards [link, h] with d hl he
  exact hl he


end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
