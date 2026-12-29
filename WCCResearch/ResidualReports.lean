module
public import WCCResearch.BorelWitness

/-!
# Persistence of Borel families of observations

The witnesses can depend on the perturbation. One residual set works for all
members of the relation and every convergent sequence inside that residual set.
The hidden witness need not be retained in the converging observations.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology TopologicalSpace
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Slices

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

section OpenHits

variable [TopologicalSpace Y]

def reports (R : Set (X × Y × Z)) (x : X) (y : Y) := ∃ z, (x,y,z) ∈ R

def hits (R : Set (X × Y × Z)) (V : Set Y) : Set X :=
  {x | ∃ y ∈ V, reports R x y}

def BorelReports (R : Set (X × Y × Z)) := @MeasurableSet _ (borel (X × Y × Z)) R

theorem hits_baire [MetrizableSpace X] [IsCompletelyMetrizableSpace Y]
    [SecondCountableTopology Y] [IsCompletelyMetrizableSpace Z]
    [SecondCountableTopology Z] {R : Set (X × Y × Z)}
    (h : BorelReports R) {V : Set Y} (hv : IsOpen V) :
    BaireMeasurableSet (hits R V) := by
  let A := (fun p : X × Y × Z => p.2.1) ⁻¹' V
  have ha : @MeasurableSet _ (borel (X × Y × Z)) A :=
    MeasurableSpace.GenerateMeasurable.basic A (hv.preimage continuous_snd.fst)
  have hr : @MeasurableSet _ (borel (X × Y × Z)) R := h
  have he : hits R V = {x : X | ∃ w : Y × Z, (x,w) ∈ A ∩ R} := by
    ext x
    constructor
    · rintro ⟨y,hy,z,hz⟩
      exact ⟨(y,z),hy,hz⟩
    · rintro ⟨⟨y,z⟩,hy,hz⟩
      exact ⟨y,hy,z,hz⟩
  rw [he]
  exact projection_borel (ha.inter hr)

def Persistent (R : Set (X × Y × Z)) (G : Set X) : Prop :=
  ∀ x ∈ G, ∀ y, reports R x y → ∀ V : Set Y, y ∈ V → IsOpen V →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ G ∩ U ⊆ hits R V

theorem residual_persistent [MetrizableSpace X] [IsCompletelyMetrizableSpace Y]
    [SecondCountableTopology Y] [IsCompletelyMetrizableSpace Z]
    [SecondCountableTopology Z] {R : Set (X × Y × Z)} (h : BorelReports R) :
    ∃ G ∈ residual X, Persistent R G := by
  obtain ⟨b,hb⟩ := exists_seq_basis Y
  choose U hu he using fun n => (hits_baire h (hb.isOpen (mem_range_self (f := b) n))).residualEq_isOpen
  let G := {x | ∀ n, (x ∈ hits R (b n)) = (x ∈ U n)}
  have hg : G ∈ residual X := eventually_countable_forall.mpr he
  refine ⟨G,hg,?_⟩
  intro x hx y hy V hyv hv
  obtain ⟨_,⟨n,rfl⟩,hyn,hs⟩ := hb.exists_subset_of_mem_open hyv hv
  refine ⟨U n,hu n,(hx n) ▸ (show x ∈ hits R (b n) from ⟨y,hyn,hy⟩),?_⟩
  intro z hz
  have hz' : z ∈ hits R (b n) := (hz.1 n).symm ▸ hz.2
  obtain ⟨w,hw,hr⟩ := hz'
  exact ⟨w,hs hw,hr⟩

end OpenHits

variable [MetricSpace Y]

omit [TopologicalSpace Z] in
theorem Persistent.lift {R : Set (X × Y × Z)} {G : Set X} (h : Persistent R G)
    {x : X} (hx : x ∈ G) {y : Y} (hy : reports R x y)
    {f : ℕ → X} (hf : Tendsto f atTop (𝓝[G] x)) :
    ∃ g : ℕ → Y, Tendsto g atTop (𝓝 y) ∧ ∀ᶠ i in atTop, reports R (f i) (g i) := by
  classical
  let rad (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
  let P (i k : ℕ) := f i ∈ hits R (Metric.ball y (rad k))
  have works (k : ℕ) : ∀ᶠ i in atTop, P i k := by
    have hr : 0 < rad k := one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    obtain ⟨_,hu,hxu,hs⟩ := h x hx y hy _ (Metric.mem_ball_self hr) Metric.isOpen_ball
    obtain ⟨ht,hg⟩ := tendsto_nhdsWithin_iff.mp hf
    filter_upwards [hg,ht.eventually (hu.mem_nhds hxu)] with i hi hiu
    exact hs ⟨hi,hiu⟩
  let k (i : ℕ) := Nat.findGreatest (P i) i
  have aux (i : ℕ) : ∃ z : Y, P i (k i) → z ∈ Metric.ball y (rad (k i)) ∧ reports R (f i) z := by
    by_cases hp : P i (k i)
    · obtain ⟨z,hz,hr⟩ := hp
      exact ⟨z,fun _ => ⟨hz,hr⟩⟩
    · exact ⟨y,fun h' => (hp h').elim⟩
  choose g hg using aux
  refine ⟨g,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε he
    have hr : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨m,hm⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds he))
    filter_upwards [works m,eventually_ge_atTop m] with i hi hmi
    exact lt_trans (Metric.mem_ball.mp (hg i (Nat.findGreatest_spec hmi hi)).1)
      (hm (k i) (Nat.le_findGreatest hmi hi))
  · filter_upwards [works 0] with i hi
    exact (hg i (Nat.findGreatest_spec (Nat.zero_le _) hi)).2

end TruthMines.Results.WeakCosmicCensorship.Weighted.Slices
