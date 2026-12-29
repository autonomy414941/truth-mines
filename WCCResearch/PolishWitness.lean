module
public import WCCResearch.BaireHull

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
/-!
# Projection of a Gδ with a completely metrizable second countable witness

Localize to a basis of the witness space. On a residual set of parameters,
every locally large branch can be extended inside a smaller open ball while
meeting the next test. Completeness then keeps a single witness for all tests.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology TopologicalSpace
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Slices

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def Small (n : ℕ) (U : Set Y) : Prop :=
  ∀ y ∈ U, ∀ z ∈ U, dist y z ≤ 1 / ((n : ℝ) + 1)

def fits {M : Type*} [TopologicalSpace M] (U : Set (M × Y)) (V : Set Y) :=
  interior {x : M | ∀ y ∈ closure V, (x,y) ∈ U}

def proj (A : Set (X × Y)) (V : Set Y) :=
  {x : X | ∃ y ∈ V, (x,y) ∈ A}

theorem nested_witness [CompleteSpace Y] {M : Type*} [TopologicalSpace M]
    {U : ℕ → Set (M × Y)} {x : M}
    {V : ℕ → Set Y} (hne : ∀ n, (V n).Nonempty) (hsm : ∀ n, Small n (V n))
    (hn : ∀ n, V (n+1) ⊆ V n) (hf : ∀ n, x ∈ fits (U n) (V n)) :
    ∃ y, ∀ n, (x,y) ∈ U n := by
  choose y hy using hne
  have ha : Antitone V := antitone_nat_of_succ_le hn
  have hcy : CauchySeq y := by
    apply cauchySeq_of_le_tendsto_0 _ _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro m n i hmi hni
    exact hsm i _ (ha hmi (hy m)) _ (ha hni (hy n))
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hcy
  refine ⟨z,fun n => (interior_subset (hf n)) z ?_⟩
  apply isClosed_closure.mem_of_tendsto hz
  filter_upwards [Ici_mem_atTop n] with m hm
  exact subset_closure (ha hm (hy m))

variable {b : ℕ → Set Y}

def Refine (n : ℕ) (V W : Set Y) : Prop := W.Nonempty ∧ Small n W ∧ W ⊆ V

theorem refine_at (hb : IsTopologicalBasis (range b))
    {U : Set (X × Y)} (hu : IsOpen U) {V : Set Y} (hv : IsOpen V)
    {x : X} {y : Y} (hy : y ∈ V) (h : (x,y) ∈ U) (n : ℕ) :
    ∃ j, Refine n V (b j) ∧ y ∈ b j ∧ x ∈ fits U (b j) := by
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp hu _ h
  let e : ℝ := 1 / ((n : ℝ)+1)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨W,⟨j,rfl⟩,hy',hs⟩ := hb.exists_closure_subset
    (inter_mem (hv.mem_nhds hy) (Metric.ball_mem_nhds y (lt_min hd (half_pos he))))
  refine ⟨j,⟨⟨y,hy'⟩,?_,fun _ hz => (hs (subset_closure hz)).1⟩,hy',?_⟩
  · intro z hz z' hz'
    have h1 := (lt_min_iff.mp (Metric.mem_ball.mp (hs (subset_closure hz)).2)).2
    have h2 := (lt_min_iff.mp (Metric.mem_ball.mp (hs (subset_closure hz')).2)).2
    change dist z z' ≤ e
    linarith [dist_triangle z y z',dist_comm y z']
  · apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [Metric.ball_mem_nhds x hd] with z hz
    intro w hw
    apply hsub
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hz)
      (lt_min_iff.mp (Metric.mem_ball.mp (hs hw).2)).1

def moves {M : Type*} [TopologicalSpace M] (O : ℕ → Set M) (U : Set (M × Y))
    (b : ℕ → Set Y) (n i : ℕ) : Set M :=
  ⋃ j ∈ {j : ℕ | Refine n (b i) (b j)}, fits U (b j) ∩ O j

def choices (A U : Set (X × Y)) (b : ℕ → Set Y) (n i : ℕ) : Set X :=
  moves (fun j => largeAt (proj A (b j))) U b n i

theorem choices_baire (A U : Set (X × Y)) (b : ℕ → Set Y) (n i : ℕ) :
    BaireMeasurableSet (choices A U b n i) :=
  BaireMeasurableSet.biUnion (to_countable _) fun _ _ =>
    isOpen_interior.baireMeasurableSet.inter (largeAt_baire _)

theorem eventually_refine (hb : IsTopologicalBasis (range b))
    {A U : Set (X × Y)} (hu : IsOpen U) (ha : A ⊆ U) (n i : ℕ) :
    ∀ᶠ x in residual X, x ∈ largeAt (proj A (b i)) → x ∈ choices A U b n i := by
  apply largeAt_le_baire (choices_baire _ _ _ _ _)
  have h : ∀ᶠ x in residual X, ∀ j : ℕ,
      x ∈ proj A (b j) → x ∈ largeAt (proj A (b j)) :=
    eventually_countable_forall.mpr fun j => residual_largeAt _
  filter_upwards [h] with x hx
  rintro ⟨y,hy,hy'⟩
  obtain ⟨j,hij,hyj,hxj⟩ := refine_at hb hu (hb.isOpen (mem_range_self i)) hy (ha hy') n
  exact mem_iUnion₂.mpr ⟨j,hij,hxj,hx j ⟨y,hyj,hy'⟩⟩


theorem make_witness [CompleteSpace Y] {M : Type*} [TopologicalSpace M]
    {O : ℕ → Set M} {U : ℕ → Set (M × Y)}
    {x : M} (hx : ∀ n i : ℕ, x ∈ O i → x ∈ moves O (U n) b n i)
    (h : x ∈ ⋃ i, O i) : ∃ y, ∀ n, (x,y) ∈ U n := by
  classical
  let I := {i : ℕ // x ∈ O i}
  have step (n : ℕ) (i : I) : ∃ j : I, Refine n (b i.val) (b j.val) ∧
      x ∈ fits (U n) (b j.val) := by
    obtain ⟨j,hj,h1,h2⟩ := mem_iUnion₂.mp (hx n i.val i.property)
    exact ⟨⟨j,h2⟩,hj,h1⟩
  choose go hgo using step
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  let path : ℕ → I := Nat.rec (motive := fun _ => I) ⟨i,hi⟩ go
  let V (n : ℕ) := b (path (n+1)).val
  exact nested_witness (V := V) (fun n => (hgo n (path n)).1.1)
    (fun n => (hgo n (path n)).1.2.1)
    (fun n => (hgo (n+1) (path (n+1))).1.2.2)
    (fun n => (hgo n (path n)).2)

theorem projection_metric [CompleteSpace Y] [SecondCountableTopology Y]
    {A : Set (X × Y)} (ha : IsGδ A) : BaireMeasurableSet {x : X | ∃ y, (x,y) ∈ A} := by
  obtain ⟨b,hb⟩ := exists_seq_basis Y
  obtain ⟨U,hu,he⟩ := isGδ_iff_eq_iInter_nat.mp ha
  have hh : ∀ᶠ x in residual X, ∀ n i : ℕ,
      x ∈ largeAt (proj A (b i)) → x ∈ choices A (U n) b n i :=
    eventually_countable_forall.mpr fun n => eventually_countable_forall.mpr fun i =>
      eventually_refine hb (hu n) (by rw [he]; exact iInter_subset _ n) n i
  have hl : ∀ᶠ x in residual X, ∀ i : ℕ,
      x ∈ proj A (b i) → x ∈ largeAt (proj A (b i)) :=
    eventually_countable_forall.mpr fun i => residual_largeAt _
  apply (BaireMeasurableSet.iUnion fun i => largeAt_baire (proj A (b i))).congr
  filter_upwards [hh,hl] with x hx hx'
  apply propext
  constructor
  · intro h
    obtain ⟨y,hy⟩ := make_witness (b := b) (O := fun j => largeAt (proj A (b j))) (U := U) hx h
    exact ⟨y,he.symm ▸ mem_iInter.mpr hy⟩
  · rintro ⟨y,hy⟩
    obtain ⟨_,⟨j,rfl⟩,hyj,_⟩ := hb.exists_subset_of_mem_open (mem_univ y) isOpen_univ
    exact mem_iUnion.mpr ⟨j,hx' j ⟨y,hyj,hy⟩⟩

section Compatible

variable {M P : Type*} [TopologicalSpace M] [TopologicalSpace P]
    [MetrizableSpace M] [IsCompletelyMetrizableSpace P] [SecondCountableTopology P]

theorem projection_gdelta {A : Set (M × P)} (ha : IsGδ A) :
    BaireMeasurableSet {x : M | ∃ y, (x,y) ∈ A} := by
  let _ := metrizableSpaceMetric M
  let _ := upgradeIsCompletelyMetrizable P
  exact projection_metric ha

end Compatible

end TruthMines.Results.WeakCosmicCensorship.Weighted.Slices
