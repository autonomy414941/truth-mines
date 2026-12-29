module
public import WCCResearch.MovingChoices

/-!
# Continuous selections through any witness on a common residual set

The entire relative projection is a permissible domain. It is relatively
clopen on the same residual set. The ambient base need not be separable.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology TopologicalSpace
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Slices

section Criteria

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def owners (R : Set (X × Y)) := {x | ∃ y, (x,y) ∈ R}

def Sections (R : Set (X × Y)) (G : Set X) :=
  LocalOn G (test (owners R)) ∧
  ∀ x ∈ G, ∀ y, (x,y) ∈ R →
    ∃ f : X → Y, f x = y ∧ ContinuousOn f (G ∩ owners R) ∧
      ∀ z ∈ G ∩ owners R, (z,f z) ∈ R

theorem Sections.mono {R : Set (X × Y)} {G H : Set X} (h : Sections R G) (hs : H ⊆ G) :
    Sections R H := by
  refine ⟨h.1.mono hs,?_⟩
  intro x hx y hxy
  obtain ⟨f,hf,hc,ht⟩ := h.2 x (hs hx) y hxy
  have he : H ∩ owners R ⊆ G ∩ owners R := inter_subset_inter_left _ hs
  exact ⟨f,hf,hc.mono he,fun z hz => ht z (he hz)⟩

theorem Sections.project {P : Type*} [TopologicalSpace P]
    {A : Set (X × P)} {R : Set (X × Y)} {G : Set X}
    (h : Sections A G) {p : P → Y} (hp : Continuous p)
    (he : ∀ x y, (x,y) ∈ R ↔ ∃ a : P, (x,a) ∈ A ∧ p a = y) :
    Sections R G := by
  have e : owners R = owners A := by
    ext x
    simp only [owners,mem_ofPred_eq,he]
    exact ⟨fun ⟨_,u,h',_⟩ => ⟨u,h'⟩,fun ⟨u,h'⟩ => ⟨_,u,h',rfl⟩⟩
  unfold Sections
  rw [e]
  refine ⟨h.1,?_⟩
  intro x hx y hxy
  obtain ⟨a,ha,rfl⟩ := (he _ _).mp hxy
  obtain ⟨f,hf,hc,ht⟩ := h.2 x hx a ha
  exact ⟨p ∘ f,congrArg p hf,hp.comp_continuousOn hc,
    fun z hz => (he _ _).mpr ⟨f z,ht z hz,rfl⟩⟩

end Criteria

section Selection

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {b : ℕ → Set Y} {U : ℕ → Set (X × Y)}

theorem Small.closed {n : ℕ} {V : Set Y} (h : Small n V) :
    Small n (closure V) := by
  intro x hx y hy
  have aux (w : Y) (hw : w ∈ V) : dist x w ≤ 1 / ((n:ℝ)+1) := by
    apply closure_minimal (t := {z | dist z w ≤ 1 / ((n:ℝ)+1)})
      (fun z hz => h z hz w hw) (isClosed_le (continuous_id.dist continuous_const)
        continuous_const) hx
  exact closure_minimal (t := {w | dist x w ≤ 1 / ((n:ℝ)+1)}) aux
    (isClosed_le (continuous_const.dist continuous_id) continuous_const) hy

variable [CompleteSpace Y]

theorem nested_limit {V : ℕ → Set Y} (hn : ∀ n, (V n).Nonempty)
    (hs : ∀ n, Small n (V n)) (hd : ∀ n, V (n+1) ⊆ V n) :
    ∃ y, ∀ n, y ∈ closure (V n) := by
  apply nested_witness (M := Unit) (x := ()) (U := fun n => Prod.snd ⁻¹' closure (V n))
    hn hs hd
  intro n
  exact interior_maximal (t := univ)
    (s := {x : Unit | ∀ y ∈ closure (V n), (x,y) ∈ Prod.snd ⁻¹' closure (V n)})
      (fun _ _ _ hy => hy) isOpen_univ (mem_univ _)

theorem select_moving (hu : ∀ n, IsOpen (U n)) (hb : IsTopologicalBasis (range b))
    {H : Set X} (hq : requests U b H) (hH : H ⊆ owners (⋂ n, U n))
    {x₀ : X} {y₀ : Y} (hx : x₀ ∈ H) (hy : ∀ n, (x₀,y₀) ∈ U n) :
    ∃ f : X → Y, f x₀ = y₀ ∧ ContinuousOn f H ∧ ∀ x ∈ H, (x,f x) ∈ ⋂ n, U n := by
  classical
  let State := {V : X → Set Y // Live U H x₀ y₀ V}
  let start : State := ⟨fun _ => univ, fun _ _ => Eventually.of_forall fun _ => rfl,
    fun _ _ => isOpen_univ, fun x h => by
      obtain ⟨y,hy'⟩ := hH h
      exact ⟨y,mem_univ _,hy'⟩, mem_univ _⟩
  have next (n : ℕ) (a : State) :
      ∃ c : State, ∀ x ∈ H, Refine n (a.val x) (c.val x) ∧ x ∈ fits (U n) (c.val x) := by
    obtain ⟨W,hw,hne⟩ := a.property.next hu hb hq hx hy n
    exact ⟨⟨W,hw⟩,hne⟩
  choose go hgo using next
  let path : ℕ → State := Nat.rec (motive := fun _ => State) start go
  let V (n : ℕ) := (path (n+1)).val
  have ha (n : ℕ) (x : X) (hx' : x ∈ H) :
      Refine n ((path n).val x) (V n x) ∧ x ∈ fits (U n) (V n x) :=
    hgo n (path n) x hx'
  have find (x : X) : ∃ y, x ∈ H → ∀ n, y ∈ closure (V n x) := by
    by_cases h : x ∈ H
    · obtain ⟨y,hy'⟩ := nested_limit (V := fun n => V n x)
        (fun n => (ha n x h).1.1) (fun n => (ha n x h).1.2.1)
        (fun n => (ha (n+1) x h).1.2.2)
      exact ⟨y,fun _ => hy'⟩
    · exact ⟨y₀,fun h' => (h h').elim⟩
  choose f hf using find
  refine ⟨f,?_,?_,fun x hx' => mem_iInter.mpr fun n =>
    interior_subset (ha n x hx').2 _ (hf x hx' n)⟩
  · have ht : dist (f x₀) y₀ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n => (ha n x₀ hx).1.2.1.closed _ (hf x₀ hx n) _
            (subset_closure (path (n+1)).property.through))
    exact dist_le_zero.mp ht
  · intro x hx'
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds he)).exists
    filter_upwards [eventually_mem_nhdsWithin,(path (n+1)).property.nearby x hx'] with z hz heq
    have hz' : f z ∈ closure (V n x) := by
      change V n z = V n x at heq
      rw [← heq]
      exact hf z hz n
    exact lt_of_le_of_lt ((ha n x hx').1.2.1.closed _ hz' _ (hf x hx' n)) hn

theorem sections_metric [SecondCountableTopology Y] {R : Set (X × Y)} (h : IsGδ R) :
    ∃ G ∈ residual X, Sections R G := by
  obtain ⟨b,hb⟩ := exists_seq_basis Y
  obtain ⟨U,hu,rfl⟩ := isGδ_iff_eq_iInter_nat.mp h
  obtain ⟨L,hl,hq⟩ := good_requests hu hb
  obtain ⟨D,hd,ht⟩ := local_test (S := owners (⋂ n, U n)) (projection_metric h)
  refine ⟨L ∩ D,inter_mem hl hd,ht.mono inter_subset_right,?_⟩
  intro x hx y hy
  exact select_moving hu hb (hq.mono (inter_subset_left.trans inter_subset_left))
    inter_subset_right ⟨hx,y,hy⟩ (mem_iInter.mp hy)

end Selection

variable {X Y : Type*} [TopologicalSpace X] [MetrizableSpace X] [TopologicalSpace Y]
    [IsCompletelyMetrizableSpace Y] [SecondCountableTopology Y]

theorem sections_gdelta {R : Set (X × Y)} (h : IsGδ R) :
    ∃ G ∈ residual X, Sections R G := by
  let _ := metrizableSpaceMetric X
  let _ := upgradeIsCompletelyMetrizable Y
  exact sections_metric h

theorem sections_borel {R : Set (X × Y)} (h : @MeasurableSet _ (borel (X × Y)) R) :
    ∃ G ∈ residual X, Sections R G := by
  obtain ⟨A,hA,he⟩ := (borel_coded h).1
  let f (p : X × Y × Stream) := ((p.1,p.2.1),p.2.2)
  have hf : Continuous f := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  obtain ⟨G,hg,hs⟩ := sections_gdelta (hA.preimage hf)
  refine ⟨G,hg,hs.project (p := Prod.fst) continuous_fst ?_⟩
  intro x y
  rw [he]
  exact ⟨fun ⟨u,hu⟩ => ⟨(y,u),hu,rfl⟩, fun ⟨⟨_,u⟩,hu,rfl⟩ => ⟨u,hu⟩⟩

end TruthMines.Results.WeakCosmicCensorship.Weighted.Slices
