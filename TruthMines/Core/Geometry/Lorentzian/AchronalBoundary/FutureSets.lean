module

public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.Boundary
public import Mathlib.Topology.Connected.Basic

/-!
# Future and past sets and the separation property of their boundaries

A future set contains the chronological future of each of its points; it
need not itself be open. Its interior and closure are those of its
chronological future. Its boundary separates the entire chronological past
and future of each boundary point, which is the no-edge property for
achronal boundaries. See Minguzzi, *Lorentzian causality theory* (2019),
Propositions 2.84 and 2.136.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.TimeOrientation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

/-- A genuine future set; openness is deliberately not an assumption. -/
def IsFutureSet {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (F : Set M) : Prop :=
  T.chronologicalFuture F ⊆ F

/-- A genuine past set. -/
def IsPastSet {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (F : Set M) : Prop :=
  T.chronologicalPast F ⊆ F

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem IsFutureSet.compl {G : LorentzianMetric I₀ M} {T : TimeOrientation G} {F : Set M}
    (h : T.IsFutureSet F) : T.IsPastSet Fᶜ := by
  rintro p ⟨q,hq,hpq⟩ hp
  exact hq (h ⟨p,hp,hpq⟩)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem IsPastSet.compl {G : LorentzianMetric I₀ M} {T : TimeOrientation G} {F : Set M}
    (h : T.IsPastSet F) : T.IsFutureSet Fᶜ := by
  rintro q ⟨p,hp,hpq⟩ hq
  exact hp (h ⟨q,hq,hpq⟩)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem isFutureSet_chronologicalFuture {G : LorentzianMetric I₀ M}
    (T : TimeOrientation G) (A : Set M) : T.IsFutureSet (T.chronologicalFuture A) := by
  rintro q ⟨p,⟨z,hz,hzp⟩,hpq⟩
  exact ⟨z,hz,hzp.trans hpq⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem isPastSet_chronologicalPast {G : LorentzianMetric I₀ M}
    (T : TimeOrientation G) (A : Set M) : T.IsPastSet (T.chronologicalPast A) := by
  rintro p ⟨q,⟨z,hz,hqz⟩,hpq⟩
  exact ⟨z,hz,hpq.trans hqz⟩

/-- The interior of a future set is exactly its chronological future. -/
theorem IsFutureSet.interior_eq {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {F : Set M} (h : T.IsFutureSet F) : interior F = T.chronologicalFuture F := by
  apply Subset.antisymm
  · intro q hq
    obtain ⟨p,hp,hpq⟩ := mem_closure_iff_nhds.1 (T.self_mem_closure_chronological q).2 _
      (isOpen_interior.mem_nhds hq)
    exact ⟨p,interior_subset hp,hpq⟩
  · exact interior_maximal h (T.isOpen_chronologicalFuture F)

/-- Removing a future set's possible boundary points does not change its
closure. -/
theorem IsFutureSet.closure_eq {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {F : Set M} (h : T.IsFutureSet F) : closure F = closure (T.chronologicalFuture F) := by
  apply Subset.antisymm
  · apply closure_minimal ?_ isClosed_closure
    intro q hq
    exact closure_mono (show {z | T.Chronological q z} ⊆ T.chronologicalFuture F from
      fun z hz => ⟨q,hq,hz⟩) (T.self_mem_closure_chronological q).1
  · exact closure_mono h

theorem IsFutureSet.frontier_eq {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {F : Set M} (h : T.IsFutureSet F) : frontier F = frontier (T.chronologicalFuture F) := by
  unfold frontier
  rw [h.closure_eq,h.interior_eq,(T.isOpen_chronologicalFuture F).interior_eq]

/-- An achronal boundary admits no chronologically related pair. -/
theorem IsFutureSet.frontier_achronal {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {F : Set M} (h : T.IsFutureSet F) {p q : M}
    (hp : p ∈ frontier F) (hq : q ∈ frontier F) : ¬ T.Chronological p q := by
  rw [h.frontier_eq] at hp hq
  exact T.frontier_chronologicalFuture_achronal F hp hq

/-- The frontier of a past set is achronal, by the future-set complement. -/
theorem IsPastSet.frontier_achronal {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {F : Set M} (h : T.IsPastSet F) {p q : M}
    (hp : p ∈ frontier F) (hq : q ∈ frontier F) : ¬ T.Chronological p q :=
  h.compl.frontier_achronal (by simpa only [frontier_compl] using hp)
    (by simpa only [frontier_compl] using hq)

/-- The actual smooth timelike-curve interface used for Cauchy hypersurfaces
also has at most one boundary hit, on an arbitrary open parameter interval. -/
theorem IsFutureSet.unique_timelike_hit {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {F : Set M} (h : T.IsFutureSet F) {J : Set ℝ} (oj : IsOpen J) (ord : OrdConnected J)
    {γ : ℝ → M} (future : T.IsFutureTimelikeCurveOn J γ) {a b : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (pa : γ a ∈ frontier F) (pb : γ b ∈ frontier F) : a = b := by
  have impossible {s t : ℝ} (st : s < t) (hs : s ∈ J) (ht : t ∈ J)
      (ps : γ s ∈ frontier F) (pt : γ t ∈ frontier F) : False := by
    have sub : Icc s t ⊆ J := fun u hu => ord.out hs ht hu
    let c : SmoothCurvePiece I₀ (γ s) (γ t) :=
      ⟨s,t,st,γ,rfl,rfl,fun u hu => future.1.contMDiffAt (oj.mem_nhds (sub hu))⟩
    have timelike : T.TimelikePiece (γ s) (γ t) := ⟨c,future.mono sub⟩
    exact h.frontier_achronal ps pt timelike.chronological
  rcases lt_trichotomy a b with lt|eq|gt
  · exact (impossible lt ha hb pa pb).elim
  · exact eq
  · exact (impossible gt hb ha pb pa).elim

theorem IsPastSet.unique_timelike_hit {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {F : Set M} (h : T.IsPastSet F) {J : Set ℝ} (oj : IsOpen J) (ord : OrdConnected J)
    {γ : ℝ → M} (future : T.IsFutureTimelikeCurveOn J γ) {a b : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (pa : γ a ∈ frontier F) (pb : γ b ∈ frontier F) : a = b :=
  h.compl.unique_timelike_hit oj ord future ha hb (by simpa only [frontier_compl] using pa)
    (by simpa only [frontier_compl] using pb)

/-- A point chronologically after any closure point of a future set lies
in its interior. -/
theorem IsFutureSet.future_of_closure {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {F : Set M} (h : T.IsFutureSet F) {p q : M}
    (hp : p ∈ closure F) (hpq : T.Chronological p q) : q ∈ interior F := by
  obtain ⟨z,hzq,hz⟩ := mem_closure_iff_nhds.1 hp _ hpq.eventually_left
  rw [h.interior_eq]
  exact ⟨z,hz,hzq⟩

/-- Every point chronologically to the past of a boundary point is outside
the closure of the future set. -/
theorem IsFutureSet.past_of_frontier {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {F : Set M} (h : T.IsFutureSet F) {p q : M}
    (hq : q ∈ frontier F) (hpq : T.Chronological p q) : p ∉ closure F :=
  fun hp => hq.2 (h.future_of_closure hp hpq)

/-- The actual topological frontier separates the two open sides: every
continuous path from outside the closure into the interior meets it at an
interior parameter. This needs no differentiability of the path. -/
theorem path_hits_frontier {F : Set M} {a b : ℝ} (ab : a ≤ b)
    {γ : ℝ → M} (cont : ContinuousOn γ (Icc a b))
    (ha : γ a ∉ closure F) (hb : γ b ∈ interior F) :
    ∃ t ∈ Ioo a b, γ t ∈ frontier F := by
  have connected : IsPreconnected (γ '' Icc a b) := isPreconnected_Icc.image γ cont
  by_contra! no
  have avoids (t : ℝ) (ht : t ∈ Icc a b) : γ t ∉ frontier F := by
    rcases eq_or_lt_of_le ht.1 with eq|alt
    · subst t; exact fun h => ha h.1
    · rcases eq_or_lt_of_le ht.2 with eq|tlt
      · subst t; exact fun h => h.2 hb
      · exact no t ⟨alt,tlt⟩
  have sub : γ '' Icc a b ⊆ interior F ∪ (closure F)ᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases h : γ t ∈ closure F
    · left
      by_contra hn
      exact avoids t ht ⟨h,hn⟩
    · exact Or.inr h
  have dis : Disjoint (interior F) (closure F)ᶜ :=
    Set.disjoint_left.2 (fun _ hi hc => hc (subset_closure (interior_subset hi)))
  rcases connected.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl dis sub with hin|hout
  · exact ha (subset_closure (interior_subset (hin ⟨a,⟨le_rfl,ab⟩,rfl⟩)))
  · exact hout ⟨b,⟨ab,le_rfl⟩,rfl⟩ (subset_closure (interior_subset hb))

/-- The no-edge property: no continuous path from a point in the
chronological past of a boundary point to a point in its chronological
future can bypass that boundary. In particular no local timelike path can
do so in any prescribed neighborhood. -/
theorem IsFutureSet.no_bypass {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {F : Set M} (h : T.IsFutureSet F) {p : M} (hp : p ∈ frontier F)
    {a b : ℝ} (ab : a ≤ b) {γ : ℝ → M} (cont : ContinuousOn γ (Icc a b))
    (past : T.Chronological (γ a) p) (future : T.Chronological p (γ b)) :
    ∃ t ∈ Ioo a b, γ t ∈ frontier F :=
  path_hits_frontier ab cont (h.past_of_frontier hp past) (h.future_of_closure hp.1 future)

/-- The same boundary separation for a past set follows by taking its
future-set complement, whose frontier is identical. -/
theorem IsPastSet.no_bypass {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {F : Set M} (h : T.IsPastSet F) {p : M} (hp : p ∈ frontier F)
    {a b : ℝ} (ab : a ≤ b) {γ : ℝ → M} (cont : ContinuousOn γ (Icc a b))
    (past : T.Chronological (γ a) p) (future : T.Chronological p (γ b)) :
    ∃ t ∈ Ioo a b, γ t ∈ frontier F := by
  simpa only [frontier_compl] using h.compl.no_bypass (by simpa only [frontier_compl] using hp)
    ab cont past future

end TruthMines.Core.Geometry.Lorentzian.TimeOrientation
