module

public import TruthMines.Results.KalaiGraphPrisms.Rows
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.Linarith

/-!
# Exposing the labeled faces

For a coordinate or edge sum r, the linear form 2r(x) − t is between
−1 and 1 throughout the prism. At its upper bound it fixes r to one on
the top layer and to zero on the bottom layer, in base coordinates.
-/

@[expose] public section

namespace TruthMines.Results.KalaiGraphPrisms

variable {V : Type*} (G : SimpleGraph V)

private abbrev Space (V : Type*) := ℝ × (V → ℝ)

private abbrev body := twistedPrism (fractionalStable G)

/-- Keep track of a restriction and its reflection at the same time. -/
private def Cuts (r : Space V → Prop) : Prop :=
  IsExposed ℝ (body G) {p ∈ body G | r p} ∧
  IsExposed ℝ (body G) {p ∈ body G | r (-p)}

variable {G} {r s : ℝ × (V → ℝ) → Prop}

private theorem Cuts.flip (h : Cuts G r) : Cuts G (fun p => r (-p)) :=
  ⟨h.2, by simpa using h.1⟩

private theorem Cuts.both (h : Cuts G r) (hs : Cuts G s) : Cuts G (fun p => r p ∧ s p) := by
  constructor
  · convert h.1.inter hs.1 using 1
    ext p
    simp only [Set.mem_ofPred, Set.mem_inter_iff]
    tauto
  · convert h.2.inter hs.2 using 1
    ext p
    simp only [Set.mem_ofPred, Set.mem_inter_iff]
    tauto

private theorem cuts_true : Cuts G (fun _ => True) := by
  constructor <;> simpa using IsExposed.refl (𝕜 := ℝ) (body G)

private theorem cuts_all {ι : Type*} [Fintype ι] {R : ι → Space V → Prop}
    (h : ∀ i, Cuts G (R i)) : Cuts G (fun p => ∀ i, R i p) := by
  classical
  have aux (F : Finset ι) : Cuts G (fun p => ∀ i ∈ F, R i p) := by
    induction F using Finset.induction_on with
    | empty => simpa using (cuts_true (G := G))
    | @insert i F _ ih =>
      simpa only [Finset.forall_mem_insert] using (h i).both ih
  simpa using aux Finset.univ

private theorem cuts_if {b : Prop} (h : b → Cuts G r) : Cuts G (fun p => b → r p) := by
  by_cases hb : b
  · simpa [hb] using h hb
  · simpa [hb] using (cuts_true (G := G))

private theorem exposed_at_one (f : Space V →L[ℝ] ℝ)
    (h : ∀ p ∈ layers (fractionalStable G), f p ≤ 1) :
    IsExposed ℝ (body G) {p ∈ body G | f p = 1} := by
  have hle : body G ⊆ {p | f p ≤ 1} :=
    convexHull_min (fun p hp => h p hp) (convex_halfSpace_le f.toLinearMap.isLinear 1)
  rintro ⟨x, hx, hx'⟩
  refine ⟨f, Set.Subset.antisymm ?_ ?_⟩
  · rintro p ⟨hp, he⟩
    exact ⟨hp, fun q hq => (hle hq : f q ≤ 1).trans he.ge⟩
  · rintro p ⟨hp, hmax⟩
    exact ⟨hp, le_antisymm (hle hp) (hx'.ge.trans (hmax x hx))⟩

private theorem cuts_form (f : Space V →L[ℝ] ℝ)
    (h : ∀ x ∈ fractionalStable G, -1 ≤ f (1,x) ∧ f (1,x) ≤ 1) :
    Cuts G (fun p => f p = 1) := by
  have bounds (p : Space V) (hp : p ∈ layers (fractionalStable G)) :
      -1 ≤ f p ∧ f p ≤ 1 := by
    rcases p with ⟨t,x⟩
    rcases hp with ⟨ht,hx⟩ | ⟨ht,hx⟩
    · change t = 1 at ht
      subst t
      exact h x hx
    · change t = -1 at ht
      subst t
      have he : ((-1,x) : Space V) = -((1,-x) : Space V) := Prod.ext rfl (neg_neg x).symm
      rw [he, map_neg]
      constructor <;> linarith [(h (-x) hx).1, (h (-x) hx).2]
  refine ⟨exposed_at_one f (fun p hp => (bounds p hp).2), ?_⟩
  simp only [map_neg]
  exact exposed_at_one (-f) (fun p hp => neg_le.mp (by simpa using (bounds p hp).1))

private noncomputable def height : Space V →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ _ _

private noncomputable def coord (i : V) : Space V →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

private def oneRule (i : V) (p : Space V) : Prop := p.2 i + p.2 i - p.1 = 1

private def twoRule (i j : V) (p : Space V) : Prop :=
  (p.2 i + p.2 j) + (p.2 i + p.2 j) - p.1 = 1

private theorem cuts_one (i : V) : Cuts G (oneRule i) := by
  refine cuts_form (G := G) (coord i + coord i - height) ?_
  intro x hx
  change -1 ≤ x i + x i - 1 ∧ x i + x i - 1 ≤ 1
  constructor <;> linarith [(hx.1 i).1, (hx.1 i).2]

private theorem cuts_two {i j : V} (hij : G.Adj i j) : Cuts G (twoRule i j) := by
  refine cuts_form (G := G) ((coord i + coord j) + (coord i + coord j) - height) ?_
  intro x hx
  change -1 ≤ x i + x j + (x i + x j) - 1 ∧ x i + x j + (x i + x j) - 1 ≤ 1
  constructor <;> linarith [(hx.1 i).1, (hx.1 j).1, hx.2 hij]

/-- The extra zeros on a two-layer face are enforced using opposite edge
equations. This keeps both layers on a common supporting hyperplane. -/
private def extraRule (G : SimpleGraph V) (b : Option (Row V)) (i : V) (p : Space V) : Prop :=
  match b with
  | none => oneRule i (-p)
  | some t => ∀ j, Iso G t.shape.active j → G.Adj j i → twoRule j i (-p)

private def rules (G : SimpleGraph V) (a b : Option (Row V)) (p : Space V) : Prop :=
  match a with
  | none => (-p).1 = 1
  | some r =>
    (∀ i, Iso G r.shape.active i → oneRule i p) ∧
    (∀ i j, r.shape.tight i j → twoRule i j p) ∧
    ∀ i ∈ r.extra, extraRule G b i p

private theorem cuts_rules [Fintype V] {a b : Option (Row V)} (ha : Row.Admissible G a b) :
    Cuts G (rules G a b) := by
  cases a with
  | none =>
    exact (cuts_form (G := G) height fun x _ => by
      change (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1
      constructor <;> linarith).flip
  | some r =>
    have hv := ha r rfl
    refine Cuts.both (cuts_all fun i => cuts_if fun _ => cuts_one i) ?_
    refine Cuts.both (cuts_all fun i => cuts_all fun j => cuts_if fun ht =>
      cuts_two (hv.valid.edge ht).2.2) ?_
    refine cuts_all fun i => cuts_if fun _ => ?_
    cases b with
    | none => exact (cuts_one i).flip
    | some t => exact cuts_all fun j => cuts_if fun _ => cuts_if fun h => (cuts_two h).flip

variable {x : V → ℝ} {a b : Option (Row V)}

private theorem top_one (i : V) : oneRule i (1,x) ↔ x i = 1 := by
  change x i + x i - 1 = 1 ↔ _
  constructor <;> intro <;> linarith

private theorem top_two (i j : V) : twoRule i j (1,x) ↔ x i + x j = 1 := by
  change x i + x j + (x i + x j) - 1 = 1 ↔ _
  constructor <;> intro <;> linarith

private theorem bot_one (i : V) : oneRule i (-1,-x) ↔ x i = 0 := by
  change -x i + -x i - -1 = 1 ↔ _
  constructor <;> intro <;> linarith

private theorem bot_two (hx : x ∈ fractionalStable G) (i j : V) :
    twoRule i j (-1,-x) ↔ x i = 0 ∧ x j = 0 := by
  change -x i + -x j + (-x i + -x j) - -1 = 1 ↔ _
  constructor
  · intro
    constructor <;> linarith [(hx.1 i).1, (hx.1 j).1]
  · rintro ⟨hi,hj⟩
    linarith

private theorem opposite_zero (hb : Row.Admissible G b a) (hx : x ∈ fractionalStable G)
    (h : rules G b a (-1,-x)) : ∀ i ∈ Row.support b, x i = 0 := by
  cases b with
  | none => exact fun i hi => (Set.notMem_empty i hi).elim
  | some t =>
    intro i hi
    rcases (hb t rfl).valid.cover i hi with his | ⟨j,hj⟩
    · exact (bot_one i).mp (h.1 i his)
    exact ((bot_two hx i j).mp (h.2.1 i j hj)).1

private theorem rules_to_trace (ha : Row.Admissible G a b) (hb : Row.Admissible G b a)
    (hx : x ∈ fractionalStable G) (h : rules G a b (1,x)) (h' : rules G b a (-1,-x)) :
    x ∈ Row.trace G a b := by
  cases a with
  | none =>
    change (-1 : ℝ) = 1 at h
    linarith
  | some r =>
    refine ⟨hx, ⟨fun i hi => (top_one i).mp (h.1 i hi),
      fun i j ht => (top_two i j).mp (h.2.1 i j ht)⟩, ?_⟩
    rintro i (hi | hi)
    · exact opposite_zero hb hx h' i hi
    have hu := h.2.2 i hi
    cases b with
    | none => exact (bot_one i).mp hu
    | some t =>
      obtain ⟨j, hj, hji⟩ := (ha r rfl).force t rfl i hi
      exact ((bot_two hx j i).mp (hu j hj hji)).2

private theorem trace_to_rules (hb : Row.Admissible G b a) (hx : x ∈ fractionalStable G)
    (h : x ∈ Row.trace G a b) : rules G a b (1,x) ∧ rules G b a (-1,-x) := by
  cases a with
  | none => exact (Set.notMem_empty _ h).elim
  | some r =>
    have hzero : ∀ i ∈ Row.support b, x i = 0 := fun i hi => h.2.2 i (Or.inl hi)
    constructor
    · refine ⟨fun i hi => (top_one i).mpr (h.2.1.1 i hi),
        fun i j ht => (top_two i j).mpr (h.2.1.2 ht), ?_⟩
      intro i hi
      have hi0 := h.2.2 i (Or.inr hi)
      cases b with
      | none => exact (bot_one i).mpr hi0
      | some t =>
        exact fun j hj _ => (bot_two hx j i).mpr ⟨hzero j hj.1, hi0⟩
    cases b with
    | none =>
      change -(-1 : ℝ) = 1
      exact neg_neg _
    | some t =>
      refine ⟨fun i hi => (bot_one i).mpr (hzero i hi.1), ?_, ?_⟩
      · intro i j ht
        have he := (hb t rfl).valid.edge ht
        exact (bot_two hx i j).mpr ⟨hzero i he.1, hzero j he.2.1⟩
      · intro i _ j hj hji
        have hj1 := h.2.1.1 j hj
        have hi0 : x i = 0 := by linarith [(hx.1 i).1, hx.2 hji]
        have he : -((-1,-x) : Space V) = (1,x) := Prod.ext (neg_neg _) (neg_neg _)
        rw [he, top_two, hj1, hi0, add_zero]

private def sectionOf (G : SimpleGraph V) (l : Label V) : Set (Space V) :=
  {p ∈ body G | rules G l.top l.bot p ∧ rules G l.bot l.top (-p)}

private theorem top_iff {l : Label V} (h : l.Valid G) (hx : x ∈ fractionalStable G) :
    (1,x) ∈ sectionOf G l ↔ x ∈ Row.trace G l.top l.bot := by
  constructor
  · exact fun hp => rules_to_trace h.top h.bot hx hp.2.1 hp.2.2
  · exact fun ht => ⟨subset_convexHull ℝ _ (Or.inl ⟨rfl, hx⟩), trace_to_rules h.bot hx ht⟩

private theorem bot_iff {l : Label V} (h : l.Valid G) (hx : x ∈ fractionalStable G) :
    (-1,-x) ∈ sectionOf G l ↔ x ∈ Row.trace G l.bot l.top := by
  have he : -((-1,-x) : Space V) = (1,x) := Prod.ext (neg_neg _) (neg_neg _)
  constructor
  · rintro ⟨-, hp, hm⟩
    rw [he] at hm
    exact rules_to_trace h.bot h.top hx hm hp
  · intro ht
    obtain ⟨hm,hp⟩ := trace_to_rules h.top hx ht
    exact ⟨subset_convexHull ℝ _ (Or.inr ⟨rfl, by simpa using hx⟩), hp, he.symm ▸ hm⟩

/-- Each admissible label specifies a nonempty exposed face of the actual
convex hull. -/
theorem Label.Valid.realization [Fintype V] {l : Label V} (h : l.Valid G) :
    ∃ F ∈ faces (twistedPrism (fractionalStable G)), l.RealizedBy G F := by
  refine ⟨sectionOf G l, ⟨?_, ((cuts_rules h.top).both (cuts_rules h.bot).flip).1⟩,
    fun _ hx => top_iff h hx, fun _ hx => bot_iff h hx⟩
  rcases h.present with ht | hb
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp ht
    obtain ⟨x, hx⟩ := Row.trace_nonempty (h.top r hr)
    have hx' := Row.trace_feasible _ _ hx
    exact ⟨(1,x), (top_iff h hx').mpr (hr.symm ▸ hx)⟩
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hb
    obtain ⟨x, hx⟩ := Row.trace_nonempty (h.bot r hr)
    have hx' := Row.trace_feasible _ _ hx
    exact ⟨(-1,-x), (bot_iff h hx').mpr (hr.symm ▸ hx)⟩

end TruthMines.Results.KalaiGraphPrisms
