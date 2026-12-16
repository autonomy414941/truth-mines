import TruthMines.BroadcastPotential.Estimates

/-!
# From individual paths to source groups

Every minimizer of the ordinary unweighted Rosenthal potential is Nash.
Pairwise properness then identifies the routes of players at the same
source. It also identifies a route with its shortcut followed by the
parent route whenever it uses that shortcut.
-/

namespace TruthMines.BroadcastPotential

open ShapleyNetworkDesignPoS ShapleyNetworkGame SimpleGraph Finset

abbrev Players (m a : ℕ) := Σ x : V m, Fin (mass a x)
abbrev Routes (m : ℕ) := ∀ x : V m, (⊤ : SimpleGraph (V m)).Path x 0

def game (m a : ℕ) : ShapleyNetworkGame (V m) (Players m a) where
  graph := ⊤
  cost := price
  cost_nonneg := price_nonneg
  src i := i.1
  dst _ := 0
  reachable i := by
    by_cases h : i.1 = 0
    · rw [h]
    exact ⟨((top_adj _ _).mpr h).toWalk⟩

variable {m a : ℕ}

lemma price_pos_edge (a : ℕ) (e : Edge m) (h : e ∈ (game m a).graph.edgeSet) :
    0 < (game m a).cost e := by
  induction e using Sym2.ind with
  | _ x y => exact price_pos ((top_adj x y).mp h)

lemma sources (a : ℕ) (x : V m) (hx : x ≠ 0) :
    ∃ i : Players m a, (game m a).src i = x :=
  ⟨⟨x, ⟨0, mass_pos a hx⟩⟩, rfl⟩

lemma nonroot (i : Players m a) : i.1 ≠ 0 := by
  intro hi
  have ht := i.2.isLt
  simp [hi, mass] at ht

def profile (a : ℕ) (P : Routes m) : (game m a).Profile := fun i => P i.1

def marked (P : Routes m) (x : V m) : Finset (Edge m) := (P x).1.edges.toFinset

def load (a : ℕ) (P : Routes m) (e : Edge m) : ℕ :=
  ∑ x : V m, if e ∈ marked P x then mass a x else 0

lemma load_ge {P : Routes m} {x : V m} {e : Edge m} (a : ℕ) (h : e ∈ marked P x) :
    mass a x ≤ load a P e := by
  have hh := single_le_sum (f := fun y => if e ∈ marked P y then mass a y else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ x)
  simpa only [ite_eq_left h, load] using hh

lemma load_eq (a : ℕ) (P : Routes m) (e : Edge m) :
    (game m a).edgeLoad (profile a P) e = load a P e := by
  unfold edgeLoad load
  rw [card_filter, Fintype.sum_sigma]
  apply sum_congr rfl
  intro x _
  change (∑ _ : Fin (mass a x), if e ∈ marked P x then 1 else 0) = _
  simp

noncomputable def potential (a : ℕ) (P : Routes m) : ℝ :=
  ∑ e : Edge m, price e * harmonicSum (load a P e)

lemma potential_eq (a : ℕ) (P : Routes m) :
    (game m a).rosenthalPotential (profile a P) = potential a P := by
  classical
  unfold rosenthalPotential potential
  simp_rw [load_eq]
  change ∑ e ∈ (game m a).graph.edgeFinset, price e * harmonicSum (load a P e) = _
  refine sum_subset (subset_univ _) ?_
  intro e _ he
  rw [← load_eq]
  have hw : (game m a).edgeLoad (profile a P) e = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun i hi => he
      ((game m a).pathEdgeFinset_subset_edgeFinset _ (mem_filter.mp hi).2)
  rw [hw, harmonicSum, mul_zero]

def Minimum {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (G : ShapleyNetworkGame V I) (σ : G.Profile) : Prop :=
  ∀ τ, G.rosenthalPotential σ ≤ G.rosenthalPotential τ

lemma Minimum.nash {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
    {G : ShapleyNetworkGame W I} {σ : G.Profile} (h : Minimum G σ) : G.IsPureNash σ := by
  intro i p
  have := sub_nonneg.mpr (h (Function.update σ i p))
  rwa [rosenthalPotential_update_sub, sub_nonneg] at this

lemma grouped {σ : (game m a).Profile} (hs : Minimum (game m a) σ) :
    ∃ P : Routes m, σ = profile a P ∧ marked P 0 = ∅ := by
  let P : Routes m := fun x => if h : x = 0 then h.symm ▸ Path.nil
    else σ ⟨x, ⟨0, mass_pos a h⟩⟩
  refine ⟨P, ?_, ?_⟩
  · funext i
    change σ i = P i.1
    dsimp only [P]
    erw [dite_eq_right (nonroot i)]
    exact (game m a).nash_subpath_eq (price_pos_edge a) hs.nash
      (i := i) (j := ⟨i.1, ⟨0, mass_pos a (nonroot i)⟩⟩) _ _ subset_union_left subset_union_right
  · simp [marked, P]

def via (P : Routes m) (x : V m) : (⊤ : SimpleGraph (V m)).Path x 0 :=
  if h : x = 0 then P x
  else (Walk.cons ((top_adj x (parent x)).mpr
    (fun he => (parent_lt h).ne (congrArg Fin.val he.symm))) (P (parent x)).1).toPath

lemma via_edges (P : Routes m) {x : V m} (hx : x ≠ 0) :
    (via P x).1.edges.toFinset ⊆ insert (link x) (marked P (parent x)) := by
  rw [via, dite_eq_right hx]
  intro e he
  have he' := Walk.edges_toPath_subset_edges _ (List.mem_toFinset.mp he)
  simpa [marked, link] using he'

/-- Properness rules out seeing the direct link and then departing from
the parent's route. At the root the proposed suffix is empty. -/
lemma follow {P : Routes m} (hs : Minimum (game m a) (profile a P))
    (hzero : marked P 0 = ∅) {x : V m} (hx : x ≠ 0) (h : link x ∈ marked P x) :
    marked P x ⊆ insert (link x) (marked P (parent x)) := by
  let i : Players m a := ⟨x, ⟨0, mass_pos a hx⟩⟩
  obtain ⟨j, hj⟩ : ∃ j : Players m a, marked P (parent x) ⊆ marked P j.1 := by
    by_cases hp : parent x = 0
    · exact ⟨i, by rw [hp, hzero]; exact empty_subset _⟩
    exact ⟨⟨parent x, ⟨0, mass_pos a hp⟩⟩, Subset.rfl⟩
  have he : P x = via P x := by
    refine (game m a).nash_subpath_eq (price_pos_edge a) hs.nash
      (i := i) (j := j) _ _ subset_union_left ?_
    exact (via_edges P hx).trans (insert_subset (mem_union_left _ h) (hj.trans subset_union_right))
  unfold marked
  rw [he]
  exact via_edges P hx

end TruthMines.BroadcastPotential
