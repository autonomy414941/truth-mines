import TruthMines.BergeFulkersonConjecture.DefsAndCoreEquivalences
import Mathlib.Data.Finset.Sort

/-!
# Berge–Fulkerson Conjecture: Non-Weakening Cut Reductions and Two-Factor Duality

This module proves non-weakening structural reductions and complement duality for the
Berge–Fulkerson Conjecture in pure-kernel Lean 4:
* `permuteFulkersonCover`: `S_6`-invariance of Fulkerson 6-perfect-matching double covers.
* `exists_perm_aligning_pairs`: transitive alignment of any two partitions of `Fin 6` into three
  pairwise-disjoint pairs of size `2`.
* `incidentPairs_partition`: at any vertex incident to three distinct edges, a Fulkerson cover
  partitions `Fin 6` into three disjoint 2-element fibers.
* `hasFulkersonCover_iff_hasSixTwoFactorFourCover`: complement duality on cubic graphs between
  Fulkerson 6-perfect-matching double covers and 6-spanning-two-factor 4-covers.
* `hasFulkersonCover_of_independentThreeEdgeCut`: **Independent 3-edge-cut gluing** — if `G` has an
  independent 3-edge cut separating `A` from `Aᶜ` and both contracted side graphs admit Fulkerson
  covers, then `G` admits a Fulkerson cover.
* `hasFulkersonCover_of_triangleContraction`: **Triangle contraction lifting** — if `G` contains a
  triangle `{a, b, c}` whose three external edges form an independent 3-edge cut, any Fulkerson
  cover of the triangle-contracted graph lifts to a Fulkerson cover of `G`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.BergeFulkersonConjecture

open SimpleGraph

section PermutationAndAlignment

private lemma dite_true_local {α : Sort*} {P : Prop} [Decidable P] (h : P)
    (t : P → α) (e : ¬ P → α) : dite P t e = t h := by
  split_ifs
  rfl

private lemma dite_false_local {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P)
    (t : P → α) (e : ¬ P → α) : dite P t e = e h := by
  split_ifs
  rfl

private lemma ite_true_local {α : Sort*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  split_ifs
  rfl

private lemma ite_false_local {α : Sort*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  split_ifs
  rfl

/-- Permuting the six matchings of a Fulkerson cover preserves `HasFulkersonCover`. -/
theorem permuteFulkersonCover {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Fin 6 → Finset (Sym2 V)}
    (hM : ∀ i : Fin 6, IsPerfectMatching G (M i))
    (hcov : ∀ e ∈ G.edgeFinset, (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card = 2)
    (σ : Equiv.Perm (Fin 6)) :
    (∀ i : Fin 6, IsPerfectMatching G (M (σ i))) ∧
    ∀ e ∈ G.edgeFinset, (Finset.univ.filter (fun i : Fin 6 => e ∈ M (σ i))).card = 2 := by
  refine ⟨fun i => hM (σ i), fun e he => ?_⟩
  have hbij : (Finset.univ.filter (fun i : Fin 6 => e ∈ M (σ i))).card =
      (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card := by
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hi.2⟩
    · intro i₁ _ i₂ _ h
      exact σ.injective h
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply j⟩
      simpa using hj.2
  rw [hbij]
  exact hcov e he

private lemma finset_card_two_list {α : Type*} [LinearOrder α] {S : Finset α}
    (hcard : S.card = 2) :
    ∃ x y : α, x ≠ y ∧ S.sort (· ≤ ·) = [x, y] := by
  have hlen : (S.sort (· ≤ ·)).length = 2 := by
    rw [Finset.length_sort]
    exact hcard
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  rcases hL : S.sort (· ≤ ·) with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hnd
    have hxy : x ≠ y := by
      intro heq
      have hmem := (List.nodup_cons.mp hnd).1
      exact hmem (by simp [heq])
    exact ⟨x, y, hxy, rfl⟩
  · rw [hL] at hlen; simp at hlen

/-- Given any two ordered partitions `P, Q : Fin 3 → Finset (Fin 6)` of `Fin 6` into three
pairwise-disjoint pairs of size `2`, there exists a permutation `σ : Equiv.Perm (Fin 6)` sending
`Q j` onto `P j` for every `j : Fin 3`. -/
theorem exists_perm_aligning_pairs
    (P Q : Fin 3 → Finset (Fin 6))
    (hP_card : ∀ j : Fin 3, (P j).card = 2)
    (hP_disj : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
    (hQ_card : ∀ j : Fin 3, (Q j).card = 2)
    (hQ_disj : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → Disjoint (Q j₁) (Q j₂)) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ (j : Fin 3) (i : Fin 6), i ∈ Q j ↔ σ i ∈ P j := by
  choose px py hpxy hp_eq using fun j : Fin 3 => finset_card_two_list (hP_card j)
  choose qx qy hqxy hq_eq using fun j : Fin 3 => finset_card_two_list (hQ_card j)
  have hp_mem : ∀ j : Fin 3, px j ∈ P j ∧ py j ∈ P j := by
    intro j
    rw [← Finset.mem_sort (r := (· ≤ ·)), ← Finset.mem_sort (r := (· ≤ ·)), hp_eq j]
    simp
  have hq_iff : ∀ (j : Fin 3) (i : Fin 6), i ∈ Q j ↔ i = qx j ∨ i = qy j := by
    intro j i
    rw [← Finset.mem_sort (r := (· ≤ ·)), hq_eq j]
    simp
  have hQ_cover : ∀ i : Fin 6, ∃ j : Fin 3, i ∈ Q j := by
    have hunion : Q 0 ∪ Q 1 ∪ Q 2 = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hd01 : Disjoint (Q 0) (Q 1) := hQ_disj 0 1 (by decide)
      have hd02 : Disjoint (Q 0) (Q 2) := hQ_disj 0 2 (by decide)
      have hd12 : Disjoint (Q 1) (Q 2) := hQ_disj 1 2 (by decide)
      have hd012 : Disjoint (Q 0 ∪ Q 1) (Q 2) := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
      rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
        hQ_card 0, hQ_card 1, hQ_card 2, Fintype.card_fin]
    intro i
    have hi : i ∈ Q 0 ∪ Q 1 ∪ Q 2 := by rw [hunion]; exact Finset.mem_univ i
    simp only [Finset.mem_union] at hi
    rcases hi with (hi | hi) | hi
    · exact ⟨0, hi⟩
    · exact ⟨1, hi⟩
    · exact ⟨2, hi⟩
  let step : Fin 3 → Fin 6 → Fin 6 := fun j i =>
    if i = qx j then px j else py j
  let f : Fin 6 → Fin 6 := fun i =>
    if i ∈ Q 0 then step 0 i
    else if i ∈ Q 1 then step 1 i
    else step 2 i
  have hf_on : ∀ (j : Fin 3) (i : Fin 6), i ∈ Q j → f i = step j i := by
    intro j i hi
    fin_cases j
    · change i ∈ Q 0 at hi
      dsimp [f]; exact ite_true_local hi _ _
    · change i ∈ Q 1 at hi
      have hn0 : i ∉ Q 0 := Finset.disjoint_right.mp (hQ_disj 0 1 (by decide)) hi
      dsimp [f]; rw [ite_false_local hn0, ite_true_local hi]
    · change i ∈ Q 2 at hi
      have hn0 : i ∉ Q 0 := Finset.disjoint_right.mp (hQ_disj 0 2 (by decide)) hi
      have hn1 : i ∉ Q 1 := Finset.disjoint_right.mp (hQ_disj 1 2 (by decide)) hi
      dsimp [f]; rw [ite_false_local hn0, ite_false_local hn1]
  have hf_map : ∀ (j : Fin 3) (i : Fin 6), i ∈ Q j → f i ∈ P j := by
    intro j i hi
    rw [hf_on j i hi]
    dsimp [step]
    split_ifs
    · exact (hp_mem j).1
    · exact (hp_mem j).2
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hfeq
    rcases hQ_cover i₁ with ⟨j₁, hj₁⟩
    rcases hQ_cover i₂ with ⟨j₂, hj₂⟩
    have hp1 : f i₁ ∈ P j₁ := hf_map j₁ i₁ hj₁
    have hp2 : f i₂ ∈ P j₂ := hf_map j₂ i₂ hj₂
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hP_disj j₁ j₂ hne) hp1 (hfeq ▸ hp2)
    subst hj_eq
    rw [hf_on j₁ i₁ hj₁, hf_on j₁ i₂ hj₂] at hfeq
    dsimp [step] at hfeq
    by_cases h1 : i₁ = qx j₁ <;> by_cases h2 : i₂ = qx j₁
    · exact h1.trans h2.symm
    · rw [ite_true_local h1, ite_false_local h2] at hfeq
      exact False.elim (hpxy j₁ hfeq)
    · rw [ite_false_local h1, ite_true_local h2] at hfeq
      exact False.elim (hpxy j₁ hfeq.symm)
    · rcases (hq_iff j₁ i₁).mp hj₁ with hi₁ | hi₁
      · exact False.elim (h1 hi₁)
      · rcases (hq_iff j₁ i₂).mp hj₂ with hi₂ | hi₂
        · exact False.elim (h2 hi₂)
        · exact hi₁.trans hi₂.symm
  let σ : Equiv.Perm (Fin 6) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨σ, fun j i => ?_⟩
  constructor
  · intro hi; exact hf_map j i hi
  · intro hpi
    rcases hQ_cover i with ⟨j', hj'⟩
    have hpj' : σ i ∈ P j' := hf_map j' i hj'
    have hjj' : j = j' := by
      by_contra hne
      exact Finset.disjoint_left.mp (hP_disj j j' hne) hpi hpj'
    rwa [hjj']

/-- In any Fulkerson cover `M` of `G`, three distinct edges `e : Fin 3 → Sym2 V` incident to a
vertex `v` induce a partition of `Fin 6` into three pairwise-disjoint pairs of size `2`. -/
lemma incidentPairs_partition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Fin 6 → Finset (Sym2 V)}
    (hM : ∀ i : Fin 6, IsPerfectMatching G (M i))
    (hcov : ∀ e ∈ G.edgeFinset, (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card = 2)
    (v : V) (e : Fin 3 → Sym2 V)
    (he_mem : ∀ j : Fin 3, e j ∈ G.edgeFinset)
    (he_inc : ∀ j : Fin 3, v ∈ e j)
    (he_inj : Function.Injective e) :
    (∀ j : Fin 3, (Finset.univ.filter (fun i : Fin 6 => e j ∈ M i)).card = 2) ∧
    (∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
      Disjoint (Finset.univ.filter (fun i : Fin 6 => e j₁ ∈ M i))
               (Finset.univ.filter (fun i : Fin 6 => e j₂ ∈ M i))) := by
  refine ⟨fun j => hcov (e j) (he_mem j), fun j₁ j₂ hne => ?_⟩
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [Finset.mem_filter] at hi1 hi2
  have hcard : ((M i).filter (fun x => v ∈ x)).card = 1 := (hM i).2 v
  rcases Finset.card_eq_one.mp hcard with ⟨x, hx⟩
  have h1 : e j₁ ∈ (M i).filter (fun x => v ∈ x) := Finset.mem_filter.mpr ⟨hi1.2, he_inc j₁⟩
  have h2 : e j₂ ∈ (M i).filter (fun x => v ∈ x) := Finset.mem_filter.mpr ⟨hi2.2, he_inc j₂⟩
  rw [hx, Finset.mem_singleton] at h1 h2
  exact hne (he_inj (h1.trans h2.symm))

end PermutationAndAlignment

section TwoFactorFourCoverDuality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A subset `H` of edges of `G` is a **spanning two-factor** (2-regular spanning subgraph) if
`H ⊆ G.edgeFinset` and every vertex `v : V` is incident to exactly two edges of `H`. -/
def IsSpanningTwoFactor (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset (Sym2 V)) : Prop :=
  H ⊆ G.edgeFinset ∧ ∀ v : V, (H.filter (fun e => v ∈ e)).card = 2

/-- **Six-two-factor four-cover**: six spanning 2-regular subgraphs covering every edge of `G`
with multiplicity `4`. -/
def HasSixTwoFactorFourCover (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ H : Fin 6 → Finset (Sym2 V),
    (∀ i : Fin 6, IsSpanningTwoFactor G (H i)) ∧
    ∀ e ∈ G.edgeFinset, (Finset.univ.filter (fun i : Fin 6 => e ∈ H i)).card = 4

private lemma incident_edgeFinset_card_eq_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsCubic G) (v : V) :
    (G.edgeFinset.filter (fun e => v ∈ e)).card = 3 := by
  have hbij : (G.edgeFinset.filter (fun e => v ∈ e)).card = G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree]
    congr 1
    ext e
    simp only [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_edgeFinset, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  rw [hbij, hG v]

private lemma filter_sdiff_incident {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) (v : V) :
    ((G.edgeFinset \ S).filter (fun e => v ∈ e)) =
      (G.edgeFinset.filter (fun e => v ∈ e)) \ (S.filter (fun e => v ∈ e)) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  tauto

/-- **Complement duality on cubic graphs**: a finite cubic graph admits a Fulkerson
6-perfect-matching double cover if and only if it admits a 6-spanning-two-factor 4-cover. -/
theorem hasFulkersonCover_iff_hasSixTwoFactorFourCover {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsCubic G) :
    HasFulkersonCover G ↔ HasSixTwoFactorFourCover G := by
  constructor
  · rintro ⟨M, hM, hcov⟩
    refine ⟨fun i => G.edgeFinset \ M i, fun i => ⟨Finset.sdiff_subset, fun v => ?_⟩, fun e he => ?_⟩
    · rw [filter_sdiff_incident]
      have hsub : (M i).filter (fun x => v ∈ x) ⊆ G.edgeFinset.filter (fun x => v ∈ x) :=
        Finset.filter_subset_filter _ (hM i).1
      have hsum := Finset.card_sdiff_add_card_inter
        (G.edgeFinset.filter (fun x => v ∈ x)) ((M i).filter (fun x => v ∈ x))
      rw [Finset.inter_eq_right.mpr hsub, incident_edgeFinset_card_eq_three hG v, (hM i).2 v] at hsum
      omega
    · have hfeq : Finset.univ.filter (fun i : Fin 6 => e ∈ G.edgeFinset \ M i) =
          Finset.univ \ Finset.univ.filter (fun i : Fin 6 => e ∈ M i) := by
        ext i
        simp [he]
      rw [hfeq]
      have hsum := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6))
        (Finset.univ.filter (fun i : Fin 6 => e ∈ M i))
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hcov e he] at hsum
      omega
  · rintro ⟨H, hH, hcov⟩
    refine ⟨fun i => G.edgeFinset \ H i, fun i => ⟨Finset.sdiff_subset, fun v => ?_⟩, fun e he => ?_⟩
    · rw [filter_sdiff_incident]
      have hsub : (H i).filter (fun x => v ∈ x) ⊆ G.edgeFinset.filter (fun x => v ∈ x) :=
        Finset.filter_subset_filter _ (hH i).1
      have hsum := Finset.card_sdiff_add_card_inter
        (G.edgeFinset.filter (fun x => v ∈ x)) ((H i).filter (fun x => v ∈ x))
      rw [Finset.inter_eq_right.mpr hsub, incident_edgeFinset_card_eq_three hG v, (hH i).2 v] at hsum
      omega
    · have hfeq : Finset.univ.filter (fun i : Fin 6 => e ∈ G.edgeFinset \ H i) =
          Finset.univ \ Finset.univ.filter (fun i : Fin 6 => e ∈ H i) := by
        ext i
        simp [he]
      rw [hfeq]
      have hsum := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6))
        (Finset.univ.filter (fun i : Fin 6 => e ∈ H i))
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hcov e he] at hsum
      omega

end TwoFactorFourCoverDuality

section IndependentThreeEdgeCutGluing

/-- Vertex set obtained by retaining `A` and contracting `Aᶜ` to `none`. -/
abbrev LeftCutVertex {V : Type*} (A : Finset V) :=
  Option {x : V // x ∈ A}

/-- Vertex set obtained by retaining `Aᶜ` and contracting `A` to `none`. -/
abbrev RightCutVertex {V : Type*} (A : Finset V) :=
  Option {x : V // x ∉ A}

/-- Adjacency on `LeftCutVertex A` where `none` is joined to `u 0, u 1, u 2`. -/
def leftCutAdj {V : Type*} (G : SimpleGraph V) (A : Finset V) (u : Fin 3 → V)
    (x y : LeftCutVertex A) : Prop :=
  match x, y with
  | some a, some b => G.Adj a.1 b.1
  | none, some a => ∃ j : Fin 3, a.1 = u j
  | some a, none => ∃ j : Fin 3, a.1 = u j
  | none, none => False

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (u : Fin 3 → V) :
    DecidableRel (leftCutAdj G A u) := by
  intro x y
  cases x <;> cases y <;> dsimp [leftCutAdj] <;> infer_instance

/-- Left side graph of an independent 3-edge cut (`A` retained, `Aᶜ` contracted to `none`). -/
def leftCutGraph {V : Type*} (G : SimpleGraph V) (A : Finset V) (u : Fin 3 → V) :
    SimpleGraph (LeftCutVertex A) where
  Adj := leftCutAdj G A u
  symm := ⟨fun x y h =>
    match x, y, h with
    | none, none, h => h
    | none, some _, h => h
    | some _, none, h => h
    | some _, some _, h => SimpleGraph.Adj.symm h⟩
  loopless := ⟨fun x h =>
    match x, h with
    | none, h => h
    | some _, h => G.ne_of_adj h rfl⟩

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (u : Fin 3 → V) :
    DecidableRel (leftCutGraph G A u).Adj :=
  inferInstanceAs (DecidableRel (leftCutAdj G A u))

/-- Adjacency on `RightCutVertex A` where `none` is joined to `w 0, w 1, w 2`. -/
def rightCutAdj {V : Type*} (G : SimpleGraph V) (A : Finset V) (w : Fin 3 → V)
    (x y : RightCutVertex A) : Prop :=
  match x, y with
  | some a, some b => G.Adj a.1 b.1
  | none, some a => ∃ j : Fin 3, a.1 = w j
  | some a, none => ∃ j : Fin 3, a.1 = w j
  | none, none => False

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (w : Fin 3 → V) :
    DecidableRel (rightCutAdj G A w) := by
  intro x y
  cases x <;> cases y <;> dsimp [rightCutAdj] <;> infer_instance

/-- Right side graph of an independent 3-edge cut (`Aᶜ` retained, `A` contracted to `none`). -/
def rightCutGraph {V : Type*} (G : SimpleGraph V) (A : Finset V) (w : Fin 3 → V) :
    SimpleGraph (RightCutVertex A) where
  Adj := rightCutAdj G A w
  symm := ⟨fun x y h =>
    match x, y, h with
    | none, none, h => h
    | none, some _, h => h
    | some _, none, h => h
    | some _, some _, h => SimpleGraph.Adj.symm h⟩
  loopless := ⟨fun x h =>
    match x, h with
    | none, h => h
    | some _, h => G.ne_of_adj h rfl⟩

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (w : Fin 3 → V) :
    DecidableRel (rightCutGraph G A w).Adj :=
  inferInstanceAs (DecidableRel (rightCutAdj G A w))

private lemma unorderedPair_map_pair {α β : Type*} (f : α → β) (x y : α) :
    s(x, y).map f = s(f x, f y) := rfl

private lemma unorderedPair_mem_map {α β : Type*} (f : α → β) {x : α} {e : Sym2 α} (h : x ∈ e) :
    f x ∈ e.map f := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp h with rfl | rfl
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _

private def toLeftVertex {V : Type*} [DecidableEq V] (A : Finset V) (v : V) :
    LeftCutVertex A :=
  if h : v ∈ A then some ⟨v, h⟩ else none

private def toRightVertex {V : Type*} [DecidableEq V] (A : Finset V) (v : V) :
    RightCutVertex A :=
  if h : v ∉ A then some ⟨v, h⟩ else none

/-- **Independent 3-edge-cut gluing**: if `{s(u 0, w 0), s(u 1, w 1), s(u 2, w 2)}` is an
independent 3-edge cut of `G` separating `A` from `Aᶜ` (`u` injective in `A`, `w` injective in `Aᶜ`),
and both contracted side graphs `leftCutGraph G A u` and `rightCutGraph G A w` admit Fulkerson
covers, then `G` admits a Fulkerson cover. -/
theorem hasFulkersonCover_of_independentThreeEdgeCut
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (A : Finset V) (u w : Fin 3 → V)
    (hu_mem : ∀ j : Fin 3, u j ∈ A)
    (hw_mem : ∀ j : Fin 3, w j ∉ A)
    (hu_inj : Function.Injective u)
    (hw_inj : Function.Injective w)
    (hcut_adj : ∀ j : Fin 3, G.Adj (u j) (w j))
    (hcut_only : ∀ x y : V, x ∈ A → y ∉ A → G.Adj x y → ∃ j : Fin 3, x = u j ∧ y = w j)
    (hL : HasFulkersonCover (leftCutGraph G A u))
    (hR : HasFulkersonCover (rightCutGraph G A w)) :
    HasFulkersonCover G := by
  rcases hL with ⟨ML, hML, hML_cov⟩
  rcases hR with ⟨MR₀, hMR₀, hMR₀_cov⟩
  let eL : Fin 3 → Sym2 (LeftCutVertex A) := fun j => s(none, some ⟨u j, hu_mem j⟩)
  let eR : Fin 3 → Sym2 (RightCutVertex A) := fun j => s(none, some ⟨w j, hw_mem j⟩)
  have heL_mem : ∀ j : Fin 3, eL j ∈ (leftCutGraph G A u).edgeFinset := fun j =>
    SimpleGraph.mem_edgeFinset.mpr ⟨j, rfl⟩
  have heR_mem : ∀ j : Fin 3, eR j ∈ (rightCutGraph G A w).edgeFinset := fun j =>
    SimpleGraph.mem_edgeFinset.mpr ⟨j, rfl⟩
  have heL_inj : Function.Injective eL := by
    intro j₁ j₂ h
    dsimp [eL] at h
    rcases Sym2.eq_iff.mp h with ⟨_, hs⟩ | ⟨hnone, _⟩
    · exact hu_inj (congrArg Subtype.val (Option.some.inj hs))
    · nomatch hnone
  have heR_inj : Function.Injective eR := by
    intro j₁ j₂ h
    dsimp [eR] at h
    rcases Sym2.eq_iff.mp h with ⟨_, hs⟩ | ⟨hnone, _⟩
    · exact hw_inj (congrArg Subtype.val (Option.some.inj hs))
    · nomatch hnone
  have hPL := incidentPairs_partition hML hML_cov none eL heL_mem (fun _ => Sym2.mem_mk_left _ _) heL_inj
  have hPR := incidentPairs_partition hMR₀ hMR₀_cov none eR heR_mem (fun _ => Sym2.mem_mk_left _ _) heR_inj
  rcases exists_perm_aligning_pairs
      (fun j => Finset.univ.filter (fun i : Fin 6 => eL j ∈ ML i))
      (fun j => Finset.univ.filter (fun i : Fin 6 => eR j ∈ MR₀ i))
      hPL.1 hPL.2 hPR.1 hPR.2 with ⟨σ, hσ⟩
  let MR : Fin 6 → Finset (Sym2 (RightCutVertex A)) := fun i => MR₀ (σ.symm i)
  have hMR_all := permuteFulkersonCover hMR₀ hMR₀_cov σ.symm
  have hMR : ∀ i : Fin 6, IsPerfectMatching (rightCutGraph G A w) (MR i) := hMR_all.1
  have hMR_cov : ∀ e ∈ (rightCutGraph G A w).edgeFinset,
      (Finset.univ.filter (fun i : Fin 6 => e ∈ MR i)).card = 2 := hMR_all.2
  have halign : ∀ (j : Fin 3) (i : Fin 6), eL j ∈ ML i ↔ eR j ∈ MR i := by
    intro j i
    have h := hσ j (σ.symm i)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at h
    exact h.symm
  let toL := toLeftVertex A
  let toR := toRightVertex A
  have htoL_in : ∀ {x : V} (hx : x ∈ A), toL x = some ⟨x, hx⟩ := fun hx =>
    dite_true_local hx _ _
  have htoL_out : ∀ {x : V} (hx : x ∉ A), toL x = none := fun hx =>
    dite_false_local hx _ _
  have htoR_out : ∀ {x : V} (hx : x ∉ A), toR x = some ⟨x, hx⟩ := fun hx =>
    dite_true_local hx _ _
  have htoR_in : ∀ {x : V} (hx : x ∈ A), toR x = none := fun hx =>
    dite_false_local (fun h => h hx) _ _
  have hloopL : ∀ i : Fin 6, s((none : LeftCutVertex A), none) ∉ ML i := by
    intro i hm
    have he := SimpleGraph.mem_edgeFinset.mp ((hML i).1 hm)
    exact he
  have hloopR : ∀ i : Fin 6, s((none : RightCutVertex A), none) ∉ MR i := by
    intro i hm
    have he := SimpleGraph.mem_edgeFinset.mp ((hMR i).1 hm)
    exact he
  have hcut_mapL : ∀ j : Fin 3, s(u j, w j).map toL = eL j := by
    intro j
    rw [unorderedPair_map_pair, htoL_in (hu_mem j), htoL_out (hw_mem j), Sym2.eq_swap]
  have hcut_mapR : ∀ j : Fin 3, s(u j, w j).map toR = eR j := by
    intro j
    rw [unorderedPair_map_pair, htoR_in (hu_mem j), htoR_out (hw_mem j)]
  let M : Fin 6 → Finset (Sym2 V) := fun i =>
    G.edgeFinset.filter (fun e => e.map toL ∈ ML i ∨ e.map toR ∈ MR i)
  have hleft_xy : ∀ {x y : V} (hx : x ∈ A), G.Adj x y →
      s(x, y).map toL ∈ (leftCutGraph G A u).edgeFinset ∧
      (∀ i : Fin 6, s(x, y) ∈ M i ↔ s(x, y).map toL ∈ ML i) := by
    intro x y hx hadj
    have heG : s(x, y) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    by_cases hy : y ∈ A
    · have hmL : s(x, y).map toL = s(some ⟨x, hx⟩, some ⟨y, hy⟩) := by
        rw [unorderedPair_map_pair, htoL_in hx, htoL_in hy]
      have hmR : s(x, y).map toR = s(none, none) := by
        rw [unorderedPair_map_pair, htoR_in hx, htoR_in hy]
      refine ⟨?_, fun i => ?_⟩
      · rw [hmL, SimpleGraph.mem_edgeFinset]; exact hadj
      · simp only [M, Finset.mem_filter, heG, true_and, hmR]
        exact ⟨fun h => h.resolve_right (hloopR i), fun h => Or.inl h⟩
    · rcases hcut_only x y hx hy hadj with ⟨j, rfl, rfl⟩
      refine ⟨?_, fun i => ?_⟩
      · rw [hcut_mapL j]; exact heL_mem j
      · simp only [M, Finset.mem_filter, heG, true_and, hcut_mapL j, hcut_mapR j, ← halign j i,
          or_self]
  have hright_xy : ∀ {x y : V} (hx : x ∉ A), G.Adj x y →
      s(x, y).map toR ∈ (rightCutGraph G A w).edgeFinset ∧
      (∀ i : Fin 6, s(x, y) ∈ M i ↔ s(x, y).map toR ∈ MR i) := by
    intro x y hx hadj
    have heG : s(x, y) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    by_cases hy : y ∉ A
    · have hmR : s(x, y).map toR = s(some ⟨x, hx⟩, some ⟨y, hy⟩) := by
        rw [unorderedPair_map_pair, htoR_out hx, htoR_out hy]
      have hmL : s(x, y).map toL = s(none, none) := by
        rw [unorderedPair_map_pair, htoL_out hx, htoL_out hy]
      refine ⟨?_, fun i => ?_⟩
      · rw [hmR, SimpleGraph.mem_edgeFinset]; exact hadj
      · simp only [M, Finset.mem_filter, heG, true_and, hmL]
        exact ⟨fun h => h.resolve_left (hloopL i), fun h => Or.inr h⟩
    · have hyA : y ∈ A := Classical.not_not.mp hy
      rcases hcut_only y x hyA hx hadj.symm with ⟨j, rfl, rfl⟩
      have hswap : s(w j, u j) = s(u j, w j) := Sym2.eq_swap
      refine ⟨?_, fun i => ?_⟩
      · rw [hswap, hcut_mapR j]; exact heR_mem j
      · rw [hswap]
        simp only [M, Finset.mem_filter, hswap ▸ heG, true_and, hcut_mapL j, hcut_mapR j,
          halign j i, or_self]
  refine ⟨M, fun i => ⟨Finset.filter_subset _ _, fun v => ?_⟩, fun e he => ?_⟩
  · by_cases hv : v ∈ A
    · rcases Finset.card_eq_one.mp ((hML i).2 (some ⟨v, hv⟩)) with ⟨f₀, hf₀⟩
      have hf₀_mem : f₀ ∈ (ML i).filter (fun f => (some ⟨v, hv⟩ : LeftCutVertex A) ∈ f) := by
        rw [hf₀]; exact Finset.mem_singleton_self f₀
      rw [Finset.mem_filter] at hf₀_mem
      have hf₀_edge : f₀ ∈ (leftCutGraph G A u).edgeFinset := (hML i).1 hf₀_mem.1
      have hlift : ∃ y : V, G.Adj v y ∧ s(v, y).map toL = f₀ := by
        induction f₀ using Sym2.ind with
        | _ z₁ z₂ =>
          have hadjL : (leftCutGraph G A u).Adj z₁ z₂ := SimpleGraph.mem_edgeFinset.mp hf₀_edge
          rcases Sym2.mem_iff.mp hf₀_mem.2 with h1 | h2
          · subst h1
            cases z₂ with
            | none =>
              rcases hadjL with ⟨j, hj⟩
              dsimp at hj
              subst hj
              refine ⟨w j, hcut_adj j, ?_⟩
              rw [hcut_mapL j]; exact Sym2.eq_swap
            | some y =>
              refine ⟨y.1, hadjL, ?_⟩
              rw [unorderedPair_map_pair, htoL_in hv, htoL_in y.2]
          · subst h2
            have hadjL' := hadjL.symm
            cases z₁ with
            | none =>
              rcases hadjL' with ⟨j, hj⟩
              dsimp at hj
              subst hj
              refine ⟨w j, hcut_adj j, ?_⟩
              rw [hcut_mapL j]
            | some y =>
              refine ⟨y.1, hadjL', ?_⟩
              rw [unorderedPair_map_pair, htoL_in hv, htoL_in y.2, Sym2.eq_swap]
      rcases hlift with ⟨y₀, hadj₀, hmap₀⟩
      have hfeq : (M i).filter (fun e => v ∈ e) = {s(v, y₀)} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨heM, hve⟩
          have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp heM).1
          induction e using Sym2.ind with
          | _ x₁ x₂ =>
            have hadj12 : G.Adj x₁ x₂ := SimpleGraph.mem_edgeFinset.mp heG
            have hnorm : ∃ y : V, G.Adj v y ∧ s(x₁, x₂) = s(v, y) := by
              rcases Sym2.mem_iff.mp hve with rfl | rfl
              · exact ⟨x₂, hadj12, rfl⟩
              · exact ⟨x₁, hadj12.symm, Sym2.eq_swap⟩
            rcases hnorm with ⟨y, hadjy, hseq⟩
            rw [hseq] at heM ⊢
            have hmL_in : s(v, y).map toL ∈ ML i := ((hleft_xy hv hadjy).2 i).mp heM
            have hv_in_map : (some ⟨v, hv⟩ : LeftCutVertex A) ∈ s(v, y).map toL := by
              rw [unorderedPair_map_pair, htoL_in hv]; exact Sym2.mem_mk_left _ _
            have hmap_eq : s(v, y).map toL = f₀ := by
              have hmem_f : s(v, y).map toL ∈
                  (ML i).filter (fun f => (some ⟨v, hv⟩ : LeftCutVertex A) ∈ f) :=
                Finset.mem_filter.mpr ⟨hmL_in, hv_in_map⟩
              rwa [hf₀, Finset.mem_singleton] at hmem_f
            have hboth : s(v, y).map toL = s(v, y₀).map toL := hmap_eq.trans hmap₀.symm
            rw [unorderedPair_map_pair, unorderedPair_map_pair, htoL_in hv] at hboth
            by_cases hy : y ∈ A <;> by_cases hy₀ : y₀ ∈ A
            · rw [htoL_in hy, htoL_in hy₀] at hboth
              rcases Sym2.eq_iff.mp hboth with ⟨_, h2⟩ | ⟨h1, h2⟩
              · have hyy : y = y₀ := congrArg Subtype.val (Option.some.inj h2)
                rw [hyy]
              · have hv1 : v = y₀ := congrArg Subtype.val (Option.some.inj h1)
                have hv2 : y = v := congrArg Subtype.val (Option.some.inj h2)
                rw [hv2, hv1]
            · rw [htoL_in hy, htoL_out hy₀] at hboth
              rcases Sym2.eq_iff.mp hboth with ⟨_, h2⟩ | ⟨h1, _⟩
              · nomatch h2
              · nomatch h1
            · rw [htoL_out hy, htoL_in hy₀] at hboth
              rcases Sym2.eq_iff.mp hboth with ⟨_, h2⟩ | ⟨_, h2⟩
              · nomatch h2
              · nomatch h2
            · rcases hcut_only v y hv hy hadjy with ⟨j₁, hj₁v, rfl⟩
              rcases hcut_only v y₀ hv hy₀ hadj₀ with ⟨j₂, hj₂v, rfl⟩
              rw [hu_inj (hj₁v.symm.trans hj₂v)]
        · rintro rfl
          refine ⟨((hleft_xy hv hadj₀).2 i).mpr ?_, Sym2.mem_mk_left _ _⟩
          rw [hmap₀]; exact hf₀_mem.1
      rw [hfeq, Finset.card_singleton]
    · rcases Finset.card_eq_one.mp ((hMR i).2 (some ⟨v, hv⟩)) with ⟨f₀, hf₀⟩
      have hf₀_mem : f₀ ∈ (MR i).filter (fun f => (some ⟨v, hv⟩ : RightCutVertex A) ∈ f) := by
        rw [hf₀]; exact Finset.mem_singleton_self f₀
      rw [Finset.mem_filter] at hf₀_mem
      have hf₀_edge : f₀ ∈ (rightCutGraph G A w).edgeFinset := (hMR i).1 hf₀_mem.1
      have hlift : ∃ y : V, G.Adj v y ∧ s(v, y).map toR = f₀ := by
        induction f₀ using Sym2.ind with
        | _ z₁ z₂ =>
          have hadjR : (rightCutGraph G A w).Adj z₁ z₂ := SimpleGraph.mem_edgeFinset.mp hf₀_edge
          rcases Sym2.mem_iff.mp hf₀_mem.2 with h1 | h2
          · subst h1
            cases z₂ with
            | none =>
              rcases hadjR with ⟨j, hj⟩
              dsimp at hj
              subst hj
              refine ⟨u j, (hcut_adj j).symm, ?_⟩
              rw [Sym2.eq_swap, hcut_mapR j]; exact Sym2.eq_swap
            | some y =>
              refine ⟨y.1, hadjR, ?_⟩
              rw [unorderedPair_map_pair, htoR_out hv, htoR_out y.2]
          · subst h2
            have hadjR' := hadjR.symm
            cases z₁ with
            | none =>
              rcases hadjR' with ⟨j, hj⟩
              dsimp at hj
              subst hj
              refine ⟨u j, (hcut_adj j).symm, ?_⟩
              rw [Sym2.eq_swap, hcut_mapR j]
            | some y =>
              refine ⟨y.1, hadjR', ?_⟩
              rw [unorderedPair_map_pair, htoR_out hv, htoR_out y.2, Sym2.eq_swap]
      rcases hlift with ⟨y₀, hadj₀, hmap₀⟩
      have hfeq : (M i).filter (fun e => v ∈ e) = {s(v, y₀)} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨heM, hve⟩
          have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp heM).1
          induction e using Sym2.ind with
          | _ x₁ x₂ =>
            have hadj12 : G.Adj x₁ x₂ := SimpleGraph.mem_edgeFinset.mp heG
            have hnorm : ∃ y : V, G.Adj v y ∧ s(x₁, x₂) = s(v, y) := by
              rcases Sym2.mem_iff.mp hve with rfl | rfl
              · exact ⟨x₂, hadj12, rfl⟩
              · exact ⟨x₁, hadj12.symm, Sym2.eq_swap⟩
            rcases hnorm with ⟨y, hadjy, hseq⟩
            rw [hseq] at heM ⊢
            have hmR_in : s(v, y).map toR ∈ MR i := ((hright_xy hv hadjy).2 i).mp heM
            have hv_in_map : (some ⟨v, hv⟩ : RightCutVertex A) ∈ s(v, y).map toR := by
              rw [unorderedPair_map_pair, htoR_out hv]; exact Sym2.mem_mk_left _ _
            have hmap_eq : s(v, y).map toR = f₀ := by
              have hmem_f : s(v, y).map toR ∈
                  (MR i).filter (fun f => (some ⟨v, hv⟩ : RightCutVertex A) ∈ f) :=
                Finset.mem_filter.mpr ⟨hmR_in, hv_in_map⟩
              rwa [hf₀, Finset.mem_singleton] at hmem_f
            have hboth : s(v, y).map toR = s(v, y₀).map toR := hmap_eq.trans hmap₀.symm
            rw [unorderedPair_map_pair, unorderedPair_map_pair, htoR_out hv] at hboth
            by_cases hy : y ∉ A <;> by_cases hy₀ : y₀ ∉ A
            · rw [htoR_out hy, htoR_out hy₀] at hboth
              rcases Sym2.eq_iff.mp hboth with ⟨_, h2⟩ | ⟨h1, h2⟩
              · have hyy : y = y₀ := congrArg Subtype.val (Option.some.inj h2)
                rw [hyy]
              · have hv1 : v = y₀ := congrArg Subtype.val (Option.some.inj h1)
                have hv2 : y = v := congrArg Subtype.val (Option.some.inj h2)
                rw [hv2, hv1]
            · have hy₀A : y₀ ∈ A := Classical.not_not.mp hy₀
              rw [htoR_out hy, htoR_in hy₀A] at hboth
              rcases Sym2.eq_iff.mp hboth with ⟨_, h2⟩ | ⟨h1, _⟩
              · nomatch h2
              · nomatch h1
            · have hyA : y ∈ A := Classical.not_not.mp hy
              rw [htoR_in hyA, htoR_out hy₀] at hboth
              rcases Sym2.eq_iff.mp hboth with ⟨_, h2⟩ | ⟨_, h2⟩
              · nomatch h2
              · nomatch h2
            · have hyA : y ∈ A := Classical.not_not.mp hy
              have hy₀A : y₀ ∈ A := Classical.not_not.mp hy₀
              rcases hcut_only y v hyA hv hadjy.symm with ⟨j₁, rfl, hj₁v⟩
              rcases hcut_only y₀ v hy₀A hv hadj₀.symm with ⟨j₂, rfl, hj₂v⟩
              rw [hw_inj (hj₁v.symm.trans hj₂v)]
        · rintro rfl
          refine ⟨((hright_xy hv hadj₀).2 i).mpr ?_, Sym2.mem_mk_left _ _⟩
          rw [hmap₀]; exact hf₀_mem.1
      rw [hfeq, Finset.card_singleton]
  · induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      by_cases hx : x ∈ A
      · rcases hleft_xy hx hadj with ⟨heL, hiff⟩
        have hfeq : Finset.univ.filter (fun i : Fin 6 => s(x, y) ∈ M i) =
            Finset.univ.filter (fun i : Fin 6 => s(x, y).map toL ∈ ML i) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff i
        rw [hfeq]; exact hML_cov _ heL
      · rcases hright_xy hx hadj with ⟨heR, hiff⟩
        have hfeq : Finset.univ.filter (fun i : Fin 6 => s(x, y) ∈ M i) =
            Finset.univ.filter (fun i : Fin 6 => s(x, y).map toR ∈ MR i) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff i
        rw [hfeq]; exact hMR_cov _ heR

end IndependentThreeEdgeCutGluing

section TriangleContraction

/-- Transport of Fulkerson covers along any graph isomorphism `φ : H₁ ≃g H₂`. -/
theorem hasFulkersonCover_of_iso
    {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    {H₁ : SimpleGraph W₁} [DecidableRel H₁.Adj]
    {H₂ : SimpleGraph W₂} [DecidableRel H₂.Adj]
    (φ : H₁ ≃g H₂) (hF : HasFulkersonCover H₂) :
    HasFulkersonCover H₁ := by
  rcases hF with ⟨M₂, hM₂, hcov₂⟩
  have hmap_edge : ∀ e ∈ H₁.edgeFinset, e.map φ ∈ H₂.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact φ.map_rel_iff.mpr he
  let M₁ : Fin 6 → Finset (Sym2 W₁) := fun i =>
    H₁.edgeFinset.filter (fun e => e.map φ ∈ M₂ i)
  refine ⟨M₁, fun i => ⟨Finset.filter_subset _ _, fun v => ?_⟩, fun e he => ?_⟩
  · rcases Finset.card_eq_one.mp ((hM₂ i).2 (φ v)) with ⟨f₀, hf₀⟩
    have hf₀_mem : f₀ ∈ (M₂ i).filter (fun f => φ v ∈ f) := by
      rw [hf₀]; exact Finset.mem_singleton_self f₀
    rw [Finset.mem_filter] at hf₀_mem
    have hf₀_edge : f₀ ∈ H₂.edgeFinset := (hM₂ i).1 hf₀_mem.1
    have hlift : ∃ e₀ ∈ H₁.edgeFinset, v ∈ e₀ ∧ e₀.map φ = f₀ := by
      induction f₀ using Sym2.ind with
      | _ z₁ z₂ =>
        have hadj2 : H₂.Adj z₁ z₂ := SimpleGraph.mem_edgeFinset.mp hf₀_edge
        rcases Sym2.mem_iff.mp hf₀_mem.2 with h1 | h2
        · have hadj1 : H₁.Adj v (φ.symm z₂) := by
            rw [← φ.map_rel_iff, φ.apply_symm_apply, h1]; exact hadj2
          refine ⟨s(v, φ.symm z₂), SimpleGraph.mem_edgeFinset.mpr hadj1,
            Sym2.mem_mk_left _ _, ?_⟩
          rw [unorderedPair_map_pair, φ.apply_symm_apply, h1]
        · have hadj1 : H₁.Adj (φ.symm z₁) v := by
            rw [← φ.map_rel_iff, φ.apply_symm_apply, h2]; exact hadj2
          refine ⟨s(φ.symm z₁, v), SimpleGraph.mem_edgeFinset.mpr hadj1,
            Sym2.mem_mk_right _ _, ?_⟩
          rw [unorderedPair_map_pair, φ.apply_symm_apply, h2]
    rcases hlift with ⟨e₀, he₀H, hve₀, hmap₀⟩
    have hfeq : (M₁ i).filter (fun e => v ∈ e) = {e₀} := by
      ext e
      simp only [M₁, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨heH, heM₂⟩, hve⟩
        have hφv : φ v ∈ e.map φ := unorderedPair_mem_map φ hve
        have hin : e.map φ ∈ (M₂ i).filter (fun f => φ v ∈ f) := Finset.mem_filter.mpr ⟨heM₂, hφv⟩
        rw [hf₀, Finset.mem_singleton] at hin
        exact Sym2.map.injective φ.injective (hin.trans hmap₀.symm)
      · rintro rfl
        exact ⟨⟨he₀H, hmap₀.symm ▸ hf₀_mem.1⟩, hve₀⟩
    rw [hfeq, Finset.card_singleton]
  · have hfeq : Finset.univ.filter (fun i : Fin 6 => e ∈ M₁ i) =
        Finset.univ.filter (fun i : Fin 6 => e.map φ ∈ M₂ i) := by
      ext i; simp [M₁, he]
    rw [hfeq]
    exact hcov₂ _ (hmap_edge e he)

private def completeFourMatchings : Fin 6 → Finset (Sym2 (Fin 4))
  | 0 => {s(0, 1), s(2, 3)}
  | 1 => {s(0, 1), s(2, 3)}
  | 2 => {s(0, 2), s(1, 3)}
  | 3 => {s(0, 2), s(1, 3)}
  | 4 => {s(0, 3), s(1, 2)}
  | _ => {s(0, 3), s(1, 2)}

/-- The complete cubic graph `K_4` (`⊤ : SimpleGraph (Fin 4)`) admits a Fulkerson cover. -/
theorem hasFulkersonCover_completeFour : HasFulkersonCover (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨completeFourMatchings, fun i => ⟨?_, ?_⟩, ?_⟩
  · intro e he
    fin_cases i <;> revert e he <;> decide
  · intro v
    fin_cases i <;> fin_cases v <;> decide
  · intro e he
    revert e he
    decide

/-- Contracted graph `G / {a, b, c}` obtained by contracting a triangle `{a, b, c}` to `none`
with external neighbors `a', b', c'`. -/
abbrev triangleContractedGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (a b c a' b' c' : V) :
    SimpleGraph (RightCutVertex ({a, b, c} : Finset V)) :=
  rightCutGraph G ({a, b, c} : Finset V)
    (fun j : Fin 3 => match j with | 0 => a' | 1 => b' | _ => c')

/-- **Triangle contraction lifting**: if `{a, b, c}` is a triangle in `G` whose external
neighbors `a', b', c'` lie outside `{a, b, c}`, are pairwise distinct, and account for all edges
between `{a, b, c}` and `V \ {a, b, c}`, then any Fulkerson cover of
`triangleContractedGraph G a b c a' b' c'` lifts to a Fulkerson cover of `G`. -/
theorem hasFulkersonCover_of_triangleContraction
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (a b c a' b' c' : V)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (htri_ab : G.Adj a b) (htri_bc : G.Adj b c) (htri_ca : G.Adj c a)
    (ha'_out : a' ∉ ({a, b, c} : Finset V))
    (hb'_out : b' ∉ ({a, b, c} : Finset V))
    (hc'_out : c' ∉ ({a, b, c} : Finset V))
    (ha'b' : a' ≠ b') (hb'c' : b' ≠ c') (hc'a' : c' ≠ a')
    (hadj_a : G.Adj a a') (hadj_b : G.Adj b b') (hadj_c : G.Adj c c')
    (hcut_only : ∀ x y : V, x ∈ ({a, b, c} : Finset V) → y ∉ ({a, b, c} : Finset V) →
      G.Adj x y → (x = a ∧ y = a') ∨ (x = b ∧ y = b') ∨ (x = c ∧ y = c'))
    (hR : HasFulkersonCover (triangleContractedGraph G a b c a' b' c')) :
    HasFulkersonCover G := by
  let A : Finset V := {a, b, c}
  let u : Fin 3 → V := fun j => match j with | 0 => a | 1 => b | _ => c
  let w : Fin 3 → V := fun j => match j with | 0 => a' | 1 => b' | _ => c'
  have hu_mem : ∀ j : Fin 3, u j ∈ A := by
    intro j; fin_cases j <;> simp [A, u]
  have hw_mem : ∀ j : Fin 3, w j ∉ A := by
    intro j; fin_cases j
    · exact ha'_out
    · exact hb'_out
    · exact hc'_out
  have hu_inj : Function.Injective u := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp [u] at h
    · rfl
    · exact False.elim (hab h)
    · exact False.elim (hca h.symm)
    · exact False.elim (hab h.symm)
    · rfl
    · exact False.elim (hbc h)
    · exact False.elim (hca h)
    · exact False.elim (hbc h.symm)
    · rfl
  have hw_inj : Function.Injective w := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂ <;> dsimp [w] at h
    · rfl
    · exact False.elim (ha'b' h)
    · exact False.elim (hc'a' h.symm)
    · exact False.elim (ha'b' h.symm)
    · rfl
    · exact False.elim (hb'c' h)
    · exact False.elim (hc'a' h)
    · exact False.elim (hb'c' h.symm)
    · rfl
  have hcut_adj : ∀ j : Fin 3, G.Adj (u j) (w j) := by
    intro j; fin_cases j
    · exact hadj_a
    · exact hadj_b
    · exact hadj_c
  have hcut_j : ∀ x y : V, x ∈ A → y ∉ A → G.Adj x y → ∃ j : Fin 3, x = u j ∧ y = w j := by
    intro x y hx hy hadj
    rcases hcut_only x y hx hy hadj with h | h | h
    · exact ⟨0, h.1, h.2⟩
    · exact ⟨1, h.1, h.2⟩
    · exact ⟨2, h.1, h.2⟩
  -- Construct the isomorphism `leftCutGraph G A u ≃g (⊤ : SimpleGraph (Fin 4))`
  let toFin : LeftCutVertex A → Fin 4 := fun z =>
    match z with
    | none => 0
    | some x => if x.1 = a then 1 else if x.1 = b then 2 else 3
  let fromFin : Fin 4 → LeftCutVertex A := fun k =>
    match k with
    | 0 => none
    | 1 => some ⟨a, by simp [A]⟩
    | 2 => some ⟨b, by simp [A]⟩
    | _ => some ⟨c, by simp [A]⟩
  have hleft_inv : Function.LeftInverse fromFin toFin := by
    intro z
    cases z with
    | none => rfl
    | some x =>
      rcases x with ⟨xv, hxv⟩
      have hmem : xv = a ∨ xv = b ∨ xv = c := by simpa [A] using hxv
      rcases hmem with rfl | rfl | rfl
      · dsimp [toFin]; rw [ite_true_local rfl]; rfl
      · dsimp [toFin]; rw [ite_false_local hab.symm, ite_true_local rfl]; rfl
      · dsimp [toFin]; rw [ite_false_local hca, ite_false_local hbc.symm]; rfl
  have hright_inv : Function.RightInverse fromFin toFin := by
    intro k
    fin_cases k
    · rfl
    · change (if a = a then (1 : Fin 4) else if a = b then 2 else 3) = 1
      rw [ite_true_local rfl]
    · change (if b = a then (1 : Fin 4) else if b = b then 2 else 3) = 2
      rw [ite_false_local hab.symm, ite_true_local rfl]
    · change (if c = a then (1 : Fin 4) else if c = b then 2 else 3) = 3
      rw [ite_false_local hca, ite_false_local hbc.symm]
  let eqv : LeftCutVertex A ≃ Fin 4 :=
    { toFun := toFin, invFun := fromFin, left_inv := hleft_inv, right_inv := hright_inv }
  have hadj_iff : ∀ z₁ z₂ : LeftCutVertex A,
      (⊤ : SimpleGraph (Fin 4)).Adj (eqv z₁) (eqv z₂) ↔ (leftCutGraph G A u).Adj z₁ z₂ := by
    intro z₁ z₂
    have hkey : ∀ k₁ k₂ : Fin 4,
        (⊤ : SimpleGraph (Fin 4)).Adj k₁ k₂ ↔
        (leftCutGraph G A u).Adj (fromFin k₁) (fromFin k₂) := by
      intro k₁ k₂
      fin_cases k₁ <;> fin_cases k₂
      · exact ⟨fun h => False.elim (h rfl), fun h => False.elim ((leftCutGraph G A u).ne_of_adj h rfl)⟩
      · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by decide⟩
      · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => by decide⟩
      · exact ⟨fun _ => ⟨2, rfl⟩, fun _ => by decide⟩
      · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by decide⟩
      · exact ⟨fun h => False.elim (h rfl), fun h => False.elim ((leftCutGraph G A u).ne_of_adj h rfl)⟩
      · exact ⟨fun _ => htri_ab, fun _ => by decide⟩
      · exact ⟨fun _ => htri_ca.symm, fun _ => by decide⟩
      · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => by decide⟩
      · exact ⟨fun _ => htri_ab.symm, fun _ => by decide⟩
      · exact ⟨fun h => False.elim (h rfl), fun h => False.elim ((leftCutGraph G A u).ne_of_adj h rfl)⟩
      · exact ⟨fun _ => htri_bc, fun _ => by decide⟩
      · exact ⟨fun _ => ⟨2, rfl⟩, fun _ => by decide⟩
      · exact ⟨fun _ => htri_ca, fun _ => by decide⟩
      · exact ⟨fun _ => htri_bc.symm, fun _ => by decide⟩
      · exact ⟨fun h => False.elim (h rfl), fun h => False.elim ((leftCutGraph G A u).ne_of_adj h rfl)⟩
    simpa [eqv, hleft_inv z₁, hleft_inv z₂] using hkey (toFin z₁) (toFin z₂)
  let isoK : leftCutGraph G A u ≃g (⊤ : SimpleGraph (Fin 4)) :=
    { toEquiv := eqv, map_rel_iff' := fun {z₁ z₂} => hadj_iff z₁ z₂ }
  have hL : HasFulkersonCover (leftCutGraph G A u) :=
    hasFulkersonCover_of_iso isoK hasFulkersonCover_completeFour
  exact hasFulkersonCover_of_independentThreeEdgeCut A u w
    hu_mem hw_mem hu_inj hw_inj hcut_adj hcut_j hL hR

end TriangleContraction

end TruthMines.BergeFulkersonConjecture
