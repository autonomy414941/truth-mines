import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Berge–Fulkerson Conjecture: Definitions and Core Structural Implications

This module formalizes the **Berge–Fulkerson Conjecture** (Fulkerson 1971; Berge):
every finite bridgeless cubic (3-regular) graph admits six perfect matchings covering every edge
exactly twice (`HasFulkersonCover`).

We prove unconditionally in pure-kernel Lean 4:
* `even_card_of_isCubic`: every finite cubic graph has an even number of vertices.
* `hasBergeCover_of_hasFulkersonCover`: every Fulkerson cover yields a **Berge 5-perfect-matching
  cover** (`HasBergeCover`, covering every edge at least once).
* `hasFanRaspaudTriple_of_hasFulkersonCover`: every Fulkerson cover yields a **Fan–Raspaud triple**
  (`HasFanRaspaudTriple`, three perfect matchings with empty triple intersection).
* `hasFulkersonCover_of_isThreeEdgeColorable`: every 3-edge-colorable cubic graph admits a
  Fulkerson cover by doubling its three color classes.
* `edgePartition_of_hasFulkersonCover`: at every vertex of a cubic graph, the three incident edges
  partition the six matchings of a Fulkerson cover into three disjoint pairs of size 2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.BergeFulkersonConjecture

open SimpleGraph

section CoreDefinitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` is **cubic** (3-regular) if every vertex has degree 3. -/
def IsCubic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v = 3

/-- A finite simple graph `G` is **bridgeless** if deleting any single edge `e` preserves
reachability between its endpoints (equivalently, no edge is a bridge). -/
def IsBridgeless (G : SimpleGraph V) : Prop :=
  ∀ u v : V, G.Adj u v → (G \ fromEdgeSet {s(u, v)}).Reachable u v

/-- Combined predicate for a finite bridgeless cubic simple graph. -/
def IsBridgelessCubic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsCubic G ∧ IsBridgeless G

/-- A set of edges `M : Finset (Sym2 V)` is a **perfect matching** of `G` if `M ⊆ G.edgeFinset`
and every vertex `v : V` is incident to a unique edge in `M`. -/
def IsPerfectMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ v : V, (M.filter (fun e => v ∈ e)).card = 1

/-- **Fulkerson's 6-perfect-matching double cover**: six perfect matchings `M : Fin 6 → Finset (Sym2 V)`
such that every edge of `G` lies in **exactly two** of them. -/
def HasFulkersonCover (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ M : Fin 6 → Finset (Sym2 V),
    (∀ i : Fin 6, IsPerfectMatching G (M i)) ∧
    ∀ e ∈ G.edgeFinset, (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card = 2

/-- **Berge's 5-perfect-matching covering**: five perfect matchings covering every edge of `G`
at least once. -/
def HasBergeCover (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ M : Fin 5 → Finset (Sym2 V),
    (∀ i : Fin 5, IsPerfectMatching G (M i)) ∧
    ∀ e ∈ G.edgeFinset, 1 ≤ (Finset.univ.filter (fun i : Fin 5 => e ∈ M i)).card

/-- **Fan–Raspaud triple**: three perfect matchings `M₀, M₁, M₂` whose triple intersection is empty. -/
def HasFanRaspaudTriple (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ M₀ M₁ M₂ : Finset (Sym2 V),
    IsPerfectMatching G M₀ ∧ IsPerfectMatching G M₁ ∧ IsPerfectMatching G M₂ ∧
    M₀ ∩ M₁ ∩ M₂ = ∅

/-- Proper 3-edge-coloring (Tait coloring) of `G`: a map `c : Sym2 V → Fin 3` assigning distinct
colors to any two distinct edges of `G` sharing a vertex. -/
def IsThreeEdgeColorable (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ c : Sym2 V → Fin 3,
    ∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeFinset → e₂ ∈ G.edgeFinset →
      e₁ ≠ e₂ → (∃ v : V, v ∈ e₁ ∧ v ∈ e₂) → c e₁ ≠ c e₂

end CoreDefinitions

section BasicParityAndImplications

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Handshake parity: every finite cubic graph has an even number of vertices. -/
theorem even_card_of_isCubic {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsCubic G) : Even (Fintype.card V) := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have h3 : ∑ _v : V, (3 : ℕ) = 2 * G.edgeFinset.card := by
    calc
      ∑ _v : V, (3 : ℕ) = ∑ v : V, G.degree v := by
        refine Finset.sum_congr rfl fun v _ => (hG v).symm
      _ = 2 * G.edgeFinset.card := hsum
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
  have heven : Even (Fintype.card V * 3) := ⟨G.edgeFinset.card, by omega⟩
  rcases Nat.even_mul.mp heven with hV | h3even
  · exact hV
  · exfalso
    obtain ⟨k, hk⟩ := h3even
    omega

/-- **Fulkerson implies Berge**: dropping any single matching (e.g. index `5`) from a Fulkerson
6-perfect-matching double cover leaves 5 perfect matchings covering every edge at least once. -/
theorem hasBergeCover_of_hasFulkersonCover {G : SimpleGraph V} [DecidableRel G.Adj]
    (hF : HasFulkersonCover G) : HasBergeCover G := by
  rcases hF with ⟨M, hM, hcov⟩
  refine ⟨fun i : Fin 5 => M i.castSucc, fun i => hM i.castSucc, ?_⟩
  intro e he
  have h2 := hcov e he
  have hsub : (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)) ⊆
      insert (5 : Fin 6)
        ((Finset.univ.filter (fun i : Fin 5 => e ∈ M i.castSucc)).image Fin.castSucc) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    fin_cases i
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩)
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩)
    · exact Finset.mem_insert_self _ _
  have hle := Finset.card_le_card hsub
  have himg : ((Finset.univ.filter (fun i : Fin 5 => e ∈ M i.castSucc)).image Fin.castSucc).card =
      (Finset.univ.filter (fun i : Fin 5 => e ∈ M i.castSucc)).card :=
    Finset.card_image_of_injective _ (Fin.castSucc_injective 5)
  have hle2 : (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card ≤
      1 + (Finset.univ.filter (fun i : Fin 5 => e ∈ M i.castSucc)).card := by
    calc
      (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card ≤
          (insert (5 : Fin 6) ((Finset.univ.filter (fun i : Fin 5 => e ∈ M i.castSucc)).image Fin.castSucc)).card := hle
      _ ≤ ((Finset.univ.filter (fun i : Fin 5 => e ∈ M i.castSucc)).image Fin.castSucc).card + 1 :=
          Finset.card_insert_le _ _
      _ = 1 + (Finset.univ.filter (fun i : Fin 5 => e ∈ M i.castSucc)).card := by rw [himg]; omega
  have hle3 : 2 ≤ 1 + (Finset.univ.filter (fun i : Fin 5 => e ∈ M i.castSucc)).card :=
    h2 ▸ hle2
  exact Nat.succ_le_of_lt (by
    have : 0 < (Finset.univ.filter (fun i : Fin 5 => e ∈ M i.castSucc)).card := by omega
    exact this)

/-- **Fulkerson implies Fan–Raspaud**: any three distinct matchings in a Fulkerson cover have
empty triple intersection, because every edge belongs to only two of the six matchings. -/
theorem hasFanRaspaudTriple_of_hasFulkersonCover {G : SimpleGraph V} [DecidableRel G.Adj]
    (hF : HasFulkersonCover G) : HasFanRaspaudTriple G := by
  rcases hF with ⟨M, hM, hcov⟩
  refine ⟨M 0, M 1, M 2, hM 0, hM 1, hM 2, ?_⟩
  ext e
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨h0, h1⟩ h2
  have he : e ∈ G.edgeFinset := (hM 0).1 h0
  have hcard : 3 ≤ (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card := by
    have hsub : ({0, 1, 2} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun i : Fin 6 => e ∈ M i) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hi with rfl | rfl | rfl <;> assumption
    have h3 : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
    calc
      3 = ({0, 1, 2} : Finset (Fin 6)).card := h3.symm
      _ ≤ (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card := Finset.card_le_card hsub
  have h2eq := hcov e he
  omega

/-- In a cubic graph, any 3-edge-coloring partitions the edges into three perfect matchings, and
doubling each color class gives a Fulkerson cover. -/
theorem hasFulkersonCover_of_isThreeEdgeColorable {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsCubic G) (hcol : IsThreeEdgeColorable G) : HasFulkersonCover G := by
  rcases hcol with ⟨c, hc⟩
  let C : Fin 3 → Finset (Sym2 V) := fun k => G.edgeFinset.filter (fun e => c e = k)
  have hC_pm : ∀ k : Fin 3, IsPerfectMatching G (C k) := by
    intro k
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro v
    -- At vertex v, there are 3 incident edges in G.edgeFinset, all getting distinct colors in Fin 3.
    let inc := G.edgeFinset.filter (fun e => v ∈ e)
    have hinc_card : inc.card = 3 := by
      have hbij : inc.card = G.degree v := by
        rw [← G.card_incidenceFinset_eq_degree]
        congr 1
        ext e
        simp only [inc, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_edgeFinset,
          Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
      rw [hbij, hG v]
    have hinj : Set.InjOn c (inc : Set (Sym2 V)) := by
      intro e₁ he₁ e₂ he₂ hce
      by_contra hne
      rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      exact hc he₁.1 he₂.1 hne ⟨v, he₁.2, he₂.2⟩ hce
    have himg : (inc.image c).card = 3 := by
      rw [Finset.card_image_of_injOn hinj, hinc_card]
    have himg_eq : inc.image c = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [himg, Fintype.card_fin]
    have hk_mem : k ∈ inc.image c := by rw [himg_eq]; exact Finset.mem_univ k
    rcases Finset.mem_image.mp hk_mem with ⟨e₀, he₀_inc, hk_eq⟩
    have hfilter_eq : (C k).filter (fun e => v ∈ e) = {e₀} := by
      ext e
      simp only [C, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨heG, hce⟩, hev⟩
        have he_inc : e ∈ inc := Finset.mem_filter.mpr ⟨heG, hev⟩
        exact hinj he_inc he₀_inc (hce.trans hk_eq.symm)
      · rintro rfl
        rw [Finset.mem_filter] at he₀_inc
        exact ⟨⟨he₀_inc.1, hk_eq⟩, he₀_inc.2⟩
    rw [hfilter_eq, Finset.card_singleton]
  let M : Fin 6 → Finset (Sym2 V) := fun i => C ⟨i.val / 2, by omega⟩
  refine ⟨M, fun i => hC_pm _, ?_⟩
  intro e he
  have hfilt : Finset.univ.filter (fun i : Fin 6 => e ∈ M i) =
      {⟨2 * (c e).val, by omega⟩, ⟨2 * (c e).val + 1, by omega⟩} := by
    ext i
    simp only [M, C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, he, Fin.ext_iff]
    constructor
    · intro hce
      have hdiv : i.val / 2 = (c e).val := by rw [← hce]
      omega
    · intro hi
      rcases hi with hi | hi <;> { rw [hi]; omega }
  rw [hfilt, Finset.card_pair]
  intro h
  have hv := congrArg Fin.val h
  dsimp at hv
  omega

/-- At every vertex `v` of a cubic graph with a Fulkerson cover `M`, each matching `M i` contains a
unique edge incident to `v`, and each of the three incident edges belongs to exactly two matchings. -/
theorem edgePartition_of_hasFulkersonCover {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Fin 6 → Finset (Sym2 V)}
    (hM : ∀ i : Fin 6, IsPerfectMatching G (M i))
    (hcov : ∀ e ∈ G.edgeFinset, (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card = 2)
    (v : V) :
    (∀ i : Fin 6, ∃! e ∈ G.edgeFinset, v ∈ e ∧ e ∈ M i) ∧
    (∀ e ∈ G.edgeFinset, v ∈ e → (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card = 2) := by
  refine ⟨fun i => ?_, fun e he _ => hcov e he⟩
  have hcard : ((M i).filter (fun e => v ∈ e)).card = 1 := (hM i).2 v
  rcases Finset.card_eq_one.mp hcard with ⟨e, he⟩
  have he_mem : e ∈ (M i).filter (fun e => v ∈ e) := by rw [he]; exact Finset.mem_singleton_self e
  rw [Finset.mem_filter] at he_mem
  refine ⟨e, ⟨(hM i).1 he_mem.1, he_mem.2, he_mem.1⟩, ?_⟩
  rintro e' ⟨_, he'v, he'M⟩
  have he'_mem : e' ∈ (M i).filter (fun e => v ∈ e) := Finset.mem_filter.mpr ⟨he'M, he'v⟩
  rw [he, Finset.mem_singleton] at he'_mem
  exact he'_mem

end BasicParityAndImplications

end TruthMines.BergeFulkersonConjecture
