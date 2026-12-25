module

public import TruthMines.Results.MetricTSPOneTwoGap.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Cyclic Bijections and Hamiltonian Cycles in Complete Graphs

Constructs from every bijection `σ : Fin n ≃ Fin n` (`3 ≤ n`) a Hamiltonian cycle
`tourOfEquiv hn σ` in `(⊤ : SimpleGraph (Fin n))` (`isHamiltonianCycle_tourOfEquiv`) of cost
`tourCost c (tourOfEquiv hn σ) = cycPermCost hn c σ` (`tourCost_tourOfEquiv`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset SimpleGraph

/-- Cyclic successor `k ↦ k + 1` (wrapping `n - 1 ↦ 0`) on `Fin n` (`3 ≤ n`). -/
def cycNext {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : Fin n :=
  if h : k.1 + 1 < n then ⟨k.1 + 1, h⟩ else ⟨0, by omega⟩

/-- Cyclic predecessor `k ↦ k - 1` (wrapping `0 ↦ n - 1`) on `Fin n` (`3 ≤ n`). -/
def cycPrev {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : Fin n :=
  if _ : k.1 = 0 then ⟨n - 1, by omega⟩ else ⟨k.1 - 1, by omega⟩

lemma cycNext_of_lt {n : ℕ} (hn : 3 ≤ n) (k : Fin n) (h : k.1 + 1 < n) :
    cycNext hn k = ⟨k.1 + 1, h⟩ := by
  simp [cycNext, h]

lemma cycNext_of_not_lt {n : ℕ} (hn : 3 ≤ n) (k : Fin n) (h : ¬ (k.1 + 1 < n)) :
    cycNext hn k = ⟨0, by omega⟩ := by
  simp [cycNext, h]

lemma cycPrev_of_zero {n : ℕ} (hn : 3 ≤ n) (k : Fin n) (h : k.1 = 0) :
    cycPrev hn k = ⟨n - 1, by omega⟩ := by
  simp [cycPrev, h]

lemma cycPrev_of_ne_zero {n : ℕ} (hn : 3 ≤ n) (k : Fin n) (h : k.1 ≠ 0) :
    cycPrev hn k = ⟨k.1 - 1, by omega⟩ := by
  simp [cycPrev, h]

lemma cycNext_ne_self {n : ℕ} (hn : 3 ≤ n) (k : Fin n) : cycNext hn k ≠ k := by
  by_cases h : k.1 + 1 < n
  · rw [cycNext_of_lt hn k h]
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  · rw [cycNext_of_not_lt hn k h]
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; have hk := k.2; omega

lemma cycPrev_cycNext {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    cycPrev hn (cycNext hn k) = k := by
  have hk := k.2
  by_cases h1 : k.1 + 1 < n
  · rw [cycNext_of_lt hn k h1, cycPrev_of_ne_zero hn _ (by dsimp; omega)]
    ext; dsimp
  · rw [cycNext_of_not_lt hn k h1, cycPrev_of_zero hn _ rfl]
    ext; dsimp; try omega

lemma cycNext_cycPrev {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    cycNext hn (cycPrev hn k) = k := by
  have hk := k.2
  by_cases h0 : k.1 = 0
  · rw [cycPrev_of_zero hn k h0, cycNext_of_not_lt hn _ (by dsimp; omega)]
    ext; simpa using h0.symm
  · rw [cycPrev_of_ne_zero hn k h0, cycNext_of_lt hn _ (by dsimp; omega)]
    ext; dsimp; try omega

lemma cycNext_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (cycNext hn) := by
  intro a b hab
  have h := congrArg (cycPrev hn) hab
  rwa [cycPrev_cycNext, cycPrev_cycNext] at h

lemma cycNext_ne_cycPrev {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    cycNext hn k ≠ cycPrev hn k := by
  have hk := k.2
  by_cases h1 : k.1 + 1 < n <;> by_cases h0 : k.1 = 0
  · rw [cycNext_of_lt hn k h1, cycPrev_of_zero hn k h0]
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  · rw [cycNext_of_lt hn k h1, cycPrev_of_ne_zero hn k h0]
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
  · rw [cycNext_of_not_lt hn k h1, cycPrev_of_zero hn k h0]
    omega
  · rw [cycNext_of_not_lt hn k h1, cycPrev_of_ne_zero hn k h0]
    intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega

/-- Cyclic edge-cost sum of a bijection `σ : Fin n ≃ Fin n`. -/
noncomputable def cycPermCost {n : ℕ} (hn : 3 ≤ n) (c : Sym2 (Fin n) → ℝ)
    (σ : Fin n ≃ Fin n) : ℝ :=
  ∑ k : Fin n, c s(σ k, σ (cycNext hn k))

lemma list_sum_map_finRange {n : ℕ} (g : Fin n → ℝ) :
    ((List.finRange n).map g).sum = ∑ k : Fin n, g k := by
  rw [list_map_sum_eq_finset_count g Finset.univ (List.finRange n) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc : (List.finRange n).count k = 1 :=
    List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange k)
  simp [hc]

/-- Vertex `σ ⟨i, _⟩` for `i < n` and `σ ⟨0, _⟩` for `i ≥ n`. -/
def vertAt {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) (i : ℕ) : Fin n :=
  if h : i < n then σ ⟨i, h⟩ else σ ⟨0, by omega⟩

lemma vertAt_zero {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) :
    vertAt hn σ 0 = σ ⟨0, by omega⟩ := by
  have h0 : 0 < n := by omega
  simp [vertAt, h0]

lemma vertAt_self {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) :
    vertAt hn σ n = σ ⟨0, by omega⟩ := by
  simp [vertAt]

lemma vertAt_succ_eq_cycNext {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n)
    {i : ℕ} (hi : i < n) :
    vertAt hn σ (i + 1) = σ (cycNext hn ⟨i, hi⟩) := by
  dsimp only [vertAt, cycNext]
  by_cases h1 : i + 1 < n <;> simp [h1]

lemma vertAt_ne_succ {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) {i : ℕ} (hi : i < n) :
    vertAt hn σ i ≠ vertAt hn σ (i + 1) := by
  have h0 : vertAt hn σ i = σ ⟨i, hi⟩ := by simp [vertAt, hi]
  rw [h0, vertAt_succ_eq_cycNext hn σ hi]
  intro heq
  exact cycNext_ne_self hn ⟨i, hi⟩ (σ.injective heq).symm

/-- Walk of `r` steps from `vertAt (n - r)` to `vertAt n` constructed by structural recursion. -/
def suffixWalk {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) :
    (r : ℕ) → (hr : r ≤ n) →
      (⊤ : SimpleGraph (Fin n)).Walk (vertAt hn σ (n - r)) (vertAt hn σ n)
  | 0, _ => Walk.nil.copy (by rw [Nat.sub_zero]) rfl
  | r + 1, hr =>
    have hlt : n - (r + 1) < n := by omega
    have hstep : n - (r + 1) + 1 = n - r := by omega
    have hadj : (⊤ : SimpleGraph (Fin n)).Adj
        (vertAt hn σ (n - (r + 1))) (vertAt hn σ (n - r)) := by
      rw [SimpleGraph.top_adj, ← hstep]
      exact vertAt_ne_succ hn σ hlt
    Walk.cons hadj (suffixWalk hn σ r (by omega))

lemma suffixWalk_support {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) :
    ∀ (r : ℕ) (hr : r ≤ n),
      (suffixWalk hn σ r hr).support =
        (List.range r).map (fun d => vertAt hn σ (n - r + d)) ++ [vertAt hn σ n]
  | 0, _ => by simp [suffixWalk]
  | r + 1, hr => by
    simp only [suffixWalk, Walk.support_cons, suffixWalk_support hn σ r (by omega)]
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, Nat.add_zero, List.cons_append, List.map_map]
    congr 2
    refine List.map_congr_left fun d _ => ?_
    dsimp [Function.comp]
    congr 1; omega

lemma suffixWalk_edges {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) :
    ∀ (r : ℕ) (hr : r ≤ n),
      (suffixWalk hn σ r hr).edges =
        (List.range r).map (fun d =>
          s(vertAt hn σ (n - r + d), vertAt hn σ (n - r + d + 1)))
  | 0, _ => by simp [suffixWalk]
  | r + 1, hr => by
    simp only [suffixWalk, Walk.edges_cons, suffixWalk_edges hn σ r (by omega)]
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, Nat.add_zero, List.map_map]
    have hfirst : n - (r + 1) + 1 = n - r := by omega
    rw [hfirst]
    congr 1
    refine List.map_congr_left fun d _ => ?_
    dsimp [Function.comp]
    have h1 : n - (r + 1) + (d + 1) = n - r + d := by omega
    rw [h1]

/-- Canonical closed walk `σ 0 → σ 1 → … → σ (n - 1) → σ 0` on `(⊤ : SimpleGraph (Fin n))`. -/
def tourOfEquiv {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) :
    (⊤ : SimpleGraph (Fin n)).Walk (vertAt hn σ 0) (vertAt hn σ 0) :=
  (suffixWalk hn σ n (le_refl n)).copy (by rw [Nat.sub_self]) (by rw [vertAt_self, vertAt_zero])

lemma tourOfEquiv_edges {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) :
    (tourOfEquiv hn σ).edges =
      (List.finRange n).map (fun k => s(σ k, σ (cycNext hn k))) := by
  dsimp only [tourOfEquiv]
  rw [Walk.edges_copy, suffixWalk_edges hn σ n (le_refl n)]
  simp only [Nat.sub_self, Nat.zero_add]
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  dsimp [Function.comp]
  have h1 : vertAt hn σ k.1 = σ k := by simp [vertAt, k.2]
  rw [h1, vertAt_succ_eq_cycNext hn σ k.2]

lemma tourCost_tourOfEquiv {n : ℕ} (hn : 3 ≤ n) (c : Sym2 (Fin n) → ℝ) (σ : Fin n ≃ Fin n) :
    tourCost c (tourOfEquiv hn σ) = cycPermCost hn c σ := by
  dsimp only [tourCost, cycPermCost]
  rw [tourOfEquiv_edges, List.map_map]
  exact list_sum_map_finRange (fun k => c s(σ k, σ (cycNext hn k)))

lemma tourOfEquiv_support_tail {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) :
    (tourOfEquiv hn σ).support.tail =
      (List.finRange n).map (fun k => σ (cycNext hn k)) := by
  dsimp only [tourOfEquiv]
  rw [Walk.support_copy, suffixWalk_support hn σ n (le_refl n)]
  simp only [Nat.sub_self, Nat.zero_add]
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · simp
  · simp only [List.getElem_tail, List.getElem_map, List.getElem_finRange]
    have hi_lt : i < n := by simp at hi2; exact hi2
    by_cases h1 : i + 1 < ((List.range n).map (vertAt hn σ)).length
    · rw [List.getElem_append_left h1]
      simp only [List.getElem_map, List.getElem_range]
      exact vertAt_succ_eq_cycNext hn σ hi_lt
    · have hnot : ¬ (i + 1 < n) := by simpa using h1
      rw [List.getElem_append_right (by simp; omega)]
      have hidx : i + 1 - ((List.range n).map (vertAt hn σ)).length = 0 := by simp; omega
      simp only [hidx, List.getElem_singleton]
      rw [vertAt_self]
      congr 1
      exact (cycNext_of_not_lt hn _ (by dsimp; exact hnot)).symm

lemma tourOfEquiv_edges_nodup {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) :
    (tourOfEquiv hn σ).edges.Nodup := by
  rw [tourOfEquiv_edges, List.nodup_map_iff_inj_on (List.nodup_finRange n)]
  intro a _ b _ hab
  rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hab
  rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact σ.injective h1
  · have ha : a = cycNext hn b := σ.injective h1
    have hb : cycNext hn a = b := σ.injective h2
    subst ha
    have hprev := congrArg (cycPrev hn) hb
    rw [cycPrev_cycNext] at hprev
    exact absurd hprev (cycNext_ne_cycPrev hn b)

/-- Every permutation `σ : Fin n ≃ Fin n` (`3 ≤ n`) produces a Hamiltonian cycle in
`(⊤ : SimpleGraph (Fin n))`. -/
theorem isHamiltonianCycle_tourOfEquiv {n : ℕ} (hn : 3 ≤ n) (σ : Fin n ≃ Fin n) :
    (tourOfEquiv hn σ).IsHamiltonianCycle := by
  have hne_nil : tourOfEquiv hn σ ≠ Walk.nil := by
    intro h
    have he := congrArg Walk.edges h
    rw [tourOfEquiv_edges] at he
    have hlen := congrArg List.length he
    simp at hlen
    omega
  have hnot_nil : ¬(tourOfEquiv hn σ).Nil := fun h => hne_nil (Walk.eq_nil_iff_nil.mpr h)
  have hmap_nodup : ((List.finRange n).map (fun k => σ (cycNext hn k))).Nodup :=
    List.Nodup.map (σ.injective.comp (cycNext_injective hn)) (List.nodup_finRange n)
  have htail_nodup : (tourOfEquiv hn σ).support.tail.Nodup := by
    rwa [tourOfEquiv_support_tail]
  have htrail : (tourOfEquiv hn σ).IsTrail := ⟨tourOfEquiv_edges_nodup hn σ⟩
  have hcirc : (tourOfEquiv hn σ).IsCircuit := ⟨htrail, hne_nil⟩
  have hcyc : (tourOfEquiv hn σ).IsCycle := ⟨hcirc, htail_nodup⟩
  refine ⟨hcyc, ?_⟩
  intro u
  rw [Walk.support_tail_of_not_nil _ hnot_nil, tourOfEquiv_support_tail]
  have hu_mem : u ∈ (List.finRange n).map (fun k => σ (cycNext hn k)) := by
    rw [List.mem_map]
    refine ⟨cycPrev hn (σ.symm u), List.mem_finRange _, ?_⟩
    simp [cycNext_cycPrev]
  exact List.count_eq_one_of_mem hmap_nodup hu_mem

end TruthMines.Results.MetricTSPOneTwoGap
