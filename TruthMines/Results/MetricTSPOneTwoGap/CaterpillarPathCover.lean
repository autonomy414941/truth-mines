module

public import TruthMines.Results.MetricTSPOneTwoGap.OneTwoTourShortcutting

/-!
# Cost-`1` Path Covers and Caterpillar Pure-Cycle Pairing for `(1,2)`-TSP

Introduces vertex-disjoint cost-`1` path covers (`IsCostOnePath`, `PathCover`) on subsets of
`Fin N`, proves global tour concatenation (`tourCost c w ≤ N + pc.paths.length`), pure-cycle
rotation to start or end at any matched vertex, and the caterpillar pairing scan (`catScan`)
that pairs consecutive pure cycles anchored along a base cost-`1` path into single cost-`1` paths,
lowering the path-cover merge slope in `L` from `3` (Papadimitriou–Yannakakis / QSWvZ) to `3 / 2`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset SimpleGraph

/-- A nonempty duplicate-free vertex list whose consecutive edges all have cost `1`. -/
def IsCostOnePath {N : ℕ} (c : Sym2 (Fin N) → ℝ) (P : List (Fin N)) : Prop :=
  P ≠ [] ∧ P.Nodup ∧ ∀ e ∈ openChainEdges P, c e = 1

lemma IsCostOnePath.chainCost_eq {N : ℕ} {c : Sym2 (Fin N) → ℝ} :
    ∀ {P : List (Fin N)}, IsCostOnePath c P → chainCost c P = (P.length : ℝ) - 1
  | [], h => absurd rfl h.1
  | [_], _ => by simp [chainCost]
  | a :: b :: tl, ⟨_, hnd, hedge⟩ => by
    have hab : c s(a, b) = 1 := hedge s(a, b) (by simp [openChainEdges])
    have htl : IsCostOnePath c (b :: tl) :=
      ⟨List.cons_ne_nil b tl, (List.nodup_cons.mp hnd).2,
        fun e he => hedge e (by simp [openChainEdges, he])⟩
    rw [chainCost, hab, htl.chainCost_eq]
    simp only [List.length_cons]
    push_cast
    ring

lemma openChainEdges_append_cons {N : ℕ} :
    ∀ (P₁ : List (Fin N)) (h₁ : P₁ ≠ []) (a : Fin N) (rest : List (Fin N)),
      openChainEdges (P₁ ++ a :: rest) =
        openChainEdges P₁ ++ s(P₁.getLast h₁, a) :: openChainEdges (a :: rest)
  | [], h₁, _, _ => absurd rfl h₁
  | [x], _, a, rest => by simp [openChainEdges]
  | x :: y :: tl, _, a, rest => by
    have hne : y :: tl ≠ [] := List.cons_ne_nil y tl
    have ih := openChainEdges_append_cons (y :: tl) hne a rest
    simp only [List.cons_append] at ih ⊢
    rw [openChainEdges, openChainEdges, ih, List.getLast_cons hne]
    rfl

lemma IsCostOnePath.append {N : ℕ} {c : Sym2 (Fin N) → ℝ} {P₁ P₂ : List (Fin N)}
    (h₁ : IsCostOnePath c P₁) (h₂ : IsCostOnePath c P₂)
    (hdisj : Disjoint P₁.toFinset P₂.toFinset)
    (hbridge : c s(P₁.getLast h₁.1, P₂.head h₂.1) = 1) :
    IsCostOnePath c (P₁ ++ P₂) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil h₁.1 P₂, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h₁.2.1, h₂.2.1, fun x hx₁ y hy₂ hxy => ?_⟩
    subst hxy
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hx₁) (List.mem_toFinset.mpr hy₂)
  · cases P₂ with
    | nil => exact absurd rfl h₂.1
    | cons a rest =>
      rw [openChainEdges_append_cons P₁ h₁.1 a rest]
      intro e he
      simp only [List.mem_append, List.mem_cons] at he
      rcases he with he₁ | rfl | he₂
      · exact h₁.2.2 e he₁
      · simpa using hbridge
      · exact h₂.2.2 e he₂

lemma IsCostOnePath.reverse {N : ℕ} {c : Sym2 (Fin N) → ℝ} :
    ∀ {P : List (Fin N)}, IsCostOnePath c P → IsCostOnePath c P.reverse
  | [], h => absurd rfl h.1
  | [x], _ => ⟨List.cons_ne_nil x [], List.nodup_singleton x, by simp [openChainEdges]⟩
  | a :: b :: tl, ⟨_, hnd, hedge⟩ => by
    have htl : IsCostOnePath c (b :: tl) :=
      ⟨List.cons_ne_nil b tl, (List.nodup_cons.mp hnd).2,
        fun e he => hedge e (by simp [openChainEdges, he])⟩
    have hrev := htl.reverse
    have ha_not : a ∉ (b :: tl).reverse := by
      rw [List.mem_reverse]
      exact (List.nodup_cons.mp hnd).1
    have hdisj : Disjoint (b :: tl).reverse.toFinset ([a] : List (Fin N)).toFinset := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_singleton] at hx₂
      subst hx₂
      exact ha_not (List.mem_toFinset.mp hx₁)
    have hlast : (b :: tl).reverse.getLast hrev.1 = b := by
      simp
    have hab : c s(a, b) = 1 := hedge s(a, b) (by simp [openChainEdges])
    have hba : c s((b :: tl).reverse.getLast hrev.1, ([a] : List (Fin N)).head (List.cons_ne_nil a [])) = 1 := by
      rw [hlast]
      change c s(b, a) = 1
      rwa [Sym2.eq_swap]
    have happ := hrev.append ⟨List.cons_ne_nil a [], List.nodup_singleton a, by simp [openChainEdges]⟩
      hdisj hba
    simpa [List.reverse_cons] using happ

/-- A pure cost-`1` simple cycle on at least `3` vertices. -/
structure PureCycle {N : ℕ} (c : Sym2 (Fin N) → ℝ) where
  verts : List (Fin N)
  len_ge_three : 3 ≤ verts.length
  nodup : verts.Nodup
  edges_one : ∀ e ∈ openChainEdges verts, c e = 1
  close_one :
    c s(verts.getLast (by intro h; simp [h] at len_ge_three),
        verts.head (by intro h; simp [h] at len_ge_three)) = 1

lemma PureCycle.ne_nil {N : ℕ} {c : Sym2 (Fin N) → ℝ} (C : PureCycle c) : C.verts ≠ [] := by
  intro h; have := C.len_ge_three; simp [h] at this

lemma isCostOnePath_prefix_of_append {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    {L₁ L₂ : List (Fin N)} (h : IsCostOnePath c (L₁ ++ L₂)) (h₁ : L₁ ≠ []) :
    IsCostOnePath c L₁ := by
  refine ⟨h₁, (List.nodup_append.mp h.2.1).1, ?_⟩
  cases L₂ with
  | nil =>
    rw [List.append_nil] at h
    exact h.2.2
  | cons a rest =>
    intro e he
    apply h.2.2 e
    rw [openChainEdges_append_cons L₁ h₁ a rest]
    exact List.mem_append_left _ he

lemma isCostOnePath_suffix_of_append {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    {L₁ L₂ : List (Fin N)} (h : IsCostOnePath c (L₁ ++ L₂)) (h₂ : L₂ ≠ []) :
    IsCostOnePath c L₂ := by
  refine ⟨h₂, (List.nodup_append.mp h.2.1).2.1, ?_⟩
  cases L₁ with
  | nil =>
    rw [List.nil_append] at h
    exact h.2.2
  | cons a tl =>
    cases L₂ with
    | nil => exact absurd rfl h₂
    | cons b rest =>
      intro e he
      apply h.2.2 e
      rw [openChainEdges_append_cons (a :: tl) (List.cons_ne_nil a tl) b rest]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ he)

/-- Rotating a pure cost-`1` cycle `C` to start at any chosen vertex `w ∈ C.verts` gives a
spanning `IsCostOnePath` of `C.verts.toFinset` with head `w`. -/
lemma PureCycle.exists_rot_head {N : ℕ} {c : Sym2 (Fin N) → ℝ} (C : PureCycle c)
    {w : Fin N} (hw : w ∈ C.verts) :
    ∃ P : List (Fin N),
      IsCostOnePath c P ∧
      P.toFinset = C.verts.toFinset ∧
      P.length = C.verts.length ∧
      ∃ hP : P ≠ [], P.head hP = w := by
  have hBase : IsCostOnePath c C.verts := ⟨C.ne_nil, C.nodup, C.edges_one⟩
  obtain ⟨L₁, L₂, hEq⟩ := List.append_of_mem hw
  cases L₁ with
  | nil =>
    simp only [List.nil_append] at hEq
    refine ⟨C.verts, hBase, rfl, rfl, C.ne_nil, ?_⟩
    simp [hEq]
  | cons a tl =>
    have hL₁_ne : a :: tl ≠ [] := List.cons_ne_nil a tl
    have hL₂_ne : w :: L₂ ≠ [] := List.cons_ne_nil w L₂
    have hBase' : IsCostOnePath c ((a :: tl) ++ (w :: L₂)) := hEq ▸ hBase
    have hP₁ : IsCostOnePath c (a :: tl) := isCostOnePath_prefix_of_append hBase' hL₁_ne
    have hP₂ : IsCostOnePath c (w :: L₂) := isCostOnePath_suffix_of_append hBase' hL₂_ne
    have hnd := List.nodup_append.mp hBase'.2.1
    have hdisj : Disjoint (w :: L₂).toFinset (a :: tl).toFinset := by
      rw [Finset.disjoint_left]
      intro x hx₂ hx₁
      exact hnd.2.2 x (List.mem_toFinset.mp hx₁) x (List.mem_toFinset.mp hx₂) rfl
    have hbridge : c s((w :: L₂).getLast hP₂.1, (a :: tl).head hP₁.1) = 1 := by
      have hcl := C.close_one
      have hlast : C.verts.getLast C.ne_nil = (w :: L₂).getLast hP₂.1 := by
        have h1 : ((a :: tl) ++ (w :: L₂)).getLast (by intro h; simp at h) =
            (w :: L₂).getLast hP₂.1 :=
          getLast_append_right (a :: tl) (w :: L₂) hP₂.1
        simp [hEq] at h1 ⊢
      have hhead : C.verts.head C.ne_nil = (a :: tl).head hP₁.1 := by
        have h1 : ((a :: tl) ++ (w :: L₂)).head (by intro h; simp at h) =
            (a :: tl).head hP₁.1 :=
          head_append_left (a :: tl) (w :: L₂) hP₁.1
        simp [hEq] at h1 ⊢
      rwa [hlast, hhead] at hcl
    let P := (w :: L₂) ++ (a :: tl)
    have hP : IsCostOnePath c P := hP₂.append hP₁ hdisj hbridge
    refine ⟨P, hP, ?_, ?_, hP.1, ?_⟩
    · ext x
      simp [P, hEq]
      tauto
    · simp [P, hEq]
      omega
    · exact head_append_left (w :: L₂) (a :: tl) hL₂_ne
/-- Vertex-disjoint cost-`1` path cover of `S ⊆ Fin N`. -/
def pathListUnion {N : ℕ} : List (List (Fin N)) → Finset (Fin N)
  | [] => ∅
  | P :: rest => P.toFinset ∪ pathListUnion rest

structure PathCover {N : ℕ} (c : Sym2 (Fin N) → ℝ) (S : Finset (Fin N)) where
  paths : List (List (Fin N))
  all_costOne : ∀ P ∈ paths, IsCostOnePath c P
  pairwise_disj : paths.Pairwise (fun P₁ P₂ => Disjoint P₁.toFinset P₂.toFinset)
  union_eq : pathListUnion paths = S

def PathCover.castSet {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S₁ S₂ : Finset (Fin N)}
    (h : S₁ = S₂) (pc : PathCover c S₁) : PathCover c S₂ :=
  ⟨pc.paths, pc.all_costOne, pc.pairwise_disj, pc.union_eq.trans h⟩

def PathCover.empty {N : ℕ} (c : Sym2 (Fin N) → ℝ) : PathCover c ∅ :=
  ⟨[], by simp, List.Pairwise.nil, rfl⟩

def PathCover.single {N : ℕ} {c : Sym2 (Fin N) → ℝ} {P : List (Fin N)}
    (hP : IsCostOnePath c P) : PathCover c P.toFinset :=
  ⟨[P], by simp [hP], List.pairwise_singleton _ _, by simp [pathListUnion]⟩

lemma pathListUnion_append {N : ℕ} :
    ∀ (A B : List (List (Fin N))),
      pathListUnion (A ++ B) = pathListUnion A ∪ pathListUnion B
  | [], _ => by simp [pathListUnion]
  | P :: tl, B => by
    simp [pathListUnion, pathListUnion_append tl B, Finset.union_assoc]

lemma mem_pathListUnion_iff {N : ℕ} (u : Fin N) :
    ∀ (ps : List (List (Fin N))),
      u ∈ pathListUnion ps ↔ ∃ P ∈ ps, u ∈ P.toFinset
  | [] => by simp [pathListUnion]
  | P :: tl => by
    simp [pathListUnion, mem_pathListUnion_iff u tl]

def PathCover.disjointUnion {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S₁ S₂ : Finset (Fin N)}
    (hDisj : Disjoint S₁ S₂) (pc₁ : PathCover c S₁) (pc₂ : PathCover c S₂) :
    PathCover c (S₁ ∪ S₂) where
  paths := pc₁.paths ++ pc₂.paths
  all_costOne := by
    intro P hP
    rcases List.mem_append.mp hP with h₁ | h₂
    · exact pc₁.all_costOne P h₁
    · exact pc₂.all_costOne P h₂
  pairwise_disj := by
    rw [List.pairwise_append]
    refine ⟨pc₁.pairwise_disj, pc₂.pairwise_disj, fun P₁ h₁ P₂ h₂ => ?_⟩
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    have hS₁ : u ∈ S₁ := pc₁.union_eq ▸ (mem_pathListUnion_iff u pc₁.paths).mpr ⟨P₁, h₁, hu₁⟩
    have hS₂ : u ∈ S₂ := pc₂.union_eq ▸ (mem_pathListUnion_iff u pc₂.paths).mpr ⟨P₂, h₂, hu₂⟩
    exact Finset.disjoint_left.mp hDisj hS₁ hS₂
  union_eq := by rw [pathListUnion_append, pc₁.union_eq, pc₂.union_eq]

lemma flatten_nodup_and_toFinset {N : ℕ} :
    ∀ (ps : List (List (Fin N))),
      (∀ P ∈ ps, P.Nodup) →
      ps.Pairwise (fun P₁ P₂ => Disjoint P₁.toFinset P₂.toFinset) →
      ps.flatten.Nodup ∧ ps.flatten.toFinset = pathListUnion ps ∧
        ps.flatten.length = (ps.map List.length).sum
  | [], _, _ => by simp [pathListUnion]
  | P :: tl, hnd, hpw => by
    have hPnd : P.Nodup := hnd P List.mem_cons_self
    have htl_nd : ∀ Q ∈ tl, Q.Nodup := fun Q hQ => hnd Q (List.mem_cons_of_mem P hQ)
    have hpw_cons := List.pairwise_cons.mp hpw
    obtain ⟨ih_nd, ih_fs, ih_len⟩ := flatten_nodup_and_toFinset tl htl_nd hpw_cons.2
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.flatten_cons]
      rw [List.nodup_append]
      refine ⟨hPnd, ih_nd, fun u huP v hutl huv => ?_⟩
      subst huv
      have hu_fs : u ∈ pathListUnion tl := ih_fs ▸ List.mem_toFinset.mpr hutl
      rcases (mem_pathListUnion_iff u tl).mp hu_fs with ⟨Q, hQ, huQ⟩
      exact Finset.disjoint_left.mp (hpw_cons.1 Q hQ) (List.mem_toFinset.mpr huP) huQ
    · ext u
      simp [List.flatten_cons, ih_fs, pathListUnion]
    · simp [List.flatten_cons, ih_len]

lemma chainCost_flatten_le {N : ℕ} {c : Sym2 (Fin N) → ℝ} (hc : IsOneTwoMetric c) :
    ∀ (ps : List (List (Fin N))),
      ps ≠ [] →
      (∀ P ∈ ps, IsCostOnePath c P) →
      chainCost c ps.flatten ≤ ((ps.map List.length).sum : ℝ) + (ps.length : ℝ) - 2
  | [], hne, _ => absurd rfl hne
  | [P], _, hcost => by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_singleton, Nat.cast_one]
    have hP := (hcost P List.mem_cons_self).chainCost_eq
    linarith
  | P :: Q :: rest, _, hcost => by
    have hP : IsCostOnePath c P := hcost P List.mem_cons_self
    have hQ : IsCostOnePath c Q := hcost Q (List.mem_cons_of_mem P List.mem_cons_self)
    have htl_ne : Q :: rest ≠ [] := List.cons_ne_nil Q rest
    have htl_cost : ∀ R ∈ Q :: rest, IsCostOnePath c R :=
      fun R hR => hcost R (List.mem_cons_of_mem P hR)
    have ih := chainCost_flatten_le hc (Q :: rest) htl_ne htl_cost
    have hflat_tl : (Q :: rest).flatten ≠ [] := by
      simp only [List.flatten_cons]
      exact List.append_ne_nil_of_left_ne_nil hQ.1 _
    cases hft : (Q :: rest).flatten with
    | nil => exact absurd hft hflat_tl
    | cons a aft =>
      have hjump : c s(P.getLast hP.1, a) ≤ 2 := hc.edge_le_two _ _
      have hstep :
          chainCost c (P :: Q :: rest).flatten =
            chainCost c P + c s(P.getLast hP.1, a) + chainCost c (Q :: rest).flatten := by
        change chainCost c (P ++ (Q :: rest).flatten) = _
        rw [hft, chainCost_append_cons c P hP.1 a aft]
      rw [hstep, hP.chainCost_eq]
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
      linarith

/-- **Global Path-Cover Tour Theorem**:
Every cost-`1` path cover `pc : PathCover c Finset.univ` on `Fin N` (`3 ≤ N`, `IsOneTwoMetric c`)
concatenates into a Hamiltonian cycle `w` of cost at most `N + pc.paths.length`. -/
theorem PathCover.exists_hamiltonianCycle_le {N : ℕ} (hN : 3 ≤ N)
    {c : Sym2 (Fin N) → ℝ} (hc : IsOneTwoMetric c)
    (pc : PathCover c Finset.univ) :
    ∃ (v : Fin N) (w : (⊤ : SimpleGraph (Fin N)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ (N : ℝ) + (pc.paths.length : ℝ) := by
  have hps_ne : pc.paths ≠ [] := by
    intro hnil
    have hu : (⟨0, by omega⟩ : Fin N) ∈ pathListUnion pc.paths := by
      rw [pc.union_eq]; exact mem_univ _
    simp [hnil, pathListUnion] at hu
  obtain ⟨hnd, hfs, hlen_sum⟩ :=
    flatten_nodup_and_toFinset pc.paths (fun P hP => (pc.all_costOne P hP).2.1) pc.pairwise_disj
  have hlen_N : pc.paths.flatten.length = N := by
    have hc1 : pc.paths.flatten.toFinset.card = pc.paths.flatten.length :=
      List.toFinset_card_of_nodup hnd
    rw [hfs, pc.union_eq, Finset.card_univ, Fintype.card_fin] at hc1
    exact hc1.symm
  obtain ⟨v, w, hw, hcost⟩ := exists_hamiltonianCycle_of_nodup_list hN pc.paths.flatten hnd hlen_N
  refine ⟨v, w, hw, ?_⟩
  rw [hcost c]
  have hchain := chainCost_flatten_le hc pc.paths hps_ne pc.all_costOne
  rw [← hlen_sum, hlen_N] at hchain
  have hclose : c s(pc.paths.flatten.getLast (by intro h; simp [h] at hlen_N; omega),
      pc.paths.flatten.head (by intro h; simp [h] at hlen_N; omega)) ≤ 2 := hc.edge_le_two _ _
  linarith
/-- Vertex set of a spine vertex together with its optional attached pure-cycle path. -/
def catItemSet {N : ℕ} (it : Fin N × Option (List (Fin N))) : Finset (Fin N) :=
  match it.2 with
  | none => {it.1}
  | some D => insert it.1 D.toFinset

def catItemsUnion {N : ℕ} : List (Fin N × Option (List (Fin N))) → Finset (Fin N)
  | [] => ∅
  | it :: tl => catItemSet it ∪ catItemsUnion tl

/-- Well-formedness of an attached pure-cycle item `(v, optD)` under cost `c`. -/
def ValidCatItem {N : ℕ} (c : Sym2 (Fin N) → ℝ) (it : Fin N × Option (List (Fin N))) : Prop :=
  match it.2 with
  | none => True
  | some D => IsCostOnePath c D ∧ it.1 ∉ D ∧ ∃ hD : D ≠ [], c s(it.1, D.head hD) = 1

/-- Greedy linear caterpillar pairing scan along an annotated spine path. -/
def catScan {N : ℕ} :
    List (Fin N × Option (List (Fin N))) → Option (List (Fin N)) → List (List (Fin N))
  | [], none => []
  | [], some cur => [cur]
  | (v, none) :: tl, none => catScan tl (some [v])
  | (v, some D) :: tl, none => catScan tl (some (D.reverse ++ [v]))
  | (v, none) :: tl, some cur => catScan tl (some (cur ++ [v]))
  | (v, some D) :: tl, some cur => (cur ++ (v :: D)) :: catScan tl none

/-- Number of matched spine items (`it.2.isSome = true`). -/
def catMatchedCount {N : ℕ} : List (Fin N × Option (List (Fin N))) → ℕ
  | [] => 0
  | (_, none) :: tl => catMatchedCount tl
  | (_, some _) :: tl => 1 + catMatchedCount tl

lemma catScan_length_le_matched_add_one {N : ℕ} :
    ∀ (items : List (Fin N × Option (List (Fin N)))) (acc : Option (List (Fin N))),
      (catScan items acc).length ≤ catMatchedCount items + 1
  | [], none => by simp [catScan, catMatchedCount]
  | [], some _ => by simp [catScan, catMatchedCount]
  | (v, none) :: tl, none => by
    simpa [catScan, catMatchedCount] using catScan_length_le_matched_add_one tl (some [v])
  | (v, some D) :: tl, none => by
    have ih := catScan_length_le_matched_add_one tl (some (D.reverse ++ [v]))
    simp only [catScan, catMatchedCount]; omega
  | (v, none) :: tl, some cur => by
    simpa [catScan, catMatchedCount] using catScan_length_le_matched_add_one tl (some (cur ++ [v]))
  | (_, some _) :: tl, some _ => by
    have ih := catScan_length_le_matched_add_one tl none
    simp only [catScan, catMatchedCount, List.length_cons]; omega

/-- **Fundamental Caterpillar Slope-`3/2` Theorem**:
Simultaneous inductive bound on `(catScan items acc).length` proving slope `3 / 2` in `L`. -/
theorem catScan_length_bounds {N : ℕ} :
    ∀ (items : List (Fin N × Option (List (Fin N)))),
      (∀ cur : List (Fin N),
        9 * (catScan items (some cur)).length ≤
          6 * catMatchedCount items + 9 + 3 * (items.length / 2)) ∧
      (9 * (catScan items none).length ≤
        6 * catMatchedCount items +
          if items = [] then 0 else 6 + 3 * ((items.length + 1) / 2))
  | [] => by simp [catScan, catMatchedCount]
  | (v, optD) :: tl => by
    obtain ⟨ih_some, ih_none⟩ := catScan_length_bounds tl
    constructor
    · intro cur
      cases optD with
      | none =>
        have h1 := ih_some (cur ++ [v])
        simp only [catScan, catMatchedCount, List.length_cons]
        omega
      | some D =>
        simp only [catScan, catMatchedCount, List.length_cons]
        by_cases htl : tl = []
        · subst htl
          simp [catScan, catMatchedCount]
        · simp only [htl, ↓reduceIte] at ih_none
          omega
    · cases optD with
      | none =>
        have h1 := ih_some [v]
        simp only [catScan, catMatchedCount, List.length_cons, List.cons_ne_nil, ↓reduceIte]
        omega
      | some D =>
        have h1 := ih_some (D.reverse ++ [v])
        simp only [catScan, catMatchedCount, List.length_cons, List.cons_ne_nil, ↓reduceIte]
        omega

/-- If the first spine vertex is matched (`(v, some D) :: tl`), `catScan` saves an extra `3` units:
`9 * p ≤ 6 * t + 3 + 3 * ((L - 1) / 2)`, immediately yielding `9 * p ≤ 2 * (L + 3 * t)` for all
`L ≥ 3` (the universal `11/9` bound on pure-cycle stars!). -/
lemma catScan_head_matched_bound {N : ℕ} (v : Fin N) (D : List (Fin N))
    (tl : List (Fin N × Option (List (Fin N)))) :
    9 * (catScan ((v, some D) :: tl) none).length ≤
      6 * catMatchedCount ((v, some D) :: tl) + 3 + 3 * (tl.length / 2) := by
  have h1 := (catScan_length_bounds tl).1 (D.reverse ++ [v])
  simp only [catScan, catMatchedCount]
  omega

private lemma isCostOnePath_cons_single {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    {v : Fin N} {D : List (Fin N)} (hD : IsCostOnePath c D) (hv : v ∉ D)
    (hbr : c s(v, D.head hD.1) = 1) :
    IsCostOnePath c (v :: D) := by
  have hv1 : IsCostOnePath c [v] :=
    ⟨List.cons_ne_nil v [], List.nodup_singleton v, by simp [openChainEdges]⟩
  have hdisj : Disjoint ([v] : List (Fin N)).toFinset D.toFinset := by
    simp [hv]
  simpa using hv1.append hD hdisj (by simpa using hbr)

private lemma isCostOnePath_rev_snoc {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    {v : Fin N} {D : List (Fin N)} (hD : IsCostOnePath c D) (hv : v ∉ D)
    (hbr : c s(v, D.head hD.1) = 1) :
    IsCostOnePath c (D.reverse ++ [v]) := by
  have hrev := hD.reverse
  have hv1 : IsCostOnePath c [v] :=
    ⟨List.cons_ne_nil v [], List.nodup_singleton v, by simp [openChainEdges]⟩
  have hdisj : Disjoint D.reverse.toFinset ([v] : List (Fin N)).toFinset := by
    simp [hv]
  have hlast : D.reverse.getLast hrev.1 = D.head hD.1 := by simp
  refine hrev.append hv1 hdisj ?_
  rw [hlast]
  change c s(D.head hD.1, v) = 1
  rwa [Sym2.eq_swap]

private lemma disjoint_catItemSet_catItemsUnion {N : ℕ}
    (it : Fin N × Option (List (Fin N))) :
    ∀ (tl : List (Fin N × Option (List (Fin N)))),
      (∀ x ∈ tl, Disjoint (catItemSet it) (catItemSet x)) →
      Disjoint (catItemSet it) (catItemsUnion tl)
  | [], _ => by simp [catItemsUnion]
  | b :: btl, hall => by
    simp only [catItemsUnion, Finset.disjoint_union_right]
    exact ⟨hall b List.mem_cons_self,
      disjoint_catItemSet_catItemsUnion it btl (fun x hx => hall x (List.mem_cons_of_mem b hx))⟩

/-- Soundness of `catScan`: produces a valid `PathCover` of `(cur?) ∪ catItemsUnion items`. -/
theorem catScan_toPathCover {N : ℕ} {c : Sym2 (Fin N) → ℝ} :
    ∀ (items : List (Fin N × Option (List (Fin N))))
      (_hValid : ∀ it ∈ items, ValidCatItem c it)
      (_hPw : items.Pairwise (fun a b => Disjoint (catItemSet a) (catItemSet b))),
      ((items ≠ [] → IsCostOnePath c (items.map Prod.fst)) →
        ∃ pc : PathCover c (catItemsUnion items), pc.paths = catScan items none) ∧
      (∀ (cur : List (Fin N)) (hCur : IsCostOnePath c cur),
        Disjoint cur.toFinset (catItemsUnion items) →
        (∀ hne : items ≠ [],
          IsCostOnePath c (items.map Prod.fst) ∧
          c s(cur.getLast hCur.1, (items.head hne).1) = 1) →
        ∃ pc : PathCover c (cur.toFinset ∪ catItemsUnion items),
          pc.paths = catScan items (some cur))
  | [], _, _ => by
    refine ⟨fun _ => ⟨PathCover.empty c, rfl⟩, fun cur hCur _ _ => ?_⟩
    refine ⟨⟨[cur], by simp [hCur], List.pairwise_singleton _ _, ?_⟩, rfl⟩
    simp [pathListUnion, catItemsUnion]
  | (v, optD) :: tl, hValid, hPw => by
    have hv_val : ValidCatItem c (v, optD) := hValid _ List.mem_cons_self
    have htl_val : ∀ it ∈ tl, ValidCatItem c it :=
      fun it hit => hValid it (List.mem_cons_of_mem _ hit)
    have hpw_cons := List.pairwise_cons.mp hPw
    have hdisj_it_tl : Disjoint (catItemSet (v, optD)) (catItemsUnion tl) :=
      disjoint_catItemSet_catItemsUnion (v, optD) tl hpw_cons.1
    obtain ⟨ih_none, ih_some⟩ := catScan_toPathCover tl htl_val hpw_cons.2
    have hspine_step :
        IsCostOnePath c (v :: tl.map Prod.fst) →
          ∀ htl : tl ≠ [],
            IsCostOnePath c (tl.map Prod.fst) ∧ c s(v, (tl.head htl).1) = 1 := by
      intro hsp htl
      cases tl with
      | nil => exact absurd rfl htl
      | cons w wtl =>
        refine ⟨⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hsp.2.1).2,
            fun e he => hsp.2.2 e (by
              simp only [List.map_cons, openChainEdges] at he ⊢
              exact List.mem_cons_of_mem _ he)⟩,
          hsp.2.2 s(v, w.1) (by simp [openChainEdges])⟩
    constructor
    · intro hsp_fn
      have hsp : IsCostOnePath c (v :: tl.map Prod.fst) :=
        hsp_fn (List.cons_ne_nil _ _)
      cases optD with
      | none =>
        have hCur : IsCostOnePath c [v] :=
          ⟨List.cons_ne_nil v [], List.nodup_singleton v, by simp [openChainEdges]⟩
        have hCurFs : ([v] : List (Fin N)).toFinset = catItemSet (v, none) := by simp [catItemSet]
        obtain ⟨pc, hpc⟩ := ih_some [v] hCur (hCurFs.symm ▸ hdisj_it_tl) (fun htl => by
          simpa using hspine_step hsp htl)
        have hEqSet : ([v] : List (Fin N)).toFinset ∪ catItemsUnion tl =
            catItemsUnion ((v, none) :: tl) := by
          rw [hCurFs]; rfl
        exact ⟨pc.castSet hEqSet, hpc⟩
      | some D =>
        rcases hv_val with ⟨hD, hvD, _, hbr⟩
        have hCur : IsCostOnePath c (D.reverse ++ [v]) := isCostOnePath_rev_snoc hD hvD hbr
        have hCurFs : (D.reverse ++ [v]).toFinset = catItemSet (v, some D) := by
          ext x; simp [catItemSet]
        have hlast : (D.reverse ++ [v]).getLast hCur.1 = v :=
          getLast_append_right D.reverse [v] (List.cons_ne_nil v [])
        obtain ⟨pc, hpc⟩ := ih_some (D.reverse ++ [v]) hCur (hCurFs.symm ▸ hdisj_it_tl) (fun htl => by
          rw [hlast]; exact hspine_step hsp htl)
        have hEqSet : (D.reverse ++ [v]).toFinset ∪ catItemsUnion tl =
            catItemsUnion ((v, some D) :: tl) := by
          rw [hCurFs]; rfl
        exact ⟨pc.castSet hEqSet, hpc⟩
    · intro cur hCur hDisjCur hLink
      obtain ⟨hsp, hcur_v⟩ := hLink (List.cons_ne_nil _ _)
      have hDisjCurIt : Disjoint cur.toFinset (catItemSet (v, optD)) :=
        Finset.disjoint_of_subset_right Finset.subset_union_left hDisjCur
      have hDisjCurTl : Disjoint cur.toFinset (catItemsUnion tl) :=
        Finset.disjoint_of_subset_right Finset.subset_union_right hDisjCur
      cases optD with
      | none =>
        have hv1 : IsCostOnePath c [v] :=
          ⟨List.cons_ne_nil v [], List.nodup_singleton v, by simp [openChainEdges]⟩
        have hCur' : IsCostOnePath c (cur ++ [v]) :=
          hCur.append hv1 (by simpa [catItemSet] using hDisjCurIt) (by simpa using hcur_v)
        have hlast : (cur ++ [v]).getLast hCur'.1 = v :=
          getLast_append_right cur [v] (List.cons_ne_nil v [])
        have hDisj' : Disjoint (cur ++ [v]).toFinset (catItemsUnion tl) := by
          have hfs : (cur ++ [v]).toFinset = cur.toFinset ∪ catItemSet (v, none) := by
            ext x; simp [catItemSet]
          rw [hfs, Finset.disjoint_union_left]
          exact ⟨hDisjCurTl, hdisj_it_tl⟩
        obtain ⟨pc, hpc⟩ := ih_some (cur ++ [v]) hCur' hDisj' (fun htl => by
          rw [hlast]; exact hspine_step hsp htl)
        have hEqSet : (cur ++ [v]).toFinset ∪ catItemsUnion tl =
            cur.toFinset ∪ catItemsUnion ((v, none) :: tl) := by
          ext x; simp [catItemsUnion, catItemSet]
        exact ⟨pc.castSet hEqSet, hpc⟩
      | some D =>
        rcases hv_val with ⟨hD, hvD, _, hbr⟩
        have hvD_path : IsCostOnePath c (v :: D) := isCostOnePath_cons_single hD hvD hbr
        have hvD_fs : (v :: D).toFinset = catItemSet (v, some D) := by
          ext x; simp [catItemSet]
        have hP₀ : IsCostOnePath c (cur ++ (v :: D)) :=
          hCur.append hvD_path (hvD_fs.symm ▸ hDisjCurIt) (by simpa using hcur_v)
        obtain ⟨pcTl, hpcTl⟩ := ih_none (fun htl => (hspine_step hsp htl).1)
        have hP₀_fs : (cur ++ (v :: D)).toFinset = cur.toFinset ∪ catItemSet (v, some D) := by
          ext x; simp [catItemSet]
        have hDisjP₀ : Disjoint (cur ++ (v :: D)).toFinset (catItemsUnion tl) := by
          rw [hP₀_fs, Finset.disjoint_union_left]
          exact ⟨hDisjCurTl, hdisj_it_tl⟩
        let pcComb := (PathCover.single hP₀).disjointUnion hDisjP₀ pcTl
        have hEqSet : (cur ++ (v :: D)).toFinset ∪ catItemsUnion tl =
            cur.toFinset ∪ catItemsUnion ((v, some D) :: tl) := by
          rw [hP₀_fs]; ext x; simp [catItemsUnion]
        refine ⟨pcComb.castSet hEqSet, ?_⟩
        change [cur ++ (v :: D)] ++ pcTl.paths = (cur ++ (v :: D)) :: catScan tl none
        simp [hpcTl]

/-- **Length-`2` Pure-Cycle Path `11/9` Cover Lemma**:
Any three pairwise-disjoint pure cost-`1` cycles `C₁ → C₂ → C₀` (with `c(w₁, v₂) = 1` for
`w₁ ∈ C₁, v₂ ∈ C₂` and `c(w₂, v₀) = 1` for `w₂ ∈ C₂, v₀ ∈ C₀`) admit a cost-`1` `PathCover` of
`C₁ ∪ C₂ ∪ C₀` using at most `2` paths (`9 * p ≤ 18 ≤ 2 * |S|`). -/
lemma exists_pathCover_pureCycle_path2 {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    (C₁ C₂ C₀ : PureCycle c)
    (h12 : Disjoint C₁.verts.toFinset C₂.verts.toFinset)
    (h10 : Disjoint C₁.verts.toFinset C₀.verts.toFinset)
    (h20 : Disjoint C₂.verts.toFinset C₀.verts.toFinset)
    {w₁ v₂ w₂ v₀ : Fin N}
    (hw₁ : w₁ ∈ C₁.verts) (hv₂ : v₂ ∈ C₂.verts)
    (hw₂ : w₂ ∈ C₂.verts) (hv₀ : v₀ ∈ C₀.verts)
    (he₁ : c s(w₁, v₂) = 1) (he₂ : c s(w₂, v₀) = 1) :
    ∃ pc : PathCover c (C₁.verts.toFinset ∪ C₂.verts.toFinset ∪ C₀.verts.toFinset),
      pc.paths.length ≤ 2 := by
  obtain ⟨P₁, hP₁, hfs₁, _, _, hhd₁⟩ := C₁.exists_rot_head hw₁
  obtain ⟨P₂, hP₂, hfs₂, _, _, hhd₂⟩ := C₂.exists_rot_head hv₂
  obtain ⟨P₀, hP₀, hfs₀, _, _, hhd₀⟩ := C₀.exists_rot_head hv₀
  have hw₂_P₂ : w₂ ∈ P₂ := List.mem_toFinset.mp (hfs₂ ▸ List.mem_toFinset.mpr hw₂)
  obtain ⟨La, Qb, hP₂_eq⟩ := List.append_of_mem hw₂_P₂
  let Qa : List (Fin N) := La ++ [w₂]
  have hQa_ne : Qa ≠ [] := List.append_ne_nil_of_right_ne_nil La (List.cons_ne_nil w₂ [])
  have hP₂_split : P₂ = Qa ++ Qb := by simp [Qa, hP₂_eq]
  have hQa : IsCostOnePath c Qa := isCostOnePath_prefix_of_append (hP₂_split ▸ hP₂) hQa_ne
  have hQa_hd : Qa.head hQa_ne = v₂ := by
    have h1 : (Qa ++ Qb).head (by intro h; simp [hQa_ne] at h) = Qa.head hQa_ne :=
      head_append_left Qa Qb hQa_ne
    rw [← h1]
    simpa [hP₂_split] using hhd₂
  have hQa_lt : Qa.getLast hQa_ne = w₂ :=
    getLast_append_right La [w₂] (List.cons_ne_nil w₂ [])
  have hQa_sub : Qa.toFinset ⊆ C₂.verts.toFinset := by
    rw [← hfs₂, hP₂_split]
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_append_left Qb (List.mem_toFinset.mp hx))
  have hP₁rev := hP₁.reverse
  have hP₁rev_lt : P₁.reverse.getLast hP₁rev.1 = w₁ := by
    simp [hhd₁]
  have hP₁rev_fs : P₁.reverse.toFinset = C₁.verts.toFinset := by simp [hfs₁]
  have h1Qa : IsCostOnePath c (P₁.reverse ++ Qa) :=
    hP₁rev.append hQa
      (Finset.disjoint_of_subset_right hQa_sub (hP₁rev_fs ▸ h12))
      (by rw [hP₁rev_lt, hQa_hd]; exact he₁)
  have h1Qa_lt : (P₁.reverse ++ Qa).getLast h1Qa.1 = w₂ := by
    rw [getLast_append_right P₁.reverse Qa hQa_ne, hQa_lt]
  have h1Qa_fs : (P₁.reverse ++ Qa).toFinset = C₁.verts.toFinset ∪ Qa.toFinset := by
    rw [List.toFinset_append, hP₁rev_fs]
  have hMain : IsCostOnePath c ((P₁.reverse ++ Qa) ++ P₀) :=
    h1Qa.append hP₀
      (by
        rw [h1Qa_fs, hfs₀, Finset.disjoint_union_left]
        exact ⟨h10, Finset.disjoint_of_subset_left hQa_sub h20⟩)
      (by rw [h1Qa_lt, hhd₀]; exact he₂)
  cases Qb with
  | nil =>
    rw [List.append_nil] at hP₂_split
    have hMain_fs :
        ((P₁.reverse ++ Qa) ++ P₀).toFinset =
          C₁.verts.toFinset ∪ C₂.verts.toFinset ∪ C₀.verts.toFinset := by
      rw [List.toFinset_append, h1Qa_fs, ← hP₂_split, hfs₂, hfs₀]
    exact ⟨(PathCover.single hMain).castSet hMain_fs, by simp [PathCover.castSet, PathCover.single]⟩
  | cons b btl =>
    have hQb_ne : b :: btl ≠ [] := List.cons_ne_nil b btl
    have hQb : IsCostOnePath c (b :: btl) :=
      isCostOnePath_suffix_of_append (hP₂_split ▸ hP₂) hQb_ne
    have hnd₂ := List.nodup_append.mp (hP₂_split ▸ hP₂.2.1)
    have hDisjQaQb : Disjoint Qa.toFinset (b :: btl).toFinset := by
      rw [Finset.disjoint_left]
      intro x hxa hxb
      exact hnd₂.2.2 x (List.mem_toFinset.mp hxa) x (List.mem_toFinset.mp hxb) rfl
    have hQb_sub : (b :: btl).toFinset ⊆ C₂.verts.toFinset := by
      rw [← hfs₂, hP₂_split]
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_append_right Qa (List.mem_toFinset.mp hx))
    have hMain_fs1 :
        ((P₁.reverse ++ Qa) ++ P₀).toFinset =
          C₁.verts.toFinset ∪ Qa.toFinset ∪ C₀.verts.toFinset := by
      rw [List.toFinset_append, h1Qa_fs, hfs₀]
    have hDisjMainQb : Disjoint ((P₁.reverse ++ Qa) ++ P₀).toFinset (b :: btl).toFinset := by
      rw [hMain_fs1, Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨Finset.disjoint_of_subset_right hQb_sub h12, hDisjQaQb⟩,
        Finset.disjoint_of_subset_right hQb_sub h20.symm⟩
    let pc2 := (PathCover.single hMain).disjointUnion hDisjMainQb (PathCover.single hQb)
    have hUnionEq :
        ((P₁.reverse ++ Qa) ++ P₀).toFinset ∪ (b :: btl).toFinset =
          C₁.verts.toFinset ∪ C₂.verts.toFinset ∪ C₀.verts.toFinset := by
      have hP₂_fs : Qa.toFinset ∪ (b :: btl).toFinset = C₂.verts.toFinset := by
        rw [← hfs₂, hP₂_split]
        ext x; simp
      rw [hMain_fs1]
      ext x
      have hmem : x ∈ Qa.toFinset ∨ x ∈ (b :: btl).toFinset ↔ x ∈ C₂.verts.toFinset := by
        rw [← Finset.mem_union, hP₂_fs]
      simp only [Finset.mem_union, ← hmem]
      tauto
    exact ⟨pc2.castSet hUnionEq, by simp [PathCover.castSet, pc2, PathCover.disjointUnion, PathCover.single]⟩

/-!
## Endpoint Potential `pathWStar` and Orientable `catScan` Excess Bounds
-/

/-- Potential contribution of the front endpoint of `P` relative to anchor vertex set `A_pts` and
active endpoint set `U`. -/
noncomputable def endPsi {N : ℕ} (A_pts U : Finset (Fin N)) (P : List (Fin N)) : ℤ :=
  open Classical in
  match P with
  | [] => 0
  | [u] => if u ∈ U then 0 else if u ∈ A_pts then -3 else 3
  | u :: n1 :: rest =>
    if u ∈ U then 0
    else if u ∈ A_pts then -3
    else if n1 ∈ A_pts then 3
    else match rest with
      | n2 :: _ :: _ => if n2 ∉ A_pts then -1 else 0
      | _ => 0

/-- Two-ended potential weight `W*_U(P)` for a cost-`1` spine path `P` (`2 ≤ P.length`). -/
noncomputable def pathWStar {N : ℕ} (A_pts U : Finset (Fin N)) (P : List (Fin N)) : ℤ :=
  open Classical in
  if h : 2 ≤ P.length then
    let uL := P.head (by intro h0; simp [h0] at h)
    let uR := P.getLast (by intro h0; simp [h0] at h)
    if uL ∉ U ∧ uR ∉ U ∧ (uL ∈ A_pts ∨ uR ∈ A_pts) then -6
    else if P.length = 2 ∧ uL ∉ U ∧ uR ∉ U ∧ uL ∉ A_pts ∧ uR ∉ A_pts then 3
    else endPsi A_pts U P + endPsi A_pts U P.reverse
  else 0

lemma pathWStar_reverse {N : ℕ} (A_pts U : Finset (Fin N)) (P : List (Fin N)) :
    pathWStar A_pts U P.reverse = pathWStar A_pts U P := by
  classical
  dsimp [pathWStar]
  by_cases h2 : 2 ≤ P.length
  · have h2r : 2 ≤ P.reverse.length := by simpa using h2
    have hne : P ≠ [] := by intro h0; simp [h0] at h2
    have hner : P.reverse ≠ [] := by intro h0; simp [h0] at h2r
    have hhd : P.reverse.head hner = P.getLast hne := List.head_reverse hner
    have hlt : P.reverse.getLast hner = P.head hne := List.getLast_reverse hner
    simp only [h2, ↓reduceDIte, hhd, hlt, List.length_reverse, List.reverse_reverse]
    have hc1 : (P.getLast hne ∉ U ∧ P.head hne ∉ U ∧ (P.getLast hne ∈ A_pts ∨ P.head hne ∈ A_pts)) ↔
        (P.head hne ∉ U ∧ P.getLast hne ∉ U ∧ (P.head hne ∈ A_pts ∨ P.getLast hne ∈ A_pts)) := by
      tauto
    have hc2 : (P.length = 2 ∧ P.getLast hne ∉ U ∧ P.head hne ∉ U ∧
          P.getLast hne ∉ A_pts ∧ P.head hne ∉ A_pts) ↔
        (P.length = 2 ∧ P.head hne ∉ U ∧ P.getLast hne ∉ U ∧
          P.head hne ∉ A_pts ∧ P.getLast hne ∉ A_pts) := by
      tauto
    simp only [hc1, hc2]
    split_ifs <;> omega
  · simp [h2]

lemma endPsi_of_head_mem_U {N : ℕ} (A_pts U : Finset (Fin N)) {P : List (Fin N)}
    (hP : P ≠ []) (hu : P.head hP ∈ U) :
    endPsi A_pts U P = 0 := by
  rcases P with _ | ⟨u, _ | ⟨n1, rest⟩⟩
  · exact absurd rfl hP
  · change u ∈ U at hu; dsimp [endPsi]; simp [hu]
  · change u ∈ U at hu; dsimp [endPsi]; simp [hu]

lemma endPsi_le_three {N : ℕ} (A_pts U : Finset (Fin N)) (P : List (Fin N)) :
    endPsi A_pts U P ≤ 3 := by
  rcases P with _ | ⟨u, _ | ⟨n1, rest⟩⟩
  · simp [endPsi]
  · dsimp [endPsi]; split_ifs <;> omega
  · dsimp [endPsi]
    split_ifs <;> (try omega)
    rcases rest with _ | ⟨n2, _ | ⟨n3, tl⟩⟩ <;> dsimp only
    · omega
    · omega
    · split_ifs <;> omega

lemma neg_three_le_endPsi {N : ℕ} (A_pts U : Finset (Fin N)) (P : List (Fin N)) :
    -3 ≤ endPsi A_pts U P := by
  rcases P with _ | ⟨u, _ | ⟨n1, rest⟩⟩
  · simp [endPsi]
  · dsimp [endPsi]; split_ifs <;> omega
  · dsimp [endPsi]
    split_ifs <;> (try omega)
    rcases rest with _ | ⟨n2, _ | ⟨n3, tl⟩⟩ <;> dsimp only
    · omega
    · omega
    · split_ifs <;> omega

lemma endPsi_nonA_nonA_bounds {N : ℕ} (A_pts U : Finset (Fin N))
    (u n1 : Fin N) (rest : List (Fin N)) (huA : u ∉ A_pts) (hn1A : n1 ∉ A_pts) :
    -1 ≤ endPsi A_pts U (u :: n1 :: rest) ∧ endPsi A_pts U (u :: n1 :: rest) ≤ 0 := by
  dsimp [endPsi]
  by_cases huU : u ∈ U
  · simp [huU]
  · simp only [huU, ↓reduceIte, huA, hn1A]
    rcases rest with _ | ⟨n2, _ | ⟨n3, tl⟩⟩ <;> dsimp only
    · omega
    · omega
    · split_ifs <;> omega

lemma pathWStar_eq_neg_six {N : ℕ} (A_pts U : Finset (Fin N)) {P : List (Fin N)}
    (h2 : 2 ≤ P.length) (hP : P ≠ [])
    (hL : P.head hP ∉ U) (hR : P.getLast hP ∉ U)
    (hA : P.head hP ∈ A_pts ∨ P.getLast hP ∈ A_pts) :
    pathWStar A_pts U P = -6 := by
  classical
  unfold pathWStar
  simp only [h2, ↓reduceDIte]
  simp [hL, hR, hA]

lemma pathWStar_len_two_frozen_nonA {N : ℕ} (A_pts U : Finset (Fin N)) {u v : Fin N}
    (huU : u ∉ U) (hvU : v ∉ U) (huA : u ∉ A_pts) (hvA : v ∉ A_pts) :
    pathWStar A_pts U [u, v] = 3 := by
  classical
  have h2 : 2 ≤ ([u, v] : List (Fin N)).length := by simp
  unfold pathWStar
  simp only [h2, ↓reduceDIte]
  simp [huU, hvU, huA, hvA]

lemma pathWStar_eq_add_endPsi {N : ℕ} (A_pts U : Finset (Fin N)) {P : List (Fin N)}
    (h2 : 2 ≤ P.length) (hP : P ≠ [])
    (hNotA : ¬(P.head hP ∉ U ∧ P.getLast hP ∉ U ∧ (P.head hP ∈ A_pts ∨ P.getLast hP ∈ A_pts)))
    (hNot2 : ¬(P.length = 2 ∧ P.head hP ∉ U ∧ P.getLast hP ∉ U ∧
      P.head hP ∉ A_pts ∧ P.getLast hP ∉ A_pts)) :
    pathWStar A_pts U P = endPsi A_pts U P + endPsi A_pts U P.reverse := by
  classical
  unfold pathWStar
  simp only [h2, ↓reduceDIte, hNotA, ↓reduceIte, hNot2]

lemma pathWStar_of_head_mem_U {N : ℕ} (A_pts U : Finset (Fin N)) {P : List (Fin N)}
    (h2 : 2 ≤ P.length) (hP : P ≠ []) (hu : P.head hP ∈ U) :
    pathWStar A_pts U P = endPsi A_pts U P.reverse := by
  rw [pathWStar_eq_add_endPsi A_pts U h2 hP (fun h => h.1 hu) (fun h => h.2.1 hu),
    endPsi_of_head_mem_U A_pts U hP hu, zero_add]

lemma pathWStar_of_both_mem_U {N : ℕ} (A_pts U : Finset (Fin N)) {P : List (Fin N)}
    (h2 : 2 ≤ P.length) (hP : P ≠ []) (hu : P.head hP ∈ U) (hv : P.getLast hP ∈ U) :
    pathWStar A_pts U P = 0 := by
  rw [pathWStar_of_head_mem_U A_pts U h2 hP hu]
  have hPr : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP
  have hhr : P.reverse.head hPr ∈ U := by rwa [List.head_reverse hPr]
  exact endPsi_of_head_mem_U A_pts U hPr hhr

lemma two_mul_catScan_length_le {N : ℕ} :
    ∀ (items : List (Fin N × Option (List (Fin N)))),
      (∀ cur : List (Fin N), 2 * (catScan items (some cur)).length ≤ items.length + 2) ∧
      (items ≠ [] → 2 * (catScan items none).length ≤ items.length + 1)
  | [] => ⟨fun _ => by simp [catScan], fun h => absurd rfl h⟩
  | (v, optD) :: tl => by
    obtain ⟨ih_some, ih_none⟩ := two_mul_catScan_length_le tl
    constructor
    · intro cur
      cases optD with
      | none =>
        have h1 := ih_some (cur ++ [v])
        simp only [catScan, List.length_cons] at h1 ⊢; omega
      | some D =>
        cases tl with
        | nil => simp [catScan]
        | cons hd tl' =>
          have h1 := ih_none (List.cons_ne_nil hd tl')
          simp only [catScan, List.length_cons] at h1 ⊢; omega
    · intro _
      cases optD with
      | none =>
        have h1 := ih_some [v]
        simp only [catScan, List.length_cons] at h1 ⊢; omega
      | some D =>
        have h1 := ih_some (D.reverse ++ [v])
        simp only [catScan, List.length_cons] at h1 ⊢; omega

lemma two_mul_catScan_le_of_end_none_none {N : ℕ} (a b : Fin N) :
    ∀ (mid : List (Fin N × Option (List (Fin N)))),
      (∀ cur : List (Fin N),
        2 * (catScan (mid ++ [(a, none), (b, none)]) (some cur)).length ≤ mid.length + 3) ∧
      (2 * (catScan (mid ++ [(a, none), (b, none)]) none).length ≤ mid.length + 2)
  | [] => ⟨fun _ => by simp [catScan], by simp [catScan]⟩
  | (v, optD) :: tl => by
    obtain ⟨ih_some, ih_none⟩ := two_mul_catScan_le_of_end_none_none a b tl
    constructor
    · intro cur
      cases optD with
      | none =>
        have h1 := ih_some (cur ++ [v])
        simp only [List.cons_append, catScan, List.length_cons] at h1 ⊢; omega
      | some D =>
        simp only [List.cons_append, catScan, List.length_cons]
        omega
    · cases optD with
      | none =>
        have h1 := ih_some [v]
        simp only [List.cons_append, catScan, List.length_cons] at h1 ⊢; omega
      | some D =>
        have h1 := ih_some (D.reverse ++ [v])
        simp only [List.cons_append, catScan, List.length_cons] at h1 ⊢; omega

private lemma split_last_two {α : Type*} :
    ∀ (L : List α), 2 ≤ L.length → ∃ (mid : List α) (a b : α), L = mid ++ [a, b]
  | [], h => by simp at h
  | [_], h => by simp at h
  | [a, b], _ => ⟨[], a, b, rfl⟩
  | x :: y :: z :: tl, _ => by
    obtain ⟨mid, a, b, hEq⟩ := split_last_two (y :: z :: tl) (by simp)
    exact ⟨x :: mid, a, b, by simp [hEq]⟩

private lemma reverse_starts_two_of_ends_two {N : ℕ}
    {Q : List (Fin N)} {r₀ r₁ : Fin N} {rtl : List (Fin N)}
    (hrev : Q.reverse = r₀ :: r₁ :: rtl) :
    ∃ pre : List (Fin N), Q = pre ++ [r₁, r₀] := by
  have hQ : Q = (r₀ :: r₁ :: rtl).reverse := by
    rw [← hrev, List.reverse_reverse]
  refine ⟨rtl.reverse, ?_⟩
  simpa [List.reverse_cons, List.append_assoc] using hQ

/-- **Orientable Forward `catScan` Potential Bound**:
Whenever `Q = items.map Prod.fst` has `2 ≤ Q.length`, `it.2 = none ↔ it.1 ∉ A_pts` for every
`it ∈ items`, and `Q` is oriented so that `endPsi A_pts ∅ Q ≤ endPsi A_pts ∅ Q.reverse`,
`catScan items none` satisfies
`18 * |(catScan items none)| ≤ 3 * |Q| + 12 * catMatchedCount items + 9 + pathWStar A_pts ∅ Q`. -/
theorem catScan_eighteen_mul_le_of_oriented {N : ℕ} (A_pts : Finset (Fin N))
    (items : List (Fin N × Option (List (Fin N))))
    (h2 : 2 ≤ (items.map Prod.fst).length)
    (hNoneIff : ∀ it ∈ items, it.2 = none ↔ it.1 ∉ A_pts)
    (hOrient : endPsi A_pts ∅ (items.map Prod.fst) ≤ endPsi A_pts ∅ (items.map Prod.fst).reverse) :
    18 * ((catScan items none).length : ℤ) ≤
      3 * ((items.map Prod.fst).length : ℤ) + 12 * (catMatchedCount items : ℤ) +
        9 + pathWStar A_pts ∅ (items.map Prod.fst) := by
  classical
  have hItemsNe : items ≠ [] := by intro h; simp [h] at h2
  have hGen2p : 2 * (catScan items none).length ≤ (items.map Prod.fst).length + 1 := by
    simpa only [List.length_map] using (two_mul_catScan_length_le items).2 hItemsNe
  have hGenPs : (catScan items none).length ≤ catMatchedCount items + 1 :=
    catScan_length_le_matched_add_one items none
  rcases items with _ | ⟨⟨u₀, o₀⟩, _ | ⟨⟨n₁, o₁⟩, tl⟩⟩
  · simp at h2
  · simp at h2
  · have hu₀_iff : o₀ = none ↔ u₀ ∉ A_pts := hNoneIff (u₀, o₀) List.mem_cons_self
    have hn₁_iff : o₁ = none ↔ n₁ ∉ A_pts :=
      hNoneIff (n₁, o₁) (List.mem_cons_of_mem _ List.mem_cons_self)
    by_cases hu₀A : u₀ ∈ A_pts
    · -- Case 1: u₀ ∈ A_pts => o₀ = some D₀, p ≤ s, pathWStar = -6!
      rcases o₀ with _ | D₀
      · exfalso; exact (hu₀_iff.mp rfl) hu₀A
      · let Q := List.map Prod.fst ((u₀, some D₀) :: (n₁, o₁) :: tl)
        have hQ2 : 2 ≤ Q.length := by simp [Q]
        have hQne : Q ≠ [] := List.cons_ne_nil _ _
        have hps : (catScan ((u₀, some D₀) :: (n₁, o₁) :: tl) none).length ≤
            catMatchedCount ((u₀, some D₀) :: (n₁, o₁) :: tl) := by
          have h1 := catScan_length_le_matched_add_one ((n₁, o₁) :: tl) (some (D₀.reverse ++ [u₀]))
          simp only [catScan, catMatchedCount] at h1 ⊢; omega
        have hW : pathWStar A_pts ∅ Q = -6 :=
          pathWStar_eq_neg_six A_pts ∅ hQ2 hQne (Finset.notMem_empty _) (Finset.notMem_empty _)
            (Or.inl hu₀A)
        have h2pQ : 2 * (catScan ((u₀, some D₀) :: (n₁, o₁) :: tl) none).length ≤ Q.length + 1 :=
          hGen2p
        change 18 * ((catScan ((u₀, some D₀) :: (n₁, o₁) :: tl) none).length : ℤ) ≤
          3 * (Q.length : ℤ) + 12 * (catMatchedCount ((u₀, some D₀) :: (n₁, o₁) :: tl) : ℤ) +
            9 + pathWStar A_pts ∅ Q
        rw [hW]
        omega
    · -- u₀ ∉ A_pts, so o₀ = none!
      have ho₀ : o₀ = none := hu₀_iff.mpr hu₀A
      subst ho₀
      -- Also last vertex of Q := u₀ :: n₁ :: tl.map Prod.fst is outside A_pts!
      have huRA : (u₀ :: n₁ :: tl.map Prod.fst).getLast (List.cons_ne_nil _ _) ∉ A_pts := by
        intro huR_in
        have hEndQ_ge : -1 ≤ endPsi A_pts ∅ (u₀ :: n₁ :: tl.map Prod.fst) := by
          by_cases hn1 : n₁ ∈ A_pts
          · simp [endPsi, hu₀A, hn1]
          · exact (endPsi_nonA_nonA_bounds A_pts ∅ u₀ n₁ (tl.map Prod.fst) hu₀A hn1).1
        have hRev_eq : endPsi A_pts ∅ (u₀ :: n₁ :: tl.map Prod.fst).reverse = -3 := by
          have h2r : 2 ≤ (u₀ :: n₁ :: tl.map Prod.fst).reverse.length := by simp
          rcases hQr : (u₀ :: n₁ :: tl.map Prod.fst).reverse with _ | ⟨r₀, _ | ⟨r₁, rtl⟩⟩
          · simp [hQr] at h2r
          · simp [hQr] at h2r
          · have hr₀_eq : r₀ = (u₀ :: n₁ :: tl.map Prod.fst).getLast (List.cons_ne_nil _ _) := by
              have := List.head_reverse (by intro h; simp [h] at h2r : (u₀ :: n₁ :: tl.map Prod.fst).reverse ≠ [])
              simpa [hQr] using this
            have hr₀_in : r₀ ∈ A_pts := hr₀_eq ▸ huR_in
            dsimp [endPsi]
            simp [hr₀_in]
        have hOr : endPsi A_pts ∅ (u₀ :: n₁ :: tl.map Prod.fst) ≤
            endPsi A_pts ∅ (u₀ :: n₁ :: tl.map Prod.fst).reverse := hOrient
        omega
      by_cases hn₁A : n₁ ∈ A_pts
      · -- Case 2: u₀ ∉ A_pts, n₁ ∈ A_pts => endPsi Q = 3, endPsi Q.reverse = 3, pathWStar = 6!
        let Q := List.map Prod.fst ((u₀, none) :: (n₁, o₁) :: tl)
        have hQ_eq : Q = u₀ :: n₁ :: tl.map Prod.fst := rfl
        have hQ2 : 2 ≤ Q.length := by simp [Q]
        have hQne : Q ≠ [] := List.cons_ne_nil _ _
        have hEndQ : endPsi A_pts ∅ Q = 3 := by simp [hQ_eq, endPsi, hu₀A, hn₁A]
        have hLenNe2 : Q.length ≠ 2 := by
          intro hL2
          cases htl : tl with
          | nil =>
            have hlast : (u₀ :: n₁ :: ([] : List (Fin N))).getLast (List.cons_ne_nil _ _) = n₁ := rfl
            rw [htl, List.map_nil] at huRA
            exact huRA (hlast ▸ hn₁A)
          | cons x xtl =>
            simp [hQ_eq, htl] at hL2
        have hEndRevLe3 : endPsi A_pts ∅ Q.reverse ≤ 3 := endPsi_le_three A_pts ∅ Q.reverse
        have hOr : endPsi A_pts ∅ Q ≤ endPsi A_pts ∅ Q.reverse := hOrient
        have hEndRev : endPsi A_pts ∅ Q.reverse = 3 := by omega
        have hW : pathWStar A_pts ∅ Q = 6 := by
          rw [pathWStar_eq_add_endPsi A_pts ∅ hQ2 hQne
            (fun h => h.2.2.elim hu₀A huRA) (fun h => hLenNe2 h.1), hEndQ, hEndRev]
          norm_num
        have h2pQ : 2 * (catScan ((u₀, none) :: (n₁, o₁) :: tl) none).length ≤ Q.length + 1 := hGen2p
        change 18 * ((catScan ((u₀, none) :: (n₁, o₁) :: tl) none).length : ℤ) ≤
          3 * (Q.length : ℤ) + 12 * (catMatchedCount ((u₀, none) :: (n₁, o₁) :: tl) : ℤ) +
            9 + pathWStar A_pts ∅ Q
        rw [hW]
        omega
      · -- Case 3: u₀ ∉ A_pts and n₁ ∉ A_pts => o₁ = none ('00' front, 2*p ≤ |Q|)!
        have ho₁ : o₁ = none := hn₁_iff.mpr hn₁A
        subst ho₁
        have h2p_L :
            2 * (catScan ((u₀, none) :: (n₁, none) :: tl) none).length ≤ tl.length + 2 := by
          have h1 := (two_mul_catScan_length_le tl).1 [u₀, n₁]
          simpa only [catScan, List.singleton_append] using h1
        cases htl : tl with
        | nil =>
          have hW : pathWStar A_pts ∅ [u₀, n₁] = 3 :=
            pathWStar_len_two_frozen_nonA A_pts ∅
              (Finset.notMem_empty _) (Finset.notMem_empty _) hu₀A hn₁A
          change 18 * ((catScan [(u₀, none), (n₁, none)] none).length : ℤ) ≤
            3 * (([u₀, n₁] : List (Fin N)).length : ℤ) +
              12 * (catMatchedCount [(u₀, none), (n₁, none)] : ℤ) + 9 + pathWStar A_pts ∅ [u₀, n₁]
          rw [hW]
          simp [catScan, catMatchedCount]
        | cons it₂ tl' =>
          rcases it₂ with ⟨n₂, o₂⟩
          have hn₂_iff : o₂ = none ↔ n₂ ∉ A_pts :=
            hNoneIff (n₂, o₂) (htl ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          -- Inspect Q_cur := u₀ :: n₁ :: n₂ :: tl'.map Prod.fst
          let Q_cur := u₀ :: n₁ :: n₂ :: tl'.map Prod.fst
          have hQ_cur_2 : 2 ≤ Q_cur.length := by simp [Q_cur]
          have hQ_cur_ne2 : Q_cur.length ≠ 2 := by simp [Q_cur]
          have hQ_cur_ne : Q_cur ≠ [] := List.cons_ne_nil _ _
          have huRA_cur : Q_cur.getLast hQ_cur_ne ∉ A_pts := by
            simpa [htl, Q_cur] using huRA
          have hOr_cur : endPsi A_pts ∅ Q_cur ≤ endPsi A_pts ∅ Q_cur.reverse := by
            simpa [htl, Q_cur] using hOrient
          have h2p_cur :
              2 * (catScan ((u₀, none) :: (n₁, none) :: (n₂, o₂) :: tl') none).length ≤
                Q_cur.length := by
            have hlen : Q_cur.length = (List.cons (n₂, o₂) tl').length + 2 := by simp [Q_cur]
            rw [htl] at h2p_L; omega
          have hPs_cur :
              (catScan ((u₀, none) :: (n₁, none) :: (n₂, o₂) :: tl') none).length ≤
                catMatchedCount ((u₀, none) :: (n₁, none) :: (n₂, o₂) :: tl') + 1 := by
            simpa [htl] using hGenPs
          have h2r : 2 ≤ Q_cur.reverse.length := by simp [Q_cur]
          rcases hQr : Q_cur.reverse with _ | ⟨r₀, _ | ⟨r₁, rtl⟩⟩
          · simp [hQr] at h2r
          · simp [hQr] at h2r
          · have hr₀_eq : r₀ = Q_cur.getLast hQ_cur_ne := by
              have := List.head_reverse (by intro h; simp [h] at h2r : Q_cur.reverse ≠ [])
              simpa [hQr] using this
            have hr₀A : r₀ ∉ A_pts := hr₀_eq ▸ huRA_cur
            by_cases hr₁A : r₁ ∈ A_pts
            · -- Back is '01': endPsi Q_cur.reverse = 3!
              have hEndRev3 : endPsi A_pts ∅ Q_cur.reverse = 3 := by
                rw [hQr]; simp [endPsi, hr₀A, hr₁A]
              by_cases h000 : tl' ≠ [] ∧ n₂ ∉ A_pts
              · rcases h000 with ⟨htl'_ne, hn₂A⟩
                have ho₂ : o₂ = none := hn₂_iff.mpr hn₂A
                subst ho₂
                have h2p_Lm1 :
                    2 * (catScan ((u₀, none) :: (n₁, none) :: (n₂, none) :: tl') none).length ≤
                      Q_cur.length - 1 := by
                  have h1 := (two_mul_catScan_length_le tl').1 [u₀, n₁, n₂]
                  have h1' :
                      2 * (catScan ((u₀, none) :: (n₁, none) :: (n₂, none) :: tl') none).length ≤
                        tl'.length + 2 := by
                    simpa only [catScan, List.singleton_append, List.cons_append, List.nil_append]
                      using h1
                  have hlen : Q_cur.length = tl'.length + 3 := by simp [Q_cur]
                  omega
                have hEndQ : endPsi A_pts ∅ Q_cur = -1 := by
                  cases htl' : tl' with
                  | nil => exact absurd htl' htl'_ne
                  | cons it₃ tl'' => simp [Q_cur, htl', endPsi, hu₀A, hn₁A, hn₂A]
                have hW : pathWStar A_pts ∅ Q_cur = 2 := by
                  rw [pathWStar_eq_add_endPsi A_pts ∅ hQ_cur_2 hQ_cur_ne
                    (fun h => h.2.2.elim hu₀A huRA_cur) (fun h => hQ_cur_ne2 h.1), hEndQ, hEndRev3]
                  norm_num
                change 18 * ((catScan ((u₀, none) :: (n₁, none) :: (n₂, none) :: tl') none).length : ℤ) ≤
                  3 * (Q_cur.length : ℤ) +
                    12 * (catMatchedCount ((u₀, none) :: (n₁, none) :: (n₂, none) :: tl') : ℤ) +
                    9 + pathWStar A_pts ∅ Q_cur
                rw [hW]
                omega
              · have hEndQ0 : endPsi A_pts ∅ Q_cur = 0 := by
                  cases htl' : tl' with
                  | nil => simp [Q_cur, htl', endPsi, hu₀A, hn₁A]
                  | cons it₃ tl'' =>
                    have hn₂_in : n₂ ∈ A_pts := by
                      by_contra hn₂_not
                      exact h000 ⟨by simp [htl'], hn₂_not⟩
                    simp [Q_cur, htl', endPsi, hu₀A, hn₁A, hn₂_in]
                have hW : pathWStar A_pts ∅ Q_cur = 3 := by
                  rw [pathWStar_eq_add_endPsi A_pts ∅ hQ_cur_2 hQ_cur_ne
                    (fun h => h.2.2.elim hu₀A huRA_cur) (fun h => hQ_cur_ne2 h.1), hEndQ0, hEndRev3]
                  norm_num
                change 18 * ((catScan ((u₀, none) :: (n₁, none) :: (n₂, o₂) :: tl') none).length : ℤ) ≤
                  3 * (Q_cur.length : ℤ) +
                    12 * (catMatchedCount ((u₀, none) :: (n₁, none) :: (n₂, o₂) :: tl') : ℤ) +
                    9 + pathWStar A_pts ∅ Q_cur
                rw [hW]
                omega
            · -- Back is ALSO '00' (r₀ ∉ A_pts and r₁ ∉ A_pts)!
              have hRevBounds :
                  -1 ≤ endPsi A_pts ∅ Q_cur.reverse ∧ endPsi A_pts ∅ Q_cur.reverse ≤ 0 := by
                rw [hQr]
                exact endPsi_nonA_nonA_bounds A_pts ∅ r₀ r₁ rtl hr₀A hr₁A
              have hLastTwoNone :
                  ∀ (xs : List (Fin N × Option (List (Fin N)))),
                    2 ≤ xs.length →
                    (∀ it ∈ xs, it.2 = none ↔ it.1 ∉ A_pts) →
                    (∃ pre, xs.map Prod.fst = pre ++ [r₁, r₀]) →
                    ∃ mid : List (Fin N × Option (List (Fin N))),
                      xs = mid ++ [(r₁, none), (r₀, none)] := by
                intro xs hxs2 hxsIff ⟨pre, hmapEq⟩
                obtain ⟨mid, ia, ib, hxsEq⟩ := split_last_two xs hxs2
                have hmap2 : xs.map Prod.fst = mid.map Prod.fst ++ [ia.1, ib.1] := by
                  simp [hxsEq]
                have hcomb : pre ++ [r₁, r₀] = mid.map Prod.fst ++ [ia.1, ib.1] :=
                  hmapEq.symm.trans hmap2
                have hlen_pre : pre.length = (mid.map Prod.fst).length := by
                  have := congrArg List.length hcomb
                  simp only [List.length_append, List.length_cons, List.length_nil] at this
                  omega
                have hPairEq : [r₁, r₀] = [ia.1, ib.1] :=
                  (List.append_inj hcomb hlen_pre).2
                have hia1 : ia.1 = r₁ := by simpa using (List.cons.inj hPairEq).1.symm
                have hib1 : ib.1 = r₀ := by
                  have h2eq := (List.cons.inj hPairEq).2
                  simpa using (List.cons.inj h2eq).1.symm
                have hia_mem : ia ∈ xs := by rw [hxsEq]; simp
                have hib_mem : ib ∈ xs := by rw [hxsEq]; simp
                have hia2 : ia.2 = none := (hxsIff ia hia_mem).mpr (hia1 ▸ hr₁A)
                have hib2 : ib.2 = none := (hxsIff ib hib_mem).mpr (hib1 ▸ hr₀A)
                refine ⟨mid, ?_⟩
                rw [hxsEq]
                have hia_eq : ia = (r₁, none) := Prod.ext hia1 hia2
                have hib_eq : ib = (r₀, none) := Prod.ext hib1 hib2
                rw [hia_eq, hib_eq]
              obtain ⟨preQ, hQ_end⟩ := reverse_starts_two_of_ends_two hQr
              by_cases h000 : tl' ≠ [] ∧ n₂ ∉ A_pts
              · rcases h000 with ⟨htl'_ne, hn₂A⟩
                have ho₂ : o₂ = none := hn₂_iff.mpr hn₂A
                subst ho₂
                have hEndQ : endPsi A_pts ∅ Q_cur = -1 := by
                  cases htl' : tl' with
                  | nil => exact absurd htl' htl'_ne
                  | cons it₃ tl'' => simp [Q_cur, htl', endPsi, hu₀A, hn₁A, hn₂A]
                have hW_ge : -2 ≤ pathWStar A_pts ∅ Q_cur := by
                  rw [pathWStar_eq_add_endPsi A_pts ∅ hQ_cur_2 hQ_cur_ne
                    (fun h => h.2.2.elim hu₀A huRA_cur) (fun h => hQ_cur_ne2 h.1), hEndQ]
                  omega
                cases htl' : tl' with
                | nil => exact absurd htl' htl'_ne
                | cons it₃ tl'' =>
                  cases htl'' : tl'' with
                  | nil =>
                    rcases it₃ with ⟨n₃, o₃⟩
                    have hn₃_eq : n₃ = r₀ := by
                      have hlast1 : Q_cur.getLast hQ_cur_ne = n₃ := by simp [Q_cur, htl', htl'']
                      exact hlast1.symm.trans hr₀_eq.symm
                    have ho₃ : o₃ = none :=
                      (hNoneIff (n₃, o₃) (by simp [htl, htl', htl''])).mpr (hn₃_eq ▸ hr₀A)
                    subst ho₃
                    have hQ_eq4 :
                        List.map Prod.fst [(u₀, (none : Option (List (Fin N)))),
                          (n₁, none), (n₂, none), (n₃, none)] = Q_cur := by
                      dsimp [Q_cur]; rw [htl', htl'']; rfl
                    have hL4 : Q_cur.length = 4 := by simp [Q_cur, htl', htl'']
                    have hp1 : (catScan [(u₀, none), (n₁, none), (n₂, none), (n₃, none)] none).length = 1 := rfl
                    rw [hQ_eq4, hp1, hL4]
                    simp only [catMatchedCount]
                    omega
                  | cons it₄ rest₄ =>
                    let tail2 := it₃ :: it₄ :: rest₄
                    have hQ_eq_t2 :
                        List.map Prod.fst ((u₀, (none : Option (List (Fin N)))) ::
                          (n₁, none) :: (n₂, none) :: tail2) = Q_cur := by
                      dsimp only [Q_cur, tail2]; rw [htl', htl'']; rfl
                    have htail2_sub : ∀ it ∈ tail2, it.2 = none ↔ it.1 ∉ A_pts := fun it hit =>
                      hNoneIff it (htl ▸ htl' ▸ htl'' ▸
                        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit)))
                    have hpre_tail2 : ∃ pre', tail2.map Prod.fst = pre' ++ [r₁, r₀] := by
                      have hQ_eq2 : u₀ :: n₁ :: n₂ :: tail2.map Prod.fst = preQ ++ [r₁, r₀] := by
                        have hsub : tail2 = tl' := by dsimp only [tail2]; rw [htl', htl'']
                        rw [hsub]; exact hQ_end
                      have hpre_len : 3 ≤ preQ.length := by
                        have := congrArg List.length hQ_eq2
                        simp [tail2] at this; omega
                      rcases preQ with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, pre'⟩⟩⟩
                      · simp at hpre_len
                      · simp at hpre_len
                      · simp at hpre_len
                      · simp only [List.cons_append, List.cons.injEq] at hQ_eq2
                        exact ⟨pre', hQ_eq2.2.2.2⟩
                    obtain ⟨mid, htail2_eq⟩ :=
                      hLastTwoNone tail2 (by simp [tail2]) htail2_sub hpre_tail2
                    have h2p_Lm2 :
                        2 * (catScan ((u₀, none) :: (n₁, none) :: (n₂, none) :: tail2) none).length ≤
                          Q_cur.length - 2 := by
                      rw [htail2_eq]
                      have h1 := (two_mul_catScan_le_of_end_none_none r₁ r₀ mid).1 [u₀, n₁, n₂]
                      have h1' :
                          2 * (catScan ((u₀, none) :: (n₁, none) :: (n₂, none) ::
                            (mid ++ [(r₁, none), (r₀, none)])) none).length ≤ mid.length + 3 := by
                        simpa only [catScan, List.singleton_append, List.cons_append,
                          List.nil_append] using h1
                      have hQLen : Q_cur.length = mid.length + 5 := by
                        have : tail2.length = mid.length + 2 := by rw [htail2_eq]; simp
                        simp [Q_cur, htl', htl'', tail2] at this ⊢; omega
                      omega
                    have hPs_t2 :
                        (catScan ((u₀, none) :: (n₁, none) :: (n₂, none) :: tail2) none).length ≤
                          catMatchedCount ((u₀, none) :: (n₁, none) :: (n₂, none) :: tail2) + 1 := by
                      simpa [htl', htl'', tail2] using hPs_cur
                    have hL_ge5 : 5 ≤ Q_cur.length := by simp [Q_cur, htl', htl'']
                    change 18 * ((catScan ((u₀, none) :: (n₁, none) :: (n₂, none) :: tail2) none).length : ℤ) ≤
                      3 * ((List.map Prod.fst ((u₀, (none : Option (List (Fin N)))) ::
                        (n₁, none) :: (n₂, none) :: tail2)).length : ℤ) +
                        12 * (catMatchedCount ((u₀, none) :: (n₁, none) :: (n₂, none) :: tail2) : ℤ) +
                        9 + pathWStar A_pts ∅ (List.map Prod.fst ((u₀, none) :: (n₁, none) :: (n₂, none) :: tail2))
                    rw [hQ_eq_t2]
                    omega
              · have hEndQ0 : endPsi A_pts ∅ Q_cur = 0 := by
                  cases htl' : tl' with
                  | nil => simp [Q_cur, htl', endPsi, hu₀A, hn₁A]
                  | cons it₃ tl'' =>
                    have hn₂_in : n₂ ∈ A_pts := by
                      by_contra hn₂_not
                      exact h000 ⟨by simp [htl'], hn₂_not⟩
                    simp [Q_cur, htl', endPsi, hu₀A, hn₁A, hn₂_in]
                have hEndRev0 : endPsi A_pts ∅ Q_cur.reverse = 0 := by omega
                have hW0 : pathWStar A_pts ∅ Q_cur = 0 := by
                  rw [pathWStar_eq_add_endPsi A_pts ∅ hQ_cur_2 hQ_cur_ne
                    (fun h => h.2.2.elim hu₀A huRA_cur) (fun h => hQ_cur_ne2 h.1), hEndQ0, hEndRev0]
                  norm_num
                cases htl' : tl' with
                | nil =>
                  have hn₂_eq : n₂ = r₀ := by
                    have hlast1 : Q_cur.getLast hQ_cur_ne = n₂ := by simp [Q_cur, htl']
                    exact hlast1.symm.trans hr₀_eq.symm
                  have ho₂ : o₂ = none := hn₂_iff.mpr (hn₂_eq ▸ hr₀A)
                  subst ho₂
                  have hQ_eq3 :
                      List.map Prod.fst [(u₀, (none : Option (List (Fin N)))),
                        (n₁, none), (n₂, none)] = Q_cur := by
                    dsimp [Q_cur]; rw [htl']; rfl
                  have hL3 : Q_cur.length = 3 := by simp [Q_cur, htl']
                  have hp1 : (catScan [(u₀, none), (n₁, none), (n₂, none)] none).length = 1 := rfl
                  rw [hQ_eq3, hp1, hL3, hW0]
                  simp only [catMatchedCount]
                  omega
                | cons it₃ tl'' =>
                  let tail1 := (n₂, o₂) :: it₃ :: tl''
                  have hQ_eq_t1 :
                      List.map Prod.fst ((u₀, (none : Option (List (Fin N)))) ::
                        (n₁, none) :: tail1) = Q_cur := by
                    dsimp only [Q_cur, tail1]; rw [htl']; rfl
                  have htail1_sub : ∀ it ∈ tail1, it.2 = none ↔ it.1 ∉ A_pts := fun it hit =>
                    hNoneIff it (htl ▸ htl' ▸
                      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit))
                  have hpre_tail1 : ∃ pre', tail1.map Prod.fst = pre' ++ [r₁, r₀] := by
                    have hQ_eq1 : u₀ :: n₁ :: tail1.map Prod.fst = preQ ++ [r₁, r₀] := by
                      have hsub : tail1.map Prod.fst = n₂ :: tl'.map Prod.fst := by
                        dsimp only [tail1]; rw [htl']; rfl
                      rw [hsub]; exact hQ_end
                    have hpre_len : 2 ≤ preQ.length := by
                      have := congrArg List.length hQ_eq1
                      simp [tail1] at this; omega
                    rcases preQ with _ | ⟨p₀, _ | ⟨p₁, pre'⟩⟩
                    · simp at hpre_len
                    · simp at hpre_len
                    · simp only [List.cons_append, List.cons.injEq] at hQ_eq1
                      exact ⟨pre', hQ_eq1.2.2⟩
                  obtain ⟨mid, htail1_eq⟩ :=
                    hLastTwoNone tail1 (by simp [tail1]) htail1_sub hpre_tail1
                  have h2p_Lm1 :
                      2 * (catScan ((u₀, none) :: (n₁, none) :: tail1) none).length ≤
                        Q_cur.length - 1 := by
                    rw [htail1_eq]
                    have h1 := (two_mul_catScan_le_of_end_none_none r₁ r₀ mid).1 [u₀, n₁]
                    have h1' :
                        2 * (catScan ((u₀, none) :: (n₁, none) ::
                          (mid ++ [(r₁, none), (r₀, none)])) none).length ≤ mid.length + 3 := by
                      simpa only [catScan, List.singleton_append, List.cons_append,
                        List.nil_append] using h1
                    have hQLen : Q_cur.length = mid.length + 4 := by
                      have : tail1.length = mid.length + 2 := by rw [htail1_eq]; simp
                      simp [Q_cur, htl', tail1] at this ⊢; omega
                    omega
                  have hPs_t1 :
                      (catScan ((u₀, none) :: (n₁, none) :: tail1) none).length ≤
                        catMatchedCount ((u₀, none) :: (n₁, none) :: tail1) + 1 := by
                    simpa [htl', tail1] using hPs_cur
                  have hL_ge4 : 4 ≤ Q_cur.length := by simp [Q_cur, htl']
                  change 18 * ((catScan ((u₀, none) :: (n₁, none) :: tail1) none).length : ℤ) ≤
                    3 * ((List.map Prod.fst ((u₀, (none : Option (List (Fin N)))) ::
                      (n₁, none) :: tail1)).length : ℤ) +
                      12 * (catMatchedCount ((u₀, none) :: (n₁, none) :: tail1) : ℤ) +
                      9 + pathWStar A_pts ∅ (List.map Prod.fst ((u₀, none) :: (n₁, none) :: tail1))
                  rw [hQ_eq_t1, hW0]
                  omega

end TruthMines.Results.MetricTSPOneTwoGap
