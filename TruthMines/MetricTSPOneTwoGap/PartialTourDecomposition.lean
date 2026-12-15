import TruthMines.MetricTSPOneTwoGap.OddCycleGreedyMerge

/-!
# Partial-Tour & Pure-Cycle Decomposition of Canonical `2`-Matchings

Converts a canonical half-integral `2`-matching `(y, oddCycles)` (with zero single-edge `1`-paths
and at most one cost-`2` edge `e*` in `suppEdges y`) into:
- pairwise vertex-disjoint pure cost-`1` cycles `pureCycles : Fin m → PureCycle c`, and
- a vertex-disjoint cost-`1` path cover `pc_np : PathCover c V_np` of the complement `V_np`
  satisfying QSWvZ's partial-tour count bounds across Case 1 (`0` cost-`2` edges) and Case 2
  (`1` cost-`2` edge on an integer cycle, an odd `1/2`-cycle, or a maximal `1`-path).
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPOneTwoGap

open Finset

private def cycleList {N : ℕ} (C : SimpleCycle N) :
    ∀ (start count : ℕ), start + count ≤ C.len → List (Fin N)
  | _, 0, _ => []
  | start, count + 1, h =>
    C.verts ⟨start, by omega⟩ :: cycleList C (start + 1) count (by omega)

private lemma cycleList_basic {N : ℕ} (C : SimpleCycle N) :
    ∀ (start count : ℕ) (h : start + count ≤ C.len),
      (cycleList C start count h).length = count ∧
      (cycleList C start count h).Nodup ∧
      (∀ z, z ∈ cycleList C start count h ↔
        ∃ k : Fin C.len, start ≤ k.1 ∧ k.1 < start + count ∧ z = C.verts k) ∧
      (∀ e ∈ openChainEdges (cycleList C start count h),
        ∃ k : Fin C.len, start ≤ k.1 ∧ k.1 + 1 < start + count ∧ e = C.edge k)
  | start, 0, _ => by
    refine ⟨rfl, List.Pairwise.nil, fun z => ?_, by simp [cycleList, openChainEdges]⟩
    simp only [cycleList, List.not_mem_nil, false_iff, not_exists]
    rintro k ⟨hk1, hk2, _⟩; omega
  | start, count + 1, h => by
    obtain ⟨ih_len, ih_nd, ih_mem, ih_edges⟩ :=
      cycleList_basic C (start + 1) count (by omega)
    have hnot_hd : C.verts ⟨start, by omega⟩ ∉ cycleList C (start + 1) count (by omega) := by
      intro hin
      obtain ⟨k, hk1, _, hEq⟩ := (ih_mem _).mp hin
      have hv : start = k.1 := congrArg Fin.val (C.inj hEq)
      omega
    refine ⟨by simp [cycleList, ih_len], List.nodup_cons.mpr ⟨hnot_hd, ih_nd⟩, ?_, ?_⟩
    · intro z
      simp only [cycleList, List.mem_cons, ih_mem]
      constructor
      · rintro (rfl | ⟨k, hk1, hk2, rfl⟩)
        · exact ⟨⟨start, by omega⟩, le_rfl, by dsimp; omega, rfl⟩
        · exact ⟨k, by omega, by omega, rfl⟩
      · rintro ⟨k, hk1, hk2, rfl⟩
        by_cases hks : k.1 = start
        · left; congr 1; ext; exact hks
        · right; exact ⟨k, by omega, by omega, rfl⟩
    · cases count with
      | zero => simp [cycleList, openChainEdges]
      | succ c' =>
        intro e he
        change e ∈ s(C.verts ⟨start, by omega⟩, C.verts ⟨start + 1, by omega⟩) ::
          openChainEdges (cycleList C (start + 1) (c' + 1) (by omega)) at he
        rcases List.mem_cons.mp he with rfl | hetl
        · refine ⟨⟨start, by omega⟩, le_rfl, by dsimp; omega, ?_⟩
          dsimp [SimpleCycle.edge, SimpleCycle.next]
          congr 2; ext; dsimp
          exact (Nat.mod_eq_of_lt (by omega)).symm
        · obtain ⟨k, hk1, hk2, rfl⟩ := ih_edges e hetl
          exact ⟨k, by omega, by omega, rfl⟩

/-- Opens a `SimpleCycle N` at edge `i₀` (whose other edges all have cost `1`) into a single
`IsCostOnePath c` spanning `C.vertFinset`. -/
lemma SimpleCycle.openAt {N : ℕ} {c : Sym2 (Fin N) → ℝ} (C : SimpleCycle N)
    (i₀ : Fin C.len) (hc_other : ∀ i : Fin C.len, i ≠ i₀ → c (C.edge i) = 1) :
    ∃ L : List (Fin N),
      IsCostOnePath c L ∧ L.length = C.len ∧ L.toFinset = C.vertFinset := by
  classical
  let B := C.rot (C.next i₀)
  let L := cycleList B 0 B.len (by omega)
  obtain ⟨hL_len, hL_nd, hL_mem, hL_edges⟩ := cycleList_basic B 0 B.len (by omega)
  have hL_ne : L ≠ [] := by
    intro hnil
    have h0 : L.length = 0 := by rw [hnil]; rfl
    have h1 : L.length = B.len := hL_len
    have h3 : 3 ≤ B.len := C.len_ge_three
    omega
  have hL_fs : L.toFinset = C.vertFinset := by
    rw [← C.rot_vertFinset (C.next i₀)]
    ext z
    rw [List.mem_toFinset, hL_mem]
    simp only [SimpleCycle.vertFinset, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨k, _, _, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k, Nat.zero_le _, by omega, h.symm⟩⟩
  refine ⟨L, ⟨hL_ne, hL_nd, ?_⟩, hL_len, hL_fs⟩
  intro e he
  obtain ⟨k, _, hk_lt, rfl⟩ := hL_edges e he
  rw [C.rot_edge_eq (C.next i₀) k]
  refine hc_other _ ?_
  intro hEq
  have hv := congrArg Fin.val hEq
  have hlen : 3 ≤ C.len := C.len_ge_three
  have hi₀ : i₀.1 < C.len := i₀.2
  have hk_hi : k.1 + 1 < C.len := by simpa [B, SimpleCycle.rot] using hk_lt
  have hv' : ((i₀.1 + 1) % C.len + k.1) % C.len = i₀.1 := hv
  clear hv hEq
  by_cases hlast : i₀.1 + 1 = C.len
  · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv'; omega
  · have h1lt : i₀.1 + 1 < C.len := by omega
    rw [Nat.mod_eq_of_lt h1lt] at hv'
    by_cases hsum : i₀.1 + 1 + k.1 < C.len
    · rw [Nat.mod_eq_of_lt hsum] at hv'; omega
    · have hsub : (i₀.1 + 1 + k.1) % C.len = i₀.1 + 1 + k.1 - C.len := by
        conv_lhs => rw [show i₀.1 + 1 + k.1 = (i₀.1 + 1 + k.1 - C.len) + C.len by omega]
        rw [Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsub] at hv'; omega

/-- Converts a cost-`1` `SimpleCycle N` into a `PureCycle c` with the same vertex set. -/
lemma SimpleCycle.toPureCycle {N : ℕ} {c : Sym2 (Fin N) → ℝ} (C : SimpleCycle N)
    (hcC : ∀ i : Fin C.len, c (C.edge i) = 1) :
    ∃ P : PureCycle c, P.verts.toFinset = C.vertFinset := by
  classical
  let L := cycleList C 0 C.len (by omega)
  obtain ⟨hL_len, hL_nd, hL_mem, hL_edges⟩ := cycleList_basic C 0 C.len (by omega)
  have hL3 : 3 ≤ L.length := hL_len ▸ C.len_ge_three
  have hL_ne : L ≠ [] := by intro h; simp [h] at hL3
  have hL_fs : L.toFinset = C.vertFinset := by
    ext z
    rw [List.mem_toFinset, hL_mem]
    simp only [SimpleCycle.vertFinset, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨k, _, _, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k, Nat.zero_le _, by omega, h.symm⟩⟩
  have hgetElem_L : ∀ (t : ℕ) (ht : t < L.length),
      L[t]'ht = C.verts ⟨t, hL_len ▸ ht⟩ := by
    have helper : ∀ (start count : ℕ) (h : start + count ≤ C.len) (t : ℕ)
        (ht : t < (cycleList C start count h).length),
        (cycleList C start count h)[t]'ht =
          C.verts ⟨start + t, by have := (cycleList_basic C start count h).1; omega⟩ := by
      intro start count
      induction count generalizing start with
      | zero => intro h t ht; simp [cycleList] at ht
      | succ c' ih =>
        intro h t ht
        cases t with
        | zero => simp [cycleList]
        | succ t' =>
          have ht' : t' < (cycleList C (start + 1) c' (by omega)).length := by
            simp [cycleList] at ht; exact ht
          change (cycleList C (start + 1) c' (by omega))[t']'ht' = _
          rw [ih (start + 1) _ t' ht']
          congr 1; ext; dsimp; omega
    intro t ht
    simpa using helper 0 C.len (by omega) t ht
  have hhd_eq : L.head hL_ne = C.verts ⟨0, by have := C.len_ge_three; omega⟩ := by
    rw [List.head_eq_getElem_zero hL_ne, hgetElem_L 0 (by omega)]
  have hlast_eq : L.getLast hL_ne = C.verts ⟨C.len - 1, by have := C.len_ge_three; omega⟩ := by
    rw [List.getLast_eq_getElem hL_ne, hgetElem_L (L.length - 1) (by omega)]
    congr 1; ext; dsimp; rw [hL_len]
  have hclose : c s(L.getLast hL_ne, L.head hL_ne) = 1 := by
    rw [hlast_eq, hhd_eq]
    have hEdgeL : C.edge ⟨C.len - 1, by have := C.len_ge_three; omega⟩ =
        s(C.verts ⟨C.len - 1, by have := C.len_ge_three; omega⟩,
          C.verts ⟨0, by have := C.len_ge_three; omega⟩) := by
      dsimp [SimpleCycle.edge, SimpleCycle.next]
      congr 2; ext; dsimp
      rw [Nat.sub_add_cancel (by have := C.len_ge_three; omega), Nat.mod_self]
    rw [← hEdgeL]; exact hcC _
  refine ⟨⟨L, hL3, hL_nd, ?_, hclose⟩, hL_fs⟩
  intro e he
  obtain ⟨k, _, _, rfl⟩ := hL_edges e he
  exact hcC k

private lemma openChainEdges_endpoints_in_list {N : ℕ} :
    ∀ (L : List (Fin N)) {e : Sym2 (Fin N)},
      e ∈ openChainEdges L → ∃ a ∈ L, ∃ b ∈ L, e = s(a, b)
  | [], _, h => by simp [openChainEdges] at h
  | [_], _, h => by simp [openChainEdges] at h
  | a :: b :: tl, e, he => by
    rcases List.mem_cons.mp he with rfl | htl
    · exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem a List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := openChainEdges_endpoints_in_list (b :: tl) htl
      exact ⟨x, List.mem_cons_of_mem a hx, y, List.mem_cons_of_mem a hy, rfl⟩

private lemma split_list_at_openChainEdge {N : ℕ} :
    ∀ (Q : List (Fin N)) {e_star : Sym2 (Fin N)},
      e_star ∈ openChainEdges Q →
      ∃ (L₁ L₂ : List (Fin N)) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []),
        Q = L₁ ++ L₂ ∧ s(L₁.getLast h₁, L₂.head h₂) = e_star
  | [], _, h => by simp [openChainEdges] at h
  | [_], _, h => by simp [openChainEdges] at h
  | a :: b :: tl, e_star, he => by
    rcases List.mem_cons.mp he with rfl | htl
    · exact ⟨[a], b :: tl, List.cons_ne_nil _ _, List.cons_ne_nil _ _, rfl, rfl⟩
    · obtain ⟨L₁, L₂, h₁, h₂, hEq, hbr⟩ := split_list_at_openChainEdge (b :: tl) htl
      refine ⟨a :: L₁, L₂, List.cons_ne_nil _ _, h₂, by simp [hEq], ?_⟩
      rw [List.getLast_cons h₁]; exact hbr

/-- Converts `onePaths` (with at most one non-cost-`1` edge `e_star`) into a `PathCover c V_frac`
preserving `IsEndpointSet` on `fracVerts y`, with length `onePaths.length` (when `e_star` is absent
from `onePaths`) or at most `onePaths.length + 1` (when `e_star` lies on at most one path). -/
private lemma build_onePaths_pathCover {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    (U : Finset (Fin N)) (e_star : Option (Sym2 (Fin N))) :
    ∀ (onePaths : List (List (Fin N))),
      (∀ Q ∈ onePaths, 3 ≤ Q.length ∧ Q.Nodup) →
      onePaths.Pairwise (fun P Q => Disjoint P.toFinset Q.toFinset) →
      (∀ Q ∈ onePaths, ∀ e ∈ openChainEdges Q,
        (∀ es, e_star = some es → e ≠ es) → c e = 1) →
      (∀ u ∈ U, ∀ Q ∈ onePaths, u ∈ Q → ∃ hQ : Q ≠ [], u = Q.head hQ ∨ u = Q.getLast hQ) →
      ∃ pc : PathCover c (pathListUnion onePaths),
        pc.paths.length ≤ onePaths.length + (if e_star.isSome then 1 else 0) ∧
        (∀ u ∈ U,
          (∃ Q ∈ onePaths, ∃ hQ : Q ≠ [], u = Q.head hQ ∨ u = Q.getLast hQ) →
          ∃ P ∈ pc.paths, ∃ hP : P ≠ [], u = P.head hP ∨ u = P.getLast hP) ∧
        (∀ u ∈ U, ∀ P ∈ pc.paths, u ∈ P → ∃ hP : P ≠ [], u = P.head hP ∨ u = P.getLast hP)
  | [], _, _, _, _ => by
    refine ⟨PathCover.empty c, by simp [PathCover.empty], ?_, ?_⟩
    · intro u _ ⟨Q, hQ, _⟩; simp at hQ
    · intro u _ P hP; simp [PathCover.empty] at hP
  | Q :: rest, hLenNd, hPw, hCost, hOnlyEnds => by
    classical
    rcases List.pairwise_cons.mp hPw with ⟨hQ_disj_rest, hPw_rest⟩
    obtain ⟨hQ3, hQnd⟩ := hLenNd Q List.mem_cons_self
    have hQne : Q ≠ [] := by intro h; simp [h] at hQ3
    have hDisjQRest : Disjoint Q.toFinset (pathListUnion rest) := by
      refine Finset.disjoint_left.mpr fun z hzQ hzR => ?_
      obtain ⟨R, hR, hzR'⟩ := (mem_pathListUnion_iff z rest).mp hzR
      exact Finset.disjoint_left.mp (hQ_disj_rest R hR) hzQ hzR'
    -- Check whether e_star = some es with es ∈ openChainEdges Q:
    by_cases hhit : ∃ es : Sym2 (Fin N), e_star = some es ∧ es ∈ openChainEdges Q
    · rcases hhit with ⟨es, hes_eq, hes_inQ⟩
      subst hes_eq
      -- Then es CANNOT appear in any R ∈ rest (vertex disjointness)!
      obtain ⟨xa, hxaQ, xb, hxbQ, hes_ab⟩ := openChainEdges_endpoints_in_list Q hes_inQ
      have hRestClean : ∀ R ∈ rest, ∀ e ∈ openChainEdges R,
          (∀ es' : Sym2 (Fin N), (none : Option (Sym2 (Fin N))) = some es' → e ≠ es') → c e = 1 := by
        intro R hR e heR _
        refine hCost R (List.mem_cons_of_mem Q hR) e heR fun es' hes' hEq => ?_
        cases hes'
        obtain ⟨ya, hyaR, yb, hybR, he_yy⟩ := openChainEdges_endpoints_in_list R heR
        have hEqS : s(xa, xb) = s(ya, yb) := hes_ab.symm.trans (hEq.symm.trans he_yy)
        rcases Sym2.eq_iff.mp hEqS with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Finset.disjoint_left.mp (hQ_disj_rest R hR)
            (List.mem_toFinset.mpr hxaQ) (List.mem_toFinset.mpr hyaR)
        · exact Finset.disjoint_left.mp (hQ_disj_rest R hR)
            (List.mem_toFinset.mpr hxaQ) (List.mem_toFinset.mpr hybR)
      obtain ⟨pcRest, hRestLen, hRestEx, hRestOnly⟩ :=
        build_onePaths_pathCover U none rest
          (fun R hR => hLenNd R (List.mem_cons_of_mem Q hR))
          hPw_rest hRestClean
          (fun u hu R hR huR => hOnlyEnds u hu R (List.mem_cons_of_mem Q hR) huR)
      -- Split Q = L₁ ++ L₂ at es!
      obtain ⟨L₁, L₂, h₁, h₂, hQ_split, hbr⟩ := split_list_at_openChainEdge Q hes_inQ
      have hnd_app := List.nodup_append.mp (hQ_split ▸ hQnd)
      have hDisj12 : Disjoint L₁.toFinset L₂.toFinset :=
        Finset.disjoint_left.mpr fun z hz1 hz2 =>
          hnd_app.2.2 z (List.mem_toFinset.mp hz1) z (List.mem_toFinset.mp hz2) rfl
      have hCost₁ : IsCostOnePath c L₁ := by
        refine ⟨h₁, hnd_app.1, fun e he₁ => ?_⟩
        have heQ : e ∈ openChainEdges Q := by
          rw [hQ_split]
          cases L₂ with
          | nil => exact absurd rfl h₂
          | cons b₂ tl₂ =>
            rw [openChainEdges_append_cons L₁ h₁ b₂ tl₂]
            exact List.mem_append_left _ he₁
        refine hCost Q List.mem_cons_self e heQ fun es' hes' hEq => ?_
        cases hes'
        obtain ⟨za, hza, zb, hzb, he_zz⟩ := openChainEdges_endpoints_in_list L₁ he₁
        have hEqS : s(za, zb) = s(L₁.getLast h₁, L₂.head h₂) := he_zz.symm.trans (hEq.trans hbr.symm)
        rcases Sym2.eq_iff.mp hEqS with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Finset.disjoint_left.mp hDisj12
            (List.mem_toFinset.mpr hzb) (List.mem_toFinset.mpr (List.head_mem h₂))
        · exact Finset.disjoint_left.mp hDisj12
            (List.mem_toFinset.mpr hza) (List.mem_toFinset.mpr (List.head_mem h₂))
      have hCost₂ : IsCostOnePath c L₂ := by
        refine ⟨h₂, hnd_app.2.1, fun e he₂ => ?_⟩
        have heQ : e ∈ openChainEdges Q := by
          rw [hQ_split]
          cases L₂ with
          | nil => exact absurd rfl h₂
          | cons b₂ tl₂ =>
            rw [openChainEdges_append_cons L₁ h₁ b₂ tl₂]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ he₂)
        refine hCost Q List.mem_cons_self e heQ fun es' hes' hEq => ?_
        cases hes'
        obtain ⟨za, hza, zb, hzb, he_zz⟩ := openChainEdges_endpoints_in_list L₂ he₂
        have hEqS : s(za, zb) = s(L₁.getLast h₁, L₂.head h₂) := he_zz.symm.trans (hEq.trans hbr.symm)
        rcases Sym2.eq_iff.mp hEqS with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Finset.disjoint_left.mp hDisj12
            (List.mem_toFinset.mpr (List.getLast_mem h₁)) (List.mem_toFinset.mpr hza)
        · exact Finset.disjoint_left.mp hDisj12
            (List.mem_toFinset.mpr (List.getLast_mem h₁)) (List.mem_toFinset.mpr hzb)
      let pcQ := ((PathCover.single hCost₁).disjointUnion hDisj12 (PathCover.single hCost₂)).castSet
        (by rw [← List.toFinset_append, ← hQ_split])
      let pcAll := (pcQ.disjointUnion hDisjQRest pcRest).castSet rfl
      have hhdQ : Q.head hQne = L₁.head h₁ := by
        have : (L₁ ++ L₂).head (by rw [← hQ_split]; exact hQne) = L₁.head h₁ :=
          head_append_left L₁ L₂ h₁
        simpa [hQ_split] using this
      have hltQ : Q.getLast hQne = L₂.getLast h₂ := by
        have : (L₁ ++ L₂).getLast (by rw [← hQ_split]; exact hQne) = L₂.getLast h₂ :=
          getLast_append_right L₁ L₂ h₂
        simpa [hQ_split] using this
      refine ⟨pcAll, ?_, ?_, ?_⟩
      · have hlenAll : pcAll.paths.length = 2 + pcRest.paths.length := by
          simp [pcAll, pcQ, PathCover.castSet, PathCover.disjointUnion, PathCover.single]
          omega
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hRestLen
        simp only [hlenAll, List.length_cons, Option.isSome_some, ↓reduceIte]
        omega
      · intro u hu ⟨R, hR, hRne, huEnd⟩
        rcases List.mem_cons.mp hR with rfl | hRr
        · rcases huEnd with h1 | h2
          · refine ⟨L₁, ?_, h₁, Or.inl (h1.trans hhdQ)⟩
            simp [pcAll, pcQ, PathCover.castSet, PathCover.disjointUnion, PathCover.single]
          · refine ⟨L₂, ?_, h₂, Or.inr (h2.trans hltQ)⟩
            simp [pcAll, pcQ, PathCover.castSet, PathCover.disjointUnion, PathCover.single]
        · obtain ⟨P, hP, hPne, hPend⟩ := hRestEx u hu ⟨R, hRr, hRne, huEnd⟩
          refine ⟨P, ?_, hPne, hPend⟩
          simp [pcAll, pcQ, PathCover.castSet, PathCover.disjointUnion, hP]
      · intro u hu P hP huP
        have hP_cases : P = L₁ ∨ P = L₂ ∨ P ∈ pcRest.paths := by
          simpa [pcAll, pcQ, PathCover.castSet, PathCover.disjointUnion, PathCover.single] using hP
        rcases hP_cases with rfl | rfl | hPrest
        · have huQ : u ∈ Q := hQ_split ▸ List.mem_append_left L₂ huP
          obtain ⟨_, huEndQ⟩ := hOnlyEnds u hu Q List.mem_cons_self huQ
          rcases huEndQ with h1 | h2
          · exact ⟨h₁, Or.inl (h1.trans hhdQ)⟩
          · exfalso
            exact Finset.disjoint_left.mp hDisj12
              (List.mem_toFinset.mpr huP)
              (List.mem_toFinset.mpr ((h2.trans hltQ) ▸ List.getLast_mem h₂))
        · have huQ : u ∈ Q := hQ_split ▸ List.mem_append_right L₁ huP
          obtain ⟨_, huEndQ⟩ := hOnlyEnds u hu Q List.mem_cons_self huQ
          rcases huEndQ with h1 | h2
          · exfalso
            exact Finset.disjoint_left.mp hDisj12
              (List.mem_toFinset.mpr ((h1.trans hhdQ) ▸ List.head_mem h₁))
              (List.mem_toFinset.mpr huP)
          · exact ⟨h₂, Or.inr (h2.trans hltQ)⟩
        · exact hRestOnly u hu P hPrest huP
    · -- e_star does not hit openChainEdges Q: Q itself is a single IsCostOnePath!
      have hCostQ : IsCostOnePath c Q := by
        refine ⟨hQne, hQnd, fun e heQ => hCost Q List.mem_cons_self e heQ fun es hes hEq => ?_⟩
        exact hhit ⟨es, hes, hEq ▸ heQ⟩
      obtain ⟨pcRest, hRestLen, hRestEx, hRestOnly⟩ :=
        build_onePaths_pathCover U e_star rest
          (fun R hR => hLenNd R (List.mem_cons_of_mem Q hR))
          hPw_rest
          (fun R hR => hCost R (List.mem_cons_of_mem Q hR))
          (fun u hu R hR huR => hOnlyEnds u hu R (List.mem_cons_of_mem Q hR) huR)
      let pcAll := ((PathCover.single hCostQ).disjointUnion hDisjQRest pcRest).castSet rfl
      refine ⟨pcAll, ?_, ?_, ?_⟩
      · have hlenAll : pcAll.paths.length = 1 + pcRest.paths.length := by
          simp [pcAll, PathCover.castSet, PathCover.disjointUnion, PathCover.single]
          omega
        simp only [hlenAll, List.length_cons]
        omega
      · intro u hu ⟨R, hR, hRne, huEnd⟩
        rcases List.mem_cons.mp hR with hRQ | hRr
        · subst hRQ
          refine ⟨R, ?_, hRne, huEnd⟩
          simp [pcAll, PathCover.castSet, PathCover.disjointUnion, PathCover.single]
        · obtain ⟨P, hP, hPne, hPend⟩ := hRestEx u hu ⟨R, hRr, hRne, huEnd⟩
          refine ⟨P, ?_, hPne, hPend⟩
          simp [pcAll, PathCover.castSet, PathCover.disjointUnion, hP]
      · intro u hu P hP huP
        have hP_cases : P = Q ∨ P ∈ pcRest.paths := by
          simpa [pcAll, PathCover.castSet, PathCover.disjointUnion, PathCover.single] using hP
        rcases hP_cases with hPQ | hPrest
        · subst hPQ; exact hOnlyEnds u hu P List.mem_cons_self huP
        · exact hRestOnly u hu P hPrest huP


private def oddCycleVertSum {N : ℕ} : List (SimpleCycle N) → ℕ
  | [] => 0
  | A :: rest => A.len + oddCycleVertSum rest

private noncomputable def cycleListUnion {N : ℕ} : List (SimpleCycle N) → Finset (Fin N)
  | [] => ∅
  | A :: rest => A.vertFinset ∪ cycleListUnion rest

private lemma mem_cycleListUnion_iff {N : ℕ} (v : Fin N) :
    ∀ (cs : List (SimpleCycle N)), v ∈ cycleListUnion cs ↔ ∃ C ∈ cs, v ∈ C.vertFinset
  | [] => by simp [cycleListUnion]
  | A :: rest => by simp [cycleListUnion, mem_cycleListUnion_iff v rest]

private lemma card_cycleListUnion {N : ℕ} :
    ∀ (cs : List (SimpleCycle N)),
      cs.Pairwise (fun A B => Disjoint A.vertFinset B.vertFinset) →
      (cycleListUnion cs).card = oddCycleVertSum cs
  | [], _ => by simp [cycleListUnion, oddCycleVertSum]
  | A :: rest, hPw => by
    rcases List.pairwise_cons.mp hPw with ⟨hA_disj, hPw_rest⟩
    have hDisjU : Disjoint A.vertFinset (cycleListUnion rest) := by
      refine Finset.disjoint_left.mpr fun z hzA hzR => ?_
      obtain ⟨B, hB, hzB⟩ := (mem_cycleListUnion_iff z rest).mp hzR
      exact Finset.disjoint_left.mp (hA_disj B hB) hzA hzB
    simp only [cycleListUnion, oddCycleVertSum, Finset.card_union_of_disjoint hDisjU,
      SimpleCycle.card_vertFinset, card_cycleListUnion rest hPw_rest]

/-- Iterates `greedy_oddCycle_merge` (and `greedy_path_merge` on at most one cycle hit by
`e_star`) across all odd `1/2`-cycles, yielding
`3 * pc'.paths.length + oddCycleVertSum oddCycles ≤ 3 * pc.paths.length + (if e_star.isSome then 2 else 0)`. -/
private lemma iterate_oddCycle_merge {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (e_star : Option (Sym2 (Fin N))) :
    ∀ (oddCycles : List (SimpleCycle N)) {pc : PathCover c S} {U : Finset (Fin N)},
      (∀ A ∈ oddCycles, A.len % 2 = 1) →
      oddCycles.Pairwise (fun A B => Disjoint A.vertFinset B.vertFinset) →
      (∀ A ∈ oddCycles, A.vertFinset ⊆ U) →
      (∀ A ∈ oddCycles, ∀ i : Fin A.len,
        (∀ es, e_star = some es → A.edge i ≠ es) → c (A.edge i) = 1) →
      IsEndpointSet pc U →
      ∃ pc' : PathCover c S,
        3 * pc'.paths.length + oddCycleVertSum oddCycles ≤
          3 * pc.paths.length + (if e_star.isSome then 2 else 0)
  | [], pc, _, _, _, _, _, _ =>
    ⟨pc, by simp [oddCycleVertSum]⟩
  | A :: rest, pc, U, hOdd, hPw, hSubU, hCost, hEnd => by
    classical
    rcases List.pairwise_cons.mp hPw with ⟨hA_disj, hPw_rest⟩
    have hA_sub : A.vertFinset ⊆ U := hSubU A List.mem_cons_self
    have hRest_sub : ∀ B ∈ rest, B.vertFinset ⊆ U \ A.vertFinset := by
      intro B hB
      refine Finset.subset_sdiff.mpr ⟨hSubU B (List.mem_cons_of_mem A hB), ?_⟩
      exact (hA_disj B hB).symm
    by_cases hhit : ∃ (es : Sym2 (Fin N)) (i₀ : Fin A.len), e_star = some es ∧ A.edge i₀ = es
    · rcases hhit with ⟨es, i₀, hes_eq, hi₀⟩
      subst hes_eq
      have hRestClean : ∀ B ∈ rest, ∀ j : Fin B.len,
          (∀ es' : Sym2 (Fin N), (none : Option (Sym2 (Fin N))) = some es' → B.edge j ≠ es') →
          c (B.edge j) = 1 := by
        intro B hB j _
        refine hCost B (List.mem_cons_of_mem A hB) j fun es' hes' hEq => ?_
        cases hes'
        have hEqS : s(B.verts j, B.verts (B.next j)) = s(A.verts i₀, A.verts (A.next i₀)) :=
          hEq.trans hi₀.symm
        rcases Sym2.eq_iff.mp hEqS with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Finset.disjoint_left.mp (hA_disj B hB)
            (h1 ▸ (mem_image.mpr ⟨i₀, mem_univ _, rfl⟩ : A.verts i₀ ∈ A.vertFinset))
            (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
        · exact Finset.disjoint_left.mp (hA_disj B hB)
            (h1 ▸ (mem_image.mpr ⟨A.next i₀, mem_univ _, rfl⟩ : A.verts (A.next i₀) ∈ A.vertFinset))
            (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
      have hcA_other : ∀ i : Fin A.len, i ≠ i₀ → c (A.edge i) = 1 := by
        intro i hi
        refine hCost A List.mem_cons_self i fun es' hes' hEq => ?_
        cases hes'
        exact hi (A.edge_injective (hEq.trans hi₀.symm))
      obtain ⟨L, hL_cost, hL_len, hL_fs⟩ := A.openAt i₀ hcA_other
      obtain ⟨pc₁, hEnd₁, hMerge₁⟩ := greedy_path_merge L hL_cost.2.1 hL_cost.2.2
        (hL_fs ▸ hA_sub) hEnd
      rw [hL_fs] at hEnd₁
      obtain ⟨pc', hRestBd⟩ := iterate_oddCycle_merge none rest
        (fun B hB => hOdd B (List.mem_cons_of_mem A hB))
        hPw_rest hRest_sub hRestClean hEnd₁
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hRestBd
      refine ⟨pc', ?_⟩
      simp only [oddCycleVertSum, Option.isSome_some, ↓reduceIte]
      omega
    · have hcA : ∀ i : Fin A.len, c (A.edge i) = 1 := by
        intro i
        refine hCost A List.mem_cons_self i fun es hes hEq => ?_
        exact hhit ⟨es, i, hes, hEq⟩
      obtain ⟨pc₁, hEnd₁, hMerge₁⟩ := greedy_oddCycle_merge A
        (hOdd A List.mem_cons_self) hcA hA_sub hEnd
      obtain ⟨pc', hRestBd⟩ := iterate_oddCycle_merge e_star rest
        (fun B hB => hOdd B (List.mem_cons_of_mem A hB))
        hPw_rest hRest_sub
        (fun B hB => hCost B (List.mem_cons_of_mem A hB))
        hEnd₁
      refine ⟨pc', ?_⟩
      simp only [oddCycleVertSum]
      omega

/-- Splits `intCycles` (with at most one non-cost-`1` edge `e_star`) into a pairwise-disjoint list
of pure cost-`1` cycles `pureList` and an optional single opened path `pc_bad` covering `V_bad`. -/
private lemma split_intCycles {N : ℕ} {c : Sym2 (Fin N) → ℝ} (e_star : Option (Sym2 (Fin N))) :
    ∀ (intCycles : List (SimpleCycle N)),
      intCycles.Pairwise (fun A B => Disjoint A.vertFinset B.vertFinset) →
      (∀ C ∈ intCycles, ∀ i : Fin C.len,
        (∀ es, e_star = some es → C.edge i ≠ es) → c (C.edge i) = 1) →
      ∃ (pureList : List (PureCycle c)) (V_bad : Finset (Fin N)) (pc_bad : PathCover c V_bad),
        pureList.Pairwise (fun P Q => Disjoint P.verts.toFinset Q.verts.toFinset) ∧
        (∀ P ∈ pureList, Disjoint P.verts.toFinset V_bad) ∧
        V_bad ⊆ cycleListUnion intCycles ∧
        (∀ P ∈ pureList, P.verts.toFinset ⊆ cycleListUnion intCycles) ∧
        (∀ v ∈ cycleListUnion intCycles, v ∈ V_bad ∨ ∃ P ∈ pureList, v ∈ P.verts) ∧
        pc_bad.paths.length ≤ (if e_star.isSome then 1 else 0) ∧
        3 * pc_bad.paths.length ≤ V_bad.card
  | [], _, _ => by
    refine ⟨[], ∅, PathCover.empty c, List.Pairwise.nil, by simp, Subset.refl _, by simp,
      by simp [cycleListUnion], by simp [PathCover.empty], by simp [PathCover.empty]⟩
  | C :: rest, hPw, hCost => by
    classical
    rcases List.pairwise_cons.mp hPw with ⟨hC_disj, hPw_rest⟩
    have hDisjCRest : Disjoint C.vertFinset (cycleListUnion rest) := by
      refine Finset.disjoint_left.mpr fun z hzC hzR => ?_
      obtain ⟨B, hB, hzB⟩ := (mem_cycleListUnion_iff z rest).mp hzR
      exact Finset.disjoint_left.mp (hC_disj B hB) hzC hzB
    by_cases hhit : ∃ (es : Sym2 (Fin N)) (i₀ : Fin C.len), e_star = some es ∧ C.edge i₀ = es
    · rcases hhit with ⟨es, i₀, hes_eq, hi₀⟩
      subst hes_eq
      have hRestClean : ∀ B ∈ rest, ∀ j : Fin B.len,
          (∀ es' : Sym2 (Fin N), (none : Option (Sym2 (Fin N))) = some es' → B.edge j ≠ es') →
          c (B.edge j) = 1 := by
        intro B hB j _
        refine hCost B (List.mem_cons_of_mem C hB) j fun es' hes' hEq => ?_
        cases hes'
        have hEqS : s(B.verts j, B.verts (B.next j)) = s(C.verts i₀, C.verts (C.next i₀)) :=
          hEq.trans hi₀.symm
        rcases Sym2.eq_iff.mp hEqS with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Finset.disjoint_left.mp (hC_disj B hB)
            (h1 ▸ (mem_image.mpr ⟨i₀, mem_univ _, rfl⟩ : C.verts i₀ ∈ C.vertFinset))
            (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
        · exact Finset.disjoint_left.mp (hC_disj B hB)
            (h1 ▸ (mem_image.mpr ⟨C.next i₀, mem_univ _, rfl⟩ : C.verts (C.next i₀) ∈ C.vertFinset))
            (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
      obtain ⟨pureRest, V_bad_r, pc_bad_r, hPwPR, _, hVbSub, hPSub, hCovR, hLenR, _⟩ :=
        split_intCycles none rest hPw_rest hRestClean
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.le_zero] at hLenR
      have hVbr_empty : V_bad_r = ∅ := by
        rw [← pc_bad_r.union_eq, List.eq_nil_of_length_eq_zero hLenR]; rfl
      have hcC_other : ∀ i : Fin C.len, i ≠ i₀ → c (C.edge i) = 1 := by
        intro i hi
        refine hCost C List.mem_cons_self i fun es' hes' hEq => ?_
        cases hes'
        exact hi (C.edge_injective (hEq.trans hi₀.symm))
      obtain ⟨L, hL_cost, hL_len, hL_fs⟩ := C.openAt i₀ hcC_other
      let pc_bad : PathCover c C.vertFinset := (PathCover.single hL_cost).castSet hL_fs
      refine ⟨pureRest, C.vertFinset, pc_bad, hPwPR, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro P hP
        exact (Finset.disjoint_of_subset_right (hPSub P hP) hDisjCRest).symm
      · exact subset_union_left
      · intro P hP; exact (hPSub P hP).trans subset_union_right
      · intro v hv
        rcases mem_union.mp hv with hvC | hvR
        · exact Or.inl hvC
        · rcases hCovR v hvR with hvbr | hP
          · rw [hVbr_empty] at hvbr; simp at hvbr
          · exact Or.inr hP
      · simp [pc_bad, PathCover.castSet, PathCover.single]
      · simp only [pc_bad, PathCover.castSet, PathCover.single, List.length_singleton,
          SimpleCycle.card_vertFinset, mul_one]
        exact C.len_ge_three
    · have hcC : ∀ i : Fin C.len, c (C.edge i) = 1 := by
        intro i
        refine hCost C List.mem_cons_self i fun es hes hEq => ?_
        exact hhit ⟨es, i, hes, hEq⟩
      obtain ⟨P₀, hP₀_fs⟩ := C.toPureCycle hcC
      obtain ⟨pureRest, V_bad, pc_bad, hPwPR, hPDisjVb, hVbSub, hPSub, hCovR, hLenR, h3R⟩ :=
        split_intCycles e_star rest hPw_rest
          (fun B hB => hCost B (List.mem_cons_of_mem C hB))
      refine ⟨P₀ :: pureRest, V_bad, pc_bad, ?_, ?_, ?_, ?_, ?_, hLenR, h3R⟩
      · refine List.pairwise_cons.mpr ⟨fun Q hQ => ?_, hPwPR⟩
        rw [hP₀_fs]
        exact Finset.disjoint_of_subset_right (hPSub Q hQ) hDisjCRest
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hPr
        · rw [hP₀_fs]
          exact Finset.disjoint_of_subset_right hVbSub hDisjCRest
        · exact hPDisjVb P hPr
      · exact hVbSub.trans subset_union_right
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hPr
        · rw [hP₀_fs]; exact subset_union_left
        · exact (hPSub P hPr).trans subset_union_right
      · intro v hv
        rcases mem_union.mp hv with hvC | hvR
        · exact Or.inr ⟨P₀, List.mem_cons_self, List.mem_toFinset.mp (hP₀_fs ▸ hvC)⟩
        · rcases hCovR v hvR with hvVb | ⟨P, hP, hvP⟩
          · exact Or.inl hvVb
          · exact Or.inr ⟨P, List.mem_cons_of_mem P₀ hP, hvP⟩

/-- Main structural decomposition of any `x ∈ subtourLP N` (`3 ≤ N`, `N ≤ lpCost c x < N + 1`)
under a symmetric `(1,2)`-metric `c`: produces pairwise vertex-disjoint pure cost-`1` cycles
`C : Fin m → PureCycle c` and a cost-`1` `PathCover c V_np` of the complement `V_np` satisfying
one of the three exact partial-tour bounds (Case A: `0` cost-`2` edges; Case B: `1` cost-`2` edge
on an integer or odd cycle; Case C: `1` cost-`2` edge on a maximal `1`-path with `9 ≤ V_np.card`). -/
theorem exists_nonpure_and_pureCycles {N : ℕ} (hN : 3 ≤ N)
    {c x : Sym2 (Fin N) → ℝ} (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP N)
    (hlo : (N : ℝ) ≤ lpCost c x) (hhi : lpCost c x < (N : ℝ) + 1) :
    ∃ (m : ℕ) (C : Fin m → PureCycle c) (V_np : Finset (Fin N)) (pc_np : PathCover c V_np),
      (∀ i j : Fin m, i ≠ j → Disjoint (C i).verts.toFinset (C j).verts.toFinset) ∧
      (∀ i : Fin m, Disjoint (C i).verts.toFinset V_np) ∧
      (∀ v : Fin N, v ∈ V_np ∨ ∃ i : Fin m, v ∈ (C i).verts) ∧
      ((9 * pc_np.paths.length ≤ V_np.card ∧ (N : ℝ) ≤ lpCost c x) ∨
       (9 * pc_np.paths.length ≤ V_np.card + 6 ∧ (N : ℝ) + (1 : ℝ) / 2 ≤ lpCost c x) ∨
       (9 * pc_np.paths.length ≤ V_np.card + 9 ∧ 9 ≤ V_np.card ∧
        (N : ℝ) + (1 : ℝ) / 2 ≤ lpCost c x)) := by
  classical
  obtain ⟨y, oddCycles, hHI, hNoSingle, hCostCase⟩ :=
    exists_canonical_halfIntegral_f2m hN hc hx hlo hhi
  obtain ⟨onePaths, intCycles, hPs, hPwPs, hTwoLen, hFEnds, hFOnlyEnds, hThreeLen,
      hPwCycs, hCycs, hCov⟩ := decompose_canonical_oneEdges hHI hNoSingle
  -- Useful facts about `oddCycles` and `fracVerts y`
  have hOddVertUnion : cycleListUnion oddCycles = fracVerts y := by
    ext v
    rw [mem_cycleListUnion_iff, mem_fracVerts_iff_exists_oddCycle hHI]
  have hOddVertSum : oddCycleVertSum oddCycles = (fracVerts y).card := by
    rw [← hOddVertUnion, card_cycleListUnion oddCycles hHI.2.2.1]
  have hOneSubSupp : oneEdges y ⊆ suppEdges y := by
    intro e he
    simp only [oneEdges, suppEdges, mem_filter] at he ⊢
    exact ⟨he.1, by linarith⟩
  have hFracSubSupp : fracEdges y ⊆ suppEdges y := by
    intro e he
    simp only [fracEdges, suppEdges, mem_filter] at he ⊢
    exact ⟨he.1, he.2.1⟩
  have hS2_mem : ∀ e ∈ suppEdges y, e ∉ (suppEdges y).filter (fun e => c e = 2) → c e = 1 := by
    intro e he hnot
    have heE : e ∈ edgeFinset N := (mem_filter.mp he).1
    rcases hc.2 e heE with h1 | h2
    · exact h1
    · exfalso; exact hnot (mem_filter.mpr ⟨he, h2⟩)
  let S₂ := (suppEdges y).filter fun e => c e = 2
  have hS2_le1 : S₂.card ≤ 1 := by
    rcases hCostCase with ⟨h0, _⟩ | ⟨h1, _⟩
    · have h0' : S₂.card = 0 := by convert h0
      omega
    · convert h1
  -- Helper packaging `(pc_frac', pureList, V_bad, pc_bad)` into the theorem's output
  have mkOut :
      ∀ (pc_frac' : PathCover c (pathListUnion onePaths))
        (pureList : List (PureCycle c)) (V_bad : Finset (Fin N)) (pc_bad : PathCover c V_bad),
        pureList.Pairwise (fun P Q => Disjoint P.verts.toFinset Q.verts.toFinset) →
        (∀ P ∈ pureList, Disjoint P.verts.toFinset V_bad) →
        V_bad ⊆ cycleListUnion intCycles →
        (∀ P ∈ pureList, P.verts.toFinset ⊆ cycleListUnion intCycles) →
        (∀ v ∈ cycleListUnion intCycles, v ∈ V_bad ∨ ∃ P ∈ pureList, v ∈ P.verts) →
        ((9 * (pc_frac'.paths.length + pc_bad.paths.length) ≤
            (pathListUnion onePaths).card + V_bad.card ∧ (N : ℝ) ≤ lpCost c x) ∨
         (9 * (pc_frac'.paths.length + pc_bad.paths.length) ≤
            (pathListUnion onePaths).card + V_bad.card + 6 ∧
          (N : ℝ) + (1 : ℝ) / 2 ≤ lpCost c x) ∨
         (9 * (pc_frac'.paths.length + pc_bad.paths.length) ≤
            (pathListUnion onePaths).card + V_bad.card + 9 ∧
          9 ≤ (pathListUnion onePaths).card + V_bad.card ∧
          (N : ℝ) + (1 : ℝ) / 2 ≤ lpCost c x)) →
        ∃ (m : ℕ) (C : Fin m → PureCycle c) (V_np : Finset (Fin N)) (pc_np : PathCover c V_np),
          (∀ i j : Fin m, i ≠ j → Disjoint (C i).verts.toFinset (C j).verts.toFinset) ∧
          (∀ i : Fin m, Disjoint (C i).verts.toFinset V_np) ∧
          (∀ v : Fin N, v ∈ V_np ∨ ∃ i : Fin m, v ∈ (C i).verts) ∧
          ((9 * pc_np.paths.length ≤ V_np.card ∧ (N : ℝ) ≤ lpCost c x) ∨
           (9 * pc_np.paths.length ≤ V_np.card + 6 ∧ (N : ℝ) + (1 : ℝ) / 2 ≤ lpCost c x) ∨
           (9 * pc_np.paths.length ≤ V_np.card + 9 ∧ 9 ≤ V_np.card ∧
            (N : ℝ) + (1 : ℝ) / 2 ≤ lpCost c x)) := by
    intro pc_frac' pureList V_bad pc_bad hPwP hPDisjVb hVbSub hPSub hCovIC hBd
    have hDisjIntOne : Disjoint (cycleListUnion intCycles) (pathListUnion onePaths) := by
      refine Finset.disjoint_left.mpr fun z hzI hzO => ?_
      obtain ⟨C, hC, hzC⟩ := (mem_cycleListUnion_iff z intCycles).mp hzI
      exact Finset.disjoint_left.mp (hCycs C hC).2 hzC hzO
    have hDisjFracBad : Disjoint (pathListUnion onePaths) V_bad :=
      (Finset.disjoint_of_subset_left hVbSub hDisjIntOne).symm
    let V_np := pathListUnion onePaths ∪ V_bad
    let pc_np : PathCover c V_np := pc_frac'.disjointUnion hDisjFracBad pc_bad
    have hLenNp : pc_np.paths.length = pc_frac'.paths.length + pc_bad.paths.length := by
      simp [pc_np, PathCover.disjointUnion]
    have hCardNp : V_np.card = (pathListUnion onePaths).card + V_bad.card :=
      Finset.card_union_of_disjoint hDisjFracBad
    refine ⟨pureList.length, fun i => pureList[i.1]'i.2, V_np, pc_np, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hPwP i.1 j.1 i.2 j.2 hlt
      · exact (List.pairwise_iff_getElem.mp hPwP j.1 i.1 j.2 i.2 hgt).symm
    · intro i
      have hPi : pureList[i.1]'i.2 ∈ pureList := List.getElem_mem i.2
      exact Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_of_subset_left (hPSub _ hPi) hDisjIntOne, hPDisjVb _ hPi⟩
    · intro v
      rcases hCov v with hvO | ⟨C, hC, hvC⟩
      · exact Or.inl (mem_union_left _ hvO)
      · have hvI : v ∈ cycleListUnion intCycles := (mem_cycleListUnion_iff v intCycles).mpr ⟨C, hC, hvC⟩
        rcases hCovIC v hvI with hvVb | ⟨P, hP, hvP⟩
        · exact Or.inl (mem_union_right _ hvVb)
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hP
          exact Or.inr ⟨⟨k, hk⟩, hvP⟩
    · rw [hLenNp, hCardNp]; exact hBd
  -- Case split on whether S₂ = ∅ or S₂ = {es}
  by_cases hS2_empty : S₂ = ∅
  · -- Case A: S₂ = ∅, every edge in suppEdges y has cost 1!
    have hAll1 : ∀ e ∈ suppEdges y, c e = 1 := fun e he => hS2_mem e he (by simp [S₂, hS2_empty])
    obtain ⟨pc₀, hpc₀_len, hpc₀_ex, hpc₀_only⟩ :=
      build_onePaths_pathCover (fracVerts y) none onePaths
        (fun Q hQ => ⟨(hPs Q hQ).1, (hPs Q hQ).2.1⟩) hPwPs
        (fun Q hQ e he _ => hAll1 e (hOneSubSupp ((hPs Q hQ).2.2 e he))) hFOnlyEnds
    have hEnd₀ : IsEndpointSet pc₀ (fracVerts y) :=
      ⟨fun u hu => hpc₀_ex u hu (hFEnds u hu), hpc₀_only⟩
    obtain ⟨pc_frac', hMergeBd⟩ := iterate_oddCycle_merge none oddCycles
      hHI.2.1 hHI.2.2.1
      (fun A hA v hv => (mem_fracVerts_iff_exists_oddCycle hHI v).mpr ⟨A, hA, hv⟩)
      (fun A hA i _ => hAll1 (A.edge i) (hFracSubSupp (hHI.2.2.2.1 A hA (mem_image.mpr ⟨i, mem_univ _, rfl⟩))))
      hEnd₀
    obtain ⟨pureList, V_bad, pc_bad, hPwP, hPDisjVb, hVbSub, hPSub, hCovIC, hBadLen, _⟩ :=
      split_intCycles none intCycles hPwCycs
        (fun C hC i _ => hAll1 (C.edge i) (hOneSubSupp ((hCycs C hC).1 (mem_image.mpr ⟨i, mem_univ _, rfl⟩))))
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpc₀_len hMergeBd
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.le_zero] at hBadLen
    refine mkOut pc_frac' pureList V_bad pc_bad hPwP hPDisjVb hVbSub hPSub hCovIC ?_
    left
    refine ⟨?_, hlo⟩
    rw [hOddVertSum, ← hTwoLen] at hMergeBd
    omega
  · -- S₂ is nonempty with card ≤ 1, so S₂ = {es} and N + 1/2 ≤ lpCost c x
    have hHalf : (N : ℝ) + (1 : ℝ) / 2 ≤ lpCost c x := by
      rcases hCostCase with ⟨h0, _⟩ | ⟨_, hhalf⟩
      · exfalso; exact hS2_empty (Finset.card_eq_zero.mp h0)
      · exact hhalf
    have hS2_card1 : S₂.card = 1 := by
      have hpos : 0 < S₂.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS2_empty)
      omega
    obtain ⟨es, hS2_eq⟩ := Finset.card_eq_one.mp hS2_card1
    have hOther1 : ∀ e ∈ suppEdges y, e ≠ es → c e = 1 := by
      intro e he hne
      refine hS2_mem e he ?_
      change e ∉ S₂
      rw [hS2_eq, Finset.mem_singleton]
      exact hne
    -- Sub-split on where `es` lies: (1) on `onePaths`, (2) on `oddCycles`, or (3) on `intCycles` (or unused).
    by_cases hOnPaths : ∃ Q ∈ onePaths, es ∈ openChainEdges Q
    · -- Case C: es lies on a maximal 1-path Q* ∈ onePaths!
      -- Then es ∈ oneEdges y, so es ∉ fracEdges y (hence not on any oddCycle), and disjoint from intCycles!
      obtain ⟨Q₀, hQ₀, hes_Q₀⟩ := hOnPaths
      have hes_one : es ∈ oneEdges y := (hPs Q₀ hQ₀).2.2 es hes_Q₀
      have hes_not_frac : es ∉ fracEdges y := by
        intro hfr
        have h1 : y es = 1 := (mem_filter.mp hes_one).2
        have hlt : y es < 1 := (mem_filter.mp hfr).2.2
        linarith
      have hes_not_int : ∀ C ∈ intCycles, ∀ i : Fin C.len, C.edge i ≠ es := by
        intro C hC i hEq
        obtain ⟨xa, hxaQ, xb, hxbQ, hes_ab⟩ := openChainEdges_endpoints_in_list Q₀ hes_Q₀
        have hEqS : s(C.verts i, C.verts (C.next i)) = s(xa, xb) := hEq.trans hes_ab
        have hDisjCO : Disjoint C.vertFinset (pathListUnion onePaths) := (hCycs C hC).2
        rcases Sym2.eq_iff.mp hEqS with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Finset.disjoint_left.mp hDisjCO
            (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
            ((mem_pathListUnion_iff _ onePaths).mpr ⟨Q₀, hQ₀, List.mem_toFinset.mpr (h1 ▸ hxaQ)⟩)
        · exact Finset.disjoint_left.mp hDisjCO
            (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
            ((mem_pathListUnion_iff _ onePaths).mpr ⟨Q₀, hQ₀, List.mem_toFinset.mpr (h1 ▸ hxbQ)⟩)
      obtain ⟨pc₀, hpc₀_len, hpc₀_ex, hpc₀_only⟩ :=
        build_onePaths_pathCover (fracVerts y) (some es) onePaths
          (fun Q hQ => ⟨(hPs Q hQ).1, (hPs Q hQ).2.1⟩) hPwPs
          (fun Q hQ e he hne => hOther1 e (hOneSubSupp ((hPs Q hQ).2.2 e he)) (hne es rfl))
          hFOnlyEnds
      have hEnd₀ : IsEndpointSet pc₀ (fracVerts y) :=
        ⟨fun u hu => hpc₀_ex u hu (hFEnds u hu), hpc₀_only⟩
      obtain ⟨pc_frac', hMergeBd⟩ := iterate_oddCycle_merge none oddCycles
        hHI.2.1 hHI.2.2.1
        (fun A hA v hv => (mem_fracVerts_iff_exists_oddCycle hHI v).mpr ⟨A, hA, hv⟩)
        (fun A hA i _ => hOther1 (A.edge i)
          (hFracSubSupp (hHI.2.2.2.1 A hA (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
          fun hEq => hes_not_frac (hEq ▸ hHI.2.2.2.1 A hA (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
        hEnd₀
      obtain ⟨pureList, V_bad, pc_bad, hPwP, hPDisjVb, hVbSub, hPSub, hCovIC, hBadLen, _⟩ :=
        split_intCycles none intCycles hPwCycs
          (fun C hC i _ => hOther1 (C.edge i)
            (hOneSubSupp ((hCycs C hC).1 (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
            (hes_not_int C hC i))
      simp only [Option.isSome_some, ↓reduceIte] at hpc₀_len
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hMergeBd
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.le_zero] at hBadLen
      -- Prove 9 ≤ (pathListUnion onePaths).card: since Q₀ ∈ onePaths, onePaths.length ≥ 1,
      -- so oddCycleVertSum oddCycles = 2 * onePaths.length ≥ 2; since each A ∈ oddCycles has odd
      -- length ≥ 3, oddCycles cannot have length 0 or 1, hence oddCycleVertSum ≥ 6, so onePaths.length ≥ 3!
      have hOnePos : 0 < onePaths.length := List.length_pos_of_mem hQ₀
      have hSixLe : 6 ≤ oddCycleVertSum oddCycles := by
        cases oddCycles with
        | nil =>
          simp only [oddCycleVertSum] at hOddVertSum
          omega
        | cons A rest =>
          cases rest with
          | nil =>
            have hAodd : A.len % 2 = 1 := hHI.2.1 A List.mem_cons_self
            simp only [oddCycleVertSum, Nat.add_zero] at hOddVertSum
            omega
          | cons B rest' =>
            have hA3 : 3 ≤ A.len := A.len_ge_three
            have hB3 : 3 ≤ B.len := B.len_ge_three
            simp only [oddCycleVertSum]
            omega
      refine mkOut pc_frac' pureList V_bad pc_bad hPwP hPDisjVb hVbSub hPSub hCovIC ?_
      right; right
      rw [hOddVertSum, ← hTwoLen] at hMergeBd
      refine ⟨by omega, by omega, hHalf⟩
    · -- es does NOT lie on `onePaths`: either es ∈ fracEdges y (Case B on oddCycles) or es ∉ fracEdges y (Case B on intCycles).
      obtain ⟨pc₀, hpc₀_len, hpc₀_ex, hpc₀_only⟩ :=
        build_onePaths_pathCover (fracVerts y) none onePaths
          (fun Q hQ => ⟨(hPs Q hQ).1, (hPs Q hQ).2.1⟩) hPwPs
          (fun Q hQ e he _ => hOther1 e (hOneSubSupp ((hPs Q hQ).2.2 e he))
            fun hEq => hOnPaths ⟨Q, hQ, hEq ▸ he⟩)
          hFOnlyEnds
      have hEnd₀ : IsEndpointSet pc₀ (fracVerts y) :=
        ⟨fun u hu => hpc₀_ex u hu (hFEnds u hu), hpc₀_only⟩
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpc₀_len
      by_cases hes_frac : es ∈ fracEdges y
      · -- Case B (odd cycle): es ∈ fracEdges y, so es ∉ oneEdges y (hence intCycles are completely clean!)
        have hes_not_one : es ∉ oneEdges y := by
          intro hone
          have h1 : y es = 1 := (mem_filter.mp hone).2
          have hlt : y es < 1 := (mem_filter.mp hes_frac).2.2
          linarith
        obtain ⟨pc_frac', hMergeBd⟩ := iterate_oddCycle_merge (some es) oddCycles
          hHI.2.1 hHI.2.2.1
          (fun A hA v hv => (mem_fracVerts_iff_exists_oddCycle hHI v).mpr ⟨A, hA, hv⟩)
          (fun A hA i hne => hOther1 (A.edge i)
            (hFracSubSupp (hHI.2.2.2.1 A hA (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
            (hne es rfl))
          hEnd₀
        obtain ⟨pureList, V_bad, pc_bad, hPwP, hPDisjVb, hVbSub, hPSub, hCovIC, hBadLen, _⟩ :=
          split_intCycles none intCycles hPwCycs
            (fun C hC i _ => hOther1 (C.edge i)
              (hOneSubSupp ((hCycs C hC).1 (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
              fun hEq => hes_not_one (hEq ▸ (hCycs C hC).1 (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
        simp only [Option.isSome_some, ↓reduceIte] at hMergeBd
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.le_zero] at hBadLen
        refine mkOut pc_frac' pureList V_bad pc_bad hPwP hPDisjVb hVbSub hPSub hCovIC ?_
        right; left
        rw [hOddVertSum, ← hTwoLen] at hMergeBd
        exact ⟨by omega, hHalf⟩
      · -- Case B (intCycles or unused): es ∉ fracEdges y, so oddCycles are completely clean!
        obtain ⟨pc_frac', hMergeBd⟩ := iterate_oddCycle_merge none oddCycles
          hHI.2.1 hHI.2.2.1
          (fun A hA v hv => (mem_fracVerts_iff_exists_oddCycle hHI v).mpr ⟨A, hA, hv⟩)
          (fun A hA i _ => hOther1 (A.edge i)
            (hFracSubSupp (hHI.2.2.2.1 A hA (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
            fun hEq => hes_frac (hEq ▸ hHI.2.2.2.1 A hA (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
          hEnd₀
        obtain ⟨pureList, V_bad, pc_bad, hPwP, hPDisjVb, hVbSub, hPSub, hCovIC, hBadLen, h3Bad⟩ :=
          split_intCycles (some es) intCycles hPwCycs
            (fun C hC i hne => hOther1 (C.edge i)
              (hOneSubSupp ((hCycs C hC).1 (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
              (hne es rfl))
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hMergeBd
        simp only [Option.isSome_some, ↓reduceIte] at hBadLen
        refine mkOut pc_frac' pureList V_bad pc_bad hPwP hPDisjVb hVbSub hPSub hCovIC ?_
        right; left
        rw [hOddVertSum, ← hTwoLen] at hMergeBd
        exact ⟨by omega, hHalf⟩

end TruthMines.MetricTSPOneTwoGap
