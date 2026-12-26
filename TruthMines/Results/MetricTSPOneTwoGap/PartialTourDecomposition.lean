module

public import TruthMines.Results.MetricTSPOneTwoGap.OddCycleGreedyMerge

/-!
# Anchored `1`-Path Merging and Pure-Cycle Decomposition for `(1,2)`-TSP (`11 / 9`)

Combines:
1. Cost-preserving single-edge `1`-path canonicalization (`exists_costPreserving_canonical_f2m`),
2. `1`-edge graph decomposition (`decompose_oneEdges`), and
3. Two-phase odd-cycle / open-chain merging (`cms_phase1`, `cms_phase2`, `ocms_phase2`) under the
   endpoint-aware potentials `Phi_chain` and `E_star` from `OddCycleGreedyMerge.lean`,

to produce pairwise vertex-disjoint pure cost-`1` cycles `C : Fin m → PureCycle c` together with,
for **any** chosen anchor-target set `A_pts : Finset (Fin N)`, a vertex-disjoint cost-`1` path
cover `pc_np : PathCover c V_np` of the complement `V_np` satisfying:
- **Case A (`0` cost-`2` edges)**: `(N : ℝ) ≤ lpCost c x` and
  `E_star A_pts pc_np ∅ ≤ (V_np.card : ℤ)`;
- **Case B (`1` fractional cost-`2` edge)**: `(N : ℝ) + 1 / 2 ≤ lpCost c x` and
  `E_star A_pts pc_np ∅ ≤ (V_np.card : ℤ) + 7`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset

/-!
## Section 1: Pure Cost-`1` Cycles from `intCycles`
-/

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

private lemma SimpleCycle.toPureCycle {N : ℕ} {c : Sym2 (Fin N) → ℝ} (C : SimpleCycle N)
    (hcC : ∀ i : Fin C.len, c (C.edge i) = 1) :
    ∃ P : PureCycle c, P.verts.toFinset = C.vertFinset := by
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

private noncomputable def cycleListUnion {N : ℕ} : List (SimpleCycle N) → Finset (Fin N)
  | [] => ∅
  | A :: rest => A.vertFinset ∪ cycleListUnion rest

private lemma mem_cycleListUnion_iff {N : ℕ} (v : Fin N) :
    ∀ (cs : List (SimpleCycle N)), v ∈ cycleListUnion cs ↔ ∃ C ∈ cs, v ∈ C.vertFinset
  | [] => by simp [cycleListUnion]
  | A :: rest => by simp [cycleListUnion, mem_cycleListUnion_iff v rest]

private lemma intCycles_to_pureCycles {N : ℕ} {c : Sym2 (Fin N) → ℝ} :
    ∀ (intCycles : List (SimpleCycle N)),
      intCycles.Pairwise (fun A B => Disjoint A.vertFinset B.vertFinset) →
      (∀ C ∈ intCycles, ∀ i : Fin C.len, c (C.edge i) = 1) →
      ∃ pureList : List (PureCycle c),
        pureList.Pairwise (fun P Q => Disjoint P.verts.toFinset Q.verts.toFinset) ∧
        (∀ P ∈ pureList, P.verts.toFinset ⊆ cycleListUnion intCycles) ∧
        (∀ v ∈ cycleListUnion intCycles, ∃ P ∈ pureList, v ∈ P.verts)
  | [], _, _ => ⟨[], List.Pairwise.nil, by simp, by simp [cycleListUnion]⟩
  | C :: rest, hPw, hCost => by
    rcases List.pairwise_cons.mp hPw with ⟨hC_disj, hPw_rest⟩
    have hDisjCRest : Disjoint C.vertFinset (cycleListUnion rest) := by
      refine Finset.disjoint_left.mpr fun z hzC hzR => ?_
      obtain ⟨B, hB, hzB⟩ := (mem_cycleListUnion_iff z rest).mp hzR
      exact Finset.disjoint_left.mp (hC_disj B hB) hzC hzB
    obtain ⟨P₀, hP₀_fs⟩ := C.toPureCycle (hCost C List.mem_cons_self)
    obtain ⟨pureRest, hPwPR, hPSub, hCovR⟩ :=
      intCycles_to_pureCycles rest hPw_rest (fun B hB => hCost B (List.mem_cons_of_mem C hB))
    refine ⟨P₀ :: pureRest, ?_, ?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨fun Q hQ => ?_, hPwPR⟩
      rw [hP₀_fs]
      exact Finset.disjoint_of_subset_right (hPSub Q hQ) hDisjCRest
    · intro P hP
      rcases List.mem_cons.mp hP with rfl | hPr
      · rw [hP₀_fs]; exact subset_union_left
      · exact (hPSub P hPr).trans subset_union_right
    · intro v hv
      rcases mem_union.mp hv with hvC | hvR
      · exact ⟨P₀, List.mem_cons_self, List.mem_toFinset.mp (hP₀_fs ▸ hvC)⟩
      · obtain ⟨P, hP, hvP⟩ := hCovR v hvR
        exact ⟨P, List.mem_cons_of_mem P₀ hP, hvP⟩

/-!
## Section 2: Phase-1 / Phase-2 Invariants and Monotonicity Helpers
-/

private def ActiveShortSafe {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (OddSet EvenSet U : Finset (Fin N)) (pc : PathCover c S) : Prop :=
  ∀ P ∈ pc.paths, ∀ hP : P ≠ [],
    P.length = 2 → P.head hP ∈ U → P.getLast hP ∈ U →
    P.head hP ∉ OddSet ∧ P.getLast hP ∉ OddSet ∧
    (P.head hP ∈ EvenSet ∨ P.getLast hP ∈ EvenSet)

private def NoActiveShort {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (U : Finset (Fin N)) (pc : PathCover c S) : Prop :=
  ∀ P ∈ pc.paths, ∀ hP : P ≠ [], ¬(P.length = 2 ∧ P.head hP ∈ U ∧ P.getLast hP ∈ U)

private def AtMostOneBad {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts U : Finset (Fin N)) (pc : PathCover c S) : Prop :=
  ∀ P₁ ∈ pc.paths, ∀ P₂ ∈ pc.paths,
    IsBadHalfShort A_pts U P₁ → IsBadHalfShort A_pts U P₂ → P₁ = P₂

private lemma activeShortSafe_mono {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    {OddSet EvenSet U' U : Finset (Fin N)} (hSub : U' ⊆ U) {pc : PathCover c S}
    (h : ActiveShortSafe OddSet EvenSet U pc) :
    ActiveShortSafe OddSet EvenSet U' pc :=
  fun P hP hne h2 hhd hlt => h P hP hne h2 (hSub hhd) (hSub hlt)

private lemma noActiveShort_mono {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    {U' U : Finset (Fin N)} (hSub : U' ⊆ U) {pc : PathCover c S}
    (h : NoActiveShort U pc) :
    NoActiveShort U' pc :=
  fun P hP hne ⟨h2, hhd, hlt⟩ => h P hP hne ⟨h2, hSub hhd, hSub hlt⟩

private lemma partnerOf_mono {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (pc : PathCover c S) {U' U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    (hSub : U' ⊆ U) {x : Fin N} (hx' : x ∈ U') :
    partnerOf pc (hEnd.mono hSub) x hx' = partnerOf pc hEnd x (hSub hx') := by
  obtain ⟨Px, hPx_in, hPx_ne, hx_end⟩ := (hEnd.mono hSub).1 x hx'
  have hx_mem : x ∈ Px :=
    hx_end.elim (fun h => h ▸ List.head_mem hPx_ne) (fun h => h ▸ List.getLast_mem hPx_ne)
  obtain ⟨h1, _, hs1⟩ := partnerOf_spec pc (hEnd.mono hSub) hx' hPx_in hx_mem
  obtain ⟨h2, _, hs2⟩ := partnerOf_spec pc hEnd (hSub hx') hPx_in hx_mem
  exact hs1.trans hs2.symm

private lemma pathFrom_mono {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (pc : PathCover c S) (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length)
    {U' U : Finset (Fin N)} (hEnd : IsEndpointSet pc U)
    (hSub : U' ⊆ U) {x : Fin N} (hx' : x ∈ U') :
    pathFrom pc (hEnd.mono hSub) x hx' = pathFrom pc hEnd x (hSub hx') := by
  obtain ⟨Px, hPx_in, hPx_ne, hx_end⟩ := (hEnd.mono hSub).1 x hx'
  have hx_mem : x ∈ Px :=
    hx_end.elim (fun h => h ▸ List.head_mem hPx_ne) (fun h => h ▸ List.getLast_mem hPx_ne)
  obtain ⟨hor1, hc1, _, _, hends1⟩ := pathFrom_spec pc (hEnd.mono hSub) hx' hPx_in hx_mem
  obtain ⟨hor2, hc2, _, _, hends2⟩ := pathFrom_spec pc hEnd (hSub hx') hPx_in hx_mem
  have hhd1 := (hends1 hc1.1).1
  have hhd2 := (hends2 hc2.1).1
  have hne_ends :=
    head_ne_getLast_of_nodup_ge_two hPx_ne (pc.all_costOne Px hPx_in).2.1 (hGe2 Px hPx_in)
  have hPx_r_ne : Px.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hPx_ne
  have hhdEq : ∀ {X Y : List (Fin N)} (hX : X ≠ []) (hY : Y ≠ []), X = Y →
      X.head hX = Y.head hY := by intro X Y _ _ h; subst h; rfl
  rcases hor1 with h1 | h1 <;> rcases hor2 with h2 | h2
  · exact h1.trans h2.symm
  · exfalso
    have e1 : Px.head hPx_ne = x := (hhdEq hc1.1 hPx_ne h1).symm.trans hhd1
    have e2 : Px.getLast hPx_ne = x :=
      (List.head_reverse hPx_r_ne).symm.trans ((hhdEq hc2.1 hPx_r_ne h2).symm.trans hhd2)
    exact hne_ends (e1.trans e2.symm)
  · exfalso
    have e1 : Px.getLast hPx_ne = x :=
      (List.head_reverse hPx_r_ne).symm.trans ((hhdEq hc1.1 hPx_r_ne h1).symm.trans hhd1)
    have e2 : Px.head hPx_ne = x := (hhdEq hc2.1 hPx_ne h2).symm.trans hhd2
    exact hne_ends (e2.trans e1.symm)
  · exact h1.trans h2.symm

private lemma closed_pair_ge_three_of_activeShortSafe {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    {S : Finset (Fin N)} {OddSet EvenSet U : Finset (Fin N)} {pc : PathCover c S}
    (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length) (hEnd : IsEndpointSet pc U)
    (hSafe : ActiveShortSafe OddSet EvenSet U pc)
    {u v : Fin N} (hu : u ∈ U) (hv : v ∈ U)
    (hpart : partnerOf pc hEnd u hu = v) (hOdd : u ∈ OddSet ∨ v ∈ OddSet) :
    3 ≤ (pathFrom pc hEnd u hu).length := by
  obtain ⟨Pu, hPu_in, hPu_ne, hu_end⟩ := hEnd.1 u hu
  have huPu : u ∈ Pu :=
    hu_end.elim (fun h => h ▸ List.head_mem hPu_ne) (fun h => h ▸ List.getLast_mem hPu_ne)
  obtain ⟨_, _, _, hLu_len, _⟩ := pathFrom_spec pc hEnd hu hPu_in huPu
  have hPu2 : 2 ≤ Pu.length := hGe2 Pu hPu_in
  by_contra hlt3
  have hPu_eq2 : Pu.length = 2 := by omega
  obtain ⟨_, _, hspec⟩ := partnerOf_spec pc hEnd hu hPu_in huPu
  have hv_eq : v = otherEnd Pu hPu_ne u := hpart.symm.trans hspec
  dsimp [otherEnd] at hv_eq
  have hEndsU : Pu.head hPu_ne ∈ U ∧ Pu.getLast hPu_ne ∈ U := by
    rcases hu_end with h1 | h1
    · simp only [h1, ↓reduceIte] at hv_eq
      exact ⟨h1 ▸ hu, hv_eq ▸ hv⟩
    · by_cases hhd : u = Pu.head hPu_ne
      · simp only [hhd, ↓reduceIte] at hv_eq
        exact ⟨hhd ▸ hu, hv_eq ▸ hv⟩
      · simp only [hhd, ↓reduceIte] at hv_eq
        exact ⟨hv_eq ▸ hv, h1 ▸ hu⟩
  obtain ⟨hnO1, hnO2, _⟩ := hSafe Pu hPu_in hPu_ne hPu_eq2 hEndsU.1 hEndsU.2
  have hu_notO : u ∉ OddSet := hu_end.elim (fun h => h ▸ hnO1) (fun h => h ▸ hnO2)
  have hvPu : v ∈ Pu := hpart ▸ partnerOf_mem_path pc hEnd hu hPu_in huPu
  obtain ⟨_, hv_end⟩ := hEnd.2 v hv Pu hPu_in hvPu
  have hv_notO : v ∉ OddSet := hv_end.elim (fun h => h ▸ hnO1) (fun h => h ▸ hnO2)
  exact hOdd.elim hu_notO hv_notO

private lemma closed_pair_ge_three_of_noActiveShort {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    {S : Finset (Fin N)} {U : Finset (Fin N)} {pc : PathCover c S}
    (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length) (hEnd : IsEndpointSet pc U)
    (hNoShort : NoActiveShort U pc)
    {u v : Fin N} (hu : u ∈ U) (hv : v ∈ U)
    (hpart : partnerOf pc hEnd u hu = v) :
    3 ≤ (pathFrom pc hEnd u hu).length := by
  obtain ⟨Pu, hPu_in, hPu_ne, hu_end⟩ := hEnd.1 u hu
  have huPu : u ∈ Pu :=
    hu_end.elim (fun h => h ▸ List.head_mem hPu_ne) (fun h => h ▸ List.getLast_mem hPu_ne)
  obtain ⟨_, _, _, hLu_len, _⟩ := pathFrom_spec pc hEnd hu hPu_in huPu
  have hPu2 : 2 ≤ Pu.length := hGe2 Pu hPu_in
  by_contra hlt3
  have hPu_eq2 : Pu.length = 2 := by omega
  obtain ⟨_, _, hspec⟩ := partnerOf_spec pc hEnd hu hPu_in huPu
  have hv_eq : v = otherEnd Pu hPu_ne u := hpart.symm.trans hspec
  dsimp [otherEnd] at hv_eq
  have hEndsU : Pu.head hPu_ne ∈ U ∧ Pu.getLast hPu_ne ∈ U := by
    rcases hu_end with h1 | h1
    · simp only [h1, ↓reduceIte] at hv_eq
      exact ⟨h1 ▸ hu, hv_eq ▸ hv⟩
    · by_cases hhd : u = Pu.head hPu_ne
      · simp only [hhd, ↓reduceIte] at hv_eq
        exact ⟨hhd ▸ hu, hv_eq ▸ hv⟩
      · simp only [hhd, ↓reduceIte] at hv_eq
        exact ⟨hv_eq ▸ hv, h1 ▸ hu⟩
  exact hNoShort Pu hPu_in hPu_ne ⟨hPu_eq2, hEndsU.1, hEndsU.2⟩

private lemma no_new_badHalfShort_of_noActiveShort {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    {S : Finset (Fin N)} (A_pts : Finset (Fin N)) {U : Finset (Fin N)} {pc : PathCover c S}
    (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length) (hEnd : IsEndpointSet pc U)
    (hNoShort : NoActiveShort U pc) {u : Fin N} (hu : u ∈ U)
    {P : List (Fin N)} (hP_in : P ∈ pc.paths) (hbad' : IsBadHalfShort A_pts (U.erase u) P) :
    IsBadHalfShort A_pts U P := by
  rcases (freeze_endpoint A_pts pc hGe2 hEnd hu).2.2.2.2.2 P hP_in hbad' with hbad | ⟨huP, hpP, hpU'⟩
  · exact hbad
  · exfalso
    have hpU : partnerOf pc hEnd u hu ∈ U := erase_subset u U hpU'
    have hne : partnerOf pc hEnd u hu ≠ u := (mem_erase.mp hpU').1
    obtain ⟨hP_ne, hu_end⟩ := hEnd.2 u hu P hP_in huP
    obtain ⟨_, hp_end⟩ := hEnd.2 _ hpU P hP_in hpP
    have hEndsU : P.head hP_ne ∈ U ∧ P.getLast hP_ne ∈ U := by
      rcases hu_end with h1 | h1 <;> rcases hp_end with h2 | h2
      · exact absurd (h2.trans h1.symm) hne
      · exact ⟨h1 ▸ hu, h2 ▸ hpU⟩
      · exact ⟨h2 ▸ hpU, h1 ▸ hu⟩
      · exact absurd (h2.trans h1.symm) hne
    exact hNoShort P hP_in hP_ne ⟨hbad'.1, hEndsU.1, hEndsU.2⟩

private lemma length_ge_three_of_not_goodToFreeze {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    {S : Finset (Fin N)} (A_pts : Finset (Fin N)) {U : Finset (Fin N)} {pc : PathCover c S}
    (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length) (hEnd : IsEndpointSet pc U)
    (hNoShort : NoActiveShort U pc) {x : Fin N} (hx : x ∈ U)
    (hng : ¬goodToFreeze A_pts pc hEnd x hx)
    (hnb : ∀ P ∈ pc.paths, IsBadHalfShort A_pts U P → x ∉ P) :
    3 ≤ (pathFrom pc hEnd x hx).length := by
  by_cases hpU : partnerOf pc hEnd x hx ∈ U
  · exact closed_pair_ge_three_of_noActiveShort hGe2 hEnd hNoShort hx hpU rfl
  · obtain ⟨Px, hPx_in, hPx_ne, hx_end⟩ := hEnd.1 x hx
    have hxPx : x ∈ Px :=
      hx_end.elim (fun h => h ▸ List.head_mem hPx_ne) (fun h => h ▸ List.getLast_mem hPx_ne)
    obtain ⟨_, _, _, hLx_len, _⟩ := pathFrom_spec pc hEnd hx hPx_in hxPx
    have hPx2 : 2 ≤ Px.length := hGe2 Px hPx_in
    by_contra hlt3
    have hPx_eq2 : Px.length = 2 := by omega
    dsimp [goodToFreeze] at hng
    have hp_notA : partnerOf pc hEnd x hx ∉ A_pts := fun hpA =>
      hng (Or.inr (Or.inl ⟨hpU, hpA⟩))
    obtain ⟨_, _, hspec⟩ := partnerOf_spec pc hEnd hx hPx_in hxPx
    have hne_ends :=
      head_ne_getLast_of_nodup_ge_two hPx_ne (pc.all_costOne Px hPx_in).2.1 hPx2
    have hbad : IsBadHalfShort A_pts U Px := by
      refine ⟨hPx_eq2, hPx_ne, ?_⟩
      rcases hx_end with h1 | h1
      · left
        have hp_eq : partnerOf pc hEnd x hx = Px.getLast hPx_ne := by
          rw [hspec]; dsimp [otherEnd]; simp [h1]
        exact ⟨h1 ▸ hx, hp_eq ▸ hpU, hp_eq ▸ hp_notA⟩
      · right
        have hnot : x ≠ Px.head hPx_ne := fun h => hne_ends (h.symm.trans h1)
        have hp_eq : partnerOf pc hEnd x hx = Px.head hPx_ne := by
          rw [hspec]; dsimp [otherEnd]; simp [hnot]
        exact ⟨h1 ▸ hx, hp_eq ▸ hpU, hp_eq ▸ hp_notA⟩
    exact hnb Px hPx_in hbad hxPx

private lemma erase_eq_sdiff_singleton_toFinset {N : ℕ} (U : Finset (Fin N)) (a : Fin N) :
    U.erase a = U \ ([a] : List (Fin N)).toFinset := by
  ext z; simp only [mem_erase, mem_sdiff, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq, mem_singleton, and_comm]

private lemma erase_two_eq_sdiff_pair_toFinset {N : ℕ} (U : Finset (Fin N)) (a b : Fin N) :
    (U.erase a).erase b = U \ ([a, b] : List (Fin N)).toFinset := by
  ext z
  simp only [mem_erase, mem_sdiff, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    mem_insert, mem_singleton, not_or]
  exact ⟨fun ⟨hzb, hza, hzU⟩ => ⟨hzU, hza, hzb⟩, fun ⟨hzU, hza, hzb⟩ => ⟨hzb, hza, hzU⟩⟩

private lemma erase_two_sdiff_toFinset {N : ℕ} (U : Finset (Fin N)) (a b : Fin N)
    (rest : List (Fin N)) :
    ((U.erase a).erase b) \ rest.toFinset = U \ (a :: b :: rest).toFinset := by
  ext z
  simp only [mem_sdiff, mem_erase, List.toFinset_cons, mem_insert, not_or]
  exact ⟨fun ⟨⟨hzb, hza, hzU⟩, hzr⟩ => ⟨hzU, hza, hzb, hzr⟩,
    fun ⟨hzU, hza, hzb, hzr⟩ => ⟨⟨hzb, hza, hzU⟩, hzr⟩⟩

private lemma erase_three_sdiff_toFinset {N : ℕ} (U : Finset (Fin N)) (a b d : Fin N)
    (rest : List (Fin N)) :
    (((U.erase a).erase b).erase d) \ rest.toFinset = U \ (a :: b :: d :: rest).toFinset := by
  ext z
  simp only [mem_sdiff, mem_erase, List.toFinset_cons, mem_insert, not_or]
  exact ⟨fun ⟨⟨hzd, hzb, hza, hzU⟩, hzr⟩ => ⟨hzU, hza, hzb, hzd, hzr⟩,
    fun ⟨hzU, hza, hzb, hzd, hzr⟩ => ⟨⟨hzd, hzb, hza, hzU⟩, hzr⟩⟩

/-!
## Section 3: Open-Chain Merging (`cms_phase1` and `cms_phase2`)
-/

private lemma activeShortSafe_of_merge_or_rotate {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    {S : Finset (Fin N)} {OddSet EvenSet U' U : Finset (Fin N)} (hSub : U' ⊆ U)
    {pc pc' : PathCover c S} (hSafe : ActiveShortSafe OddSet EvenSet U pc)
    (hPaths : ∀ P' ∈ pc'.paths, P' ∈ pc.paths ∨ 3 ≤ P'.length) :
    ActiveShortSafe OddSet EvenSet U' pc' := by
  intro P' hP' hne h2 hhd hlt
  rcases hPaths P' hP' with hIn | h3
  · exact hSafe P' hIn hne h2 (hSub hhd) (hSub hlt)
  · omega

private lemma noActiveShort_of_merge_or_rotate {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    {S : Finset (Fin N)} {U' U : Finset (Fin N)} (hSub : U' ⊆ U)
    {pc pc' : PathCover c S} (hNo : NoActiveShort U pc)
    (hPaths : ∀ P' ∈ pc'.paths, P' ∈ pc.paths ∨ 3 ≤ P'.length) :
    NoActiveShort U' pc' := by
  intro P' hP' hne ⟨h2, hhd, hlt⟩
  rcases hPaths P' hP' with hIn | h3
  · exact hNo P' hIn hne ⟨h2, hSub hhd, hSub hlt⟩
  · omega

private lemma cms_phase1 {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts OddSet EvenSet : Finset (Fin N)) :
    ∀ (k : ℕ) (L : List (Fin N)) {pc : PathCover c S} {U : Finset (Fin N)},
      L.length ≤ k →
      L.Nodup →
      L.toFinset ⊆ U →
      (∀ e ∈ openChainEdges L, c e = 1) →
      (∀ a b : Fin N, s(a, b) ∈ openChainEdges L → a ∈ OddSet ∨ b ∈ OddSet) →
      IsEndpointSet pc U →
      (∀ P ∈ pc.paths, 2 ≤ P.length) →
      ActiveShortSafe OddSet EvenSet U pc →
      (∀ P ∈ pc.paths, ¬IsBadHalfShort A_pts U P) →
      ∃ pc' : PathCover c S,
        IsEndpointSet pc' (U \ L.toFinset) ∧
        (∀ P' ∈ pc'.paths, 2 ≤ P'.length) ∧
        ActiveShortSafe OddSet EvenSet (U \ L.toFinset) pc' ∧
        AtMostOneBad A_pts (U \ L.toFinset) pc' ∧
        Phi_chain A_pts pc' (U \ L.toFinset) ≤ Phi_chain A_pts pc U + 7
  | 0, L, pc, U, hk, _, _, _, _, hEnd, hGe2, hSafe, hNoBad => by
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
    subst hnil
    simp only [List.toFinset_nil, sdiff_empty]
    exact ⟨pc, hEnd, hGe2, hSafe,
      fun P₁ h₁ _ _ hb₁ _ => absurd hb₁ (hNoBad P₁ h₁), by omega⟩
  | k' + 1, [], pc, U, _, _, _, _, _, hEnd, hGe2, hSafe, hNoBad => by
    simp only [List.toFinset_nil, sdiff_empty]
    exact ⟨pc, hEnd, hGe2, hSafe,
      fun P₁ h₁ _ _ hb₁ _ => absurd hb₁ (hNoBad P₁ h₁), by omega⟩
  | k' + 1, [v₀], pc, U, _, _, hSub, _, _, hEnd, hGe2, hSafe, hNoBad => by
    have hv₀ : v₀ ∈ U := hSub (List.mem_toFinset.mpr List.mem_cons_self)
    obtain ⟨hEnd', _, hPhi, _, _, hBadTrack⟩ := freeze_endpoint A_pts pc hGe2 hEnd hv₀
    have hSetEq : U.erase v₀ = U \ ([v₀] : List (Fin N)).toFinset :=
      erase_eq_sdiff_singleton_toFinset U v₀
    refine ⟨pc, hSetEq ▸ hEnd', hGe2, hSetEq ▸ activeShortSafe_mono (erase_subset v₀ U) hSafe,
      ?_, hSetEq ▸ hPhi⟩
    rw [← hSetEq]
    intro P₁ h₁ P₂ h₂ hb₁ hb₂
    have hv₀_P₁ : v₀ ∈ P₁ :=
      ((hBadTrack P₁ h₁ hb₁).resolve_left (hNoBad P₁ h₁)).1
    have hv₀_P₂ : v₀ ∈ P₂ :=
      ((hBadTrack P₂ h₂ hb₂).resolve_left (hNoBad P₂ h₂)).1
    exact pc.unique_path_of_mem h₁ h₂ hv₀_P₁ hv₀_P₂
  | k' + 1, [v₀, v₁], pc, U, _, hNd, hSub, hEdges, hOddE, hEnd, hGe2, hSafe, hNoBad => by
    have hv₀ : v₀ ∈ U := hSub (List.mem_toFinset.mpr List.mem_cons_self)
    have hv₁ : v₁ ∈ U :=
      hSub (List.mem_toFinset.mpr (List.mem_cons_of_mem v₀ List.mem_cons_self))
    have h01_ne : v₀ ≠ v₁ := fun h => (List.nodup_cons.mp hNd).1 (h ▸ List.mem_cons_self)
    have hEdge01 : c s(v₀, v₁) = 1 := hEdges s(v₀, v₁) List.mem_cons_self
    have hSetEq : (U.erase v₀).erase v₁ = U \ ([v₀, v₁] : List (Fin N)).toFinset :=
      erase_two_eq_sdiff_pair_toFinset U v₀ v₁
    have hSub2 : (U.erase v₀).erase v₁ ⊆ U := Subset.trans (erase_subset _ _) (erase_subset _ _)
    by_cases hpart : partnerOf pc hEnd v₀ hv₀ = v₁
    · have h3 : 3 ≤ (pathFrom pc hEnd v₀ hv₀).length :=
        closed_pair_ge_three_of_activeShortSafe hGe2 hEnd hSafe hv₀ hv₁ hpart
          (hOddE v₀ v₁ List.mem_cons_self)
      by_cases hgu : goodToFreeze A_pts pc hEnd v₀ hv₀
      · by_cases hgv : goodToFreeze A_pts pc hEnd v₁ hv₁
        · obtain ⟨hEnd', hBad', _, hGoodBd⟩ :=
            freeze_closed_pair A_pts pc hGe2 hEnd hv₀ hv₁ hpart h3
          refine ⟨pc, hSetEq ▸ hEnd', hGe2, hSetEq ▸ activeShortSafe_mono hSub2 hSafe, ?_, ?_⟩
          · rw [← hSetEq]
            exact fun P₁ h₁ _ _ hb₁ _ => absurd (hBad' P₁ h₁ hb₁) (hNoBad P₁ h₁)
          · rw [← hSetEq]; have := (hGoodBd ⟨hgu, hgv⟩).2; omega
        · have hv₁₀ : partnerOf pc hEnd v₁ hv₁ = v₀ := partnerOf_symm pc hEnd hv₀ hv₁ hpart
          have h3_1 : 3 ≤ (pathFrom pc hEnd v₁ hv₁).length := by
            rw [pathFrom_partner_eq_reverse pc hGe2 hEnd hv₀ hv₁ hpart, List.length_reverse]
            exact h3
          have hSet10 : (U.erase v₁).erase v₀ = U \ ([v₀, v₁] : List (Fin N)).toFinset := by
            rw [Finset.erase_right_comm]; exact hSetEq
          have hSub10 : (U.erase v₁).erase v₀ ⊆ U := Subset.trans (erase_subset _ _) (erase_subset _ _)
          obtain ⟨pc', hEnd', hGe2', hPaths', hBad', _, hPhi'⟩ :=
            op_rotate_closed_pair A_pts pc hGe2 hEnd hv₁ hv₀ hv₁₀ h3_1
              (by simpa [Sym2.eq_swap] using hEdge01) hgv
          refine ⟨pc', hSet10 ▸ hEnd', hGe2',
            hSet10 ▸ activeShortSafe_of_merge_or_rotate hSub10 hSafe
              (fun P' hP' => (hPaths' P' hP').imp (fun h => h.1) (fun h => h.1)),
            ?_, ?_⟩
          · rw [← hSet10]
            exact fun P₁ h₁ _ _ hb₁ _ =>
              absurd (hBad' P₁ h₁ hb₁).2.2.2 (hNoBad P₁ (hBad' P₁ h₁ hb₁).1)
          · rw [← hSet10]; omega
      · obtain ⟨pc', hEnd', hGe2', hPaths', hBad', _, hPhi'⟩ :=
          op_rotate_closed_pair A_pts pc hGe2 hEnd hv₀ hv₁ hpart h3 hEdge01 hgu
        refine ⟨pc', hSetEq ▸ hEnd', hGe2',
          hSetEq ▸ activeShortSafe_of_merge_or_rotate hSub2 hSafe
            (fun P' hP' => (hPaths' P' hP').imp (fun h => h.1) (fun h => h.1)),
          ?_, ?_⟩
        · rw [← hSetEq]
          exact fun P₁ h₁ _ _ hb₁ _ =>
            absurd (hBad' P₁ h₁ hb₁).2.2.2 (hNoBad P₁ (hBad' P₁ h₁ hb₁).1)
        · rw [← hSetEq]; omega
    · obtain ⟨pc', hEnd', hGe2', hPaths', hBad', _, _, _, hPhi', _⟩ :=
        op_merge_step A_pts pc hGe2 hEnd hv₀ hv₁ h01_ne hpart hEdge01
      refine ⟨pc', hSetEq ▸ hEnd', hGe2',
        hSetEq ▸ activeShortSafe_of_merge_or_rotate hSub2 hSafe
          (fun P' hP' => (hPaths' P' hP').imp (fun h => h.1) (fun h => by omega)),
        ?_, ?_⟩
      · rw [← hSetEq]
        exact fun P₁ h₁ _ _ hb₁ _ =>
          absurd (hBad' P₁ h₁ hb₁).2.2.2 (hNoBad P₁ (hBad' P₁ h₁ hb₁).1)
      · rw [← hSetEq]; omega
  | k' + 1, v₀ :: v₁ :: v₂ :: rest, pc, U, hk, hNd, hSub, hEdges, hOddE, hEnd, hGe2, hSafe, hNoBad => by
    have hv₀ : v₀ ∈ U := hSub (List.mem_toFinset.mpr List.mem_cons_self)
    have hv₁ : v₁ ∈ U :=
      hSub (List.mem_toFinset.mpr (List.mem_cons_of_mem v₀ List.mem_cons_self))
    have hv₂ : v₂ ∈ U :=
      hSub (List.mem_toFinset.mpr
        (List.mem_cons_of_mem v₀ (List.mem_cons_of_mem v₁ List.mem_cons_self)))
    obtain ⟨hv₀_not, hNd1⟩ := List.nodup_cons.mp hNd
    obtain ⟨hv₁_not, hNd2⟩ := List.nodup_cons.mp hNd1
    obtain ⟨hv₂_not, hNd3⟩ := List.nodup_cons.mp hNd2
    have h01_ne : v₀ ≠ v₁ := fun h => hv₀_not (h ▸ List.mem_cons_self)
    have h02_ne : v₀ ≠ v₂ := fun h =>
      hv₀_not (h ▸ List.mem_cons_of_mem v₁ List.mem_cons_self)
    have h12_ne : v₁ ≠ v₂ := fun h => hv₁_not (h ▸ List.mem_cons_self)
    have hEdge01 : c s(v₀, v₁) = 1 := hEdges s(v₀, v₁) List.mem_cons_self
    have hEdge12 : c s(v₁, v₂) = 1 :=
      hEdges s(v₁, v₂) (List.mem_cons_of_mem s(v₀, v₁) List.mem_cons_self)
    have hSub2 : (U.erase v₀).erase v₁ ⊆ U := Subset.trans (erase_subset _ _) (erase_subset _ _)
    have hTail2_sub : (v₂ :: rest).toFinset ⊆ (U.erase v₀).erase v₁ := by
      intro z hz
      have hz_mem : z ∈ v₂ :: rest := List.mem_toFinset.mp hz
      have hz_ne1 : z ≠ v₁ := fun h => hv₁_not (h ▸ hz_mem)
      have hz_ne0 : z ≠ v₀ := fun h => hv₀_not (List.mem_cons_of_mem v₁ (h ▸ hz_mem))
      have hzU : z ∈ U :=
        hSub (List.mem_toFinset.mpr (List.mem_cons_of_mem v₀ (List.mem_cons_of_mem v₁ hz_mem)))
      exact mem_erase.mpr ⟨hz_ne1, mem_erase.mpr ⟨hz_ne0, hzU⟩⟩
    have hEdges_t2 : ∀ e ∈ openChainEdges (v₂ :: rest), c e = 1 := fun e he =>
      hEdges e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
    have hOdd_t2 : ∀ a b : Fin N, s(a, b) ∈ openChainEdges (v₂ :: rest) → a ∈ OddSet ∨ b ∈ OddSet :=
      fun a b he => hOddE a b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
    have hk_t2 : (v₂ :: rest).length ≤ k' := by
      simp only [List.length_cons] at hk ⊢; omega
    have hSet2 : ((U.erase v₀).erase v₁) \ (v₂ :: rest).toFinset =
        U \ (v₀ :: v₁ :: v₂ :: rest).toFinset :=
      erase_two_sdiff_toFinset U v₀ v₁ (v₂ :: rest)
    by_cases hpart : partnerOf pc hEnd v₀ hv₀ = v₁
    · have h3 : 3 ≤ (pathFrom pc hEnd v₀ hv₀).length :=
        closed_pair_ge_three_of_activeShortSafe hGe2 hEnd hSafe hv₀ hv₁ hpart
          (hOddE v₀ v₁ List.mem_cons_self)
      by_cases hA : v₀ ∈ A_pts ∨ v₁ ∈ A_pts
      · obtain ⟨hEnd₁, hBad₁, hA_bd, _⟩ :=
          freeze_closed_pair A_pts pc hGe2 hEnd hv₀ hv₁ hpart h3
        obtain ⟨pc', hEnd', hGe2', hSafe', hAtMost', hPhi'⟩ :=
          cms_phase1 A_pts OddSet EvenSet k' (v₂ :: rest) hk_t2 hNd2 hTail2_sub hEdges_t2 hOdd_t2
            hEnd₁ hGe2 (activeShortSafe_mono hSub2 hSafe)
            (fun P hP hb => hNoBad P hP (hBad₁ P hP hb))
        exact ⟨pc', hSet2 ▸ hEnd', hGe2', hSet2 ▸ hSafe', hSet2 ▸ hAtMost',
          hSet2 ▸ (by have := (hA_bd hA).2; omega)⟩
      · push Not at hA
        rcases hA with ⟨hv₀A, hv₁A⟩
        by_cases hgu : goodToFreeze A_pts pc hEnd v₀ hv₀
        · by_cases hgv : goodToFreeze A_pts pc hEnd v₁ hv₁
          · -- Subcase 2d: freeze v₀ (using freeze_closed_pair_first_phi), then op_merge_step v₁ v₂!
            obtain ⟨hEnd₁, _, _, _, hGood₁, _⟩ := freeze_endpoint A_pts pc hGe2 hEnd hv₀
            have hNoBad₁ : ∀ P ∈ pc.paths, ¬IsBadHalfShort A_pts (U.erase v₀) P :=
              fun P hP hb => hNoBad P hP ((hGood₁ hgu).2 P hP hb)
            have hPhi1 :=
              freeze_closed_pair_first_phi A_pts pc hGe2 hEnd hv₀ hv₁ hpart h3 hv₀A hv₁A hgu hgv
            have hv₁₁ : v₁ ∈ U.erase v₀ := mem_erase.mpr ⟨h01_ne.symm, hv₁⟩
            have hv₂₁ : v₂ ∈ U.erase v₀ := mem_erase.mpr ⟨h02_ne.symm, hv₂⟩
            have hpart₁ : partnerOf pc hEnd₁ v₁ hv₁₁ = v₀ :=
              (partnerOf_mono pc hEnd (erase_subset v₀ U) hv₁₁).trans
                (partnerOf_symm pc hEnd hv₀ hv₁ hpart)
            have hpa_notU₁ : partnerOf pc hEnd₁ v₁ hv₁₁ ∉ U.erase v₀ := by
              rw [hpart₁]; simp
            obtain ⟨pc₂, hEnd₂, hGe2₂, hPaths₂, hBad₂, _, _, _, _, hBonus₂⟩ :=
              op_merge_step A_pts pc hGe2 hEnd₁ hv₁₁ hv₂₁ h12_ne
                (by rw [hpart₁]; exact h02_ne) hEdge12
            have hPhi₂_le :
                Phi_chain A_pts pc₂ (((U.erase v₀).erase v₁).erase v₂) ≤
                  Phi_chain A_pts pc U := by
              obtain ⟨hB2, hB3⟩ := hBonus₂ hpa_notU₁
              rcases hPhi1 with ⟨m, hmA, hPath_v₀, hP3⟩ | hP2
              · have hPath_v₁ : pathFrom pc hEnd₁ v₁ hv₁₁ = [v₁, m, partnerOf pc hEnd₁ v₁ hv₁₁] := by
                  rw [pathFrom_mono pc hGe2 hEnd (erase_subset v₀ U) hv₁₁,
                    pathFrom_partner_eq_reverse pc hGe2 hEnd hv₀ hv₁ hpart, hPath_v₀, hpart₁]
                  rfl
                have h3' := hB3 ⟨m, by rw [hpart₁]; exact hv₀A, hmA, hv₁A, hPath_v₁⟩
                omega
              · omega
            have hSub3 : ((U.erase v₀).erase v₁).erase v₂ ⊆ U :=
              Subset.trans (erase_subset _ _) hSub2
            have hSafe₂ : ActiveShortSafe OddSet EvenSet (((U.erase v₀).erase v₁).erase v₂) pc₂ :=
              activeShortSafe_of_merge_or_rotate hSub3 hSafe
                (fun P' hP' => (hPaths₂ P' hP').imp (fun h => h.1) (fun h => by omega))
            have hNoBad₂ :
                ∀ P' ∈ pc₂.paths, ¬IsBadHalfShort A_pts (((U.erase v₀).erase v₁).erase v₂) P' :=
              fun P' hP' hb => hNoBad₁ P' (hBad₂ P' hP' hb).1 (hBad₂ P' hP' hb).2.2.2
            have hTail3_sub : rest.toFinset ⊆ ((U.erase v₀).erase v₁).erase v₂ := by
              intro z hz
              have hz_mem : z ∈ rest := List.mem_toFinset.mp hz
              have hz_ne2 : z ≠ v₂ := fun h => hv₂_not (h ▸ hz_mem)
              have hz_in2 : z ∈ (U.erase v₀).erase v₁ :=
                hTail2_sub (List.mem_toFinset.mpr (List.mem_cons_of_mem v₂ hz_mem))
              exact mem_erase.mpr ⟨hz_ne2, hz_in2⟩
            have hEdges_t3 : ∀ e ∈ openChainEdges rest, c e = 1 := by
              cases rest with
              | nil => simp [openChainEdges]
              | cons v₃ tl =>
                exact fun e he => hEdges_t2 e (List.mem_cons_of_mem s(v₂, v₃) he)
            have hOdd_t3 :
                ∀ a b : Fin N, s(a, b) ∈ openChainEdges rest → a ∈ OddSet ∨ b ∈ OddSet := by
              cases rest with
              | nil => simp [openChainEdges]
              | cons v₃ tl =>
                exact fun a b he => hOdd_t2 a b (List.mem_cons_of_mem s(v₂, v₃) he)
            have hk_t3 : rest.length ≤ k' := by
              simp only [List.length_cons] at hk; omega
            have hSet3 : (((U.erase v₀).erase v₁).erase v₂) \ rest.toFinset =
                U \ (v₀ :: v₁ :: v₂ :: rest).toFinset :=
              erase_three_sdiff_toFinset U v₀ v₁ v₂ rest
            obtain ⟨pc', hEnd', hGe2', hSafe', hAtMost', hPhi'⟩ :=
              cms_phase1 A_pts OddSet EvenSet k' rest hk_t3 hNd3 hTail3_sub hEdges_t3 hOdd_t3
                hEnd₂ hGe2₂ hSafe₂ hNoBad₂
            exact ⟨pc', hSet3 ▸ hEnd', hGe2', hSet3 ▸ hSafe', hSet3 ▸ hAtMost',
              hSet3 ▸ (by omega)⟩
          · -- ¬goodToFreeze v₁: op_rotate_closed_pair v₁ v₀
            have hv₁₀ : partnerOf pc hEnd v₁ hv₁ = v₀ := partnerOf_symm pc hEnd hv₀ hv₁ hpart
            have h3_1 : 3 ≤ (pathFrom pc hEnd v₁ hv₁).length := by
              rw [pathFrom_partner_eq_reverse pc hGe2 hEnd hv₀ hv₁ hpart, List.length_reverse]
              exact h3
            obtain ⟨pc₁, hEnd₁, hGe2₁, hPaths₁, hBad₁, _, hPhi₁⟩ :=
              op_rotate_closed_pair A_pts pc hGe2 hEnd hv₁ hv₀ hv₁₀ h3_1
                (by simpa [Sym2.eq_swap] using hEdge01) hgv
            have hComm : (U.erase v₁).erase v₀ = (U.erase v₀).erase v₁ :=
              Finset.erase_right_comm
            have hEnd₁' : IsEndpointSet pc₁ ((U.erase v₀).erase v₁) := hComm ▸ hEnd₁
            have hSafe₁ : ActiveShortSafe OddSet EvenSet ((U.erase v₀).erase v₁) pc₁ :=
              activeShortSafe_of_merge_or_rotate hSub2 hSafe
                (fun P' hP' => (hPaths₁ P' hP').imp (fun h => h.1) (fun h => h.1))
            have hNoBad₁ : ∀ P' ∈ pc₁.paths, ¬IsBadHalfShort A_pts ((U.erase v₀).erase v₁) P' := by
              rw [← hComm]
              exact fun P' hP' hb => hNoBad P' (hBad₁ P' hP' hb).1 (hBad₁ P' hP' hb).2.2.2
            obtain ⟨pc', hEnd', hGe2', hSafe', hAtMost', hPhi'⟩ :=
              cms_phase1 A_pts OddSet EvenSet k' (v₂ :: rest) hk_t2 hNd2 hTail2_sub hEdges_t2
                hOdd_t2 hEnd₁' hGe2₁ hSafe₁ hNoBad₁
            rw [hComm] at hPhi₁
            exact ⟨pc', hSet2 ▸ hEnd', hGe2', hSet2 ▸ hSafe', hSet2 ▸ hAtMost',
              hSet2 ▸ (by omega)⟩
        · -- ¬goodToFreeze v₀: op_rotate_closed_pair v₀ v₁
          obtain ⟨pc₁, hEnd₁, hGe2₁, hPaths₁, hBad₁, _, hPhi₁⟩ :=
            op_rotate_closed_pair A_pts pc hGe2 hEnd hv₀ hv₁ hpart h3 hEdge01 hgu
          have hSafe₁ : ActiveShortSafe OddSet EvenSet ((U.erase v₀).erase v₁) pc₁ :=
            activeShortSafe_of_merge_or_rotate hSub2 hSafe
              (fun P' hP' => (hPaths₁ P' hP').imp (fun h => h.1) (fun h => h.1))
          have hNoBad₁ : ∀ P' ∈ pc₁.paths, ¬IsBadHalfShort A_pts ((U.erase v₀).erase v₁) P' :=
            fun P' hP' hb => hNoBad P' (hBad₁ P' hP' hb).1 (hBad₁ P' hP' hb).2.2.2
          obtain ⟨pc', hEnd', hGe2', hSafe', hAtMost', hPhi'⟩ :=
            cms_phase1 A_pts OddSet EvenSet k' (v₂ :: rest) hk_t2 hNd2 hTail2_sub hEdges_t2
              hOdd_t2 hEnd₁ hGe2₁ hSafe₁ hNoBad₁
          exact ⟨pc', hSet2 ▸ hEnd', hGe2', hSet2 ▸ hSafe', hSet2 ▸ hAtMost',
            hSet2 ▸ (by omega)⟩
    · -- partner v₀ ≠ v₁: op_merge_step v₀ v₁
      obtain ⟨pc₁, hEnd₁, hGe2₁, hPaths₁, hBad₁, _, _, _, hPhi₁, _⟩ :=
        op_merge_step A_pts pc hGe2 hEnd hv₀ hv₁ h01_ne hpart hEdge01
      have hSafe₁ : ActiveShortSafe OddSet EvenSet ((U.erase v₀).erase v₁) pc₁ :=
        activeShortSafe_of_merge_or_rotate hSub2 hSafe
          (fun P' hP' => (hPaths₁ P' hP').imp (fun h => h.1) (fun h => by omega))
      have hNoBad₁ : ∀ P' ∈ pc₁.paths, ¬IsBadHalfShort A_pts ((U.erase v₀).erase v₁) P' :=
        fun P' hP' hb => hNoBad P' (hBad₁ P' hP' hb).1 (hBad₁ P' hP' hb).2.2.2
      obtain ⟨pc', hEnd', hGe2', hSafe', hAtMost', hPhi'⟩ :=
        cms_phase1 A_pts OddSet EvenSet k' (v₂ :: rest) hk_t2 hNd2 hTail2_sub hEdges_t2
          hOdd_t2 hEnd₁ hGe2₁ hSafe₁ hNoBad₁
      exact ⟨pc', hSet2 ▸ hEnd', hGe2', hSet2 ▸ hSafe', hSet2 ▸ hAtMost',
        hSet2 ▸ (by omega)⟩

private lemma atMostOneBad_of_prev {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    {A_pts U' U : Finset (Fin N)} {pc pc' : PathCover c S}
    (hAtMost : AtMostOneBad A_pts U pc)
    (hPrev : ∀ P' ∈ pc'.paths, IsBadHalfShort A_pts U' P' →
      P' ∈ pc.paths ∧ IsBadHalfShort A_pts U P') :
    AtMostOneBad A_pts U' pc' :=
  fun P₁ h₁ P₂ h₂ hb₁ hb₂ =>
    hAtMost P₁ (hPrev P₁ h₁ hb₁).1 P₂ (hPrev P₂ h₂ hb₂).1 (hPrev P₁ h₁ hb₁).2 (hPrev P₂ h₂ hb₂).2

private lemma cms_phase2 {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) :
    ∀ (k : ℕ) (L : List (Fin N)) {pc : PathCover c S} {U : Finset (Fin N)},
      L.length ≤ k →
      L.Nodup →
      L.toFinset ⊆ U →
      (∀ e ∈ openChainEdges L, c e = 1) →
      IsEndpointSet pc U →
      (∀ P ∈ pc.paths, 2 ≤ P.length) →
      NoActiveShort U pc →
      AtMostOneBad A_pts U pc →
      ∃ pc' : PathCover c S,
        IsEndpointSet pc' (U \ L.toFinset) ∧
        (∀ P' ∈ pc'.paths, 2 ≤ P'.length) ∧
        NoActiveShort (U \ L.toFinset) pc' ∧
        AtMostOneBad A_pts (U \ L.toFinset) pc' ∧
        E_star A_pts pc' (U \ L.toFinset) ≤ E_star A_pts pc U + 6
  | 0, L, pc, U, hk, _, _, _, hEnd, hGe2, hNoShort, hAtMost => by
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
    subst hnil
    simp only [List.toFinset_nil, sdiff_empty]
    exact ⟨pc, hEnd, hGe2, hNoShort, hAtMost, by omega⟩
  | k' + 1, [], pc, U, _, _, _, _, hEnd, hGe2, hNoShort, hAtMost => by
    simp only [List.toFinset_nil, sdiff_empty]
    exact ⟨pc, hEnd, hGe2, hNoShort, hAtMost, by omega⟩
  | k' + 1, [v₀], pc, U, _, _, hSub, _, hEnd, hGe2, hNoShort, hAtMost => by
    have hv₀ : v₀ ∈ U := hSub (List.mem_toFinset.mpr List.mem_cons_self)
    obtain ⟨hEnd', hE, _, _, _, _⟩ := freeze_endpoint A_pts pc hGe2 hEnd hv₀
    have hSetEq : U.erase v₀ = U \ ([v₀] : List (Fin N)).toFinset :=
      erase_eq_sdiff_singleton_toFinset U v₀
    have hAtMost' : AtMostOneBad A_pts (U.erase v₀) pc :=
      atMostOneBad_of_prev hAtMost fun P hP hb =>
        ⟨hP, no_new_badHalfShort_of_noActiveShort A_pts hGe2 hEnd hNoShort hv₀ hP hb⟩
    exact ⟨pc, hSetEq ▸ hEnd', hGe2, hSetEq ▸ noActiveShort_mono (erase_subset v₀ U) hNoShort,
      hSetEq ▸ hAtMost', hSetEq ▸ hE⟩
  | k' + 1, [v₀, v₁], pc, U, _, hNd, hSub, hEdges, hEnd, hGe2, hNoShort, hAtMost => by
    have hv₀ : v₀ ∈ U := hSub (List.mem_toFinset.mpr List.mem_cons_self)
    have hv₁ : v₁ ∈ U :=
      hSub (List.mem_toFinset.mpr (List.mem_cons_of_mem v₀ List.mem_cons_self))
    have h01_ne : v₀ ≠ v₁ := fun h => (List.nodup_cons.mp hNd).1 (h ▸ List.mem_cons_self)
    have hEdge01 : c s(v₀, v₁) = 1 := hEdges s(v₀, v₁) List.mem_cons_self
    have hSetEq : (U.erase v₀).erase v₁ = U \ ([v₀, v₁] : List (Fin N)).toFinset :=
      erase_two_eq_sdiff_pair_toFinset U v₀ v₁
    have hSub2 : (U.erase v₀).erase v₁ ⊆ U := Subset.trans (erase_subset _ _) (erase_subset _ _)
    by_cases hpart : partnerOf pc hEnd v₀ hv₀ = v₁
    · have h3 : 3 ≤ (pathFrom pc hEnd v₀ hv₀).length :=
        closed_pair_ge_three_of_noActiveShort hGe2 hEnd hNoShort hv₀ hv₁ hpart
      by_cases hgu : goodToFreeze A_pts pc hEnd v₀ hv₀
      · by_cases hgv : goodToFreeze A_pts pc hEnd v₁ hv₁
        · obtain ⟨hEnd', hBad', _, hGoodE⟩ :=
            freeze_closed_pair A_pts pc hGe2 hEnd hv₀ hv₁ hpart h3
          refine ⟨pc, hSetEq ▸ hEnd', hGe2, hSetEq ▸ noActiveShort_mono hSub2 hNoShort,
            hSetEq ▸ atMostOneBad_of_prev hAtMost (fun P hP hb => ⟨hP, hBad' P hP hb⟩), ?_⟩
          rw [← hSetEq]; exact (hGoodE ⟨hgu, hgv⟩).1
        · have hv₁₀ : partnerOf pc hEnd v₁ hv₁ = v₀ := partnerOf_symm pc hEnd hv₀ hv₁ hpart
          have h3_1 : 3 ≤ (pathFrom pc hEnd v₁ hv₁).length := by
            rw [pathFrom_partner_eq_reverse pc hGe2 hEnd hv₀ hv₁ hpart, List.length_reverse]
            exact h3
          have hSet10 : (U.erase v₁).erase v₀ = U \ ([v₀, v₁] : List (Fin N)).toFinset := by
            rw [Finset.erase_right_comm]; exact hSetEq
          have hSub10 : (U.erase v₁).erase v₀ ⊆ U := Subset.trans (erase_subset _ _) (erase_subset _ _)
          obtain ⟨pc', hEnd', hGe2', hPaths', hBad', hE', _⟩ :=
            op_rotate_closed_pair A_pts pc hGe2 hEnd hv₁ hv₀ hv₁₀ h3_1
              (by simpa [Sym2.eq_swap] using hEdge01) hgv
          refine ⟨pc', hSet10 ▸ hEnd', hGe2',
            hSet10 ▸ noActiveShort_of_merge_or_rotate hSub10 hNoShort
              (fun P' hP' => (hPaths' P' hP').imp (fun h => h.1) (fun h => h.1)),
            hSet10 ▸ atMostOneBad_of_prev hAtMost
              (fun P' hP' hb => ⟨(hBad' P' hP' hb).1, (hBad' P' hP' hb).2.2.2⟩), ?_⟩
          rw [← hSet10]; omega
      · obtain ⟨pc', hEnd', hGe2', hPaths', hBad', hE', _⟩ :=
          op_rotate_closed_pair A_pts pc hGe2 hEnd hv₀ hv₁ hpart h3 hEdge01 hgu
        refine ⟨pc', hSetEq ▸ hEnd', hGe2',
          hSetEq ▸ noActiveShort_of_merge_or_rotate hSub2 hNoShort
            (fun P' hP' => (hPaths' P' hP').imp (fun h => h.1) (fun h => h.1)),
          hSetEq ▸ atMostOneBad_of_prev hAtMost
            (fun P' hP' hb => ⟨(hBad' P' hP' hb).1, (hBad' P' hP' hb).2.2.2⟩), ?_⟩
        rw [← hSetEq]; omega
    · obtain ⟨pc', hEnd', hGe2', hPaths', hBad', _, _, hE', _, _⟩ :=
        op_merge_step A_pts pc hGe2 hEnd hv₀ hv₁ h01_ne hpart hEdge01
      refine ⟨pc', hSetEq ▸ hEnd', hGe2',
        hSetEq ▸ noActiveShort_of_merge_or_rotate hSub2 hNoShort
          (fun P' hP' => (hPaths' P' hP').imp (fun h => h.1) (fun h => by omega)),
        hSetEq ▸ atMostOneBad_of_prev hAtMost
          (fun P' hP' hb => ⟨(hBad' P' hP' hb).1, (hBad' P' hP' hb).2.2.2⟩), ?_⟩
      rw [← hSetEq]; omega
  | k' + 1, v₀ :: v₁ :: v₂ :: rest, pc, U, hk, hNd, hSub, hEdges, hEnd, hGe2, hNoShort, hAtMost => by
    have hv₀ : v₀ ∈ U := hSub (List.mem_toFinset.mpr List.mem_cons_self)
    have hv₁ : v₁ ∈ U :=
      hSub (List.mem_toFinset.mpr (List.mem_cons_of_mem v₀ List.mem_cons_self))
    have hv₂ : v₂ ∈ U :=
      hSub (List.mem_toFinset.mpr
        (List.mem_cons_of_mem v₀ (List.mem_cons_of_mem v₁ List.mem_cons_self)))
    obtain ⟨hv₀_not, hNd1⟩ := List.nodup_cons.mp hNd
    obtain ⟨hv₁_not, hNd2⟩ := List.nodup_cons.mp hNd1
    obtain ⟨hv₂_not, hNd3⟩ := List.nodup_cons.mp hNd2
    have h01_ne : v₀ ≠ v₁ := fun h => hv₀_not (h ▸ List.mem_cons_self)
    have h02_ne : v₀ ≠ v₂ := fun h =>
      hv₀_not (h ▸ List.mem_cons_of_mem v₁ List.mem_cons_self)
    have h12_ne : v₁ ≠ v₂ := fun h => hv₁_not (h ▸ List.mem_cons_self)
    have hEdge01 : c s(v₀, v₁) = 1 := hEdges s(v₀, v₁) List.mem_cons_self
    have hEdge12 : c s(v₁, v₂) = 1 :=
      hEdges s(v₁, v₂) (List.mem_cons_of_mem s(v₀, v₁) List.mem_cons_self)
    have hSub2 : (U.erase v₀).erase v₁ ⊆ U := Subset.trans (erase_subset _ _) (erase_subset _ _)
    have hTail2_sub : (v₂ :: rest).toFinset ⊆ (U.erase v₀).erase v₁ := by
      intro z hz
      have hz_mem : z ∈ v₂ :: rest := List.mem_toFinset.mp hz
      have hz_ne1 : z ≠ v₁ := fun h => hv₁_not (h ▸ hz_mem)
      have hz_ne0 : z ≠ v₀ := fun h => hv₀_not (List.mem_cons_of_mem v₁ (h ▸ hz_mem))
      have hzU : z ∈ U :=
        hSub (List.mem_toFinset.mpr (List.mem_cons_of_mem v₀ (List.mem_cons_of_mem v₁ hz_mem)))
      exact mem_erase.mpr ⟨hz_ne1, mem_erase.mpr ⟨hz_ne0, hzU⟩⟩
    have hEdges_t2 : ∀ e ∈ openChainEdges (v₂ :: rest), c e = 1 := fun e he =>
      hEdges e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
    have hk_t2 : (v₂ :: rest).length ≤ k' := by
      simp only [List.length_cons] at hk ⊢; omega
    have hSet2 : ((U.erase v₀).erase v₁) \ (v₂ :: rest).toFinset =
        U \ (v₀ :: v₁ :: v₂ :: rest).toFinset :=
      erase_two_sdiff_toFinset U v₀ v₁ (v₂ :: rest)
    by_cases hpart : partnerOf pc hEnd v₀ hv₀ = v₁
    · have h3 : 3 ≤ (pathFrom pc hEnd v₀ hv₀).length :=
        closed_pair_ge_three_of_noActiveShort hGe2 hEnd hNoShort hv₀ hv₁ hpart
      by_cases hgu : goodToFreeze A_pts pc hEnd v₀ hv₀
      · -- goodToFreeze v₀: freeze v₀ (≤ +3), then op_merge_step v₁ v₂ (≤ -3)!
        obtain ⟨hEnd₁, _, _, _, hGood₁, _⟩ := freeze_endpoint A_pts pc hGe2 hEnd hv₀
        have hv₁₁ : v₁ ∈ U.erase v₀ := mem_erase.mpr ⟨h01_ne.symm, hv₁⟩
        have hv₂₁ : v₂ ∈ U.erase v₀ := mem_erase.mpr ⟨h02_ne.symm, hv₂⟩
        have hpart₁ : partnerOf pc hEnd₁ v₁ hv₁₁ = v₀ :=
          (partnerOf_mono pc hEnd (erase_subset v₀ U) hv₁₁).trans
            (partnerOf_symm pc hEnd hv₀ hv₁ hpart)
        obtain ⟨pc₂, hEnd₂, hGe2₂, hPaths₂, hBad₂, _, _, hE₂, _, _⟩ :=
          op_merge_step A_pts pc hGe2 hEnd₁ hv₁₁ hv₂₁ h12_ne
            (by rw [hpart₁]; exact h02_ne) hEdge12
        have hSub3 : ((U.erase v₀).erase v₁).erase v₂ ⊆ U :=
          Subset.trans (erase_subset _ _) hSub2
        have hNoShort₂ : NoActiveShort (((U.erase v₀).erase v₁).erase v₂) pc₂ :=
          noActiveShort_of_merge_or_rotate hSub3 hNoShort
            (fun P' hP' => (hPaths₂ P' hP').imp (fun h => h.1) (fun h => by omega))
        have hAtMost₂ : AtMostOneBad A_pts (((U.erase v₀).erase v₁).erase v₂) pc₂ :=
          atMostOneBad_of_prev hAtMost fun P' hP' hb =>
            ⟨(hBad₂ P' hP' hb).1,
              (hGood₁ hgu).2 P' (hBad₂ P' hP' hb).1 (hBad₂ P' hP' hb).2.2.2⟩
        have hTail3_sub : rest.toFinset ⊆ ((U.erase v₀).erase v₁).erase v₂ := by
          intro z hz
          have hz_mem : z ∈ rest := List.mem_toFinset.mp hz
          have hz_ne2 : z ≠ v₂ := fun h => hv₂_not (h ▸ hz_mem)
          exact mem_erase.mpr ⟨hz_ne2,
            hTail2_sub (List.mem_toFinset.mpr (List.mem_cons_of_mem v₂ hz_mem))⟩
        have hEdges_t3 : ∀ e ∈ openChainEdges rest, c e = 1 := by
          cases rest with
          | nil => simp [openChainEdges]
          | cons v₃ tl =>
            exact fun e he => hEdges_t2 e (List.mem_cons_of_mem s(v₂, v₃) he)
        have hk_t3 : rest.length ≤ k' := by
          simp only [List.length_cons] at hk; omega
        have hSet3 : (((U.erase v₀).erase v₁).erase v₂) \ rest.toFinset =
            U \ (v₀ :: v₁ :: v₂ :: rest).toFinset :=
          erase_three_sdiff_toFinset U v₀ v₁ v₂ rest
        obtain ⟨pc', hEnd', hGe2', hNo', hAtMost', hE'⟩ :=
          cms_phase2 A_pts k' rest hk_t3 hNd3 hTail3_sub hEdges_t3 hEnd₂ hGe2₂ hNoShort₂ hAtMost₂
        have hE1 := (hGood₁ hgu).1
        exact ⟨pc', hSet3 ▸ hEnd', hGe2', hSet3 ▸ hNo', hSet3 ▸ hAtMost',
          hSet3 ▸ (by omega)⟩
      · -- ¬goodToFreeze v₀: op_rotate_closed_pair v₀ v₁ (≤ 0)
        obtain ⟨pc₁, hEnd₁, hGe2₁, hPaths₁, hBad₁, hE₁, _⟩ :=
          op_rotate_closed_pair A_pts pc hGe2 hEnd hv₀ hv₁ hpart h3 hEdge01 hgu
        have hNoShort₁ : NoActiveShort ((U.erase v₀).erase v₁) pc₁ :=
          noActiveShort_of_merge_or_rotate hSub2 hNoShort
            (fun P' hP' => (hPaths₁ P' hP').imp (fun h => h.1) (fun h => h.1))
        have hAtMost₁ : AtMostOneBad A_pts ((U.erase v₀).erase v₁) pc₁ :=
          atMostOneBad_of_prev hAtMost
            (fun P' hP' hb => ⟨(hBad₁ P' hP' hb).1, (hBad₁ P' hP' hb).2.2.2⟩)
        obtain ⟨pc', hEnd', hGe2', hNo', hAtMost', hE'⟩ :=
          cms_phase2 A_pts k' (v₂ :: rest) hk_t2 hNd2 hTail2_sub hEdges_t2
            hEnd₁ hGe2₁ hNoShort₁ hAtMost₁
        exact ⟨pc', hSet2 ▸ hEnd', hGe2', hSet2 ▸ hNo', hSet2 ▸ hAtMost',
          hSet2 ▸ (by omega)⟩
    · -- partner v₀ ≠ v₁: op_merge_step v₀ v₁ (≤ -3)
      obtain ⟨pc₁, hEnd₁, hGe2₁, hPaths₁, hBad₁, _, _, hE₁, _, _⟩ :=
        op_merge_step A_pts pc hGe2 hEnd hv₀ hv₁ h01_ne hpart hEdge01
      have hNoShort₁ : NoActiveShort ((U.erase v₀).erase v₁) pc₁ :=
        noActiveShort_of_merge_or_rotate hSub2 hNoShort
          (fun P' hP' => (hPaths₁ P' hP').imp (fun h => h.1) (fun h => by omega))
      have hAtMost₁ : AtMostOneBad A_pts ((U.erase v₀).erase v₁) pc₁ :=
        atMostOneBad_of_prev hAtMost
          (fun P' hP' hb => ⟨(hBad₁ P' hP' hb).1, (hBad₁ P' hP' hb).2.2.2⟩)
      obtain ⟨pc', hEnd', hGe2', hNo', hAtMost', hE'⟩ :=
        cms_phase2 A_pts k' (v₂ :: rest) hk_t2 hNd2 hTail2_sub hEdges_t2
          hEnd₁ hGe2₁ hNoShort₁ hAtMost₁
      exact ⟨pc', hSet2 ▸ hEnd', hGe2', hSet2 ▸ hNo', hSet2 ▸ hAtMost',
        hSet2 ▸ (by omega)⟩

/-!
## Section 4: Odd-Cycle Merging (`ocms_phase2` and `iterate_ocms_phase2`)
-/

private lemma select_oddCycle_rotation {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) {U : Finset (Fin N)} {pc : PathCover c S}
    (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length) (hEnd : IsEndpointSet pc U)
    (hAtMost : AtMostOneBad A_pts U pc)
    (C : SimpleCycle N) (hOdd : C.len % 2 = 1) (hSub : C.vertFinset ⊆ U) :
    ∃ i₀ : Fin C.len,
      partnerOf pc hEnd (C.verts i₀) (hSub (mem_image.mpr ⟨i₀, mem_univ i₀, rfl⟩)) ∉ C.vertFinset ∧
      ∀ x ∈ C.vertFinset, x ≠ C.verts i₀ →
        ∀ P ∈ pc.paths, IsBadHalfShort A_pts U P → x ∉ P := by
  by_cases hBadHit : ∃ P₀ ∈ pc.paths, ∃ i₀ : Fin C.len,
      IsBadHalfShort A_pts U P₀ ∧ C.verts i₀ ∈ P₀
  · rcases hBadHit with ⟨P₀, hP₀_in, i₀, hBad₀, hvi₀_P₀⟩
    have hvi₀_C : C.verts i₀ ∈ C.vertFinset := mem_image.mpr ⟨i₀, mem_univ i₀, rfl⟩
    have hvi₀_U : C.verts i₀ ∈ U := hSub hvi₀_C
    refine ⟨i₀, ?_, ?_⟩
    · intro hpC
      have hpU : partnerOf pc hEnd (C.verts i₀) hvi₀_U ∈ U := hSub hpC
      obtain ⟨_, _, hspec⟩ := partnerOf_spec pc hEnd hvi₀_U hP₀_in hvi₀_P₀
      rcases hBad₀ with ⟨_, hP₀_ne, h1 | h2⟩
      · obtain ⟨_, hvi₀_end⟩ := hEnd.2 (C.verts i₀) hvi₀_U P₀ hP₀_in hvi₀_P₀
        rcases hvi₀_end with hEq | hEq
        · have hp_eq : partnerOf pc hEnd (C.verts i₀) hvi₀_U = P₀.getLast hP₀_ne := by
            rw [hspec]; dsimp [otherEnd]; simp [hEq]
          exact h1.2.1 (hp_eq ▸ hpU)
        · exact h1.2.1 (hEq ▸ hvi₀_U)
      · obtain ⟨_, hvi₀_end⟩ := hEnd.2 (C.verts i₀) hvi₀_U P₀ hP₀_in hvi₀_P₀
        have hne_ends :=
          head_ne_getLast_of_nodup_ge_two hP₀_ne (pc.all_costOne P₀ hP₀_in).2.1 (hGe2 P₀ hP₀_in)
        rcases hvi₀_end with hEq | hEq
        · exact h2.2.1 (hEq ▸ hvi₀_U)
        · have hnot : C.verts i₀ ≠ P₀.head hP₀_ne := fun h => hne_ends (h.symm.trans hEq)
          have hp_eq : partnerOf pc hEnd (C.verts i₀) hvi₀_U = P₀.head hP₀_ne := by
            rw [hspec]; dsimp [otherEnd]; simp [hnot]
          exact h2.2.1 (hp_eq ▸ hpU)
    · intro x hxC hx_ne P hP_in hBadP hxP
      have hPP₀ : P = P₀ := hAtMost P hP_in P₀ hP₀_in hBadP hBad₀
      subst hPP₀
      have hxU : x ∈ U := hSub hxC
      obtain ⟨hP_ne, hx_end⟩ := hEnd.2 x hxU P hP_in hxP
      obtain ⟨_, hi₀_end⟩ := hEnd.2 (C.verts i₀) hvi₀_U P hP_in hvi₀_P₀
      rcases hBadP with ⟨_, hP_ne', h1 | h2⟩
      · have hhd_eq : P.head hP_ne = P.head hP_ne' := rfl
        have hlt_eq : P.getLast hP_ne = P.getLast hP_ne' := rfl
        rcases hx_end with hx1 | hx2
        · rcases hi₀_end with hi1 | hi2
          · exact hx_ne (hx1.trans hi1.symm)
          · exact h1.2.1 (hlt_eq ▸ hi2 ▸ hvi₀_U)
        · exact h1.2.1 (hlt_eq ▸ hx2 ▸ hxU)
      · have hhd_eq : P.head hP_ne = P.head hP_ne' := rfl
        rcases hx_end with hx1 | hx2
        · exact h2.2.1 (hhd_eq ▸ hx1 ▸ hxU)
        · rcases hi₀_end with hi1 | hi2
          · exact h2.2.1 (hhd_eq ▸ hi1 ▸ hvi₀_U)
          · exact hx_ne (hx2.trans hi2.symm)
  · -- Zero vertices of C lie on any IsBadHalfShort path; parity gives an outgoing partner!
    have hExOut : ∃ i₀ : Fin C.len,
        partnerOf pc hEnd (C.verts i₀) (hSub (mem_image.mpr ⟨i₀, mem_univ i₀, rfl⟩)) ∉
          C.vertFinset := by
      by_contra hAllIn
      push Not at hAllIn
      let g : ∀ x ∈ C.vertFinset, Fin N := fun x hx => partnerOf pc hEnd x (hSub hx)
      have hInv : ∀ (x : Fin N) (hx : x ∈ C.vertFinset),
          ∃ hg : g x hx ∈ C.vertFinset, g x hx ≠ x ∧ g (g x hx) hg = x := by
        intro x hx
        obtain ⟨k, _, rfl⟩ := mem_image.mp hx
        have hgk : g (C.verts k) hx ∈ C.vertFinset := hAllIn k
        refine ⟨hgk, partnerOf_ne_self pc hGe2 hEnd (hSub hx), ?_⟩
        exact partnerOf_symm pc hEnd (hSub hx) (hSub hgk) rfl
      have hEven := even_card_of_fixedPointFree_invol C.vertFinset.card C.vertFinset g le_rfl hInv
      rw [C.card_vertFinset] at hEven
      omega
    rcases hExOut with ⟨i₀, hi₀⟩
    refine ⟨i₀, hi₀, fun x hxC _ P hP_in hBadP hxP => ?_⟩
    obtain ⟨k, _, rfl⟩ := mem_image.mp hxC
    exact hBadHit ⟨P, hP_in, k, hBadP, hxP⟩

private lemma ocms_phase2 {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) {U : Finset (Fin N)} {pc : PathCover c S}
    (C : SimpleCycle N) (hOdd : C.len % 2 = 1) (hSub : C.vertFinset ⊆ U)
    (hcC : ∀ i : Fin C.len, c (C.edge i) = 1)
    (hEnd : IsEndpointSet pc U) (hGe2 : ∀ P ∈ pc.paths, 2 ≤ P.length)
    (hNoShort : NoActiveShort U pc) (hAtMost : AtMostOneBad A_pts U pc) :
    ∃ pc' : PathCover c S,
      IsEndpointSet pc' (U \ C.vertFinset) ∧
      (∀ P' ∈ pc'.paths, 2 ≤ P'.length) ∧
      NoActiveShort (U \ C.vertFinset) pc' ∧
      AtMostOneBad A_pts (U \ C.vertFinset) pc' ∧
      E_star A_pts pc' (U \ C.vertFinset) ≤ E_star A_pts pc U := by
  obtain ⟨i₀, hi₀_out, hi₀_nobad⟩ :=
    select_oddCycle_rotation A_pts hGe2 hEnd hAtMost C hOdd hSub
  let B := C.rot i₀
  have hB_len : B.len = C.len := rfl
  have hB_fs : B.vertFinset = C.vertFinset := C.rot_vertFinset i₀
  have hB_ge3 : 3 ≤ B.len := B.len_ge_three
  have hB_sub : B.vertFinset ⊆ U := hB_fs ▸ hSub
  have hcB : ∀ i : Fin B.len, c (B.edge i) = 1 := fun i => by
    rw [C.rot_edge_eq i₀ i]; exact hcC _
  let v₀ := B.verts ⟨0, by omega⟩
  let v₁ := B.verts ⟨1, by omega⟩
  let v₂ := B.verts ⟨2, by omega⟩
  have hv₀_eq : v₀ = C.verts i₀ := by
    dsimp [v₀, B, SimpleCycle.rot]; congr 1; ext; simp [Nat.mod_eq_of_lt i₀.2]
  have hv₀_B : v₀ ∈ B.vertFinset := mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
  have hv₁_B : v₁ ∈ B.vertFinset := mem_image.mpr ⟨⟨1, by omega⟩, mem_univ _, rfl⟩
  have hv₂_B : v₂ ∈ B.vertFinset := mem_image.mpr ⟨⟨2, by omega⟩, mem_univ _, rfl⟩
  have hv₀ : v₀ ∈ U := hB_sub hv₀_B
  have hv₁ : v₁ ∈ U := hB_sub hv₁_B
  have hv₂ : v₂ ∈ U := hB_sub hv₂_B
  have h01_ne : v₀ ≠ v₁ := fun h => by have := congrArg Fin.val (B.inj h); dsimp at this; omega
  have h02_ne : v₀ ≠ v₂ := fun h => by have := congrArg Fin.val (B.inj h); dsimp at this; omega
  have h12_ne : v₁ ≠ v₂ := fun h => by have := congrArg Fin.val (B.inj h); dsimp at this; omega
  have hp₀_out : partnerOf pc hEnd v₀ hv₀ ∉ B.vertFinset := by
    rw [hB_fs]
    have hEqPart : partnerOf pc hEnd v₀ hv₀ =
        partnerOf pc hEnd (C.verts i₀) (hSub (mem_image.mpr ⟨i₀, mem_univ i₀, rfl⟩)) := by
      congr 1
    rw [hEqPart]; exact hi₀_out
  have hv₁_nobad : ∀ P ∈ pc.paths, IsBadHalfShort A_pts U P → v₁ ∉ P :=
    hi₀_nobad v₁ (hB_fs ▸ hv₁_B) (hv₀_eq ▸ h01_ne.symm)
  have hEdge01 : c s(v₀, v₁) = 1 := by
    have heq : B.edge ⟨0, by omega⟩ = s(v₀, v₁) := by
      dsimp [v₀, v₁, SimpleCycle.edge, SimpleCycle.next]
      congr 2; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
    rw [← heq]; exact hcB _
  have hEdge12 : c s(v₁, v₂) = 1 := by
    have heq : B.edge ⟨1, by omega⟩ = s(v₁, v₂) := by
      dsimp [v₁, v₂, SimpleCycle.edge, SimpleCycle.next]
      congr 2; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
    rw [← heq]; exact hcB _
  rw [← hB_fs]
  by_cases hlen3 : B.len = 3
  · -- Triangle (B.len = 3): unified 2-case split on goodToFreeze v₁!
    have hEdge20 : c s(v₂, v₀) = 1 := by
      have heq : B.edge ⟨2, by omega⟩ = s(v₂, v₀) := by
        dsimp [v₂, v₀, SimpleCycle.edge, SimpleCycle.next]
        congr 2; ext; dsimp; rw [show (2 + 1) % B.len = 0 by rw [hlen3]]
      rw [← heq]; exact hcB _
    have hTriSet : ∀ x : Fin N, x ∈ B.vertFinset ↔ x = v₀ ∨ x = v₁ ∨ x = v₂ := by
      intro x
      simp only [SimpleCycle.vertFinset, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨k, rfl⟩
        have hk : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by have := k.2; omega
        rcases hk with h0 | h1 | h2
        · left; dsimp [v₀]; congr 1; ext; exact h0
        · right; left; dsimp [v₁]; congr 1; ext; exact h1
        · right; right; dsimp [v₂]; congr 1; ext; exact h2
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨0, by omega⟩, rfl⟩
        · exact ⟨⟨1, by omega⟩, rfl⟩
        · exact ⟨⟨2, by omega⟩, rfl⟩
    by_cases hg1 : goodToFreeze A_pts pc hEnd v₁ hv₁
    · -- Case 1: goodToFreeze v₁ -> freeze v₁ (≤ +3), then op_merge_step v₀ v₂ (≤ -3)!
      obtain ⟨hEnd₁, _, _, _, hGood₁, _⟩ := freeze_endpoint A_pts pc hGe2 hEnd hv₁
      have hv₀₁ : v₀ ∈ U.erase v₁ := mem_erase.mpr ⟨h01_ne, hv₀⟩
      have hv₂₁ : v₂ ∈ U.erase v₁ := mem_erase.mpr ⟨h12_ne.symm, hv₂⟩
      have hpart₀₁ : partnerOf pc hEnd₁ v₀ hv₀₁ ≠ v₂ := by
        rw [partnerOf_mono pc hEnd (erase_subset v₁ U) hv₀₁]
        exact fun h => hp₀_out (h ▸ hv₂_B)
      obtain ⟨pc₂, hEnd₂, hGe2₂, hPaths₂, hBad₂, _, _, hE₂, _, _⟩ :=
        op_merge_step A_pts pc hGe2 hEnd₁ hv₀₁ hv₂₁ h02_ne hpart₀₁
          (by simpa [Sym2.eq_swap] using hEdge20)
      have hSetEq : ((U.erase v₁).erase v₀).erase v₂ = U \ B.vertFinset := by
        ext z; simp only [mem_erase, mem_sdiff, hTriSet, not_or]
        exact ⟨fun ⟨hz2, hz0, hz1, hzU⟩ => ⟨hzU, hz0, hz1, hz2⟩,
          fun ⟨hzU, hz0, hz1, hz2⟩ => ⟨hz2, hz0, hz1, hzU⟩⟩
      have hSub3 : ((U.erase v₁).erase v₀).erase v₂ ⊆ U :=
        Subset.trans (erase_subset _ _) (Subset.trans (erase_subset _ _) (erase_subset _ _))
      have hNo₂ : NoActiveShort (((U.erase v₁).erase v₀).erase v₂) pc₂ :=
        noActiveShort_of_merge_or_rotate hSub3 hNoShort
          (fun P' hP' => (hPaths₂ P' hP').imp (fun h => h.1) (fun h => by omega))
      have hAt₂ : AtMostOneBad A_pts (((U.erase v₁).erase v₀).erase v₂) pc₂ :=
        atMostOneBad_of_prev hAtMost fun P' hP' hb =>
          ⟨(hBad₂ P' hP' hb).1,
            (hGood₁ hg1).2 P' (hBad₂ P' hP' hb).1 (hBad₂ P' hP' hb).2.2.2⟩
      have hE1 := (hGood₁ hg1).1
      exact ⟨pc₂, hSetEq ▸ hEnd₂, hGe2₂, hSetEq ▸ hNo₂, hSetEq ▸ hAt₂,
        hSetEq ▸ (by omega)⟩
    · -- Case 2: ¬goodToFreeze v₁ -> op_absorb_head_onto v₀ v₁ (≤ 0), then op_merge_step v₁ v₂ (≤ -3)!
      have h3_1 : 3 ≤ (pathFrom pc hEnd v₁ hv₁).length :=
        length_ge_three_of_not_goodToFreeze A_pts hGe2 hEnd hNoShort hv₁ hg1 hv₁_nobad
      have hp₀_ne_v₁ : partnerOf pc hEnd v₀ hv₀ ≠ v₁ := fun h => hp₀_out (h ▸ hv₁_B)
      obtain ⟨pc₁, hEnd₁, hGe2₁, hShort₁, hBad₁, hPart₁, hE₁⟩ :=
        op_absorb_head_onto A_pts pc hGe2 hEnd hv₀ hv₁ h01_ne hp₀_ne_v₁ hEdge01 h3_1 hg1
      have hv₁₁ : v₁ ∈ U.erase v₀ := mem_erase.mpr ⟨h01_ne.symm, hv₁⟩
      have hv₂₁ : v₂ ∈ U.erase v₀ := mem_erase.mpr ⟨h02_ne.symm, hv₂⟩
      have hNo₁ : NoActiveShort (U.erase v₀) pc₁ := by
        intro P' hP' hne ⟨h2, hhd, hlt⟩
        obtain ⟨hIn, hhdU, hltU⟩ := hShort₁ P' hP' hne h2 hhd hlt
        exact hNoShort P' hIn hne ⟨h2, hhdU, hltU⟩
      have hAt₁ : AtMostOneBad A_pts (U.erase v₀) pc₁ :=
        atMostOneBad_of_prev hAtMost
          (fun P' hP' hb => ⟨(hBad₁ P' hP' hb).1, (hBad₁ P' hP' hb).2.2.2⟩)
      have hpart₁_ne2 : partnerOf pc₁ hEnd₁ v₁ hv₁₁ ≠ v₂ := by
        rw [hPart₁]; exact fun h => hp₀_out (h ▸ hv₂_B)
      obtain ⟨pc₂, hEnd₂, hGe2₂, hPaths₂, hBad₂, _, _, hE₂, _, _⟩ :=
        op_merge_step A_pts pc₁ hGe2₁ hEnd₁ hv₁₁ hv₂₁ h12_ne hpart₁_ne2 hEdge12
      have hSetEq : ((U.erase v₀).erase v₁).erase v₂ = U \ B.vertFinset := by
        ext z; simp only [mem_erase, mem_sdiff, hTriSet, not_or]
        exact ⟨fun ⟨hz2, hz1, hz0, hzU⟩ => ⟨hzU, hz0, hz1, hz2⟩,
          fun ⟨hzU, hz0, hz1, hz2⟩ => ⟨hz2, hz1, hz0, hzU⟩⟩
      have hSub2 : ((U.erase v₀).erase v₁).erase v₂ ⊆ U.erase v₀ :=
        Subset.trans (erase_subset _ _) (erase_subset _ _)
      have hNo₂ : NoActiveShort (((U.erase v₀).erase v₁).erase v₂) pc₂ :=
        noActiveShort_of_merge_or_rotate hSub2 hNo₁
          (fun P' hP' => (hPaths₂ P' hP').imp (fun h => h.1) (fun h => by omega))
      have hAt₂ : AtMostOneBad A_pts (((U.erase v₀).erase v₁).erase v₂) pc₂ :=
        atMostOneBad_of_prev hAt₁
          (fun P' hP' hb => ⟨(hBad₂ P' hP' hb).1, (hBad₂ P' hP' hb).2.2.2⟩)
      exact ⟨pc₂, hSetEq ▸ hEnd₂, hGe2₂, hSetEq ▸ hNo₂, hSetEq ▸ hAt₂,
        hSetEq ▸ (by omega)⟩
  · -- Odd cycle of length ≥ 5: 2 merges (-6) + cms_phase2 on remaining B.len - 4 chain (+6) = 0!
    have hB_ge5 : 5 ≤ B.len := by omega
    let v₃ := B.verts ⟨3, by omega⟩
    let v_last := B.verts ⟨B.len - 1, by omega⟩
    have hv₃_B : v₃ ∈ B.vertFinset := mem_image.mpr ⟨⟨3, by omega⟩, mem_univ _, rfl⟩
    have hvl_B : v_last ∈ B.vertFinset := mem_image.mpr ⟨⟨B.len - 1, by omega⟩, mem_univ _, rfl⟩
    have hv₃ : v₃ ∈ U := hB_sub hv₃_B
    have hvl : v_last ∈ U := hB_sub hvl_B
    have hl0_ne : v_last ≠ v₀ := fun h => by
      have := congrArg Fin.val (B.inj h); dsimp at this; omega
    have hl1_ne : v_last ≠ v₁ := fun h => by
      have := congrArg Fin.val (B.inj h); dsimp at this; omega
    have hl2_ne : v_last ≠ v₂ := fun h => by
      have := congrArg Fin.val (B.inj h); dsimp at this; omega
    have h03_ne : v₀ ≠ v₃ := fun h => by have := congrArg Fin.val (B.inj h); dsimp at this; omega
    have h13_ne : v₁ ≠ v₃ := fun h => by have := congrArg Fin.val (B.inj h); dsimp at this; omega
    have h23_ne : v₂ ≠ v₃ := fun h => by have := congrArg Fin.val (B.inj h); dsimp at this; omega
    have hcB_open : ∀ (i : Fin B.len), i.1 + 1 < B.len → c (B.edge i) = 1 := fun i _ => hcB i
    by_cases hpart12 : partnerOf pc hEnd v₁ hv₁ = v₂
    · -- Pattern 2: merge (v₀, v₁), then merge (v₂, v₃), then cms_phase2 on indices 4 .. B.len - 1
      have hp₀_ne1 : partnerOf pc hEnd v₀ hv₀ ≠ v₁ := fun h => hp₀_out (h ▸ hv₁_B)
      obtain ⟨pc₁, hEnd₁, hGe2₁, hPaths₁, hBad₁, hPart₁, _, hE₁, _, _⟩ :=
        op_merge_step A_pts pc hGe2 hEnd hv₀ hv₁ h01_ne hp₀_ne1 hEdge01
      have hSub₁ : (U.erase v₀).erase v₁ ⊆ U := Subset.trans (erase_subset _ _) (erase_subset _ _)
      have hNo₁ : NoActiveShort ((U.erase v₀).erase v₁) pc₁ :=
        noActiveShort_of_merge_or_rotate hSub₁ hNoShort
          (fun P' hP' => (hPaths₁ P' hP').imp (fun h => h.1) (fun h => by omega))
      have hAt₁ : AtMostOneBad A_pts ((U.erase v₀).erase v₁) pc₁ :=
        atMostOneBad_of_prev hAtMost
          (fun P' hP' hb => ⟨(hBad₁ P' hP' hb).1, (hBad₁ P' hP' hb).2.2.2⟩)
      have hv₂₁ : v₂ ∈ (U.erase v₀).erase v₁ :=
        mem_erase.mpr ⟨h12_ne.symm, mem_erase.mpr ⟨h02_ne.symm, hv₂⟩⟩
      have hv₃₁ : v₃ ∈ (U.erase v₀).erase v₁ :=
        mem_erase.mpr ⟨h13_ne.symm, mem_erase.mpr ⟨h03_ne.symm, hv₃⟩⟩
      have hpart₂₁ : partnerOf pc₁ hEnd₁ v₂ hv₂₁ ≠ v₃ := by
        have hv₂_ne_p₀ : v₂ ≠ partnerOf pc hEnd v₀ hv₀ := fun h => hp₀_out (h ▸ hv₂_B)
        rw [hPart₁ v₂ hv₂₁,
          ite_eq_right_iff.mpr (fun h => absurd h hv₂_ne_p₀),
          ite_eq_left_iff.mpr (fun h => absurd hpart12.symm h)]
        exact fun h => hp₀_out (h ▸ hv₃_B)
      have hEdge23 : c s(v₂, v₃) = 1 := by
        have heq : B.edge ⟨2, by omega⟩ = s(v₂, v₃) := by
          dsimp [v₂, v₃, SimpleCycle.edge, SimpleCycle.next]
          congr 2; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
        rw [← heq]; exact hcB _
      obtain ⟨pc₂, hEnd₂, hGe2₂, hPaths₂, hBad₂, _, _, hE₂, _, _⟩ :=
        op_merge_step A_pts pc₁ hGe2₁ hEnd₁ hv₂₁ hv₃₁ h23_ne hpart₂₁ hEdge23
      have hSub₂ : (((U.erase v₀).erase v₁).erase v₂).erase v₃ ⊆ (U.erase v₀).erase v₁ :=
        Subset.trans (erase_subset _ _) (erase_subset _ _)
      have hNo₂ : NoActiveShort ((((U.erase v₀).erase v₁).erase v₂).erase v₃) pc₂ :=
        noActiveShort_of_merge_or_rotate hSub₂ hNo₁
          (fun P' hP' => (hPaths₂ P' hP').imp (fun h => h.1) (fun h => by omega))
      have hAt₂ : AtMostOneBad A_pts ((((U.erase v₀).erase v₁).erase v₂).erase v₃) pc₂ :=
        atMostOneBad_of_prev hAt₁
          (fun P' hP' hb => ⟨(hBad₂ P' hP' hb).1, (hBad₂ P' hP' hb).2.2.2⟩)
      let L_rem := cycleSublist B 4 (B.len - 4) (by omega)
      obtain ⟨hL_len, hL_nd, hL_cost, hL_mem, _⟩ :=
        cycleSublist_props B hcB_open 4 (B.len - 4) (by omega)
      have hL_sub : L_rem.toFinset ⊆ (((U.erase v₀).erase v₁).erase v₂).erase v₃ := by
        intro z hz
        obtain ⟨k, hk1, hk2, rfl⟩ := (hL_mem z).mp (List.mem_toFinset.mp hz)
        have hne3 : B.verts k ≠ v₃ := fun h => by have := congrArg Fin.val (B.inj h); dsimp at this; omega
        have hne2 : B.verts k ≠ v₂ := fun h => by have := congrArg Fin.val (B.inj h); dsimp at this; omega
        have hne1 : B.verts k ≠ v₁ := fun h => by have := congrArg Fin.val (B.inj h); dsimp at this; omega
        have hne0 : B.verts k ≠ v₀ := fun h => by have := congrArg Fin.val (B.inj h); dsimp at this; omega
        exact mem_erase.mpr ⟨hne3, mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1,
          mem_erase.mpr ⟨hne0, hB_sub (mem_image.mpr ⟨k, mem_univ k, rfl⟩)⟩⟩⟩⟩
      obtain ⟨pc₃, hEnd₃, hGe2₃, hNo₃, hAt₃, hE₃⟩ :=
        cms_phase2 A_pts L_rem.length L_rem le_rfl hL_nd hL_sub hL_cost hEnd₂ hGe2₂ hNo₂ hAt₂
      have hSetEq : ((((U.erase v₀).erase v₁).erase v₂).erase v₃) \ L_rem.toFinset =
          U \ B.vertFinset := by
        ext z
        dsimp only [L_rem]
        simp only [mem_sdiff, mem_erase, List.mem_toFinset, hL_mem]
        constructor
        · rintro ⟨⟨hz3, hz2, hz1, hz0, hzU⟩, hnotL⟩
          refine ⟨hzU, fun hzB => ?_⟩
          obtain ⟨k, _, rfl⟩ := mem_image.mp hzB
          by_cases hk4 : 4 ≤ k.1
          · exact hnotL ⟨k, hk4, by have := k.2; omega, rfl⟩
          · have hk03 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
            rcases hk03 with h0 | h1 | h2 | h3'
            · exact hz0 (by dsimp [v₀]; congr 1; ext; exact h0)
            · exact hz1 (by dsimp [v₁]; congr 1; ext; exact h1)
            · exact hz2 (by dsimp [v₂]; congr 1; ext; exact h2)
            · exact hz3 (by dsimp [v₃]; congr 1; ext; exact h3')
        · rintro ⟨hzU, hzNotB⟩
          refine ⟨⟨fun h => hzNotB (h ▸ hv₃_B), fun h => hzNotB (h ▸ hv₂_B),
            fun h => hzNotB (h ▸ hv₁_B), fun h => hzNotB (h ▸ hv₀_B), hzU⟩, ?_⟩
          rintro ⟨k, _, _, rfl⟩
          exact hzNotB (mem_image.mpr ⟨k, mem_univ k, rfl⟩)
      exact ⟨pc₃, hSetEq ▸ hEnd₃, hGe2₃, hSetEq ▸ hNo₃, hSetEq ▸ hAt₃,
        hSetEq ▸ (by omega)⟩
    · -- Pattern 1: merge (v_last, v₀), then merge (v₁, v₂), then cms_phase2 on indices 3 .. B.len - 2
      have hpart_l0 : partnerOf pc hEnd v_last hvl ≠ v₀ := fun h =>
        hp₀_out ((partnerOf_symm pc hEnd hvl hv₀ h) ▸ hvl_B)
      have hEdgel0 : c s(v_last, v₀) = 1 := by
        have heq : B.edge ⟨B.len - 1, by omega⟩ = s(v_last, v₀) := by
          dsimp [v_last, v₀, SimpleCycle.edge, SimpleCycle.next]
          congr 2; ext; dsimp
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        rw [← heq]; exact hcB _
      obtain ⟨pc₁, hEnd₁, hGe2₁, hPaths₁, hBad₁, hPart₁, _, hE₁, _, _⟩ :=
        op_merge_step A_pts pc hGe2 hEnd hvl hv₀ hl0_ne hpart_l0 hEdgel0
      have hSub₁ : (U.erase v_last).erase v₀ ⊆ U := Subset.trans (erase_subset _ _) (erase_subset _ _)
      have hNo₁ : NoActiveShort ((U.erase v_last).erase v₀) pc₁ :=
        noActiveShort_of_merge_or_rotate hSub₁ hNoShort
          (fun P' hP' => (hPaths₁ P' hP').imp (fun h => h.1) (fun h => by omega))
      have hAt₁ : AtMostOneBad A_pts ((U.erase v_last).erase v₀) pc₁ :=
        atMostOneBad_of_prev hAtMost
          (fun P' hP' hb => ⟨(hBad₁ P' hP' hb).1, (hBad₁ P' hP' hb).2.2.2⟩)
      have hv₁₁ : v₁ ∈ (U.erase v_last).erase v₀ :=
        mem_erase.mpr ⟨h01_ne.symm, mem_erase.mpr ⟨hl1_ne.symm, hv₁⟩⟩
      have hv₂₁ : v₂ ∈ (U.erase v_last).erase v₀ :=
        mem_erase.mpr ⟨h02_ne.symm, mem_erase.mpr ⟨hl2_ne.symm, hv₂⟩⟩
      have hpart₁₂ : partnerOf pc₁ hEnd₁ v₁ hv₁₁ ≠ v₂ := by
        rw [hPart₁ v₁ hv₁₁]
        have hv₁_ne_p₀ : v₁ ≠ partnerOf pc hEnd v₀ hv₀ := fun h => hp₀_out (h ▸ hv₁_B)
        by_cases h1 : v₁ = partnerOf pc hEnd v_last hvl
        · simp only [h1, ↓reduceIte]
          exact fun h => hp₀_out (h ▸ hv₂_B)
        · simp only [h1, hv₁_ne_p₀, ↓reduceIte]
          exact hpart12
      obtain ⟨pc₂, hEnd₂, hGe2₂, hPaths₂, hBad₂, _, _, hE₂, _, _⟩ :=
        op_merge_step A_pts pc₁ hGe2₁ hEnd₁ hv₁₁ hv₂₁ h12_ne hpart₁₂ hEdge12
      have hSub₂ : (((U.erase v_last).erase v₀).erase v₁).erase v₂ ⊆ (U.erase v_last).erase v₀ :=
        Subset.trans (erase_subset _ _) (erase_subset _ _)
      have hNo₂ : NoActiveShort ((((U.erase v_last).erase v₀).erase v₁).erase v₂) pc₂ :=
        noActiveShort_of_merge_or_rotate hSub₂ hNo₁
          (fun P' hP' => (hPaths₂ P' hP').imp (fun h => h.1) (fun h => by omega))
      have hAt₂ : AtMostOneBad A_pts ((((U.erase v_last).erase v₀).erase v₁).erase v₂) pc₂ :=
        atMostOneBad_of_prev hAt₁
          (fun P' hP' hb => ⟨(hBad₂ P' hP' hb).1, (hBad₂ P' hP' hb).2.2.2⟩)
      let L_rem := cycleSublist B 3 (B.len - 4) (by omega)
      obtain ⟨hL_len, hL_nd, hL_cost, hL_mem, _⟩ :=
        cycleSublist_props B hcB_open 3 (B.len - 4) (by omega)
      have hL_sub : L_rem.toFinset ⊆ (((U.erase v_last).erase v₀).erase v₁).erase v₂ := by
        intro z hz
        obtain ⟨k, hk1, hk2, rfl⟩ := (hL_mem z).mp (List.mem_toFinset.mp hz)
        have hne2 : B.verts k ≠ v₂ := fun h => by have := congrArg Fin.val (B.inj h); dsimp at this; omega
        have hne1 : B.verts k ≠ v₁ := fun h => by have := congrArg Fin.val (B.inj h); dsimp at this; omega
        have hne0 : B.verts k ≠ v₀ := fun h => by have := congrArg Fin.val (B.inj h); dsimp at this; omega
        have hnel : B.verts k ≠ v_last := fun h => by have := congrArg Fin.val (B.inj h); dsimp at this; omega
        exact mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, mem_erase.mpr ⟨hne0,
          mem_erase.mpr ⟨hnel, hB_sub (mem_image.mpr ⟨k, mem_univ k, rfl⟩)⟩⟩⟩⟩
      obtain ⟨pc₃, hEnd₃, hGe2₃, hNo₃, hAt₃, hE₃⟩ :=
        cms_phase2 A_pts L_rem.length L_rem le_rfl hL_nd hL_sub hL_cost hEnd₂ hGe2₂ hNo₂ hAt₂
      have hSetEq : ((((U.erase v_last).erase v₀).erase v₁).erase v₂) \ L_rem.toFinset =
          U \ B.vertFinset := by
        ext z
        dsimp only [L_rem]
        simp only [mem_sdiff, mem_erase, List.mem_toFinset, hL_mem]
        constructor
        · rintro ⟨⟨hz2, hz1, hz0, hzl, hzU⟩, hnotL⟩
          refine ⟨hzU, fun hzB => ?_⟩
          obtain ⟨k, _, rfl⟩ := mem_image.mp hzB
          by_cases hkmid : 3 ≤ k.1 ∧ k.1 < 3 + (B.len - 4)
          · exact hnotL ⟨k, hkmid.1, hkmid.2, rfl⟩
          · have hk4 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = B.len - 1 := by
              have := k.2; omega
            rcases hk4 with h0 | h1 | h2 | hl
            · exact hz0 (by dsimp [v₀]; congr 1; ext; exact h0)
            · exact hz1 (by dsimp [v₁]; congr 1; ext; exact h1)
            · exact hz2 (by dsimp [v₂]; congr 1; ext; exact h2)
            · exact hzl (by dsimp [v_last]; congr 1; ext; exact hl)
        · rintro ⟨hzU, hzNotB⟩
          refine ⟨⟨fun h => hzNotB (h ▸ hv₂_B), fun h => hzNotB (h ▸ hv₁_B),
            fun h => hzNotB (h ▸ hv₀_B), fun h => hzNotB (h ▸ hvl_B), hzU⟩, ?_⟩
          rintro ⟨k, _, _, rfl⟩
          exact hzNotB (mem_image.mpr ⟨k, mem_univ k, rfl⟩)
      exact ⟨pc₃, hSetEq ▸ hEnd₃, hGe2₃, hSetEq ▸ hNo₃, hSetEq ▸ hAt₃,
        hSetEq ▸ (by omega)⟩

private lemma sdiff_sdiff_union {N : ℕ} (A B C : Finset (Fin N)) :
    (A \ B) \ C = A \ (B ∪ C) := by
  ext z; simp only [mem_sdiff, mem_union, not_or, and_assoc]

private lemma iterate_ocms_phase2 {N : ℕ} {c : Sym2 (Fin N) → ℝ} {S : Finset (Fin N)}
    (A_pts : Finset (Fin N)) :
    ∀ (cs : List (SimpleCycle N)) {pc : PathCover c S} {U : Finset (Fin N)},
      (∀ C ∈ cs, C.len % 2 = 1) →
      cs.Pairwise (fun A B => Disjoint A.vertFinset B.vertFinset) →
      (∀ C ∈ cs, C.vertFinset ⊆ U) →
      (∀ C ∈ cs, ∀ i : Fin C.len, c (C.edge i) = 1) →
      IsEndpointSet pc U →
      (∀ P ∈ pc.paths, 2 ≤ P.length) →
      NoActiveShort U pc →
      AtMostOneBad A_pts U pc →
      ∃ pc' : PathCover c S,
        (∀ P' ∈ pc'.paths, 2 ≤ P'.length) ∧
        E_star A_pts pc' (U \ cycleListUnion cs) ≤ E_star A_pts pc U
  | [], pc, _, _, _, _, _, _, hGe2, _, _ => by
    simp only [cycleListUnion, sdiff_empty]
    exact ⟨pc, hGe2, le_rfl⟩
  | C :: rest, pc, U, hOdd, hPw, hSub, hCost, hEnd, hGe2, hNoShort, hAtMost => by
    rcases List.pairwise_cons.mp hPw with ⟨hC_disj, hPw_rest⟩
    obtain ⟨pc₁, hEnd₁, hGe2₁, hNo₁, hAt₁, hE₁⟩ :=
      ocms_phase2 A_pts C (hOdd C List.mem_cons_self) (hSub C List.mem_cons_self)
        (hCost C List.mem_cons_self) hEnd hGe2 hNoShort hAtMost
    have hRestSub : ∀ D ∈ rest, D.vertFinset ⊆ U \ C.vertFinset := fun D hD =>
      Finset.subset_sdiff.mpr ⟨hSub D (List.mem_cons_of_mem C hD), (hC_disj D hD).symm⟩
    obtain ⟨pc', hGe2', hE'⟩ :=
      iterate_ocms_phase2 A_pts rest
        (fun D hD => hOdd D (List.mem_cons_of_mem C hD))
        hPw_rest hRestSub
        (fun D hD => hCost D (List.mem_cons_of_mem C hD))
        hEnd₁ hGe2₁ hNo₁ hAt₁
    have hSdiff : (U \ C.vertFinset) \ cycleListUnion rest = U \ cycleListUnion (C :: rest) := by
      simp only [cycleListUnion, sdiff_sdiff_union]
    exact ⟨pc', hGe2', hSdiff ▸ (hE'.trans hE₁)⟩

/-!
## Section 5: Initial Potential Bounds and Main Anchored `1`-Path Merger Theorem
-/

private lemma sum_three_add_pathPhiWeight_le {N : ℕ} (A_pts U₀ : Finset (Fin N)) :
    ∀ (L : List (List (Fin N))),
      (∀ Q ∈ L, 2 ≤ Q.length ∧ ∀ hQ : Q ≠ [], Q.head hQ ∈ U₀ ∧ Q.getLast hQ ∈ U₀) →
      3 * (L.length : ℤ) + (L.map (pathPhiWeight A_pts U₀)).sum ≤ ((L.map List.length).sum : ℤ)
  | [], _ => by simp
  | Q :: tl, hAll => by
    obtain ⟨hQ2, hQEnds⟩ := hAll Q List.mem_cons_self
    have hQne : Q ≠ [] := by intro h; simp [h] at hQ2
    have hW0 : pathWStar A_pts U₀ Q = 0 :=
      pathWStar_of_both_mem_U A_pts U₀ hQ2 hQne (hQEnds hQne).1 (hQEnds hQne).2
    have hQ_le : 3 + pathPhiWeight A_pts U₀ Q ≤ (Q.length : ℤ) := by
      dsimp [pathPhiWeight]
      rw [hW0]
      by_cases hlen2 : Q.length = 2
      · have hs1 : shortActInd U₀ Q = 1 := by
          unfold shortActInd
          exact ite_eq_left_iff.mpr fun hnot => absurd ⟨hlen2, hQEnds⟩ hnot
        have hl0 : long5ActInd U₀ Q = 0 := by
          unfold long5ActInd
          exact ite_eq_right_iff.mpr fun ⟨h5, _⟩ => absurd h5 (by omega)
        rw [hs1, hl0]; omega
      · have hs0 : shortActInd U₀ Q = 0 := by
          unfold shortActInd
          exact ite_eq_right_iff.mpr fun ⟨h2, _⟩ => absurd h2 hlen2
        rw [hs0]
        by_cases h5 : 5 ≤ Q.length
        · have hl1 : long5ActInd U₀ Q ≤ 1 := (long5ActInd_bounds U₀ Q).2
          omega
        · have hl0 : long5ActInd U₀ Q = 0 := by
            unfold long5ActInd
            exact ite_eq_right_iff.mpr fun ⟨h5', _⟩ => absurd h5' h5
          rw [hl0]; omega
    have ih := sum_three_add_pathPhiWeight_le A_pts U₀ tl
      (fun R hR => hAll R (List.mem_cons_of_mem Q hR))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    omega

private lemma sum_three_le_of_ge_three {N : ℕ} :
    ∀ (L : List (List (Fin N))),
      (∀ Q ∈ L, 3 ≤ Q.length) →
      3 * L.length ≤ (L.map List.length).sum ∧
      ∀ A_pts U₀ : Finset (Fin N),
        (∀ Q ∈ L, ∀ hQ : Q ≠ [], Q.head hQ ∈ U₀ ∧ Q.getLast hQ ∈ U₀) →
        (L.map (pathWStar A_pts U₀)).sum = 0
  | [], _ => ⟨by simp, fun _ _ _ => by simp⟩
  | Q :: tl, h3 => by
    have hQ3 : 3 ≤ Q.length := h3 Q List.mem_cons_self
    have hQne : Q ≠ [] := by intro h; simp [h] at hQ3
    obtain ⟨ih_len, ih_sum⟩ :=
      sum_three_le_of_ge_three tl (fun R hR => h3 R (List.mem_cons_of_mem Q hR))
    refine ⟨by simp only [List.length_cons, List.map_cons, List.sum_cons]; omega, ?_⟩
    intro A_pts U₀ hEnds
    simp only [List.map_cons, List.sum_cons]
    have hW0 : pathWStar A_pts U₀ Q = 0 :=
      pathWStar_of_both_mem_U A_pts U₀ (by omega) hQne
        (hEnds Q List.mem_cons_self hQne).1 (hEnds Q List.mem_cons_self hQne).2
    rw [hW0, ih_sum A_pts U₀ (fun R hR => hEnds R (List.mem_cons_of_mem Q hR)), add_zero]

private lemma split_oddCycles_at_mem {N : ℕ} :
    ∀ (cs : List (SimpleCycle N)) {A : SimpleCycle N},
      cs.Pairwise (fun X Y => Disjoint X.vertFinset Y.vertFinset) →
      A ∈ cs →
      ∃ rest : List (SimpleCycle N),
        rest.Pairwise (fun X Y => Disjoint X.vertFinset Y.vertFinset) ∧
        (∀ C ∈ rest, C ∈ cs ∧ Disjoint A.vertFinset C.vertFinset) ∧
        cycleListUnion cs = A.vertFinset ∪ cycleListUnion rest
  | [], _, _, h => by simp at h
  | C :: tl, A, hPw, hMem => by
    rcases List.pairwise_cons.mp hPw with ⟨hC_disj, hPw_tl⟩
    by_cases hAC : A = C
    · subst hAC
      exact ⟨tl, hPw_tl,
        fun D hD => ⟨List.mem_cons_of_mem A hD, hC_disj D hD⟩,
        by simp [cycleListUnion]⟩
    · have hAtl : A ∈ tl := (List.mem_cons.mp hMem).resolve_left hAC
      obtain ⟨rest, hPw_r, hSub_r, hUn_r⟩ := split_oddCycles_at_mem tl hPw_tl hAtl
      refine ⟨C :: rest, ?_, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨fun D hD => hC_disj D (hSub_r D hD).1, hPw_r⟩
      · intro D hD
        rcases List.mem_cons.mp hD with rfl | hDr
        · exact ⟨List.mem_cons_self, (hC_disj A hAtl).symm⟩
        · exact ⟨List.mem_cons_of_mem C (hSub_r D hDr).1, (hSub_r D hDr).2⟩
      · simp only [cycleListUnion, hUn_r, ← Finset.union_assoc, Finset.union_comm C.vertFinset A.vertFinset]

/-- **Main Pure-Cycle & Anchored `1`-Path Merger Theorem**:
For any reduced `(1,2)`-TSP Subtour-LP point `x ∈ subtourLP N` (`3 ≤ N`,
`(N : ℝ) ≤ lpCost c x < (N : ℝ) + 1`), extracts pairwise vertex-disjoint pure cost-`1` cycles
`C : Fin m → PureCycle c` and complement `V_np : Finset (Fin N)` such that either:
- **Case A**: `(N : ℝ) ≤ lpCost c x` and for every `A_pts : Finset (Fin N)` there exists
  `pc_np : PathCover c V_np` (`∀ P ∈ pc_np.paths, 2 ≤ P.length`) with
  `E_star A_pts pc_np ∅ ≤ (V_np.card : ℤ)`; or
- **Case B**: `(N : ℝ) + 1 / 2 ≤ lpCost c x` and for every `A_pts : Finset (Fin N)` there exists
  `pc_np : PathCover c V_np` (`∀ P ∈ pc_np.paths, 2 ≤ P.length`) with
  `E_star A_pts pc_np ∅ ≤ (V_np.card : ℤ) + 7`. -/
theorem exists_pureCycles_and_anchored_onePath_merger {N : ℕ} (hN : 3 ≤ N)
    {c x : Sym2 (Fin N) → ℝ} (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP N)
    (hlo : (N : ℝ) ≤ lpCost c x) (hhi : lpCost c x < (N : ℝ) + 1) :
    ∃ (m : ℕ) (C : Fin m → PureCycle c) (V_np : Finset (Fin N)),
      (∀ i j : Fin m, i ≠ j → Disjoint (C i).verts.toFinset (C j).verts.toFinset) ∧
      (∀ i : Fin m, Disjoint (C i).verts.toFinset V_np) ∧
      (∀ v : Fin N, v ∈ V_np ∨ ∃ i : Fin m, v ∈ (C i).verts) ∧
      (((N : ℝ) ≤ lpCost c x ∧
        ∀ A_pts : Finset (Fin N), ∃ pc_np : PathCover c V_np,
          (∀ P ∈ pc_np.paths, 2 ≤ P.length) ∧
          E_star A_pts pc_np ∅ ≤ (V_np.card : ℤ)) ∨
       ((N : ℝ) + (1 : ℝ) / 2 ≤ lpCost c x ∧
        ∀ A_pts : Finset (Fin N), ∃ pc_np : PathCover c V_np,
          (∀ P ∈ pc_np.paths, 2 ≤ P.length) ∧
          E_star A_pts pc_np ∅ ≤ (V_np.card : ℤ) + 7)) := by
  obtain ⟨y, oddCycles, hHI, hCase⟩ :=
    exists_costPreserving_canonical_f2m hN hc hx hlo hhi
  obtain ⟨onePaths, intCycles, hPs, hPwPs, hTwoLen, hFEnds, hFOnlyEnds, hCardSum,
      hPwCycs, hCycs, hCov⟩ := decompose_oneEdges hHI
  let V_np := pathListUnion onePaths
  let U₀ := fracVerts y
  have hOddVertUnion : cycleListUnion oddCycles = U₀ := by
    ext v; rw [mem_cycleListUnion_iff, mem_fracVerts_iff_exists_oddCycle hHI]
  have hOneSubSupp : oneEdges y ⊆ suppEdges y := fun e he => by
    rcases mem_filter.mp he with ⟨heEdge, hy1⟩
    exact mem_filter.mpr ⟨heEdge, by linarith⟩
  have hFracSubSupp : fracEdges y ⊆ suppEdges y := fun e he => by
    obtain ⟨heEdge, hgt0, _⟩ := mem_fracEdges_iff.mp he
    exact mem_filter.mpr ⟨heEdge, hgt0⟩
  -- Every edge in `oneEdges y` has cost `1` in BOTH Case A and Case B!
  have hOneCost1 : ∀ e ∈ oneEdges y, c e = 1 := by
    intro e he
    rcases hCase with ⟨hAll1, _, _⟩ | ⟨_, A, i_es, es, hA, hi_es, hO1, _⟩
    · exact hAll1 e (hOneSubSupp he)
    · refine hO1 e (hOneSubSupp he) fun hEq => ?_
      have hes_frac : es ∈ fracEdges y :=
        hHI.2.2.2.1 A hA (hi_es ▸ mem_image.mpr ⟨i_es, mem_univ i_es, rfl⟩)
      have hy_half : y es = (1 : ℝ) / 2 := hHI.2.2.2.2.2 es hes_frac
      have hy_one : y e = 1 := (mem_filter.mp he).2
      rw [hEq] at hy_one; linarith
  -- Convert `intCycles` directly into pairwise-disjoint `PureCycle c`s
  have hIntCost1 : ∀ C ∈ intCycles, ∀ i : Fin C.len, c (C.edge i) = 1 := fun C hC i =>
    hOneCost1 (C.edge i) ((hCycs C hC).1 (mem_image.mpr ⟨i, mem_univ i, rfl⟩))
  obtain ⟨pureList, hPwPure, hPureSub, hPureCov⟩ :=
    intCycles_to_pureCycles intCycles hPwCycs hIntCost1
  let m := pureList.length
  let C_fn : Fin m → PureCycle c := fun i => pureList[i.1]'i.2
  have hDisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C_fn i).verts.toFinset (C_fn j).verts.toFinset := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hPwPure) i.1 j.1 i.2 j.2 hlt
    · exact ((List.pairwise_iff_getElem.mp hPwPure) j.1 i.1 j.2 i.2 hgt).symm
  have hDisjIntNp : Disjoint (cycleListUnion intCycles) V_np := by
    refine Finset.disjoint_left.mpr fun z hzInt hzNp => ?_
    obtain ⟨C, hC, hzC⟩ := (mem_cycleListUnion_iff z intCycles).mp hzInt
    exact Finset.disjoint_left.mp (hCycs C hC).2 hzC hzNp
  have hDisjNp : ∀ i : Fin m, Disjoint (C_fn i).verts.toFinset V_np := fun i =>
    Finset.disjoint_of_subset_left (hPureSub (C_fn i) (List.getElem_mem i.2)) hDisjIntNp
  have hCovAll : ∀ v : Fin N, v ∈ V_np ∨ ∃ i : Fin m, v ∈ (C_fn i).verts := by
    intro v
    rcases hCov v with hvNp | ⟨C, hC, hvC⟩
    · exact Or.inl hvNp
    · obtain ⟨P, hP_in, hvP⟩ := hPureCov v ((mem_cycleListUnion_iff v intCycles).mpr ⟨C, hC, hvC⟩)
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hP_in
      exact Or.inr ⟨⟨idx, hidx_lt⟩, by dsimp [C_fn]; rwa [hidx_eq]⟩
  -- Build initial `pc₀ : PathCover c V_np` directly from `onePaths`
  let pc₀ : PathCover c V_np :=
    { paths := onePaths
      all_costOne := fun Q hQ => by
        obtain ⟨hQ2, hQnd, hQe, _⟩ := hPs Q hQ
        exact ⟨by intro h; simp [h] at hQ2, hQnd, fun e he => hOneCost1 e (hQe e he)⟩
      pairwise_disj := hPwPs
      union_eq := rfl }
  have hGe2₀ : ∀ Q ∈ pc₀.paths, 2 ≤ Q.length := fun Q hQ => (hPs Q hQ).1
  have hEnd₀ : IsEndpointSet pc₀ U₀ := ⟨hFEnds, hFOnlyEnds⟩
  have hNoBad₀ : ∀ A_pts : Finset (Fin N), ∀ Q ∈ pc₀.paths, ¬IsBadHalfShort A_pts U₀ Q := by
    intro A_pts Q hQ ⟨_, hQne, hcase⟩
    rcases hcase with h1 | h2
    · exact h1.2.1 ((hPs Q hQ).2.2.2 hQne).2
    · exact h2.2.1 ((hPs Q hQ).2.2.2 hQne).1
  have hOddSubU₀ : ∀ D ∈ oddCycles, D.vertFinset ⊆ U₀ := fun D hD z hz =>
    hOddVertUnion ▸ (mem_cycleListUnion_iff z oddCycles).mpr ⟨D, hD, hz⟩
  refine ⟨m, C_fn, V_np, hDisjC, hDisjNp, hCovAll, ?_⟩
  rcases hCase with ⟨hAll1, hClean, hlo'⟩ | ⟨hHalfLP, A, i_es, es, hA, hi_es, hO1, hCond⟩
  · -- Case A: 0 cost-2 edges and 0 single-edge 1-paths between fractional vertices
    left
    refine ⟨hlo', fun A_pts => ?_⟩
    have hGe3₀ : ∀ Q ∈ pc₀.paths, 3 ≤ Q.length := by
      intro Q hQ
      obtain ⟨hQ2, _, hQe, hQEnds⟩ := hPs Q hQ
      by_contra hlt3
      have hlen2 : Q.length = 2 := by omega
      rcases Q with _ | ⟨a, _ | ⟨b, _ | tl⟩⟩
      · simp at hlen2
      · simp at hlen2
      · have hne : [a, b] ≠ [] := List.cons_ne_nil a [b]
        exact hClean a (hQEnds hne).1 b (hQEnds hne).2 (hQe s(a, b) List.mem_cons_self)
      · simp at hlen2
    have hNoShort₀ : NoActiveShort U₀ pc₀ := fun Q hQ _ ⟨h2, _⟩ =>
      absurd h2 (by have := hGe3₀ Q hQ; omega)
    have hAtMost₀ : AtMostOneBad A_pts U₀ pc₀ := fun P₁ h₁ _ _ hb₁ _ =>
      absurd hb₁ (hNoBad₀ A_pts P₁ h₁)
    have hOddCost1 : ∀ D ∈ oddCycles, ∀ i : Fin D.len, c (D.edge i) = 1 := fun D hD i =>
      hAll1 (D.edge i) (hFracSubSupp (hHI.2.2.2.1 D hD (mem_image.mpr ⟨i, mem_univ i, rfl⟩)))
    obtain ⟨pc_np, hGe2_np, hE_np⟩ :=
      iterate_ocms_phase2 A_pts oddCycles hHI.2.1 hHI.2.2.1 hOddSubU₀ hOddCost1
        hEnd₀ hGe2₀ hNoShort₀ hAtMost₀
    have hEmpty : U₀ \ cycleListUnion oddCycles = ∅ := by
      rw [hOddVertUnion, sdiff_self]; rfl
    rw [hEmpty] at hE_np
    obtain ⟨h3_sum, hW0_sum⟩ := sum_three_le_of_ge_three pc₀.paths hGe3₀
    have hE₀_le : E_star A_pts pc₀ U₀ ≤ (V_np.card : ℤ) := by
      dsimp [E_star, V_np]
      rw [hW0_sum A_pts U₀ (fun Q hQ hne => (hPs Q hQ).2.2.2 hne), hCardSum]
      change 9 * (onePaths.length : ℤ) + 0 - 3 * ((fracVerts y).card : ℤ) ≤
        ((onePaths.map List.length).sum : ℤ)
      change 3 * onePaths.length ≤ (onePaths.map List.length).sum at h3_sum
      omega
    exact ⟨pc_np, hGe2_np, hE_np.trans hE₀_le⟩
  · -- Case B: 1 fractional cost-2 edge `es = A.edge i_es` on `A ∈ oddCycles`
    right
    refine ⟨hHalfLP, fun A_pts => ?_⟩
    let B := A.rot (A.next i_es)
    have hB_fs : B.vertFinset = A.vertFinset := A.rot_vertFinset (A.next i_es)
    have hcB_open : ∀ (i : Fin B.len), i.1 + 1 < B.len → c (B.edge i) = 1 := by
      intro i hi_lt
      have heSupp : B.edge i ∈ suppEdges y := by
        refine hFracSubSupp (hHI.2.2.2.1 A hA ?_)
        rw [← A.rot_cEdgeFinset (A.next i_es)]
        exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
      refine hO1 (B.edge i) heSupp fun hEq => ?_
      rw [A.rot_edge_eq (A.next i_es) i, ← hi_es] at hEq
      have hIdxEq := congrArg Fin.val (A.edge_injective hEq)
      have hlen : 3 ≤ A.len := A.len_ge_three
      have hi₀ : i_es.1 < A.len := i_es.2
      have hi' : i.1 + 1 < A.len := hi_lt
      have hv' : ((i_es.1 + 1) % A.len + i.1) % A.len = i_es.1 := hIdxEq
      by_cases hlast : i_es.1 + 1 = A.len
      · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv'; omega
      · have h1lt : i_es.1 + 1 < A.len := by omega
        rw [Nat.mod_eq_of_lt h1lt] at hv'
        by_cases hsum : i_es.1 + 1 + i.1 < A.len
        · rw [Nat.mod_eq_of_lt hsum] at hv'; omega
        · have hsub : (i_es.1 + 1 + i.1) % A.len = i_es.1 + 1 + i.1 - A.len := by
            conv_lhs => rw [show i_es.1 + 1 + i.1 = (i_es.1 + 1 + i.1 - A.len) + A.len by omega]
            rw [Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsub] at hv'; omega
    let L_B := cycleSublist B 0 B.len (by omega)
    obtain ⟨hLB_len, hLB_nd, hLB_cost, hLB_mem, hLB_edges⟩ :=
      cycleSublist_props B hcB_open 0 B.len (by omega)
    have hLB_fs : L_B.toFinset = A.vertFinset := by
      rw [← hB_fs]
      ext z; rw [List.mem_toFinset, hLB_mem]
      simp only [SimpleCycle.vertFinset, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨k, _, _, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k, Nat.zero_le _, by omega, h.symm⟩⟩
    have hLB_sub : L_B.toFinset ⊆ U₀ := hLB_fs ▸ hOddSubU₀ A hA
    have hLB_oddE : ∀ a b : Fin N, s(a, b) ∈ openChainEdges L_B →
        a ∈ B.oddVerts ∨ b ∈ B.oddVerts := by
      intro a b hab
      obtain ⟨k, hk, _, _, hEq⟩ := hLB_edges s(a, b) hab
      have hOneOdd : B.verts ⟨k, Nat.lt_of_succ_lt hk⟩ ∈ B.oddVerts ∨
          B.verts ⟨k + 1, hk⟩ ∈ B.oddVerts := by
        by_cases hk1 : k % 2 = 1
        · exact Or.inl ((B.mem_oddVerts_iff _).mpr ⟨⟨k, Nat.lt_of_succ_lt hk⟩, hk1, rfl⟩)
        · exact Or.inr ((B.mem_oddVerts_iff _).mpr ⟨⟨k + 1, hk⟩, by dsimp; omega, rfl⟩)
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hOneOdd
      · exact hOneOdd.symm
    have hSafe₀ : ActiveShortSafe B.oddVerts B.evenVerts U₀ pc₀ := by
      intro Q hQ hQne hlen2 hhdU hltU
      obtain ⟨_, _, hQe, _⟩ := hPs Q hQ
      rcases Q with _ | ⟨a, _ | ⟨b, _ | tl⟩⟩
      · simp at hlen2
      · simp at hlen2
      · exact hCond a hhdU b hltU (hQe s(a, b) List.mem_cons_self)
      · simp at hlen2
    -- Phase 1 on `L_B` (`A.vertFinset`)
    obtain ⟨pc₁, hEnd₁, hGe2₁, hSafe₁, hAtMost₁, hPhi₁⟩ :=
      cms_phase1 A_pts B.oddVerts B.evenVerts L_B.length L_B le_rfl hLB_nd hLB_sub
        hLB_cost hLB_oddE hEnd₀ hGe2₀ hSafe₀ (hNoBad₀ A_pts)
    rw [hLB_fs] at hEnd₁ hSafe₁ hAtMost₁ hPhi₁
    have hEvenSubA : B.evenVerts ⊆ A.vertFinset := by
      rw [← hB_fs]
      intro z hz
      obtain ⟨k, _, rfl⟩ := (B.mem_evenVerts_iff z).mp hz
      exact mem_image.mpr ⟨k, mem_univ k, rfl⟩
    have hNoShort₁ : NoActiveShort (U₀ \ A.vertFinset) pc₁ := by
      intro P hP hne ⟨h2, hhd, hlt⟩
      obtain ⟨_, _, hEven⟩ := hSafe₁ P hP hne h2 hhd hlt
      rcases hEven with h1 | h2
      · exact (mem_sdiff.mp hhd).2 (hEvenSubA h1)
      · exact (mem_sdiff.mp hlt).2 (hEvenSubA h2)
    have hE₁_le_Phi₁ : E_star A_pts pc₁ (U₀ \ A.vertFinset) ≤
        Phi_chain A_pts pc₁ (U₀ \ A.vertFinset) :=
      E_star_le_Phi_chain_of_no_shortAct A_pts pc₁ (U₀ \ A.vertFinset) hNoShort₁
    have hPhi₀_le : Phi_chain A_pts pc₀ U₀ ≤ (V_np.card : ℤ) := by
      dsimp [Phi_chain, V_np]
      rw [hCardSum]
      have hSumPhi := sum_three_add_pathPhiWeight_le A_pts U₀ onePaths
        (fun Q hQ => ⟨(hPs Q hQ).1, (hPs Q hQ).2.2.2⟩)
      change 9 * (onePaths.length : ℤ) + (onePaths.map (pathPhiWeight A_pts U₀)).sum -
        3 * ((fracVerts y).card : ℤ) ≤ ((onePaths.map List.length).sum : ℤ)
      omega
    -- Phase 2 on remaining odd cycles `restCycles`
    obtain ⟨restCycles, hPwRest, hRestSub, hUnRest⟩ :=
      split_oddCycles_at_mem oddCycles hHI.2.2.1 hA
    have hRestOdd : ∀ D ∈ restCycles, D.len % 2 = 1 :=
      fun D hD => hHI.2.1 D (hRestSub D hD).1
    have hRestSubU₁ : ∀ D ∈ restCycles, D.vertFinset ⊆ U₀ \ A.vertFinset :=
      fun D hD => Finset.subset_sdiff.mpr ⟨hOddSubU₀ D (hRestSub D hD).1, (hRestSub D hD).2.symm⟩
    have hRestCost1 : ∀ D ∈ restCycles, ∀ j : Fin D.len, c (D.edge j) = 1 := by
      intro D hD j
      have heSupp : D.edge j ∈ suppEdges y :=
        hFracSubSupp (hHI.2.2.2.1 D (hRestSub D hD).1 (mem_image.mpr ⟨j, mem_univ j, rfl⟩))
      refine hO1 (D.edge j) heSupp fun hEq => ?_
      have hEqS : s(D.verts j, D.verts (D.next j)) = s(A.verts i_es, A.verts (A.next i_es)) :=
        hEq.trans hi_es.symm
      rcases Sym2.eq_iff.mp hEqS with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Finset.disjoint_left.mp (hRestSub D hD).2
          (mem_image.mpr ⟨i_es, mem_univ i_es, h1.symm⟩)
          (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
      · exact Finset.disjoint_left.mp (hRestSub D hD).2
          (mem_image.mpr ⟨A.next i_es, mem_univ _, h1.symm⟩)
          (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
    obtain ⟨pc_np, hGe2_np, hE_np⟩ :=
      iterate_ocms_phase2 A_pts restCycles hRestOdd hPwRest hRestSubU₁ hRestCost1
        hEnd₁ hGe2₁ hNoShort₁ hAtMost₁
    have hEmpty : (U₀ \ A.vertFinset) \ cycleListUnion restCycles = ∅ := by
      rw [sdiff_sdiff_union, ← hUnRest, hOddVertUnion, sdiff_self]; rfl
    rw [hEmpty] at hE_np
    exact ⟨pc_np, hGe2_np, by omega⟩

end TruthMines.Results.MetricTSPOneTwoGap
