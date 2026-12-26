module

public import TruthMines.Results.MetricTSPOneTwoGap.CanonicalHalfIntegralF2M
public import TruthMines.Results.MetricTSPOneTwoGap.CaterpillarPathCover

/-!
# `1`-Edge Decomposition of Canonical Half-Integral `2`-Matchings

Given a canonical half-integral `2`-matching `(y, oddCycles)` with zero single-edge `1`-paths
between fractional vertices, decomposes `oneEdges y` into:
1. Pairwise vertex-disjoint maximal `1`-paths `onePaths` of length `≥ 3` pairing up all vertices of
   `fracVerts y` (`2 * onePaths.length = (fracVerts y).card`, `3 * onePaths.length ≤ V_frac.card`),
2. Pairwise vertex-disjoint integer simple cycles `intCycles` partitioning `Finset.univ \ V_frac`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset

/-- For any canonical `IsHalfIntegralF2M y oddCycles`, vertices in `fracVerts y` have degree `1` in
`oneEdges y`, while vertices outside `fracVerts y` have degree `2` in `oneEdges y`. -/
lemma degree_oneEdges_of_halfIntegral {N : ℕ} {y : Sym2 (Fin N) → ℝ}
    {oddCycles : List (SimpleCycle N)} (hHI : IsHalfIntegralF2M y oddCycles) (v : Fin N) :
    ((oneEdges y).filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))).card =
      if v ∈ fracVerts y then 1 else 2 := by
  classical
  rcases hHI with ⟨hy, _, hPw, hSubF, hCovF, hHalf⟩
  let Cut := cutEdges ({v} : Finset (Fin N))
  let Fv := fracInc y v
  let Ov := (oneEdges y).filter fun e => e ∈ Cut
  have hFvSub : Fv ⊆ Cut := fun _ h => (mem_filter.mp h).2
  have hSplit : cutSum y {v} = (∑ e ∈ Fv, y e) + ∑ e ∈ Cut \ Fv, y e := by
    dsimp [cutSum]
    rw [Finset.sum_sdiff_eq_sub hFvSub]
    ring
  have hOvEq : Cut \ Fv = Ov ∪ ((Cut \ Fv).filter fun e => y e = 0) := by
    ext e
    simp only [Ov, oneEdges, mem_sdiff, mem_union, mem_filter]
    constructor
    · rintro ⟨heCut, heNotF⟩
      have heEdge : e ∈ edgeFinset N := cutEdges_subset_edgeFinset _ heCut
      have heNotFrac : e ∉ fracEdges y := fun hf => heNotF (mem_filter.mpr ⟨hf, heCut⟩)
      rcases eq_zero_or_one_of_not_mem_fracEdges hy heEdge heNotFrac with h0 | h1
      · exact Or.inr ⟨⟨heCut, heNotF⟩, h0⟩
      · exact Or.inl ⟨⟨heEdge, h1⟩, heCut⟩
    · rintro (⟨⟨_, h1⟩, heCut⟩ | ⟨h, _⟩)
      · refine ⟨heCut, fun hf => ?_⟩
        have := (mem_fracEdges_iff.mp (mem_filter.mp hf).1).2.2
        linarith
      · exact h
  have hRestSum : (∑ e ∈ Cut \ Fv, y e) = (Ov.card : ℝ) := by
    have h1 : (∑ e ∈ Cut \ Fv, y e) = ∑ e ∈ Cut \ Fv, if e ∈ Ov then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      have he' := he
      rw [hOvEq] at he'
      rcases mem_union.mp he' with hIn | hZ
      · rw [(mem_filter.mp (mem_filter.mp hIn).1).2]; simp [hIn]
      · have hnot : e ∉ Ov := by
          intro hIn
          have h1 := (mem_filter.mp (mem_filter.mp hIn).1).2
          have h0 := (mem_filter.mp hZ).2
          linarith
        rw [(mem_filter.mp hZ).2]; simp [hnot]
    rw [h1, ← Finset.sum_filter]
    have hfilt : ((Cut \ Fv).filter fun e => e ∈ Ov) = Ov := by
      ext e
      simp only [mem_filter, mem_sdiff]
      refine ⟨fun h => h.2, fun h => ⟨⟨(mem_filter.mp h).2, fun hf => ?_⟩, h⟩⟩
      have h1 := (mem_filter.mp (mem_filter.mp h).1).2
      have hlt := (mem_fracEdges_iff.mp (mem_filter.mp hf).1).2.2
      linarith
    rw [hfilt]; simp
  have hcut2 : cutSum y {v} = 2 := hy.2.2 v
  by_cases hv : v ∈ fracVerts y
  · simp only [hv, ↓reduceIte]
    obtain ⟨C, hC, hvC⟩ := (mem_fracVerts_iff_exists_oddCycle ⟨hy, ‹_›, hPw, hSubF, hCovF, hHalf⟩ v).mp hv
    rcases mem_image.mp hvC with ⟨i, _, rfl⟩
    have hFvEq : Fv = {C.edge (C.prev i), C.edge i} := by
      rw [← C.filter_cEdgeFinset_cut_of_eq i]
      ext e
      simp only [Fv, fracInc, mem_filter]
      refine ⟨fun ⟨heF, heCut⟩ => ⟨?_, heCut⟩, fun ⟨heC, heCut⟩ => ⟨hSubF C hC heC, heCut⟩⟩
      obtain ⟨D, hD, heD⟩ := hCovF e heF
      by_cases hDC : D = C
      · subst hDC; exact heD
      · exfalso
        have hpw_forall :
            ∀ (L : List (SimpleCycle N)),
              L.Pairwise (fun A B => Disjoint A.vertFinset B.vertFinset) →
              ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A.vertFinset B.vertFinset := by
          intro L; induction L with
          | nil => intro _ A hA; simp at hA
          | cons X tl ih =>
            intro hpw A hA B hB hne
            rcases List.pairwise_cons.mp hpw with ⟨hX, htl⟩
            rcases List.mem_cons.mp hA with rfl | hA_tl
            · rcases List.mem_cons.mp hB with rfl | hB_tl
              · exact absurd rfl hne
              · exact hX B hB_tl
            · rcases List.mem_cons.mp hB with rfl | hB_tl
              · exact (hX A hA_tl).symm
              · exact ih htl A hA_tl B hB_tl hne
        have hDisjDC := hpw_forall oddCycles hPw D hD C hC hDC
        rcases mem_image.mp heD with ⟨j, _, rfl⟩
        rw [D.edge_mem_cutEdges_singleton_iff] at heCut
        have hvInD : C.verts i ∈ D.vertFinset := by
          rcases heCut with h1 | h2
          · rw [h1]; exact mem_image.mpr ⟨j, mem_univ j, rfl⟩
          · rw [h2]; exact mem_image.mpr ⟨D.next j, mem_univ _, rfl⟩
        exact Finset.disjoint_left.mp hDisjDC hvInD (mem_image.mpr ⟨i, mem_univ i, rfl⟩)
    have hne_pair : C.edge (C.prev i) ≠ C.edge i :=
      fun h => C.prev_ne_self i (C.edge_injective h)
    have hFvSum : (∑ e ∈ Fv, y e) = 1 := by
      rw [hFvEq, Finset.sum_pair hne_pair,
        hHalf _ (hSubF C hC (mem_image.mpr ⟨C.prev i, mem_univ _, rfl⟩)),
        hHalf _ (hSubF C hC (mem_image.mpr ⟨i, mem_univ i, rfl⟩))]
      norm_num
    rw [hSplit, hFvSum, hRestSum] at hcut2
    have : (Ov.card : ℝ) = 1 := by linarith
    exact_mod_cast this
  · simp only [hv, ↓reduceIte]
    have hFvEmpty : Fv = ∅ := by
      have hnot : ¬Fv.Nonempty := fun hne => hv (mem_filter.mpr ⟨mem_univ v, hne⟩)
      rwa [Finset.not_nonempty_iff_eq_empty] at hnot
    have hFvSum : (∑ e ∈ Fv, y e) = 0 := by rw [hFvEmpty, sum_empty]
    rw [hSplit, hFvSum, hRestSum, zero_add] at hcut2
    exact_mod_cast hcut2

/-- Invariant for peeling maximal `1`-paths off `(U, V_rem, E)`. -/
private def IsOneEdgeRemainder {N : ℕ} (U V_rem : Finset (Fin N))
    (E : Finset (Sym2 (Fin N))) : Prop :=
  E ⊆ edgeFinset N ∧
  U ⊆ V_rem ∧
  True ∧
  (∀ v : Fin N,
    (E.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))).card =
      if v ∈ U then 1 else if v ∈ V_rem then 2 else 0)

private lemma unique_neighbor_of_deg_one {N : ℕ} {E : Finset (Sym2 (Fin N))}
    (hSub : E ⊆ edgeFinset N) {u : Fin N}
    (hdeg1 : (E.filter fun e => e ∈ cutEdges ({u} : Finset (Fin N))).card = 1) :
    ∃ v : Fin N, v ≠ u ∧ s(u, v) ∈ E ∧
      (E.filter fun e => e ∈ cutEdges ({u} : Finset (Fin N))) = {s(u, v)} := by
  classical
  obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hdeg1
  have he₀_mem : e₀ ∈ E.filter (fun e => e ∈ cutEdges ({u} : Finset (Fin N))) :=
    he₀_eq ▸ mem_singleton_self e₀
  rcases mem_filter.mp he₀_mem with ⟨he₀_E, he₀_cut⟩
  induction e₀ using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := mem_edgeFinset_iff.mp (hSub he₀_E)
    rcases (mem_cutEdges_singleton_iff u hab).mp he₀_cut with hua | hub
    · rw [← hua] at he₀_E he₀_eq
      exact ⟨b, hua.symm ▸ hab.symm, he₀_E, he₀_eq⟩
    · have hswap : s(a, b) = s(u, a) := by rw [hub, Sym2.eq_swap]
      refine ⟨a, hub ▸ hab, ?_, ?_⟩
      · rwa [← hswap]
      · rwa [← hswap]

private lemma two_neighbors_of_deg_two {N : ℕ} {E : Finset (Sym2 (Fin N))}
    (hSub : E ⊆ edgeFinset N) {u v : Fin N} (huvE : s(u, v) ∈ E)
    (hdeg2 : (E.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))).card = 2) :
    ∃ w : Fin N, w ≠ u ∧ w ≠ v ∧ s(v, w) ∈ E ∧
      (E.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))) = {s(u, v), s(v, w)} := by
  classical
  have huv_ne : u ≠ v := mem_edgeFinset_iff.mp (hSub huvE)
  let Iv := E.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))
  have huv_Iv : s(u, v) ∈ Iv :=
    mem_filter.mpr ⟨huvE, (mem_cutEdges_singleton_iff v huv_ne).mpr (Or.inr rfl)⟩
  have hErase1 : (Iv.erase s(u, v)).card = 1 := by
    have := Finset.card_erase_add_one huv_Iv
    change Iv.card = 2 at hdeg2
    omega
  obtain ⟨e₂, he₂_eq⟩ := Finset.card_eq_one.mp hErase1
  have he₂_mem : e₂ ∈ Iv.erase s(u, v) := he₂_eq ▸ mem_singleton_self e₂
  obtain ⟨he₂_ne, he₂_Iv⟩ := mem_erase.mp he₂_mem
  obtain ⟨he₂_E, he₂_cut⟩ := mem_filter.mp he₂_Iv
  have hIv_eq : Iv = {s(u, v), e₂} := by
    ext f
    by_cases hf : f = s(u, v)
    · subst hf; simp [huv_Iv]
    · have : f ∈ Iv ↔ f ∈ Iv.erase s(u, v) := ⟨fun h => mem_erase.mpr ⟨hf, h⟩, mem_of_mem_erase⟩
      rw [this, he₂_eq]; simp [hf]
  induction e₂ using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := mem_edgeFinset_iff.mp (hSub he₂_E)
    rcases (mem_cutEdges_singleton_iff v hab).mp he₂_cut with hva | hvb
    · rw [← hva] at he₂_E hIv_eq he₂_ne
      exact ⟨b, fun h => he₂_ne (by rw [h, Sym2.eq_swap]), hva.symm ▸ hab.symm, he₂_E, hIv_eq⟩
    · have hau : a ≠ u := fun h => he₂_ne (by rw [h, hvb])
      have hswap : s(a, b) = s(v, a) := by rw [hvb, Sym2.eq_swap]
      refine ⟨a, hau, hvb ▸ hab, ?_, ?_⟩
      · rwa [← hswap]
      · rwa [← hswap]

private lemma openChainEdges_notMem_cut {N : ℕ} :
    ∀ (P : List (Fin N)) {x : Fin N}, x ∉ P →
      ∀ e ∈ openChainEdges P, e ∉ cutEdges ({x} : Finset (Fin N))
  | [], _, _, _, h => by simp [openChainEdges] at h
  | [_], _, _, _, h => by simp [openChainEdges] at h
  | a :: b :: tl, x, hx, e, he => by
    simp only [List.mem_cons, not_or] at hx
    rcases hx with ⟨hxa, hxb, hxtl⟩
    rcases List.mem_cons.mp he with rfl | htl
    · intro hcut
      by_cases hab : a = b
      · subst hab; exact (mem_edgeFinset_iff.mp (cutEdges_subset_edgeFinset _ hcut)) rfl
      · rcases (mem_cutEdges_singleton_iff x hab).mp hcut with rfl | rfl
        · exact hxa rfl
        · exact hxb rfl
    · exact openChainEdges_notMem_cut (b :: tl) (by simp [hxb, hxtl]) e htl

/-- Exact incidence count of `(openChainEdges P).toFinset` at every vertex `x : Fin N` for any
duplicate-free list `P` of length `≥ 2`. -/
private lemma card_openChainEdges_cut {N : ℕ} :
    ∀ (P : List (Fin N)) (h2 : 2 ≤ P.length) (_hnd : P.Nodup) (x : Fin N),
      (((openChainEdges P).toFinset).filter fun e => e ∈ cutEdges ({x} : Finset (Fin N))).card =
        if x ∉ P then 0
        else if x = P.head (by intro h; simp [h] at h2) ∨
                x = P.getLast (by intro h; simp [h] at h2) then 1
        else 2
  | [], h2, _, _ => by simp at h2
  | [_], h2, _, _ => by simp at h2
  | [a, b], _, hnd, x => by
    classical
    have hab : a ≠ b := (List.nodup_cons.mp hnd).1 |> fun h => fun heq => h (by simp [heq])
    have hfs : (openChainEdges [a, b]).toFinset = {s(a, b)} := by simp [openChainEdges]
    rw [hfs]
    by_cases hxa : x = a
    · subst hxa
      have hcut : s(x, b) ∈ cutEdges ({x} : Finset (Fin N)) :=
        (mem_cutEdges_singleton_iff x hab).mpr (Or.inl rfl)
      rw [Finset.filter_singleton]
      simp [hcut]
    · by_cases hxb : x = b
      · subst hxb
        have hcut : s(a, x) ∈ cutEdges ({x} : Finset (Fin N)) :=
          (mem_cutEdges_singleton_iff x hab).mpr (Or.inr rfl)
        rw [Finset.filter_singleton]
        simp [hcut, hxa]
      · have hnot : s(a, b) ∉ cutEdges ({x} : Finset (Fin N)) := by
          rw [mem_cutEdges_singleton_iff x hab]; tauto
        rw [Finset.filter_singleton]
        simp [hxa, hxb, hnot]
  | a :: b :: c :: tl, _, hnd, x => by
    classical
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_tl⟩
    rcases List.nodup_cons.mp hnd_tl with ⟨hb_not, _⟩
    have hab : a ≠ b := fun h => ha_not (by simp [h])
    have hac : a ≠ c := fun h => ha_not (by simp [h])
    have hbc : b ≠ c := fun h => hb_not (by simp [h])
    have ih := card_openChainEdges_cut (b :: c :: tl) (by simp) hnd_tl x
    have hfs_cons :
        (openChainEdges (a :: b :: c :: tl)).toFinset =
          insert s(a, b) (openChainEdges (b :: c :: tl)).toFinset := by
      simp [openChainEdges]
    have hlast_eq :
        (a :: b :: c :: tl).getLast (List.cons_ne_nil _ _) =
          (b :: c :: tl).getLast (List.cons_ne_nil _ _) :=
      List.getLast_cons (List.cons_ne_nil b (c :: tl))
    have hb_ne_last : b ≠ (b :: c :: tl).getLast (List.cons_ne_nil _ _) := by
      intro hEq
      have hmem : (b :: c :: tl).getLast (List.cons_ne_nil _ _) ∈ c :: tl := by
        rw [List.getLast_cons (List.cons_ne_nil c tl)]
        exact List.getLast_mem (List.cons_ne_nil c tl)
      exact hb_not (hEq ▸ hmem)
    have ha_ne_last : a ≠ (b :: c :: tl).getLast (List.cons_ne_nil _ _) := by
      intro hEq
      exact ha_not (hEq ▸ List.getLast_mem (List.cons_ne_nil b (c :: tl)))
    by_cases hxa : x = a
    · subst hxa
      have hcut_ab : s(x, b) ∈ cutEdges ({x} : Finset (Fin N)) :=
        (mem_cutEdges_singleton_iff x hab).mpr (Or.inl rfl)
      have hEmpty_tl :
          (((openChainEdges (b :: c :: tl)).toFinset).filter fun e =>
            e ∈ cutEdges ({x} : Finset (Fin N))) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases mem_filter.mp he with ⟨heIn, heCut⟩
        exact openChainEdges_notMem_cut (b :: c :: tl) ha_not e (List.mem_toFinset.mp heIn) heCut
      have hFilt :
          (((openChainEdges (x :: b :: c :: tl)).toFinset).filter fun e =>
            e ∈ cutEdges ({x} : Finset (Fin N))) = {s(x, b)} := by
        rw [hfs_cons, Finset.filter_insert]
        simp [hcut_ab, hEmpty_tl]
      rw [hFilt]; simp
    · by_cases hxb : x = b
      · subst hxb
        have hcut_ab : s(a, x) ∈ cutEdges ({x} : Finset (Fin N)) :=
          (mem_cutEdges_singleton_iff x hab).mpr (Or.inr rfl)
        have hnot_ab_tl : s(a, x) ∉ (openChainEdges (x :: c :: tl)).toFinset := by
          intro hmem
          have hnot_a := openChainEdges_notMem_cut (x :: c :: tl) ha_not s(a, x)
            (List.mem_toFinset.mp hmem)
          exact hnot_a ((mem_cutEdges_singleton_iff a hab).mpr (Or.inl rfl))
        have hFilt :
            (((openChainEdges (a :: x :: c :: tl)).toFinset).filter fun e =>
              e ∈ cutEdges ({x} : Finset (Fin N))) =
            insert s(a, x) (((openChainEdges (x :: c :: tl)).toFinset).filter fun e =>
              e ∈ cutEdges ({x} : Finset (Fin N))) := by
          rw [hfs_cons, Finset.filter_insert]
          simp [hcut_ab]
        have hnot_filt :
            s(a, x) ∉ (((openChainEdges (x :: c :: tl)).toFinset).filter fun e =>
              e ∈ cutEdges ({x} : Finset (Fin N))) :=
          fun h => hnot_ab_tl (mem_filter.mp h).1
        rw [hFilt, Finset.card_insert_of_notMem hnot_filt, ih, hlast_eq]
        have hmem_head : x ∈ a :: x :: c :: tl := by simp
        have hmem_tl : x ∈ x :: c :: tl := by simp
        have hhd1 : (x :: c :: tl).head (List.cons_ne_nil _ _) = x := rfl
        have hhd2 : (a :: x :: c :: tl).head (List.cons_ne_nil _ _) = a := rfl
        simp only [hmem_tl, not_true_eq_false, ↓reduceIte, hhd1, true_or,
          hmem_head, hhd2, hxa, hb_ne_last, or_self]
      · have hnot_cut_ab : s(a, b) ∉ cutEdges ({x} : Finset (Fin N)) := by
          rw [mem_cutEdges_singleton_iff x hab]; tauto
        have hFilt :
            (((openChainEdges (a :: b :: c :: tl)).toFinset).filter fun e =>
              e ∈ cutEdges ({x} : Finset (Fin N))) =
            (((openChainEdges (b :: c :: tl)).toFinset).filter fun e =>
              e ∈ cutEdges ({x} : Finset (Fin N))) := by
          rw [hfs_cons, Finset.filter_insert]
          simp [hnot_cut_ab]
        rw [hFilt, ih, hlast_eq]
        by_cases hxtl : x ∈ c :: tl
        · simp [hxa, hxb, hxtl]
        · simp [hxa, hxb, hxtl]

private lemma grow_onePath_from_chain {N : ℕ} {U V_rem : Finset (Fin N)}
    {E : Finset (Sym2 (Fin N))} (hRem : IsOneEdgeRemainder U V_rem E) :
    ∀ (rem : ℕ) (v u : Fin N) (rest : List (Fin N)),
      N - (v :: u :: rest).length ≤ rem →
      (v :: u :: rest).Nodup →
      (∀ e ∈ openChainEdges (v :: u :: rest), e ∈ E) →
      v ∈ V_rem \ U →
      (v :: u :: rest).getLast (List.cons_ne_nil _ _) ∈ U →
      (∀ z ∈ u :: rest,
        z ≠ (v :: u :: rest).getLast (List.cons_ne_nil _ _) → z ∈ V_rem \ U) →
      ∃ Q : List (Fin N),
        3 ≤ Q.length ∧
        Q.Nodup ∧
        (∀ e ∈ openChainEdges Q, e ∈ E) ∧
        (∀ hne : Q ≠ [], Q.head hne ∈ U ∧ Q.getLast hne ∈ U ∧
          ∀ z ∈ Q, z ≠ Q.head hne → z ≠ Q.getLast hne → z ∈ V_rem \ U)
  | rem, v, u, rest, hrem, hnd, hE, hv_int, hlast_U, hint => by
    classical
    rcases mem_sdiff.mp hv_int with ⟨hv_V, hv_notU⟩
    have huvE : s(u, v) ∈ E := by
      rw [Sym2.eq_swap]; exact hE s(v, u) (by simp [openChainEdges])
    have hdeg_v : (E.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))).card = 2 := by
      rw [hRem.2.2.2 v]; simp [hv_notU, hv_V]
    obtain ⟨w, hwu, hwv, hvwE, _⟩ := two_neighbors_of_deg_two hRem.1 huvE hdeg_v
    have hw_not_mem : w ∉ v :: u :: rest := by
      intro hw_in
      let P := v :: u :: rest
      have hP2 : 2 ≤ P.length := by simp [P]
      have hSubP : (openChainEdges P).toFinset ⊆ E := by
        intro e he; exact hE e (List.mem_toFinset.mp he)
      have hw_ne_head : w ≠ P.head (List.cons_ne_nil _ _) := hwv
      have hw_exhaust :
          (((openChainEdges P).toFinset).filter fun e => e ∈ cutEdges ({w} : Finset (Fin N))).card =
            (E.filter fun e => e ∈ cutEdges ({w} : Finset (Fin N))).card := by
        rw [card_openChainEdges_cut P hP2 hnd w, hRem.2.2.2 w]
        have hw_inP : w ∈ P := hw_in
        by_cases hwl : w = P.getLast (List.cons_ne_nil _ _)
        · have hmem_last : P.getLast (List.cons_ne_nil _ _) ∈ P :=
            List.getLast_mem (List.cons_ne_nil _ _)
          have hlast_P_U : P.getLast (List.cons_ne_nil _ _) ∈ U := hlast_U
          simp only [hwl, hmem_last, not_true_eq_false, ↓reduceIte, or_true, hlast_P_U]
        · have hw_ur : w ∈ u :: rest := by
            rcases List.mem_cons.mp hw_in with rfl | h1
            · exact absurd rfl hwv
            · exact h1
          have hw_sdiff : w ∈ V_rem \ U := hint w hw_ur hwl
          rcases mem_sdiff.mp hw_sdiff with ⟨hwV, hwNotU⟩
          simp only [hw_inP, not_true_eq_false, ↓reduceIte, hw_ne_head, hwl, or_self,
            hwNotU, hwV]
      have hEqW :
          (((openChainEdges P).toFinset).filter fun e => e ∈ cutEdges ({w} : Finset (Fin N))) =
            (E.filter fun e => e ∈ cutEdges ({w} : Finset (Fin N))) :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hSubP) (by omega)
      have hvw_cutW : s(v, w) ∈ cutEdges ({w} : Finset (Fin N)) :=
        (mem_cutEdges_singleton_iff w hwv.symm).mpr (Or.inr rfl)
      have hvw_inP : s(v, w) ∈ (openChainEdges P).toFinset :=
        (mem_filter.mp (hEqW.symm ▸ mem_filter.mpr ⟨hvwE, hvw_cutW⟩)).1
      have hvw_cutV : s(v, w) ∈ cutEdges ({v} : Finset (Fin N)) :=
        (mem_cutEdges_singleton_iff v hwv.symm).mpr (Or.inl rfl)
      have hvu_inP : s(v, u) ∈ (openChainEdges P).toFinset :=
        List.mem_toFinset.mpr (by simp [P, openChainEdges])
      have hvu_ne : v ≠ u := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
      have hvu_cutV : s(v, u) ∈ cutEdges ({v} : Finset (Fin N)) :=
        (mem_cutEdges_singleton_iff v hvu_ne).mpr (Or.inl rfl)
      let Fv := ((openChainEdges P).toFinset).filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))
      have hFv1 : Fv.card ≤ 1 := by
        dsimp [Fv]
        rw [card_openChainEdges_cut P hP2 hnd v]
        simp [P]
      have h1_Fv : s(v, w) ∈ Fv := mem_filter.mpr ⟨hvw_inP, hvw_cutV⟩
      have h2_Fv : s(v, u) ∈ Fv := mem_filter.mpr ⟨hvu_inP, hvu_cutV⟩
      have hEqEdge : s(v, w) = s(v, u) := Finset.card_le_one.mp hFv1 _ h1_Fv _ h2_Fv
      rcases Sym2.eq_iff.mp hEqEdge with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hwu h2
      · exact absurd h1 hvu_ne
    have hw_V : w ∈ V_rem := by
      by_contra hw_notV
      have hw_notU : w ∉ U := fun h => hw_notV (hRem.2.1 h)
      have hdeg0 : (E.filter fun e => e ∈ cutEdges ({w} : Finset (Fin N))).card = 0 := by
        rw [hRem.2.2.2 w]; simp [hw_notU, hw_notV]
      have hvw_in : s(v, w) ∈ E.filter (fun e => e ∈ cutEdges ({w} : Finset (Fin N))) :=
        mem_filter.mpr ⟨hvwE, (mem_cutEdges_singleton_iff w hwv.symm).mpr (Or.inr rfl)⟩
      have hpos := Finset.card_pos.mpr ⟨s(v, w), hvw_in⟩
      omega
    have hnd' : (w :: v :: u :: rest).Nodup := List.nodup_cons.mpr ⟨hw_not_mem, hnd⟩
    have hE' : ∀ e ∈ openChainEdges (w :: v :: u :: rest), e ∈ E := by
      intro e he
      change e ∈ s(w, v) :: openChainEdges (v :: u :: rest) at he
      rcases List.mem_cons.mp he with rfl | htl
      · rw [Sym2.eq_swap]; exact hvwE
      · exact hE e htl
    have hlast_eq :
        (w :: v :: u :: rest).getLast (List.cons_ne_nil _ _) =
          (v :: u :: rest).getLast (List.cons_ne_nil _ _) :=
      List.getLast_cons (List.cons_ne_nil v (u :: rest))
    by_cases hw_U : w ∈ U
    · refine ⟨w :: v :: u :: rest, by simp, hnd', hE', fun _ => ⟨hw_U, hlast_eq ▸ hlast_U, ?_⟩⟩
      intro z hz hzw hzl
      rcases List.mem_cons.mp hz with rfl | hz_tl
      · exact absurd rfl hzw
      · rcases List.mem_cons.mp hz_tl with rfl | hz_ur
        · exact hv_int
        · exact hint z hz_ur (hlast_eq ▸ hzl)
    · have hlen_le : (v :: u :: rest).length ≤ N := by
        have h1 := List.toFinset_card_of_nodup hnd
        have h2 : (v :: u :: rest).toFinset.card ≤ (Finset.univ : Finset (Fin N)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        rw [Finset.card_univ, Fintype.card_fin, h1] at h2
        exact h2
      have hltN : (v :: u :: rest).length < N := by
        by_contra hge
        have huniv : (v :: u :: rest).toFinset = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
            rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fin]; omega)
        exact hw_not_mem (List.mem_toFinset.mp (huniv.symm ▸ mem_univ w))
      cases rem with
      | zero => omega
      | succ rem' =>
        refine grow_onePath_from_chain hRem rem' w v (u :: rest)
          (by simp only [List.length_cons] at hrem hltN ⊢; omega)
          hnd' hE' (mem_sdiff.mpr ⟨hw_V, hw_U⟩) (hlast_eq ▸ hlast_U) ?_
        intro z hz hzl
        rcases List.mem_cons.mp hz with rfl | hz_ur
        · exact hv_int
        · exact hint z hz_ur (hlast_eq ▸ hzl)

private lemma head_ne_getLast_of_len_ge_two {N : ℕ} {Q : List (Fin N)}
    (h2 : 2 ≤ Q.length) (hnd : Q.Nodup) :
    Q.head (by intro h; simp [h] at h2) ≠ Q.getLast (by intro h; simp [h] at h2) := by
  cases Q with
  | nil => simp at h2
  | cons a tl =>
    cases tl with
    | nil => simp at h2
    | cons b tl' =>
      intro hEq
      have hmem : (b :: tl').getLast (List.cons_ne_nil b tl') ∈ b :: tl' :=
        List.getLast_mem (List.cons_ne_nil b tl')
      have hlast : (a :: b :: tl').getLast (List.cons_ne_nil _ _) =
          (b :: tl').getLast (List.cons_ne_nil b tl') :=
        List.getLast_cons (List.cons_ne_nil b tl')
      have ha : a = (b :: tl').getLast (List.cons_ne_nil b tl') := hlast ▸ hEq
      exact (List.nodup_cons.mp hnd).1 (ha ▸ hmem)

private lemma peel_onePath_step {N : ℕ} {U V_rem : Finset (Fin N)}
    {E : Finset (Sym2 (Fin N))} (hRem : IsOneEdgeRemainder U V_rem E)
    (hneU : U.Nonempty) :
    ∃ Q : List (Fin N),
      2 ≤ Q.length ∧
      Q.Nodup ∧
      Q.toFinset ⊆ V_rem ∧
      (∀ e ∈ openChainEdges Q, e ∈ E) ∧
      (∃ hne : Q ≠ [],
        Q.head hne ∈ U ∧ Q.getLast hne ∈ U ∧
        Q.head hne ≠ Q.getLast hne ∧
        (∀ z ∈ Q, z ≠ Q.head hne → z ≠ Q.getLast hne → z ∈ V_rem \ U) ∧
        IsOneEdgeRemainder ((U.erase (Q.head hne)).erase (Q.getLast hne))
          (V_rem \ Q.toFinset) (E \ (openChainEdges Q).toFinset)) := by
  classical
  rcases hneU with ⟨u₀, hu₀U⟩
  have hdeg_u₀ : (E.filter fun e => e ∈ cutEdges ({u₀} : Finset (Fin N))).card = 1 := by
    rw [hRem.2.2.2 u₀]; simp [hu₀U]
  obtain ⟨v₁, hv₁_ne, huv₁E, _⟩ := unique_neighbor_of_deg_one hRem.1 hdeg_u₀
  have hexQ :
      ∃ Q : List (Fin N),
        2 ≤ Q.length ∧
        Q.Nodup ∧
        (∀ e ∈ openChainEdges Q, e ∈ E) ∧
        (∀ hne : Q ≠ [], Q.head hne ∈ U ∧ Q.getLast hne ∈ U ∧
          ∀ z ∈ Q, z ≠ Q.head hne → z ≠ Q.getLast hne → z ∈ V_rem \ U) := by
    by_cases hv₁_U : v₁ ∈ U
    · refine ⟨[u₀, v₁], by simp, by simp [hv₁_ne.symm], ?_, fun _ => ⟨hu₀U, hv₁_U, ?_⟩⟩
      · intro e he
        simp only [openChainEdges, List.mem_singleton] at he
        subst he; exact huv₁E
      · intro z hz h1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
    · have hv₁_V : v₁ ∈ V_rem := by
        by_contra hv₁_notV
        have hdeg0 : (E.filter fun e => e ∈ cutEdges ({v₁} : Finset (Fin N))).card = 0 := by
          rw [hRem.2.2.2 v₁]; simp [hv₁_U, hv₁_notV]
        have hmem : s(u₀, v₁) ∈ E.filter (fun e => e ∈ cutEdges ({v₁} : Finset (Fin N))) :=
          mem_filter.mpr ⟨huv₁E, (mem_cutEdges_singleton_iff v₁ hv₁_ne.symm).mpr (Or.inr rfl)⟩
        have hpos := Finset.card_pos.mpr ⟨s(u₀, v₁), hmem⟩
        omega
      have hnd₀ : ([v₁, u₀] : List (Fin N)).Nodup := by simp [hv₁_ne]
      have hE₀ : ∀ e ∈ openChainEdges ([v₁, u₀] : List (Fin N)), e ∈ E := by
        intro e he
        simp only [openChainEdges, List.mem_singleton] at he
        subst he; rwa [Sym2.eq_swap]
      obtain ⟨Q, hQ3, hQnd, hQE, hQends⟩ :=
        grow_onePath_from_chain hRem N v₁ u₀ [] (by omega) hnd₀ hE₀
          (mem_sdiff.mpr ⟨hv₁_V, hv₁_U⟩) (by simp [hu₀U])
          (by intro z hz hzl; simp at hz; exfalso; exact hzl hz)
      exact ⟨Q, by omega, hQnd, hQE, hQends⟩
  obtain ⟨Q, hQ2, hQnd, hQE, hQends⟩ := hexQ
  have hQne : Q ≠ [] := by intro h; simp [h] at hQ2
  obtain ⟨hhdU, hltU, hintQ⟩ := hQends hQne
  have hhd_ne_lt : Q.head hQne ≠ Q.getLast hQne :=
    head_ne_getLast_of_len_ge_two hQ2 hQnd
  have hQ_sub_V : Q.toFinset ⊆ V_rem := by
    intro z hz
    have hzQ := List.mem_toFinset.mp hz
    by_cases h1 : z = Q.head hQne
    · subst h1; exact hRem.2.1 hhdU
    · by_cases h2 : z = Q.getLast hQne
      · subst h2; exact hRem.2.1 hltU
      · exact (mem_sdiff.mp (hintQ z hzQ h1 h2)).1
  refine ⟨Q, hQ2, hQnd, hQ_sub_V, hQE, hQne, hhdU, hltU, hhd_ne_lt, hintQ, ?_⟩
  let U' := (U.erase (Q.head hQne)).erase (Q.getLast hQne)
  let V' := V_rem \ Q.toFinset
  let E' := E \ (openChainEdges Q).toFinset
  have hSubU' : U' ⊆ U := Subset.trans (erase_subset _ _) (erase_subset _ _)
  refine ⟨Subset.trans sdiff_subset hRem.1, ?_, trivial, ?_⟩
  · intro z hzU'
    have hzU : z ∈ U := hSubU' hzU'
    have hz_ne_lt : z ≠ Q.getLast hQne := (mem_erase.mp hzU').1
    have hz_ne_hd : z ≠ Q.head hQne := (mem_erase.mp (mem_erase.mp hzU').2).1
    have hz_notQ : z ∉ Q.toFinset := by
      intro hzQ
      exact (mem_sdiff.mp (hintQ z (List.mem_toFinset.mp hzQ) hz_ne_hd hz_ne_lt)).2 hzU
    exact mem_sdiff.mpr ⟨hRem.2.1 hzU, hz_notQ⟩
  · intro x
    have hSubQE : (openChainEdges Q).toFinset ⊆ E := by
      intro e he; exact hQE e (List.mem_toFinset.mp he)
    have hFilterDiff :
        (E'.filter fun e => e ∈ cutEdges ({x} : Finset (Fin N))) =
          (E.filter fun e => e ∈ cutEdges ({x} : Finset (Fin N))) \
            (((openChainEdges Q).toFinset).filter fun e => e ∈ cutEdges ({x} : Finset (Fin N))) := by
      ext e; simp only [E', mem_filter, mem_sdiff]; tauto
    have hSubFilt :
        (((openChainEdges Q).toFinset).filter fun e => e ∈ cutEdges ({x} : Finset (Fin N))) ⊆
          (E.filter fun e => e ∈ cutEdges ({x} : Finset (Fin N))) :=
      Finset.filter_subset_filter _ hSubQE
    rw [hFilterDiff, Finset.card_sdiff_of_subset hSubFilt, hRem.2.2.2 x,
      card_openChainEdges_cut Q (by omega) hQnd x]
    change (if x ∈ U then 1 else if x ∈ V_rem then 2 else 0) -
        (if x ∉ Q then 0
         else if x = Q.head hQne ∨ x = Q.getLast hQne then 1
         else 2) =
      if x ∈ U' then 1 else if x ∈ V' then 2 else 0
    by_cases hxQ : x ∈ Q
    · have hxQfs : x ∈ Q.toFinset := List.mem_toFinset.mpr hxQ
      have hxNotV' : x ∉ V' := fun h => (mem_sdiff.mp h).2 hxQfs
      have hxNotU' : x ∉ U' := by
        intro hxU'
        rcases mem_erase.mp hxU' with ⟨h1, hxU1⟩
        rcases mem_erase.mp hxU1 with ⟨h2, hxU⟩
        exact (mem_sdiff.mp (hintQ x hxQ h2 h1)).2 hxU
      by_cases hEnd : x = Q.head hQne ∨ x = Q.getLast hQne
      · have hxU : x ∈ U := hEnd.elim (fun h => h ▸ hhdU) (fun h => h ▸ hltU)
        simp only [hxU, hxQ, not_true_eq_false, hEnd, hxNotU', hxNotV', ↓reduceIte]
      · have hx_sdiff : x ∈ V_rem \ U :=
          hintQ x hxQ (fun h => hEnd (Or.inl h)) (fun h => hEnd (Or.inr h))
        rcases mem_sdiff.mp hx_sdiff with ⟨hxV, hxNotU⟩
        simp only [hxNotU, hxV, hxQ, not_true_eq_false, hEnd, hxNotU', hxNotV', ↓reduceIte]
    · have hxNotQfs : x ∉ Q.toFinset := fun h => hxQ (List.mem_toFinset.mp h)
      by_cases hxU : x ∈ U
      · have hxU' : x ∈ U' := by
          have h1 : x ≠ Q.getLast hQne := fun h => hxQ (h ▸ List.getLast_mem hQne)
          have h2 : x ≠ Q.head hQne := fun h => hxQ (h ▸ List.head_mem hQne)
          exact mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h2, hxU⟩⟩
        simp only [hxU, hxQ, not_false_eq_true, hxU', ↓reduceIte]
      · have hxNotU' : x ∉ U' := fun h => hxU (hSubU' h)
        by_cases hxV : x ∈ V_rem
        · have hxV' : x ∈ V' := mem_sdiff.mpr ⟨hxV, hxNotQfs⟩
          simp only [hxU, hxV, hxQ, not_false_eq_true, hxNotU', hxV', ↓reduceIte]
        · have hxNotV' : x ∉ V' := fun h => hxV (mem_sdiff.mp h).1
          simp only [hxU, hxV, hxQ, not_false_eq_true, hxNotU', hxNotV', ↓reduceIte]

/-- Decomposition output of `oneEdges y` on any half-integral `2`-matching. -/
private theorem decompose_oneEdgeRemainder {N : ℕ} :
    ∀ (k : ℕ) {U V_rem : Finset (Fin N)} {E : Finset (Sym2 (Fin N))},
      U.card ≤ k →
      IsOneEdgeRemainder U V_rem E →
      ∃ (onePaths : List (List (Fin N))) (intCycles : List (SimpleCycle N)),
        (∀ Q ∈ onePaths, 2 ≤ Q.length ∧ Q.Nodup ∧ (∀ e ∈ openChainEdges Q, e ∈ E) ∧
          ∀ hQ : Q ≠ [], Q.head hQ ∈ U ∧ Q.getLast hQ ∈ U) ∧
        onePaths.Pairwise (fun P Q => Disjoint P.toFinset Q.toFinset) ∧
        2 * onePaths.length = U.card ∧
        (∀ u ∈ U, ∃ Q ∈ onePaths, ∃ hQ : Q ≠ [], u = Q.head hQ ∨ u = Q.getLast hQ) ∧
        (∀ u ∈ U, ∀ Q ∈ onePaths, u ∈ Q → ∃ hQ : Q ≠ [], u = Q.head hQ ∨ u = Q.getLast hQ) ∧
        pathListUnion onePaths ⊆ V_rem ∧
        intCycles.Pairwise (fun A B => Disjoint A.vertFinset B.vertFinset) ∧
        (∀ C ∈ intCycles, C.cEdgeFinset ⊆ E ∧ C.vertFinset ⊆ V_rem \ pathListUnion onePaths) ∧
        (∀ v ∈ V_rem, v ∈ pathListUnion onePaths ∨ ∃ C ∈ intCycles, v ∈ C.vertFinset)
  | k, U, V_rem, E, hk, hRem => by
    classical
    by_cases hUne : U.Nonempty
    · obtain ⟨Q, hQ2, hQnd, hQsubV, hQE, hQne, hhdU, hltU, hhd_ne_lt, hintQ, hRem'⟩ :=
        peel_onePath_step hRem hUne
      have hlt_in_erase : Q.getLast hQne ∈ U.erase (Q.head hQne) :=
        mem_erase.mpr ⟨hhd_ne_lt.symm, hltU⟩
      have hU_card : ((U.erase (Q.head hQne)).erase (Q.getLast hQne)).card + 2 = U.card := by
        have h1 := Finset.card_erase_add_one hlt_in_erase
        have h2 := Finset.card_erase_add_one hhdU
        omega
      cases k with
      | zero => omega
      | succ k' =>
        obtain ⟨ps, cycs, hPs, hPwPs, hTwoLen, hU'Ends, hU'OnlyEnds, hPsSubV', hPwCycs, hCycsSub, hCovV'⟩ :=
          decompose_oneEdgeRemainder k' (by omega) hRem'
        have hSubU' : (U.erase (Q.head hQne)).erase (Q.getLast hQne) ⊆ U :=
          Subset.trans (erase_subset _ _) (erase_subset _ _)
        have hMemUnion : ∀ (L : List (List (Fin N))) (P : List (Fin N)),
            P ∈ L → P.toFinset ⊆ pathListUnion L := by
          intro L P hP
          induction L with
          | nil => simp at hP
          | cons R rtl ih =>
            intro z hz
            rcases List.mem_cons.mp hP with rfl | hPr
            · exact mem_union_left _ hz
            · exact mem_union_right _ (ih hPr hz)
        have hDisjQ_ps : ∀ P ∈ ps, Disjoint Q.toFinset P.toFinset := by
          intro P hP
          rw [Finset.disjoint_left]
          intro z hzQ hzP
          exact (mem_sdiff.mp (hPsSubV' (hMemUnion ps P hP hzP))).2 hzQ
        refine ⟨Q :: ps, cycs, ?_, List.pairwise_cons.mpr ⟨hDisjQ_ps, hPwPs⟩, ?_, ?_, ?_, ?_,
          hPwCycs, ?_, ?_⟩
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hPr
          · exact ⟨hQ2, hQnd, hQE, fun _ => ⟨hhdU, hltU⟩⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hPs P hPr
            exact ⟨h1, h2, fun e he => sdiff_subset (h3 e he),
              fun hPne => ⟨hSubU' (h4 hPne).1, hSubU' (h4 hPne).2⟩⟩
        · simp only [List.length_cons]; omega
        · intro u huU
          by_cases h1 : u = Q.head hQne
          · exact ⟨Q, List.mem_cons_self, hQne, Or.inl h1⟩
          · by_cases h2 : u = Q.getLast hQne
            · exact ⟨Q, List.mem_cons_self, hQne, Or.inr h2⟩
            · obtain ⟨P, hP, hPne, hPend⟩ :=
                hU'Ends u (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, huU⟩⟩)
              exact ⟨P, List.mem_cons_of_mem Q hP, hPne, hPend⟩
        · intro u huU P hP huP
          rcases List.mem_cons.mp hP with rfl | hPr
          · refine ⟨hQne, ?_⟩
            by_contra hnot
            push Not at hnot
            exact (mem_sdiff.mp (hintQ u huP hnot.1 hnot.2)).2 huU
          · have huNotQ : u ∉ Q := fun huQ =>
              Finset.disjoint_left.mp (hDisjQ_ps P hPr)
                (List.mem_toFinset.mpr huQ) (List.mem_toFinset.mpr huP)
            have h1 : u ≠ Q.head hQne := fun h => huNotQ (h ▸ List.head_mem hQne)
            have h2 : u ≠ Q.getLast hQne := fun h => huNotQ (h ▸ List.getLast_mem hQne)
            exact hU'OnlyEnds u (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, huU⟩⟩) P hPr huP
        · simp only [pathListUnion, union_subset_iff]
          exact ⟨hQsubV, Subset.trans hPsSubV' sdiff_subset⟩
        · intro C hC
          obtain ⟨hCE, hCV⟩ := hCycsSub C hC
          refine ⟨Subset.trans hCE sdiff_subset, ?_⟩
          intro z hzC
          rcases mem_sdiff.mp (hCV hzC) with ⟨hzV', hzNotPs⟩
          rcases mem_sdiff.mp hzV' with ⟨hzV, hzNotQ⟩
          exact mem_sdiff.mpr ⟨hzV, fun h => by
            simp only [pathListUnion, mem_union] at h
            exact h.elim hzNotQ hzNotPs⟩
        · intro v hvV
          simp only [pathListUnion, mem_union]
          by_cases hvQ : v ∈ Q.toFinset
          · exact Or.inl (Or.inl hvQ)
          · rcases hCovV' v (mem_sdiff.mpr ⟨hvV, hvQ⟩) with hInPs | hInCyc
            · exact Or.inl (Or.inr hInPs)
            · exact Or.inr hInCyc
    · rw [Finset.not_nonempty_iff_eq_empty] at hUne
      subst hUne
      have hReg : IsTwoRegularEdges E := by
        refine ⟨hRem.1, fun v => ?_⟩
        rw [hRem.2.2.2 v]
        by_cases hv : v ∈ V_rem <;> simp [hv]
      obtain ⟨cycs, hPwCycs, hSubE, hCovE⟩ := decompose_twoRegularEdges E.card le_rfl hReg
      refine ⟨[], cycs, by simp, List.Pairwise.nil, by simp, by simp, by simp,
        by simp [pathListUnion], hPwCycs, ?_, ?_⟩
      · intro C hC
        refine ⟨hSubE C hC, ?_⟩
        simp only [pathListUnion, sdiff_empty]
        intro v hvC
        rcases mem_image.mp hvC with ⟨i, _, rfl⟩
        by_contra hvNotV
        have hdeg0 : (E.filter fun e => e ∈ cutEdges ({C.verts i} : Finset (Fin N))).card = 0 := by
          rw [hRem.2.2.2 (C.verts i)]; simp [hvNotV]
        have heIn : C.edge i ∈ E.filter (fun e => e ∈ cutEdges ({C.verts i} : Finset (Fin N))) :=
          mem_filter.mpr ⟨hSubE C hC (mem_image.mpr ⟨i, mem_univ i, rfl⟩),
            (C.edge_mem_cutEdges_singleton_iff i _).mpr (Or.inl rfl)⟩
        have hpos := Finset.card_pos.mpr ⟨C.edge i, heIn⟩
        omega
      · intro v hvV
        right
        have hdeg2 : (E.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))).card = 2 := by
          rw [hRem.2.2.2 v]; simp [hvV]
        have hne_cut : (E.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))).Nonempty :=
          Finset.card_pos.mp (by omega)
        rcases hne_cut with ⟨e, heFilt⟩
        rcases mem_filter.mp heFilt with ⟨heE, heCut⟩
        obtain ⟨C, hC, heC⟩ := hCovE e heE
        refine ⟨C, hC, ?_⟩
        rcases mem_image.mp heC with ⟨i, _, rfl⟩
        rw [C.edge_mem_cutEdges_singleton_iff] at heCut
        rcases heCut with rfl | rfl
        · exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
        · exact mem_image.mpr ⟨C.next i, mem_univ _, rfl⟩

/-- **`1`-Edge Graph Decomposition Theorem**:
Decomposes `oneEdges y` of any half-integral `2`-matching `(y, oddCycles)` into pairwise
vertex-disjoint maximal `1`-paths `onePaths` of length `≥ 2` (`2 * onePaths.length = |fracVerts y|`,
`(pathListUnion onePaths).card = (onePaths.map List.length).sum`, with both endpoints in
`fracVerts y`) and pairwise vertex-disjoint integer simple cycles `intCycles` partitioning
`Finset.univ \ V_frac`. -/
theorem decompose_oneEdges {N : ℕ} {y : Sym2 (Fin N) → ℝ}
    {oddCycles : List (SimpleCycle N)} (hHI : IsHalfIntegralF2M y oddCycles) :
    ∃ (onePaths : List (List (Fin N))) (intCycles : List (SimpleCycle N)),
      (∀ Q ∈ onePaths, 2 ≤ Q.length ∧ Q.Nodup ∧ (∀ e ∈ openChainEdges Q, e ∈ oneEdges y) ∧
        ∀ hQ : Q ≠ [], Q.head hQ ∈ fracVerts y ∧ Q.getLast hQ ∈ fracVerts y) ∧
      onePaths.Pairwise (fun P Q => Disjoint P.toFinset Q.toFinset) ∧
      2 * onePaths.length = (fracVerts y).card ∧
      (∀ u ∈ fracVerts y, ∃ Q ∈ onePaths, ∃ hQ : Q ≠ [], u = Q.head hQ ∨ u = Q.getLast hQ) ∧
      (∀ u ∈ fracVerts y, ∀ Q ∈ onePaths, u ∈ Q → ∃ hQ : Q ≠ [], u = Q.head hQ ∨ u = Q.getLast hQ) ∧
      (pathListUnion onePaths).card = (onePaths.map List.length).sum ∧
      intCycles.Pairwise (fun A B => Disjoint A.vertFinset B.vertFinset) ∧
      (∀ C ∈ intCycles,
        C.cEdgeFinset ⊆ oneEdges y ∧ Disjoint C.vertFinset (pathListUnion onePaths)) ∧
      (∀ v : Fin N, v ∈ pathListUnion onePaths ∨ ∃ C ∈ intCycles, v ∈ C.vertFinset) := by
  classical
  have hRem₀ : IsOneEdgeRemainder (fracVerts y) Finset.univ (oneEdges y) := by
    refine ⟨Finset.filter_subset _ _, Finset.subset_univ _, trivial, fun v => ?_⟩
    rw [degree_oneEdges_of_halfIntegral hHI v]
    simp
  obtain ⟨onePaths, intCycles, hPs, hPwPs, hTwoLen, hFEnds, hFOnlyEnds, _, hPwCycs, hCycs, hCov⟩ :=
    decompose_oneEdgeRemainder (fracVerts y).card le_rfl hRem₀
  have hDisjHelper : ∀ (Q : List (Fin N)) (ps : List (List (Fin N))),
      (∀ P ∈ ps, Disjoint Q.toFinset P.toFinset) → Disjoint Q.toFinset (pathListUnion ps) := by
    intro Q ps hQ_disj
    induction ps with
    | nil => simp [pathListUnion]
    | cons P ptl ihp =>
      simp only [pathListUnion, disjoint_union_right]
      exact ⟨hQ_disj P List.mem_cons_self,
        ihp (fun R hR => hQ_disj R (List.mem_cons_of_mem P hR))⟩
  have hCardSumHelper : ∀ (L : List (List (Fin N))),
      (∀ Q ∈ L, Q.Nodup) →
      L.Pairwise (fun P Q => Disjoint P.toFinset Q.toFinset) →
      (pathListUnion L).card = (L.map List.length).sum := by
    intro L
    induction L with
    | nil => intros; simp [pathListUnion]
    | cons Q ps ih =>
      intro hL hPw
      rcases List.pairwise_cons.mp hPw with ⟨hQ_disj, hPw_tl⟩
      have hQnd : Q.Nodup := hL Q List.mem_cons_self
      have hDisjUnion := hDisjHelper Q ps hQ_disj
      have ih_ps := ih (fun P hP => hL P (List.mem_cons_of_mem Q hP)) hPw_tl
      change (Q.toFinset ∪ pathListUnion ps).card = Q.length + (ps.map List.length).sum
      rw [Finset.card_union_of_disjoint hDisjUnion, List.toFinset_card_of_nodup hQnd, ih_ps]
  have hCardSum : (pathListUnion onePaths).card = (onePaths.map List.length).sum :=
    hCardSumHelper onePaths (fun Q hQ => (hPs Q hQ).2.1) hPwPs
  refine ⟨onePaths, intCycles, hPs, hPwPs, hTwoLen, hFEnds, hFOnlyEnds, hCardSum, hPwCycs, ?_,
    fun v => hCov v (mem_univ v)⟩
  intro C hC
  obtain ⟨hCE, hCV⟩ := hCycs C hC
  refine ⟨hCE, Finset.disjoint_left.mpr fun z hzC hzP => (mem_sdiff.mp (hCV hzC)).2 hzP⟩

end TruthMines.Results.MetricTSPOneTwoGap
