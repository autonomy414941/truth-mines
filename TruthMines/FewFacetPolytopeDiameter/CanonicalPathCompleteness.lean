import TruthMines.FewFacetPolytopeDiameter.CanonicalPathEnumeration

/-!
# Completeness of Canonical Geodesic Path Enumeration and Master Certificate Theorem

Building on the canonical departure/entry label invariants from `CanonicalPathEnumeration`, this
module proves:

1. **`exists_canonical_type_of_disjoint_geodesic`**: Every end-disjoint facet geodesic
   `P : Fin (k + 1) → Finset (Fin n)` (`m + 2 ≤ n`, `1 ≤ k`) in any `UniformChirotope m n` is
   realized (after vertex relabelling and optional path reversal) by a canonical path type
   `path ∈ enumerateTypes (m + 1) n k`.
2. **`no_disjoint_geodesic_of_all_types_refuted`**: If `verifyAllPathRefutations m n k certs = true`,
   then **no** `UniformChirotope m n` admits an end-disjoint facet geodesic of length `k`.
-/

set_option autoImplicit false

namespace TruthMines.FewFacetPolytopeDiameter

private def prevList {n k : ℕ} (Q : Fin (k + 1) → Finset (Fin n)) :
    ∀ (t : ℕ), t ≤ k → List (List ℕ)
  | 0, _ => []
  | t + 1, ht =>
      finsetToList (Q ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩) ::
        prevList Q t (Nat.le_of_succ_le ht)

private lemma mem_prevList_iff {n k : ℕ} (Q : Fin (k + 1) → Finset (Fin n)) :
    ∀ (t : ℕ) (ht : t ≤ k) (G : List ℕ),
      G ∈ prevList Q t ht ↔
        ∃ (j : ℕ) (hj : j < t), G = finsetToList (Q ⟨j, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hj) ht)⟩)
  | 0, _, _ => by simp [prevList]
  | t + 1, ht, G => by
      simp only [prevList, List.mem_cons, mem_prevList_iff Q t (Nat.le_of_succ_le ht)]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨t, Nat.lt_succ_self t, rfl⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact Or.inr ⟨j, hlt, rfl⟩
        · exact Or.inl rfl

private lemma prevList_reverse_eq_take {n k : ℕ} (Q : Fin (k + 1) → Finset (Fin n)) :
    ∀ (t : ℕ) (ht : t ≤ k),
      (prevList Q t ht).reverse =
        (List.ofFn (fun i : Fin (k + 1) => finsetToList (Q i))).take t
  | 0, _ => by simp [prevList]
  | t + 1, ht => by
      simp only [prevList, List.reverse_cons, prevList_reverse_eq_take Q t (Nat.le_of_succ_le ht)]
      have hlen : t < (List.ofFn (fun i : Fin (k + 1) => finsetToList (Q i))).length := by
        simp; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.getElem_ofFn]

private lemma filter_lt_eq_finsetToList_inter {n d : ℕ} {Q₀ : Finset (Fin n)}
    (hQ₀ : ∀ y : Fin n, y ∈ Q₀ ↔ y.val < d) (S : Finset (Fin n)) :
    (finsetToList S).filter (· < d) = finsetToList (S ∩ Q₀) := by
  refine eq_of_pairwise_lt_iff_mem ((finsetToList_pairwise_lt S).filter _)
    (finsetToList_pairwise_lt (S ∩ Q₀)) (fun a => ?_)
  simp only [List.mem_filter, decide_eq_true_eq, mem_finsetToList_iff, Finset.mem_inter, hQ₀]
  constructor
  · rintro ⟨⟨x, hxS, rfl⟩, hlt⟩
    exact ⟨x, ⟨hxS, hlt⟩, rfl⟩
  · rintro ⟨x, ⟨hxS, hlt⟩, rfl⟩
    exact ⟨⟨x, hxS, rfl⟩, hlt⟩

private lemma filter_contains_eq_finsetToList_inter {n : ℕ} (A B : Finset (Fin n)) :
    (finsetToList A).filter (fun x => (finsetToList B).contains x) = finsetToList (A ∩ B) := by
  refine eq_of_pairwise_lt_iff_mem ((finsetToList_pairwise_lt A).filter _)
    (finsetToList_pairwise_lt (A ∩ B)) (fun a => ?_)
  simp only [List.mem_filter, List.contains_eq_mem, decide_eq_true_eq, mem_finsetToList_iff,
    Finset.mem_inter]
  constructor
  · rintro ⟨⟨x, hxA, rfl⟩, ⟨y, hyB, hyx⟩⟩
    exact ⟨x, ⟨hxA, (Fin.ext hyx) ▸ hyB⟩, rfl⟩
  · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
    exact ⟨⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩

private lemma remaining_old_card_le {m n k : ℕ} {C : UniformChirotope m n}
    {Q : Fin (k + 1) → Finset (Fin n)} (hQ : C.IsDisjointFacetGeodesic Q) :
    ∀ (rem t : ℕ) (htr : t + rem = k),
      (Q ⟨t, by omega⟩ ∩ Q 0).card ≤ rem
  | 0, t, htr => by
      have hlast : (⟨t, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp; omega)
      rw [hlast]
      have hemp : Q (Fin.last k) ∩ Q 0 = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp hQ.disjoint_ends.symm
      simp [hemp]
  | rem + 1, t, htr => by
      have ht_lt : t < k := by omega
      let it : Fin (k + 1) := ⟨t, by omega⟩
      let it1 : Fin (k + 1) := ⟨t + 1, by omega⟩
      obtain ⟨v, e, _, _, _, _, hQ1_eq, _, _⟩ :=
        pivot_diff_singleton (hQ.isFacet it).card_eq (hQ.isFacet it1).card_eq
          (hQ.adj_ridge ⟨t, ht_lt⟩)
      have hsub : (Q it ∩ Q 0).erase v ⊆ Q it1 ∩ Q 0 := by
        rw [hQ1_eq]
        intro x hx
        obtain ⟨hxv, hx_inter⟩ := Finset.mem_erase.mp hx
        obtain ⟨hx_it, hx0⟩ := Finset.mem_inter.mp hx_inter
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxv, hx_it⟩), hx0⟩
      have hle1 : ((Q it ∩ Q 0).erase v).card ≤ (Q it1 ∩ Q 0).card :=
        Finset.card_le_card hsub
      have hle2 : (Q it ∩ Q 0).card - 1 ≤ ((Q it ∩ Q 0).erase v).card :=
        Finset.pred_card_le_card_erase
      have hih := remaining_old_card_le hQ rem (t + 1) (by omega)
      change (Q it ∩ Q 0).card ≤ rem + 1
      have : (Q it1 ∩ Q 0).card ≤ rem := hih
      omega

private lemma canonicalPath_relabels_geodesic {m n k : ℕ} (hm : m + 2 ≤ n)
    (C : UniformChirotope m n) {P : Fin (k + 1) → Finset (Fin n)}
    (hP : C.IsDisjointFacetGeodesic P) :
    ∃ π : Equiv.Perm (Fin n),
      let Q : Fin (k + 1) → Finset (Fin n) := fun i => (P i).image π
      (C.relabel π.symm).IsDisjointFacetGeodesic Q ∧
      canonicalPath (m + 1) (List.ofFn (fun i => finsetToList (P i))) =
        List.ofFn (fun i => finsetToList (Q i)) ∧
      List.ofFn (fun i => finsetToList (Q i)) ∈
        dfsCanonical (m + 1) n k (m + 1) 0 [] (List.range (m + 1)) := by
  let st_k := prefixLab (m + 1) P k (le_refl k)
  let no_k := st_k.1
  let nn_k := st_k.2.1
  let lab_k := st_k.2.2
  have inv_k : LabInv (m := m) P k st_k := prefixLab_inv hP k (le_refl k)
  have hall_old : ∀ x ∈ P 0, (lookupLabel x.val lab_k).isSome = true :=
    prefixLab_all_old_labeled hP
  have hcardP0 : (P 0).card = m + 1 := (hP.isFacet 0).card_eq
  have hdomOld_eq : domOld (P 0) lab_k = P 0 := by
    ext x
    simp only [domOld, Finset.mem_filter, and_iff_left_iff_imp]
    exact hall_old x
  have hno_k : no_k = m + 1 := by
    have h := inv_k.old_card
    dsimp [no_k]
    rw [h, hdomOld_eq, hcardP0]
  have hnn_k_le : nn_k ≤ n := by
    have hdisj : Disjoint (P 0) (domNew (P 0) lab_k) :=
      Finset.disjoint_left.mpr fun x hx0 hxnew =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxnew).1).2 hx0
    have hcard_u : (P 0 ∪ domNew (P 0) lab_k).card = nn_k := by
      rw [Finset.card_union_of_disjoint hdisj, hcardP0]
      exact inv_k.new_card.symm
    calc nn_k = (P 0 ∪ domNew (P 0) lab_k).card := hcard_u.symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Finset.card_fin n
  let U : Finset (Fin n) := P 0 ∪ domNew (P 0) lab_k
  have hval_lt_n : ∀ (x : Fin n) (y : ℕ), lookupLabel x.val lab_k = some y → y < n := by
    intro x y hxy
    by_cases hx0 : x ∈ P 0
    · have := inv_k.old_range x hx0 y hxy
      change y < no_k at this
      omega
    · have := (inv_k.new_range x hx0 y hxy).2
      change y < nn_k at this
      omega
  have hn_pos : 0 < n := by omega
  let f : Fin n → Fin n := fun x =>
    match h : lookupLabel x.val lab_k with
    | some y => ⟨y, hval_lt_n x y h⟩
    | none => ⟨0, hn_pos⟩
  have hf_some : ∀ x ∈ U, lookupLabel x.val lab_k = some (f x).val := by
    intro x hxU
    have hisSome : (lookupLabel x.val lab_k).isSome = true := by
      rcases Finset.mem_union.mp hxU with hx0 | hxnew
      · exact hall_old x hx0
      · exact (Finset.mem_filter.mp hxnew).2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hisSome
    dsimp [f]
    split
    · next y' hy' =>
        rw [hy] at hy'
        obtain rfl := Option.some.inj hy'
        exact hy
    · next hnone =>
        rw [hy] at hnone
        cases hnone
  have hf_inj : ∀ x ∈ U, ∀ z ∈ U, f x = f z → x = z := by
    intro x hx z hz hfxz
    have hx_lk := hf_some x hx
    have hz_lk := hf_some z hz
    rw [hfxz] at hx_lk
    exact inv_k.inj_val x z (f z).val hx_lk hz_lk
  obtain ⟨π, hπ_ext⟩ := exists_perm_extending_injOn U f hf_inj
  have hπ : ∀ x ∈ U, lookupLabel x.val lab_k = some (π x).val := by
    intro x hxU
    rw [hπ_ext x hxU]
    exact hf_some x hxU
  let Q : Fin (k + 1) → Finset (Fin n) := fun i => (P i).image π
  have hQ : (C.relabel π.symm).IsDisjointFacetGeodesic Q := hP.relabel π
  refine ⟨π, hQ, ?_, ?_⟩
  -- Part 1: `canonicalPath` equals `List.ofFn (finsetToList ∘ Q)`
  · rw [List.ofFn_succ]
    unfold canonicalPath
    dsimp only
    have hlab_eq : buildCanonicalLabels (finsetToList (P 0))
        (List.ofFn (fun s : Fin k => finsetToList (P s.succ)))
        (finsetToList (P 0)) 0 (m + 1) [] = lab_k :=
      buildCanonicalLabels_eq_prefixLab (m + 1) P
    rw [hlab_eq, ← List.ofFn_succ (f := fun i : Fin (k + 1) => finsetToList (P i)), List.map_ofFn]
    congr 1
    funext i
    dsimp only [Function.comp_apply]
    have hcov_i : P i ⊆ U := inv_k.cover_prefix i (Nat.le_of_lt_succ i.isLt)
    refine eq_of_pairwise_lt_iff_mem (sortDedupNat_pairwise_lt _)
      (finsetToList_pairwise_lt (Q i)) (fun a => ?_)
    rw [mem_sortDedupNat, List.mem_map, mem_finsetToList_iff]
    constructor
    · rintro ⟨b, hb_mem, rfl⟩
      obtain ⟨x, hxPi, rfl⟩ := mem_finsetToList_iff.mp hb_mem
      have hlk := hπ x (hcov_i hxPi)
      rw [hlk]
      exact ⟨π x, Finset.mem_image_of_mem π hxPi, rfl⟩
    · rintro ⟨y, hyQi, rfl⟩
      obtain ⟨x, hxPi, rfl⟩ := Finset.mem_image.mp hyQi
      refine ⟨x.val, (finsetToList_mem_fin x).mpr hxPi, ?_⟩
      rw [hπ x (hcov_i hxPi)]
      rfl
  -- Part 2: `List.ofFn (finsetToList ∘ Q) ∈ dfsCanonical ...`
  · have hQ0_sub : Q 0 ⊆ Finset.univ.filter (fun y : Fin n => y.val < m + 1) := by
      intro y hy
      obtain ⟨x, hx0, rfl⟩ := Finset.mem_image.mp hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlk := hπ x (Finset.mem_union_left _ hx0)
      have hlt := inv_k.old_range x hx0 (π x).val hlk
      change (π x).val < no_k at hlt
      omega
    have hfilt_card : (Finset.univ.filter (fun y : Fin n => y.val < m + 1)).card = m + 1 := by
      let emb : Fin (m + 1) → Fin n := fun i => ⟨i.val, by omega⟩
      have hemb_inj : Function.Injective emb := fun i j h =>
        Fin.ext (by simpa [emb] using congr_arg Fin.val h)
      have hemb_img : Finset.univ.image emb =
          Finset.univ.filter (fun y : Fin n => y.val < m + 1) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, emb]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hy => ⟨⟨y.val, hy⟩, Fin.ext rfl⟩⟩
      rw [← hemb_img, Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]
    have hQ0_eq : Q 0 = Finset.univ.filter (fun y : Fin n => y.val < m + 1) :=
      Finset.eq_of_subset_of_card_le hQ0_sub (by rw [hfilt_card, (hQ.isFacet 0).card_eq])
    have hQ0_mem : ∀ y : Fin n, y ∈ Q 0 ↔ y.val < m + 1 := by
      intro y; rw [hQ0_eq]; simp
    have hP0_iff : ∀ x : Fin n, x ∈ P 0 ↔ (π x).val < m + 1 := by
      intro x
      rw [← hQ0_mem (π x)]
      dsimp [Q]
      exact ⟨Finset.mem_image_of_mem π,
        fun h => by obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp h; exact π.injective hzx ▸ hz⟩
    have hQ0_list : finsetToList (Q 0) = List.range (m + 1) := by
      refine eq_of_pairwise_lt_iff_mem (finsetToList_pairwise_lt (Q 0))
        List.pairwise_lt_range (fun a => ?_)
      rw [mem_finsetToList_iff, List.mem_range]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact (hQ0_mem y).mp hy
      · intro ha; exact ⟨⟨a, by omega⟩, (hQ0_mem ⟨a, by omega⟩).mpr ha, rfl⟩
    -- Backward DFS induction on `rem` (`t + rem = k`)
    have hdfs : ∀ (rem t : ℕ) (htr : t + rem = k),
        List.ofFn (fun i => finsetToList (Q i)) ∈
          dfsCanonical (m + 1) n rem
            (prefixLab (m + 1) P t (by omega)).2.1
            (prefixLab (m + 1) P t (by omega)).1
            (prevList Q t (by omega))
            (finsetToList (Q ⟨t, by omega⟩)) := by
      intro rem
      induction rem with
      | zero =>
          intro t htr
          have htk : t = k := by omega
          subst htk
          unfold dfsCanonical
          have hlast : (⟨t, by omega⟩ : Fin (t + 1)) = Fin.last t := Fin.ext rfl
          rw [hlast, filter_lt_eq_finsetToList_inter hQ0_mem]
          have hemp : Q (Fin.last t) ∩ Q 0 = ∅ :=
            Finset.disjoint_iff_inter_eq_empty.mp hQ.disjoint_ends.symm
          have hnil : finsetToList (Q (Fin.last t) ∩ Q 0) = [] := by
            rw [← List.length_eq_zero_iff, finsetToList_length, hemp, Finset.card_empty]
          rw [hnil]
          simp only [List.isEmpty_nil, ↓reduceIte, List.reverse_cons,
            prevList_reverse_eq_take Q t (le_refl t), List.mem_singleton]
          symm
          have hlen : (List.ofFn (fun i : Fin (t + 1) => finsetToList (Q i))).length = t + 1 := by
            simp
          have hsplit := List.take_append_drop t (List.ofFn (fun i : Fin (t + 1) => finsetToList (Q i)))
          have hdrop : (List.ofFn (fun i : Fin (t + 1) => finsetToList (Q i))).drop t =
              [finsetToList (Q (Fin.last t))] := by
            have hlt_len : t < (List.ofFn (fun i : Fin (t + 1) => finsetToList (Q i))).length := by
              simp
            rw [← List.getElem_cons_drop hlt_len, List.getElem_ofFn]
            have hdrop_end : (List.ofFn (fun i : Fin (t + 1) => finsetToList (Q i))).drop (t + 1) = [] := by
              simp
            rw [hdrop_end]; rfl
          rw [hdrop] at hsplit
          exact hsplit
      | succ rem' ih =>
          intro t htr
          have ht_lt : t < k := by omega
          have ht1_le : t + 1 ≤ k := by omega
          let it : Fin (k + 1) := ⟨t, by omega⟩
          let it1 : Fin (k + 1) := ⟨t + 1, by omega⟩
          have inv_t : LabInv (m := m) P t (prefixLab (m + 1) P t (by omega)) :=
            prefixLab_inv hP t (by omega)
          have inv_t1 : LabInv (m := m) P (t + 1) (prefixLab (m + 1) P (t + 1) ht1_le) :=
            prefixLab_inv hP (t + 1) ht1_le
          rcases hst : prefixLab (m + 1) P t (by omega) with ⟨no, nn, lab⟩
          rw [hst] at inv_t
          obtain ⟨v, e, hv_in, hv_out, he_in, he_out, hPt1_eq, hv_filt, he_filt⟩ :=
            pivot_diff_singleton (hP.isFacet it).card_eq (hP.isFacet it1).card_eq
              (hP.adj_ridge ⟨t, ht_lt⟩)
          have hstep_def : prefixLab (m + 1) P (t + 1) ht1_le =
            oneStepLab (finsetToList (P 0)) (finsetToList (P it)) (finsetToList (P it1))
              (no, nn, lab) := by
            change oneStepLab _ _ _ (prefixLab (m + 1) P t _) = _
            rw [hst]
          -- Remaining departures check passes
          unfold dfsCanonical
          have hrem_le : ((finsetToList (Q it)).filter (· < m + 1)).length ≤ rem' + 1 := by
            rw [filter_lt_eq_finsetToList_inter hQ0_mem, finsetToList_length]
            exact remaining_old_card_le hQ (rem' + 1) t htr
          have hnot_lt : ¬ (rem' + 1 < ((finsetToList (Q it)).filter (· < m + 1)).length) :=
            not_lt.mpr hrem_le
          rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot_lt h)), List.mem_flatMap]
          -- Choose `v' = (π v).val ∈ finsetToList (Q it)`
          refine ⟨(π v).val, (finsetToList_mem_fin (π v)).mpr (Finset.mem_image_of_mem π hv_in), ?_⟩
          have hv_cov : v ∈ U := inv_k.cover_prefix it (by omega) hv_in
          have he_cov : e ∈ U := inv_k.cover_prefix it1 (by omega) he_in
          have hv_lk_k : lookupLabel v.val lab_k = some (π v).val := hπ v hv_cov
          have he_lk_k : lookupLabel e.val lab_k = some (π e).val := hπ e he_cov
          -- Departure order check on `(π v).val`
          let p1 : ℕ × List (ℕ × ℕ) :=
            if (finsetToList (P 0)).contains v.val && (lookupLabel v.val lab).isNone then
              (no + 1, (v.val, no) :: lab)
            else (no, lab)
          have hv_order :
              (no ≤ (π v).val && (π v).val < m + 1 && ((π v).val != no)) = false ∧
              (if no ≤ (π v).val && (π v).val < m + 1 then no + 1 else no) = p1.1 := by
            by_cases hv0 : v ∈ P 0
            · have hv_lt_d : (π v).val < m + 1 := (hP0_iff v).mp hv0
              have hv_in_b : (finsetToList (P 0)).contains v.val = true :=
                List.contains_iff_mem.mpr ((finsetToList_mem_fin v).mpr hv0)
              cases hvl : lookupLabel v.val lab with
              | some y =>
                  have hy_lt : y < no := inv_t.old_range v hv0 y hvl
                  have hmono := prefixLab_lookup_mono (m + 1) P (t := t) (by omega)
                    (by rw [hst]; exact hvl) (le_refl k) (by omega)
                  have hy_eq : y = (π v).val := Option.some.inj (hmono.symm.trans hv_lk_k)
                  have hpv_lt : (π v).val < no := hy_eq ▸ hy_lt
                  have hnle : ¬ (no ≤ (π v).val) := not_le.mpr hpv_lt
                  dsimp [p1]
                  rw [hv_in_b, hvl]
                  simp [hnle]
              | none =>
                  have hp1_lk : lookupLabel v.val p1.2 = some no := by
                    dsimp [p1]; rw [hv_in_b, hvl]; simp [lookupLabel]
                  have hnext_lk : lookupLabel v.val (prefixLab (m + 1) P (t + 1) ht1_le).2.2 =
                      some no := by
                    rw [hstep_def]
                    unfold oneStepLab
                    simp only [hv_filt, he_filt, List.headD_cons]
                    change lookupLabel v.val (if (!(finsetToList (P 0)).contains e.val) &&
                        (lookupLabel e.val p1.2).isNone then
                        (p1.1, nn + 1, (e.val, nn) :: p1.2) else (p1.1, nn, p1.2)).2.2 = some no
                    by_cases hc2 : ((!(finsetToList (P 0)).contains e.val) &&
                        (lookupLabel e.val p1.2).isNone) = true
                    · simp only [hc2, ↓reduceIte]
                      simp only [Bool.and_eq_true] at hc2
                      exact lookupLabel_preserve_of_isNone hp1_lk hc2.2
                    · simp only [hc2, Bool.false_eq_true, ↓reduceIte]; exact hp1_lk
                  have hmono := prefixLab_lookup_mono (m + 1) P ht1_le hnext_lk (le_refl k) ht1_le
                  have hpv_eq : (π v).val = no := Option.some.inj (hv_lk_k.symm.trans hmono)
                  have hno_lt : no < m + 1 := hpv_eq ▸ hv_lt_d
                  dsimp [p1]
                  rw [hv_in_b, hvl, hpv_eq]
                  simp
                  omega
            · have hv_ge_d : ¬ ((π v).val < m + 1) := fun h => hv0 ((hP0_iff v).mpr h)
              have hv_out_b : (finsetToList (P 0)).contains v.val = false := by
                cases hcb : (finsetToList (P 0)).contains v.val with
                | false => rfl
                | true => exact False.elim (hv0 ((finsetToList_mem_fin v).mp
                    (List.contains_iff_mem.mp hcb)))
              dsimp [p1]
              rw [hv_out_b]
              simp [hv_ge_d]
          simp only [hv_order.1, Bool.false_eq_true, ↓reduceIte, hv_order.2,
            List.mem_flatMap, List.mem_range]
          -- Entry order check on `(π e).val`
          have he_order :
              (π e).val < Nat.min (nn + 1) n ∧
              Nat.max nn ((π e).val + 1) = (prefixLab (m + 1) P (t + 1) ht1_le).2.1 ∧
              p1.1 = (prefixLab (m + 1) P (t + 1) ht1_le).1 := by
            have hnn_ge : m + 1 ≤ nn := by
              have := inv_t.new_card; dsimp at this; omega
            rw [hstep_def]
            unfold oneStepLab
            simp only [hv_filt, he_filt, List.headD_cons]
            change (π e).val < Nat.min (nn + 1) n ∧
              Nat.max nn ((π e).val + 1) =
                (if (!(finsetToList (P 0)).contains e.val) && (lookupLabel e.val p1.2).isNone then
                  (p1.1, nn + 1, (e.val, nn) :: p1.2) else (p1.1, nn, p1.2)).2.1 ∧
              p1.1 =
                (if (!(finsetToList (P 0)).contains e.val) && (lookupLabel e.val p1.2).isNone then
                  (p1.1, nn + 1, (e.val, nn) :: p1.2) else (p1.1, nn, p1.2)).1
            by_cases he0 : e ∈ P 0
            · have he_lt_d : (π e).val < m + 1 := (hP0_iff e).mp he0
              have he_in_b : (finsetToList (P 0)).contains e.val = true :=
                List.contains_iff_mem.mpr ((finsetToList_mem_fin e).mpr he0)
              rw [he_in_b]
              simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              refine ⟨?_, ?_, trivial⟩
              · have : (π e).val < n := (π e).isLt
                unfold Nat.min; omega
              · unfold Nat.max; omega
            · have he_out_b : (finsetToList (P 0)).contains e.val = false := by
                cases hcb : (finsetToList (P 0)).contains e.val with
                | false => rfl
                | true => exact False.elim (he0 ((finsetToList_mem_fin e).mp
                    (List.contains_iff_mem.mp hcb)))
              rw [he_out_b]
              cases hel : lookupLabel e.val p1.2 with
              | some y =>
                  have hy_lt : y < nn := by
                    dsimp [p1] at hel
                    by_cases hc1 : ((finsetToList (P 0)).contains v.val &&
                        (lookupLabel v.val lab).isNone) = true
                    · simp only [hc1, ↓reduceIte] at hel
                      have hc1' := hc1; simp only [Bool.and_eq_true] at hc1'
                      have hv0' : v ∈ P 0 :=
                        (finsetToList_mem_fin v).mp (List.contains_iff_mem.mp hc1'.1)
                      have hev : e ≠ v := fun h => he0 (h ▸ hv0')
                      have hbeq : (e.val == v.val) = false :=
                        beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne hev)
                      simp only [lookupLabel, hbeq] at hel
                      exact (inv_t.new_range e he0 y hel).2
                    · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hel
                      exact (inv_t.new_range e he0 y hel).2
                  have hnext_lk : lookupLabel e.val (prefixLab (m + 1) P (t + 1) ht1_le).2.2 =
                      some y := by
                    rw [hstep_def]
                    unfold oneStepLab
                    simp only [hv_filt, he_filt, List.headD_cons]
                    change lookupLabel e.val
                      (if (!(finsetToList (P 0)).contains e.val) &&
                        (lookupLabel e.val p1.2).isNone then
                        (p1.1, nn + 1, (e.val, nn) :: p1.2) else (p1.1, nn, p1.2)).2.2 = some y
                    rw [he_out_b, hel]; exact hel
                  have hmono := prefixLab_lookup_mono (m + 1) P ht1_le hnext_lk (le_refl k) ht1_le
                  have hpe_eq : (π e).val = y := Option.some.inj (he_lk_k.symm.trans hmono)
                  simp only [Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨?_, ?_, trivial⟩
                  · have : (π e).val < n := (π e).isLt
                    unfold Nat.min; omega
                  · unfold Nat.max; omega
              | none =>
                  have hnext_lk : lookupLabel e.val (prefixLab (m + 1) P (t + 1) ht1_le).2.2 =
                      some nn := by
                    rw [hstep_def]
                    unfold oneStepLab
                    simp only [hv_filt, he_filt, List.headD_cons]
                    change lookupLabel e.val
                      (if (!(finsetToList (P 0)).contains e.val) &&
                        (lookupLabel e.val p1.2).isNone then
                        (p1.1, nn + 1, (e.val, nn) :: p1.2) else (p1.1, nn, p1.2)).2.2 = some nn
                    rw [he_out_b, hel]
                    simp [lookupLabel]
                  have hmono := prefixLab_lookup_mono (m + 1) P ht1_le hnext_lk (le_refl k) ht1_le
                  have hpe_eq : (π e).val = nn := Option.some.inj (he_lk_k.symm.trans hmono)
                  simp only [Option.isNone_none, Bool.not_false, Bool.and_self, ↓reduceIte]
                  refine ⟨?_, ?_, trivial⟩
                  · have : (π e).val < n := (π e).isLt
                    unfold Nat.min; omega
                  · unfold Nat.max; omega
          refine ⟨(π e).val, he_order.1, ?_⟩
          have he_not_cur : (finsetToList (Q it)).contains (π e).val = false := by
            cases hcb : (finsetToList (Q it)).contains (π e).val with
            | false => rfl
            | true =>
                have hmem : π e ∈ Q it :=
                  (finsetToList_mem_fin (π e)).mp (List.contains_iff_mem.mp hcb)
                obtain ⟨z, hz, hze⟩ := Finset.mem_image.mp hmem
                exact False.elim (he_out (π.injective hze ▸ hz))
          dsimp only [it] at he_not_cur
          rw [he_not_cur]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hF_eq : insertSortedNat (π e).val ((finsetToList (Q it)).erase (π v).val) =
              finsetToList (Q it1) := by
            have hQ1_eq : Q it1 = insert (π e) ((Q it).erase (π v)) := by
              dsimp [Q]
              rw [hPt1_eq, Finset.image_insert, Finset.image_erase π.injective]
            rw [hQ1_eq]
            refine eq_of_pairwise_lt_iff_mem
              (insertSortedNat_pairwise_lt _ ((finsetToList_pairwise_lt (Q it)).erase _))
              (finsetToList_pairwise_lt _) (fun a => ?_)
            have hnd : (finsetToList (Q it)).Nodup :=
              (finsetToList_pairwise_lt (Q it)).imp ne_of_lt
            rw [mem_insertSortedNat, hnd.mem_erase_iff]
            conv_rhs => rw [mem_finsetToList_iff]
            constructor
            · rintro (rfl | ⟨hne, hx_mem⟩)
              · exact ⟨π e, Finset.mem_insert_self _ _, rfl⟩
              · obtain ⟨y, hy, rfl⟩ := mem_finsetToList_iff.mp hx_mem
                exact ⟨y, Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨fun h => hne (congr_arg Fin.val h), hy⟩), rfl⟩
            · rintro ⟨y, hy, rfl⟩
              rcases Finset.mem_insert.mp hy with rfl | hyer
              · exact Or.inl rfl
              · obtain ⟨hy_ne, hy_it⟩ := Finset.mem_erase.mp hyer
                exact Or.inr ⟨Fin.val_ne_of_ne hy_ne, (finsetToList_mem_fin y).mpr hy_it⟩
          rw [hF_eq]
          have hany_false : (prevList Q t (by omega)).any
              (fun G => decide ((m + 1) - 1 ≤
                ((finsetToList (Q it1)).filter (fun x => G.contains x)).length)) = false := by
            rw [List.any_eq_false]
            intro G hG
            obtain ⟨j, hj_lt, rfl⟩ := (mem_prevList_iff Q t (by omega) G).mp hG
            rw [filter_contains_eq_finsetToList_inter, finsetToList_length, Finset.inter_comm]
            simp only [Bool.not_eq_true, decide_eq_false_iff_not, not_le, Nat.add_sub_cancel]
            exact hQ.inter_card_lt_of_dist_ge_two (i := ⟨j, by omega⟩) (j := it1)
              (by show j + 2 ≤ t + 1; omega)
          simp only [hany_false, Bool.false_eq_true, ↓reduceIte, he_order.2.1, he_order.2.2]
          exact ih (t + 1) (by omega)
    have h0 := hdfs k 0 (Nat.zero_add k)
    dsimp only [prefixLab, prevList] at h0
    have hfin0 : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
    rw [hfin0, hQ0_list] at h0
    exact h0

private lemma mem_foldr_enumerate {d : ℕ} {p : List (List ℕ)} :
    ∀ {L : List (List (List ℕ))}, p ∈ L →
      (let pRev := canonicalPath d p.reverse
       match cmpPath p pRev with | .gt => pRev | _ => p) ∈
      L.foldr (fun q acc =>
        let qRev := canonicalPath d q.reverse
        let rep := match cmpPath q qRev with | .gt => qRev | _ => q
        insertSortedPath rep acc) []
  | [], hp => by cases hp
  | q :: qs, hp => by
      rcases List.mem_cons.mp hp with rfl | hpqs
      · exact mem_insertSortedPath _ _
      · exact mem_insertSortedPath_of_mem _ _ (mem_foldr_enumerate hpqs)

/-- **Completeness of `enumerateTypes`**: every end-disjoint facet geodesic of length `k` in any
`UniformChirotope m n` (`m + 2 ≤ n`) reduces up to vertex relabelling and path reversal to one of
the canonical path types in `enumerateTypes (m + 1) n k`. -/
theorem exists_canonical_type_of_disjoint_geodesic {m n k : ℕ} (hm : m + 2 ≤ n)
    (C : UniformChirotope m n) {P : Fin (k + 1) → Finset (Fin n)}
    (hP : C.IsDisjointFacetGeodesic P) :
    ∃ path ∈ enumerateTypes (m + 1) n k,
      ∃ (hpath_len : path.length = k + 1)
        (C' : UniformChirotope m n) (P' : Fin (k + 1) → Finset (Fin n)),
        C'.IsDisjointFacetGeodesic P' ∧
        ∀ s : Fin (k + 1), listToFinset n (path[s.val]'(by omega)) = P' s := by
  obtain ⟨π₁, hQ₁, _, hmem_dfs⟩ := canonicalPath_relabels_geodesic hm C hP
  let Q₁ : Fin (k + 1) → Finset (Fin n) := fun i => (P i).image π₁
  let p₁ : List (List ℕ) := List.ofFn (fun i => finsetToList (Q₁ i))
  change p₁ ∈ dfsCanonical (m + 1) n k (m + 1) 0 [] (List.range (m + 1)) at hmem_dfs
  let Q₁_rev : Fin (k + 1) → Finset (Fin n) := fun i => Q₁ i.rev
  have hQ₁_rev : (C.relabel π₁.symm).IsDisjointFacetGeodesic Q₁_rev := hQ₁.rev
  obtain ⟨π₂, hQ₂, hcan_rev, _⟩ := canonicalPath_relabels_geodesic hm (C.relabel π₁.symm) hQ₁_rev
  let Q₂ : Fin (k + 1) → Finset (Fin n) := fun i => (Q₁_rev i).image π₂
  have hp₁_rev : p₁.reverse = List.ofFn (fun i => finsetToList (Q₁_rev i)) := by
    apply List.ext_getElem
    · simp [p₁]
    · intro idx h1 h2
      simp only [p₁, Q₁_rev, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
      congr 1
      congr 1
      ext
      simp [Fin.rev]
  let pRev := canonicalPath (m + 1) p₁.reverse
  have hpRev_eq : pRev = List.ofFn (fun i => finsetToList (Q₂ i)) := by
    dsimp [pRev]
    rw [hp₁_rev]
    exact hcan_rev
  let rep := match cmpPath p₁ pRev with | .gt => pRev | _ => p₁
  have hrep_mem : rep ∈ enumerateTypes (m + 1) n k := by
    unfold enumerateTypes
    exact mem_foldr_enumerate (d := m + 1) hmem_dfs
  refine ⟨rep, hrep_mem, ?_⟩
  have hcase : rep = p₁ ∨ rep = pRev := by
    dsimp [rep]
    cases cmpPath p₁ pRev <;> simp
  rcases hcase with hEq | hEq
  · rw [hEq]
    refine ⟨by simp [p₁], C.relabel π₁.symm, Q₁, hQ₁, fun s => ?_⟩
    dsimp [p₁]
    rw [List.getElem_ofFn, listToFinset_finsetToList]
  · rw [hEq, hpRev_eq]
    refine ⟨by simp, (C.relabel π₁.symm).relabel π₂.symm, Q₂, hQ₂, fun s => ?_⟩
    rw [List.getElem_ofFn, listToFinset_finsetToList]

/-- Pure-kernel batch verifier checking that `certs` supplies a valid trimmed RUP refutation for
every canonical path type in `enumerateTypes (m + 1) n k`. -/
def verifyAllPathRefutations (m n k : ℕ)
    (certs : List (List ClauseRule × List (Clause × List ℕ))) : Bool :=
  let types := enumerateTypes (m + 1) n k
  (types.length == certs.length) &&
    (types.zip certs).all (fun pc => verifyPathRefutation m n k pc.1 pc.2.1 pc.2.2)

private lemma all_zip_refuted {m n k : ℕ} :
    ∀ (types : List (List (List ℕ)))
      (certs : List (List ClauseRule × List (Clause × List ℕ))),
      types.length = certs.length →
      (types.zip certs).all (fun pc => verifyPathRefutation m n k pc.1 pc.2.1 pc.2.2) = true →
      ∀ path ∈ types, ∃ rules steps, verifyPathRefutation m n k path rules steps = true
  | [], [], _, _, path, hp => by cases hp
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | t :: ts, (rules, steps) :: cs, hlen, hall, path, hp => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
      rcases List.mem_cons.mp hp with rfl | hpts
      · exact ⟨rules, steps, hall.1⟩
      · exact all_zip_refuted ts cs (Nat.succ.inj hlen) hall.2 path hpts

/-- **Master Certificate Theorem**: if `m + 2 ≤ n` and `verifyAllPathRefutations m n k certs = true`,
no uniform chirotope `C : UniformChirotope m n` admits an end-disjoint facet geodesic of length
`k`. -/
theorem no_disjoint_geodesic_of_all_types_refuted {m n k : ℕ} (hm : m + 2 ≤ n)
    {certs : List (List ClauseRule × List (Clause × List ℕ))}
    (hver : verifyAllPathRefutations m n k certs = true)
    (C : UniformChirotope m n) (P : Fin (k + 1) → Finset (Fin n)) :
    ¬ C.IsDisjointFacetGeodesic P := by
  intro hP
  obtain ⟨path, hpath_mem, hpath_len, C', P', hP', hpath_eq⟩ :=
    exists_canonical_type_of_disjoint_geodesic hm C hP
  unfold verifyAllPathRefutations at hver
  simp only [Bool.and_eq_true, beq_iff_eq] at hver
  obtain ⟨rules, steps, href⟩ := all_zip_refuted _ _ hver.1 hver.2 path hpath_mem
  exact verifyPathRefutation_sound hm href hpath_len C' hP' hpath_eq

/-- **Decomposed Master Certificate Theorem**: if `m + 2 ≤ n`, `enumerateTypes (m + 1) n k = certs`,
and every `path ∈ certs` admits `(rules, steps)` with `verifyPathRefutation m n k path rules steps = true`,
then no uniform chirotope `C : UniformChirotope m n` admits an end-disjoint facet geodesic of length `k`.
Splitting each path refutation into its own top-level lemma resets the Lean kernel's WHNF cache
between path types and keeps peak memory far below `-M 4096`. -/
theorem no_disjoint_geodesic_of_every_type_refuted {m n k : ℕ} (hm : m + 2 ≤ n)
    {certs : List (List (List ℕ))}
    (htypes : enumerateTypes (m + 1) n k = certs)
    (href : ∀ path ∈ certs, ∃ rules steps, verifyPathRefutation m n k path rules steps = true)
    (C : UniformChirotope m n) (P : Fin (k + 1) → Finset (Fin n)) :
    ¬ C.IsDisjointFacetGeodesic P := by
  intro hP
  obtain ⟨path, hpath_mem, hpath_len, C', P', hP', hpath_eq⟩ :=
    exists_canonical_type_of_disjoint_geodesic hm C hP
  rw [htypes] at hpath_mem
  obtain ⟨rules, steps, hok⟩ := href path hpath_mem
  exact verifyPathRefutation_sound hm hok hpath_len C' hP' hpath_eq

end TruthMines.FewFacetPolytopeDiameter
