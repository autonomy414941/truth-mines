module

public import TruthMines.Results.MetricTSPOneTwoGap.BipartiteDual

/-!
# Functional-Graph Pure-Cycle Decomposition into Anchors, Stars, and Length-`2` Paths

Decomposes any saturated pure-cycle functional graph `(C : Fin m → PureCycle c, f : Fin m → Fin N)`
into:
1. `anchors ⊆ Fin m` matched directly into the non-pure vertex set `V_np` (`∀ i ∈ anchors, f i ∈ V_np`),
2. a combined cost-`1` `PathCover` of all remaining pure cycles (`Finset.univ \ anchors`)
   satisfying the exact `11/9` bound `9 * pc.paths.length ≤ 2 * |S_rem|`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset

/-- Cost-`1` `PathCover` with `9 * p ≤ 2 * |S|` for any open directed pure-cycle chain
`z₀ → z₁ → … → z_{r-1}` of length `r ≥ 2`. -/
lemma coverDirectedPureChain {N m : ℕ} {c : Sym2 (Fin N) → ℝ}
    (C : Fin m → PureCycle c)
    (hDisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i).verts.toFinset (C j).verts.toFinset)
    (f : Fin m → Fin N) (hInj : Function.Injective f)
    (hAdj : ∀ i : Fin m, ∃ w ∈ (C i).verts, c s(w, f i) = 1) :
    ∀ (L : List (Fin m)),
      2 ≤ L.length →
      L.Nodup →
      (∀ k : ℕ, (hk : k + 1 < L.length) →
        f (L[k]'(by omega)) ∈ (C (L[k + 1]'hk)).verts) →
      ∃ pc : PathCover c (L.toFinset.biUnion fun i => (C i).verts.toFinset),
        9 * pc.paths.length ≤ 2 * (L.toFinset.biUnion fun i => (C i).verts.toFinset).card
  | [], hlen, _, _ => by simp at hlen
  | [_], hlen, _, _ => by simp at hlen
  | [a, b], _, hnd, hchain => by
    classical
    have hab : a ≠ b := by simpa using hnd
    have hfab : f a ∈ (C b).verts := hchain 0 (by simp)
    have hne : ({a} : Finset (Fin m)).Nonempty := singleton_nonempty a
    have hDisj₀ : ∀ i ∈ ({a} : Finset (Fin m)),
        Disjoint (C i).verts.toFinset (C b).verts.toFinset := by
      intro i hi
      rw [mem_singleton.mp hi]
      exact hDisjC a b hab
    have hf₀ : ∀ i ∈ ({a} : Finset (Fin m)), f i ∈ (C b).verts := by
      intro i hi; rw [mem_singleton.mp hi]; exact hfab
    obtain ⟨pc₀, hbd₀⟩ :=
      exists_pathCover_pureCycle_star (C b) C {a} hne hDisjC hDisj₀ f hInj hf₀
        (fun i _ => hAdj i)
    have hSetEq :
        (C b).verts.toFinset ∪ (({a} : Finset (Fin m)).biUnion fun i => (C i).verts.toFinset) =
          ([a, b] : List (Fin m)).toFinset.biUnion fun i => (C i).verts.toFinset := by
      ext x; simp [or_comm]
    refine ⟨pc₀.castSet hSetEq, ?_⟩
    change 9 * pc₀.paths.length ≤ _
    rwa [← hSetEq]
  | [a, b, d], _, hnd, hchain => by
    classical
    obtain ⟨hab_not, hbd_nd⟩ := List.nodup_cons.mp hnd
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hab_not
    have hbd : b ≠ d := by simpa using hbd_nd
    have hfab : f a ∈ (C b).verts := hchain 0 (by simp)
    have hfbd : f b ∈ (C d).verts := hchain 1 (by simp)
    obtain ⟨wa, hwa, hca⟩ := hAdj a
    obtain ⟨wb, hwb, hcb⟩ := hAdj b
    obtain ⟨pc₀, hlen₀⟩ :=
      exists_pathCover_pureCycle_path2 (C a) (C b) (C d)
        (hDisjC a b hab_not.1) (hDisjC a d hab_not.2) (hDisjC b d hbd)
        hwa hfab hwb hfbd hca hcb
    have hSetEq :
        (C a).verts.toFinset ∪ (C b).verts.toFinset ∪ (C d).verts.toFinset =
          ([a, b, d] : List (Fin m)).toFinset.biUnion fun i => (C i).verts.toFinset := by
      ext x; simp
    refine ⟨pc₀.castSet hSetEq, ?_⟩
    change 9 * pc₀.paths.length ≤ _
    rw [← hSetEq]
    have hCardGe9 :
        9 ≤ ((C a).verts.toFinset ∪ (C b).verts.toFinset ∪ (C d).verts.toFinset).card := by
      have hd1 : Disjoint ((C a).verts.toFinset ∪ (C b).verts.toFinset) (C d).verts.toFinset :=
        Finset.disjoint_union_left.mpr ⟨hDisjC a d hab_not.2, hDisjC b d hbd⟩
      rw [Finset.card_union_of_disjoint hd1,
          Finset.card_union_of_disjoint (hDisjC a b hab_not.1),
          List.toFinset_card_of_nodup (C a).nodup,
          List.toFinset_card_of_nodup (C b).nodup,
          List.toFinset_card_of_nodup (C d).nodup]
      have ha3 := (C a).len_ge_three
      have hb3 := (C b).len_ge_three
      have hd3 := (C d).len_ge_three
      omega
    omega
  | a :: b :: c₁ :: c₂ :: rest, _, hnd, hchain => by
    classical
    let head2 : List (Fin m) := [a, b]
    let tailR : List (Fin m) := c₁ :: c₂ :: rest
    have hnd_split : (head2 ++ tailR).Nodup := by simpa [head2, tailR] using hnd
    have hnd_app := List.nodup_append.mp hnd_split
    have hchain_head : ∀ k : ℕ, (hk : k + 1 < head2.length) →
        f (head2[k]'(by omega)) ∈ (C (head2[k + 1]'hk)).verts := by
      intro k hk
      have hk0 : k = 0 := by simp [head2] at hk; omega
      subst hk0
      exact hchain 0 (by simp)
    have hchain_tail : ∀ k : ℕ, (hk : k + 1 < tailR.length) →
        f (tailR[k]'(by omega)) ∈ (C (tailR[k + 1]'hk)).verts := by
      intro k hk
      have hk' : (k + 2) + 1 < (a :: b :: c₁ :: c₂ :: rest).length := by
        simp [tailR] at hk ⊢; omega
      simpa [tailR] using hchain (k + 2) hk'
    obtain ⟨pc₁, hbd₁⟩ :=
      coverDirectedPureChain C hDisjC f hInj hAdj head2 (by simp [head2]) hnd_app.1 hchain_head
    obtain ⟨pc₂, hbd₂⟩ :=
      coverDirectedPureChain C hDisjC f hInj hAdj tailR (by simp [tailR]) hnd_app.2.1 hchain_tail
    let S₁ := head2.toFinset.biUnion fun i => (C i).verts.toFinset
    let S₂ := tailR.toFinset.biUnion fun i => (C i).verts.toFinset
    have hDisjS : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_biUnion_left]
      intro i hi
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      have hij : i ≠ j := hnd_app.2.2 i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj)
      exact hDisjC i j hij
    let pcComb := pc₁.disjointUnion hDisjS pc₂
    have hUnionEq :
        S₁ ∪ S₂ =
          ((a :: b :: c₁ :: c₂ :: rest : List (Fin m)).toFinset.biUnion
            fun i => (C i).verts.toFinset) := by
      have hfs : head2.toFinset ∪ tailR.toFinset =
          (a :: b :: c₁ :: c₂ :: rest : List (Fin m)).toFinset := by
        ext i; simp [head2, tailR]; tauto
      dsimp [S₁, S₂]
      rw [← Finset.union_biUnion, hfs]
    refine ⟨pcComb.castSet hUnionEq, ?_⟩
    have hlen : (pcComb.castSet hUnionEq).paths.length = pc₁.paths.length + pc₂.paths.length := by
      simp [pcComb, PathCover.castSet, PathCover.disjointUnion]
    rw [hlen, ← hUnionEq, Finset.card_union_of_disjoint hDisjS]
    change 9 * pc₁.paths.length ≤ 2 * S₁.card at hbd₁
    change 9 * pc₂.paths.length ≤ 2 * S₂.card at hbd₂
    omega
/-- Extracts a directed cycle `Z` of length `≥ 2` from a nonempty leaf-free functional graph on `U`,
such that no node in `U \ Z` points into `Z`. -/
private lemma extractCycleOfNoLeaves {N m : ℕ} {c : Sym2 (Fin N) → ℝ}
    (C : Fin m → PureCycle c) (f : Fin m → Fin N)
    (U : Finset (Fin m)) (hUne : U.Nonempty) (p : Fin m → Option (Fin m))
    (hEdge : ∀ u ∈ U, ∀ w ∈ U, p u = some w → u ≠ w ∧ f u ∈ (C w).verts)
    (hNoLeaves : ∀ y ∈ U, ∃ u ∈ U, p u = some y) :
    ∃ Z : List (Fin m),
      2 ≤ Z.length ∧
      Z.Nodup ∧
      Z.toFinset ⊆ U ∧
      (∀ k : ℕ, (hk : k + 1 < Z.length) →
        f (Z[k]'(by omega)) ∈ (C (Z[k + 1]'hk)).verts) ∧
      (∀ u ∈ U \ Z.toFinset, ∀ z ∈ Z.toFinset, p u ≠ some z) := by
  classical
  let pre : U → U := fun y =>
    ⟨Classical.choose (hNoLeaves y.1 y.2), (Classical.choose_spec (hNoLeaves y.1 y.2)).1⟩
  have hpre_spec : ∀ y : U, p (pre y).1 = some y.1 :=
    fun y => (Classical.choose_spec (hNoLeaves y.1 y.2)).2
  have hpre_inj : Function.Injective pre := by
    intro y₁ y₂ hEq
    have hp := hpre_spec y₁
    rw [hEq, hpre_spec y₂] at hp
    exact Subtype.ext (Option.some.inj hp.symm)
  let ePre : U ≃ U := Equiv.ofBijective pre (Finite.injective_iff_bijective.mp hpre_inj)
  let σ : U ≃ U := ePre.symm
  have hσ_p : ∀ u : U, p u.1 = some (σ u).1 := by
    intro u
    have h1 : pre (σ u) = u := by
      change ePre (ePre.symm u) = u
      exact ePre.apply_symm_apply u
    have h2 := hpre_spec (σ u)
    rwa [h1] at h2
  let x₀ : U := ⟨hUne.choose, hUne.choose_spec⟩
  have hex_per : ∃ L : ℕ, 0 < L ∧ (σ^[L]) x₀ = x₀ := by
    let g : Fin (Fintype.card U + 1) → U := fun t => (σ^[t.1]) x₀
    obtain ⟨t₁, t₂, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    have hval_ne : t₁.1 ≠ t₂.1 := fun h => hne (Fin.ext h)
    rcases lt_trichotomy t₁.1 t₂.1 with hlt | hEqv | hgt
    · refine ⟨t₂.1 - t₁.1, by omega, ?_⟩
      have hadd : t₁.1 + (t₂.1 - t₁.1) = t₂.1 := by omega
      have hiter : (σ^[t₁.1]) ((σ^[t₂.1 - t₁.1]) x₀) = (σ^[t₁.1]) x₀ := by
        rw [← Function.iterate_add_apply, hadd]
        exact hEq.symm
      exact (σ.injective.iterate t₁.1) hiter
    · exact absurd hEqv hval_ne
    · refine ⟨t₁.1 - t₂.1, by omega, ?_⟩
      have hadd : t₂.1 + (t₁.1 - t₂.1) = t₁.1 := by omega
      have hiter : (σ^[t₂.1]) ((σ^[t₁.1 - t₂.1]) x₀) = (σ^[t₂.1]) x₀ := by
        rw [← Function.iterate_add_apply, hadd]
        exact hEq
      exact (σ.injective.iterate t₂.1) hiter
  let L := Nat.find hex_per
  obtain ⟨hL_pos, hL_per⟩ := Nat.find_spec hex_per
  have hL_ge2 : 2 ≤ L := by
    by_contra hlt2
    have hL1 : L = 1 := by omega
    have hperL : (σ^[L]) x₀ = x₀ := hL_per
    rw [hL1] at hperL
    have hfix : σ x₀ = x₀ := by simpa using hperL
    have hp_self : p x₀.1 = some x₀.1 := by rw [hσ_p x₀, hfix]
    exact (hEdge x₀.1 x₀.2 x₀.1 x₀.2 hp_self).1 rfl
  let Z : List (Fin m) := (List.range L).map fun k => ((σ^[k]) x₀).1
  have hZ_len : Z.length = L := by simp [Z]
  have hZ_nd : Z.Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro k₁ hk₁ k₂ hk₂ hEq
    simp only [List.mem_range] at hk₁ hk₂
    have hSubEq : (σ^[k₁]) x₀ = (σ^[k₂]) x₀ := Subtype.ext hEq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exfalso
      have hadd : k₁ + (k₂ - k₁) = k₂ := by omega
      have hiter : (σ^[k₁]) ((σ^[k₂ - k₁]) x₀) = (σ^[k₁]) x₀ := by
        rw [← Function.iterate_add_apply, hadd]; exact hSubEq.symm
      have hper' : (σ^[k₂ - k₁]) x₀ = x₀ := (σ.injective.iterate k₁) hiter
      exact Nat.find_min hex_per (by omega : k₂ - k₁ < L) ⟨by omega, hper'⟩
    · rfl
    · exfalso
      have hadd : k₂ + (k₁ - k₂) = k₁ := by omega
      have hiter : (σ^[k₂]) ((σ^[k₁ - k₂]) x₀) = (σ^[k₂]) x₀ := by
        rw [← Function.iterate_add_apply, hadd]; exact hSubEq
      have hper' : (σ^[k₁ - k₂]) x₀ = x₀ := (σ.injective.iterate k₂) hiter
      exact Nat.find_min hex_per (by omega : k₁ - k₂ < L) ⟨by omega, hper'⟩
  have hZ_sub : Z.toFinset ⊆ U := by
    intro z hz
    rcases List.mem_map.mp (List.mem_toFinset.mp hz) with ⟨k, _, rfl⟩
    exact ((σ^[k]) x₀).2
  refine ⟨Z, by omega, hZ_nd, hZ_sub, ?_, ?_⟩
  · intro k hk
    rw [hZ_len] at hk
    have hZk : Z[k]'(by rw [hZ_len]; omega) = ((σ^[k]) x₀).1 := by simp [Z]
    have hZk1 : Z[k + 1]'(by rw [hZ_len]; exact hk) = (σ ((σ^[k]) x₀)).1 := by
      simp [Z, Function.iterate_succ_apply']
    rw [hZk, hZk1]
    exact (hEdge _ ((σ^[k]) x₀).2 _ (σ ((σ^[k]) x₀)).2 (hσ_p ((σ^[k]) x₀))).2
  · intro u hu z hz hpuz
    rcases Finset.mem_sdiff.mp hu with ⟨huU, huNotZ⟩
    let uU : U := ⟨u, huU⟩
    have hσu : (σ uU).1 = z := Option.some.inj ((hσ_p uU).symm.trans hpuz)
    rcases List.mem_map.mp (List.mem_toFinset.mp hz) with ⟨k, hk, hkz⟩
    rw [List.mem_range] at hk
    have hEqU : σ uU = (σ^[k]) x₀ := Subtype.ext (hσu.trans hkz.symm)
    cases k with
    | zero =>
      have hL_succ : (L - 1) + 1 = L := by omega
      have hEq0 : σ uU = σ ((σ^[L - 1]) x₀) := by
        calc
          σ uU = x₀ := hEqU
          _ = (σ^[L]) x₀ := hL_per.symm
          _ = (σ^[(L - 1) + 1]) x₀ := by rw [hL_succ]
          _ = σ ((σ^[L - 1]) x₀) := Function.iterate_succ_apply' σ (L - 1) x₀
      have hu_eq : uU = (σ^[L - 1]) x₀ := σ.injective hEq0
      apply huNotZ
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨L - 1, List.mem_range.mpr (by omega), congrArg Subtype.val hu_eq.symm⟩
    | succ k' =>
      rw [Function.iterate_succ_apply'] at hEqU
      have hu_eq : uU = (σ^[k']) x₀ := σ.injective hEqU
      apply huNotZ
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨k', List.mem_range.mpr (by omega), congrArg Subtype.val hu_eq.symm⟩
/-- Active directed edges of `(U, p)` inside `U`. -/
private noncomputable def activeNodes {m : ℕ} (U : Finset (Fin m)) (p : Fin m → Option (Fin m)) :
    Finset (Fin m) :=
  open Classical in
  U.filter fun u => ∃ w ∈ U, p u = some w

private theorem decompose_pureCycles_aux {N m : ℕ} {c : Sym2 (Fin N) → ℝ}
    (C : Fin m → PureCycle c)
    (hDisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i).verts.toFinset (C j).verts.toFinset)
    (V_np : Finset (Fin N))
    (f : Fin m → Fin N) (hInj : Function.Injective f)
    (hAdj : ∀ i : Fin m, ∃ w ∈ (C i).verts, c s(w, f i) = 1) :
    ∀ (bound : ℕ) (U : Finset (Fin m)) (p : Fin m → Option (Fin m)),
      U.card * (m + 1) + (activeNodes U p).card ≤ bound →
      (∀ u ∈ U, ∀ w ∈ U, p u = some w → u ≠ w ∧ f u ∈ (C w).verts) →
      (∀ z ∈ U, (¬∃ w ∈ U, p z = some w) →
        f z ∈ V_np ∨ ∃ y ∈ U, p y = some z ∧ ∀ u ∈ U, p u ≠ some y) →
      ∃ (anchors : Finset (Fin m))
        (pc : PathCover c ((U \ anchors).biUnion fun i => (C i).verts.toFinset)),
        anchors ⊆ U ∧
        (∀ i ∈ anchors, f i ∈ V_np) ∧
        9 * pc.paths.length ≤ 2 * ((U \ anchors).biUnion fun i => (C i).verts.toFinset).card
  | bound, U, p, hMeas, hEdge, hInv => by
    classical
    by_cases hUne : U.Nonempty
    · cases bound with
      | zero =>
        have hpos : 0 < U.card := Finset.Nonempty.card_pos hUne
        have : m + 1 ≤ U.card * (m + 1) := Nat.le_mul_of_pos_left (m + 1) hpos
        omega
      | succ b' =>
        let Leaves := U.filter fun y => ∀ u ∈ U, p u ≠ some y
        -- Helper: whenever `U' ⊂ U`, `U'.card * (m + 1) + (activeNodes U' p).card ≤ b'`
        have hMeasStrict : ∀ U' : Finset (Fin m), U' ⊂ U →
            U'.card * (m + 1) + (activeNodes U' p).card ≤ b' := by
          intro U' hss
          have hcard_lt : U'.card < U.card := Finset.card_lt_card hss
          have hact_le : (activeNodes U' p).card ≤ m := by
            calc
              (activeNodes U' p).card ≤ (Finset.univ : Finset (Fin m)).card :=
                Finset.card_le_card (Finset.subset_univ _)
              _ = m := Fintype.card_fin m
          have h1 : (U'.card + 1) * (m + 1) ≤ U.card * (m + 1) :=
            Nat.mul_le_mul_right (m + 1) hcard_lt
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        -- Case 1: There is a leaf with no outgoing edge in `U`.
        by_cases hCase1 : ∃ y ∈ Leaves, ¬∃ w ∈ U, p y = some w
        · rcases hCase1 with ⟨y, hyL, hyOut⟩
          rcases mem_filter.mp hyL with ⟨hyU, hyIn⟩
          have hfy : f y ∈ V_np := by
            rcases hInv y hyU hyOut with hV | ⟨l, _, hply, _⟩
            · exact hV
            · exfalso
              -- wait: `hply : p l = some y` with `l ∈ U`!
              exact absurd hply (hyIn _ ‹l ∈ U›)
          let U' := U.erase y
          have hss : U' ⊂ U := Finset.erase_ssubset hyU
          have hEdge' : ∀ u ∈ U', ∀ w ∈ U', p u = some w → u ≠ w ∧ f u ∈ (C w).verts :=
            fun u hu w hw => hEdge u (erase_subset y U hu) w (erase_subset y U hw)
          have hInv' : ∀ z ∈ U', (¬∃ w ∈ U', p z = some w) →
              f z ∈ V_np ∨ ∃ l ∈ U', p l = some z ∧ ∀ u ∈ U', p u ≠ some l := by
            intro z hzU' hzNo'
            have hzU : z ∈ U := erase_subset y U hzU'
            have hzNo : ¬∃ w ∈ U, p z = some w := by
              rintro ⟨w, hwU, hpzw⟩
              by_cases hwy : w = y
              · subst hwy; exact hyIn z hzU hpzw
              · exact hzNo' ⟨w, mem_erase.mpr ⟨hwy, hwU⟩, hpzw⟩
            rcases hInv z hzU hzNo with hV | ⟨l, hlU, hplz, hlIn⟩
            · exact Or.inl hV
            · right
              have hly : l ≠ y := by
                intro hEq; subst hEq; exact hyOut ⟨z, hzU, hplz⟩
              exact ⟨l, mem_erase.mpr ⟨hly, hlU⟩, hplz,
                fun u hu' => hlIn u (erase_subset y U hu')⟩
          obtain ⟨anc', pc', hanc_sub, hanc_V, hbd'⟩ :=
            decompose_pureCycles_aux C hDisjC V_np f hInj hAdj b' U' p
              (hMeasStrict U' hss) hEdge' hInv'
          have hSdiffEq : U \ insert y anc' = U' \ anc' := by
            ext x; simp [U']; tauto
          have hSetEq :
              ((U' \ anc').biUnion fun i => (C i).verts.toFinset) =
                ((U \ insert y anc').biUnion fun i => (C i).verts.toFinset) := by
            rw [hSdiffEq]
          refine ⟨insert y anc', pc'.castSet hSetEq, ?_, ?_, ?_⟩
          · exact Finset.insert_subset_iff.mpr ⟨hyU, Subset.trans hanc_sub (erase_subset y U)⟩
          · intro i hi
            rcases mem_insert.mp hi with rfl | hi'
            · exact hfy
            · exact hanc_V i hi'
          · change 9 * pc'.paths.length ≤ _
            rwa [← hSetEq]
        -- Case 2: Some `z ∈ U` has at least one leaf child and ALL its children in `U` are leaves.
        · by_cases hCase2 :
            ∃ z ∈ U, (∃ y ∈ Leaves, p y = some z) ∧ (∀ u ∈ U, p u = some z → u ∈ Leaves)
          · rcases hCase2 with ⟨z, hzU, ⟨y₀, hy₀L, hpy₀z⟩, hAllL⟩
            let ch := U.filter fun u => p u = some z
            have hy₀_ch : y₀ ∈ ch := mem_filter.mpr ⟨(mem_filter.mp hy₀L).1, hpy₀z⟩
            have hChNe : ch.Nonempty := ⟨y₀, hy₀_ch⟩
            have hz_not_ch : z ∉ ch := by
              intro hzc
              exact (hEdge z hzU z hzU (mem_filter.mp hzc).2).1 rfl
            let starIdx := insert z ch
            have hStarSub : starIdx ⊆ U :=
              Finset.insert_subset_iff.mpr ⟨hzU, filter_subset _ U⟩
            let U' := U \ starIdx
            have hss : U' ⊂ U := by
              rw [Finset.ssubset_iff_of_subset sdiff_subset]
              exact ⟨z, hzU, by simp [starIdx]⟩
            have hEdge' : ∀ u ∈ U', ∀ w ∈ U', p u = some w → u ≠ w ∧ f u ∈ (C w).verts :=
              fun u hu w hw => hEdge u (sdiff_subset hu) w (sdiff_subset hw)
            have hInv' : ∀ v ∈ U', (¬∃ w ∈ U', p v = some w) →
                f v ∈ V_np ∨ ∃ l ∈ U', p l = some v ∧ ∀ u ∈ U', p u ≠ some l := by
              intro v hvU' hvNo'
              have hvU : v ∈ U := sdiff_subset hvU'
              have hvNo : ¬∃ w ∈ U, p v = some w := by
                rintro ⟨w, hwU, hpvw⟩
                by_cases hw_st : w ∈ starIdx
                · rcases mem_insert.mp hw_st with rfl | hw_ch
                  · have hv_ch : v ∈ ch := mem_filter.mpr ⟨hvU, hpvw⟩
                    exact (mem_sdiff.mp hvU').2 (mem_insert_of_mem hv_ch)
                  · have hwL : w ∈ Leaves := hAllL w hwU (mem_filter.mp hw_ch).2
                    exact (mem_filter.mp hwL).2 v hvU hpvw
                · exact hvNo' ⟨w, mem_sdiff.mpr ⟨hwU, hw_st⟩, hpvw⟩
              rcases hInv v hvU hvNo with hV | ⟨l, hlU, hplv, hlIn⟩
              · exact Or.inl hV
              · right
                have hl_not_st : l ∉ starIdx := by
                  intro hlst
                  rcases mem_insert.mp hlst with rfl | hl_ch
                  · exact hlIn y₀ (mem_filter.mp hy₀L).1 hpy₀z
                  · have hplz : p l = some z := (mem_filter.mp hl_ch).2
                    have hvz : v = z := Option.some.inj (hplv.symm.trans hplz)
                    subst hvz
                    exact (mem_sdiff.mp hvU').2 (mem_insert_self v ch)
                exact ⟨l, mem_sdiff.mpr ⟨hlU, hl_not_st⟩, hplv,
                  fun u hu' => hlIn u (sdiff_subset hu')⟩
            obtain ⟨anc', pc', hanc_sub, hanc_V, hbd'⟩ :=
              decompose_pureCycles_aux C hDisjC V_np f hInj hAdj b' U' p
                (hMeasStrict U' hss) hEdge' hInv'
            have hDisj₀ : ∀ i ∈ ch, Disjoint (C i).verts.toFinset (C z).verts.toFinset := by
              intro i hi
              have hiz : i ≠ z := fun h => hz_not_ch (h ▸ hi)
              exact hDisjC i z hiz
            have hf₀ : ∀ i ∈ ch, f i ∈ (C z).verts :=
              fun i hi => (hEdge i (mem_filter.mp hi).1 z hzU (mem_filter.mp hi).2).2
            obtain ⟨pc_st, hbd_st⟩ :=
              exists_pathCover_pureCycle_star (C z) C ch hChNe hDisjC hDisj₀ f hInj hf₀
                (fun i _ => hAdj i)
            let S_st := (C z).verts.toFinset ∪ ch.biUnion fun i => (C i).verts.toFinset
            let S_rem' := (U' \ anc').biUnion fun i => (C i).verts.toFinset
            have hS_st_eq : S_st = starIdx.biUnion fun i => (C i).verts.toFinset := by
              dsimp [S_st, starIdx]; rw [Finset.biUnion_insert]
            have hDisjS : Disjoint S_st S_rem' := by
              rw [hS_st_eq, Finset.disjoint_biUnion_left]
              intro i hi
              rw [Finset.disjoint_biUnion_right]
              intro j hj
              have hij : i ≠ j := by
                intro hEq; subst hEq
                exact (mem_sdiff.mp (mem_sdiff.mp hj).1).2 hi
              exact hDisjC i j hij
            let pcComb := pc_st.disjointUnion hDisjS pc'
            have hIdxEq : starIdx ∪ (U' \ anc') = U \ anc' := by
              ext i
              simp only [mem_union, mem_sdiff, U']
              constructor
              · rintro (hi_st | ⟨⟨hiU, _⟩, hiNotA⟩)
                · exact ⟨hStarSub hi_st, fun hiA => (mem_sdiff.mp (hanc_sub hiA)).2 hi_st⟩
                · exact ⟨hiU, hiNotA⟩
              · rintro ⟨hiU, hiNotA⟩
                by_cases hi_st : i ∈ starIdx
                · exact Or.inl hi_st
                · exact Or.inr ⟨⟨hiU, hi_st⟩, hiNotA⟩
            have hSetEq : S_st ∪ S_rem' = (U \ anc').biUnion fun i => (C i).verts.toFinset := by
              dsimp [S_rem']
              rw [hS_st_eq, ← Finset.union_biUnion, hIdxEq]
            refine ⟨anc', pcComb.castSet hSetEq, Subset.trans hanc_sub sdiff_subset, hanc_V, ?_⟩
            have hlen : (pcComb.castSet hSetEq).paths.length =
                pc_st.paths.length + pc'.paths.length := by
              simp [pcComb, PathCover.castSet, PathCover.disjointUnion]
            rw [hlen, ← hSetEq, Finset.card_union_of_disjoint hDisjS]
            change 9 * pc_st.paths.length ≤ 2 * S_st.card at hbd_st
            change 9 * pc'.paths.length ≤ 2 * S_rem'.card at hbd'
            omega
          -- Case 3: `Leaves.Nonempty` (neither Case 1 nor Case 2): cut one cycle edge!
          · by_cases hLne : Leaves.Nonempty
            · rcases hLne with ⟨y₀, hy₀L⟩
              have hy₀HasOut : ∃ z₀ ∈ U, p y₀ = some z₀ := by
                by_contra hno
                exact hCase1 ⟨y₀, hy₀L, hno⟩
              rcases hy₀HasOut with ⟨z₀, hz₀U, hpy₀z₀⟩
              let NL := U \ Leaves
              have hy₀U : y₀ ∈ U := (mem_filter.mp hy₀L).1
              have hz₀NotL : z₀ ∉ Leaves := by
                intro hzL
                exact (mem_filter.mp hzL).2 y₀ hy₀U hpy₀z₀
              have hz₀NL : z₀ ∈ NL := mem_sdiff.mpr ⟨hz₀U, hz₀NotL⟩
              have hy₀_ne_z₀ : y₀ ≠ z₀ := fun h => hz₀NotL (h ▸ hy₀L)
              have hNLSurj : ∀ u ∈ NL, ∃ v ∈ NL, p v = some u := by
                intro u huNL
                rcases mem_sdiff.mp huNL with ⟨huU, huNotL⟩
                have hex_c : ∃ c₀ ∈ U, p c₀ = some u := by
                  by_contra hno
                  apply huNotL
                  refine mem_filter.mpr ⟨huU, fun c₀ hc₀ hpc => hno ⟨c₀, hc₀, hpc⟩⟩
                rcases hex_c with ⟨c₀, hc₀U, hpc₀⟩
                by_cases hc₀L : c₀ ∈ Leaves
                · have hNotAll : ¬(∀ v ∈ U, p v = some u → v ∈ Leaves) := fun hall =>
                    hCase2 ⟨u, huU, ⟨c₀, hc₀L, hpc₀⟩, hall⟩
                  simp only [not_forall] at hNotAll
                  rcases hNotAll with ⟨c₁, hc₁U, hpc₁, hc₁NotL⟩
                  exact ⟨c₁, mem_sdiff.mpr ⟨hc₁U, hc₁NotL⟩, hpc₁⟩
                · exact ⟨c₀, mem_sdiff.mpr ⟨hc₀U, hc₀L⟩, hpc₀⟩
              let NL_act := NL.filter fun v => ∃ w ∈ NL, p v = some w
              have hCardLe : NL.card ≤ NL_act.card := by
                let preNL : Fin m → Fin m := fun u =>
                  if h : u ∈ NL then Classical.choose (hNLSurj u h) else u
                refine Finset.card_le_card_of_injOn preNL ?_ ?_
                · intro u hu
                  have hu' : u ∈ NL := Finset.mem_coe.mp hu
                  have hv := Classical.choose_spec (hNLSurj u hu')
                  have hpre_eq : preNL u = Classical.choose (hNLSurj u hu') := by
                    simp [preNL, hu']
                  rw [hpre_eq]
                  exact mem_filter.mpr ⟨hv.1, u, hu', hv.2⟩
                · intro u₁ hu₁ u₂ hu₂ hEq
                  have hu₁' : u₁ ∈ NL := Finset.mem_coe.mp hu₁
                  have hu₂' : u₂ ∈ NL := Finset.mem_coe.mp hu₂
                  have hv₁ := (Classical.choose_spec (hNLSurj u₁ hu₁')).2
                  have hv₂ := (Classical.choose_spec (hNLSurj u₂ hu₂')).2
                  have hp₁ : preNL u₁ = Classical.choose (hNLSurj u₁ hu₁') := by
                    simp [preNL, hu₁']
                  have hp₂ : preNL u₂ = Classical.choose (hNLSurj u₂ hu₂') := by
                    simp [preNL, hu₂']
                  rw [← hp₁, hEq, hp₂, hv₂] at hv₁
                  exact Option.some.inj hv₁.symm
              have hNLEq : NL_act = NL :=
                Finset.eq_of_subset_of_card_le (filter_subset _ NL) hCardLe
              have hz₀Act : z₀ ∈ activeNodes U p := by
                have hz₀_in : z₀ ∈ NL_act := hNLEq ▸ hz₀NL
                rcases (mem_filter.mp hz₀_in).2 with ⟨w₀, hw₀NL, hpz₀w₀⟩
                exact mem_filter.mpr ⟨hz₀U, w₀, sdiff_subset hw₀NL, hpz₀w₀⟩
              let p' : Fin m → Option (Fin m) := fun u => if u = z₀ then none else p u
              have hActSub : activeNodes U p' ⊆ (activeNodes U p).erase z₀ := by
                intro u hu
                rcases mem_filter.mp hu with ⟨huU, w, hwU, hpuw⟩
                by_cases huz : u = z₀
                · subst huz; simp [p'] at hpuw
                · simp only [p', huz, ↓reduceIte] at hpuw
                  exact mem_erase.mpr ⟨huz, mem_filter.mpr ⟨huU, w, hwU, hpuw⟩⟩
              have hActLt : (activeNodes U p').card < (activeNodes U p).card :=
                lt_of_le_of_lt (Finset.card_le_card hActSub) (Finset.card_erase_lt_of_mem hz₀Act)
              have hMeas' : U.card * (m + 1) + (activeNodes U p').card ≤ b' := by omega
              have hEdge' : ∀ u ∈ U, ∀ w ∈ U, p' u = some w → u ≠ w ∧ f u ∈ (C w).verts := by
                intro u hu w hw hpuw
                by_cases huz : u = z₀
                · subst huz; simp [p'] at hpuw
                · simp only [p', huz, ↓reduceIte] at hpuw
                  exact hEdge u hu w hw hpuw
              have hInv' : ∀ z ∈ U, (¬∃ w ∈ U, p' z = some w) →
                  f z ∈ V_np ∨ ∃ y ∈ U, p' y = some z ∧ ∀ u ∈ U, p' u ≠ some y := by
                intro z hzU hzNo'
                by_cases hzz₀ : z = z₀
                · subst hzz₀
                  right
                  refine ⟨y₀, hy₀U, ?_, ?_⟩
                  · simp [p', hy₀_ne_z₀, hpy₀z₀]
                  · intro u huU
                    by_cases huz : u = z
                    · simp [p', huz]
                    · simp only [p', huz, ↓reduceIte]
                      exact (mem_filter.mp hy₀L).2 u huU
                · have hzNo : ¬∃ w ∈ U, p z = some w := by
                    rintro ⟨w, hwU, hpzw⟩
                    exact hzNo' ⟨w, hwU, by simp [p', hzz₀, hpzw]⟩
                  rcases hInv z hzU hzNo with hV | ⟨l, hlU, hplz, hlIn⟩
                  · exact Or.inl hV
                  · right
                    have hl_ne_z₀ : l ≠ z₀ := by
                      intro hEq; subst hEq
                      exact hlIn y₀ hy₀U hpy₀z₀
                    refine ⟨l, hlU, by simp [p', hl_ne_z₀, hplz], ?_⟩
                    intro u huU
                    by_cases huz : u = z₀
                    · simp [p', huz]
                    · simp only [p', huz, ↓reduceIte]
                      exact hlIn u huU
              exact decompose_pureCycles_aux C hDisjC V_np f hInj hAdj b' U p' hMeas' hEdge' hInv'
            -- Case 4: `Leaves = ∅`! Extract a bare directed cycle `Z` and peel it!
            · have hNoLeaves : ∀ y ∈ U, ∃ u ∈ U, p u = some y := by
                intro y hyU
                by_contra hno
                apply hLne
                exact ⟨y, mem_filter.mpr ⟨hyU, fun u huU hpu => hno ⟨u, huU, hpu⟩⟩⟩
              obtain ⟨Z, hZ_ge2, hZ_nd, hZ_sub, hZ_chain, hZ_closed⟩ :=
                extractCycleOfNoLeaves C f U hUne p hEdge hNoLeaves
              obtain ⟨pc_Z, hbd_Z⟩ :=
                coverDirectedPureChain C hDisjC f hInj hAdj Z hZ_ge2 hZ_nd hZ_chain
              let U' := U \ Z.toFinset
              have hZ_ne : Z ≠ [] := by intro h; simp [h] at hZ_ge2
              have hss : U' ⊂ U := by
                rw [Finset.ssubset_iff_of_subset sdiff_subset]
                rcases List.exists_mem_of_ne_nil Z hZ_ne with ⟨z₀, hz₀⟩
                exact ⟨z₀, hZ_sub (List.mem_toFinset.mpr hz₀), by simp [hz₀]⟩
              have hEdge' : ∀ u ∈ U', ∀ w ∈ U', p u = some w → u ≠ w ∧ f u ∈ (C w).verts :=
                fun u hu w hw => hEdge u (sdiff_subset hu) w (sdiff_subset hw)
              have hInv' : ∀ z ∈ U', (¬∃ w ∈ U', p z = some w) →
                  f z ∈ V_np ∨ ∃ l ∈ U', p l = some z ∧ ∀ u ∈ U', p u ≠ some l := by
                intro z hzU' hzNo'
                have hzU : z ∈ U := sdiff_subset hzU'
                have hzNo : ¬∃ w ∈ U, p z = some w := by
                  rintro ⟨w, hwU, hpzw⟩
                  by_cases hwZ : w ∈ Z.toFinset
                  · exact hZ_closed z hzU' w hwZ hpzw
                  · exact hzNo' ⟨w, mem_sdiff.mpr ⟨hwU, hwZ⟩, hpzw⟩
                rcases hInv z hzU hzNo with hV | ⟨l, hlU, _, hlIn⟩
                · exact Or.inl hV
                · exfalso
                  rcases hNoLeaves l hlU with ⟨u, huU, hpul⟩
                  exact hlIn u huU hpul
              obtain ⟨anc', pc', hanc_sub, hanc_V, hbd'⟩ :=
                decompose_pureCycles_aux C hDisjC V_np f hInj hAdj b' U' p
                  (hMeasStrict U' hss) hEdge' hInv'
              let S_Z := Z.toFinset.biUnion fun i => (C i).verts.toFinset
              let S_rem' := (U' \ anc').biUnion fun i => (C i).verts.toFinset
              have hDisjS : Disjoint S_Z S_rem' := by
                rw [Finset.disjoint_biUnion_left]
                intro i hi
                rw [Finset.disjoint_biUnion_right]
                intro j hj
                have hij : i ≠ j := by
                  intro hEq; subst hEq
                  exact (mem_sdiff.mp (mem_sdiff.mp hj).1).2 hi
                exact hDisjC i j hij
              let pcComb := pc_Z.disjointUnion hDisjS pc'
              have hIdxEq : Z.toFinset ∪ (U' \ anc') = U \ anc' := by
                ext i
                simp only [mem_union, mem_sdiff, U']
                constructor
                · rintro (hiZ | ⟨⟨hiU, _⟩, hiNotA⟩)
                  · exact ⟨hZ_sub hiZ, fun hiA => (mem_sdiff.mp (hanc_sub hiA)).2 hiZ⟩
                  · exact ⟨hiU, hiNotA⟩
                · rintro ⟨hiU, hiNotA⟩
                  by_cases hiZ : i ∈ Z.toFinset
                  · exact Or.inl hiZ
                  · exact Or.inr ⟨⟨hiU, hiZ⟩, hiNotA⟩
              have hSetEq : S_Z ∪ S_rem' = (U \ anc').biUnion fun i => (C i).verts.toFinset := by
                dsimp [S_Z, S_rem']
                rw [← Finset.union_biUnion, hIdxEq]
              refine ⟨anc', pcComb.castSet hSetEq, Subset.trans hanc_sub sdiff_subset, hanc_V, ?_⟩
              have hlen : (pcComb.castSet hSetEq).paths.length =
                  pc_Z.paths.length + pc'.paths.length := by
                simp [pcComb, PathCover.castSet, PathCover.disjointUnion]
              rw [hlen, ← hSetEq, Finset.card_union_of_disjoint hDisjS]
              change 9 * pc_Z.paths.length ≤ 2 * S_Z.card at hbd_Z
              change 9 * pc'.paths.length ≤ 2 * S_rem'.card at hbd'
              omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hUne
      subst hUne
      refine ⟨∅, (PathCover.empty c).castSet (by simp), Subset.refl ∅, by simp, ?_⟩
      simp [PathCover.castSet, PathCover.empty]

/-- **Pure-Cycle Functional-Graph `11/9` Decomposition Theorem**:
Given pairwise-disjoint pure cost-`1` cycles `C : Fin m → PureCycle c` and `V_np : Finset (Fin N)`
covering `Fin N`, together with an injective matching `f : Fin m → Fin N` (`∀ i, f i ∈ hallNbr c C i`),
`Fin m` splits into `anchors` (matched directly into `V_np`) and a cost-`1` `PathCover` of all
remaining pure cycles satisfying `9 * pc.paths.length ≤ 2 * |S_rem|`. -/
theorem decompose_pureCycles_eleven_ninths {N m : ℕ} {c : Sym2 (Fin N) → ℝ}
    (C : Fin m → PureCycle c)
    (hDisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i).verts.toFinset (C j).verts.toFinset)
    (V_np : Finset (Fin N))
    (hCoverAll :
      ∀ v : Fin N, v ∈ V_np ∨ ∃ j : Fin m, v ∈ (C j).verts)
    (f : Fin m → Fin N) (hInj : Function.Injective f)
    (hfNbr : ∀ i : Fin m, f i ∈ hallNbr c C i) :
    ∃ (anchors : Finset (Fin m))
      (pc : PathCover c (((Finset.univ : Finset (Fin m)) \ anchors).biUnion
        fun i => (C i).verts.toFinset)),
      (∀ i ∈ anchors, f i ∈ V_np) ∧
      9 * pc.paths.length ≤
        2 * (((Finset.univ : Finset (Fin m)) \ anchors).biUnion
          fun i => (C i).verts.toFinset).card := by
  classical
  let initP : Fin m → Option (Fin m) := fun i =>
    if h : ∃ j : Fin m, f i ∈ (C j).verts then some (Classical.choose h) else none
  have hAdj : ∀ i : Fin m, ∃ w ∈ (C i).verts, c s(w, f i) = 1 :=
    fun i => (mem_hallNbr_iff.mp (hfNbr i)).2
  have hEdge : ∀ u ∈ (Finset.univ : Finset (Fin m)), ∀ w ∈ (Finset.univ : Finset (Fin m)),
      initP u = some w → u ≠ w ∧ f u ∈ (C w).verts := by
    intro u _ w _ hpuw
    dsimp [initP] at hpuw
    by_cases h : ∃ j : Fin m, f u ∈ (C j).verts
    · simp only [h, ↓reduceDIte, Option.some.injEq] at hpuw
      have hfw : f u ∈ (C w).verts := hpuw ▸ Classical.choose_spec h
      have hu_not : f u ∉ (C u).verts := (mem_hallNbr_iff.mp (hfNbr u)).1
      exact ⟨fun hEq => hu_not (hEq ▸ hfw), hfw⟩
    · simp [h] at hpuw
  have hInv : ∀ z ∈ (Finset.univ : Finset (Fin m)),
      (¬∃ w ∈ (Finset.univ : Finset (Fin m)), initP z = some w) →
      f z ∈ V_np ∨ ∃ y ∈ (Finset.univ : Finset (Fin m)),
        initP y = some z ∧ ∀ u ∈ (Finset.univ : Finset (Fin m)), initP u ≠ some y := by
    intro z _ hzNo
    left
    rcases hCoverAll (f z) with hV | ⟨j, hfzj⟩
    · exact hV
    · exfalso
      have hex : ∃ k : Fin m, f z ∈ (C k).verts := ⟨j, hfzj⟩
      exact hzNo ⟨Classical.choose hex, mem_univ _, by simp [initP, hex]⟩
  obtain ⟨anchors, pc, _, hanc_V, hbd⟩ :=
    decompose_pureCycles_aux C hDisjC V_np f hInj hAdj
      ((Finset.univ : Finset (Fin m)).card * (m + 1) + (activeNodes Finset.univ initP).card)
      Finset.univ initP le_rfl hEdge hInv
  exact ⟨anchors, pc, hanc_V, hbd⟩

end TruthMines.Results.MetricTSPOneTwoGap
