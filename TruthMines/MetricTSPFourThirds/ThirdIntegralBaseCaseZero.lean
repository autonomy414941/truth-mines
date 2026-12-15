import TruthMines.MetricTSPFourThirds.ThirdIntegralEnumerationBounds

/-!
# Third-Integral Base Case `k = 0` (`|supp(x)| = n`): Single Hamiltonian Tour

Proves directly on `subtourLP n` (`3 ≤ n`) that every third-integral `x ∈ subtourLP n` with minimal
support `(supportEdges n x).card = n` (`k = 0`) is the `{0, 1}`-incidence vector of a single
Hamiltonian cycle `w` in `(⊤ : SimpleGraph (Fin n))` satisfying
`tourCost c w = lpCost c x` and `tourCost c w ≤ (4 / 3) * lpCost c x` for every metric `IsMetric c`.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPFourThirds

open Finset SimpleGraph

/-- Neighbors of `v` in `weightThreeGraph x`. -/
noncomputable def w3Nbrs {n : ℕ} (x : Sym2 (Fin n) → ℝ) (v : Fin n) : Finset (Fin n) :=
  open Classical in
  Finset.univ.filter fun u => (weightThreeGraph x).Adj v u

private lemma mem_w3Nbrs_iff {n : ℕ} (x : Sym2 (Fin n) → ℝ) (v u : Fin n) :
    u ∈ w3Nbrs x v ↔ v ≠ u ∧ thirdWeight x s(v, u) = 3 := by
  classical
  rw [w3Nbrs, Finset.mem_filter]
  simp [weightThreeGraph]

private lemma card_w3Nbrs_eq_incWeightCard {n : ℕ} (x : Sym2 (Fin n) → ℝ) (v : Fin n) :
    (w3Nbrs x v).card = incWeightCard x v 3 := by
  classical
  change (w3Nbrs x v).card = ((cutEdges ({v} : Finset (Fin n))).filter fun e => thirdWeight x e = 3).card
  refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
  · intro u hu
    rw [mem_w3Nbrs_iff] at hu
    exact mem_filter.mpr ⟨(mem_cutEdges_singleton_iff v hu.1).mpr (Or.inl rfl), hu.2⟩
  · intro u₁ _ u₂ hu₂ heq
    rw [mem_w3Nbrs_iff] at hu₂
    rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 hu₂.1
  · intro e he
    simp only [mem_filter] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := mem_edgeFinset_iff.mp (cutEdges_subset_edgeFinset _ he.1)
      rcases (mem_cutEdges_singleton_iff v hab).mp he.1 with rfl | rfl
      · exact ⟨b, (mem_w3Nbrs_iff x v b).mpr ⟨hab, he.2⟩, rfl⟩
      · exact ⟨a, (mem_w3Nbrs_iff x v a).mpr ⟨hab.symm, by rw [Sym2.eq_swap]; exact he.2⟩,
          Sym2.eq_swap⟩

private lemma w3Nbrs_eq_pair_of_two_mem {n : ℕ} {x : Sym2 (Fin n) → ℝ} {v a b : Fin n}
    (hCard : (w3Nbrs x v).card = 2) (hab : a ≠ b)
    (ha : a ∈ w3Nbrs x v) (hb : b ∈ w3Nbrs x v) :
    w3Nbrs x v = {a, b} := by
  have hSub : ({a, b} : Finset (Fin n)) ⊆ w3Nbrs x v := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  exact (Finset.eq_of_subset_of_card_le hSub (by rw [hCard, Finset.card_pair hab])).symm

private lemma exists_w3Nbr_ne {n : ℕ} {x : Sym2 (Fin n) → ℝ} {v : Fin n}
    (hCard : (w3Nbrs x v).card = 2) (a : Fin n) :
    ∃ b ∈ w3Nbrs x v, b ≠ a := by
  classical
  have hPos : 0 < ((w3Nbrs x v).erase a).card := by
    by_cases ha : a ∈ w3Nbrs x v
    · rw [Finset.card_erase_of_mem ha, hCard]; omega
    · rw [Finset.erase_eq_of_notMem ha, hCard]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hPos
  exact ⟨b, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1⟩

/-- **Base Case `k = 0` (`|supp(x)| = n`)**:
Every third-integral `x ∈ subtourLP n` (`3 ≤ n`) with `(supportEdges n x).card = n` is realized by
a Hamiltonian cycle `w` in `(⊤ : SimpleGraph (Fin n))` satisfying `tourCost c w = lpCost c x` and
`tourCost c w ≤ (4 / 3) * lpCost c x` for every metric `IsMetric c`. -/
theorem exists_hamiltonianCycle_four_thirds_of_supportCard_eq {n : ℕ} (hn : 3 ≤ n)
    {x : Sym2 (Fin n) → ℝ} (hx : x ∈ subtourLP n) (h3 : IsThirdIntegral n x)
    (hSupp : (supportEdges n x).card = n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧
      ∀ c : Sym2 (Fin n) → ℝ, IsMetric c →
        tourCost c w = lpCost c x ∧ tourCost c w ≤ ((4 : ℝ) / 3) * lpCost c x := by
  classical
  have hCounts := (card_le_supportCard_of_isThirdIntegral hx h3).2.mp hSupp
  rcases hCounts with ⟨hE1_zero, hE2_zero, hE3_n⟩
  have hNo12 : ∀ e ∈ edgeFinset n, thirdWeight x e ≠ 1 ∧ thirdWeight x e ≠ 2 := by
    intro e he
    constructor <;> intro hw
    · have hm : e ∈ weightEdges n x 1 := mem_filter.mpr ⟨he, hw⟩
      have hp : 1 ≤ (weightEdges n x 1).card := Finset.card_pos.mpr ⟨e, hm⟩
      omega
    · have hm : e ∈ weightEdges n x 2 := mem_filter.mpr ⟨he, hw⟩
      have hp : 1 ≤ (weightEdges n x 2).card := Finset.card_pos.mpr ⟨e, hm⟩
      omega
  have hDeg2 : ∀ v : Fin n, (w3Nbrs x v).card = 2 := by
    intro v
    rw [card_w3Nbrs_eq_incWeightCard]
    have hd1 : incWeightCard x v 1 = 0 := by
      by_contra hne
      obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      simp only [mem_filter] at he
      exact (hNo12 e (cutEdges_subset_edgeFinset _ he.1)).1 he.2
    have hd2 : incWeightCard x v 2 = 0 := by
      by_contra hne
      obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      simp only [mem_filter] at he
      exact (hNo12 e (cutEdges_subset_edgeFinset _ he.1)).2 he.2
    have hp := (thirdIntegral_vertex_profile hx h3 v).1
    omega
  let G₃ := weightThreeGraph x
  have hMemNbr : ∀ u v : Fin n, v ∈ w3Nbrs x u ↔ G₃.Adj u v :=
    fun u v => mem_w3Nbrs_iff x u v
  have hChain : ∀ k : ℕ, 2 ≤ k → k ≤ n →
      ∃ L : List (Fin n), L.Nodup ∧ L.length = k ∧
        ∀ (i : ℕ) (hi : i + 1 < L.length), G₃.Adj (L[i]'(by omega)) (L[i + 1]'hi) := by
    intro k hk2 hkn
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm2 : m = 1
      · subst hm2
        let v₀ : Fin n := ⟨0, by omega⟩
        obtain ⟨v₁, hv₁, hv₁_ne⟩ := exists_w3Nbr_ne (hDeg2 v₀) v₀
        have hadj : G₃.Adj v₀ v₁ := (hMemNbr v₀ v₁).mp hv₁
        refine ⟨[v₀, v₁], ?_, rfl, ?_⟩
        · simp [hv₁_ne.symm]
        · intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; simpa using hadj
      · have hm_ge2 : 2 ≤ m := by omega
        obtain ⟨L, hNodup, hLen, hAdj⟩ := ih hm_ge2 (by omega)
        let last := L[m - 1]'(by omega)
        let prev := L[m - 2]'(by omega)
        obtain ⟨u, hu_nbr, hu_ne_prev⟩ := exists_w3Nbr_ne (hDeg2 last) prev
        have hadj_last : G₃.Adj last u := (hMemNbr last u).mp hu_nbr
        have hu_not_mem : u ∉ L := by
          intro hu_mem
          obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hu_mem
          have hj_ne_last : j ≠ m - 1 := by
            intro hjeq
            have heq_v : L[j]'hj_lt = last := by dsimp [last]; congr 1
            rw [hj_eq] at heq_v
            exact hadj_last.1 heq_v.symm
          have hj_ne_prev : j ≠ m - 2 := by
            intro hjeq
            have heq_v : L[j]'hj_lt = prev := by dsimp [prev]; congr 1
            rw [hj_eq] at heq_v
            exact hu_ne_prev heq_v
          by_cases hj0 : j = 0
          · have hm_ge3 : 3 ≤ m := by omega
            have hu_eq0 : u = L[0]'(by omega) := by rw [← hj_eq]; congr 1
            let S : Finset (Fin n) := L.toFinset
            have hS_ne : S.Nonempty := ⟨L[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
            have hS_card : S.card = m := by rw [List.toFinset_card_of_nodup hNodup, hLen]
            have hS_proper : S ≠ Finset.univ := by
              intro hU
              have hc : S.card = n := by rw [hU, Finset.card_univ, Fintype.card_fin]
              omega
            have hNbrsInS : ∀ v ∈ S, w3Nbrs x v ⊆ S := by
              intro v hv
              obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
              by_cases h0 : idx = 0
              · have h1_mem : L[1]'(by omega) ∈ w3Nbrs x (L[idx]'hidx_lt) := by
                  rw [hMemNbr]
                  have ha := hAdj 0 (by omega)
                  convert ha using 2
                have hr_mem : last ∈ w3Nbrs x (L[idx]'hidx_lt) := by
                  rw [hMemNbr]
                  have ha : G₃.Adj (L[0]'(by omega)) last := by
                    rw [← hu_eq0]; exact hadj_last.symm
                  convert ha using 2
                have hne1r : L[1]'(by omega) ≠ last := by
                  dsimp [last]
                  intro heq
                  have := (List.Nodup.getElem_inj_iff hNodup).mp heq
                  omega
                rw [w3Nbrs_eq_pair_of_two_mem (hDeg2 _) hne1r h1_mem hr_mem]
                intro z hz
                simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
              · by_cases hlast_i : idx = m - 1
                · have hp_mem : prev ∈ w3Nbrs x (L[idx]'hidx_lt) := by
                    rw [hMemNbr]
                    have ha := (hAdj (m - 2) (by omega)).symm
                    have h1 : m - 2 + 1 = idx := by omega
                    convert ha using 2; simp [h1]
                  have h0_mem : L[0]'(by omega) ∈ w3Nbrs x (L[idx]'hidx_lt) := by
                    rw [hMemNbr, ← hu_eq0]
                    have hidx_eq : L[idx]'hidx_lt = last := by dsimp [last]; congr 1
                    rw [hidx_eq]; exact hadj_last
                  have hnep0 : prev ≠ L[0]'(by omega) := by
                    dsimp [prev]
                    intro heq
                    have := (List.Nodup.getElem_inj_iff hNodup).mp heq
                    omega
                  rw [w3Nbrs_eq_pair_of_two_mem (hDeg2 _) hnep0 hp_mem h0_mem]
                  intro z hz
                  simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
                · have hl_mem : L[idx - 1]'(by omega) ∈ w3Nbrs x (L[idx]'hidx_lt) := by
                    rw [hMemNbr]
                    have ha := (hAdj (idx - 1) (by omega)).symm
                    convert ha using 2; omega
                  have hr_mem : L[idx + 1]'(by omega) ∈ w3Nbrs x (L[idx]'hidx_lt) := by
                    rw [hMemNbr]
                    exact hAdj idx (by omega)
                  have hnelr : L[idx - 1]'(by omega) ≠ L[idx + 1]'(by omega) := by
                    intro heq
                    have := (List.Nodup.getElem_inj_iff hNodup).mp heq
                    omega
                  rw [w3Nbrs_eq_pair_of_two_mem (hDeg2 _) hnelr hl_mem hr_mem]
                  intro z hz
                  simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
            have hCutZero : (∑ e ∈ cutEdges S, thirdWeight x e) = 0 := by
              refine Finset.sum_eq_zero fun e he => ?_
              have he0 := cutEdges_subset_edgeFinset S he
              have hn12 := hNo12 e he0
              have hle3 := thirdWeight_le_three x e
              have hnot3 : thirdWeight x e ≠ 3 := by
                intro hw3
                induction e using Sym2.ind with
                | _ a b =>
                  have hab : a ≠ b := mem_edgeFinset_iff.mp he0
                  rw [mem_cutEdges_iff] at he
                  rcases he with ⟨haS, hbS⟩ | ⟨hbS, haS⟩
                  · have hb_nbr : b ∈ w3Nbrs x a := (hMemNbr a b).mpr ⟨hab, hw3⟩
                    exact hbS (hNbrsInS a haS hb_nbr)
                  · have ha_nbr : a ∈ w3Nbrs x b :=
                      (hMemNbr b a).mpr ⟨hab.symm, by rw [Sym2.eq_swap]; exact hw3⟩
                    exact haS (hNbrsInS b hbS ha_nbr)
              omega
            have hGe6 := six_le_thirdWeight_cut hx h3 hS_ne hS_proper
            omega
          · have hl_mem : L[j - 1]'(by omega) ∈ w3Nbrs x (L[j]'hj_lt) := by
              rw [hMemNbr]
              have ha := (hAdj (j - 1) (by omega)).symm
              convert ha using 2; omega
            have hr_mem : L[j + 1]'(by omega) ∈ w3Nbrs x (L[j]'hj_lt) := by
              rw [hMemNbr]; exact hAdj j (by omega)
            have hnelr : L[j - 1]'(by omega) ≠ L[j + 1]'(by omega) := by
              intro heq; have := (List.Nodup.getElem_inj_iff hNodup).mp heq; omega
            have hPair := w3Nbrs_eq_pair_of_two_mem (hDeg2 _) hnelr hl_mem hr_mem
            have hLastMem : last ∈ w3Nbrs x (L[j]'hj_lt) := by
              rw [hMemNbr, hj_eq]; exact hadj_last.symm
            rw [hPair, mem_insert, mem_singleton] at hLastMem
            rcases hLastMem with hEq1 | hEq2
            · have := (List.Nodup.getElem_inj_iff hNodup).mp hEq1; omega
            · have := (List.Nodup.getElem_inj_iff hNodup).mp hEq2; omega
        refine ⟨L ++ [u], ?_, by simp [hLen], ?_⟩
        · rw [List.nodup_append]
          refine ⟨hNodup, List.nodup_singleton u, ?_⟩
          intro a ha b hb hab
          rw [List.mem_singleton] at hb
          subst hb hab
          exact hu_not_mem ha
        · intro i hi
          have hi_le : i < m := by simp [hLen] at hi; omega
          by_cases hilt : i + 1 < m
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            exact hAdj i (by omega)
          · have hieq : i = m - 1 := by omega
            have hLeft : (L ++ [u])[i]'(by omega) = last := by
              rw [List.getElem_append_left (by omega)]
              dsimp [last]; congr 1
            have hRight : (L ++ [u])[i + 1]'hi = u := by
              rw [List.getElem_append_right (by omega)]
              have hidx : i + 1 - L.length = 0 := by omega
              simp [hidx]
            rw [hLeft, hRight]
            exact hadj_last
  obtain ⟨L, hNodup, hLen, hAdj⟩ := hChain n (by omega) le_rfl
  let last := L[n - 1]'(by omega)
  let prev := L[n - 2]'(by omega)
  obtain ⟨u, hu_nbr, hu_ne_prev⟩ := exists_w3Nbr_ne (hDeg2 last) prev
  have hadj_last : G₃.Adj last u := (hMemNbr last u).mp hu_nbr
  have hu_mem : u ∈ L := by
    have hUniv : L.toFinset = Finset.univ :=
      Finset.eq_univ_of_card L.toFinset
        (by rw [List.toFinset_card_of_nodup hNodup, hLen, Fintype.card_fin])
    exact List.mem_toFinset.mp (by rw [hUniv]; exact mem_univ u)
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hu_mem
  have hj_eq_zero : j = 0 := by
    by_contra hj_ne0
    have hj_ne_last : j ≠ n - 1 := by
      intro hjeq
      have heq_v : L[j]'hj_lt = last := by dsimp [last]; congr 1
      rw [hj_eq] at heq_v; exact hadj_last.1 heq_v.symm
    have hj_ne_prev : j ≠ n - 2 := by
      intro hjeq
      have heq_v : L[j]'hj_lt = prev := by dsimp [prev]; congr 1
      rw [hj_eq] at heq_v; exact hu_ne_prev heq_v
    have hl_mem : L[j - 1]'(by omega) ∈ w3Nbrs x (L[j]'hj_lt) := by
      rw [hMemNbr]
      have ha := (hAdj (j - 1) (by omega)).symm
      convert ha using 2; omega
    have hr_mem : L[j + 1]'(by omega) ∈ w3Nbrs x (L[j]'hj_lt) := by
      rw [hMemNbr]; exact hAdj j (by omega)
    have hnelr : L[j - 1]'(by omega) ≠ L[j + 1]'(by omega) := by
      intro heq; have := (List.Nodup.getElem_inj_iff hNodup).mp heq; omega
    have hPair := w3Nbrs_eq_pair_of_two_mem (hDeg2 _) hnelr hl_mem hr_mem
    have hLastMem : last ∈ w3Nbrs x (L[j]'hj_lt) := by
      rw [hMemNbr, hj_eq]; exact hadj_last.symm
    rw [hPair, mem_insert, mem_singleton] at hLastMem
    rcases hLastMem with hEq1 | hEq2
    · have := (List.Nodup.getElem_inj_iff hNodup).mp hEq1; omega
    · have := (List.Nodup.getElem_inj_iff hNodup).mp hEq2; omega
  have hadj_close : G₃.Adj last (L[0]'(by omega)) := by
    have hu0 : u = L[0]'(by omega) := by
      rw [← hj_eq]; subst hj_eq_zero; rfl
    rwa [← hu0]
  let f : Fin n → Fin n := fun k => L[k.1]'(by rw [hLen]; exact k.2)
  have hf_inj : Function.Injective f := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hab)
  let σ : Fin n ≃ Fin n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ : ∀ k : Fin n, σ k = f k := fun k => Equiv.ofBijective_apply _ _ k
  let w := tourOfEquiv hn σ
  refine ⟨vertAt hn σ 0, w, isHamiltonianCycle_tourOfEquiv hn σ, fun c hc => ?_⟩
  have hw_edges_in_E3 : ∀ e ∈ w.edges, e ∈ weightEdges n x 3 := by
    intro e he
    rw [tourOfEquiv_edges, List.mem_map] at he
    rcases he with ⟨k, _, rfl⟩
    by_cases hk : k.1 + 1 < n
    · rw [cycNext_of_lt hn k hk, hσ, hσ]
      have ha := hAdj k.1 (by omega)
      exact mem_filter.mpr ⟨mem_edgeFinset_iff.mpr ha.1, ha.2⟩
    · rw [cycNext_of_not_lt hn k hk, hσ, hσ]
      have hkeq : k.1 = n - 1 := by omega
      have hL1 : f k = last := by dsimp [f, last]; congr 1
      have hL0 : f ⟨0, by omega⟩ = L[0]'(by omega) := rfl
      rw [hL1, hL0]
      exact mem_filter.mpr ⟨mem_edgeFinset_iff.mpr hadj_close.1, hadj_close.2⟩
  have hw_nodup : w.edges.Nodup := tourOfEquiv_edges_nodup hn σ
  have hw_len : w.edges.length = n := by simp [w, tourOfEquiv_edges]
  have hw_toFinset : w.edges.toFinset = weightEdges n x 3 := by
    refine Finset.eq_of_subset_of_card_le
      (fun e he => hw_edges_in_E3 e (List.mem_toFinset.mp he)) ?_
    rw [List.toFinset_card_of_nodup hw_nodup, hw_len, hE3_n]
  have hTourEq : tourCost c w = lpCost c x := by
    dsimp [tourCost, lpCost]
    have h1 := list_map_sum_eq_finset_count c (edgeFinset n) w.edges (fun e he =>
      (mem_filter.mp (hw_edges_in_E3 e he)).1)
    rw [h1]
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases hew : e ∈ w.edges
    · have hcnt : w.edges.count e = 1 := List.count_eq_one_of_mem hw_nodup hew
      have he3 : e ∈ weightEdges n x 3 := hw_edges_in_E3 e hew
      have hw3 : thirdWeight x e = 3 := (mem_filter.mp he3).2
      have hxe : x e = 1 := by
        have hc3 := thirdWeight_cast_eq h3 he
        rw [hw3] at hc3; push_cast at hc3; linarith
      simp [hcnt, hxe]
    · have hcnt : w.edges.count e = 0 := List.count_eq_zero.mpr hew
      have hnot3 : e ∉ weightEdges n x 3 := by
        rw [← hw_toFinset]; exact fun hm => hew (List.mem_toFinset.mp hm)
      have hw_ne3 : thirdWeight x e ≠ 3 := fun h => hnot3 (mem_filter.mpr ⟨he, h⟩)
      have hn12 := hNo12 e he
      have hle3 := thirdWeight_le_three x e
      have hw0 : thirdWeight x e = 0 := by omega
      have hxe : x e = 0 := by
        have hc0 := thirdWeight_cast_eq h3 he
        rw [hw0] at hc0; push_cast at hc0; linarith
      simp [hcnt, hxe]
  have hLpNonneg : 0 ≤ lpCost c x :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hc.1 e) (hx.1 e)
  exact ⟨hTourEq, by linarith⟩

end TruthMines.MetricTSPFourThirds
