import TruthMines.MetricTSPOneTwoGap.PartialTourDecomposition
import TruthMines.MetricTSPOneTwoGap.FunctionalGraphDecomposition

/-!
# Unconditional `56 / 45 < 5 / 4` Subtour-LP Integrality Gap for Symmetric `(1,2)`-TSP

Proves unconditionally for every `n ≥ 3`, every symmetric `(1,2)`-metric `c : Sym2 (Fin n) → ℝ`,
and every feasible point `x ∈ subtourLP n` of the Held–Karp Subtour-Elimination LP that there
exists a Hamiltonian cycle of cost at most `(56 / 45) * lpCost c x`, strictly improving the
`5 / 4 = 1.25` upper bound of Qian, Schalekamp, Williamson, and van Zuylen
(*Math. Program.* 150(1): 131–151, 2015, Theorem 4.4).
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPOneTwoGap

open Finset

private lemma two_mul_catScan_length_le {N : ℕ} :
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
        simp only [catScan, List.length_cons] at h1 ⊢
        omega
      | some D =>
        cases tl with
        | nil => simp [catScan]
        | cons hd tl' =>
          have h1 := ih_none (List.cons_ne_nil hd tl')
          simp only [catScan, List.length_cons] at h1 ⊢
          omega
    · intro _
      cases optD with
      | none =>
        have h1 := ih_some [v]
        simp only [catScan, List.length_cons] at h1 ⊢
        omega
      | some D =>
        have h1 := ih_some (D.reverse ++ [v])
        simp only [catScan, List.length_cons] at h1 ⊢
        omega

private lemma card_biUnion_pureCycles_ge_three_mul {N m : ℕ} {c : Sym2 (Fin N) → ℝ}
    (C : Fin m → PureCycle c)
    (hDisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i).verts.toFinset (C j).verts.toFinset)
    (S : Finset (Fin m)) :
    3 * S.card ≤ (S.biUnion fun i => (C i).verts.toFinset).card := by
  classical
  rw [Finset.card_biUnion (fun i _ j _ hij => hDisjC i j hij)]
  calc
    3 * S.card = ∑ _i ∈ S, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ S, (C i).verts.toFinset.card := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [List.toFinset_card_of_nodup (C i).nodup]
      exact (C i).len_ge_three

/-- Iterates `exists_caterpillar_pathCover_of_spine` across a pairwise vertex-disjoint list of
cost-`1` spines `ps` with attached pure-cycle `anchors`, yielding a single cost-`1` `PathCover`
satisfying both `pc.paths.length ≤ anchors.card + ps.length` and
`2 * pc.paths.length ≤ (pathListUnion ps).card + ps.length`. -/
private lemma cover_spines_with_anchors {N m : ℕ} {c : Sym2 (Fin N) → ℝ}
    (C : Fin m → PureCycle c)
    (hDisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i).verts.toFinset (C j).verts.toFinset)
    (f : Fin m → Fin N) (hInj : Function.Injective f)
    (hAdj : ∀ i : Fin m, ∃ w ∈ (C i).verts, c s(w, f i) = 1) :
    ∀ (ps : List (List (Fin N))) (anchors : Finset (Fin m)),
      (∀ P ∈ ps, IsCostOnePath c P) →
      ps.Pairwise (fun P Q => Disjoint P.toFinset Q.toFinset) →
      (∀ i ∈ anchors, Disjoint (C i).verts.toFinset (pathListUnion ps)) →
      (∀ i ∈ anchors, f i ∈ pathListUnion ps) →
      ∃ pc : PathCover c (pathListUnion ps ∪ anchors.biUnion fun i => (C i).verts.toFinset),
        pc.paths.length ≤ anchors.card + ps.length ∧
        2 * pc.paths.length ≤ (pathListUnion ps).card + ps.length
  | [], anchors, _, _, _, hIn => by
    have hEmpty : anchors = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      have := hIn i hi
      simp [pathListUnion] at this
    subst hEmpty
    refine ⟨(PathCover.empty c).castSet (by simp [pathListUnion]),
      by simp [PathCover.castSet, PathCover.empty],
      by simp [PathCover.castSet, PathCover.empty]⟩
  | P :: rest, anchors, hAll, hPw, hDisjA, hIn => by
    classical
    rcases List.pairwise_cons.mp hPw with ⟨hP_disj_rest, hPw_rest⟩
    have hP : IsCostOnePath c P := hAll P List.mem_cons_self
    have hDisjPRest : Disjoint P.toFinset (pathListUnion rest) := by
      refine Finset.disjoint_left.mpr fun z hzP hzR => ?_
      obtain ⟨Q, hQ, hzQ⟩ := (mem_pathListUnion_iff z rest).mp hzR
      exact Finset.disjoint_left.mp (hP_disj_rest Q hQ) hzP hzQ
    let M_P := anchors.filter fun i => f i ∈ P
    let M_rest := anchors.filter fun i => f i ∉ P
    have hDisjM : Disjoint M_P M_rest := by
      refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
      exact (mem_filter.mp hi2).2 (mem_filter.mp hi1).2
    have hUnionM : M_P ∪ M_rest = anchors := Finset.filter_union_filter_not_eq _ anchors
    have hCardM : M_P.card + M_rest.card = anchors.card := by
      rw [← Finset.card_union_of_disjoint hDisjM, hUnionM]
    have hDisjP_MP : ∀ i ∈ M_P, Disjoint (C i).verts.toFinset P.toFinset := by
      intro i hi
      exact Finset.disjoint_of_subset_right subset_union_left
        (hDisjA i (mem_filter.mp hi).1)
    have hDisjRest_MR : ∀ i ∈ M_rest, Disjoint (C i).verts.toFinset (pathListUnion rest) := by
      intro i hi
      exact Finset.disjoint_of_subset_right subset_union_right
        (hDisjA i (mem_filter.mp hi).1)
    have hInRest : ∀ i ∈ M_rest, f i ∈ pathListUnion rest := by
      intro i hi
      have hmem := hIn i (mem_filter.mp hi).1
      rcases mem_union.mp hmem with h1 | h2
      · exfalso; exact (mem_filter.mp hi).2 (List.mem_toFinset.mp h1)
      · exact h2
    obtain ⟨items, pcP, hmap, hmatched, hpaths, _⟩ :=
      exists_caterpillar_pathCover_of_spine hP C hDisjC M_P hDisjP_MP f hInj
        (fun i hi => (mem_filter.mp hi).2) (fun i _ => hAdj i)
    obtain ⟨pcR, hRLen1, hRLen2⟩ :=
      cover_spines_with_anchors C hDisjC f hInj hAdj rest M_rest
        (fun Q hQ => hAll Q (List.mem_cons_of_mem P hQ)) hPw_rest hDisjRest_MR hInRest
    have hItemsLen : items.length = P.length := by
      have := congrArg List.length hmap; simpa using this
    have hItemsNe : items ≠ [] := by
      intro hnil
      rw [hnil] at hItemsLen
      exact hP.1 (List.eq_nil_of_length_eq_zero hItemsLen.symm)
    have hPLen1 : pcP.paths.length ≤ M_P.card + 1 := by
      rw [hpaths, ← hmatched]
      exact catScan_length_le_matched_add_one items none
    have hPLen2 : 2 * pcP.paths.length ≤ P.toFinset.card + 1 := by
      rw [hpaths, List.toFinset_card_of_nodup hP.2.1, ← hItemsLen]
      exact (two_mul_catScan_length_le items).2 hItemsNe
    have hDisjPR : Disjoint
        (P.toFinset ∪ M_P.biUnion fun i => (C i).verts.toFinset)
        (pathListUnion rest ∪ M_rest.biUnion fun i => (C i).verts.toFinset) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      rcases mem_union.mp hz1 with hzP | hzMP
      · rcases mem_union.mp hz2 with hzR | hzMR
        · exact Finset.disjoint_left.mp hDisjPRest hzP hzR
        · obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp hzMR
          exact Finset.disjoint_left.mp
            (Finset.disjoint_of_subset_right subset_union_left (hDisjA i (mem_filter.mp hi).1)) hzi hzP
      · obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp hzMP
        rcases mem_union.mp hz2 with hzR | hzMR
        · exact Finset.disjoint_left.mp
            (Finset.disjoint_of_subset_right subset_union_right (hDisjA i (mem_filter.mp hi).1)) hzi hzR
        · obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp hzMR
          exact Finset.disjoint_left.mp
            (hDisjC i j (fun hEq => Finset.disjoint_left.mp hDisjM hi (hEq ▸ hj))) hzi hzj
    have hSetEq :
        (P.toFinset ∪ M_P.biUnion fun i => (C i).verts.toFinset) ∪
          (pathListUnion rest ∪ M_rest.biUnion fun i => (C i).verts.toFinset) =
        pathListUnion (P :: rest) ∪ anchors.biUnion fun i => (C i).verts.toFinset := by
      rw [← hUnionM, Finset.union_biUnion]
      simp only [pathListUnion]
      ext z; simp only [mem_union]; tauto
    let pcAll := (pcP.disjointUnion hDisjPR pcR).castSet hSetEq
    have hLenAll : pcAll.paths.length = pcP.paths.length + pcR.paths.length := by
      simp [pcAll, PathCover.castSet, PathCover.disjointUnion]
    have hCardU : (pathListUnion (P :: rest)).card = P.toFinset.card + (pathListUnion rest).card :=
      Finset.card_union_of_disjoint hDisjPRest
    refine ⟨pcAll, ?_, ?_⟩
    · simp only [hLenAll, List.length_cons]; omega
    · simp only [hLenAll, hCardU, List.length_cons]; omega

/-- Core `56 / 45` bound for reduced symmetric `(1,2)`-TSP instances with
`N ≤ lpCost c x < N + 1`. -/
private theorem exists_hamiltonianCycle_fifty_six_forty_fifths_of_reduced {N : ℕ} (hN : 3 ≤ N)
    {c x : Sym2 (Fin N) → ℝ} (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP N)
    (hlo : (N : ℝ) ≤ lpCost c x) (hhi : lpCost c x < (N : ℝ) + 1) :
    ∃ (v : Fin N) (w : (⊤ : SimpleGraph (Fin N)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ ((56 : ℝ) / 45) * lpCost c x := by
  classical
  obtain ⟨m, C, V_np, pc_np, hDisjC, hDisjNp, hCovAll, hCases⟩ :=
    exists_nonpure_and_pureCycles hN hc hx hlo hhi
  by_cases hFull : ∃ i₀ : Fin m, (C i₀).verts.toFinset = Finset.univ
  · rcases hFull with ⟨i₀, hi₀⟩
    have hLen : (C i₀).verts.length = N := by
      have hcard := List.toFinset_card_of_nodup (C i₀).nodup
      rw [hi₀, Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard.symm
    obtain ⟨v, w, hw, hcost⟩ :=
      exists_hamiltonianCycle_of_nodup_list hN (C i₀).verts (C i₀).nodup hLen
    have hPath : IsCostOnePath c (C i₀).verts :=
      ⟨(C i₀).ne_nil, (C i₀).nodup, (C i₀).edges_one⟩
    have hTour : tourCost c w = (N : ℝ) := by
      rw [hcost c, hPath.chainCost_eq, (C i₀).close_one, hLen]; ring
    exact ⟨v, w, hw, by rw [hTour]; linarith⟩
  · have hProper : ∀ i : Fin m, (C i).verts.toFinset ≠ Finset.univ := fun i h => hFull ⟨i, h⟩
    obtain ⟨f, hInj, hfNbr⟩ := exists_pureCycle_matching hc hx hhi C hDisjC hProper
    obtain ⟨anchors, pc_rem, hanc_V, hRemBd⟩ :=
      decompose_pureCycles_eleven_ninths C hDisjC V_np hCovAll f hInj hfNbr
    have hAdj : ∀ i : Fin m, ∃ w ∈ (C i).verts, c s(w, f i) = 1 :=
      fun i => (mem_hallNbr_iff.mp (hfNbr i)).2
    have hDisjA : ∀ i ∈ anchors, Disjoint (C i).verts.toFinset (pathListUnion pc_np.paths) := by
      intro i _; rw [pc_np.union_eq]; exact hDisjNp i
    have hInA : ∀ i ∈ anchors, f i ∈ pathListUnion pc_np.paths := by
      intro i hi; rw [pc_np.union_eq]; exact hanc_V i hi
    obtain ⟨pc_sp, hSp1, hSp2⟩ :=
      cover_spines_with_anchors C hDisjC f hInj hAdj pc_np.paths anchors
        pc_np.all_costOne pc_np.pairwise_disj hDisjA hInA
    have hSp2' : 2 * pc_sp.paths.length ≤ V_np.card + pc_np.paths.length := by
      have hcardEq : (pathListUnion pc_np.paths).card = V_np.card := congrArg Finset.card pc_np.union_eq
      omega
    let S_rem := ((Finset.univ : Finset (Fin m)) \ anchors).biUnion fun i => (C i).verts.toFinset
    let S_anc := anchors.biUnion fun i => (C i).verts.toFinset
    have hDisjRemSp : Disjoint S_rem (V_np ∪ S_anc) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp hz1
      rcases mem_union.mp hz2 with hzNp | hzAnc
      · exact Finset.disjoint_left.mp (hDisjNp i) hzi hzNp
      · obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp hzAnc
        exact Finset.disjoint_left.mp
          (hDisjC i j (fun hEq => (mem_sdiff.mp hi).2 (hEq ▸ hj))) hzi hzj
    have hDisjNpAnc : Disjoint V_np S_anc := by
      refine Finset.disjoint_left.mpr fun z hzNp hzAnc => ?_
      obtain ⟨i, _, hzi⟩ := mem_biUnion.mp hzAnc
      exact Finset.disjoint_left.mp (hDisjNp i) hzi hzNp
    have hUniv : S_rem ∪ (V_np ∪ S_anc) = Finset.univ := by
      ext v
      simp only [mem_union, mem_univ, iff_true]
      rcases hCovAll v with hv | ⟨i, hvi⟩
      · exact Or.inr (Or.inl hv)
      · by_cases hi : i ∈ anchors
        · exact Or.inr (Or.inr (mem_biUnion.mpr ⟨i, hi, List.mem_toFinset.mpr hvi⟩))
        · exact Or.inl (mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ i, hi⟩,
            List.mem_toFinset.mpr hvi⟩)
    let pc_sp' : PathCover c (V_np ∪ S_anc) :=
      pc_sp.castSet (by rw [pc_np.union_eq])
    let pc_all : PathCover c Finset.univ :=
      (pc_rem.disjointUnion hDisjRemSp pc_sp').castSet hUniv
    obtain ⟨v, w, hw, hTourLe⟩ := pc_all.exists_hamiltonianCycle_le hN hc
    have hCardN : N = S_rem.card + S_anc.card + V_np.card := by
      have h1 : (S_rem ∪ (V_np ∪ S_anc)).card = N := by
        rw [hUniv, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hDisjRemSp,
          Finset.card_union_of_disjoint hDisjNpAnc] at h1
      omega
    have hLenAll : pc_all.paths.length = pc_rem.paths.length + pc_sp.paths.length := by
      simp [pc_all, pc_sp', PathCover.castSet, PathCover.disjointUnion]
    have h3Anc : 3 * anchors.card ≤ S_anc.card :=
      card_biUnion_pureCycles_ge_three_mul C hDisjC anchors
    have hRemBd' : 9 * pc_rem.paths.length ≤ 2 * S_rem.card := hRemBd
    refine ⟨v, w, hw, ?_⟩
    rw [hLenAll] at hTourLe
    rcases hCases with ⟨hA, hlpA⟩ | ⟨hB, hlpB⟩ | ⟨hC, h9, hlpC⟩
    · have hNat : 45 * (pc_rem.paths.length + pc_sp.paths.length) ≤ 11 * N := by omega
      have hReal : (45 : ℝ) * ((pc_rem.paths.length + pc_sp.paths.length : ℕ) : ℝ) ≤
          11 * (N : ℝ) := by exact_mod_cast hNat
      linarith
    · have hNat : 45 * (pc_rem.paths.length + pc_sp.paths.length) ≤ 11 * N + 28 := by omega
      have hReal : (45 : ℝ) * ((pc_rem.paths.length + pc_sp.paths.length : ℕ) : ℝ) ≤
          11 * (N : ℝ) + 28 := by exact_mod_cast hNat
      linarith
    · have hNat : 45 * (pc_rem.paths.length + pc_sp.paths.length) ≤ 11 * N + 28 := by
        by_cases h9eq : V_np.card = 9
        · omega
        · by_cases hd2 : pc_np.paths.length ≤ 2 <;> omega
      have hReal : (45 : ℝ) * ((pc_rem.paths.length + pc_sp.paths.length : ℕ) : ℝ) ≤
          11 * (N : ℝ) + 28 := by exact_mod_cast hNat
      linarith

/-- **Main Theorem (Unconditional `56 / 45 < 5 / 4` Subtour-LP Integrality Gap for Symmetric
`(1,2)`-TSP)**: For every `n ≥ 3`, every symmetric `(1,2)`-metric `c : Sym2 (Fin n) → ℝ`, and
every feasible point `x ∈ subtourLP n` of the Held–Karp Subtour-Elimination LP, there exists a
Hamiltonian cycle of cost at most `(56 / 45) * lpCost c x`. -/
theorem exists_hamiltonianCycle_fifty_six_forty_fifths_of_oneTwoMetric {n : ℕ} (hn : 3 ≤ n)
    {c x : Sym2 (Fin n) → ℝ} (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ ((56 : ℝ) / 45) * lpCost c x := by
  obtain ⟨N, hN, c', x', hc', hx', hcostEq, hlo, hhi, hShort⟩ :=
    exists_reduced_oneTwo_subtourLP hn hc hx
  obtain ⟨v', w', hw', hbd'⟩ :=
    exists_hamiltonianCycle_fifty_six_forty_fifths_of_reduced hN hc' hx' hlo hhi
  obtain ⟨v, w, hw, hle⟩ := hShort w' hw'
  exact ⟨v, w, hw, by linarith⟩

end TruthMines.MetricTSPOneTwoGap
