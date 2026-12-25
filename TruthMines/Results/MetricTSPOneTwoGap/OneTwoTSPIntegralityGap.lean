module

public import TruthMines.Results.MetricTSPOneTwoGap.PartialTourDecomposition
public import TruthMines.Results.MetricTSPOneTwoGap.FunctionalGraphDecomposition

/-!
# Unconditional `11 / 9` Subtour-LP Integrality Gap for Symmetric `(1,2)`-TSP

Proves unconditionally for every `n ≥ 3`, every symmetric `(1,2)`-metric `c : Sym2 (Fin n) → ℝ`,
and every feasible point `x ∈ subtourLP n` of the Held–Karp Subtour-Elimination LP that there
exists a Hamiltonian cycle of cost at most `(11 / 9) * lpCost c x`.

This strictly breaks both:
- the `5 / 4 = 1.25` unconditional Subtour-LP integrality gap upper bound of Qian, Schalekamp,
  Williamson, and van Zuylen (*Math. Program.* 150(1): 131–151, 2015, Theorem 4.4), and
- the `26 / 21 ≈ 1.2381` asymptotic / fractionally-Hamiltonian (`SER+`) barrier of Qian,
  Schalekamp, Williamson, and van Zuylen (2015, Theorem 4.4 & Remark 4.5) and Mnich and Mömke
  (*Eur. J. Oper. Res.* 266(2): 436–457, 2018),

matching the classical `11 / 9` integer `2`-matching ratio of Papadimitriou and Yannakakis
(*Math. Oper. Res.* 18(1): 1–11, 1993) directly against the fractional Held–Karp Subtour-LP value.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset

private lemma card_biUnion_pureCycles_ge_three_mul {N m : ℕ} {c : Sym2 (Fin N) → ℝ}
    (C : Fin m → PureCycle c)
    (hDisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i).verts.toFinset (C j).verts.toFinset)
    (S : Finset (Fin m)) :
    3 * S.card ≤ (S.biUnion fun i => (C i).verts.toFinset).card := by
  rw [Finset.card_biUnion (fun i _ j _ hij => hDisjC i j hij)]
  calc
    3 * S.card = ∑ _i ∈ S, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ S, (C i).verts.toFinset.card := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [List.toFinset_card_of_nodup (C i).nodup]
      exact (C i).len_ge_three

/-- Iterates `exists_oriented_caterpillar_pathCover_of_spine` across a pairwise vertex-disjoint
list of cost-`1` spines `ps` (`∀ P ∈ ps, 2 ≤ P.length`) with attached pure-cycle `anchors` and
target set `A_pts`, yielding a single cost-`1` `PathCover` satisfying
`18 * |pc| ≤ 3 * |⋃ ps| + 12 * |anchors| + 9 * |ps| + ∑_{P ∈ ps} pathWStar A_pts ∅ P`. -/
private lemma cover_spines_with_anchors_oriented {N m : ℕ} {c : Sym2 (Fin N) → ℝ}
    (A_pts : Finset (Fin N))
    (C : Fin m → PureCycle c)
    (hDisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i).verts.toFinset (C j).verts.toFinset)
    (f : Fin m → Fin N) (hInj : Function.Injective f)
    (hAdj : ∀ i : Fin m, ∃ w ∈ (C i).verts, c s(w, f i) = 1) :
    ∀ (ps : List (List (Fin N))) (anchors : Finset (Fin m)),
      (∀ P ∈ ps, IsCostOnePath c P ∧ 2 ≤ P.length) →
      ps.Pairwise (fun P Q => Disjoint P.toFinset Q.toFinset) →
      (∀ i ∈ anchors, Disjoint (C i).verts.toFinset (pathListUnion ps)) →
      (∀ i ∈ anchors, f i ∈ pathListUnion ps) →
      (∀ u ∈ pathListUnion ps, (∃ i ∈ anchors, f i = u) ↔ u ∈ A_pts) →
      ∃ pc : PathCover c (pathListUnion ps ∪ anchors.biUnion fun i => (C i).verts.toFinset),
        18 * (pc.paths.length : ℤ) ≤
          3 * ((pathListUnion ps).card : ℤ) + 12 * (anchors.card : ℤ) +
          9 * (ps.length : ℤ) + (ps.map (pathWStar A_pts ∅)).sum
  | [], anchors, _, _, _, hIn, _ => by
    have hEmpty : anchors = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      have := hIn i hi
      simp [pathListUnion] at this
    subst hEmpty
    refine ⟨(PathCover.empty c).castSet (by simp [pathListUnion]), ?_⟩
    simp [PathCover.castSet, PathCover.empty, pathListUnion]
  | P :: rest, anchors, hAll, hPw, hDisjA, hIn, hMatchA => by
    rcases List.pairwise_cons.mp hPw with ⟨hP_disj_rest, hPw_rest⟩
    obtain ⟨hP, hP2⟩ := hAll P List.mem_cons_self
    have hDisjPRest : Disjoint P.toFinset (pathListUnion rest) := by
      refine Finset.disjoint_left.mpr fun z hzP hzR => ?_
      obtain ⟨Q, hQ, hzQ⟩ := (mem_pathListUnion_iff z rest).mp hzR
      exact Finset.disjoint_left.mp (hP_disj_rest Q hQ) hzP hzQ
    let M_P := anchors.filter fun i => f i ∈ P
    let M_rest := anchors.filter fun i => f i ∉ P
    have hDisjM : Disjoint M_P M_rest :=
      Finset.disjoint_left.mpr fun _ hi1 hi2 => (mem_filter.mp hi2).2 (mem_filter.mp hi1).2
    have hUnionM : M_P ∪ M_rest = anchors := Finset.filter_union_filter_not_eq _ anchors
    have hCardM : M_P.card + M_rest.card = anchors.card := by
      rw [← Finset.card_union_of_disjoint hDisjM, hUnionM]
    have hDisjP_MP : ∀ i ∈ M_P, Disjoint (C i).verts.toFinset P.toFinset := fun i hi =>
      Finset.disjoint_of_subset_right subset_union_left (hDisjA i (mem_filter.mp hi).1)
    have hDisjRest_MR : ∀ i ∈ M_rest, Disjoint (C i).verts.toFinset (pathListUnion rest) :=
      fun i hi => Finset.disjoint_of_subset_right subset_union_right (hDisjA i (mem_filter.mp hi).1)
    have hInRest : ∀ i ∈ M_rest, f i ∈ pathListUnion rest := by
      intro i hi
      rcases mem_union.mp (hIn i (mem_filter.mp hi).1) with h1 | h2
      · exact absurd (List.mem_toFinset.mp h1) (mem_filter.mp hi).2
      · exact h2
    have hMatchP : ∀ u ∈ P, (∃ i ∈ M_P, f i = u) ↔ u ∈ A_pts := by
      intro u hu
      have huAll : u ∈ pathListUnion (P :: rest) :=
        mem_union.mpr (Or.inl (List.mem_toFinset.mpr hu))
      rw [← hMatchA u huAll]
      exact ⟨fun ⟨i, hi, hfi⟩ => ⟨i, (mem_filter.mp hi).1, hfi⟩,
        fun ⟨i, hi, hfi⟩ => ⟨i, mem_filter.mpr ⟨hi, hfi ▸ hu⟩, hfi⟩⟩
    have hMatchRest : ∀ u ∈ pathListUnion rest, (∃ i ∈ M_rest, f i = u) ↔ u ∈ A_pts := by
      intro u hu
      have huNotP : u ∉ P := fun h =>
        Finset.disjoint_left.mp hDisjPRest (List.mem_toFinset.mpr h) hu
      have huAll : u ∈ pathListUnion (P :: rest) := mem_union.mpr (Or.inr hu)
      rw [← hMatchA u huAll]
      exact ⟨fun ⟨i, hi, hfi⟩ => ⟨i, (mem_filter.mp hi).1, hfi⟩,
        fun ⟨i, hi, hfi⟩ => ⟨i, mem_filter.mpr ⟨hi, hfi ▸ huNotP⟩, hfi⟩⟩
    obtain ⟨pcP, hbdP⟩ :=
      exists_oriented_caterpillar_pathCover_of_spine A_pts hP hP2 C hDisjC M_P hDisjP_MP f hInj
        (fun i hi => (mem_filter.mp hi).2) hMatchP (fun i _ => hAdj i)
    obtain ⟨pcR, hbdR⟩ :=
      cover_spines_with_anchors_oriented A_pts C hDisjC f hInj hAdj rest M_rest
        (fun Q hQ => hAll Q (List.mem_cons_of_mem P hQ)) hPw_rest hDisjRest_MR hInRest hMatchRest
    have hDisjPR : Disjoint
        (P.toFinset ∪ M_P.biUnion fun i => (C i).verts.toFinset)
        (pathListUnion rest ∪ M_rest.biUnion fun i => (C i).verts.toFinset) := by
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      rcases mem_union.mp hz1 with hzP | hzMP
      · rcases mem_union.mp hz2 with hzR | hzMR
        · exact Finset.disjoint_left.mp hDisjPRest hzP hzR
        · obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp hzMR
          exact Finset.disjoint_left.mp
            (Finset.disjoint_of_subset_right subset_union_left (hDisjA i (mem_filter.mp hi).1))
            hzi hzP
      · obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp hzMP
        rcases mem_union.mp hz2 with hzR | hzMR
        · exact Finset.disjoint_left.mp
            (Finset.disjoint_of_subset_right subset_union_right (hDisjA i (mem_filter.mp hi).1))
            hzi hzR
        · obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp hzMR
          exact Finset.disjoint_left.mp
            (hDisjC i j (fun hEq => Finset.disjoint_left.mp hDisjM hi (hEq ▸ hj))) hzi hzj
    have hSetEq :
        (P.toFinset ∪ M_P.biUnion fun i => (C i).verts.toFinset) ∪
          (pathListUnion rest ∪ M_rest.biUnion fun i => (C i).verts.toFinset) =
        pathListUnion (P :: rest) ∪ anchors.biUnion fun i => (C i).verts.toFinset := by
      rw [← hUnionM, Finset.union_biUnion]
      simp only [pathListUnion]
      ext z; simp only [mem_union]
      exact ⟨fun h => h.elim
          (fun h1 => h1.elim (fun a => Or.inl (Or.inl a)) (fun b => Or.inr (Or.inl b)))
          (fun h2 => h2.elim (fun c => Or.inl (Or.inr c)) (fun d => Or.inr (Or.inr d))),
        fun h => h.elim
          (fun h1 => h1.elim (fun a => Or.inl (Or.inl a)) (fun c => Or.inr (Or.inl c)))
          (fun h2 => h2.elim (fun b => Or.inl (Or.inr b)) (fun d => Or.inr (Or.inr d)))⟩
    let pcAll := (pcP.disjointUnion hDisjPR pcR).castSet hSetEq
    have hLenAll : pcAll.paths.length = pcP.paths.length + pcR.paths.length := by
      simp [pcAll, PathCover.castSet, PathCover.disjointUnion]
    have hCardU : (pathListUnion (P :: rest)).card = P.length + (pathListUnion rest).card := by
      change (P.toFinset ∪ pathListUnion rest).card = _
      rw [Finset.card_union_of_disjoint hDisjPRest, List.toFinset_card_of_nodup hP.2.1]
    refine ⟨pcAll, ?_⟩
    simp only [hLenAll, hCardU, List.length_cons, List.map_cons, List.sum_cons,
      Nat.cast_add, Nat.cast_one]
    omega

/-- Core `11 / 9` bound for reduced symmetric `(1,2)`-TSP instances with
`N ≤ lpCost c x < N + 1`. -/
private theorem exists_hamiltonianCycle_eleven_ninths_of_reduced {N : ℕ} (hN : 3 ≤ N)
    {c x : Sym2 (Fin N) → ℝ} (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP N)
    (hlo : (N : ℝ) ≤ lpCost c x) (hhi : lpCost c x < (N : ℝ) + 1) :
    ∃ (v : Fin N) (w : (⊤ : SimpleGraph (Fin N)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ ((11 : ℝ) / 9) * lpCost c x := by
  obtain ⟨m, C, V_np, hDisjC, hDisjNp, hCovAll, hMerger⟩ :=
    exists_pureCycles_and_anchored_onePath_merger hN hc hx hlo hhi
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
    let A_pts : Finset (Fin N) := anchors.image f
    have hAdj : ∀ i : Fin m, ∃ w ∈ (C i).verts, c s(w, f i) = 1 :=
      fun i => (mem_hallNbr_iff.mp (hfNbr i)).2
    have hFinish :
        ∀ (pc_np : PathCover c V_np),
          (∀ P ∈ pc_np.paths, 2 ≤ P.length) →
          ∃ (v : Fin N) (w : (⊤ : SimpleGraph (Fin N)).Walk v v),
            w.IsHamiltonianCycle ∧
            18 * tourCost c w ≤ 22 * (N : ℝ) + ((E_star A_pts pc_np ∅ - (V_np.card : ℤ) : ℤ) : ℝ) := by
      intro pc_np hGe2_np
      have hDisjA : ∀ i ∈ anchors, Disjoint (C i).verts.toFinset (pathListUnion pc_np.paths) := by
        intro i _; rw [pc_np.union_eq]; exact hDisjNp i
      have hInA : ∀ i ∈ anchors, f i ∈ pathListUnion pc_np.paths := by
        intro i hi; rw [pc_np.union_eq]; exact hanc_V i hi
      have hMatchA : ∀ u ∈ pathListUnion pc_np.paths, (∃ i ∈ anchors, f i = u) ↔ u ∈ A_pts :=
        fun u _ => Finset.mem_image.symm
      obtain ⟨pc_sp, hSpBd⟩ :=
        cover_spines_with_anchors_oriented A_pts C hDisjC f hInj hAdj pc_np.paths anchors
          (fun P hP => ⟨pc_np.all_costOne P hP, hGe2_np P hP⟩)
          pc_np.pairwise_disj hDisjA hInA hMatchA
      have hCardNp : (pathListUnion pc_np.paths).card = V_np.card :=
        congrArg Finset.card pc_np.union_eq
      have hE_empty : E_star A_pts pc_np ∅ =
          9 * (pc_np.paths.length : ℤ) + (pc_np.paths.map (pathWStar A_pts ∅)).sum := by
        simp [E_star]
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
      have hIntBd :
          18 * ((pc_rem.paths.length + pc_sp.paths.length : ℕ) : ℤ) ≤
            4 * (N : ℤ) + (E_star A_pts pc_np ∅ - (V_np.card : ℤ)) := by
        omega
      have hRealBd :
          (18 : ℝ) * ((pc_rem.paths.length + pc_sp.paths.length : ℕ) : ℝ) ≤
            4 * (N : ℝ) + ((E_star A_pts pc_np ∅ - (V_np.card : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hIntBd
      rw [hLenAll] at hTourLe
      exact ⟨v, w, hw, by linarith⟩
    rcases hMerger with ⟨hlpA, hCaseA⟩ | ⟨hlpB, hCaseB⟩
    · obtain ⟨pc_np, hGe2_np, hEA⟩ := hCaseA A_pts
      obtain ⟨v, w, hw, hTour18⟩ := hFinish pc_np hGe2_np
      have hDiffLe : ((E_star A_pts pc_np ∅ - (V_np.card : ℤ) : ℤ) : ℝ) ≤ 0 := by
        exact_mod_cast (show E_star A_pts pc_np ∅ - (V_np.card : ℤ) ≤ 0 by omega)
      exact ⟨v, w, hw, by linarith⟩
    · obtain ⟨pc_np, hGe2_np, hEB⟩ := hCaseB A_pts
      obtain ⟨v, w, hw, hTour18⟩ := hFinish pc_np hGe2_np
      have hDiffLe : ((E_star A_pts pc_np ∅ - (V_np.card : ℤ) : ℤ) : ℝ) ≤ 7 := by
        exact_mod_cast (show E_star A_pts pc_np ∅ - (V_np.card : ℤ) ≤ 7 by omega)
      exact ⟨v, w, hw, by linarith⟩

/-- **Main Theorem (Unconditional `11 / 9` Subtour-LP Integrality Gap for Symmetric `(1,2)`-TSP)**:
For every `n ≥ 3`, every symmetric `(1,2)`-metric `c : Sym2 (Fin n) → ℝ`, and every feasible point
`x ∈ subtourLP n` of the Held–Karp Subtour-Elimination LP, there exists a Hamiltonian cycle of cost
at most `(11 / 9) * lpCost c x`. -/
theorem exists_hamiltonianCycle_eleven_ninths_of_oneTwoMetric {n : ℕ} (hn : 3 ≤ n)
    {c x : Sym2 (Fin n) → ℝ} (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ ((11 : ℝ) / 9) * lpCost c x := by
  obtain ⟨N, hN, c', x', hc', hx', hcostEq, hlo, hhi, hShort⟩ :=
    exists_reduced_oneTwo_subtourLP hn hc hx
  obtain ⟨v', w', hw', hbd'⟩ :=
    exists_hamiltonianCycle_eleven_ninths_of_reduced hN hc' hx' hlo hhi
  obtain ⟨v, w, hw, hle⟩ := hShort w' hw'
  exact ⟨v, w, hw, by linarith⟩

end TruthMines.Results.MetricTSPOneTwoGap
