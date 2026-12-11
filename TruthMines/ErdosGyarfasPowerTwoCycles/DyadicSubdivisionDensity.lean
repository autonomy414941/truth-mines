import Mathlib.Combinatorics.SimpleGraph.Bipartite
import TruthMines.ErdosGyarfasPowerTwoCycles.SubdivisionReductions

/-!
# Sub-Double Edge Density (`109 m + 290 ≤ 209 n`) for Minimal Erdős–Gyárfás Counterexamples

Improves the edge-density bound `m ≤ 2n - 2` (Theorem 3.3 of Ducoffe and Dumitru,
`arXiv:2609.28594v1`) toward their Section 6 density question (`m ≤ 3n / 2 + o(n)`, §6, p. 12) for
every minimal counterexample to the Erdős–Gyárfás Power-of-Two Cycle Conjecture (lowering the
leading slope from `2` to `209 / 109 = 3 / 2 + 91 / 218`, so a linear gap of `(91 / 218) n` to
`3 / 2` remains):

1. `minimal_counterexample_edge_density_sub_double`: every minimal counterexample `G` on `Fin n`
   satisfies
   `109 * G.edgeFinset.card + 290 ≤ 209 * n` (`m ≤ (209 / 109) n - 290 / 109 ≈ 1.91743 n`),
   sharpened to `109 * G.edgeFinset.card + 483 ≤ 209 * n` whenever `6 ≤ (highDegVerts G).card`.
2. `minimal_counterexample_bipartite_edge_density`: every bipartite minimal counterexample `G`
   (`G.IsBipartite`) on `Fin n` satisfies `10 * G.edgeFinset.card + 29 ≤ 19 * n` (`m ≤ 1.9 n - 2.9`).
3. `erdosGyarfasConjecture_iff_no_sub_double_counterexample`: exact logical equivalence reducing
   the full Erdős–Gyárfás Conjecture to ruling out `C₄`-free counterexamples of order `n ≥ 10` in
   the sub-double edge-density regime `109 * |E(G)| + 290 ≤ 209 * n`.
-/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

/-! ## Bipartite walk parity -/

private lemma coloring_fin_two_walk_parity {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) {u v : V} (w : G.Walk u v) :
    (c v).val = ((c u).val + w.length) % 2 := by
  induction w with
  | nil =>
    rw [SimpleGraph.Walk.length_nil]
    have hlt : (c u).val < 2 := (c u).isLt
    omega
  | @cons a b d hadj p ih =>
    have hne : (c a).val ≠ (c b).val := fun h => c.valid hadj (Fin.ext h)
    have ha : (c a).val < 2 := (c a).isLt
    have hb : (c b).val < 2 := (c b).isLt
    rw [SimpleGraph.Walk.length_cons, ih]
    omega

theorem isBipartite_closed_walk_even {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) {u : V} (w : G.Walk u u) : Even w.length := by
  rcases hbip with ⟨c⟩
  have hpar := coloring_fin_two_walk_parity c w
  have hu : (c u).val < 2 := (c u).isLt
  refine ⟨w.length / 2, ?_⟩
  omega

/-! ## Universal `C₄`-free triple-path block constructor on `L` -/

lemma no_common_high_on_low_triple {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hno : ¬ HasFourCycle G) {x w₁ w₂ w₃ : Fin n}
    (hx : x ∈ highDegVerts G) (hw₂ : w₂ ∈ lowDegVerts G)
    (h13 : w₁ ≠ w₃) (ha2 : G.Adj w₁ w₂) (ha3 : G.Adj w₂ w₃) :
    ¬ (G.Adj x w₁ ∧ G.Adj x w₃) := by
  rintro ⟨hx1, hx3⟩
  have hxw₂ : x ≠ w₂ := by
    intro h; subst h
    have a := (Finset.mem_filter.mp hx).2
    have b := (Finset.mem_filter.mp hw₂).2
    omega
  exact hno ⟨x, w₁, w₂, w₃, hxw₂, h13, hx1, ha2, ha3, hx3.symm⟩

def mkFourSubdivBlock_of_low_triple {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hno : ¬ HasFourCycle G) {S : Finset (Fin n)} (hSH : S ⊆ highDegVerts G)
    {x w₁ w₂ w₃ y : Fin n} (hx : x ∈ S) (hy : y ∈ S)
    (hw₁ : w₁ ∈ lowDegVerts G) (hw₂ : w₂ ∈ lowDegVerts G) (hw₃ : w₃ ∈ lowDegVerts G)
    (h13 : w₁ ≠ w₃)
    (ha1 : G.Adj x w₁) (ha2 : G.Adj w₁ w₂) (ha3 : G.Adj w₂ w₃) (ha4 : G.Adj w₃ y) :
    SubdivBlock G S 4 :=
  have notS : ∀ {w : Fin n}, w ∈ lowDegVerts G → w ∉ S := fun hw hwS => by
    have a := (Finset.mem_filter.mp hw).2
    have b := (Finset.mem_filter.mp (hSH hwS)).2
    omega
  have hxy : x ≠ y := fun h => by
    subst h
    exact no_common_high_on_low_triple hno (hSH hx) hw₂ h13 ha2 ha3 ⟨ha1, ha4.symm⟩
  mkFourSubdivBlock hx hy hxy (notS hw₁) (notS hw₂) (notS hw₃)
    (G.ne_of_adj ha2) h13 (G.ne_of_adj ha3) ha1 ha2 ha3 ha4

private noncomputable def someHighNeighbor {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : Fin n) : Fin n :=
  if h : ((highDegVerts G).filter (G.Adj w)).Nonempty then h.choose else w

private lemma someHighNeighbor_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {w : Fin n} (hw : w ∈ lowDegOne G ∪ lowDegTwo G) :
    w ∈ lowDegVerts G ∧
    someHighNeighbor G w ∈ highDegVerts G ∧
    G.Adj w (someHighNeighbor G w) := by
  have hpos : 0 < ((highDegVerts G).filter (G.Adj w)).card ∧ w ∈ lowDegVerts G := by
    rcases Finset.mem_union.mp hw with h1 | h2
    · rcases Finset.mem_filter.mp h1 with ⟨hwL, hc⟩
      change ((highDegVerts G).filter (G.Adj w)).card = 1 at hc
      exact ⟨by omega, hwL⟩
    · rcases Finset.mem_filter.mp h2 with ⟨hwL, hc⟩
      change ((highDegVerts G).filter (G.Adj w)).card = 2 at hc
      exact ⟨by omega, hwL⟩
  have hne : ((highDegVerts G).filter (G.Adj w)).Nonempty := Finset.card_pos.mp hpos.1
  have hch : hne.choose ∈ (highDegVerts G).filter (G.Adj w) := hne.choose_spec
  dsimp [someHighNeighbor]
  simp only [hne, ↓reduceDIte]
  exact ⟨hpos.2, (Finset.mem_filter.mp hch).1, (Finset.mem_filter.mp hch).2⟩

private lemma someHighNeighbor_unique_of_lowDegOne {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {u x : Fin n} (hu : u ∈ lowDegOne G)
    (hx : x ∈ highDegVerts G) (hadj : G.Adj u x) :
    x = someHighNeighbor G u := by
  have hc : ((highDegVerts G).filter (G.Adj u)).card ≤ 1 := by
    have h1 := (Finset.mem_filter.mp hu).2
    change ((highDegVerts G).filter (G.Adj u)).card = 1 at h1
    omega
  rcases someHighNeighbor_spec (Finset.mem_union_left _ hu) with ⟨_, hyH, hyAdj⟩
  exact Finset.card_le_one.mp hc x (Finset.mem_filter.mpr ⟨hx, hadj⟩)
    (someHighNeighbor G u) (Finset.mem_filter.mpr ⟨hyH, hyAdj⟩)
/-! ## Walk lists, greedy triple slicing, and `toFinset` summation helpers -/

private def IsWalkList {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => G.Adj a b ∧ IsWalkList G (b :: rest)

private lemma isWalkList_tail {V : Type*} {G : SimpleGraph V} :
    ∀ {L : List V}, IsWalkList G L → IsWalkList G L.tail
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => h.2

private lemma isWalkList_append_singleton {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (hne : L ≠ []) (z : V),
      IsWalkList G L → G.Adj (L.getLast hne) z → IsWalkList G (L ++ [z])
  | [], hne, _, _, _ => False.elim (hne rfl)
  | [_], _, _, _, hadj => ⟨hadj, trivial⟩
  | _ :: b :: rest, _, z, h, hadj =>
    ⟨h.1, isWalkList_append_singleton (b :: rest) (List.cons_ne_nil _ _) z h.2 hadj⟩

private noncomputable def sliceTriples {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hno : ¬ HasFourCycle G) : List (Fin n) → List (SubdivBlock G (highDegVerts G) 4)
  | a :: b :: c :: rest =>
    if h : a ∈ lowDegOne G ∪ lowDegTwo G ∧
           b ∈ lowDegOne G ∪ lowDegTwo G ∧
           c ∈ lowDegOne G ∪ lowDegTwo G ∧
           a ≠ c ∧ G.Adj a b ∧ G.Adj b c then
      let ha := someHighNeighbor_spec h.1
      let hb := someHighNeighbor_spec h.2.1
      let hc := someHighNeighbor_spec h.2.2.1
      mkFourSubdivBlock_of_low_triple hno (Finset.Subset.refl _)
        ha.2.1 hc.2.1 ha.1 hb.1 hc.1 h.2.2.2.1 ha.2.2.symm h.2.2.2.2.1 h.2.2.2.2.2 hc.2.2 ::
        sliceTriples G hno rest
    else
      []
  | _ => []

private lemma sliceTriples_spec {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hno : ¬ HasFourCycle G) :
    ∀ (Q : List (Fin n)), Q.Nodup → IsWalkList G Q →
      (∀ w ∈ Q, w ∈ lowDegOne G ∪ lowDegTwo G) →
      (sliceTriples G hno Q).length = Q.length / 3 ∧
      (∀ blk ∈ sliceTriples G hno Q, ∀ w ∈ blk.intern, w ∈ Q) ∧
      (sliceTriples G hno Q).Pairwise (fun b₁ b₂ => List.Disjoint b₁.intern b₂.intern)
  | [], _, _, _ => by
    dsimp [sliceTriples]
    exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil⟩
  | [_], _, _, _ => by
    dsimp [sliceTriples]
    exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil⟩
  | [_, _], _, _, _ => by
    dsimp [sliceTriples]
    exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil⟩
  | a :: b :: c :: rest, hnd, hwalk, hmem => by
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd1⟩
    rcases List.nodup_cons.mp hnd1 with ⟨hb_not, hnd2⟩
    rcases List.nodup_cons.mp hnd2 with ⟨hc_not, hnd_rest⟩
    have hac : a ≠ c := fun h => ha_not (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
    have hab : G.Adj a b := hwalk.1
    have hbc : G.Adj b c := hwalk.2.1
    have hwalk_rest : IsWalkList G rest := isWalkList_tail hwalk.2.2
    have hcond : a ∈ lowDegOne G ∪ lowDegTwo G ∧
        b ∈ lowDegOne G ∪ lowDegTwo G ∧
        c ∈ lowDegOne G ∪ lowDegTwo G ∧
        a ≠ c ∧ G.Adj a b ∧ G.Adj b c :=
      ⟨hmem a List.mem_cons_self,
       hmem b (List.mem_cons_of_mem _ List.mem_cons_self),
       hmem c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
       hac, hab, hbc⟩
    have hmem_rest : ∀ w ∈ rest, w ∈ lowDegOne G ∪ lowDegTwo G := fun w hw =>
      hmem w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
    rcases sliceTriples_spec hno rest hnd_rest hwalk_rest hmem_rest with
      ⟨hlen_r, hin_r, hpair_r⟩
    dsimp [sliceTriples]
    split_ifs with hcond'
    · refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_cons, hlen_r]
        omega
      · intro blk hblk w hw
        rcases List.mem_cons.mp hblk with rfl | htl
        · change w ∈ [a, b, c] at hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
          rcases hw with hw1 | hw2 | hw3
          · exact Or.inl hw1
          · exact Or.inr (Or.inl hw2)
          · exact Or.inr (Or.inr (Or.inl hw3))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (hin_r blk htl w hw)))
      · rw [List.pairwise_cons]
        refine ⟨fun blk hblk w hw1 hw2 => ?_, hpair_r⟩
        have hw_rest : w ∈ rest := hin_r blk hblk w hw2
        change w ∈ [a, b, c] at hw1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
        rcases hw1 with hw_a | hw_b | hw_c
        · exact ha_not (hw_a ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw_rest))
        · exact hb_not (hw_b ▸ List.mem_cons_of_mem _ hw_rest)
        · exact hc_not (hw_c ▸ hw_rest)
    · exact False.elim (hcond' hcond)

private lemma sum_toFinset_of_nodup {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ {L : List α}, L.Nodup → (∑ u ∈ L.toFinset, f u) = (L.map f).sum
  | [], _ => by simp
  | a :: tl, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨ha, htl⟩
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    rw [Finset.sum_insert (by simpa using ha), sum_toFinset_of_nodup f htl]

private lemma degIn_toFinset_of_nodup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {L : List (Fin n)} (hnd : L.Nodup) (x : Fin n) :
    degIn G L.toFinset x = (L.map (fun u => if G.Adj x u then 1 else 0)).sum := by
  dsimp [degIn]
  rw [Finset.card_filter, sum_toFinset_of_nodup _ hnd]

/-! ## Low-degree incidence and `L₂`-cap disjointness -/

private def lowTwoCap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : Finset (Fin n) :=
  (lowDegTwo G).filter (fun z => 0 < degIn G A z)

private lemma lowDegOne_degIn_split {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hminG : IsMinimalErdosGyarfasCounterexample G) {u : Fin n} (hu : u ∈ lowDegOne G) :
    degIn G (lowDegZero G) u + degIn G (lowDegOne G) u + degIn G (lowDegTwo G) u = 2 := by
  have hp := minimal_counterexample_partition_props hminG
  have hd01 := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd012 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu012 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp1 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL : degIn G (lowDegVerts G) u = 2 := (hp1 u hu).1
  rw [← hu012, degIn_disjoint_union G hd012, degIn_disjoint_union G hd01] at hL
  exact hL

private lemma lowDegTwo_degIn_lowDegOne_le_one {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G)
    {z : Fin n} (hz : z ∈ lowDegTwo G) :
    degIn G (lowDegOne G) z ≤ 1 := by
  have hp := minimal_counterexample_partition_props hminG
  have hd01 := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd012 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu012 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp2 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL : degIn G (lowDegVerts G) z = 1 := (hp2 z hz).1
  rw [← hu012, degIn_disjoint_union G hd012, degIn_disjoint_union G hd01] at hL
  omega

private lemma lowTwoCap_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    lowTwoCap G A ⊆ lowTwoCap G B := by
  intro z hz
  rcases Finset.mem_filter.mp hz with ⟨hz2, hpos⟩
  refine Finset.mem_filter.mpr ⟨hz2, lt_of_lt_of_le hpos ?_⟩
  exact Finset.card_le_card fun u hu =>
    Finset.mem_filter.mpr ⟨hAB (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩

private lemma disjoint_union_lowTwoCap {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hminG : IsMinimalErdosGyarfasCounterexample G)
    {A B : Finset (Fin n)} (hA : A ⊆ lowDegOne G) (hB : B ⊆ lowDegOne G)
    (hdisj : Disjoint A B) :
    Disjoint (A ∪ lowTwoCap G A) (B ∪ lowTwoCap G B) := by
  have hp := minimal_counterexample_partition_props hminG
  have hd012 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd12 : Disjoint (lowDegOne G) (lowDegTwo G) :=
    Finset.disjoint_of_subset_left Finset.subset_union_right hd012
  refine Finset.disjoint_left.mpr fun w hwA hwB => ?_
  rcases Finset.mem_union.mp hwA with h1 | h2 <;> rcases Finset.mem_union.mp hwB with h3 | h4
  · exact Finset.disjoint_left.mp hdisj h1 h3
  · exact Finset.disjoint_left.mp hd12 (hA h1) (Finset.mem_filter.mp h4).1
  · exact Finset.disjoint_left.mp hd12 (hB h3) (Finset.mem_filter.mp h2).1
  · rcases Finset.mem_filter.mp h2 with ⟨hw2, hposA⟩
    rcases Finset.mem_filter.mp h4 with ⟨_, hposB⟩
    have hle1 := lowDegTwo_degIn_lowDegOne_le_one hminG hw2
    have hAB_sub : A ∪ B ⊆ lowDegOne G := Finset.union_subset hA hB
    have hle_AB : degIn G A w + degIn G B w ≤ degIn G (lowDegOne G) w := by
      rw [← degIn_disjoint_union G hdisj w]
      exact Finset.card_le_card fun u hu =>
        Finset.mem_filter.mpr ⟨hAB_sub (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
    omega

/-! ## Maximal nodup chain engine inside `S ⊆ L₁` -/

private noncomputable def extendChain {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → Fin n → Finset (Fin n) → List (Fin n)
  | 0, cur, _ => [cur]
  | fuel + 1, cur, rem =>
    if h : (rem.filter (G.Adj cur)).Nonempty then
      cur :: extendChain G fuel h.choose (rem.erase h.choose)
    else
      [cur]

private lemma extendChain_ne_nil {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (fuel : ℕ) (cur : Fin n) (rem : Finset (Fin n)), extendChain G fuel cur rem ≠ []
  | 0, _, _ => List.cons_ne_nil _ _
  | _ + 1, _, _ => by
    dsimp [extendChain]
    split_ifs <;> simp

private lemma extendChain_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (fuel : ℕ) (cur : Fin n) (rem : Finset (Fin n)),
      cur ∉ rem → rem.card ≤ fuel →
      let P := extendChain G fuel cur rem
      let hne := extendChain_ne_nil G fuel cur rem
      (∃ tl, P = cur :: tl) ∧
      P.Nodup ∧
      P.toFinset ⊆ insert cur rem ∧
      IsWalkList G P ∧
      (∀ z ∈ insert cur rem, G.Adj (P.getLast hne) z → z ∈ P)
  | 0, cur, rem, _, hle => by
    have hrem : rem = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    subst hrem
    refine ⟨⟨[], rfl⟩, List.nodup_singleton cur, by simp [extendChain], trivial, ?_⟩
    intro z hz _
    simp only [Finset.insert_empty, Finset.mem_singleton] at hz
    subst hz
    exact List.mem_singleton_self _
  | fuel + 1, cur, rem, hnot, hle => by
    by_cases h : (rem.filter (G.Adj cur)).Nonempty
    · let nxt := h.choose
      have hnxt_f : nxt ∈ rem.filter (G.Adj cur) := h.choose_spec
      have hnxt_rem : nxt ∈ rem := (Finset.mem_filter.mp hnxt_f).1
      have hadj : G.Adj cur nxt := (Finset.mem_filter.mp hnxt_f).2
      let rem' := rem.erase nxt
      have hnxt_not : nxt ∉ rem' := Finset.notMem_erase nxt rem
      have hcard' : rem'.card ≤ fuel := by
        dsimp [rem']
        rw [Finset.card_erase_of_mem hnxt_rem]
        have hpos : 1 ≤ rem.card := Finset.card_pos.mpr ⟨nxt, hnxt_rem⟩
        omega
      rcases extendChain_spec G fuel nxt rem' hnxt_not hcard' with
        ⟨⟨tl', hP'_eq⟩, hnd', hsub', hwalk', hlast'⟩
      have hP_eq : extendChain G (fuel + 1) cur rem = cur :: extendChain G fuel nxt rem' := by
        dsimp [extendChain]
        split_ifs
        rfl
      have hins_rem : insert nxt rem' = rem := Finset.insert_erase hnxt_rem
      rw [hins_rem] at hsub' hlast'
      refine ⟨⟨extendChain G fuel nxt rem', hP_eq⟩, ?_, ?_, ?_, ?_⟩
      · rw [hP_eq, List.nodup_cons]
        refine ⟨fun hmem => hnot ?_, hnd'⟩
        exact hsub' (List.mem_toFinset.mpr hmem)
      · intro w hw
        rw [hP_eq, List.toFinset_cons] at hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hsub' hw')
      · rw [hP_eq, hP'_eq]
        exact ⟨hadj, hP'_eq ▸ hwalk'⟩
      · intro z hz hadj_z
        have hgl : (extendChain G (fuel + 1) cur rem).getLast
            (extendChain_ne_nil G (fuel + 1) cur rem) =
            (extendChain G fuel nxt rem').getLast (extendChain_ne_nil G fuel nxt rem') := by
          simp_rw [hP_eq]
          exact List.getLast_cons (extendChain_ne_nil G fuel nxt rem')
        rw [hgl] at hadj_z
        rw [hP_eq]
        rcases Finset.mem_insert.mp hz with rfl | hz_rem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hlast' z hz_rem hadj_z)
    · have hP_eq : extendChain G (fuel + 1) cur rem = [cur] := by
        dsimp [extendChain]; simp only [h, ↓reduceDIte]
      refine ⟨⟨[], hP_eq⟩, ?_, ?_, ?_, ?_⟩
      · rw [hP_eq]; exact List.nodup_singleton cur
      · rw [hP_eq]; simp
      · rw [hP_eq]; trivial
      · intro z hz hadj_z
        have hgl : (extendChain G (fuel + 1) cur rem).getLast
            (extendChain_ne_nil G (fuel + 1) cur rem) = cur := by
          simp_rw [hP_eq]; rfl
        rw [hgl] at hadj_z
        rw [hP_eq]
        rcases Finset.mem_insert.mp hz with rfl | hz_rem
        · exact List.mem_singleton_self _
        · exact False.elim (h ⟨z, Finset.mem_filter.mpr ⟨hz_rem, hadj_z⟩⟩)

private lemma exists_maximal_chain {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : Finset (Fin n)} {u₀ : Fin n} (hu₀ : u₀ ∈ S) :
    ∃ tl : List (Fin n),
      (u₀ :: tl).Nodup ∧
      (u₀ :: tl).toFinset ⊆ S ∧
      IsWalkList G (u₀ :: tl) ∧
      (∀ z ∈ S, G.Adj ((u₀ :: tl).getLast (List.cons_ne_nil u₀ tl)) z → z ∈ (u₀ :: tl)) := by
  rcases extendChain_spec G S.card u₀ (S.erase u₀) (Finset.notMem_erase u₀ S) Finset.card_erase_le
    with ⟨⟨tl, hP_eq⟩, hnd, hsub, hwalk, hlast⟩
  rw [Finset.insert_erase hu₀] at hsub hlast
  refine ⟨tl, hP_eq ▸ hnd, hP_eq ▸ hsub, hP_eq ▸ hwalk, ?_⟩
  intro z hz hadj
  have hgl : (extendChain G S.card u₀ (S.erase u₀)).getLast
      (extendChain_ne_nil G S.card u₀ (S.erase u₀)) =
      (u₀ :: tl).getLast (List.cons_ne_nil u₀ tl) := by
    simp_rw [hP_eq]
  exact hP_eq ▸ hlast z hz (hgl ▸ hadj)

private lemma walkList_head_deg_ge_one {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {a b : Fin n} {rest : List (Fin n)} (hwalk : IsWalkList G (a :: b :: rest)) :
    1 ≤ degIn G (a :: b :: rest).toFinset a :=
  Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self), hwalk.1⟩⟩

private lemma walkList_last_deg_ge_one {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    ∀ (a b : Fin n) (rest : List (Fin n)),
      IsWalkList G (a :: b :: rest) →
      1 ≤ degIn G (a :: b :: rest).toFinset
        ((a :: b :: rest).getLast (List.cons_ne_nil _ _))
  | a, b, [], hwalk =>
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr List.mem_cons_self, hwalk.1.symm⟩⟩
  | a, b, c :: rest, hwalk => by
    have hih := walkList_last_deg_ge_one b c rest hwalk.2
    have hgl : (a :: b :: c :: rest).getLast (List.cons_ne_nil _ _) =
        (b :: c :: rest).getLast (List.cons_ne_nil _ _) :=
      List.getLast_cons (List.cons_ne_nil _ _)
    rw [hgl]
    refine le_trans hih (Finset.card_le_card fun w hw => ?_)
    rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
    rw [List.toFinset_cons]
    exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hwS, hadj⟩

private lemma walkList_internal_deg_ge_two {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] :
    ∀ (L : List (Fin n)) (hne : L ≠ []), L.Nodup → IsWalkList G L →
      ∀ w ∈ L, w ≠ L.head hne → w ≠ L.getLast hne →
        2 ≤ degIn G L.toFinset w
  | [], hne, _, _, _, _, _, _ => False.elim (hne rfl)
  | [_], _, _, _, w, hw, hwh, _ => by
    rw [List.mem_singleton] at hw; exact False.elim (hwh hw)
  | [_, _], _, _, _, w, hw, hwh, hwl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact False.elim (hwh rfl)
    · exact False.elim (hwl rfl)
  | a :: b :: c :: rest, _, hnd, hwalk, w, hw, hwh, hwl => by
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd'⟩
    have hac : a ≠ c := fun h => ha_not (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact False.elim (hwh rfl)
    · rcases List.mem_cons.mp hw' with hwb | hw''
      · subst w
        have hsub : ({a, c} : Finset (Fin n)) ⊆
            (a :: b :: c :: rest).toFinset.filter (G.Adj b) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr List.mem_cons_self, hwalk.1.symm⟩
          · exact Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
               hwalk.2.1⟩
        have hc2 : ({a, c} : Finset (Fin n)).card = 2 := Finset.card_pair hac
        rw [← hc2]
        exact Finset.card_le_card hsub
      · have hne' : b :: c :: rest ≠ [] := List.cons_ne_nil _ _
        have hwb : w ≠ b := fun h => by
          rcases List.nodup_cons.mp hnd' with ⟨hb_not, _⟩
          exact hb_not (h ▸ hw'')
        have hgl : (a :: b :: c :: rest).getLast (List.cons_ne_nil _ _) =
            (b :: c :: rest).getLast hne' := List.getLast_cons hne'
        rw [hgl] at hwl
        have hih := walkList_internal_deg_ge_two (b :: c :: rest) hne' hnd' hwalk.2
          w (List.mem_cons_of_mem _ hw'') hwb hwl
        refine le_trans hih (Finset.card_le_card fun z hz => ?_)
        rcases Finset.mem_filter.mp hz with ⟨hzS, hadj⟩
        rw [List.toFinset_cons]
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hzS, hadj⟩

private def walkOfWalkList {V : Type*} {G : SimpleGraph V} :
    (u : V) → (tl : List V) → (last : V) →
    IsWalkList G (u :: tl) →
    (u :: tl).getLast (List.cons_ne_nil u tl) = last →
    G.Walk u last
  | u, [], last, _, hlast =>
    SimpleGraph.Walk.nil.copy rfl (by simpa using hlast)
  | u, v :: rest, last, hwalk, hlast =>
    SimpleGraph.Walk.cons hwalk.1
      (walkOfWalkList v rest last hwalk.2 (by simpa using hlast))

private lemma walkOfWalkList_spec {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (tl : List V) (last : V)
      (hwalk : IsWalkList G (u :: tl))
      (hlast : (u :: tl).getLast (List.cons_ne_nil u tl) = last),
      (walkOfWalkList u tl last hwalk hlast).length = tl.length ∧
      (walkOfWalkList u tl last hwalk hlast).support = u :: tl
  | u, [], last, hwalk, hlast => by
    have heq : u = last := by simpa using hlast
    subst heq
    exact ⟨rfl, rfl⟩
  | u, v :: rest, last, hwalk, hlast => by
    rcases walkOfWalkList_spec v rest last hwalk.2 (by simpa using hlast) with ⟨hlen, hsup⟩
    dsimp [walkOfWalkList]
    exact ⟨by simp [hlen], by simp [hsup]⟩
/-! ## `L₁`-closed subsets and path-component peeling -/

private def IsLowOneClosed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Prop :=
  S ⊆ lowDegOne G ∧ ∀ u ∈ S, ∀ v ∈ lowDegOne G, G.Adj u v → v ∈ S

private lemma degIn_eq_lowDegOne_of_closed {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {S : Finset (Fin n)} (hS : IsLowOneClosed G S)
    {u : Fin n} (hu : u ∈ S) :
    degIn G S u = degIn G (lowDegOne G) u := by
  dsimp [degIn]
  congr 1
  ext v
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hv, hadj⟩ => ⟨hS.1 hv, hadj⟩, fun ⟨hv, hadj⟩ => ⟨hS.2 u hu v hv hadj, hadj⟩⟩

private lemma sdiff_closed_of_no_cross {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S C : Finset (Fin n)} (hS : IsLowOneClosed G S)
    (hno_cross : ∀ u ∈ C, degIn G (S \ C) u = 0) :
    IsLowOneClosed G (S \ C) := by
  refine ⟨Finset.Subset.trans Finset.sdiff_subset hS.1, fun u hu v hv hadj => ?_⟩
  rcases Finset.mem_sdiff.mp hu with ⟨huS, _⟩
  have hvS : v ∈ S := hS.2 u huS v hv hadj
  refine Finset.mem_sdiff.mpr ⟨hvS, fun hvC => ?_⟩
  have hpos : 0 < degIn G (S \ C) v :=
    Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hadj.symm⟩⟩
  have h0 := hno_cross v hvC
  omega

private lemma peel_path_component {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hminG : IsMinimalErdosGyarfasCounterexample G)
    {S : Finset (Fin n)} (hS : IsLowOneClosed G S)
    {u₀ : Fin n} (hu₀ : u₀ ∈ S) (hdeg₀ : degIn G S u₀ ≤ 1) :
    ∃ (C : Finset (Fin n)) (blks : List (SubdivBlock G (highDegVerts G) 4)),
      C.Nonempty ∧ C ⊆ S ∧
      (∀ u ∈ C, degIn G (S \ C) u = 0) ∧
      (∀ b ∈ blks, ∀ w ∈ b.intern, w ∈ C ∪ lowTwoCap G C) ∧
      blks.Pairwise (fun b₁ b₂ => List.Disjoint b₁.intern b₂.intern) ∧
      C.card ≤ 3 * blks.length + ∑ u ∈ C, degIn G (lowDegZero G) u := by
  have hp := minimal_counterexample_partition_props hminG
  have hno4 := hp.2.1
  have hd012 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd12 : Disjoint (lowDegOne G) (lowDegTwo G) :=
    Finset.disjoint_of_subset_left Finset.subset_union_right hd012
  rcases exists_maximal_chain G hu₀ with ⟨tl, hndP, hsubP, hwalkP, hlastP⟩
  have hdegS_le2 : ∀ w ∈ S, degIn G S w ≤ 2 := fun w hw => by
    have hsp := lowDegOne_degIn_split hminG (hS.1 hw)
    rw [degIn_eq_lowDegOne_of_closed hS hw]; omega
  match tl with
  | [] =>
    let C : Finset (Fin n) := {u₀}
    have hC_def : ([u₀] : List (Fin n)).toFinset = C := by simp [C]
    rw [hC_def] at hsubP
    have hC_ne : C.Nonempty := ⟨u₀, Finset.mem_singleton_self u₀⟩
    have hno_cross : ∀ u ∈ C, degIn G (S \ C) u = 0 := by
      intro u hu
      have hu_eq : u = u₀ := Finset.mem_singleton.mp hu
      subst u
      dsimp [degIn]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz hadj
      rcases Finset.mem_sdiff.mp hz with ⟨hzS, hz_notC⟩
      have hmem := hlastP z hzS hadj
      rw [List.mem_singleton] at hmem
      exact hz_notC (hmem ▸ Finset.mem_singleton_self u₀)
    have hC_deg0 : degIn G C u₀ = 0 := by
      dsimp [C, degIn]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz hadj
      rw [Finset.mem_singleton] at hz; subst hz
      exact G.ne_of_adj hadj rfl
    have hsplit_u₀ : degIn G S u₀ = degIn G C u₀ + degIn G (S \ C) u₀ := by
      have hu : C ∪ (S \ C) = S := Finset.union_sdiff_of_subset hsubP
      rw [← degIn_disjoint_union G Finset.disjoint_sdiff u₀, hu]
    have hS_deg0 : degIn G S u₀ = 0 := by
      have h2 := hno_cross u₀ (Finset.mem_singleton_self u₀)
      omega
    have hL1_deg0 : degIn G (lowDegOne G) u₀ = 0 := by
      rw [← degIn_eq_lowDegOne_of_closed hS hu₀]; exact hS_deg0
    have hsp0 := lowDegOne_degIn_split hminG (hS.1 hu₀)
    by_cases h0_pos : 1 ≤ degIn G (lowDegZero G) u₀
    · refine ⟨C, [], hC_ne, hsubP, hno_cross,
        fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil, ?_⟩
      dsimp [C]
      rw [Finset.card_singleton, Finset.sum_singleton]
      omega
    · have h2_eq : ((lowDegTwo G).filter (G.Adj u₀)).card = 2 := by
        change degIn G (lowDegTwo G) u₀ = 2; omega
      rcases Finset.card_eq_two.mp h2_eq with ⟨z₁, z₂, hz12, hpair⟩
      have hz1_f : z₁ ∈ (lowDegTwo G).filter (G.Adj u₀) := by
        rw [hpair]; exact Finset.mem_insert_self _ _
      have hz2_f : z₂ ∈ (lowDegTwo G).filter (G.Adj u₀) := by
        rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_filter.mp hz1_f with ⟨hz1_2, hadj1⟩
      rcases Finset.mem_filter.mp hz2_f with ⟨hz2_2, hadj2⟩
      let Q : List (Fin n) := [z₁, u₀, z₂]
      have hu₀_not2 : u₀ ∉ lowDegTwo G := Finset.disjoint_left.mp hd12 (hS.1 hu₀)
      have hQ_nd : Q.Nodup := by
        simp only [Q, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil]
        refine ⟨⟨fun h => hu₀_not2 (h ▸ hz1_2), hz12⟩, fun h => hu₀_not2 (h ▸ hz2_2),
          not_false, trivial⟩
      have hQ_walk : IsWalkList G Q := ⟨hadj1.symm, hadj2, trivial⟩
      have hz1_cap : z₁ ∈ lowTwoCap G C := Finset.mem_filter.mpr ⟨hz1_2, Finset.card_pos.mpr
        ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self u₀, hadj1.symm⟩⟩⟩
      have hz2_cap : z₂ ∈ lowTwoCap G C := Finset.mem_filter.mpr ⟨hz2_2, Finset.card_pos.mpr
        ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self u₀, hadj2.symm⟩⟩⟩
      have hQ_cap : ∀ w ∈ Q, w ∈ C ∪ lowTwoCap G C := by
        intro w hw
        simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hw1 | hw2 | hw3
        · exact hw1 ▸ Finset.mem_union_right _ hz1_cap
        · exact hw2 ▸ Finset.mem_union_left _ (Finset.mem_singleton_self u₀)
        · exact hw3 ▸ Finset.mem_union_right _ hz2_cap
      have hQ_mem12 : ∀ w ∈ Q, w ∈ lowDegOne G ∪ lowDegTwo G := by
        intro w hw
        rcases Finset.mem_union.mp (hQ_cap w hw) with hwC | hw2
        · exact Finset.mem_union_left _ (hS.1 (hsubP hwC))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp hw2).1
      rcases sliceTriples_spec hno4 Q hQ_nd hQ_walk hQ_mem12 with ⟨hlen, hin, hpair_b⟩
      refine ⟨C, sliceTriples G hno4 Q, hC_ne, hsubP, hno_cross,
        fun b hb w hw => hQ_cap w (hin b hb w hw), hpair_b, ?_⟩
      dsimp [C]
      rw [Finset.card_singleton, hlen]
      change 1 ≤ 3 * (3 / 3) + _
      omega
  | v₁ :: rest =>
    let P := u₀ :: v₁ :: rest
    have hneP : P ≠ [] := List.cons_ne_nil _ _
    let C := P.toFinset
    let last := P.getLast hneP
    have hC_card : C.card = P.length := List.toFinset_card_of_nodup hndP
    have hu₀_memC : u₀ ∈ C := List.mem_toFinset.mpr List.mem_cons_self
    have hC_ne : C.Nonempty := ⟨u₀, hu₀_memC⟩
    have hlast_memP : last ∈ P := List.getLast_mem hneP
    have hlast_memC : last ∈ C := List.mem_toFinset.mpr hlast_memP
    have hsplit_C : ∀ w ∈ C, degIn G S w = degIn G C w + degIn G (S \ C) w := fun w _ => by
      have hu : C ∪ (S \ C) = S := Finset.union_sdiff_of_subset hsubP
      rw [← degIn_disjoint_union G Finset.disjoint_sdiff w, hu]
    have hu₀_ne_last : u₀ ≠ last := by
      dsimp [last, P]
      rcases List.nodup_cons.mp hndP with ⟨hu₀_not, _⟩
      exact fun h => hu₀_not (h ▸ List.getLast_mem (List.cons_ne_nil v₁ rest))
    have hdegC_u₀ : degIn G C u₀ = 1 ∧ degIn G (S \ C) u₀ = 0 := by
      have hge1 : 1 ≤ degIn G C u₀ := walkList_head_deg_ge_one hwalkP
      have hsp := hsplit_C u₀ hu₀_memC
      omega
    have hdeg_sc_last : degIn G (S \ C) last = 0 := by
      dsimp [degIn]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz hadj
      rcases Finset.mem_sdiff.mp hz with ⟨hzS, hz_notC⟩
      exact hz_notC (List.mem_toFinset.mpr (hlastP z hzS hadj))
    have hdegC_last_ge1 : 1 ≤ degIn G C last := walkList_last_deg_ge_one u₀ v₁ rest hwalkP
    have hdegC_last_le2 : degIn G C last ≤ 2 := by
      have hsp := hsplit_C last hlast_memC
      have hle := hdegS_le2 last (hsubP hlast_memC)
      omega
    have hint_deg : ∀ w ∈ C, w ≠ u₀ → w ≠ last →
        degIn G C w = 2 ∧ degIn G (S \ C) w = 0 := by
      intro w hwC hwu hwl
      have hwP : w ∈ P := List.mem_toFinset.mp hwC
      have hge2 : 2 ≤ degIn G C w :=
        walkList_internal_deg_ge_two P hneP hndP hwalkP w hwP hwu hwl
      have hsp := hsplit_C w hwC
      have hle := hdegS_le2 w (hsubP hwC)
      exact ⟨by omega, by omega⟩
    have hno_cross : ∀ u ∈ C, degIn G (S \ C) u = 0 := by
      intro u huC
      by_cases h1 : u = u₀
      · exact h1 ▸ hdegC_u₀.2
      · by_cases h2 : u = last
        · exact h2 ▸ hdeg_sc_last
        · exact (hint_deg u huC h1 h2).2
    have hdegC_last : degIn G C last = 1 := by
      have hev := twiceEdgesIn_even G C
      dsimp [twiceEdgesIn] at hev
      rw [← Finset.add_sum_erase C _ hu₀_memC] at hev
      have hlast_er : last ∈ C.erase u₀ :=
        Finset.mem_erase.mpr ⟨hu₀_ne_last.symm, hlast_memC⟩
      rw [← Finset.add_sum_erase (C.erase u₀) _ hlast_er] at hev
      have hrest2 : ∑ x ∈ (C.erase u₀).erase last, degIn G C x =
          2 * ((C.erase u₀).erase last).card := by
        calc ∑ x ∈ (C.erase u₀).erase last, degIn G C x
            = ∑ _x ∈ (C.erase u₀).erase last, 2 := by
              refine Finset.sum_congr rfl fun x hx => ?_
              rcases Finset.mem_erase.mp hx with ⟨hxl, hx1⟩
              rcases Finset.mem_erase.mp hx1 with ⟨hxu, hxC⟩
              exact (hint_deg x hxC hxu hxl).1
          _ = 2 * ((C.erase u₀).erase last).card := by simp [mul_comm]
      rw [hrest2, hdegC_u₀.1] at hev
      rcases hev with ⟨m, hm⟩
      omega
    have hL1_u₀ : degIn G (lowDegOne G) u₀ = 1 := by
      rw [← degIn_eq_lowDegOne_of_closed hS hu₀, hsplit_C u₀ hu₀_memC, hdegC_u₀.1, hdegC_u₀.2]
    have hL1_last : degIn G (lowDegOne G) last = 1 := by
      rw [← degIn_eq_lowDegOne_of_closed hS (hsubP hlast_memC),
        hsplit_C last hlast_memC, hdegC_last, hdeg_sc_last]
    have hsp_u₀ := lowDegOne_degIn_split hminG (hS.1 hu₀)
    have hsp_last := lowDegOne_degIn_split hminG (hS.1 (hsubP hlast_memC))
    let fL := (lowDegTwo G).filter (G.Adj u₀)
    let fR := (lowDegTwo G).filter (G.Adj last)
    let leftCap : List (Fin n) := if h : fL.Nonempty then [h.choose] else []
    let rightCap : List (Fin n) := if h : fR.Nonempty then [h.choose] else []
    have hL_len : leftCap.length + degIn G (lowDegZero G) u₀ = 1 := by
      dsimp [leftCap]
      split_ifs with hL
      · have hpos : 0 < degIn G (lowDegTwo G) u₀ := Finset.card_pos.mpr hL
        simp only [List.length_singleton]; omega
      · have hzero : degIn G (lowDegTwo G) u₀ = 0 := by
          dsimp [degIn]
          exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hL)
        simp only [List.length_nil]; omega
    have hR_len : rightCap.length + degIn G (lowDegZero G) last = 1 := by
      dsimp [rightCap]
      split_ifs with hR
      · have hpos : 0 < degIn G (lowDegTwo G) last := Finset.card_pos.mpr hR
        simp only [List.length_singleton]; omega
      · have hzero : degIn G (lowDegTwo G) last = 0 := by
          dsimp [degIn]
          exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hR)
        simp only [List.length_nil]; omega
    let Q := leftCap ++ (P ++ rightCap)
    have hPR_walk : IsWalkList G (P ++ rightCap) := by
      dsimp [rightCap]
      split_ifs with hR
      · have hch := Finset.mem_filter.mp hR.choose_spec
        exact isWalkList_append_singleton P hneP hR.choose hwalkP hch.2
      · simpa using hwalkP
    have hQ_walk : IsWalkList G Q := by
      dsimp [Q, leftCap]
      split_ifs with hL
      · have hch := Finset.mem_filter.mp hL.choose_spec
        have hPR_eq : P ++ rightCap = u₀ :: ((v₁ :: rest) ++ rightCap) := rfl
        rw [List.singleton_append, hPR_eq]
        exact ⟨hch.2.symm, hPR_walk⟩
      · simpa using hPR_walk
    have hL_mem : ∀ z ∈ leftCap, z ∈ lowTwoCap G C ∧ G.Adj u₀ z := by
      intro z hz; dsimp [leftCap] at hz
      split_ifs at hz with hL
      · rw [List.mem_singleton] at hz; subst hz
        rcases Finset.mem_filter.mp hL.choose_spec with ⟨hz2, hadj⟩
        refine ⟨Finset.mem_filter.mpr ⟨hz2, Finset.card_pos.mpr
          ⟨u₀, Finset.mem_filter.mpr ⟨hu₀_memC, hadj.symm⟩⟩⟩, hadj⟩
      · exact False.elim (List.not_mem_nil hz)
    have hR_mem : ∀ z ∈ rightCap, z ∈ lowTwoCap G C ∧ G.Adj last z := by
      intro z hz; dsimp [rightCap] at hz
      split_ifs at hz with hR
      · rw [List.mem_singleton] at hz; subst hz
        rcases Finset.mem_filter.mp hR.choose_spec with ⟨hz2, hadj⟩
        refine ⟨Finset.mem_filter.mpr ⟨hz2, Finset.card_pos.mpr
          ⟨last, Finset.mem_filter.mpr ⟨hlast_memC, hadj.symm⟩⟩⟩, hadj⟩
      · exact False.elim (List.not_mem_nil hz)
    have hL_nd : leftCap.Nodup := by
      dsimp [leftCap]; split_ifs <;> simp
    have hR_nd : rightCap.Nodup := by
      dsimp [rightCap]; split_ifs <;> simp
    have hPR_nd : (P ++ rightCap).Nodup := by
      rw [List.nodup_append']
      refine ⟨hndP, hR_nd, fun w hwP hwR => ?_⟩
      have hw1 : w ∈ lowDegOne G := hS.1 (hsubP (List.mem_toFinset.mpr hwP))
      have hw2 : w ∈ lowDegTwo G := (Finset.mem_filter.mp (hR_mem w hwR).1).1
      exact Finset.disjoint_left.mp hd12 hw1 hw2
    have hQ_nd : Q.Nodup := by
      dsimp [Q]
      rw [List.nodup_append']
      refine ⟨hL_nd, hPR_nd, fun z hzL hzPR => ?_⟩
      rcases hL_mem z hzL with ⟨hz_cap, hadj_u₀⟩
      have hz2 : z ∈ lowDegTwo G := (Finset.mem_filter.mp hz_cap).1
      rcases List.mem_append.mp hzPR with hzP | hzR
      · have hz1 : z ∈ lowDegOne G := hS.1 (hsubP (List.mem_toFinset.mpr hzP))
        exact Finset.disjoint_left.mp hd12 hz1 hz2
      · have hadj_last : G.Adj last z := (hR_mem z hzR).2
        have hle1 := lowDegTwo_degIn_lowDegOne_le_one hminG hz2
        have hsub_pair : ({u₀, last} : Finset (Fin n)) ⊆ (lowDegOne G).filter (G.Adj z) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hS.1 hu₀, hadj_u₀.symm⟩
          · exact Finset.mem_filter.mpr ⟨hS.1 (hsubP hlast_memC), hadj_last.symm⟩
        have hc2 : ({u₀, last} : Finset (Fin n)).card = 2 := Finset.card_pair hu₀_ne_last
        have hge2 := Finset.card_le_card hsub_pair
        rw [hc2] at hge2
        change 2 ≤ degIn G (lowDegOne G) z at hge2
        omega
    have hQ_cap : ∀ w ∈ Q, w ∈ C ∪ lowTwoCap G C := by
      intro w hw
      dsimp [Q] at hw
      rcases List.mem_append.mp hw with hwL | hwPR
      · exact Finset.mem_union_right _ (hL_mem w hwL).1
      · rcases List.mem_append.mp hwPR with hwP | hwR
        · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hwP)
        · exact Finset.mem_union_right _ (hR_mem w hwR).1
    have hQ_mem12 : ∀ w ∈ Q, w ∈ lowDegOne G ∪ lowDegTwo G := by
      intro w hw
      rcases Finset.mem_union.mp (hQ_cap w hw) with hwC | hw2
      · exact Finset.mem_union_left _ (hS.1 (hsubP hwC))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mp hw2).1
    rcases sliceTriples_spec hno4 Q hQ_nd hQ_walk hQ_mem12 with ⟨hlen, hin, hpair_b⟩
    have hsum_ge : degIn G (lowDegZero G) u₀ + degIn G (lowDegZero G) last ≤
        ∑ u ∈ C, degIn G (lowDegZero G) u := by
      have hsub_pair : ({u₀, last} : Finset (Fin n)) ⊆ C := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hu₀_memC
        · exact hlast_memC
      have hpair_sum : ∑ u ∈ ({u₀, last} : Finset (Fin n)), degIn G (lowDegZero G) u =
          degIn G (lowDegZero G) u₀ + degIn G (lowDegZero G) last :=
        Finset.sum_pair hu₀_ne_last
      rw [← hpair_sum]
      exact Finset.sum_le_sum_of_subset hsub_pair
    have hQ_len : Q.length = C.card + leftCap.length + rightCap.length := by
      dsimp [Q]; rw [List.length_append, List.length_append, hC_card]; ring
    refine ⟨C, sliceTriples G hno4 Q, hC_ne, hsubP, hno_cross,
      fun b hb w hw => hQ_cap w (hin b hb w hw), hpair_b, ?_⟩
    rw [hlen, hQ_len]
    omega
/-! ## Cycle-component peeling, `C₃`/`C₄`/`C₈` exclusion, and `C₅` `(H₄, H₅)` classification -/

private lemma isolated_lowOne_cycle_degIn_low_outside_zero {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G)
    {C : Finset (Fin n)} (hC_sub : C ⊆ lowDegOne G)
    (hC_deg2 : ∀ u ∈ C, degIn G C u = 2)
    {w : Fin n} (hwL : w ∈ lowDegVerts G) (hw_notC : w ∉ C) :
    degIn G C w = 0 := by
  have hp := minimal_counterexample_partition_props hminG
  have hp1 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC_L : C ⊆ lowDegVerts G :=
    Finset.Subset.trans hC_sub (fun u hu => (Finset.mem_filter.mp hu).1)
  dsimp [degIn]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u huC hadj
  have hsplit_L : degIn G (lowDegVerts G) u =
      degIn G C u + degIn G (lowDegVerts G \ C) u := by
    have hu_un : C ∪ (lowDegVerts G \ C) = lowDegVerts G :=
      Finset.union_sdiff_of_subset hC_L
    rw [← degIn_disjoint_union G Finset.disjoint_sdiff u, hu_un]
  have hL2 : degIn G (lowDegVerts G) u = 2 := (hp1 u (hC_sub huC)).1
  have hC2 : degIn G C u = 2 := hC_deg2 u huC
  have hpos : 1 ≤ degIn G (lowDegVerts G \ C) u :=
    Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwL, hw_notC⟩, hadj.symm⟩⟩
  omega

private lemma pentagon_rotated_decomp {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hminG : IsMinimalErdosGyarfasCounterexample G)
    {C : Finset (Fin n)} (hC_sub : C ⊆ lowDegOne G)
    {v₀ v₁ v₂ v₃ v₄ a : Fin n}
    (hnd : ([v₀, v₁, v₂, v₃, v₄] : List (Fin n)).Nodup)
    (hC_eq : ([v₀, v₁, v₂, v₃, v₄] : List (Fin n)).toFinset = C)
    (ha23 : G.Adj v₂ v₃) (ha34 : G.Adj v₃ v₄)
    (ha_H4 : a ∈ highDegFour G) (hav0 : G.Adj a v₀) (hav1 : G.Adj a v₁) :
    ∃ (blkH : SubdivBlock G (highDegVerts G) 4)
      (optHFive : List (SubdivBlock G (highDegGeFive G) 4))
      (q₅₄ q₅₅ : ℕ),
      q₅₄ + q₅₅ = 1 ∧
      C.card = 5 * q₅₄ + 5 * q₅₅ ∧
      optHFive.length = q₅₅ ∧
      (∀ w ∈ blkH.intern, w ∈ C) ∧
      (∀ b ∈ optHFive, ∀ w ∈ b.intern, w ∈ C) ∧
      optHFive.Pairwise (fun b₁ b₂ => List.Disjoint b₁.intern b₂.intern) ∧
      3 * q₅₄ + 2 * q₅₅ ≤ ∑ u ∈ C, degIn G (highDegFour G) u := by
  have hp := minimal_counterexample_partition_props hminG
  have hno4 := hp.2.1
  have hH45_union := hp.2.2.2.2.2.2.2.2.1
  have hH4_sub : highDegFour G ⊆ highDegVerts G := by
    rw [← hH45_union]; exact Finset.subset_union_left
  have hH5_sub : highDegGeFive G ⊆ highDegVerts G := by
    rw [← hH45_union]; exact Finset.subset_union_right
  have memC : ∀ {w : Fin n}, w ∈ ([v₀, v₁, v₂, v₃, v₄] : List (Fin n)) → w ∈ C :=
    fun hw => hC_eq ▸ List.mem_toFinset.mpr hw
  have hv0_C : v₀ ∈ C := memC (by simp)
  have hv1_C : v₁ ∈ C := memC (by simp)
  have hv2_C : v₂ ∈ C := memC (by simp)
  have hv3_C : v₃ ∈ C := memC (by simp)
  have hv4_C : v₄ ∈ C := memC (by simp)
  have hv2_12 : v₂ ∈ lowDegOne G ∪ lowDegTwo G := Finset.mem_union_left _ (hC_sub hv2_C)
  have hv3_12 : v₃ ∈ lowDegOne G ∪ lowDegTwo G := Finset.mem_union_left _ (hC_sub hv3_C)
  have hv4_12 : v₄ ∈ lowDegOne G ∪ lowDegTwo G := Finset.mem_union_left _ (hC_sub hv4_C)
  rcases someHighNeighbor_spec hv2_12 with ⟨hv2_L, hc2_H, hac2⟩
  rcases someHighNeighbor_spec hv3_12 with ⟨hv3_L, _, _⟩
  rcases someHighNeighbor_spec hv4_12 with ⟨hv4_L, hc4_H, hac4⟩
  have hv24_ne : v₂ ≠ v₄ := by
    rcases List.nodup_cons.mp hnd with ⟨_, h1⟩
    rcases List.nodup_cons.mp h1 with ⟨_, h2⟩
    rcases List.nodup_cons.mp h2 with ⟨hv2_not, _⟩
    exact fun h => hv2_not (by simp [h])
  let blkH : SubdivBlock G (highDegVerts G) 4 :=
    mkFourSubdivBlock_of_low_triple hno4 (Finset.Subset.refl _)
      hc2_H hc4_H hv2_L hv3_L hv4_L hv24_ne hac2.symm ha23 ha34 hac4
  have hblkH_in : ∀ w ∈ blkH.intern, w ∈ C := by
    intro w hw
    change w ∈ [v₂, v₃, v₄] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hv2_C
    · exact hv3_C
    · exact hv4_C
  have hC_card5 : C.card = 5 := by
    rw [← hC_eq, List.toFinset_card_of_nodup hnd]; rfl
  have hsum_eq : ∑ u ∈ C, degIn G (highDegFour G) u =
      degIn G (highDegFour G) v₀ + degIn G (highDegFour G) v₁ +
      degIn G (highDegFour G) v₂ + degIn G (highDegFour G) v₃ +
      degIn G (highDegFour G) v₄ := by
    rw [← hC_eq, sum_toFinset_of_nodup _ hnd]
    simp [Nat.add_assoc]
  have hd_v0 : 1 ≤ degIn G (highDegFour G) v₀ :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha_H4, hav0.symm⟩⟩
  have hd_v1 : 1 ≤ degIn G (highDegFour G) v₁ :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha_H4, hav1.symm⟩⟩
  by_cases hc24_H4 : someHighNeighbor G v₂ ∈ highDegFour G ∨
      someHighNeighbor G v₄ ∈ highDegFour G
  · have hd24 : 1 ≤ degIn G (highDegFour G) v₂ + degIn G (highDegFour G) v₄ := by
      rcases hc24_H4 with hc2_4 | hc4_4
      · have h1 : 1 ≤ degIn G (highDegFour G) v₂ :=
          Finset.card_pos.mpr ⟨someHighNeighbor G v₂, Finset.mem_filter.mpr ⟨hc2_4, hac2⟩⟩
        omega
      · have h1 : 1 ≤ degIn G (highDegFour G) v₄ :=
          Finset.card_pos.mpr ⟨someHighNeighbor G v₄, Finset.mem_filter.mpr ⟨hc4_4, hac4⟩⟩
        omega
    refine ⟨blkH, [], 1, 0, rfl, by omega, rfl, hblkH_in,
      fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil, ?_⟩
    omega
  · push Not at hc24_H4
    rcases hc24_H4 with ⟨hc2_not4, hc4_not4⟩
    have hc2_5 : someHighNeighbor G v₂ ∈ highDegGeFive G := by
      rw [← hH45_union] at hc2_H
      exact (Finset.mem_union.mp hc2_H).resolve_left hc2_not4
    have hc4_5 : someHighNeighbor G v₄ ∈ highDegGeFive G := by
      rw [← hH45_union] at hc4_H
      exact (Finset.mem_union.mp hc4_H).resolve_left hc4_not4
    let blk5 : SubdivBlock G (highDegGeFive G) 4 :=
      mkFourSubdivBlock_of_low_triple hno4 hH5_sub
        hc2_5 hc4_5 hv2_L hv3_L hv4_L hv24_ne hac2.symm ha23 ha34 hac4
    have hblk5_in : ∀ b ∈ [blk5], ∀ w ∈ b.intern, w ∈ C := by
      intro b hb w hw
      rw [List.mem_singleton] at hb; subst hb
      exact hblkH_in w hw
    refine ⟨blkH, [blk5], 0, 1, rfl, by omega, rfl, hblkH_in,
      hblk5_in, List.pairwise_singleton _ _, ?_⟩
    omega

private lemma three_cycle_indep_sum_le_one (p₀ p₁ p₂ : Prop)
    [Decidable p₀] [Decidable p₁] [Decidable p₂]
    (n01 : ¬ (p₀ ∧ p₁)) (n12 : ¬ (p₁ ∧ p₂)) (n20 : ¬ (p₂ ∧ p₀)) :
    (if p₀ then 1 else 0) + (if p₁ then 1 else 0) + (if p₂ then 1 else 0) ≤ 1 := by
  by_cases b0 : p₀ <;> by_cases b1 : p₁ <;> by_cases b2 : p₂ <;> simp_all

private lemma five_cycle_indep_sum_le_two (p₀ p₁ p₂ p₃ p₄ : Prop)
    [Decidable p₀] [Decidable p₁] [Decidable p₂] [Decidable p₃] [Decidable p₄]
    (n02 : ¬ (p₀ ∧ p₂)) (n13 : ¬ (p₁ ∧ p₃)) (n24 : ¬ (p₂ ∧ p₄))
    (n30 : ¬ (p₃ ∧ p₀)) (n41 : ¬ (p₄ ∧ p₁)) :
    ((if p₀ then 1 else 0) + (if p₁ then 1 else 0) + (if p₂ then 1 else 0) +
      (if p₃ then 1 else 0) + (if p₄ then 1 else 0) ≤ 2) ∧
    ((if p₀ then 1 else 0) + (if p₁ then 1 else 0) + (if p₂ then 1 else 0) +
      (if p₃ then 1 else 0) + (if p₄ then 1 else 0) = 2 →
      (p₀ ∧ p₁) ∨ (p₁ ∧ p₂) ∨ (p₂ ∧ p₃) ∨ (p₃ ∧ p₄) ∨ (p₄ ∧ p₀)) := by
  by_cases b0 : p₀ <;> by_cases b1 : p₁ <;> by_cases b2 : p₂ <;>
    by_cases b3 : p₃ <;> by_cases b4 : p₄ <;> simp_all

private lemma rotate_five_toFinset {α : Type*} [DecidableEq α] (x₀ x₁ x₂ x₃ x₄ : α) :
    ([x₁, x₂, x₃, x₄, x₀] : List α).toFinset = ([x₀, x₁, x₂, x₃, x₄] : List α).toFinset := by
  ext z
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private lemma even_cycle_div_three_bound {r m : ℕ} (hge : 6 ≤ r) (hne : r ≠ 8) (hev : r = m + m) :
    2 * r ≤ 7 * (r / 3) := by
  by_cases hm5 : m = 5
  · subst hm5; omega
  · omega

private lemma peel_cycle_component {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hminG : IsMinimalErdosGyarfasCounterexample G)
    {S : Finset (Fin n)} (hS : IsLowOneClosed G S) (hS_ne : S.Nonempty)
    (hdeg2 : ∀ u ∈ S, degIn G S u = 2) :
    ∃ (C : Finset (Fin n))
      (blksH : List (SubdivBlock G (highDegVerts G) 4))
      (blksHFive : List (SubdivBlock G (highDegGeFive G) 4))
      (q₅₄ q₅₅ l₁co Bo : ℕ),
      C.Nonempty ∧ C ⊆ S ∧
      (∀ u ∈ C, degIn G (S \ C) u = 0) ∧
      (∀ b ∈ blksH, ∀ w ∈ b.intern, w ∈ C) ∧
      blksH.Pairwise (fun b₁ b₂ => List.Disjoint b₁.intern b₂.intern) ∧
      (∀ b ∈ blksHFive, ∀ w ∈ b.intern, w ∈ C) ∧
      blksHFive.Pairwise (fun b₁ b₂ => List.Disjoint b₁.intern b₂.intern) ∧
      C.card = 5 * q₅₄ + 5 * q₅₅ + l₁co ∧
      blksH.length = q₅₄ + q₅₅ + Bo ∧
      blksHFive.length = q₅₅ ∧
      3 * l₁co ≤ 11 * Bo ∧
      3 * q₅₄ + 2 * q₅₅ ≤ ∑ u ∈ C, degIn G (highDegFour G) u ∧
      (G.IsBipartite → q₅₄ = 0 ∧ q₅₅ = 0 ∧ 2 * l₁co ≤ 7 * Bo) := by
  have hp := minimal_counterexample_partition_props hminG
  have hn10 := hp.1
  have hno4 := hp.2.1
  have hLH_union := hp.2.2.2.1
  have hH45_union := hp.2.2.2.2.2.2.2.2.1
  let u₀ := hS_ne.choose
  have hu₀ : u₀ ∈ S := hS_ne.choose_spec
  rcases exists_maximal_chain G hu₀ with ⟨tl, hndP, hsubP, hwalkP, hlastP⟩
  have hneP : (u₀ :: tl) ≠ [] := List.cons_ne_nil u₀ tl
  let C := (u₀ :: tl).toFinset
  have hC_card : C.card = (u₀ :: tl).length := List.toFinset_card_of_nodup hndP
  have hu₀_memC : u₀ ∈ C := List.mem_toFinset.mpr List.mem_cons_self
  have hC_ne : C.Nonempty := ⟨u₀, hu₀_memC⟩
  let last := (u₀ :: tl).getLast hneP
  have hlast_memP : last ∈ (u₀ :: tl) := List.getLast_mem hneP
  have hlast_memC : last ∈ C := List.mem_toFinset.mpr hlast_memP
  have hsplit_C : ∀ w ∈ C, degIn G S w = degIn G C w + degIn G (S \ C) w := fun w _ => by
    have hu : C ∪ (S \ C) = S := Finset.union_sdiff_of_subset hsubP
    rw [← degIn_disjoint_union G Finset.disjoint_sdiff w, hu]
  have hdeg_sc_last : degIn G (S \ C) last = 0 := by
    dsimp [degIn]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz hadj
    rcases Finset.mem_sdiff.mp hz with ⟨hzS, hz_notC⟩
    exact hz_notC (List.mem_toFinset.mpr (hlastP z hzS hadj))
  have hdegC_last : degIn G C last = 2 := by
    have hsp := hsplit_C last hlast_memC
    have h2 := hdeg2 last (hsubP hlast_memC)
    omega
  have hC_ge3 : 3 ≤ C.card := by
    have hle := degIn_le_card_sub_one G hlast_memC
    omega
  have hP_ge3 : 3 ≤ (u₀ :: tl).length := by omega
  have hint_deg : ∀ w ∈ C, w ≠ u₀ → w ≠ last →
      degIn G C w = 2 ∧ degIn G (S \ C) w = 0 := by
    intro w hwC hwu hwl
    have hge2 : 2 ≤ degIn G C w := walkList_internal_deg_ge_two (u₀ :: tl) hneP hndP hwalkP w
      (List.mem_toFinset.mp hwC) hwu hwl
    have hsp := hsplit_C w hwC
    have h2 := hdeg2 w (hsubP hwC)
    exact ⟨by omega, by omega⟩
  have hdeg_er2 : ∀ w ∈ C.erase u₀, degIn G C w = 2 := by
    intro w hw
    rcases Finset.mem_erase.mp hw with ⟨hwu, hwC⟩
    by_cases hwl : w = last
    · exact hwl ▸ hdegC_last
    · exact (hint_deg w hwC hwu hwl).1
  have hdegC_u₀ : degIn G C u₀ = 2 := by
    have hge1 : 1 ≤ degIn G C u₀ := by
      cases tl with
      | nil => simp at hP_ge3
      | cons v₁ rest => exact walkList_head_deg_ge_one hwalkP
    have hle2 : degIn G C u₀ ≤ 2 := by
      have hsp := hsplit_C u₀ hu₀_memC
      have h2 := hdeg2 u₀ hu₀
      omega
    have hev := twiceEdgesIn_even G C
    dsimp [twiceEdgesIn] at hev
    rw [← Finset.add_sum_erase C _ hu₀_memC] at hev
    have hsum_er : ∑ w ∈ C.erase u₀, degIn G C w = 2 * (C.erase u₀).card := by
      calc ∑ w ∈ C.erase u₀, degIn G C w
          = ∑ _w ∈ C.erase u₀, 2 := Finset.sum_congr rfl hdeg_er2
        _ = 2 * (C.erase u₀).card := by simp [mul_comm]
    rw [hsum_er] at hev
    rcases hev with ⟨m, hm⟩
    omega
  have hC_all2 : ∀ u ∈ C, degIn G C u = 2 := fun u hu => by
    by_cases h : u = u₀
    · exact h ▸ hdegC_u₀
    · exact hdeg_er2 u (Finset.mem_erase.mpr ⟨h, hu⟩)
  have hno_cross : ∀ u ∈ C, degIn G (S \ C) u = 0 := fun u hu => by
    have hsp := hsplit_C u hu
    have h1 := hC_all2 u hu
    have h2 := hdeg2 u (hsubP hu)
    omega
  -- Prove `G.Adj last u₀` via parity of `twiceEdgesIn G tl.toFinset`
  have hadj_last_u₀ : G.Adj last u₀ := by
    have htl_shape : ∃ v₁ v₂ rest, tl = v₁ :: v₂ :: rest := by
      cases tl with
      | nil => simp at hP_ge3
      | cons a t =>
        cases t with
        | nil => simp at hP_ge3
        | cons b r => exact ⟨a, b, r, rfl⟩
    rcases htl_shape with ⟨v₁, v₂, rest, rfl⟩
    let tl' := v₁ :: v₂ :: rest
    have hne_tl : tl' ≠ [] := List.cons_ne_nil _ _
    rcases List.nodup_cons.mp hndP with ⟨hu₀_not_tl, hnd_tl⟩
    have hadj_u₀v₁ : G.Adj u₀ v₁ := hwalkP.1
    have hwalk_tl : IsWalkList G tl' := hwalkP.2
    let C' := tl'.toFinset
    have hu₀_notC' : u₀ ∉ C' := List.mem_toFinset.not.mpr hu₀_not_tl
    have hC_ins : C = insert u₀ C' := List.toFinset_cons
    have hlast_eq_tl : last = tl'.getLast hne_tl := rfl
    have hpoint : ∀ w ∈ C',
        degIn G C w = degIn G C' w + (if G.Adj w u₀ then 1 else 0) := by
      intro w _
      dsimp [degIn]
      rw [hC_ins, Finset.filter_insert]
      by_cases hw : G.Adj w u₀
      · simp only [hw, ↓reduceIte]
        have hnot : u₀ ∉ C'.filter (G.Adj w) := fun h => hu₀_notC' (Finset.mem_filter.mp h).1
        rw [Finset.card_insert_of_notMem hnot]
      · simp only [hw, ↓reduceIte, add_zero]
    have hv₁_C' : v₁ ∈ C' := List.mem_toFinset.mpr List.mem_cons_self
    have hlast_C' : last ∈ C' := by
      rw [hlast_eq_tl]; exact List.mem_toFinset.mpr (List.getLast_mem hne_tl)
    have hv₁_ne_last : v₁ ≠ last := by
      rw [hlast_eq_tl]
      dsimp [tl']
      rcases List.nodup_cons.mp hnd_tl with ⟨hv₁_not, _⟩
      exact fun h => hv₁_not (h ▸ List.getLast_mem (List.cons_ne_nil v₂ rest))
    have hd_v₁ : degIn G C' v₁ = 1 := by
      have hp_v1 := hpoint v₁ hv₁_C'
      have hc_v1 := hC_all2 v₁ (by rw [hC_ins]; exact Finset.mem_insert_of_mem hv₁_C')
      simp only [hadj_u₀v₁.symm, ↓reduceIte] at hp_v1
      omega
    have hd_int : ∀ w ∈ (C'.erase v₁).erase last, degIn G C' w = 2 := by
      intro w hw
      rcases Finset.mem_erase.mp hw with ⟨hwl, hw1⟩
      rcases Finset.mem_erase.mp hw1 with ⟨hwv, hwC'⟩
      have hge2 : 2 ≤ degIn G C' w := walkList_internal_deg_ge_two tl' hne_tl hnd_tl hwalk_tl w
        (List.mem_toFinset.mp hwC') hwv (by rwa [← hlast_eq_tl])
      have hp_w := hpoint w hwC'
      have hc_w := hC_all2 w (by rw [hC_ins]; exact Finset.mem_insert_of_mem hwC')
      omega
    have hev := twiceEdgesIn_even G C'
    dsimp [twiceEdgesIn] at hev
    rw [← Finset.add_sum_erase C' _ hv₁_C'] at hev
    have hlast_er : last ∈ C'.erase v₁ :=
      Finset.mem_erase.mpr ⟨hv₁_ne_last.symm, hlast_C'⟩
    rw [← Finset.add_sum_erase (C'.erase v₁) _ hlast_er] at hev
    have hrest2 : ∑ w ∈ (C'.erase v₁).erase last, degIn G C' w =
        2 * ((C'.erase v₁).erase last).card := by
      calc ∑ w ∈ (C'.erase v₁).erase last, degIn G C' w
          = ∑ _w ∈ (C'.erase v₁).erase last, 2 := Finset.sum_congr rfl hd_int
        _ = 2 * ((C'.erase v₁).erase last).card := by simp [mul_comm]
    rw [hrest2, hd_v₁] at hev
    have hp_last := hpoint last hlast_C'
    have hc_last := hC_all2 last hlast_memC
    by_contra hnot_adj
    simp only [hnot_adj, ↓reduceIte, add_zero] at hp_last
    rcases hev with ⟨m, hm⟩
    omega
  -- Construct actual `Walk.IsCycle` `W : G.Walk u₀ u₀` of length `(u₀ :: tl).length`
  have hex_cyc : ∃ W : G.Walk u₀ u₀, W.IsCycle ∧ W.length = (u₀ :: tl).length := by
    let p := walkOfWalkList u₀ tl last hwalkP rfl
    rcases walkOfWalkList_spec u₀ tl last hwalkP rfl with ⟨hp_len, hp_sup⟩
    let W : G.Walk u₀ u₀ := p.append (SimpleGraph.Walk.cons hadj_last_u₀ SimpleGraph.Walk.nil)
    have hW_len : W.length = (u₀ :: tl).length := by
      dsimp [W]
      rw [SimpleGraph.Walk.length_append, hp_len, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_nil]
    have hW_tail : W.support.tail = tl ++ [u₀] := by
      dsimp [W]
      rw [SimpleGraph.Walk.tail_support_append, hp_sup]
      rfl
    rcases List.nodup_cons.mp hndP with ⟨hu₀_not, hnd_tl⟩
    have hW_nd : W.support.tail.Nodup := by
      rw [hW_tail, List.nodup_append']
      refine ⟨hnd_tl, List.nodup_singleton u₀, fun w hw hwu => ?_⟩
      rw [List.mem_singleton] at hwu; subst w
      exact hu₀_not hw
    exact ⟨W, isCycle_of_three_le_length_and_tail_nodup W (by omega) hW_nd, hW_len⟩
  rcases hex_cyc with ⟨W, hW_cyc, hW_len⟩
  have hlen_ne4 : (u₀ :: tl).length ≠ 4 := fun h4 =>
    hminG.1.2.2 ⟨u₀, W, 2, hW_cyc, le_rfl, by rw [hW_len, h4]; rfl⟩
  have hlen_ne8 : (u₀ :: tl).length ≠ 8 := fun h8 =>
    hminG.1.2.2 ⟨u₀, W, 3, hW_cyc, by decide, by rw [hW_len, h8]; rfl⟩
  have hC_sub1 : C ⊆ lowDegOne G := Finset.Subset.trans hsubP hS.1
  have hC_subL : C ⊆ lowDegVerts G :=
    Finset.Subset.trans hC_sub1 (fun u hu => (Finset.mem_filter.mp hu).1)
  -- Case split on `(u₀ :: tl).length`: `3` (impossible), `5` (pentagon), or `≥ 6` (`≠ 8`)
  by_cases hlen3 : (u₀ :: tl).length = 3
  · exfalso
    have htl3 : ∃ v₁ v₂, tl = [v₁, v₂] := by
      match tl, hlen3 with
      | [v₁, v₂], _ => exact ⟨v₁, v₂, rfl⟩
    rcases htl3 with ⟨v₁, v₂, rfl⟩
    have ha01 : G.Adj u₀ v₁ := hwalkP.1
    have ha12 : G.Adj v₁ v₂ := hwalkP.2.1
    have ha20 : G.Adj v₂ u₀ := hadj_last_u₀
    rcases List.nodup_cons.mp hndP with ⟨hv0_not, hnd12⟩
    rcases List.nodup_cons.mp hnd12 with ⟨hv1_not, _⟩
    have h01 : u₀ ≠ v₁ := fun h => hv0_not (by simp [h])
    have h02 : u₀ ≠ v₂ := fun h => hv0_not (by simp [h])
    have h12 : v₁ ≠ v₂ := fun h => hv1_not (by simp [h])
    have hv0_L : u₀ ∈ lowDegVerts G := hC_subL (List.mem_toFinset.mpr (by simp))
    have hv1_L : v₁ ∈ lowDegVerts G := hC_subL (List.mem_toFinset.mpr (by simp))
    have hv2_L : v₂ ∈ lowDegVerts G := hC_subL (List.mem_toFinset.mpr (by simp))
    have hH_le1 : ∀ x ∈ highDegVerts G, degIn G C x ≤ 1 := by
      intro x hxH
      dsimp [C]
      rw [degIn_toFinset_of_nodup G hndP x]
      simp only [List.map, List.sum_cons, List.sum_nil, add_zero, ← add_assoc]
      exact three_cycle_indep_sum_le_one (G.Adj x u₀) (G.Adj x v₁) (G.Adj x v₂)
        (no_common_high_on_low_triple hno4 hxH hv2_L h01 ha20.symm ha12.symm)
        (no_common_high_on_low_triple hno4 hxH hv0_L h12 ha01.symm ha20.symm)
        (no_common_high_on_low_triple hno4 hxH hv1_L h02.symm ha12.symm ha01.symm)
    let S' := (Finset.univ : Finset (Fin n)) \ C
    have hS'_card : S'.card = n - 3 := by
      dsimp [S']
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ C),
        Finset.card_fin, hC_card]
      rfl
    have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    have hS'_lt : S'.card < n := by omega
    refine minimal_counterexample_no_sub_minDeg_three hminG hS'_ne hS'_lt ?_
    intro w hwS'
    rcases Finset.mem_sdiff.mp hwS' with ⟨_, hw_notC⟩
    have hsp_w : G.degree w = degIn G C w + degIn G S' w := by
      rw [← degIn_univ_eq_degree G w]
      have hu_un : C ∪ S' = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ C)
      rw [← hu_un, degIn_disjoint_union G Finset.disjoint_sdiff w]
    have hw_LH : w ∈ lowDegVerts G ∪ highDegVerts G := by
      rw [hLH_union]; exact Finset.mem_univ w
    rcases Finset.mem_union.mp hw_LH with hwL | hwH
    · have h0 := isolated_lowOne_cycle_degIn_low_outside_zero hminG hC_sub1 hC_all2 hwL hw_notC
      have h3 := hminG.1.2.1 w
      omega
    · have h1 : degIn G C w ≤ 1 := hH_le1 w hwH
      have h4 := (Finset.mem_filter.mp hwH).2
      omega
  · by_cases hlen5 : (u₀ :: tl).length = 5
    · have htl5 : ∃ v₁ v₂ v₃ v₄, tl = [v₁, v₂, v₃, v₄] := by
        match tl, hlen5 with
        | [v₁, v₂, v₃, v₄], _ => exact ⟨v₁, v₂, v₃, v₄, rfl⟩
      rcases htl5 with ⟨v₁, v₂, v₃, v₄, rfl⟩
      have ha01 : G.Adj u₀ v₁ := hwalkP.1
      have ha12 : G.Adj v₁ v₂ := hwalkP.2.1
      have ha23 : G.Adj v₂ v₃ := hwalkP.2.2.1
      have ha34 : G.Adj v₃ v₄ := hwalkP.2.2.2.1
      have ha40 : G.Adj v₄ u₀ := hadj_last_u₀
      rcases List.nodup_cons.mp hndP with ⟨hv0_not, hnd1⟩
      rcases List.nodup_cons.mp hnd1 with ⟨hv1_not, hnd2⟩
      rcases List.nodup_cons.mp hnd2 with ⟨hv2_not, hnd3⟩
      rcases List.nodup_cons.mp hnd3 with ⟨hv3_not, _⟩
      have h01 : u₀ ≠ v₁ := fun h => hv0_not (by simp [h])
      have h02 : u₀ ≠ v₂ := fun h => hv0_not (by simp [h])
      have h03 : u₀ ≠ v₃ := fun h => hv0_not (by simp [h])
      have h04 : u₀ ≠ v₄ := fun h => hv0_not (by simp [h])
      have h12 : v₁ ≠ v₂ := fun h => hv1_not (by simp [h])
      have h13 : v₁ ≠ v₃ := fun h => hv1_not (by simp [h])
      have h14 : v₁ ≠ v₄ := fun h => hv1_not (by simp [h])
      have h23 : v₂ ≠ v₃ := fun h => hv2_not (by simp [h])
      have h24 : v₂ ≠ v₄ := fun h => hv2_not (by simp [h])
      have h34 : v₃ ≠ v₄ := fun h => hv3_not (by simp [h])
      have hv0_L : u₀ ∈ lowDegVerts G := hC_subL (List.mem_toFinset.mpr (by simp))
      have hv1_L : v₁ ∈ lowDegVerts G := hC_subL (List.mem_toFinset.mpr (by simp))
      have hv2_L : v₂ ∈ lowDegVerts G := hC_subL (List.mem_toFinset.mpr (by simp))
      have hv3_L : v₃ ∈ lowDegVerts G := hC_subL (List.mem_toFinset.mpr (by simp))
      have hv4_L : v₄ ∈ lowDegVerts G := hC_subL (List.mem_toFinset.mpr (by simp))
      have hno_dist2 : ∀ x ∈ highDegVerts G,
          ¬ (G.Adj x u₀ ∧ G.Adj x v₂) ∧
          ¬ (G.Adj x v₁ ∧ G.Adj x v₃) ∧
          ¬ (G.Adj x v₂ ∧ G.Adj x v₄) ∧
          ¬ (G.Adj x v₃ ∧ G.Adj x u₀) ∧
          ¬ (G.Adj x v₄ ∧ G.Adj x v₁) := fun x hxH =>
        ⟨no_common_high_on_low_triple hno4 hxH hv1_L h02 ha01 ha12,
         no_common_high_on_low_triple hno4 hxH hv2_L h13 ha12 ha23,
         no_common_high_on_low_triple hno4 hxH hv3_L h24 ha23 ha34,
         no_common_high_on_low_triple hno4 hxH hv4_L h03.symm ha34 ha40,
         no_common_high_on_low_triple hno4 hxH hv0_L h14.symm ha40 ha01⟩
      have hH_le2 : ∀ x ∈ highDegVerts G, degIn G C x ≤ 2 := by
        intro x hxH
        rcases hno_dist2 x hxH with ⟨n02, n13, n24, n30, n41⟩
        dsimp [C]
        rw [degIn_toFinset_of_nodup G hndP x]
        simp only [List.map, List.sum_cons, List.sum_nil, add_zero, ← add_assoc]
        exact (five_cycle_indep_sum_le_two (G.Adj x u₀) (G.Adj x v₁) (G.Adj x v₂)
          (G.Adj x v₃) (G.Adj x v₄) n02 n13 n24 n30 n41).1
      let S' := (Finset.univ : Finset (Fin n)) \ C
      have hS'_card : S'.card = n - 5 := by
        dsimp [S']
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ C),
          Finset.card_fin, hC_card]
        rfl
      have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      have hS'_lt : S'.card < n := by omega
      have hnot_all3 := minimal_counterexample_no_sub_minDeg_three hminG hS'_ne hS'_lt
      push Not at hnot_all3
      rcases hnot_all3 with ⟨a, haS', ha_lt3⟩
      rcases Finset.mem_sdiff.mp haS' with ⟨_, ha_notC⟩
      have hsp_a : G.degree a = degIn G C a + degIn G S' a := by
        rw [← degIn_univ_eq_degree G a]
        have hu_un : C ∪ S' = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ C)
        rw [← hu_un, degIn_disjoint_union G Finset.disjoint_sdiff a]
      have ha_H : a ∈ highDegVerts G := by
        have ha_LH : a ∈ lowDegVerts G ∪ highDegVerts G := by
          rw [hLH_union]; exact Finset.mem_univ a
        rcases Finset.mem_union.mp ha_LH with haL | haH
        · have h0 := isolated_lowOne_cycle_degIn_low_outside_zero hminG hC_sub1 hC_all2
            haL ha_notC
          have h3 := hminG.1.2.1 a
          omega
        · exact haH
      have ha_deg4_and_C2 : a ∈ highDegFour G ∧ degIn G C a = 2 := by
        have hle2 : degIn G C a ≤ 2 := hH_le2 a ha_H
        have hge4 : 4 ≤ G.degree a := (Finset.mem_filter.mp ha_H).2
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, by omega⟩, by omega⟩
      rcases ha_deg4_and_C2 with ⟨ha_H4, ha_C2⟩
      have hadj_consec :
          (G.Adj a u₀ ∧ G.Adj a v₁) ∨
          (G.Adj a v₁ ∧ G.Adj a v₂) ∨
          (G.Adj a v₂ ∧ G.Adj a v₃) ∨
          (G.Adj a v₃ ∧ G.Adj a v₄) ∨
          (G.Adj a v₄ ∧ G.Adj a u₀) := by
        rcases hno_dist2 a ha_H with ⟨n02, n13, n24, n30, n41⟩
        dsimp [C] at ha_C2
        rw [degIn_toFinset_of_nodup G hndP a] at ha_C2
        simp only [List.map, List.sum_cons, List.sum_nil, add_zero, ← add_assoc] at ha_C2
        exact (five_cycle_indep_sum_le_two (G.Adj a u₀) (G.Adj a v₁) (G.Adj a v₂)
          (G.Adj a v₃) (G.Adj a v₄) n02 n13 n24 n30 n41).2 ha_C2
      have hnot_bip : ¬ G.IsBipartite := by
        intro hbip
        rcases isBipartite_closed_walk_even hbip W with ⟨m, hm⟩
        rw [hW_len] at hm
        change 5 = m + m at hm
        omega
      have finish_rot :
          ∀ (w₀ w₁ w₂ w₃ w₄ : Fin n),
            ([w₀, w₁, w₂, w₃, w₄] : List (Fin n)).Nodup →
            ([w₀, w₁, w₂, w₃, w₄] : List (Fin n)).toFinset = C →
            G.Adj w₂ w₃ → G.Adj w₃ w₄ → G.Adj a w₀ → G.Adj a w₁ →
            ∃ (blksH : List (SubdivBlock G (highDegVerts G) 4))
              (blksHFive : List (SubdivBlock G (highDegGeFive G) 4))
              (q₅₄ q₅₅ l₁co Bo : ℕ),
              C.Nonempty ∧ C ⊆ S ∧
              (∀ u ∈ C, degIn G (S \ C) u = 0) ∧
              (∀ b ∈ blksH, ∀ w ∈ b.intern, w ∈ C) ∧
              blksH.Pairwise (fun b₁ b₂ => List.Disjoint b₁.intern b₂.intern) ∧
              (∀ b ∈ blksHFive, ∀ w ∈ b.intern, w ∈ C) ∧
              blksHFive.Pairwise (fun b₁ b₂ => List.Disjoint b₁.intern b₂.intern) ∧
              C.card = 5 * q₅₄ + 5 * q₅₅ + l₁co ∧
              blksH.length = q₅₄ + q₅₅ + Bo ∧
              blksHFive.length = q₅₅ ∧
              3 * l₁co ≤ 11 * Bo ∧
              3 * q₅₄ + 2 * q₅₅ ≤ ∑ u ∈ C, degIn G (highDegFour G) u ∧
              (G.IsBipartite → q₅₄ = 0 ∧ q₅₅ = 0 ∧ 2 * l₁co ≤ 7 * Bo) := by
        intro w₀ w₁ w₂ w₃ w₄ hnd_w hC_w ha_23 ha_34 haw0 haw1
        rcases pentagon_rotated_decomp hminG hC_sub1 hnd_w hC_w ha_23 ha_34 ha_H4 haw0 haw1 with
          ⟨blkH, optH5, q54, q55, hq1, hcard5, hlen5_opt, hinH, hin5, hpair5, hbud⟩
        refine ⟨[blkH], optH5, q54, q55, 0, 0, hC_ne, hsubP, hno_cross,
          ?_, List.pairwise_singleton _ _, hin5, hpair5,
          by omega, by simp [hq1], hlen5_opt, by omega, hbud,
          fun hbip => False.elim (hnot_bip hbip)⟩
        intro b hb w hw
        rw [List.mem_singleton] at hb; subst b
        exact hinH w hw
      have mk_nd5 : ∀ {a₀ a₁ a₂ a₃ a₄ : Fin n},
          a₀ ≠ a₁ → a₀ ≠ a₂ → a₀ ≠ a₃ → a₀ ≠ a₄ →
          a₁ ≠ a₂ → a₁ ≠ a₃ → a₁ ≠ a₄ →
          a₂ ≠ a₃ → a₂ ≠ a₄ → a₃ ≠ a₄ →
          ([a₀, a₁, a₂, a₃, a₄] : List (Fin n)).Nodup := by
        intro a₀ a₁ a₂ a₃ a₄ e01 e02 e03 e04 e12 e13 e14 e23 e24 e34
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil]
        exact ⟨⟨e01, e02, e03, e04⟩, ⟨e12, e13, e14⟩, ⟨e23, e24⟩, e34, not_false, trivial⟩
      have hrot1 : ([v₁, v₂, v₃, v₄, u₀] : List (Fin n)).toFinset = C :=
        rotate_five_toFinset u₀ v₁ v₂ v₃ v₄
      have hrot2 : ([v₂, v₃, v₄, u₀, v₁] : List (Fin n)).toFinset = C :=
        (rotate_five_toFinset v₁ v₂ v₃ v₄ u₀).trans hrot1
      have hrot3 : ([v₃, v₄, u₀, v₁, v₂] : List (Fin n)).toFinset = C :=
        (rotate_five_toFinset v₂ v₃ v₄ u₀ v₁).trans hrot2
      have hrot4 : ([v₄, u₀, v₁, v₂, v₃] : List (Fin n)).toFinset = C :=
        (rotate_five_toFinset v₄ u₀ v₁ v₂ v₃).symm
      rcases hadj_consec with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h2, h3⟩ | ⟨h3, h4⟩ | ⟨h4, h0⟩
      · exact ⟨C, finish_rot u₀ v₁ v₂ v₃ v₄ hndP rfl ha23 ha34 h0 h1⟩
      · exact ⟨C, finish_rot v₁ v₂ v₃ v₄ u₀
          (mk_nd5 h12 h13 h14 h01.symm h23 h24 h02.symm h34 h03.symm h04.symm)
          hrot1 ha34 ha40 h1 h2⟩
      · exact ⟨C, finish_rot v₂ v₃ v₄ u₀ v₁
          (mk_nd5 h23 h24 h02.symm h12.symm h34 h03.symm h13.symm h04.symm h14.symm h01)
          hrot2 ha40 ha01 h2 h3⟩
      · exact ⟨C, finish_rot v₃ v₄ u₀ v₁ v₂
          (mk_nd5 h34 h03.symm h13.symm h23.symm h04.symm h14.symm h24.symm h01 h02 h12)
          hrot3 ha01 ha12 h3 h4⟩
      · exact ⟨C, finish_rot v₄ u₀ v₁ v₂ v₃
          (mk_nd5 h04.symm h14.symm h24.symm h34.symm h01 h02 h03 h12 h13 h23)
          hrot4 ha12 ha23 h4 h0⟩
    · -- General cycle of length `r ≥ 6`, `r ≠ 8`
      have hr6 : 6 ≤ (u₀ :: tl).length := by omega
      have hP_mem12 : ∀ w ∈ (u₀ :: tl), w ∈ lowDegOne G ∪ lowDegTwo G := fun w hw =>
        Finset.mem_union_left _ (hC_sub1 (List.mem_toFinset.mpr hw))
      rcases sliceTriples_spec hno4 (u₀ :: tl) hndP hwalkP hP_mem12 with ⟨hlen_b, hin_b, hpair_b⟩
      refine ⟨C, sliceTriples G hno4 (u₀ :: tl), [], 0, 0, C.card,
        (sliceTriples G hno4 (u₀ :: tl)).length,
        hC_ne, hsubP, hno_cross,
        fun b hb w hw => List.mem_toFinset.mpr (hin_b b hb w hw), hpair_b,
        fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil,
        by omega, by omega, rfl, ?_, by omega, ?_⟩
      · rw [hlen_b, hC_card]
        omega
      · intro hbip
        refine ⟨rfl, rfl, ?_⟩
        rcases isBipartite_closed_walk_even hbip W with ⟨m, hm⟩
        rw [hW_len] at hm
        rw [hlen_b, hC_card]
        exact even_cycle_div_three_bound hr6 hlen_ne8 hm
/-! ## Global `L₁` peeling induction and list-to-`Fin` subdivision bridge -/

private lemma subdiv_list_card_bounds {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hminG : IsMinimalErdosGyarfasCounterexample G)
    {T : Finset (Fin n)} (hT_lt : T.card < n)
    (blks : List (SubdivBlock G T 4))
    (hpair : blks.Pairwise (fun b₁ b₂ => List.Disjoint b₁.intern b₂.intern)) :
    (T.card ≤ 1 → blks.length = 0) ∧
    (2 ≤ T.card → blks.length ≤ 2 * T.card - 3) ∧
    (4 ≤ T.card → blks.length ≤ 2 * T.card - 4) ∧
    (6 ≤ T.card → blks.length ≤ 2 * T.card - 5) := by
  let f : Fin blks.length → SubdivBlock G T (2 ^ 2) := fun i => blks.get i
  have hdisj : ∀ i₁ i₂ : Fin blks.length, i₁ ≠ i₂ →
      List.Disjoint (f i₁).intern (f i₂).intern := by
    intro i₁ i₂ hne
    have hval_ne : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact List.pairwise_iff_get.mp hpair i₁ i₂ hlt
    · exact (List.pairwise_iff_get.mp hpair i₂ i₁ hgt).symm
  exact dyadic_subdivision_card_bounds hminG hT_lt (by decide : 1 ≤ 2) f hdisj

private lemma lowDegOne_closed_induct {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hminG : IsMinimalErdosGyarfasCounterexample G) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card ≤ k → IsLowOneClosed G S →
      ∃ (blocksH : List (SubdivBlock G (highDegVerts G) 4))
        (blocksHFive : List (SubdivBlock G (highDegGeFive G) 4))
        (l₁p q₅₄ q₅₅ l₁co Bp Bo : ℕ),
        (∀ b ∈ blocksH, ∀ w ∈ b.intern, w ∈ S ∪ lowTwoCap G S) ∧
        blocksH.Pairwise (fun b₁ b₂ => List.Disjoint b₁.intern b₂.intern) ∧
        (∀ b ∈ blocksHFive, ∀ w ∈ b.intern, w ∈ S) ∧
        blocksHFive.Pairwise (fun b₁ b₂ => List.Disjoint b₁.intern b₂.intern) ∧
        S.card = l₁p + 5 * q₅₄ + 5 * q₅₅ + l₁co ∧
        blocksH.length = Bp + q₅₄ + q₅₅ + Bo ∧
        blocksHFive.length = q₅₅ ∧
        l₁p ≤ 3 * Bp + ∑ u ∈ S, degIn G (lowDegZero G) u ∧
        3 * l₁co ≤ 11 * Bo ∧
        3 * q₅₄ + 2 * q₅₅ ≤ ∑ u ∈ S, degIn G (highDegFour G) u ∧
        (G.IsBipartite → q₅₄ = 0 ∧ q₅₅ = 0 ∧ 2 * l₁co ≤ 7 * Bo)
  | 0, S, hle, _ => by
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    subst hS0
    refine ⟨[], [], 0, 0, 0, 0, 0, 0,
      fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil,
      fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil,
      by simp, rfl, rfl, by simp, by omega, by simp, fun _ => ⟨rfl, rfl, by omega⟩⟩
  | k + 1, S, hle, hS => by
    by_cases hS_ne : S.Nonempty
    · have hdegS_le2 : ∀ u ∈ S, degIn G S u ≤ 2 := fun u hu => by
        have hsp := lowDegOne_degIn_split hminG (hS.1 hu)
        rw [degIn_eq_lowDegOne_of_closed hS hu]; omega
      by_cases hex_le1 : ∃ u₀ ∈ S, degIn G S u₀ ≤ 1
      · rcases hex_le1 with ⟨u₀, hu₀, hdeg₀⟩
        rcases peel_path_component hminG hS hu₀ hdeg₀ with
          ⟨C, blksC, hC_ne, hC_sub, hno_cross, hinC, hpairC, hboundC⟩
        let S' := S \ C
        have hS'_closed : IsLowOneClosed G S' := sdiff_closed_of_no_cross hS hno_cross
        have hCS'_disj : Disjoint C S' := Finset.disjoint_sdiff
        have hCS'_un : C ∪ S' = S := Finset.union_sdiff_of_subset hC_sub
        have hS'_card : S'.card ≤ k := by
          have hc : C.card + S'.card = S.card := by
            rw [← Finset.card_union_of_disjoint hCS'_disj, hCS'_un]
          have hpos : 1 ≤ C.card := Finset.card_pos.mpr hC_ne
          omega
        rcases lowDegOne_closed_induct hminG k S' hS'_card hS'_closed with
          ⟨bH', bH5', lp', q54', q55', lco', Bp', Bo',
           hinH', hpairH', hin5', hpair5', hcard', hlenH', hlen5', hlp', hlco', hbud', hbip'⟩
        have hcap_disj : Disjoint (C ∪ lowTwoCap G C) (S' ∪ lowTwoCap G S') :=
          disjoint_union_lowTwoCap hminG (Finset.Subset.trans hC_sub hS.1) hS'_closed.1 hCS'_disj
        have hcapC_sub : C ∪ lowTwoCap G C ⊆ S ∪ lowTwoCap G S :=
          Finset.union_subset_union hC_sub (lowTwoCap_mono G hC_sub)
        have hcapS'_sub : S' ∪ lowTwoCap G S' ⊆ S ∪ lowTwoCap G S :=
          Finset.union_subset_union Finset.sdiff_subset (lowTwoCap_mono G Finset.sdiff_subset)
        refine ⟨blksC ++ bH', bH5', C.card + lp', q54', q55', lco', blksC.length + Bp', Bo',
          ?_, ?_, ?_, hpair5', ?_, ?_, hlen5', ?_, hlco', ?_, hbip'⟩
        · intro b hb w hw
          rcases List.mem_append.mp hb with hb1 | hb2
          · exact hcapC_sub (hinC b hb1 w hw)
          · exact hcapS'_sub (hinH' b hb2 w hw)
        · rw [List.pairwise_append]
          refine ⟨hpairC, hpairH', fun b1 hb1 b2 hb2 w hw1 hw2 => ?_⟩
          exact Finset.disjoint_left.mp hcap_disj (hinC b1 hb1 w hw1) (hinH' b2 hb2 w hw2)
        · intro b hb w hw
          exact Finset.sdiff_subset (hin5' b hb w hw)
        · have hc : C.card + S'.card = S.card := by
            rw [← Finset.card_union_of_disjoint hCS'_disj, hCS'_un]
          omega
        · rw [List.length_append, hlenH']; ring
        · have hsum0 : ∑ u ∈ S, degIn G (lowDegZero G) u =
              (∑ u ∈ C, degIn G (lowDegZero G) u) + (∑ u ∈ S', degIn G (lowDegZero G) u) := by
            rw [← hCS'_un, Finset.sum_union hCS'_disj]
          omega
        · have hsum4 : ∑ u ∈ S', degIn G (highDegFour G) u ≤
              ∑ u ∈ S, degIn G (highDegFour G) u :=
            Finset.sum_le_sum_of_subset Finset.sdiff_subset
          omega
      · push Not at hex_le1
        have hdeg2 : ∀ u ∈ S, degIn G S u = 2 := fun u hu => by
          have h1 := hex_le1 u hu; have h2 := hdegS_le2 u hu; omega
        rcases peel_cycle_component hminG hS hS_ne hdeg2 with
          ⟨C, bHC, b5C, q54C, q55C, lcoC, BoC, hC_ne, hC_sub, hno_cross,
           hinHC, hpairHC, hin5C, hpair5C, hcardC, hlenHC, hlen5C, hlcoC, hbudC, hbipC⟩
        let S' := S \ C
        have hS'_closed : IsLowOneClosed G S' := sdiff_closed_of_no_cross hS hno_cross
        have hCS'_disj : Disjoint C S' := Finset.disjoint_sdiff
        have hCS'_un : C ∪ S' = S := Finset.union_sdiff_of_subset hC_sub
        have hS'_card : S'.card ≤ k := by
          have hc : C.card + S'.card = S.card := by
            rw [← Finset.card_union_of_disjoint hCS'_disj, hCS'_un]
          have hpos : 1 ≤ C.card := Finset.card_pos.mpr hC_ne
          omega
        rcases lowDegOne_closed_induct hminG k S' hS'_card hS'_closed with
          ⟨bH', bH5', lp', q54', q55', lco', Bp', Bo',
           hinH', hpairH', hin5', hpair5', hcard', hlenH', hlen5', hlp', hlco', hbud', hbip'⟩
        have hcap_disj : Disjoint (C ∪ lowTwoCap G C) (S' ∪ lowTwoCap G S') :=
          disjoint_union_lowTwoCap hminG (Finset.Subset.trans hC_sub hS.1) hS'_closed.1 hCS'_disj
        have hcapS'_sub : S' ∪ lowTwoCap G S' ⊆ S ∪ lowTwoCap G S :=
          Finset.union_subset_union Finset.sdiff_subset (lowTwoCap_mono G Finset.sdiff_subset)
        refine ⟨bHC ++ bH', b5C ++ bH5', lp', q54C + q54', q55C + q55', lcoC + lco',
          Bp', BoC + Bo', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro b hb w hw
          rcases List.mem_append.mp hb with hb1 | hb2
          · exact Finset.mem_union_left _ (hC_sub (hinHC b hb1 w hw))
          · exact hcapS'_sub (hinH' b hb2 w hw)
        · rw [List.pairwise_append]
          refine ⟨hpairHC, hpairH', fun b1 hb1 b2 hb2 w hw1 hw2 => ?_⟩
          exact Finset.disjoint_left.mp hcap_disj
            (Finset.mem_union_left _ (hinHC b1 hb1 w hw1)) (hinH' b2 hb2 w hw2)
        · intro b hb w hw
          rcases List.mem_append.mp hb with hb1 | hb2
          · exact hC_sub (hin5C b hb1 w hw)
          · exact Finset.sdiff_subset (hin5' b hb2 w hw)
        · rw [List.pairwise_append]
          refine ⟨hpair5C, hpair5', fun b1 hb1 b2 hb2 w hw1 hw2 => ?_⟩
          exact Finset.disjoint_left.mp hCS'_disj (hin5C b1 hb1 w hw1) (hin5' b2 hb2 w hw2)
        · have hc : C.card + S'.card = S.card := by
            rw [← Finset.card_union_of_disjoint hCS'_disj, hCS'_un]
          omega
        · rw [List.length_append, hlenHC, hlenH']; ring
        · rw [List.length_append, hlen5C, hlen5']
        · have hsum0 : ∑ u ∈ S', degIn G (lowDegZero G) u ≤
              ∑ u ∈ S, degIn G (lowDegZero G) u :=
            Finset.sum_le_sum_of_subset Finset.sdiff_subset
          omega
        · omega
        · have hsum4 : ∑ u ∈ S, degIn G (highDegFour G) u =
              (∑ u ∈ C, degIn G (highDegFour G) u) + (∑ u ∈ S', degIn G (highDegFour G) u) := by
            rw [← hCS'_un, Finset.sum_union hCS'_disj]
          omega
        · intro hbip
          rcases hbipC hbip with ⟨h1, h2, h3⟩
          rcases hbip' hbip with ⟨h4, h5, h6⟩
          exact ⟨by omega, by omega, by omega⟩
    · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS_ne
      subst hS0
      refine ⟨[], [], 0, 0, 0, 0, 0, 0,
        fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil,
        fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil,
        by simp, rfl, rfl, by simp, by omega, by simp, fun _ => ⟨rfl, rfl, by omega⟩⟩

/-! ## Case `h = 1` neighborhood bound and main sub-double edge-density theorems -/

private lemma single_high_vertex_lowOne_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G)
    (hh1 : (highDegVerts G).card = 1) :
    2 * (lowDegOne G).card + 1 ≤ n ∧
    (lowDegTwo G).card = 0 := by
  have hp := minimal_counterexample_partition_props hminG
  have hno4 := hp.2.1
  have hLH_union := hp.2.2.2.1
  have hH_sum := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl2_0 : (lowDegTwo G).card = 0 :=
    (minimal_counterexample_lowDegTwo_bounds hminG).1 (by omega)
  rcases Finset.card_eq_one.mp hh1 with ⟨x, hH_eq⟩
  have hx_deg_eq : G.degree x = (lowDegOne G).card := by
    rw [hH_eq, Finset.sum_singleton, hl2_0] at hH_sum
    omega
  let N := (Finset.univ : Finset (Fin n)).filter (G.Adj x)
  let R := ((Finset.univ : Finset (Fin n)).erase x) \ N
  have hN_sub : N ⊆ (Finset.univ : Finset (Fin n)).erase x := fun u hu =>
    Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hu).2).symm, Finset.mem_univ u⟩
  have hNR_disj : Disjoint N R := Finset.disjoint_sdiff
  have hNR_un : N ∪ R = (Finset.univ : Finset (Fin n)).erase x :=
    Finset.union_sdiff_of_subset hN_sub
  have hN_card : N.card = G.degree x := by
    change degIn G Finset.univ x = G.degree x
    exact degIn_univ_eq_degree G x
  have hNR_card : N.card + R.card + 1 = n := by
    have h1 : (N ∪ R).card = N.card + R.card := Finset.card_union_of_disjoint hNR_disj
    rw [hNR_un, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin] at h1
    have hn10 := hp.1
    omega
  have hN_to_R : ∀ u ∈ N, 1 ≤ degIn G R u := by
    intro u huN
    have hadj_xu : G.Adj x u := (Finset.mem_filter.mp huN).2
    have hux : u ≠ x := (G.ne_of_adj hadj_xu).symm
    have hu_notH : u ∉ highDegVerts G := by
      rw [hH_eq, Finset.mem_singleton]; exact hux
    have huL : u ∈ lowDegVerts G := by
      have hu_all : u ∈ lowDegVerts G ∪ highDegVerts G := by
        rw [hLH_union]; exact Finset.mem_univ u
      exact (Finset.mem_union.mp hu_all).resolve_right hu_notH
    have hu_deg3 : G.degree u = 3 := (Finset.mem_filter.mp huL).2
    have hu_N_le1 : degIn G N u ≤ 1 :=
      cFourFree_degIn_neighbors_le_one hno4 Finset.univ x huN
    have huniv_eq : (Finset.univ : Finset (Fin n)) = {x} ∪ (N ∪ R) := by
      rw [hNR_un, Finset.singleton_union, Finset.insert_erase (Finset.mem_univ x)]
    have hx_disj : Disjoint ({x} : Finset (Fin n)) (N ∪ R) := by
      rw [hNR_un, Finset.disjoint_singleton_left]
      exact Finset.notMem_erase x Finset.univ
    have hdeg_sp : G.degree u = degIn G {x} u + degIn G N u + degIn G R u := by
      rw [← degIn_univ_eq_degree G u, huniv_eq, degIn_disjoint_union G hx_disj u,
        degIn_disjoint_union G hNR_disj u, add_assoc]
    have hdeg_x1 : degIn G {x} u = 1 := by
      dsimp [degIn]
      rw [Finset.filter_singleton]
      simp only [hadj_xu.symm, ↓reduceIte, Finset.card_singleton]
    omega
  have hR_to_N : ∀ z ∈ R, degIn G N z ≤ 1 := by
    intro z hzR
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hzR).1).1
    exact cFourFree_common_neighbors_outside_le_one hno4 Finset.univ x hzx
  have hN_le_R : N.card ≤ R.card := by
    calc N.card
        = ∑ _u ∈ N, 1 := by simp
      _ ≤ ∑ u ∈ N, degIn G R u := Finset.sum_le_sum hN_to_R
      _ = ∑ z ∈ R, degIn G N z := sum_degIn_comm G N R
      _ ≤ ∑ _z ∈ R, 1 := Finset.sum_le_sum hR_to_N
      _ = R.card := by simp
  exact ⟨by omega, hl2_0⟩

/-- **Sub-Double Edge-Density Theorem (`109 m + 290 ≤ 209 n`)**: every minimal counterexample `G`
on `Fin n` to the Erdős–Gyárfás Conjecture satisfies `109 * G.edgeFinset.card + 290 ≤ 209 * n`
(and `109 * G.edgeFinset.card + 483 ≤ 209 * n` whenever `6 ≤ (highDegVerts G).card`), strictly
improving the `m ≤ 2n - 2` bound of Ducoffe and Dumitru (`arXiv:2609.28594v1`, Theorem 3.3) toward
their Section 6 density question `m ≤ 3n / 2 + o(n)` (§6, p. 12; leading coefficient
`209 / 109 = 3 / 2 + 91 / 218`). -/
theorem minimal_counterexample_edge_density_sub_double {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G) :
    109 * G.edgeFinset.card + 290 ≤ 209 * n ∧
    (6 ≤ (highDegVerts G).card → 109 * G.edgeFinset.card + 483 ≤ 209 * n) := by
  have hp := minimal_counterexample_partition_props hminG
  have hn10 := hp.1
  have hLH_card := hp.2.2.2.2.1
  have hH_lt := hp.2.2.2.2.2.2.1
  have hH45_union := hp.2.2.2.2.2.2.2.2.1
  have hH45_card := hp.2.2.2.2.2.2.2.2.2.1
  have hc012 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp0 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hH_sum := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2m := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  by_cases hh0 : (highDegVerts G).card = 0
  · have hl2_0 : (lowDegTwo G).card = 0 :=
      (minimal_counterexample_lowDegTwo_bounds hminG).1 (by omega)
    have hH_empty : highDegVerts G = ∅ := Finset.card_eq_zero.mp hh0
    rw [hH_empty, Finset.sum_empty, hl2_0] at hH_sum
    refine ⟨by omega, fun h6 => by omega⟩
  · by_cases hh1 : (highDegVerts G).card = 1
    · rcases single_high_vertex_lowOne_bound hminG hh1 with ⟨hl1_bd, hl2_0⟩
      refine ⟨by omega, fun h6 => by omega⟩
    · have hh2 : 2 ≤ (highDegVerts G).card := by omega
      have hL1_closed : IsLowOneClosed G (lowDegOne G) :=
        ⟨Finset.Subset.refl _, fun _ _ _ hv _ => hv⟩
      rcases lowDegOne_closed_induct hminG (lowDegOne G).card (lowDegOne G) le_rfl hL1_closed with
        ⟨bH, bH5, lp, q54, q55, lco, Bp, Bo,
         _, hpairH, _, hpair5, hL1_card, hlenH, hlen5, hlp_bd, hlco_bd, hbud_bd, _⟩
      have hsum0_le : ∑ u ∈ lowDegOne G, degIn G (lowDegZero G) u ≤ 3 * (lowDegZero G).card := by
        rw [sum_degIn_comm G (lowDegOne G) (lowDegZero G)]
        calc ∑ z ∈ lowDegZero G, degIn G (lowDegOne G) z
            ≤ ∑ z ∈ lowDegZero G, degIn G (lowDegVerts G) z := by
              refine Finset.sum_le_sum fun z _ => Finset.card_le_card fun u hu => ?_
              rcases Finset.mem_filter.mp hu with ⟨hu1, hadj⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu1).1, hadj⟩
          _ = ∑ _z ∈ lowDegZero G, 3 := Finset.sum_congr rfl fun z hz => (hp0 z hz).1
          _ = 3 * (lowDegZero G).card := by simp [mul_comm]
      have hsum4_le : ∑ u ∈ lowDegOne G, degIn G (highDegFour G) u ≤ 4 * (highDegFour G).card := by
        rw [sum_degIn_comm G (lowDegOne G) (highDegFour G)]
        calc ∑ x ∈ highDegFour G, degIn G (lowDegOne G) x
            ≤ ∑ x ∈ highDegFour G, G.degree x := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [← degIn_univ_eq_degree G x]
              exact Finset.card_le_card fun u hu =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
          _ = ∑ _x ∈ highDegFour G, 4 :=
              Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
          _ = 4 * (highDegFour G).card := by simp [mul_comm]
      have hH5_lt : (highDegGeFive G).card < n := by omega
      have hbH_bds := subdiv_list_card_bounds hminG hH_lt bH hpairH
      have hbH5_bds := subdiv_list_card_bounds hminG hH5_lt bH5 hpair5
      have hq55_le : q55 ≤ 2 * (highDegGeFive G).card := by
        by_cases h5_le1 : (highDegGeFive G).card ≤ 1
        · have h0 := hbH5_bds.1 h5_le1
          omega
        · have hle := hbH5_bds.2.1 (by omega)
          omega
      have hl2_bds := minimal_counterexample_lowDegTwo_bounds hminG
      have hl2_2 := hl2_bds.2.1 hh2
      have hbH_2 := hbH_bds.2.1 hh2
      refine ⟨?_, ?_⟩
      · omega
      · intro hh6
        have hl2_6 := hl2_bds.2.2.2 hh6
        have hbH_6 := hbH_bds.2.2.2 hh6
        omega

/-- Sharpened sub-double edge-density bound for minimal counterexamples with `6 ≤ h`. -/
theorem minimal_counterexample_edge_density_sub_double_high_six {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G)
    (hh : 6 ≤ (highDegVerts G).card) :
    109 * G.edgeFinset.card + 483 ≤ 209 * n :=
  (minimal_counterexample_edge_density_sub_double hminG).2 hh

/-- **Bipartite Sub-Double Edge-Density Theorem (`10 m + 29 ≤ 19 n`)**: every bipartite minimal
counterexample `G` (`G.IsBipartite`) on `Fin n` satisfies
`10 * G.edgeFinset.card + 29 ≤ 19 * n` (`m ≤ 1.9 n - 2.9`), sharpened to
`10 * G.edgeFinset.card + 48 ≤ 19 * n` whenever `6 ≤ (highDegVerts G).card`. -/
theorem minimal_counterexample_bipartite_edge_density {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G)
    (hbip : G.IsBipartite) :
    10 * G.edgeFinset.card + 29 ≤ 19 * n ∧
    (6 ≤ (highDegVerts G).card → 10 * G.edgeFinset.card + 48 ≤ 19 * n) := by
  have hp := minimal_counterexample_partition_props hminG
  have hn10 := hp.1
  have hLH_card := hp.2.2.2.2.1
  have hH_lt := hp.2.2.2.2.2.2.1
  have hc012 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp0 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hH_sum := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2m := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  by_cases hh0 : (highDegVerts G).card = 0
  · have hl2_0 : (lowDegTwo G).card = 0 :=
      (minimal_counterexample_lowDegTwo_bounds hminG).1 (by omega)
    have hH_empty : highDegVerts G = ∅ := Finset.card_eq_zero.mp hh0
    rw [hH_empty, Finset.sum_empty, hl2_0] at hH_sum
    refine ⟨by omega, fun h6 => by omega⟩
  · by_cases hh1 : (highDegVerts G).card = 1
    · rcases single_high_vertex_lowOne_bound hminG hh1 with ⟨hl1_bd, hl2_0⟩
      refine ⟨by omega, fun h6 => by omega⟩
    · have hh2 : 2 ≤ (highDegVerts G).card := by omega
      have hL1_closed : IsLowOneClosed G (lowDegOne G) :=
        ⟨Finset.Subset.refl _, fun _ _ _ hv _ => hv⟩
      rcases lowDegOne_closed_induct hminG (lowDegOne G).card (lowDegOne G) le_rfl hL1_closed with
        ⟨bH, _, lp, q54, q55, lco, Bp, Bo,
         _, hpairH, _, _, hL1_card, hlenH, _, hlp_bd, _, _, hbip_bd⟩
      rcases hbip_bd hbip with ⟨hq54_0, hq55_0, hlco_bip⟩
      have hsum0_le : ∑ u ∈ lowDegOne G, degIn G (lowDegZero G) u ≤ 3 * (lowDegZero G).card := by
        rw [sum_degIn_comm G (lowDegOne G) (lowDegZero G)]
        calc ∑ z ∈ lowDegZero G, degIn G (lowDegOne G) z
            ≤ ∑ z ∈ lowDegZero G, degIn G (lowDegVerts G) z := by
              refine Finset.sum_le_sum fun z _ => Finset.card_le_card fun u hu => ?_
              rcases Finset.mem_filter.mp hu with ⟨hu1, hadj⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu1).1, hadj⟩
          _ = ∑ _z ∈ lowDegZero G, 3 := Finset.sum_congr rfl fun z hz => (hp0 z hz).1
          _ = 3 * (lowDegZero G).card := by simp [mul_comm]
      have hbH_bds := subdiv_list_card_bounds hminG hH_lt bH hpairH
      have hl2_bds := minimal_counterexample_lowDegTwo_bounds hminG
      have hl2_2 := hl2_bds.2.1 hh2
      have hbH_2 := hbH_bds.2.1 hh2
      refine ⟨?_, ?_⟩
      · omega
      · intro hh6
        have hl2_6 := hl2_bds.2.2.2 hh6
        have hbH_6 := hbH_bds.2.2.2 hh6
        omega

/-- **Exact Sparse-Regime Equivalence for the Erdős–Gyárfás Conjecture**: the conjecture that every
nonempty finite simple graph of minimum degree `≥ 3` contains a power-of-two cycle is logically
equivalent to the non-existence of any counterexample `G` on `Fin n` satisfying `10 ≤ n`,
`109 * |E(G)| + 290 ≤ 209 * n`, `(6 ≤ h → |L₂| ≤ 2h - 5)`, and
`(6 ≤ h ∨ 20 ≤ n → 3h + 5 ≤ n)`. -/
theorem erdosGyarfas_iff_no_sub_double_counterexample :
    (∀ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, 3 ≤ G.degree v) → HasPowerOfTwoCycle G) ↔
    ¬ ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
        let _ : DecidableRel G.Adj := inst
        IsErdosGyarfasCounterexample G ∧
        10 ≤ n ∧
        109 * G.edgeFinset.card + 290 ≤ 209 * n ∧
        (6 ≤ (highDegVerts G).card →
          (lowDegTwo G).card ≤ 2 * (highDegVerts G).card - 5 ∧
          109 * G.edgeFinset.card + 483 ≤ 209 * n) ∧
        (6 ≤ (highDegVerts G).card ∨ 20 ≤ n →
          3 * (highDegVerts G).card + 5 ≤ n ∧
          2 * n + 5 ≤ 3 * (lowDegVerts G).card) := by
  constructor
  · intro hconj ⟨n, G, inst, hce, _, _, _, _⟩
    let _ : DecidableRel G.Adj := inst
    exact hce.2.2 (hconj n hce.1 G hce.2.1)
  · intro hno
    by_contra hnot
    rcases exists_minimalErdosGyarfasCounterexample hnot with ⟨n, G, inst, hminG⟩
    let _ : DecidableRel G.Adj := inst
    have hp := minimal_counterexample_partition_props hminG
    have hdens := minimal_counterexample_edge_density_sub_double hminG
    exact hno ⟨n, G, inst, hminG.1, hp.1, hdens.1,
      fun hh6 => ⟨minimal_counterexample_lowDegTwo_le_sub_five hminG hh6, hdens.2 hh6⟩,
      fun hcond => minimal_counterexample_highDeg_three_mul_add_five_le hminG hcond⟩

end TruthMines.ErdosGyarfasPowerTwoCycles
