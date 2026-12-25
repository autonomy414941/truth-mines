module

public import TruthMines.Results.SunflowerBounds.Main

@[expose] public section

/-!
# Simultaneous center deletion for families of triples

An improving exchange inserts disjoint triples and discards fewer anchors.
We measure its cost by the number of vertices outside the union of the
anchors. Starting with no improving exchange of cost at most `2*q`, we can
delete *all* centers of private stars of size greater than `(2*q-2)*D` and
still rule out improvements of cost at most `q`. Here `q ≥ 3`, `D ≥ 4`, and pair degrees are at most `D`.
-/

set_option autoImplicit false

namespace TruthMines.Results.SunflowerBounds

variable {α : Type*} [DecidableEq α] {F M N K S : Finset (Finset α)} {D q : ℕ}

/-- Every matching in `F` using at most `q` vertices outside the anchors in `M`
meets at least as many anchors as its cardinality.
The set `N` may be any subset of the anchors containing all the ones hit. -/
def NoExchange (F M : Finset (Finset α)) (q : ℕ) : Prop :=
  ∀ K ⊆ F, IsSetMatching K → (K.biUnion id \ M.biUnion id).card ≤ q →
    ∀ N ⊆ M, (∀ A ∈ K, ∀ T ∈ M, ¬ Disjoint A T → T ∈ N) → K.card ≤ N.card

private lemma join_matchings (h3 : IsThreeUniform F) (hK : K ⊆ F)
    (hk : IsSetMatching K) (hn : IsSetMatching N)
    (hd : ∀ A ∈ K, ∀ B ∈ N, Disjoint A B) :
    IsSetMatching (K ∪ N) ∧ (K ∪ N).card = K.card + N.card := by
  constructor
  · intro A hA B hB hne
    change Disjoint A B
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hA) with ha | ha <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hB) with hb | hb
    · exact hk ha hb hne
    · exact hd A ha B hb
    · exact (hd B hb A ha).symm
    · exact hn ha hb hne
  · apply Finset.card_union_of_disjoint
    refine Finset.disjoint_left.mpr fun A hA => notMem_of_nonempty_disjoint ?_ (hd A hA)
    exact Finset.card_pos.mp (by rw [h3 A (hK hA)]; decide)

theorem noExchange_of_maximum (h3 : IsThreeUniform F) (hm : M ⊆ F)
    (hM : IsSetMatching M) (hmax : ∀ J ⊆ F, IsSetMatching J → J.card ≤ M.card)
    (q : ℕ) : NoExchange F M q := by
  intro K hk hK _ N hn hits
  obtain ⟨hu, hc⟩ := join_matchings h3 hk hK (isSetMatching_subset
      (Finset.sdiff_subset : M \ N ⊆ M) hM) (by
        intro A hA T hT
        exact not_not.mp fun hd => (Finset.mem_sdiff.mp hT).2
          (hits A hA T (Finset.mem_sdiff.mp hT).1 hd))
  have := hmax _ (Finset.union_subset hk (Finset.sdiff_subset.trans hm)) hu
  have := Finset.card_sdiff_add_card_eq_card hn
  omega

/-- Each disjoint set hit by `W` accounts for a different vertex of `W`. -/
private lemma hits_le (hM : IsSetMatching M) {W : Finset α}
    (hit : ∀ T ∈ M, ¬ Disjoint T W) :
    M.card ≤ (W ∩ M.biUnion id).card := by
  let f : Finset α → Finset α := fun T => T ∩ W
  have hdis : (M : Set (Finset α)).PairwiseDisjoint f := by
    intro T ht U hu hne
    exact (hM ht hu hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hs : M.biUnion f ⊆ W ∩ M.biUnion id := by
    intro x hx
    obtain ⟨T, ht, h⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxt, hxw⟩ := Finset.mem_inter.mp h
    exact Finset.mem_inter.mpr ⟨hxw, Finset.mem_biUnion.mpr ⟨T, ht, hxt⟩⟩
  refine le_trans ?_ (Finset.card_le_card hs)
  rw [Finset.card_biUnion hdis, Finset.card_eq_sum_ones M]
  exact Finset.sum_le_sum fun T ht =>
    Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (hit T ht))

private lemma outside_le (h3 : IsThreeUniform F) (hK : K ⊆ F)
    (hk : IsSetMatching K) {V : Finset α} (hit : ∀ A ∈ K, ¬ Disjoint A V) :
    (K.biUnion id \ V).card ≤ 2 * K.card := by
  have hm := hits_le hk hit
  rw [Finset.inter_comm] at hm
  have htotal : (K.biUnion id).card ≤ K.card * 3 :=
    Finset.card_biUnion_le_card_mul K id 3 fun A ha => (h3 A (hK ha)).le
  have := Finset.card_sdiff_add_card_inter (K.biUnion id) V
  omega

lemma NoExchange.cover (h : NoExchange F M q) (hq : 3 ≤ q) (h3 : IsThreeUniform F) :
    ∀ A ∈ F, ∃ T ∈ M, ¬ Disjoint A T := by
  intro A hA
  by_contra! hdis
  have := h {A} (Finset.singleton_subset_iff.mpr hA) (by
    simp [IsSetMatching]) (by
      refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
      simpa [h3 A hA]) ∅ (Finset.empty_subset _) (by
      intro B hB T hT hhit
      rw [Finset.mem_singleton] at hB
      exact (hhit (hB.symm ▸ hdis T hT)).elim)
  simp at this

lemma NoExchange.intersecting (h : NoExchange F M q) (hq : 4 ≤ q)
    (h3 : IsThreeUniform F) {T : Finset α} (ht : T ∈ M) :
    ∀ A ∈ privateFamily F M T, ∀ B ∈ privateFamily F M T, ¬ Disjoint A B := by
  intro A hA B hB hd
  obtain ⟨ha, haT, ha'⟩ := Finset.mem_filter.mp hA
  obtain ⟨hb, hbT, hb'⟩ := Finset.mem_filter.mp hB
  have hne : A ≠ B := by
    rintro rfl
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by rw [h3 A ha]; decide)
    exact Finset.disjoint_left.mp hd hx hx
  have hpair : IsSetMatching ({A, B} : Finset (Finset α)) :=
    insert_isSetMatching (by simp [IsSetMatching]) (by simpa)
  have hs : ({A, B} : Finset (Finset α)) ⊆ F :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have hc : (({A, B} : Finset (Finset α)).biUnion id \ M.biUnion id).card ≤ q := by
    refine le_trans (outside_le h3 hs hpair ?_) (by simpa [hne])
    intro C hC hd'
    have hct := (Finset.disjoint_biUnion_right ..).mp hd' T ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact haT hct
    · exact hbT hct
  have := h {A, B} hs hpair hc {T}
    (Finset.singleton_subset_iff.mpr ht) (by
      intro C hc U hu hh
      apply Finset.mem_singleton.mpr
      by_contra hne'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact hh (ha' U hu hne')
      · exact hh (hb' U hu hne'))
  simp [hne] at this

/-- After excluding at most 2q-3 vertices, a large star still has more
than D choices. Vertices of V already avoided by the star cost nothing. -/
private lemma many_avoiding (hq : 3 ≤ q) (hp : ∀ x y, x ≠ y → pairDegree F x y ≤ D)
    {P : Finset (Finset α)} (hP : P ⊆ F) {x : α} (hx : ∀ A ∈ P, x ∈ A)
    {Z V : Finset α} (hxZ : x ∉ Z) (hv : ∀ A ∈ P, Disjoint A V)
    (size : (2 * q - 2) * D < P.card) (cost : (Z \ V).card ≤ 2 * q - 3) :
    D < (P.filter (fun A => Disjoint A Z)).card := by
  let f := fun y => F.filter (fun A => x ∈ A ∧ y ∈ A)
  let A := P.filter (fun T => Disjoint T Z)
  have hs : P \ A ⊆ (Z \ V).biUnion f := by
    intro T ht
    obtain ⟨htp, hta⟩ := Finset.mem_sdiff.mp ht
    have hh : ¬ Disjoint T Z := fun hd => hta (Finset.mem_filter.mpr ⟨htp, hd⟩)
    obtain ⟨y, hyt, hyz⟩ := Finset.not_disjoint_iff.mp hh
    exact Finset.mem_biUnion.mpr
      ⟨y, Finset.mem_sdiff.mpr ⟨hyz, Finset.disjoint_left.mp (hv T htp) hyt⟩,
        Finset.mem_filter.mpr ⟨hP htp, hx T htp, hyt⟩⟩
  have hcard := (Finset.card_le_card hs).trans
    ((Finset.card_biUnion_le_card_mul _ f D fun y hy =>
      hp x y (fun he => hxZ (he ▸ (Finset.mem_sdiff.mp hy).1))).trans (Nat.mul_le_mul_right D cost))
  have := Finset.card_sdiff_add_card_eq_card (show A ⊆ P from Finset.filter_subset _ P)
  rw [show 2 * q - 2 = (2 * q - 3) + 1 by omega, Nat.add_mul, one_mul] at size
  change D < A.card
  omega

/-- Two stars missing each other's centers have disjoint representatives
once both have more than D choices. In the first link find disjoint pairs.
At most four pairs of the second link can meet both. -/
private lemma disjoint_choices (hD : 4 ≤ D) (h3 : IsThreeUniform F)
    (hp : ∀ x y, x ≠ y → pairDegree F x y ≤ D)
    {P Q : Finset (Finset α)} (hP : P ⊆ F) (hQ : Q ⊆ F)
    {x y : α} (hx : ∀ A ∈ P, x ∈ A ∧ y ∉ A) (hy : ∀ B ∈ Q, y ∈ B ∧ x ∉ B)
    (hpc : D < P.card) (hqc : D < Q.card) :
    ∃ A ∈ P, ∃ B ∈ Q, Disjoint A B := by
  have link {R : Finset (Finset α)} {z : α} (hr : R ⊆ F) (hz : ∀ T ∈ R, z ∈ T) :
      let E := R.image fun T => T.erase z
      E ⊆ linkGraph F z ∧ E.card = R.card := by
    refine ⟨?_, Finset.card_image_of_injOn ?_⟩
    · intro e he
      obtain ⟨T, ht, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨hr ht, hz T ht⟩, rfl⟩
    · intro A ha B hb he
      change A.erase z = B.erase z at he
      rw [← Finset.insert_erase (hz A ha), ← Finset.insert_erase (hz B hb), he]
  let E := P.image fun A => A.erase x
  let G := Q.image fun B => B.erase y
  obtain ⟨he, hec⟩ := link hP (fun A ha => (hx A ha).1)
  obtain ⟨hg, hgc⟩ := link hQ (fun B hb => (hy B hb).1)
  have pair : ∀ e ∈ E, e.card = 2 := fun _ h => linkGraph_mem_card h3 x (he h)
  have hne : ¬ (∀ e ∈ E, ∀ f ∈ E, ¬ Disjoint e f) := by
    intro hi
    have := intersecting_pairs_card_le (D := D) (by omega) pair
      (fun z => (pairVertexDeg_subset he z).trans (pairVertexDeg_linkGraph_le hp x z)) hi
    exact hpc.not_ge (hec ▸ this)
  push Not at hne
  obtain ⟨e, he', f, hf', hd⟩ := hne
  by_contra! hbad
  have cross : ∀ g ∈ G, ∀ a ∈ E, ¬ Disjoint g a := by
    intro g hgg a haa
    obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp hgg
    obtain ⟨A, ha, rfl⟩ := Finset.mem_image.mp haa
    obtain ⟨z, hza, hzb⟩ := Finset.not_disjoint_iff.mp (hbad A ha B hb)
    exact Finset.not_disjoint_iff.mpr ⟨z,
      Finset.mem_erase.mpr ⟨fun h => (hx A ha).2 (h ▸ hza), hzb⟩,
      Finset.mem_erase.mpr ⟨fun h => (hy B hb).2 (h ▸ hzb), hza⟩⟩
  have hle : G.card ≤ 4 := cross_hitting_two_disjoint_pairs_card_le_four
    (fun _ h => linkGraph_mem_card h3 y (hg h)) (pair e he') (pair f hf') hd
    (fun g h => ⟨cross g h e he', cross g h f hf'⟩)
  exact hqc.not_ge (hgc ▸ hle.trans hD)

/-- With two or more choices left, every remaining star has more than D
choices. A private triple avoids all the other anchors, including the
other unfilled ones. Each of those absorbs at least one vertex of W. -/
private lemma available (hq : 3 ≤ q) (h3 : IsThreeUniform F) (hM : IsSetMatching M)
    (hp : ∀ x y, x ≠ y → pairDegree F x y ≤ D)
    {W : Finset α} (hw : W.card ≤ q)
    (hs : S ⊆ M) (hit : ∀ T ∈ S, ¬ Disjoint T W)
    {I J : Finset (Finset α)} (hi : I ⊆ S) (hj : IsSetMatching J)
    (hjc : J.card + 2 ≤ S.card)
    (hjp : ∀ B ∈ J, ∃ U ∈ I, B ∈ privateFamily F M U)
    {T : Finset α} (ht : T ∈ S) (hti : T ∉ I)
    (large : (2 * q - 2) * D < (privateFamily F M T).card)
    (star : ∃ x ∈ T, x ∉ W ∧ ∀ A ∈ privateFamily F M T, x ∈ A) :
    D < ((privateFamily F M T).filter (fun A => Disjoint A (W ∪ J.biUnion id))).card := by
  obtain ⟨x, hxt, hxw, hstar⟩ := star
  let V := (S.erase T).biUnion id
  have hfree : x ∉ W ∪ J.biUnion id := by
    intro hx
    obtain ⟨B, hb, hxb⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hx).resolve_left hxw)
    obtain ⟨U, hu, hp'⟩ := hjp B hb
    exact Finset.disjoint_left.mp
      ((Finset.mem_filter.mp hp').2.2 T (hs ht) (fun he => hti (he ▸ hu))) hxb hxt
  refine many_avoiding hq hp (Finset.filter_subset _ F) hstar hfree (V := V) ?_ large ?_
  · intro A ha
    apply (Finset.disjoint_biUnion_right ..).mpr
    intro U hu
    obtain ⟨hne, hus⟩ := Finset.mem_erase.mp hu
    exact (Finset.mem_filter.mp ha).2.2 U (hs hus) hne
  · have hJ : J ⊆ F := by
      intro A ha
      obtain ⟨U, _, hp'⟩ := hjp A ha
      exact (Finset.mem_filter.mp hp').1
    have hcost : (J.biUnion id \ V).card ≤ 2 * J.card := by
      apply outside_le h3 hJ hj
      intro A ha hd
      obtain ⟨U, hu, hp'⟩ := hjp A ha
      have hue := Finset.mem_erase.mpr ⟨show U ≠ T from fun he => hti (he ▸ hu), hi hu⟩
      exact (Finset.mem_filter.mp hp').2.1 ((Finset.disjoint_biUnion_right ..).mp hd U hue)
    have hcnt := hits_le (isSetMatching_subset hs hM) hit
    have hsq := hcnt.trans (Finset.card_le_card Finset.inter_subset_left)
    have hI := hits_le (isSetMatching_subset (Finset.erase_subset T S)
      (isSetMatching_subset hs hM)) (fun U hu => hit U (Finset.mem_erase.mp hu).2)
    have hsub : (W \ V).card + (S.erase T).card ≤ W.card :=
      (Nat.add_le_add_left hI _).trans_eq (Finset.card_sdiff_add_card_inter W V)
    have := Finset.card_erase_add_one ht
    rw [Finset.union_sdiff_distrib]
    exact (Finset.card_union_le _ _).trans (by omega)

/-- Restore two private triples at a time, keeping them disjoint from W and
from all triples already restored. -/
private lemma restore (hD : 4 ≤ D) (hq : 3 ≤ q) (h3 : IsThreeUniform F) (hM : IsSetMatching M)
    (hp : ∀ x y, x ≠ y → pairDegree F x y ≤ D)
    {W : Finset α} (hw : W.card ≤ q)
    (hs : S ⊆ M) (hit : ∀ T ∈ S, ¬ Disjoint T W)
    (large : ∀ T ∈ S, (2 * q - 2) * D < (privateFamily F M T).card)
    (star : ∀ T ∈ S, ∃ x ∈ T, x ∉ W ∧ ∀ A ∈ privateFamily F M T, x ∈ A) :
    ∃ J : Finset (Finset α), IsSetMatching J ∧ J.card = S.card ∧
      ∀ B ∈ J, Disjoint B W ∧ ∃ T ∈ S, B ∈ privateFamily F M T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hne : S.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, by simp [IsSetMatching], rfl, by simp⟩
    obtain ⟨T, ht⟩ := hne
    obtain ⟨x, hxt, hxw, hx⟩ := star T ht
    have hcT := Finset.card_erase_add_one ht
    by_cases hne : (S.erase T).Nonempty
    swap
    · have hsize := many_avoiding hq hp (Finset.filter_subset _ F) hx hxw
        (V := ∅) (by simp) (large T ht) (by simp; omega)
      obtain ⟨A, ha⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hsize)
      obtain ⟨hap, haw⟩ := Finset.mem_filter.mp ha
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty] at hcT
      exact ⟨{A}, by simp [IsSetMatching], by simp [← hcT],
        by simpa using And.intro haw (show ∃ U ∈ S, A ∈ privateFamily F M U from ⟨T, ht, hap⟩)⟩
    obtain ⟨U, hu⟩ := hne
    obtain ⟨hne, hus⟩ := Finset.mem_erase.mp hu
    obtain ⟨y, hyu, hyw, hy⟩ := star U hus
    let I := (S.erase T).erase U
    have hi : I ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hlt : I ⊂ S := (Finset.erase_ssubset hu).trans (Finset.erase_ssubset ht)
    obtain ⟨J, hj, hjc, hjp⟩ := ih I hlt (hi.trans hs) (fun V hv => hit V (hi hv))
      (fun V hv => large V (hi hv)) (fun V hv => star V (hi hv))
    have hjc' : J.card + 2 = S.card := by
      have hcU : I.card + 1 = (S.erase T).card := Finset.card_erase_add_one hu
      omega
    let P := fun V => (privateFamily F M V).filter fun A => Disjoint A (W ∪ J.biUnion id)
    have hPF : ∀ V, P V ⊆ F :=
      fun _ => (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hav : ∀ V ∈ S, V ∉ I → D < (P V).card := fun V hv hvi =>
      available hq h3 hM hp hw hs hit hi hj hjc'.le (fun B hb => (hjp B hb).2)
        hv hvi (large V hv) (star V hv)
    have hxy : ∀ A ∈ P T, x ∈ A ∧ y ∉ A := by
      intro A ha
      have hap := (Finset.mem_filter.mp ha).1
      exact ⟨hx A hap, fun hya =>
        Finset.disjoint_left.mp ((Finset.mem_filter.mp hap).2.2 U (hs hus) hne) hya hyu⟩
    have hyx : ∀ B ∈ P U, y ∈ B ∧ x ∉ B := by
      intro B hb
      have hbp := (Finset.mem_filter.mp hb).1
      exact ⟨hy B hbp, fun hxb =>
        Finset.disjoint_left.mp ((Finset.mem_filter.mp hbp).2.2 T (hs ht) hne.symm) hxb hxt⟩
    obtain ⟨A, ha, B, hb, hd⟩ := disjoint_choices hD h3 hp (hPF T) (hPF U) hxy hyx
      (hav T ht (by simp [I])) (hav U hus (by simp [I]))
    have hpair : ∀ C ∈ ({A, B} : Finset (Finset α)), Disjoint C (W ∪ J.biUnion id) ∧
        ∃ V ∈ S, C ∈ privateFamily F M V := by
      intro C hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact ⟨(Finset.mem_filter.mp ha).2, T, ht, (Finset.mem_filter.mp ha).1⟩
      · exact ⟨(Finset.mem_filter.mp hb).2, U, hus, (Finset.mem_filter.mp hb).1⟩
    have hneAB : A ≠ B := fun he => (hyx B hb).2 (he ▸ (hxy A ha).1)
    have hmatch : IsSetMatching {A, B} :=
      insert_isSetMatching (by simp [IsSetMatching]) (by simpa using hd)
    obtain ⟨hm, hc⟩ := join_matchings h3 (Finset.insert_subset_iff.mpr
      ⟨hPF T ha, Finset.singleton_subset_iff.mpr (hPF U hb)⟩) hmatch hj (fun C hC =>
        (Finset.disjoint_biUnion_right ..).mp (Finset.disjoint_union_right.mp (hpair C hC).1).2)
    refine ⟨{A, B} ∪ J, hm, by rw [hc, Finset.card_pair hneAB, Nat.add_comm, hjc'], ?_⟩
    intro C hC
    rcases Finset.mem_union.mp hC with hc' | hc'
    · exact ⟨(Finset.disjoint_union_right.mp (hpair C hc').1).1, (hpair C hc').2⟩
    · obtain ⟨hd', V, hv, hp'⟩ := hjp C hc'
      exact ⟨hd', V, hi hv, hp'⟩

/-- Deleting any number of large private-star centers reduces the guaranteed
cost of the excluded exchanges by at most a factor of two. -/
theorem NoExchange.delete_centers (hD : 4 ≤ D) (hq : 3 ≤ q) (h : NoExchange F M (2 * q))
    (h3 : IsThreeUniform F) (hM : IsSetMatching M)
    (hp : ∀ x y, x ≠ y → pairDegree F x y ≤ D) (hs : S ⊆ M)
    (large : ∀ T ∈ S, (2 * q - 2) * D < (privateFamily F M T).card)
    (c : Finset α → α) (star : ∀ T ∈ S, c T ∈ T ∧ ∀ A ∈ privateFamily F M T, c T ∈ A) :
    NoExchange (F.filter (fun A => Disjoint A (S.image c))) (M \ S) q := by
  intro K hk hK cost N hn hit
  let V := (M \ S).biUnion id
  let W := K.biUnion id \ V
  let I := S.filter (fun T => ¬ Disjoint T W)
  have hi : I ⊆ S := Finset.filter_subset _ _
  have hiw : ∀ T ∈ I, ¬ Disjoint T W := fun T ht => (Finset.mem_filter.mp ht).2
  have hci := hits_le (isSetMatching_subset (hi.trans hs) hM) hiw
  have hsV : ∀ T ∈ S, Disjoint T V := by
    intro T ht
    apply (Finset.disjoint_biUnion_right ..).mpr
    intro U hu
    obtain ⟨huM, huS⟩ := Finset.mem_sdiff.mp hu
    exact hM (hs ht) huM (fun he => huS (he ▸ ht))
  have hcw : ∀ T ∈ S, c T ∉ W := by
    intro T ht hcw
    obtain ⟨A, ha, hca⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hcw).1
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp (hk ha)).2 hca
      (Finset.mem_image_of_mem c ht)
  obtain ⟨J, hJ, hjc, hjp⟩ := restore hD hq h3 hM hp cost (hi.trans hs) hiw
    (fun T ht => large T (hi ht))
    (fun T ht => ⟨c T, (star T (hi ht)).1, hcw T (hi ht), (star T (hi ht)).2⟩)
  have hj : J ⊆ F := by
    intro B hb
    obtain ⟨T, _, ht⟩ := (hjp B hb).2
    exact (Finset.mem_filter.mp ht).1
  have hjK : ∀ B ∈ J, ∀ A ∈ K, Disjoint B A := by
    intro B hb A ha
    obtain ⟨hd, T, ht, hbt⟩ := hjp B hb
    refine Finset.disjoint_left.mpr fun x hxb hxa => Finset.disjoint_left.mp hd hxb ?_
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨A, ha, hxa⟩, ?_⟩
    intro hxv
    obtain ⟨U, hu, hxu⟩ := Finset.mem_biUnion.mp hxv
    obtain ⟨huM, huS⟩ := Finset.mem_sdiff.mp hu
    exact Finset.disjoint_left.mp
      ((Finset.mem_filter.mp hbt).2.2 U huM (fun he => huS (he ▸ hi ht))) hxb hxu
  obtain ⟨hu, huc⟩ := join_matchings h3 hj hJ hK hjK
  -- Each restored triple costs at most two new vertices, and at least one
  -- previously counted vertex per touched anchor is now inside M.
  have hub : ((J ∪ K).biUnion id \ M.biUnion id).card ≤ 2 * q := by
    have hjcst : (J.biUnion id \ M.biUnion id).card ≤ 2 * J.card := by
      apply outside_le h3 hj hJ
      intro A ha hd
      obtain ⟨T, ht, hbt⟩ := (hjp A ha).2
      exact (Finset.mem_filter.mp hbt).2.1
        ((Finset.disjoint_biUnion_right ..).mp hd T (hs (hi ht)))
    have hkcst : K.biUnion id \ M.biUnion id ⊆ W \ I.biUnion id := by
      intro x hx
      obtain ⟨hxk, hxm⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxk, fun hxv => hxm
        (Finset.biUnion_subset_biUnion_of_subset_left id Finset.sdiff_subset hxv)⟩,
        fun hxi => hxm (Finset.biUnion_subset_biUnion_of_subset_left id (hi.trans hs) hxi)⟩
    rw [Finset.union_biUnion, Finset.union_sdiff_distrib]
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add hjcst
      (Finset.card_le_card hkcst)).trans ?_)
    change W.card ≤ q at cost
    have := Finset.card_sdiff_add_card_inter W (I.biUnion id)
    omega
  have hsub : I ∪ N ⊆ M := Finset.union_subset (hi.trans hs) (hn.trans Finset.sdiff_subset)
  have hle : (J ∪ K).card ≤ (I ∪ N).card := by
    refine h _ (Finset.union_subset hj (hk.trans (Finset.filter_subset _ F))) hu hub _ hsub ?_
    intro A ha T ht hnd
    rcases Finset.mem_union.mp ha with haj | hak
    · obtain ⟨U, hu', hau⟩ := (hjp A haj).2
      have he : T = U := not_not.mp fun hne => hnd ((Finset.mem_filter.mp hau).2.2 T ht hne)
      exact Finset.mem_union_left _ (he ▸ hu')
    · by_cases hts : T ∈ S
      · obtain ⟨x, hxa, hxt⟩ := Finset.not_disjoint_iff.mp hnd
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hts, Finset.not_disjoint_iff.mpr
          ⟨x, hxt, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hak, hxa⟩,
            Finset.disjoint_left.mp (hsV T hts) hxt⟩⟩⟩)
      · exact Finset.mem_union_right _ (hit A hak T (Finset.mem_sdiff.mpr ⟨ht, hts⟩) hnd)
  have := hle.trans (Finset.card_union_le _ _)
  omega

end TruthMines.Results.SunflowerBounds
