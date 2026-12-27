module

public import TruthMines.Results.CaccettaHaggkvistGirth.IndependenceThree

/-!
# Excess-root overlap geometry

The actual sizes of the two layers are d+e and d−s, with e<s. The root
need not have minimum outdegree. Its four-row overlap argument proves the global
independence-three theorem.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {D : Digraph V} [DecidableRel D.Adj]

/-- Construct the excess-root frame from the original saturated graph, not
from an additional packing or local-independence hypothesis. -/
theorem deficient_root_frame (hf : ¬ D.HasCycleAtMost 4) (hs : D.fourSaturated)
    (hi : D.noIndependentFour) {d : ℕ} (hd : 0 < d) (hm : D.HasMinOutDegree d)
    {a : V} (hb : (D.outNeighbors a ∪ D.strictSecondOut a).card < 2*d) :
    ∃ e s, e < s ∧ Nonempty (D.DeficitFrame (fun _ => 1) a d s e) := by
  let S := D.outNeighbors a
  let A := D.strictSecondOut a
  let s := d - A.card
  let e := S.card - d
  have hdis : Disjoint S A := by
    apply Finset.disjoint_left.mpr
    exact fun x h h' => (mem_strictSecondOut.mp h').2.2 (mem_outNeighbors.mp h)
  have hb' : S.card + A.card < 2*d := by
    rw [← Finset.card_union_of_disjoint hdis]
    exact hb
  have hm' : d ≤ S.card := hm a
  have hr : S.card = d + e := by dsimp [e]; omega
  have he : A.card + s = d := by dsimp [s]; omega
  have ht : e < s := by omega
  have hloc := deficient_first_layer_independence_two hf hs hi hd hm hb
  obtain ⟨f,hf',_,he',hrows,_⟩ := deficient_root_has_packed_pentagon hf hs hi hd hm hb
  refine ⟨e,s,ht,⟨⟨⟨f,fun i => mem_outNeighbors.mpr (hf' i),he'⟩,hf,hi,hloc,?_,?_,?_,ht,hrows⟩⟩⟩
  · intro x
    have h : d ≤ (D.outNeighbors x).card := hm x
    simpa [mass] using h
  · simpa [mass,S] using hr
  · simpa [mass,A] using he


namespace DeficitFrame

variable {w : V → ℕ} {a : V} {d s e : ℕ}

private theorem mass_le_of_subset (w : V → ℕ) {X Y : Finset V} (h : X ⊆ Y) :
    mass w X ≤ mass w Y := Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

private theorem mass_union_inter_eq (w : V → ℕ) (X Y : Finset V) :
    mass w (X ∪ Y) + mass w (X ∩ Y) = mass w X + mass w Y :=
  Finset.sum_union_inter

private theorem mass_union_le_sum (w : V → ℕ) (X Y : Finset V) :
    mass w (X ∪ Y) ≤ mass w X + mass w Y := by
  have := mass_union_inter_eq w X Y
  omega

/-- No-good rows pay their entire external shortfall in the bad set. -/
theorem row_plus_bad (L : D.DeficitFrame w a d s e) {x : V} (hx : x ∈ L.noGoodOutput) :
    d ≤ mass w (D.layerRow a x) + mass w L.bad := by
  obtain ⟨hxs,hng⟩ := Finset.mem_filter.mp hx
  have hax := mem_outNeighbors.mp hxs
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  have sub : D.outNeighbors x ⊆ D.layerRow a x ∪ L.bad := by
    intro y hy
    rcases Finset.mem_union.mp (outNeighbors_subset_two_layers hax (h3.not_adj_symm hax) hy) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,fun hg => hng y hg (mem_outNeighbors.mp hy)⟩)
  exact (L.minWeight x).trans ((mass_le_of_subset w sub).trans (mass_union_le_sum w _ _))

/-- Any two no-good vertices have a common internal child in a covered
packet, not merely somewhere in the first layer. -/
theorem shared_packeted_child (L : D.DeficitFrame w a d s e) {x y : V}
    (hx : x ∈ L.noGoodOutput) (hy : y ∈ L.noGoodOutput) :
    ∃ z ∈ L.packets, D.Adj x z ∧ D.Adj y z := by
  classical
  let X := D.layerRow a x
  let Y := D.layerRow a y
  have hX : d ≤ mass w X + mass w L.bad := L.row_plus_bad hx
  have hY : d ≤ mass w Y + mass w L.bad := L.row_plus_bad hy
  have hcap := L.double_bad_lt
  have hrt := L.rootWeight
  by_contra h
  have hsub : X ∩ Y ⊆ L.unpacketed := by
    intro z hz
    obtain ⟨hzx,hzy⟩ := Finset.mem_inter.mp hz
    have hxz := mem_layerRow.mp hzx
    have hyz := mem_layerRow.mp hzy
    exact Finset.mem_sdiff.mpr ⟨mem_outNeighbors.mpr hxz.2,fun hz' => h ⟨z,hz',hxz.1,hyz.1⟩⟩
  have hu : X ∪ Y ⊆ D.outNeighbors a := by
    intro z h'
    rcases Finset.mem_union.mp h' with h' | h'
    · exact (Finset.mem_inter.mp h').2
    · exact (Finset.mem_inter.mp h').2
  have h1 := mass_le_of_subset w hsub
  have h2 := mass_le_of_subset w hu
  have h3 := mass_union_inter_eq w X Y
  omega

/-- The packeted portion of the no-good set is a clique in the underlying
graph; absence of directed triangles makes it a transitive tournament. -/
theorem covered_noGood_comparable (L : D.DeficitFrame w a d s e) {x y : V}
    (hx : x ∈ L.noGoodOutput ∩ L.packets) (hy : y ∈ L.noGoodOutput ∩ L.packets)
    (hne : x ≠ y) : D.Adj x y ∨ D.Adj y x := by
  obtain ⟨hx0,hxp⟩ := Finset.mem_inter.mp hx
  obtain ⟨hy0,hyp⟩ := Finset.mem_inter.mp hy
  obtain ⟨z,hzp,hxz,hyz⟩ := L.shared_packeted_child hx0 hy0
  obtain ⟨i,_,hix⟩ := Finset.mem_biUnion.mp hxp
  obtain ⟨j,_,hjy⟩ := Finset.mem_biUnion.mp hyp
  obtain ⟨k,_,hkz⟩ := Finset.mem_biUnion.mp hzp
  obtain ⟨hix,hxs⟩ := Finset.mem_inter.mp hix
  obtain ⟨hjy,hys⟩ := Finset.mem_inter.mp hjy
  obtain ⟨hkz,hzs⟩ := Finset.mem_inter.mp hkz
  have hind : D.noIndependentThreeOn (· ∈ D.outNeighbors a) := by
    simpa only [noIndependentThreeOn,noIndependentThreeOut,mem_outNeighbors] using L.localIndep
  exact comparable_packeted_parents_on L.F L.noShort hind L.rows hxs hys hzs
    (mem_outNeighbors.mp hix) (mem_outNeighbors.mp hjy) (mem_outNeighbors.mp hkz) hxz hyz hne

/-- Bound the whole set of potential root-row repeats. In the nonempty
covered case the correction is the *specific* bad output set of its terminal,
not the mass of all bad vertices. -/
theorem covered_noGood_terminal_bound (L : D.DeficitFrame w a d s e) :
    mass w L.noGoodOutput ≤ mass w L.unpacketed ∨
    ∃ t ∈ L.noGoodOutput ∩ L.packets,
      (∀ x ∈ L.noGoodOutput ∩ L.packets, x = t ∨ D.Adj x t) ∧
      D.outNeighbors t ∩ D.strictSecondOut a ⊆ L.bad ∧
      mass w L.noGoodOutput ≤ mass w L.unpacketed + e +
        mass w (D.outNeighbors t ∩ D.strictSecondOut a) := by
  classical
  let T := L.noGoodOutput ∩ L.packets
  have hsplit : L.noGoodOutput ⊆ L.unpacketed ∪ T := by
    intro x hx
    by_cases hxp : x ∈ L.packets
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,hxp⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1,hxp⟩)
  have hsplitw := (mass_le_of_subset w hsplit).trans (mass_union_le_sum w _ _)
  by_cases hn : T.Nonempty
  · have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
    obtain ⟨t,ht,hterm⟩ := exists_last_in_clique h3 T hn
      (fun _ hx _ hy hne => L.covered_noGood_comparable hx hy hne)
    have htg := (Finset.mem_inter.mp ht).1
    obtain ⟨hts,hng⟩ := Finset.mem_filter.mp htg
    refine Or.inr ⟨t,ht,hterm,?_,?_⟩
    · intro x hx
      obtain ⟨htx,hax⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨hax,fun hg => hng x hg (mem_outNeighbors.mp htx)⟩
    · let R := D.layerRow a t
      let E := D.outNeighbors t ∩ D.strictSecondOut a
      have hs : T ∪ R ⊆ D.outNeighbors a := by
        intro x hx
        rcases Finset.mem_union.mp hx with ht | hr
        · exact (Finset.mem_filter.mp (Finset.mem_inter.mp ht).1).1
        · exact (Finset.mem_inter.mp hr).2
      have hdis : Disjoint T R := by
        apply Finset.disjoint_left.mpr
        intro x hx hr
        have htx := mem_outNeighbors.mp (Finset.mem_inter.mp hr).1
        rcases hterm x hx with he | hxt
        · subst x
          exact D.loopless t htx
        · exact h3.not_adj_symm htx hxt
      have hTR : mass w T + mass w R ≤ mass w (D.outNeighbors a) := by
        calc
          _ = mass w (T ∪ R) := (Finset.sum_union hdis).symm
          _ ≤ _ := mass_le_of_subset w hs
      have hout : D.outNeighbors t ⊆ R ∪ E := by
        intro x hx
        have hat := mem_outNeighbors.mp hts
        rcases Finset.mem_union.mp (outNeighbors_subset_two_layers hat (h3.not_adj_symm hat) hx) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,h⟩)
      have hRE : d ≤ mass w R + mass w E :=
        (L.minWeight t).trans ((mass_le_of_subset w hout).trans (mass_union_le_sum w _ _))
      have hr := L.rootWeight
      change mass w L.noGoodOutput ≤ mass w L.unpacketed + e + mass w E
      omega
  · left
    have ht := Finset.not_nonempty_iff_eq_empty.mp hn
    simpa only [ht,mass,Finset.sum_empty,Nat.add_zero] using hsplitw

/-- The last safe vertex of the neutral clique, and the actual last vertex.
The safe one is strictly earlier. -/
structure SafeCut (L : D.DeficitFrame w a d s e) where
  p : V
  z : V
  pIn : p ∈ L.F.neutralSet
  zIn : z ∈ L.F.neutralSet
  safeP : D.outNeighbors p ⊆ D.strictSecondOut a ∪ L.F.neutralSet
  lastP : ∀ x ∈ L.F.neutralSet, D.outNeighbors x ⊆ D.strictSecondOut a ∪ L.F.neutralSet →
    x = p ∨ D.Adj x p
  lastZ : ∀ x ∈ L.F.neutralSet, x = z ∨ D.Adj x z
  pz : D.Adj p z

private theorem mass_second_lt (L : D.DeficitFrame w a d s e) :
    mass w (D.strictSecondOut a) < d := by
  have h := L.deficit
  have h' := L.positive
  omega

theorem exists_safeCut (L : D.DeficitFrame w a d s e) : Nonempty (SafeCut L) := by
  obtain ⟨y,hy⟩ := L.common_nonempty
  obtain ⟨k,hk,_,_,hs⟩ := common_child_has_safe_target L.F L.noShort L.localIndep L.rows
    (L.mem_common.mp hy).2 w (L.minWeight y) L.mass_second_lt
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  obtain ⟨p,hp,hps,hpl,z,hz,hzl,hpz,_⟩ := exists_last_safe_before_last L.F.neutralSet
    (D.strictSecondOut a) h3 (fun _ hx _ hy hne => L.F.neutralSet_comparable L.noShort L.globalIndep hx hy hne)
    ⟨k,hk,hs⟩ w L.minWeight L.mass_second_lt
  exact ⟨⟨p,z,hp,hz,hps,hpl,hzl,hpz⟩⟩

variable {L : D.DeficitFrame w a d s e}

def SafeCut.pre (K : SafeCut L) : Finset V :=
  L.F.neutralSet.filter (fun x => x = K.p ∨ D.Adj x K.p)

def SafeCut.post (K : SafeCut L) : Finset V :=
  L.F.neutralSet.filter (fun x => D.Adj K.p x)

theorem SafeCut.good_neutral_target_pre (K : SafeCut L) {x y : V} (hy : y ∈ L.good)
    (hx : x ∈ L.F.neutralSet) (hyx : D.Adj y x) : x ∈ K.pre := by
  exact Finset.mem_filter.mpr ⟨hx,good_neutral_target_in_prefix L.F L.noShort L.localIndep
    L.globalIndep L.rows K.pIn K.safeP K.lastP hx hyx (L.mem_good.mp hy).2⟩

theorem SafeCut.good_reaches_post (K : SafeCut L) {x y : V} (hy : y ∈ L.good) (hx : x ∈ K.post) :
    ∃ v ∈ K.pre, D.Adj y v ∧ D.Adj v x := by
  obtain ⟨hxc,hpx⟩ := Finset.mem_filter.mp hx
  obtain ⟨v,hv,hyv,hvx⟩ := good_reaches_suffix L.F L.noShort L.localIndep L.globalIndep L.rows
    K.pIn K.safeP K.lastP hxc hpx (L.mem_good.mp hy).2 w (L.minWeight y) L.mass_second_lt
  exact ⟨v,K.good_neutral_target_pre hy hv hyv,hyv,hvx⟩

theorem SafeCut.good_sends_pre (K : SafeCut L) {y : V} (hy : y ∈ L.good) :
    ∃ v ∈ K.pre, D.Adj y v := by
  have hz : K.z ∈ K.post := Finset.mem_filter.mpr ⟨K.zIn,K.pz⟩
  obtain ⟨v,hv,hyv,_⟩ := K.good_reaches_post hy hz
  exact ⟨v,hv,hyv⟩

/-- The last safe point has no good output. -/
theorem SafeCut.p_never_hits_good (K : SafeCut L) {y : V} (hy : y ∈ L.good) : ¬ D.Adj K.p y := by
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  obtain ⟨v,hv,hyv⟩ := K.good_sends_pre hy
  intro hpy
  rcases (Finset.mem_filter.mp hv).2 with he | hvp
  · exact h3.not_adj_symm hpy (he ▸ hyv)
  · exact h3.not_triangle hpy hyv hvp

/-- Good targets and the unsafe suffix are completely nonadjacent. -/
theorem SafeCut.post_neutral_good (K : SafeCut L) {q y : V}
    (hq : q ∈ K.post) (hy : y ∈ L.good) : D.nonAdjacentPair q y := by
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  obtain ⟨hqc,hpq⟩ := Finset.mem_filter.mp hq
  obtain ⟨v,_,hyv,hvq⟩ := K.good_reaches_post hy hq
  refine ⟨?_,h3.not_triangle hyv hvq,?_⟩
  · intro he
    subst q
    exact h3.not_adj_symm hyv hvq
  · intro hyq
    rcases (Finset.mem_filter.mp (K.good_neutral_target_pre hy hqc hyq)).2 with he | hqp
    · exact D.loopless K.p (he ▸ hpq)
    · exact h3.not_adj_symm hpq hqp

/-- A suffix output lying in the first layer cannot itself send to a good
point, since good points return to the suffix in at most two steps. -/
theorem SafeCut.post_first_output_noGood (K : SafeCut L) {q x : V}
    (hq : q ∈ K.post) (hx : x ∈ D.outNeighbors a) (hqx : D.Adj q x) : x ∈ L.noGoodOutput := by
  refine Finset.mem_filter.mpr ⟨hx,?_⟩
  intro y hy hxy
  obtain ⟨v,_,hyv,hvq⟩ := K.good_reaches_post hy hq
  exact reachesInTwo_asymm L.noShort (Or.inr ⟨x,hqx,hxy⟩) (Or.inr ⟨v,hyv,hvq⟩)

private theorem no_four_return {x y z t : V} (hf : ¬ D.HasCycleAtMost 4)
    (hxy : D.Adj x y) (hyz : D.Adj y z) (hzt : D.Adj z t) (htx : D.Adj t x) : False :=
  reachesInTwo_asymm hf (Or.inr ⟨y,hxy,hyz⟩) (Or.inr ⟨t,hzt,htx⟩)

private theorem output_outside_second (L : D.DeficitFrame w a d s e) (v : V) :
    ∃ r, D.Adj v r ∧ r ∉ D.strictSecondOut a := by
  by_contra! h
  have sub : D.outNeighbors v ⊆ D.strictSecondOut a :=
    fun r hr => h r (mem_outNeighbors.mp hr)
  exact (Nat.not_le_of_lt L.mass_second_lt) ((L.minWeight v).trans (mass_le_of_subset w sub))

private theorem at_most_two_missed_hits_three : ∀ b : Fin 5 → Bool,
    (∑ j : Fin 5, if b j = true then 0 else 1) ≤ 2 →
    ∀ i, b i = true ∨ b (i+1) = true ∨ b (i+1+1) = true := by decide

private theorem at_most_two_missed_has_gap : ∀ b : Fin 5 → Bool,
    (∑ j : Fin 5, if b j = true then 0 else 1) ≤ 2 →
    ∃ i, b i = true ∧ b (i+2) = true := by decide

/-- Three or more pentagon inputs force every first-layer vertex to reach
the target within three steps; in particular the target sends to none of them. -/
theorem low_miss_cannot_hit_first (L : D.DeficitFrame w a d s e) {c x : V}
    (hm : D.missedParentCount L.F.f c ≤ 2) (hx : D.Adj a x) : ¬ D.Adj c x := by
  let b := fun i => decide (D.Adj (L.F.f i) c)
  have hb : (∑ i : Fin 5, if b i = true then 0 else 1) ≤ 2 := by
    simpa [b,missedParentCount] using hm
  obtain ⟨i,hi,hj⟩ := accesses_consecutive_anchors L.F L.noShort L.localIndep L.rows hx
  have hflags : D.Adj (L.F.f i) c ∨ D.Adj (L.F.f (i+1)) c ∨ D.Adj (L.F.f (i+1+1)) c := by
    simpa [b] using at_most_two_missed_hits_three b hb i
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  intro hcx
  have hclose {j : Fin 5} (h : x = L.F.f j ∨ D.Adj x (L.F.f j)) (hjc : D.Adj (L.F.f j) c) :
      False := by
    rcases h with he | h'
    · exact h3.not_adj_symm hjc (he ▸ hcx)
    · exact h3.not_triangle h' hjc hcx
  rcases hflags with h | h | h
  · exact hclose hi h
  · exact hclose hj h
  · rcases hj with he | h'
    · exact h3.not_triangle (L.F.edge (i+1)) h (he ▸ hcx)
    · exact no_four_return L.noShort h' (L.F.edge (i+1)) h hcx

private theorem exterior_neutral_parent (L : D.DeficitFrame w a d s e) {r c : V}
    (hr : r ∉ D.outNeighbors a ∪ D.strictSecondOut a) {i : Fin 5}
    (hic : D.Adj (L.F.f i) c) (hcr : D.Adj c r) : D.nonAdjacentPair r (L.F.f i) := by
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  have haf := mem_outNeighbors.mp (L.F.mem i)
  refine ⟨?_,h3.not_triangle hic hcr,?_⟩
  · intro he
    exact hr (he ▸ Finset.mem_union_left _ (L.F.mem i))
  · intro h
    exact hr (outNeighbors_subset_two_layers haf (h3.not_adj_symm haf) (mem_outNeighbors.mpr h))

private theorem comparable_through_two_neutrals (L : D.DeficitFrame w a d s e) {r p x y : V}
    (hrp : r ≠ p) (hrx : D.nonAdjacentPair r x) (hry : D.nonAdjacentPair r y)
    (hpx : D.nonAdjacentPair p x) (hpy : D.nonAdjacentPair p y) (hxy : D.nonAdjacentPair x y) :
    D.Adj r p ∨ D.Adj p r := by
  by_contra! h
  exact L.globalIndep r p x y ⟨hrp,h.1,h.2⟩ hrx hry hpx hpy hxy

private theorem SafeCut.z_child_not_neutral (K : SafeCut L) {c : V} (hc : D.Adj K.z c) :
    c ∉ L.F.neutralSet := by
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  intro h
  rcases K.lastZ c h with he | hcz
  · exact D.loopless K.z (he ▸ hc)
  · exact h3.not_adj_symm hc hcz

private theorem SafeCut.z_grandchild_not_neutral (K : SafeCut L) {c r : V}
    (hc : D.Adj K.z c) (hr : D.Adj c r) : r ∉ L.F.neutralSet := by
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  intro h
  rcases K.lastZ r h with he | hrz
  · exact h3.not_adj_symm hc (he ▸ hr)
  · exact h3.not_triangle hc hr hrz

/-- A common child of the last safe and last neutral points must miss at
least three pentagon inputs; the calculation uses the actual arbitrary root. -/
theorem SafeCut.shared_pz_high (K : SafeCut L) {c : V} (hpc : D.Adj K.p c) (hzc : D.Adj K.z c) :
    c ∈ L.high := by
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  have hca := (Finset.mem_union.mp (K.safeP (mem_outNeighbors.mpr hpc))).resolve_right
    (K.z_child_not_neutral hzc)
  refine Finset.mem_filter.mpr ⟨hca,?_⟩
  by_contra! h
  have hm : D.missedParentCount L.F.f c ≤ 2 := by omega
  obtain ⟨r,hcr,hra⟩ := L.output_outside_second c
  have hrc := K.z_grandchild_not_neutral hzc hcr
  have hrs : r ∉ D.outNeighbors a := fun hr => L.low_miss_cannot_hit_first hm (mem_outNeighbors.mp hr) hcr
  have hrb : r ∉ D.outNeighbors a ∪ D.strictSecondOut a := fun h => (Finset.mem_union.mp h).elim hrs hra
  let b := fun i => decide (D.Adj (L.F.f i) c)
  have hb : (∑ i : Fin 5, if b i = true then 0 else 1) ≤ 2 := by
    simpa [b,missedParentCount] using hm
  obtain ⟨i,hi,hj⟩ := at_most_two_missed_has_gap b hb
  have hi' : D.Adj (L.F.f i) c := by simpa [b] using hi
  have hj' : D.Adj (L.F.f (i+2)) c := by simpa [b] using hj
  have hrp : r ≠ K.p := by intro he; exact hrc (he ▸ K.pIn)
  rcases L.comparable_through_two_neutrals hrp (L.exterior_neutral_parent hrb hi' hcr)
      (L.exterior_neutral_parent hrb hj' hcr) ((L.F.mem_neutralSet.mp K.pIn) i)
      ((L.F.mem_neutralSet.mp K.pIn) (i+2)) (L.F.neutral_gap L.noShort i) with hrp | hpr
  · exact h3.not_triangle hpc hcr hrp
  · exact (Finset.mem_union.mp (K.safeP (mem_outNeighbors.mpr hpr))).elim hra hrc

private theorem low_miss_gap_inputs (L : D.DeficitFrame w a d s e) {c : V}
    (hm : D.missedParentCount L.F.f c ≤ 2) : ∃ i, D.Adj (L.F.f i) c ∧ D.Adj (L.F.f (i+2)) c := by
  let b := fun i => decide (D.Adj (L.F.f i) c)
  have hb : (∑ i : Fin 5, if b i = true then 0 else 1) ≤ 2 := by
    simpa [b,missedParentCount] using hm
  obtain ⟨i,hi,hj⟩ := at_most_two_missed_has_gap b hb
  exact ⟨i,by simpa [b] using hi,by simpa [b] using hj⟩

/-- An unpacketed first-layer vertex sends to a parent of every target
missing at most two inputs; otherwise two independent parent anchors
complete an independent triple inside the first layer. -/
theorem packeted_if_no_low_miss_parent (L : D.DeficitFrame w a d s e) {x c : V}
    (hx : D.Adj a x) (hm : D.missedParentCount L.F.f c ≤ 2)
    (hn : ∀ i, D.Adj (L.F.f i) c → ¬ D.Adj x (L.F.f i)) : x ∈ L.packets := by
  classical
  by_contra h
  have hno (i : Fin 5) : ¬ D.Adj (L.F.f i) x := fun h' =>
    h (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_inter.mpr
      ⟨mem_outNeighbors.mpr h',mem_outNeighbors.mpr hx⟩⟩)
  have hne (i : Fin 5) : x ≠ L.F.f i := by
    intro he
    have prev : ∀ i : Fin 5, i+4+1=i := by decide
    have edge := L.F.edge (i+4)
    rw [prev i,← he] at edge
    exact hno (i+4) edge
  obtain ⟨i,hi,hj⟩ := L.low_miss_gap_inputs hm
  exact L.localIndep x (L.F.f i) (L.F.f (i+2)) hx (mem_outNeighbors.mp (L.F.mem i))
    (mem_outNeighbors.mp (L.F.mem (i+2))) ⟨hne i,hn i hi,hno i⟩
    ⟨hne _,hn _ hj,hno _⟩ (L.F.neutral_gap L.noShort i)

private theorem SafeCut.no_exterior_after_shared_low (K : SafeCut L) {c k r : V}
    (hm : D.missedParentCount L.F.f c ≤ 2) (hpc : D.Adj K.p c)
    (hck : D.Adj c k) (hkr : D.Adj k r)
    (hrb : r ∉ D.outNeighbors a ∪ D.strictSecondOut a) (hrc : r ∉ L.F.neutralSet) : False := by
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  have hn (i : Fin 5) (hic : D.Adj (L.F.f i) c) : D.nonAdjacentPair r (L.F.f i) := by
    have haf := mem_outNeighbors.mp (L.F.mem i)
    refine ⟨fun he => hrb (he ▸ Finset.mem_union_left _ (L.F.mem i)),
      fun hri => no_four_return L.noShort hic hck hkr hri,?_⟩
    intro hir
    exact hrb (outNeighbors_subset_two_layers haf (h3.not_adj_symm haf) (mem_outNeighbors.mpr hir))
  obtain ⟨i,hi,hj⟩ := L.low_miss_gap_inputs hm
  have hrp : r ≠ K.p := by intro he; exact hrc (he ▸ K.pIn)
  rcases L.comparable_through_two_neutrals hrp (hn _ hi) (hn _ hj)
      ((L.F.mem_neutralSet.mp K.pIn) i) ((L.F.mem_neutralSet.mp K.pIn) (i+2))
      (L.F.neutral_gap L.noShort i) with hrp | hpr
  · exact no_four_return L.noShort hpc hck hkr hrp
  · exact (Finset.mem_union.mp (K.safeP (mem_outNeighbors.mpr hpr))).elim
      (fun h => hrb (Finset.mem_union_right _ h)) hrc

/-- Common p/y targets are bad: no good output from p is possible, and a
neutral target hit by y would lie in p's own prefix. -/
theorem SafeCut.shared_py_bad (K : SafeCut L) {y c : V} (hy : y ∈ L.common)
    (hpc : D.Adj K.p c) (hyc : D.Adj y c) : c ∈ L.bad := by
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  have hn : c ∉ L.F.neutralSet := by
    intro hcn
    rcases (Finset.mem_filter.mp (K.good_neutral_target_pre (L.common_subset_good hy) hcn hyc)).2 with he | hcp
    · exact D.loopless K.p (he ▸ hpc)
    · exact h3.not_adj_symm hpc hcp
  have hca := (Finset.mem_union.mp (K.safeP (mem_outNeighbors.mpr hpc))).resolve_right hn
  exact Finset.mem_sdiff.mpr ⟨hca,fun h => K.p_never_hits_good h hpc⟩

/-- The delicate two-miss shared-target case: there is a covered no-good
vertex x that blocks every terminal t at or after x from sending to c. Thus
these low-miss shared targets cannot be charged again to the terminal row. -/
theorem SafeCut.shared_py_low_has_blocker (K : SafeCut L) {y c : V} (hy : y ∈ L.common)
    (hpc : D.Adj K.p c) (hyc : D.Adj y c) (hm : D.missedParentCount L.F.f c ≤ 2) :
    ∃ x ∈ L.noGoodOutput ∩ L.packets, ∀ t, (x = t ∨ D.Adj x t) → ¬ D.Adj t c := by
  classical
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  obtain ⟨k,hck,hka⟩ := L.output_outside_second c
  have hkc := (Finset.mem_union.mp (common_child_rows_confined L.F L.noShort L.localIndep L.rows
    (L.mem_common.mp hy).2 hyc (mem_outNeighbors.mpr hck))).resolve_left hka
  have hneq : k ≠ K.p := fun he => h3.not_adj_symm hpc (he ▸ hck)
  have hkp : ¬ D.Adj k K.p := h3.not_triangle hpc hck
  have hpk := (L.F.neutralSet_comparable L.noShort L.globalIndep hkc K.pIn hneq).resolve_left hkp
  have hpost : k ∈ K.post := Finset.mem_filter.mpr ⟨hkc,hpk⟩
  have hunsafe : ¬ D.outNeighbors k ⊆ D.strictSecondOut a ∪ L.F.neutralSet :=
    fun h => (K.lastP k hkc h).elim hneq hkp
  obtain ⟨x,hxk,hxout⟩ := Finset.not_subset.mp hunsafe
  have hkx := mem_outNeighbors.mp hxk
  have hxa : x ∉ D.strictSecondOut a := fun h => hxout (Finset.mem_union_left _ h)
  have hxc : x ∉ L.F.neutralSet := fun h => hxout (Finset.mem_union_right _ h)
  have hxs : x ∈ D.outNeighbors a := by
    by_contra h
    exact K.no_exterior_after_shared_low hm hpc hck hkx
      (fun j => (Finset.mem_union.mp j).elim h hxa) hxc
  have hng := K.post_first_output_noGood hpost hxs hkx
  have hpack := L.packeted_if_no_low_miss_parent (mem_outNeighbors.mp hxs) hm
    (fun i hic hxi => no_four_return L.noShort hck hkx hxi hic)
  refine ⟨x,Finset.mem_inter.mpr ⟨hng,hpack⟩,?_⟩
  intro t ht htc
  rcases ht with he | hxt
  · exact h3.not_triangle hck hkx (he.symm ▸ htc)
  · exact no_four_return L.noShort hck hkx hxt htc

private theorem first_misses_neutral (L : D.DeficitFrame w a d s e) {x : V}
    (hx : D.Adj a x) : x ∉ L.F.neutralSet := by
  intro hc
  exact L.localIndep x (L.F.f 0) (L.F.f (0+2)) hx (mem_outNeighbors.mp (L.F.mem 0))
    (mem_outNeighbors.mp (L.F.mem (0+2))) ((L.F.mem_neutralSet.mp hc) 0)
    ((L.F.mem_neutralSet.mp hc) (0+2)) (L.F.neutral_gap L.noShort 0)

private theorem first_disjoint_second_neutral (L : D.DeficitFrame w a d s e) :
    Disjoint (D.outNeighbors a) (D.strictSecondOut a ∪ L.F.neutralSet) := by
  apply Finset.disjoint_left.mpr
  intro x hx hc
  rcases Finset.mem_union.mp hc with h | h
  · exact (mem_strictSecondOut.mp h).2.2 (mem_outNeighbors.mp hx)
  · exact L.first_misses_neutral (mem_outNeighbors.mp hx) h

/-- A common target has no row intersection with the last neutral point:
a putative shared child's row must stay in the second layer and neutral
clique, yet its output escaping the second layer cannot return to the clique. -/
theorem SafeCut.yz_disjoint (K : SafeCut L) {y : V} (hy : y ∈ L.common) :
    Disjoint (D.outNeighbors y) (D.outNeighbors K.z) := by
  apply Finset.disjoint_left.mpr
  intro c hyc hzc
  obtain ⟨r,hcr,hra⟩ := L.output_outside_second c
  have hout := common_child_rows_confined L.F L.noShort L.localIndep L.rows
    (L.mem_common.mp hy).2 (mem_outNeighbors.mp hyc) (mem_outNeighbors.mpr hcr)
  exact (Finset.mem_union.mp hout).elim hra (K.z_grandchild_not_neutral (mem_outNeighbors.mp hzc) hcr)

/-- Full repeated mass in the four comparison rows, with the minimum-root
error replaced by the actual excess e. No disjointness between the error
classes bad and high is assumed. -/
theorem SafeCut.repeat_budget (K : SafeCut L) {y : V} (hy : y ∈ L.common) :
    mass w (D.outNeighbors a ∩ D.outNeighbors K.z) +
      mass w (D.outNeighbors K.p ∩ D.outNeighbors y) +
      mass w (D.outNeighbors K.p ∩ D.outNeighbors K.z) ≤
      mass w L.unpacketed + e + mass w L.bad + mass w L.high := by
  classical
  let R := D.outNeighbors K.p ∩ D.outNeighbors y
  let Z := D.outNeighbors K.p ∩ D.outNeighbors K.z
  let T := L.noGoodOutput ∩ L.packets
  have hzpost : K.z ∈ K.post := Finset.mem_filter.mpr ⟨K.zIn,K.pz⟩
  have haz : D.outNeighbors a ∩ D.outNeighbors K.z ⊆ L.noGoodOutput := by
    intro x hx
    obtain ⟨ha,hz⟩ := Finset.mem_inter.mp hx
    exact K.post_first_output_noGood hzpost ha (mem_outNeighbors.mp hz)
  have hR : R ⊆ L.bad := by
    intro c hc
    obtain ⟨hp,hy'⟩ := Finset.mem_inter.mp hc
    exact K.shared_py_bad hy (mem_outNeighbors.mp hp) (mem_outNeighbors.mp hy')
  have hZ : Z ⊆ L.high := by
    intro c hc
    obtain ⟨hp,hz⟩ := Finset.mem_inter.mp hc
    exact K.shared_pz_high (mem_outNeighbors.mp hp) (mem_outNeighbors.mp hz)
  have hwaz := mass_le_of_subset w haz
  change _ + mass w R + mass w Z ≤ _
  rcases L.covered_noGood_terminal_bound with hsmall | ⟨t,ht,hterm,hbad,hbig⟩
  · have hr := mass_le_of_subset w hR
    have hz := mass_le_of_subset w hZ
    omega
  · let E := D.outNeighbors t ∩ D.strictSecondOut a
    have hER : E ∪ R ⊆ L.bad := Finset.union_subset hbad hR
    have hcommon : E ∩ R ⊆ L.high := by
      intro c hc
      obtain ⟨he,hr⟩ := Finset.mem_inter.mp hc
      obtain ⟨htc,hca⟩ := Finset.mem_inter.mp he
      obtain ⟨hpc,hyc⟩ := Finset.mem_inter.mp hr
      refine Finset.mem_filter.mpr ⟨hca,?_⟩
      by_contra! hh
      have hm : D.missedParentCount L.F.f c ≤ 2 := by omega
      obtain ⟨v,hv,hvblock⟩ := K.shared_py_low_has_blocker hy
        (mem_outNeighbors.mp hpc) (mem_outNeighbors.mp hyc) hm
      exact hvblock t (hterm v hv) (mem_outNeighbors.mp htc)
    have hdis : Disjoint (E ∩ R) Z := by
      apply Finset.disjoint_left.mpr
      intro c hc hz
      exact Finset.disjoint_left.mp (K.yz_disjoint hy)
        (Finset.mem_inter.mp (Finset.mem_inter.mp hc).2).2 (Finset.mem_inter.mp hz).2
    have hEH : mass w (E ∩ R) + mass w Z ≤ mass w L.high := by
      calc
        _ = mass w ((E ∩ R) ∪ Z) := (Finset.sum_union hdis).symm
        _ ≤ _ := mass_le_of_subset w (Finset.union_subset hcommon hZ)
    have hEB := mass_le_of_subset w hER
    have hu := mass_union_inter_eq w E R
    change mass w L.noGoodOutput ≤ mass w L.unpacketed + e + mass w E at hbig
    omega

private theorem mass_all_indicator (w : V → ℕ) (T : Finset V) :
    mass w T = ∑ x : V, if x ∈ T then w x else 0 := by
  rw [← Finset.sum_filter]
  simp [mass]

/-- Exact pattern count for four rows. Only their second row may cover U;
three specified pairs are disjoint. -/
private theorem four_rows_indicator (w : V → ℕ) (S Y P Z U : Finset V)
    (hSY : Disjoint S Y) (hSP : Disjoint S P) (hYZ : Disjoint Y Z)
    (hSU : Disjoint S U) (hPU : Disjoint P U) (hZU : Disjoint Z U) :
    mass w S + mass w Y + mass w P + mass w Z + mass w U ≤
      mass w Finset.univ + mass w (Y ∩ U) + mass w (S ∩ Z) + mass w (P ∩ Y) + mass w (P ∩ Z) := by
  classical
  simp only [mass_all_indicator, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have a : x ∈ S → x ∈ Y → False := fun h j => Finset.disjoint_left.mp hSY h j
  have b : x ∈ S → x ∈ P → False := fun h j => Finset.disjoint_left.mp hSP h j
  have c : x ∈ Y → x ∈ Z → False := fun h j => Finset.disjoint_left.mp hYZ h j
  have d : x ∈ S → x ∈ U → False := fun h j => Finset.disjoint_left.mp hSU h j
  have e : x ∈ P → x ∈ U → False := fun h j => Finset.disjoint_left.mp hPU h j
  have f : x ∈ Z → x ∈ U → False := fun h j => Finset.disjoint_left.mp hZU h j
  by_cases hs : x ∈ S <;> by_cases hy : x ∈ Y <;> by_cases hp : x ∈ P <;>
    by_cases hz : x ∈ Z <;> by_cases hu : x ∈ U <;>
    simp_all only [Finset.mem_univ,Finset.mem_inter,ite_true,ite_false,true_and,false_and,
      and_true,and_false] <;> omega

/-- **Arbitrary-root four-row inequality.** The second layer loss s and the
first-layer excess e are distinct. The excess is charged just once, with no
minimum-degree condition at the root. -/
theorem SafeCut.four_row_inequality (K : SafeCut L) {y : V} (hy : y ∈ L.common) :
    4*d + 4*s ≤ mass w Finset.univ + mass w (D.outNeighbors y ∩ L.common) + e := by
  classical
  have hsy : Disjoint (D.outNeighbors a) (D.outNeighbors y) := by
    apply Finset.disjoint_left.mpr
    intro c hs hyc
    exact Finset.disjoint_left.mp L.first_disjoint_second_neutral hs
      (good_row_confined L.F L.noShort L.localIndep L.rows (L.mem_good.mp (L.common_subset_good hy)).2 hyc)
  have hsp : Disjoint (D.outNeighbors a) (D.outNeighbors K.p) := by
    apply Finset.disjoint_left.mpr
    exact fun c hs hp => Finset.disjoint_left.mp L.first_disjoint_second_neutral hs (K.safeP hp)
  have hsu : Disjoint (D.outNeighbors a) L.common := by
    apply Finset.disjoint_left.mpr
    exact fun c hs hc => (mem_strictSecondOut.mp (L.mem_common.mp hc).1).2.2 (mem_outNeighbors.mp hs)
  have hpu : Disjoint (D.outNeighbors K.p) L.common := by
    apply Finset.disjoint_left.mpr
    exact fun c hp hc => K.p_never_hits_good (L.common_subset_good hc) (mem_outNeighbors.mp hp)
  have hzpost : K.z ∈ K.post := Finset.mem_filter.mpr ⟨K.zIn,K.pz⟩
  have hzu : Disjoint (D.outNeighbors K.z) L.common := by
    apply Finset.disjoint_left.mpr
    exact fun c hz hc => (K.post_neutral_good hzpost (L.common_subset_good hc)).2.1 (mem_outNeighbors.mp hz)
  have hcount := four_rows_indicator w _ _ _ _ _ hsy hsp (K.yz_disjoint hy) hsu hpu hzu
  have hrep := K.repeat_budget hy
  have hbud := L.common_budget
  have hroot := L.rootWeight
  have hp := L.minWeight K.p
  have hz := L.minWeight K.z
  have hymin := L.minWeight y
  omega

private theorem root_outside_neutral (L : D.DeficitFrame w a d s e) : a ∉ L.F.neutralSet := by
  intro h
  exact ((L.F.mem_neutralSet.mp h) 0).2.1 (mem_outNeighbors.mp (L.F.mem 0))

private theorem SafeCut.p_neutral_root (K : SafeCut L) : D.nonAdjacentPair K.p a := by
  have hneq : K.p ≠ a := fun h => L.root_outside_neutral ((congrArg (fun v : V => v ∈ L.F.neutralSet) h).mp K.pIn)
  refine ⟨hneq,?_,fun h => L.first_misses_neutral h K.pIn⟩
  intro hpa
  rcases Finset.mem_union.mp (K.safeP (mem_outNeighbors.mpr hpa)) with h | h
  · exact (mem_strictSecondOut.mp h).2.1 rfl
  · exact L.root_outside_neutral h

/-- Once the common-target pentagon exists, every suffix point sends to the
original root. This assertion does not assume that the neutral clique is
disjoint from the second layer. -/
theorem SafeCut.post_sends_root (K : SafeCut L) (G : D.PentagonIn L.common) {q : V}
    (hq : q ∈ K.post) : D.Adj q a := by
  have hqc := (Finset.mem_filter.mp hq).1
  have hneq : q ≠ a := fun h => L.root_outside_neutral (h ▸ hqc)
  have haq : ¬ D.Adj a q := fun h => L.first_misses_neutral h hqc
  by_contra h
  let j : Fin 5 := 0+2
  have h0 := G.mem 0
  have hj := G.mem j
  exact L.globalIndep q a (G.f 0) (G.f j) ⟨hneq,h,haq⟩
    (K.post_neutral_good hq (L.common_subset_good h0))
    (K.post_neutral_good hq (L.common_subset_good hj))
    (strictSecond_neutral_root L.noShort (L.mem_common.mp h0).1)
    (strictSecond_neutral_root L.noShort (L.mem_common.mp hj).1) (G.neutral_gap L.noShort 0)

theorem SafeCut.second_cannot_send_post (K : SafeCut L) (G : D.PentagonIn L.common) {c q : V}
    (hc : c ∈ D.strictSecondOut a) (hq : q ∈ K.post) : ¬ D.Adj c q := by
  intro hcq
  exact reachesInTwo_asymm L.noShort (Or.inr (mem_strictSecondOut.mp hc).1)
    (Or.inr ⟨q,hcq,K.post_sends_root G hq⟩)

private theorem SafeCut.pre_or_post (K : SafeCut L) {v : V} (hv : v ∈ L.F.neutralSet) :
    v ∈ K.pre ∨ v ∈ K.post := by
  by_cases h : v = K.p
  · exact Or.inl (Finset.mem_filter.mpr ⟨hv,Or.inl h⟩)
  rcases L.F.neutralSet_comparable L.noShort L.globalIndep hv K.pIn h with hvp | hpv
  · exact Or.inl (Finset.mem_filter.mpr ⟨hv,Or.inr hvp⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hv,hpv⟩)

private theorem SafeCut.pre_sends_z (K : SafeCut L) {v : V} (hv : v ∈ K.pre) : D.Adj v K.z := by
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  obtain ⟨hvc,hvp⟩ := Finset.mem_filter.mp hv
  apply (K.lastZ v hvc).resolve_left
  intro he
  subst v
  rcases hvp with h | h
  · exact D.loopless K.p (h ▸ K.pz)
  · exact h3.not_adj_symm K.pz h

private theorem SafeCut.confined_second_sends_pre (K : SafeCut L) (G : D.PentagonIn L.common)
    {v : V} (hv : v ∈ D.strictSecondOut a) (hrow : D.outNeighbors v ⊆ D.strictSecondOut a ∪ L.F.neutralSet) :
    ∃ k ∈ K.pre, D.Adj v k := by
  obtain ⟨k,hvk,hka⟩ := L.output_outside_second v
  have hkc := (Finset.mem_union.mp (hrow (mem_outNeighbors.mpr hvk))).resolve_left hka
  rcases K.pre_or_post hkc with h | h
  · exact ⟨k,h,hvk⟩
  · exact (K.second_cannot_send_post G hv h hvk).elim

private theorem SafeCut.common_reaches_z (K : SafeCut L) {y : V} (hy : y ∈ L.common) :
    D.reachesInTwo y K.z := by
  obtain ⟨v,hv,hyv⟩ := K.good_sends_pre (L.common_subset_good hy)
  exact Or.inr ⟨v,hyv,K.pre_sends_z hv⟩

private theorem SafeCut.common_child_reaches_z (K : SafeCut L) (G : D.PentagonIn L.common)
    {y v : V} (hy : y ∈ L.common) (hyv : D.Adj y v) : D.reachesInTwo v K.z := by
  have hy' := L.common_subset_good hy
  have hrow := good_row_confined L.F L.noShort L.localIndep L.rows (L.mem_good.mp hy').2
  rcases Finset.mem_union.mp (hrow (mem_outNeighbors.mpr hyv)) with hva | hvc
  · obtain ⟨k,hk,hvk⟩ := K.confined_second_sends_pre G hva
      (common_child_rows_confined L.F L.noShort L.localIndep L.rows (L.mem_common.mp hy).2 hyv)
    exact Or.inr ⟨k,hvk,K.pre_sends_z hk⟩
  · exact Or.inl (K.pre_sends_z (K.good_neutral_target_pre hy' hvc hyv))

private theorem gap_cover_not_complement : ∀ f : Fin 5 → Bool,
    (∀ i, f i = true ∨ f (i+2) = true) → ¬ (∀ i, f i = false ∨ f (i+2) = false) := by decide

private theorem complementary_gap_covers_meet : ∀ f g : Fin 5 → Bool,
    (∀ i, f i = true ∨ f (i+2) = true) → (∀ i, g i = true ∨ g (i+2) = true) →
    ∃ i, f i = true ∧ g i = true := by
  intro f g hf hg
  by_contra hn
  apply gap_cover_not_complement f hf
  have hnot (i : Fin 5) (hi : g i = true) : f i = false := by
    cases hfi : f i with
    | false => rfl
    | true => exact (hn ⟨i,hfi,hi⟩).elim
  intro i
  exact (hg i).imp (hnot i) (hnot (i+2))

private theorem common_not_neutral (L : D.DeficitFrame w a d s e) {y : V} (hy : y ∈ L.common) :
    y ∉ L.F.neutralSet := by
  intro h
  exact ((L.F.mem_neutralSet.mp h) 0).2.2 ((L.mem_common.mp hy).2 0)

/-- The last safe vertex has no second-layer child once there is a
common-target pentagon. Both opposite orientations are obtained by applying
global independence to pairs of nonconsecutive pentagon vertices. -/
theorem SafeCut.p_misses_second (K : SafeCut L) (G : D.PentagonIn L.common) {c : V}
    (hc : c ∈ D.strictSecondOut a) : ¬ D.Adj K.p c := by
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  intro hpc
  have hpnot (i : Fin 5) : ¬ D.Adj K.p (G.f i) := K.p_never_hits_good (L.common_subset_good (G.mem i))
  have hpne (i : Fin 5) : K.p ≠ G.f i := fun h => L.common_not_neutral (G.mem i) (h ▸ K.pIn)
  have hane (i : Fin 5) := strictSecond_neutral_root L.noShort (L.mem_common.mp (G.mem i)).1
  have hpg (i : Fin 5) : D.Adj (G.f i) K.p ∨ D.Adj (G.f (i+2)) K.p := by
    by_contra! h
    exact L.globalIndep K.p a (G.f i) (G.f (i+2)) K.p_neutral_root
      ⟨hpne i,hpnot i,h.1⟩ ⟨hpne _,hpnot _,h.2⟩ (hane i) (hane _) (G.neutral_gap L.noShort i)
  have hcne (i : Fin 5) : c ≠ G.f i := fun h => hpnot i (h ▸ hpc)
  have hgc (i : Fin 5) : ¬ D.Adj (G.f i) c := by
    intro hgc
    obtain ⟨k,hk,hck⟩ := K.confined_second_sends_pre G hc (common_child_rows_confined L.F L.noShort
      L.localIndep L.rows (L.mem_common.mp (G.mem i)).2 hgc)
    rcases (Finset.mem_filter.mp hk).2 with he | hkp
    · exact h3.not_adj_symm hpc (he ▸ hck)
    · exact h3.not_triangle hpc hck hkp
  have hac := strictSecond_neutral_root L.noShort hc
  have hca : D.nonAdjacentPair c a := ⟨Ne.symm hac.1,hac.2.2,hac.2.1⟩
  have hcg (i : Fin 5) : D.Adj c (G.f i) ∨ D.Adj c (G.f (i+2)) := by
    by_contra! h
    exact L.globalIndep c a (G.f i) (G.f (i+2)) hca
      ⟨hcne i,h.1,hgc i⟩ ⟨hcne _,h.2,hgc _⟩ (hane i) (hane _) (G.neutral_gap L.noShort i)
  let f := fun i => decide (D.Adj (G.f i) K.p)
  let g := fun i => decide (D.Adj c (G.f i))
  have hf : ∀ i, f i = true ∨ f (i+2) = true := by simpa [f] using hpg
  have hg : ∀ i, g i = true ∨ g (i+2) = true := by simpa [g] using hcg
  obtain ⟨i,hi,hj⟩ := complementary_gap_covers_meet f g hf hg
  have hip : D.Adj (G.f i) K.p := by simpa [f] using hi
  have hci : D.Adj c (G.f i) := by simpa [g] using hj
  exact h3.not_triangle hpc hci hip

theorem SafeCut.p_row_eq_post (K : SafeCut L) (G : D.PentagonIn L.common) :
    D.outNeighbors K.p = K.post := by
  ext c
  constructor
  · intro hc
    have hpc := mem_outNeighbors.mp hc
    have h' := (Finset.mem_union.mp (K.safeP hc)).resolve_left (fun h => K.p_misses_second G h hpc)
    exact Finset.mem_filter.mpr ⟨h',hpc⟩
  · intro hc
    exact mem_outNeighbors.mpr (Finset.mem_filter.mp hc).2

/-- Every output of z is neutral to every common-target pentagon vertex. -/
theorem SafeCut.z_row_neutral_pentagon (K : SafeCut L) (G : D.PentagonIn L.common) :
    D.outNeighbors K.z ⊆ G.neutralSet := by
  intro t ht
  have hzt := mem_outNeighbors.mp ht
  apply G.mem_neutralSet.mpr
  intro i
  have hgi := K.common_reaches_z (G.mem i)
  refine ⟨?_,?_,?_⟩
  · intro he
    have hzt' : D.Adj K.z (G.f i) := he ▸ hzt
    exact reachesInTwo_asymm L.noShort hgi (Or.inl hzt')
  · intro htg
    exact reachesInTwo_asymm L.noShort hgi (Or.inr ⟨t,hzt,htg⟩)
  · intro hgt
    exact reachesInTwo_asymm L.noShort (K.common_child_reaches_z G (G.mem i) hgt) (Or.inl hzt)

/-- Four disjoint full rows. The union misses every common target outside
the chosen y-row, not merely y itself. -/
theorem SafeCut.final_rows_bound (K : SafeCut L) (G : D.PentagonIn L.common) {y : V}
    (hy : y ∈ L.common) :
    4*d + mass w L.common ≤ mass w Finset.univ + mass w (D.outNeighbors y ∩ L.common) := by
  classical
  have h3 : D.Is3Free := fun h => L.noShort (h.mono (by decide))
  have hn : (D.outNeighbors K.z).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hm := L.minWeight K.z
    have hd := L.deficit
    have hp := L.positive
    simp [he,mass] at hm
    omega
  obtain ⟨t,ht,hterm⟩ := exists_last_in_clique h3 (D.outNeighbors K.z) hn
    (fun _ hx _ hy hne => G.neutralSet_comparable L.noShort L.globalIndep
      (K.z_row_neutral_pentagon G hx) (K.z_row_neutral_pentagon G hy) hne)
  have hzt := mem_outNeighbors.mp ht
  have hzpost : K.z ∈ K.post := Finset.mem_filter.mpr ⟨K.zIn,K.pz⟩
  have hpy : Disjoint (D.outNeighbors K.p) (D.outNeighbors y) := by
    rw [K.p_row_eq_post G]
    apply Finset.disjoint_left.mpr
    exact fun c hc hyc => (K.post_neutral_good hc (L.common_subset_good hy)).2.2 (mem_outNeighbors.mp hyc)
  have hpz : Disjoint (D.outNeighbors K.p) (D.outNeighbors K.z) := by
    rw [K.p_row_eq_post G]
    apply Finset.disjoint_left.mpr
    exact fun c hc hzc => K.z_child_not_neutral (mem_outNeighbors.mp hzc) (Finset.mem_filter.mp hc).1
  have hpt : Disjoint (D.outNeighbors K.p) (D.outNeighbors t) := by
    rw [K.p_row_eq_post G]
    apply Finset.disjoint_left.mpr
    exact fun c hc htc => K.z_grandchild_not_neutral hzt (mem_outNeighbors.mp htc) (Finset.mem_filter.mp hc).1
  have hyt : Disjoint (D.outNeighbors y) (D.outNeighbors t) := by
    apply Finset.disjoint_left.mpr
    exact fun c hyc htc => reachesInTwo_asymm L.noShort
      (K.common_child_reaches_z G hy (mem_outNeighbors.mp hyc)) (Or.inr ⟨t,hzt,mem_outNeighbors.mp htc⟩)
  have hzt' : Disjoint (D.outNeighbors K.z) (D.outNeighbors t) := by
    apply Finset.disjoint_left.mpr
    intro c hzc htc
    rcases hterm c hzc with he | hct
    · subst c
      exact D.loopless t (mem_outNeighbors.mp htc)
    · exact h3.not_adj_symm hct (mem_outNeighbors.mp htc)
  have hpu : Disjoint (D.outNeighbors K.p) L.common := by
    apply Finset.disjoint_left.mpr
    exact fun c hc hcu => K.p_never_hits_good (L.common_subset_good hcu) (mem_outNeighbors.mp hc)
  have hzu : Disjoint (D.outNeighbors K.z) L.common := by
    apply Finset.disjoint_left.mpr
    exact fun c hc hcu => (K.post_neutral_good hzpost (L.common_subset_good hcu)).2.1 (mem_outNeighbors.mp hc)
  have htu : Disjoint (D.outNeighbors t) L.common := by
    apply Finset.disjoint_left.mpr
    exact fun c hc hcu => reachesInTwo_asymm L.noShort (K.common_reaches_z hcu)
      (Or.inr ⟨t,hzt,mem_outNeighbors.mp hc⟩)
  have hcount := four_rows_indicator w _ _ _ _ _ hpy hpz hyt hpu hzu htu
  have hz' : mass w ∅ = 0 := by simp [mass]
  rw [Finset.disjoint_iff_inter_eq_empty.mp hpt,
    Finset.disjoint_iff_inter_eq_empty.mp (K.yz_disjoint hy).symm,
    Finset.disjoint_iff_inter_eq_empty.mp hzt', hz'] at hcount
  have hp := L.minWeight K.p
  have hz := L.minWeight K.z
  have ht' := L.minWeight t
  have hy' := L.minWeight y
  omega

private theorem packed_common_with_small_row (L : D.DeficitFrame w a d s e)
    (ho : ∀ y ∈ L.common, ∃ v ∈ L.common, D.Adj y v) :
    ∃ G : D.PentagonIn L.common, ∃ y ∈ L.common,
      5 * mass w (D.outNeighbors y ∩ L.common) ≤ mass w L.common := by
  classical
  have hi : D.noIndependentThreeOn (· ∈ L.common) := by
    intro x y z hx hy hz
    exact noIndependentThree_strictSecondOut L.noShort L.globalIndep a x y z
      (L.mem_common.mp hx).1 (L.mem_common.mp hy).1 (L.mem_common.mp hz).1
  obtain ⟨f,hf,_,he,hrows⟩ := exists_disjoint_five_cycle_on D L.common L.common_nonempty L.noShort hi ho
  let R := fun i : Fin 5 => D.outNeighbors (f i) ∩ L.common
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5))) R :=
    fun i _ j _ hn => hrows i j hn
  have hsub : Finset.univ.biUnion R ⊆ L.common := by
    intro c hc
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hc
    exact (Finset.mem_inter.mp hi).2
  have hsum : (∑ i : Fin 5, mass w (R i)) ≤ mass w L.common := by
    calc
      _ = mass w (Finset.univ.biUnion R) := (Finset.sum_biUnion (f := w) hdis).symm
      _ ≤ _ := mass_le_of_subset w hsub
  have hs : ∃ i : Fin 5, 5 * mass w (R i) ≤ mass w L.common := by
    by_contra! h
    have hlt : (∑ _i : Fin 5, mass w L.common) < ∑ i : Fin 5, 5*mass w (R i) :=
      Finset.sum_lt_sum (fun i _ => (h i).le) ⟨0,Finset.mem_univ _,h 0⟩
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at hlt
    omega
  obtain ⟨i,hi⟩ := hs
  exact ⟨⟨f,hf,he⟩,f i,hf i,hi⟩

/-- Internal four-row estimate at the packed root; the headline proof takes unit weights. -/
theorem sharp_excess_bound (L : D.DeficitFrame w a d s e) :
    20*d + 16*s ≤ 5 * mass w Finset.univ + 4*e := by
  obtain ⟨K⟩ := L.exists_safeCut
  by_contra! hn
  have he := L.positive
  have ho (y : V) (hy : y ∈ L.common) : ∃ z ∈ L.common, D.Adj y z := by
    by_contra hnone
    have h0 : D.outNeighbors y ∩ L.common = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (by
        intro c hc
        obtain ⟨hyc,hcu⟩ := Finset.mem_inter.mp hc
        exact hnone ⟨c,hcu,mem_outNeighbors.mp hyc⟩)
    have h := K.four_row_inequality hy
    have hzero : mass w ∅ = 0 := by simp [mass]
    rw [h0,hzero] at h
    omega
  obtain ⟨G,y,hy,hsmall⟩ := L.packed_common_with_small_row ho
  have hrows := K.final_rows_bound G hy
  have hU := L.common_budget
  omega

end DeficitFrame

/-- **Four-step Caccetta–Häggkvist for independence at most three.**
This theorem discharges the entire unrooted specification: no saturation,
weight regularity or local independence assumption is supplied. -/
theorem fourStepIndependenceThree_verified :
    TruthMines.Results.CaccettaHaggkvistGirth.FourStepIndependenceThree := by
  intro V _ _ _ D _ d hd hf hi hm
  classical
  by_contra! hn
  obtain ⟨E,he,hf',hs⟩ := exists_four_saturation D hf
  have hi' := noIndependentFour_of_arc_extension he hi
  have hm' := minOutDegree_of_arc_extension he hm
  obtain ⟨a,ha⟩ := exists_deficient_two_layer_root hf' hn
  obtain ⟨e,s,hes,⟨L⟩⟩ := deficient_root_frame hf' hs hi' hd hm' ha
  have hw := L.sharp_excess_bound
  have hcard : mass (fun _ : V => 1) (Finset.univ : Finset V) = Fintype.card V := by simp [mass]
  rw [hcard] at hw
  omega

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph
