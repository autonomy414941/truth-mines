module

public import TruthMines.Results.BermondThomassenDisjointCycles.TwoDisjointCycles


/-!
# Three Vertex-Disjoint Directed Cycles: `f(3) = 5`

Self-contained Lean 4 proof of the `k = 3` case of the Bermond–Thomassen conjecture:

* `validOutDegreeThreshold_three_five`: every nonempty finite simple loopless digraph with minimum
  out-degree at least `5` contains `3` pairwise vertex-disjoint directed cycles (first proved by
  Lichiardopol, Pór, and Sereni, *SIAM J. Discrete Math.* 23(2) (2009), 979–992; formalized here
  following the `4`-regular spanning-subdigraph argument of Bai and Manoussakis, `arXiv:1805.02999`,
  together with a self-contained split-digraph augmenting-path proof of `k`-path Menger).
* `bermondThomassenNumber_three`: `bermondThomassenNumber 3 = 5`.
-/

@[expose] public section

namespace TruthMines.Results.BermondThomassenDisjointCycles

open scoped BigOperators
open Classical

/-! ### Walk shortening, clean `X`-`Y` subpaths, and induced shortest cycles -/

/-- Every directed walk `D.IsWalk a b l` can be shortened to a vertex-simple (`Nodup`) walk from `a`
to `b` using a subset of the vertices of `a :: l`. -/
theorem Digraph.IsWalk.exists_nodup_subwalk {V : Type*} [DecidableEq V] {D : Digraph V} :
    ∀ {n : ℕ} {a b : V} {l : List V}, l.length ≤ n → D.IsWalk a b l →
      ∃ l' : List V, D.IsWalk a b l' ∧ (a :: l').Nodup ∧ ∀ z ∈ a :: l', z ∈ a :: l
  | 0, a, b, l, hlen, hw => by
    cases l with
    | nil =>
      simp only [Digraph.IsWalk] at hw
      subst hw
      exact ⟨[], rfl, List.nodup_singleton a, fun _ h => h⟩
    | cons _ _ => simp at hlen
  | n + 1, a, b, [], _, hw => by
    simp only [Digraph.IsWalk] at hw
    subst hw
    exact ⟨[], rfl, List.nodup_singleton a, fun _ h => h⟩
  | n + 1, a, b, w :: rest, hlen, hw => by
    by_cases ha : a ∈ w :: rest
    · obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem ha
      have hfull : D.IsWalk a b (l₁ ++ a :: l₂) := by rwa [hsplit] at hw
      obtain ⟨u, _, hu₂⟩ := hfull.split
      have ha_rest : D.IsWalk a b l₂ := hu₂.2
      have hlen₂ : l₂.length ≤ n := by
        have := congrArg List.length hsplit
        simp only [List.length_cons, List.length_append] at this hlen
        omega
      obtain ⟨l', hw', hnd', hsub'⟩ := Digraph.IsWalk.exists_nodup_subwalk hlen₂ ha_rest
      refine ⟨l', hw', hnd', fun z hz => ?_⟩
      rcases List.mem_cons.mp (hsub' z hz) with rfl | hzl₂
      · exact List.mem_cons_self ..
      · refine List.mem_cons_of_mem a ?_
        rw [hsplit]
        exact List.mem_append_right _ (List.mem_cons_of_mem a hzl₂)
    · have hlen_rest : rest.length ≤ n := by simp at hlen; omega
      obtain ⟨l', hw', hnd', hsub'⟩ := Digraph.IsWalk.exists_nodup_subwalk hlen_rest hw.2
      have ha_not : a ∉ w :: l' := fun h => ha (hsub' a h)
      refine ⟨w :: l', ⟨hw.1, hw'⟩, List.nodup_cons.mpr ⟨ha_not, hnd'⟩, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (hsub' z hz')

/-- An `X`-`Y`-clean directed path in `D`: a `Nodup` vertex list `p = u :: t` walking from `u ∈ X`
to `v ∈ Y` with no other vertex in `X` and no vertex other than `v` in `Y`. -/
def IsCleanPath {V : Type*} (D : Digraph V) (X Y : Finset V) (p : List V) : Prop :=
  ∃ u v : V, ∃ t : List V,
    p = u :: t ∧ u ∈ X ∧ v ∈ Y ∧ p.Nodup ∧ D.IsWalk u v t ∧
    (∀ z ∈ t, z ∉ X) ∧ (∀ z ∈ p, z ≠ v → z ∉ Y)

private theorem take_until_first_Y {V : Type*} [DecidableEq V] {D : Digraph V} {Y : Finset V} :
    ∀ {t : List V} {u v : V},
      u ∉ Y → v ∈ Y → (u :: t).Nodup → D.IsWalk u v t →
      ∃ v₁ ∈ Y, ∃ t₁ : List V,
        (u :: t₁).Nodup ∧ D.IsWalk u v₁ t₁ ∧
        (∀ z ∈ u :: t₁, z ∈ u :: t) ∧ (∀ z ∈ u :: t₁, z ≠ v₁ → z ∉ Y)
  | [], u, v, huY, hvY, _, hw => by
    simp only [Digraph.IsWalk] at hw
    subst hw
    exact absurd hvY huY
  | w :: rest, u, v, huY, hvY, hnd, hw => by
    by_cases hwY : w ∈ Y
    · have hne_uw : u ≠ w := fun h => huY (h ▸ hwY)
      refine ⟨w, hwY, [w], ?_, ⟨hw.1, rfl⟩, ?_, ?_⟩
      · simp [hne_uw]
      · intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem u (List.mem_cons_self ..)
      · intro z hz hzw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact huY
        · exact absurd rfl hzw
    · rw [List.nodup_cons] at hnd
      obtain ⟨v₁, hv₁Y, t₁', hnd', hw', hsub', hnoY'⟩ :=
        take_until_first_Y hwY hvY hnd.2 hw.2
      have hu_not : u ∉ w :: t₁' := fun h => hnd.1 (hsub' u h)
      refine ⟨v₁, hv₁Y, w :: t₁', List.nodup_cons.mpr ⟨hu_not, hnd'⟩, ⟨hw.1, hw'⟩, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem u (hsub' z hz')
      · intro z hz hzv₁
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact huY
        · exact hnoY' z hz' hzv₁

private theorem drop_until_last_X {V : Type*} [DecidableEq V] {D : Digraph V} {X : Finset V} :
    ∀ {n : ℕ} {t : List V} {u v : V},
      t.length ≤ n → u ∈ X → (u :: t).Nodup → D.IsWalk u v t →
      ∃ u₁ ∈ X, ∃ t₂ : List V,
        (u₁ :: t₂).Nodup ∧ D.IsWalk u₁ v t₂ ∧
        (∀ z ∈ u₁ :: t₂, z ∈ u :: t) ∧ (∀ z ∈ t₂, z ∉ X)
  | 0, t, u, v, hlen, huX, hnd, hw => by
    cases t with
    | nil => exact ⟨u, huX, [], hnd, hw, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons _ _ => simp at hlen
  | n + 1, t, u, v, hlen, huX, hnd, hw => by
    by_cases hex : ∃ w ∈ t, w ∈ X
    · obtain ⟨w, hwt, hwX⟩ := hex
      obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hwt
      rw [hsplit] at hw
      obtain ⟨mid, _, hw₂⟩ := hw.split
      have hw_walk : D.IsWalk w v l₂ := hw₂.2
      have hnd₂ : (w :: l₂).Nodup := by
        rw [hsplit] at hnd
        exact ((List.nodup_cons.mp hnd).2.sublist (List.suffix_append l₁ (w :: l₂)).sublist)
      have hlen₂ : l₂.length ≤ n := by
        have := congrArg List.length hsplit
        simp only [List.length_append, List.length_cons] at this hlen
        omega
      obtain ⟨u₁, hu₁X, t₂, hnd', hw', hsub', hnoX'⟩ :=
        drop_until_last_X hlen₂ hwX hnd₂ hw_walk
      refine ⟨u₁, hu₁X, t₂, hnd', hw', fun z hz => ?_, hnoX'⟩
      refine List.mem_cons_of_mem u ?_
      rw [hsplit]
      exact List.mem_append_right _ (hsub' z hz)
    · push Not at hex
      exact ⟨u, huX, t, hnd, hw, fun _ h => h, hex⟩

/-- Every walk from `u₀ ∈ X` to `v₀ ∈ Y` (with `Disjoint X Y`) contains a vertex-subset
`IsCleanPath D X Y p`. -/
theorem exists_clean_subpath {V : Type*} [DecidableEq V] {D : Digraph V} {X Y : Finset V}
    (hXY : Disjoint X Y) {u₀ v₀ : V} {l₀ : List V}
    (hu₀ : u₀ ∈ X) (hv₀ : v₀ ∈ Y) (hw₀ : D.IsWalk u₀ v₀ l₀) :
    ∃ p : List V, IsCleanPath D X Y p ∧ ∀ z ∈ p, z ∈ u₀ :: l₀ := by
  obtain ⟨t₀, hwt₀, hndt₀, hsub₀⟩ := hw₀.exists_nodup_subwalk (le_refl l₀.length)
  have hu₀_notY : u₀ ∉ Y := Finset.disjoint_left.mp hXY hu₀
  obtain ⟨v₁, hv₁Y, t₁, hnd₁, hw₁, hsub₁, hnoY₁⟩ := take_until_first_Y hu₀_notY hv₀ hndt₀ hwt₀
  obtain ⟨u₁, hu₁X, t₂, hnd₂, hw₂, hsub₂, hnoX₂⟩ :=
    drop_until_last_X (le_refl t₁.length) hu₀ hnd₁ hw₁
  refine ⟨u₁ :: t₂, ⟨u₁, v₁, t₂, rfl, hu₁X, hv₁Y, hnd₂, hw₂, hnoX₂, ?_⟩, ?_⟩
  · intro z hz hzv₁
    exact hnoY₁ z (hsub₂ z hz) hzv₁
  · intro z hz
    exact hsub₀ z (hsub₁ z (hsub₂ z hz))

/-! ### Shortest cycles in a vertex subset are induced (chordless) -/

/-- If `S : Finset V` contains at least one directed cycle of `D`, it contains a minimum-length
cycle `c ⊆ S`, and every vertex `x ∈ c` has out-degree `1` and in-degree `1` inside `c.toFinset`. -/
theorem exists_shortest_cycle_of_cycle_in_finset {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S : Finset V}
    (hex : ∃ c : List V, D.IsCycle c ∧ ∀ z ∈ c, z ∈ S) :
    ∃ c : List V,
      D.IsCycle c ∧ (∀ z ∈ c, z ∈ S) ∧
      (∀ c' : List V, D.IsCycle c' → (∀ z ∈ c', z ∈ S) → c.length ≤ c'.length) ∧
      (∀ x ∈ c, ∀ y ∈ c, D.Adj x y →
        ∀ y' ∈ c, D.Adj x y' → y = y') ∧
      (∀ y ∈ c, ∀ x ∈ c, D.Adj x y →
        ∀ x' ∈ c, D.Adj x' y → x = x') := by
  have hex_len : ∃ m : ℕ, ∃ c : List V, c.length = m ∧ D.IsCycle c ∧ ∀ z ∈ c, z ∈ S := by
    obtain ⟨c₀, hc₀, hsub₀⟩ := hex
    exact ⟨c₀.length, c₀, rfl, hc₀, hsub₀⟩
  obtain ⟨m, hm_eq⟩ : ∃ m, m = Nat.find hex_len := ⟨_, rfl⟩
  have hspec := Nat.find_spec hex_len
  rw [← hm_eq] at hspec
  obtain ⟨c, hclen, hc, hsub⟩ := hspec
  have hmin : ∀ c' : List V, D.IsCycle c' → (∀ z ∈ c', z ∈ S) → c.length ≤ c'.length := by
    intro c' hc' hsub'
    by_contra hlt
    push Not at hlt
    rw [hclen, hm_eq] at hlt
    exact Nat.find_min hex_len hlt ⟨c', rfl, hc', hsub'⟩
  clear hm_eq hex_len
  have hout_uniq : ∀ x ∈ c, ∀ y ∈ c, D.Adj x y → ∀ y' ∈ c, D.Adj x y' → y = y' := by
    intro x hx
    obtain ⟨tail, hrot_cyc, hrot_mem⟩ := hc.rotate_to_head hx
    have hrot_len : (x :: tail).length = c.length := by
      have htf : (x :: tail).toFinset = c.toFinset := by
        ext z; simp only [List.mem_toFinset]; exact hrot_mem z
      rw [← List.toFinset_card_of_nodup hrot_cyc.nodup, htf, List.toFinset_card_of_nodup hc.nodup]
    cases tail with
    | nil => exact False.elim (D.loopless x hrot_cyc.2.1)
    | cons u rest =>
      have h_only_u : ∀ y ∈ c, D.Adj x y → y = u := by
        intro y hy hxy
        have hy_rot : y ∈ x :: u :: rest := (hrot_mem y).mpr hy
        have hy_ne_x : y ≠ x := fun h => D.loopless x (h ▸ hxy)
        simp only [List.mem_cons] at hy_rot
        rcases hy_rot with rfl | rfl | hy_rest
        · exact absurd rfl hy_ne_x
        · rfl
        · obtain ⟨mid, after, hsplit⟩ := List.append_of_mem hy_rest
          have hw_rot2 : D.IsWalk x x ((u :: mid ++ [y]) ++ (after ++ [x])) := by
            have := hrot_cyc.2
            rw [hsplit] at this
            simpa [List.cons_append, List.append_assoc] using this
          obtain ⟨v₂, hw_to_v2, hw_after⟩ := hw_rot2.split
          have hv2_eq : v₂ = y := by
            have hne_pre : ((u :: mid) ++ [y]) ≠ [] := by simp
            have hw_pre : D.IsWalk x v₂ ((u :: mid) ++ [y]) := by simpa using hw_to_v2
            have hlast := hw_pre.getLast_eq hne_pre
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil y [])] at hlast
            simpa using hlast.symm
          rw [hv2_eq] at hw_after
          let c_short : List V := x :: y :: after
          have hnd_short : c_short.Nodup := by
            have hnd_full := hrot_cyc.1
            rw [hsplit] at hnd_full
            rw [List.nodup_cons] at hnd_full ⊢
            refine ⟨?_, ?_⟩
            · intro hmem
              apply hnd_full.1
              rcases List.mem_cons.mp hmem with rfl | ha
              · exact List.mem_cons_of_mem u (List.mem_append_right _ (List.mem_cons_self ..))
              · exact List.mem_cons_of_mem u (List.mem_append_right _ (List.mem_cons_of_mem y ha))
            · exact ((List.nodup_cons.mp hnd_full.2).2.sublist (List.suffix_append mid (y :: after)).sublist)
          have hcyc_short : D.IsCycle c_short := ⟨hnd_short, ⟨hxy, hw_after⟩⟩
          have := hmin c_short hcyc_short (fun z hz => by
            apply hsub z
            rw [← hrot_mem z, hsplit]
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem x (List.mem_cons_of_mem u (List.mem_append_right _ hz')))
          have hlen_eq := congrArg List.length hsplit
          simp only [c_short, List.length_cons, List.length_append] at hrot_len hlen_eq this
          omega
      intro y hy hxy y' hy' hxy'
      rw [h_only_u y hy hxy, h_only_u y' hy' hxy']
  -- Deduce `hin_uniq` by applying `hout_uniq` or counting arcs inside `c.toFinset`!
  have hin_uniq : ∀ y ∈ c, ∀ x ∈ c, D.Adj x y → ∀ x' ∈ c, D.Adj x' y → x = x' := by
    have hne_c := hc.ne_nil
    obtain ⟨z₀, hz₀⟩ := List.exists_mem_of_ne_nil c hne_c
    have : Nonempty {z : V // z ∈ c.toFinset} := ⟨⟨z₀, List.mem_toFinset.mpr hz₀⟩⟩
    let C := D.induce (· ∈ c.toFinset)
    have hout_C : ∀ u : {z : V // z ∈ c.toFinset}, C.outDegree u = 1 := by
      intro u
      have hu_c : u.1 ∈ c := List.mem_toFinset.mp u.2
      obtain ⟨tail, hrot_cyc, hrot_mem⟩ := hc.rotate_to_head hu_c
      cases tail with
      | nil => exact False.elim (D.loopless u.1 hrot_cyc.2.1)
      | cons w _ =>
        have hw_c : w ∈ c := (hrot_mem w).mp (List.mem_cons_of_mem u.1 (List.mem_cons_self ..))
        have heq : C.outNeighbors u = {⟨w, List.mem_toFinset.mpr hw_c⟩} := by
          ext v
          simp only [Digraph.mem_outNeighbors, Finset.mem_singleton]
          constructor
          · intro huv
            ext
            exact hout_uniq u.1 hu_c v.1 (List.mem_toFinset.mp v.2) huv w hw_c hrot_cyc.2.1
          · rintro rfl; exact hrot_cyc.2.1
        rw [Digraph.outDegree, heq, Finset.card_singleton]
    have hin_ge1 : ∀ v : {z : V // z ∈ c.toFinset}, 1 ≤ C.inDegree v := by
      intro v
      have hv_c : v.1 ∈ c := List.mem_toFinset.mp v.2
      -- Rotate `c.reverse` in `D.reverse` to head `v.1`!
      have hc_rev := hc.reverse
      have hv_rev : v.1 ∈ Digraph.reverseCycle c := Digraph.mem_reverseCycle.mpr hv_c
      obtain ⟨tail, hrot_rev, hrot_rev_mem⟩ := hc_rev.rotate_to_head hv_rev
      cases tail with
      | nil => exact False.elim (D.reverse.loopless v.1 hrot_rev.2.1)
      | cons w _ =>
        have hw_c : w ∈ c := Digraph.mem_reverseCycle.mp
          ((hrot_rev_mem w).mp (List.mem_cons_of_mem v.1 (List.mem_cons_self ..)))
        exact Finset.card_pos.mpr ⟨⟨w, List.mem_toFinset.mpr hw_c⟩,
          C.mem_inNeighbors.mpr hrot_rev.2.1⟩
    have hsum_in : ∑ v : {z : V // z ∈ c.toFinset}, C.inDegree v =
        (Finset.univ : Finset {z : V // z ∈ c.toFinset}).card * 1 := by
      rw [C.sum_inDegree_eq_sum_outDegree]
      simp [hout_C]
    have hin_C : ∀ v : {z : V // z ∈ c.toFinset}, C.inDegree v = 1 := by
      intro v
      have hsum' : ∑ _x ∈ (Finset.univ : Finset {z : V // z ∈ c.toFinset}), 1 =
          ∑ x ∈ (Finset.univ : Finset {z : V // z ∈ c.toFinset}), C.inDegree x := by
        rw [Finset.sum_const, smul_eq_mul, hsum_in]
      exact ((Finset.sum_eq_sum_iff_of_le (fun x _ => hin_ge1 x)).mp hsum' v (Finset.mem_univ v)).symm
    intro y hy x hx hxy x' hx' hx'y
    let yC : {z : V // z ∈ c.toFinset} := ⟨y, List.mem_toFinset.mpr hy⟩
    let xC : {z : V // z ∈ c.toFinset} := ⟨x, List.mem_toFinset.mpr hx⟩
    let x'C : {z : V // z ∈ c.toFinset} := ⟨x', List.mem_toFinset.mpr hx'⟩
    have hcard1 : (C.inNeighbors yC).card = 1 := hin_C yC
    obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hcard1
    have hx_mem : xC ∈ C.inNeighbors yC := C.mem_inNeighbors.mpr hxy
    have hx'_mem : x'C ∈ C.inNeighbors yC := C.mem_inNeighbors.mpr hx'y
    rw [hu₀, Finset.mem_singleton] at hx_mem hx'_mem
    exact congrArg Subtype.val (hx_mem.trans hx'_mem.symm)
  exact ⟨c, hc, hsub, hmin, hout_uniq, hin_uniq⟩

/-! ### Split-digraph residual network and constructive `k`-path Menger theorem -/

private def IsStepChain {V : Type*} (Step : V → V → Prop) : V → List V → Prop
  | _, [] => True
  | u, w :: l => Step u w ∧ IsStepChain Step w l

private theorem exists_pred_of_mem_stepChain {V : Type*} {Step : V → V → Prop} :
    ∀ {u z : V} {l : List V}, IsStepChain Step u l → z ∈ l → ∃ p, Step p z
  | _, _, [], _, hz => False.elim (List.not_mem_nil hz)
  | u, z, w :: rest, ⟨huw, hrest⟩, hz => by
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ⟨u, huw⟩
    · exact exists_pred_of_mem_stepChain hrest hz'

private theorem stepChain_restrict {V : Type*} {Step : V → V → Prop} {x : V} :
    ∀ {u : V} {l : List V}, IsStepChain Step u l → x ∉ u :: l →
      IsStepChain (fun a b => Step a b ∧ a ≠ x) u l
  | _, [], _, _ => trivial
  | u, w :: rest, ⟨huw, hrest⟩, hnot => by
    have hux : u ≠ x := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : x ∉ w :: rest := fun h => hnot (List.mem_cons_of_mem u h)
    exact ⟨⟨huw, hux⟩, stepChain_restrict hrest hnot'⟩

private theorem nodup_of_stepChain_source {V : Type*} {l : List V} :
    ∀ {Step : V → V → Prop} {x : V},
      (∀ u₁ u₂ z, Step u₁ z → Step u₂ z → u₁ = u₂) →
      (∀ u, ¬ Step u x) →
      IsStepChain Step x l →
      (x :: l).Nodup := by
  induction l with
  | nil => intro _ _ _ _ _; exact List.nodup_singleton _
  | cons w rest ih =>
    intro Step x hinj hsrc ⟨hxw, hrest⟩
    have hch : IsStepChain Step x (w :: rest) := ⟨hxw, hrest⟩
    have hx_not : x ∉ w :: rest := fun h => by
      obtain ⟨p, hp⟩ := exists_pred_of_mem_stepChain hch h
      exact hsrc p hp
    rw [List.nodup_cons]
    refine ⟨hx_not, ?_⟩
    let Step' : V → V → Prop := fun a b => Step a b ∧ a ≠ x
    have hinj' : ∀ u₁ u₂ z, Step' u₁ z → Step' u₂ z → u₁ = u₂ :=
      fun u₁ u₂ z h1 h2 => hinj u₁ u₂ z h1.1 h2.1
    have hsrc' : ∀ u, ¬ Step' u w := fun u ⟨huw, hux⟩ => hux (hinj u x w huw hxw)
    exact ih hinj' hsrc' (stepChain_restrict hrest hx_not)

private theorem disjoint_of_stepChain_sources {V : Type*} {l₁ : List V} :
    ∀ {Step : V → V → Prop} {x₁ x₂ : V} {l₂ : List V},
      (∀ u₁ u₂ z, Step u₁ z → Step u₂ z → u₁ = u₂) →
      x₁ ≠ x₂ →
      (∀ u, ¬ Step u x₁) →
      (∀ u, ¬ Step u x₂) →
      IsStepChain Step x₁ l₁ →
      IsStepChain Step x₂ l₂ →
      List.Disjoint (x₁ :: l₁) (x₂ :: l₂) := by
  induction l₁ with
  | nil =>
    intro Step x₁ x₂ l₂ _ hne hsrc₁ _ _ hch₂ z hz₁ hz₂
    simp only [List.mem_singleton] at hz₁
    subst hz₁
    rcases List.mem_cons.mp hz₂ with rfl | hzl₂
    · exact hne rfl
    · obtain ⟨p, hp⟩ := exists_pred_of_mem_stepChain hch₂ hzl₂
      exact hsrc₁ p hp
  | cons w₁ rest₁ ih =>
    intro Step x₁ x₂ l₂ hinj hne hsrc₁ hsrc₂ ⟨hx₁w₁, hrest₁⟩ hch₂
    have hch₁ : IsStepChain Step x₁ (w₁ :: rest₁) := ⟨hx₁w₁, hrest₁⟩
    have hx₁_not₁ : x₁ ∉ w₁ :: rest₁ := fun h => by
      obtain ⟨p, hp⟩ := exists_pred_of_mem_stepChain hch₁ h
      exact hsrc₁ p hp
    have hx₁_not₂ : x₁ ∉ x₂ :: l₂ := fun h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact hne rfl
      · obtain ⟨p, hp⟩ := exists_pred_of_mem_stepChain hch₂ h'
        exact hsrc₁ p hp
    let Step' : V → V → Prop := fun a b => Step a b ∧ a ≠ x₁
    have hinj' : ∀ u₁ u₂ z, Step' u₁ z → Step' u₂ z → u₁ = u₂ :=
      fun u₁ u₂ z h1 h2 => hinj u₁ u₂ z h1.1 h2.1
    have hw₁_ne_x₂ : w₁ ≠ x₂ := fun h => hsrc₂ x₁ (h ▸ hx₁w₁)
    have hsrc_w₁ : ∀ u, ¬ Step' u w₁ := fun u ⟨huw₁, hux₁⟩ => hux₁ (hinj u x₁ w₁ huw₁ hx₁w₁)
    have hsrc_x₂ : ∀ u, ¬ Step' u x₂ := fun u ⟨hux₂, _⟩ => hsrc₂ u hux₂
    have hdisj_tail := ih hinj' hw₁_ne_x₂ hsrc_w₁ hsrc_x₂
      (stepChain_restrict hrest₁ hx₁_not₁) (stepChain_restrict hch₂ hx₁_not₂)
    intro z hz₁ hz₂
    rcases List.mem_cons.mp hz₁ with rfl | hz₁'
    · exact hx₁_not₂ hz₂
    · exact hdisj_tail hz₁' hz₂

private def residualDigraph {W : Type*} (G Φ : Digraph W) : Digraph W where
  Adj a b := (G.Adj a b ∧ ¬ Φ.Adj a b) ∨ Φ.Adj b a
  loopless v h := by
    rcases h with ⟨hG, _⟩ | hΦ
    · exact G.loopless v hG
    · exact Φ.loopless v hΦ

private noncomputable def nodeBal {W : Type*} [Fintype W] (Ψ : Digraph W) (z : W) : ℤ :=
  (Ψ.outDegree z : ℤ) - (Ψ.inDegree z : ℤ)

private def flipResidualArc {W : Type*} [DecidableEq W] (G Φ : Digraph W) (a w : W) : Digraph W where
  Adj u v :=
    if u = a ∧ v = w then (G.Adj a w ∧ ¬ Φ.Adj a w)
    else if u = w ∧ v = a then False
    else Φ.Adj u v
  loopless z hz := by
    split_ifs at hz with h1
    · obtain ⟨hza, hzw⟩ := h1
      rw [← hza] at hz
      exact G.loopless z (hzw ▸ hz.1)
    · exact Φ.loopless z hz

private theorem flipResidualArc_sub {W : Type*} [DecidableEq W] {G Φ : Digraph W}
    (hsub : ∀ u v, Φ.Adj u v → G.Adj u v) (a w : W) :
    ∀ u v, (flipResidualArc G Φ a w).Adj u v → G.Adj u v := by
  intro u v huv
  dsimp only [flipResidualArc] at huv
  split_ifs at huv with h1
  · rcases h1 with ⟨rfl, rfl⟩; exact huv.1
  · exact hsub u v huv

private theorem flipResidualArc_adj_of_ne {W : Type*} [DecidableEq W] (G Φ : Digraph W)
    {a w u v : W} (hu : u ≠ a) (hv : v ≠ a) :
    (flipResidualArc G Φ a w).Adj u v ↔ Φ.Adj u v := by
  dsimp only [flipResidualArc]
  have h1 : ¬ (u = a ∧ v = w) := fun h => hu h.1
  have h2 : ¬ (u = w ∧ v = a) := fun h => hv h.2
  simp [h1, h2]

private theorem nodeBal_flipResidualArc {W : Type*} [Fintype W] [DecidableEq W]
    {G Φ : Digraph W} (hno2 : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hsub : ∀ u v, Φ.Adj u v → G.Adj u v)
    {a w : W} (hadj : (residualDigraph G Φ).Adj a w) (z : W) :
    nodeBal (flipResidualArc G Φ a w) z =
      nodeBal Φ z + (if z = a then 1 else 0) - (if z = w then 1 else 0) := by
  let Φ' := flipResidualArc G Φ a w
  have haw_ne : a ≠ w := fun h => (residualDigraph G Φ).loopless a (h ▸ hadj)
  rcases hadj with ⟨hGaw, hnotΦaw⟩ | hΦwa
  · have hnotΦwa : ¬ Φ.Adj w a := fun h => hno2 a w hGaw (hsub w a h)
    have hadj_iff : ∀ u v, Φ'.Adj u v ↔ (Φ.Adj u v ∨ (u = a ∧ v = w)) := by
      intro u v
      dsimp only [Φ', flipResidualArc]
      split_ifs with h1 h2
      · rcases h1 with ⟨rfl, rfl⟩; simp [hGaw, hnotΦaw]
      · rcases h2 with ⟨rfl, rfl⟩; simp [hnotΦwa, haw_ne]
      · simp [h1]
    have hout_eq : Φ'.outDegree z = Φ.outDegree z + (if z = a then 1 else 0) := by
      by_cases hza : z = a
      · subst hza
        have hN : Φ'.outNeighbors z = insert w (Φ.outNeighbors z) := by
          ext v; simp [Digraph.mem_outNeighbors, hadj_iff, or_comm]
        have hnot : w ∉ Φ.outNeighbors z := by simp [Digraph.mem_outNeighbors, hnotΦaw]
        simp [Digraph.outDegree, hN, Finset.card_insert_of_notMem hnot]
      · have hN : Φ'.outNeighbors z = Φ.outNeighbors z := by
          ext v; simp [Digraph.mem_outNeighbors, hadj_iff, hza]
        simp [Digraph.outDegree, hN, hza]
    have hin_eq : Φ'.inDegree z = Φ.inDegree z + (if z = w then 1 else 0) := by
      by_cases hzw : z = w
      · subst hzw
        have hN : Φ'.inNeighbors z = insert a (Φ.inNeighbors z) := by
          ext u; simp [Digraph.mem_inNeighbors, hadj_iff, or_comm]
        have hnot : a ∉ Φ.inNeighbors z := by simp [Digraph.mem_inNeighbors, hnotΦaw]
        simp [Digraph.inDegree, hN, Finset.card_insert_of_notMem hnot]
      · have hN : Φ'.inNeighbors z = Φ.inNeighbors z := by
          ext u; simp [Digraph.mem_inNeighbors, hadj_iff, hzw]
        simp [Digraph.inDegree, hN, hzw]
    change nodeBal Φ' z = _
    simp only [nodeBal, hout_eq, hin_eq]
    push_cast
    ring
  · have hGwa : G.Adj w a := hsub w a hΦwa
    have hnotGaw : ¬ G.Adj a w := hno2 w a hGwa
    have hnotΦaw : ¬ Φ.Adj a w := fun h => hnotGaw (hsub a w h)
    have hadj_iff : ∀ u v, Φ'.Adj u v ↔ (Φ.Adj u v ∧ ¬ (u = w ∧ v = a)) := by
      intro u v
      dsimp only [Φ', flipResidualArc]
      split_ifs with h1 h2
      · rcases h1 with ⟨rfl, rfl⟩
        simp [hnotGaw, hnotΦaw]
      · rcases h2 with ⟨rfl, rfl⟩; simp [hΦwa]
      · simp [h2]
    have hout_eq : (Φ'.outDegree z : ℤ) = (Φ.outDegree z : ℤ) - (if z = w then 1 else 0) := by
      by_cases hzw : z = w
      · subst hzw
        have hN : Φ'.outNeighbors z = (Φ.outNeighbors z).erase a := by
          ext v; simp [Digraph.mem_outNeighbors, hadj_iff, and_comm]
        have hmem : a ∈ Φ.outNeighbors z := Φ.mem_outNeighbors.mpr hΦwa
        have hpos : 1 ≤ (Φ.outNeighbors z).card := Finset.card_pos.mpr ⟨a, hmem⟩
        rw [Digraph.outDegree, Digraph.outDegree, hN, Finset.card_erase_of_mem hmem]
        simp [Nat.cast_sub hpos]
      · have hN : Φ'.outNeighbors z = Φ.outNeighbors z := by
          ext v; simp [Digraph.mem_outNeighbors, hadj_iff, hzw]
        simp [Digraph.outDegree, hN, hzw]
    have hin_eq : (Φ'.inDegree z : ℤ) = (Φ.inDegree z : ℤ) - (if z = a then 1 else 0) := by
      by_cases hza : z = a
      · subst hza
        have hN : Φ'.inNeighbors z = (Φ.inNeighbors z).erase w := by
          ext u; simp [Digraph.mem_inNeighbors, hadj_iff, and_comm]
        have hmem : w ∈ Φ.inNeighbors z := Φ.mem_inNeighbors.mpr hΦwa
        have hpos : 1 ≤ (Φ.inNeighbors z).card := Finset.card_pos.mpr ⟨w, hmem⟩
        rw [Digraph.inDegree, Digraph.inDegree, hN, Finset.card_erase_of_mem hmem]
        simp [Nat.cast_sub hpos]
      · have hN : Φ'.inNeighbors z = Φ.inNeighbors z := by
          ext u; simp [Digraph.mem_inNeighbors, hadj_iff, hza]
        simp [Digraph.inDegree, hN, hza]
    change nodeBal Φ' z = _
    simp only [nodeBal, hout_eq, hin_eq]
    ring

private theorem isWalk_residual_flip_of_notMem {W : Type*} [DecidableEq W]
    (G Φ : Digraph W) (a w b : W) :
    ∀ {l : List W} {u : W},
      a ∉ u :: l →
      (residualDigraph G Φ).IsWalk u b l →
      (residualDigraph G (flipResidualArc G Φ a w)).IsWalk u b l
  | [], _, _, hw => hw
  | v :: rest, u, ha_not, ⟨huv, hrest⟩ => by
    have hu_ne : u ≠ a := fun h => ha_not (h ▸ List.mem_cons_self ..)
    have hv_ne : v ≠ a := fun h => ha_not (h ▸ List.mem_cons_of_mem u (List.mem_cons_self ..))
    have hadj' : (residualDigraph G (flipResidualArc G Φ a w)).Adj u v := by
      dsimp only [residualDigraph] at huv ⊢
      rw [flipResidualArc_adj_of_ne G Φ hu_ne hv_ne,
          flipResidualArc_adj_of_ne G Φ hv_ne hu_ne]
      exact huv
    exact ⟨hadj', isWalk_residual_flip_of_notMem G Φ a w b
      (fun h => ha_not (List.mem_cons_of_mem u h)) hrest⟩

private theorem exists_augmented_subdigraph {W : Type*} [Fintype W] [DecidableEq W]
    {G : Digraph W} (hno2 : ∀ u v, G.Adj u v → ¬ G.Adj v u) :
    ∀ {q : List W} {a b : W} (Φ : Digraph W),
      (∀ u v, Φ.Adj u v → G.Adj u v) →
      (a :: q).Nodup →
      (residualDigraph G Φ).IsWalk a b q →
      ∃ Φ₁ : Digraph W,
        (∀ u v, Φ₁.Adj u v → G.Adj u v) ∧
        ∀ z : W, nodeBal Φ₁ z = nodeBal Φ z + (if z = a then 1 else 0) - (if z = b then 1 else 0)
  | [], a, b, Φ, hsub, _, hw => by
    simp only [Digraph.IsWalk] at hw
    subst hw
    exact ⟨Φ, hsub, fun z => by ring⟩
  | w :: rest, a, b, Φ, hsub, hnd, ⟨haw, hrest⟩ => by
    rw [List.nodup_cons] at hnd
    let Φ' := flipResidualArc G Φ a w
    have hsub' := flipResidualArc_sub hsub a w
    have hrest' : (residualDigraph G Φ').IsWalk w b rest :=
      isWalk_residual_flip_of_notMem G Φ a w b hnd.1 hrest
    obtain ⟨Φ₁, hsub₁, hbal₁⟩ := exists_augmented_subdigraph hno2 Φ' hsub' hnd.2 hrest'
    refine ⟨Φ₁, hsub₁, fun z => ?_⟩
    rw [hbal₁ z, nodeBal_flipResidualArc hno2 hsub haw z]
    ring

private theorem nodup_append_cons_inj {α : Type*} :
    ∀ {pre₁ pre₂ suf₁ suf₂ : List α} {v : α},
      (pre₁ ++ v :: suf₁).Nodup →
      pre₁ ++ v :: suf₁ = pre₂ ++ v :: suf₂ →
      pre₁ = pre₂ ∧ suf₁ = suf₂
  | [], [], suf₁, suf₂, _, _, heq => by
    simp only [List.nil_append, List.cons.injEq] at heq
    exact ⟨rfl, heq.2⟩
  | [], y :: pre₂', suf₁, suf₂, v, hnd, heq => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq hnd
    rcases heq with ⟨rfl, hsuf⟩
    rw [List.nodup_cons, hsuf] at hnd
    exact False.elim (hnd.1 (List.mem_append_right _ (List.mem_cons_self ..)))
  | x :: pre₁', [], suf₁, suf₂, v, hnd, heq => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq hnd
    rcases heq with ⟨rfl, hsuf⟩
    rw [List.nodup_cons] at hnd
    exact False.elim (hnd.1 (List.mem_append_right _ (List.mem_cons_self ..)))
  | x :: pre₁', y :: pre₂', suf₁, suf₂, v, hnd, heq => by
    simp only [List.cons_append, List.cons.injEq] at heq hnd
    rcases heq with ⟨rfl, htail⟩
    rw [List.nodup_cons] at hnd
    obtain ⟨h1, h2⟩ := nodup_append_cons_inj hnd.2 htail
    exact ⟨congrArg (List.cons x) h1, h2⟩

private theorem pairwise_disjoint_eq_of_mem {α : Type*} :
    ∀ {ps : List (List α)} {p₁ p₂ : List α} {v : α},
      ps.Pairwise List.Disjoint →
      p₁ ∈ ps → p₂ ∈ ps → v ∈ p₁ → v ∈ p₂ → p₁ = p₂
  | [], _, _, _, _, h1, _, _, _ => False.elim (List.not_mem_nil h1)
  | p :: rest, p₁, p₂, v, hpw, h1, h2, hv1, hv2 => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact False.elim (hpw.1 p₂ h2' hv1 hv2)
    · exact False.elim (hpw.1 p₁ h1' hv2 hv1)
    · exact pairwise_disjoint_eq_of_mem hpw.2 h1' h2' hv1 hv2

private theorem adj_of_walk_append {V : Type*} {D : Digraph V} :
    ∀ {l₁ l₂ t : List V} {a b u v : V},
      D.IsWalk a b t → a :: t = l₁ ++ u :: v :: l₂ → D.Adj u v
  | [], l₂, t, a, b, u, v, hw, heq => by
    cases t with
    | nil => simp at heq
    | cons w rest =>
      simp only [List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl, _⟩
      exact hw.1
  | x :: l₁', l₂, t, a, b, u, v, hw, heq => by
    cases t with
    | nil =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have := congrArg List.length heq.2
      simp at this
    | cons w rest =>
      simp only [List.cons_append, List.cons.injEq] at heq
      exact adj_of_walk_append hw.2 heq.2

private def splitDigraph {V : Type*} (D : Digraph V) : Digraph (V × Bool) where
  Adj a b :=
    (a.2 = false ∧ b.2 = true ∧ a.1 = b.1) ∨
    (a.2 = true ∧ b.2 = false ∧ D.Adj a.1 b.1)
  loopless z h := by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1] at h2 <;> cases h2

private theorem splitDigraph_no_digon {V : Type*} (D : Digraph V) :
    ∀ a b, (splitDigraph D).Adj a b → ¬ (splitDigraph D).Adj b a := by
  intro a b hab hba
  rcases hab with ⟨ha, hb, heq⟩ | ⟨ha, hb, hadj⟩ <;>
    rcases hba with ⟨hb', ha', heq'⟩ | ⟨hb', ha', hadj'⟩
  · rw [hb] at hb'; cases hb'
  · exact D.loopless a.1 (heq ▸ hadj')
  · exact D.loopless a.1 (heq' ▸ hadj)
  · rw [hb] at hb'; cases hb'

private theorem outNeighbors_splitDigraph_false {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (v : V) :
    (splitDigraph D).outNeighbors (v, false) = {(v, true)} := by
  ext ⟨w, b⟩
  simp only [Digraph.mem_outNeighbors, splitDigraph, Finset.mem_singleton, Prod.mk.injEq]
  cases b <;> simp [eq_comm]

private theorem inNeighbors_splitDigraph_true {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (v : V) :
    (splitDigraph D).inNeighbors (v, true) = {(v, false)} := by
  ext ⟨w, b⟩
  simp only [Digraph.mem_inNeighbors, splitDigraph, Finset.mem_singleton, Prod.mk.injEq]
  cases b <;> simp

private noncomputable def traceFlowAux {V : Type*} [Fintype V] [DecidableEq V]
    (Φ₁ : Digraph (V × Bool)) (Y_act : Finset V) : ℕ → V → List V
  | 0, _ => []
  | fuel + 1, v =>
    if v ∈ Y_act then []
    else if hex : ∃ w : V, Φ₁.Adj (v, true) (w, false) then
      let w := Classical.choose hex
      w :: traceFlowAux Φ₁ Y_act fuel w
    else []

private theorem traceFlowAux_stepChain {V : Type*} [Fintype V] [DecidableEq V]
    (Φ₁ : Digraph (V × Bool)) (Y_act : Finset V) :
    ∀ (fuel : ℕ) (v : V),
      IsStepChain (fun a b => Φ₁.Adj (a, true) (b, false)) v (traceFlowAux Φ₁ Y_act fuel v)
  | 0, _ => trivial
  | fuel + 1, v => by
    simp only [traceFlowAux]
    split_ifs with hY hex
    · trivial
    · exact ⟨Classical.choose_spec hex, traceFlowAux_stepChain Φ₁ Y_act fuel _⟩
    · trivial

/-- Constructive `k`-path vertex-disjoint Menger theorem between disjoint `k`-sets `X, Y`. -/
theorem exists_disjoint_cleanPaths_of_connectivity {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {X Y : Finset V} (hXY : Disjoint X Y) {k : ℕ}
    (hX : X.card = k) (hY : Y.card = k)
    (hconn : ∀ S : Finset V, S.card < k → ∀ u v : V, u ∉ S → v ∉ S →
      ∃ l : List V, D.IsWalk u v l ∧ ∀ z ∈ u :: l, z ∉ S) :
    ∀ m ≤ k, ∃ ps : List (List V),
      ps.length = m ∧ (∀ p ∈ ps, IsCleanPath D X Y p) ∧ ps.Pairwise List.Disjoint
  | 0, _ => ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h), List.Pairwise.nil⟩
  | m + 1, hmk => by
    obtain ⟨ps, hlen, hclean, hpw⟩ :=
      exists_disjoint_cleanPaths_of_connectivity D hXY hX hY hconn m (by omega)
    let PathMem : V → Prop := fun v => ∃ p ∈ ps, v ∈ p
    let PathStep : V → V → Prop := fun u v => ∃ p ∈ ps, ∃ l₁ l₂, p = l₁ ++ u :: v :: l₂
    have hStep_adj : ∀ u v, PathStep u v → D.Adj u v := by
      intro u v ⟨p, hp, l₁, l₂, heq⟩
      obtain ⟨a, b, t, rfl, _, _, _, hw, _, _⟩ := hclean p hp
      exact adj_of_walk_append hw heq
    have hStep_mem : ∀ u v, PathStep u v → PathMem u ∧ PathMem v := by
      intro u v ⟨p, hp, l₁, l₂, heq⟩
      refine ⟨⟨p, hp, ?_⟩, ⟨p, hp, ?_⟩⟩ <;> rw [heq]
      · exact List.mem_append_right _ (List.mem_cons_self ..)
      · exact List.mem_append_right _ (List.mem_cons_of_mem u (List.mem_cons_self ..))
    have hStep_out_uniq : ∀ u v₁ v₂, PathStep u v₁ → PathStep u v₂ → v₁ = v₂ := by
      intro u v₁ v₂ ⟨p₁, hp₁, a₁, b₁, e₁⟩ ⟨p₂, hp₂, a₂, b₂, e₂⟩
      have hu₁ : u ∈ p₁ := by rw [e₁]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hu₂ : u ∈ p₂ := by rw [e₂]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hp_eq : p₁ = p₂ := pairwise_disjoint_eq_of_mem hpw hp₁ hp₂ hu₁ hu₂
      subst hp_eq
      obtain ⟨_, _, _, _, _, _, hnd, _, _, _⟩ := hclean p₁ hp₁
      rw [e₁] at hnd
      obtain ⟨_, hsuf⟩ := nodup_append_cons_inj hnd (e₁.symm.trans e₂)
      exact (List.cons.inj hsuf).1
    have hStep_in_uniq : ∀ u₁ u₂ v, PathStep u₁ v → PathStep u₂ v → u₁ = u₂ := by
      intro u₁ u₂ v ⟨p₁, hp₁, a₁, b₁, e₁⟩ ⟨p₂, hp₂, a₂, b₂, e₂⟩
      have hv₁ : v ∈ p₁ := by
        rw [e₁]; exact List.mem_append_right _ (List.mem_cons_of_mem u₁ (List.mem_cons_self ..))
      have hv₂ : v ∈ p₂ := by
        rw [e₂]; exact List.mem_append_right _ (List.mem_cons_of_mem u₂ (List.mem_cons_self ..))
      have hp_eq : p₁ = p₂ := pairwise_disjoint_eq_of_mem hpw hp₁ hp₂ hv₁ hv₂
      subst hp_eq
      obtain ⟨_, _, _, _, _, _, hnd, _, _, _⟩ := hclean p₁ hp₁
      have e₁' : p₁ = (a₁ ++ [u₁]) ++ v :: b₁ := by simpa [List.append_assoc] using e₁
      have e₂' : p₁ = (a₂ ++ [u₂]) ++ v :: b₂ := by simpa [List.append_assoc] using e₂
      have hnd' : ((a₁ ++ [u₁]) ++ v :: b₁).Nodup := by rwa [← e₁']
      obtain ⟨hpre, _⟩ := nodup_append_cons_inj hnd' (e₁'.symm.trans e₂')
      have hrev := congrArg List.reverse hpre
      simp only [List.reverse_append, List.reverse_singleton, List.cons_append,
        List.nil_append, List.cons.injEq] at hrev
      exact hrev.1
    have hStep_not_in_X : ∀ x ∈ X, ∀ u, ¬ PathStep u x := by
      intro x hx u ⟨p, hp, l₁, l₂, heq⟩
      obtain ⟨a, b, t, rfl, _, _, _, _, hnoX, _⟩ := hclean p hp
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, ht⟩
        exact hnoX x (by rw [ht]; exact List.mem_cons_self ..) hx
      | cons z l₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        exact hnoX x (by
          rw [heq.2]
          exact List.mem_append_right _ (List.mem_cons_of_mem u (List.mem_cons_self ..))) hx
    have hStep_ex_in_notX : ∀ v, PathMem v → v ∉ X → ∃ u, PathStep u v := by
      intro v ⟨p, hp, hvp⟩ hvX
      obtain ⟨a, b, t, heq_p, haX, _, _, _, _, _⟩ := hclean p hp
      rw [heq_p] at hvp
      rcases List.mem_cons.mp hvp with rfl | hvt
      · exact absurd haX hvX
      · obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hvt
        have hne : a :: l₁ ≠ [] := List.cons_ne_nil a l₁
        let init := (a :: l₁).dropLast
        let last := (a :: l₁).getLast hne
        have heq_init : init ++ [last] = a :: l₁ := List.dropLast_append_getLast hne
        refine ⟨last, p, hp, init, l₂, ?_⟩
        calc
          p = a :: t := heq_p
          _ = (a :: l₁) ++ v :: l₂ := by rw [hsplit, List.cons_append]
          _ = (init ++ [last]) ++ v :: l₂ := by rw [heq_init]
          _ = init ++ last :: v :: l₂ := by simp [List.append_assoc]
    have hStep_not_out_Y : ∀ y ∈ Y, ∀ w, ¬ PathStep y w := by
      intro y hy w ⟨p, hp, l₁, l₂, heq⟩
      obtain ⟨a, b, t, rfl, haX, hbY, hnd, hw, _, hnoY⟩ := hclean p hp
      have hy_mem : y ∈ a :: t := by
        rw [heq]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hy_eq_b : y = b := by
        by_contra hne
        exact hnoY y hy_mem hne hy
      subst hy_eq_b
      have hne_t : t ≠ [] := by
        rintro rfl; simp only [Digraph.IsWalk] at hw; subst hw
        exact Finset.disjoint_left.mp hXY haX hbY
      have hlast_t := hw.getLast_eq hne_t
      have hlast_p : (a :: t).getLast (List.cons_ne_nil a t) = y := by
        rw [List.getLast_cons hne_t, hlast_t]
      have hb_in_tail : y ∈ w :: l₂ := by
        have hne_rhs : l₁ ++ y :: w :: l₂ ≠ [] := by simp
        have hlast_rhs : (l₁ ++ y :: w :: l₂).getLast hne_rhs =
            (w :: l₂).getLast (List.cons_ne_nil w l₂) := by
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil y (w :: l₂)),
              List.getLast_cons (List.cons_ne_nil w l₂)]
        have : (w :: l₂).getLast (List.cons_ne_nil w l₂) = y := by
          rw [← hlast_rhs]
          simpa [heq] using hlast_p
        rw [← this]
        exact List.getLast_mem (List.cons_ne_nil w l₂)
      have hnd_rhs : (l₁ ++ y :: w :: l₂).Nodup := by rwa [← heq]
      have hnd_tail : (y :: w :: l₂).Nodup :=
        hnd_rhs.sublist (List.suffix_append l₁ (y :: w :: l₂)).sublist
      exact (List.nodup_cons.mp hnd_tail).1 hb_in_tail
    have hStep_ex_out_notY : ∀ v, PathMem v → v ∉ Y → ∃ w, PathStep v w := by
      intro v ⟨p, hp, hvp⟩ hvY
      obtain ⟨a, b, t, heq_p, _, hbY, _, hw, _, _⟩ := hclean p hp
      rw [heq_p] at hvp
      obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hvp
      cases l₂ with
      | nil =>
        have hv_eq_b : v = b := by
          cases t with
          | nil =>
            simp only [Digraph.IsWalk] at hw; subst hw
            have hlast_opt := congrArg List.getLast? hsplit
            simp only [List.getLast?_singleton, List.getLast?_concat] at hlast_opt
            exact (Option.some.inj hlast_opt).symm
          | cons z rest =>
            have hlast_p : (a :: z :: rest).getLast (List.cons_ne_nil _ _) = b := by
              rw [List.getLast_cons (List.cons_ne_nil z rest)]
              exact hw.getLast_eq (List.cons_ne_nil z rest)
            have hlast_opt := congrArg List.getLast? hsplit
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast_p,
                List.getLast?_concat] at hlast_opt
            exact (Option.some.inj hlast_opt).symm
        exact absurd (hv_eq_b ▸ hbY) hvY
      | cons w l₂' =>
        exact ⟨w, p, hp, l₁, l₂', heq_p.trans hsplit⟩
    let G := splitDigraph D
    let Φ₀ : Digraph (V × Bool) :=
      { Adj := fun a b =>
          (a.2 = false ∧ b.2 = true ∧ a.1 = b.1 ∧ PathMem a.1) ∨
          (a.2 = true ∧ b.2 = false ∧ PathStep a.1 b.1)
        loopless := fun z hz => by
          rcases hz with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1] at h2 <;> cases h2 }
    have hΦ₀_sub : ∀ a b, Φ₀.Adj a b → G.Adj a b := by
      intro a b h
      rcases h with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2, hStep_adj _ _ h3⟩
    have hΦ₀_out_false : ∀ v : V, Φ₀.outDegree (v, false) = if PathMem v then 1 else 0 := by
      intro v
      by_cases hpm : PathMem v
      · have hN : Φ₀.outNeighbors (v, false) = {(v, true)} := by
          ext ⟨w, b⟩
          cases b
          · simp [Digraph.mem_outNeighbors, Φ₀]
          · simp only [Digraph.mem_outNeighbors, Finset.mem_singleton, Prod.mk.injEq, and_true, Φ₀]
            constructor
            · rintro (⟨_, _, hvw, _⟩ | ⟨h1, _⟩)
              · exact hvw.symm
              · cases h1
            · rintro rfl; exact Or.inl ⟨trivial, trivial, rfl, hpm⟩
        simp [Digraph.outDegree, hN, hpm]
      · have hN : Φ₀.outNeighbors (v, false) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun ⟨w, b⟩ hmem => by
            rcases Φ₀.mem_outNeighbors.mp hmem with ⟨_, _, _, hp⟩ | ⟨h1, _⟩
            · exact hpm hp
            · cases h1
        simp [Digraph.outDegree, hN, hpm]
    have hΦ₀_in_false : ∀ v : V, Φ₀.inDegree (v, false) =
        if PathMem v ∧ v ∉ X then 1 else 0 := by
      intro v
      by_cases hcond : PathMem v ∧ v ∉ X
      · obtain ⟨u, huv⟩ := hStep_ex_in_notX v hcond.1 hcond.2
        have hN : Φ₀.inNeighbors (v, false) = {(u, true)} := by
          ext ⟨w, b⟩; cases b
          · simp [Digraph.mem_inNeighbors, Φ₀]
          · simp only [Digraph.mem_inNeighbors, Finset.mem_singleton, Prod.mk.injEq, and_true]
            constructor
            · intro hmem
              rcases hmem with ⟨h1, _⟩ | ⟨_, _, hwv⟩
              · cases h1
              · exact hStep_in_uniq w u v hwv huv
            · rintro rfl; exact Or.inr ⟨rfl, rfl, huv⟩
        simp [Digraph.inDegree, hN, hcond]
      · have hN : Φ₀.inNeighbors (v, false) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun ⟨w, b⟩ hmem => by
            rcases Φ₀.mem_inNeighbors.mp hmem with ⟨_, h2, _⟩ | ⟨_, _, hwv⟩
            · cases h2
            · have hv_mem := (hStep_mem w v hwv).2
              by_cases hvX : v ∈ X
              · exact hStep_not_in_X v hvX w hwv
              · exact hcond ⟨hv_mem, hvX⟩
        simp [Digraph.inDegree, hN, hcond]
    have hΦ₀_in_true : ∀ v : V, Φ₀.inDegree (v, true) = if PathMem v then 1 else 0 := by
      intro v
      by_cases hpm : PathMem v
      · have hN : Φ₀.inNeighbors (v, true) = {(v, false)} := by
          ext ⟨w, b⟩; cases b
          · simp only [Digraph.mem_inNeighbors, Finset.mem_singleton, Prod.mk.injEq, and_true]
            constructor
            · intro hmem
              rcases hmem with ⟨_, _, hvw, _⟩ | ⟨h1, _⟩
              · exact hvw
              · cases h1
            · rintro rfl; exact Or.inl ⟨rfl, rfl, rfl, hpm⟩
          · simp [Digraph.mem_inNeighbors, Φ₀]
        simp [Digraph.inDegree, hN, hpm]
      · have hN : Φ₀.inNeighbors (v, true) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun ⟨w, b⟩ hmem => by
            rcases Φ₀.mem_inNeighbors.mp hmem with ⟨_, _, hvw, hp⟩ | ⟨_, h2, _⟩
            · dsimp only at hvw hp
              exact hpm (hvw ▸ hp)
            · cases h2
        simp [Digraph.inDegree, hN, hpm]
    have hΦ₀_out_true : ∀ v : V, Φ₀.outDegree (v, true) =
        if PathMem v ∧ v ∉ Y then 1 else 0 := by
      intro v
      by_cases hcond : PathMem v ∧ v ∉ Y
      · obtain ⟨w, hvw⟩ := hStep_ex_out_notY v hcond.1 hcond.2
        have hN : Φ₀.outNeighbors (v, true) = {(w, false)} := by
          ext ⟨z, b⟩; cases b
          · simp only [Digraph.mem_outNeighbors, Finset.mem_singleton, Prod.mk.injEq, and_true]
            constructor
            · intro hmem
              rcases hmem with ⟨h1, _⟩ | ⟨_, _, hvz⟩
              · cases h1
              · exact hStep_out_uniq v z w hvz hvw
            · rintro rfl; exact Or.inr ⟨rfl, rfl, hvw⟩
          · simp [Digraph.mem_outNeighbors, Φ₀]
        simp [Digraph.outDegree, hN, hcond]
      · have hN : Φ₀.outNeighbors (v, true) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun ⟨z, b⟩ hmem => by
            rcases Φ₀.mem_outNeighbors.mp hmem with ⟨h1, _⟩ | ⟨_, _, hvz⟩
            · cases h1
            · have hv_mem := (hStep_mem v z hvz).1
              by_cases hvY : v ∈ Y
              · exact hStep_not_out_Y v hvY z hvz
              · exact hcond ⟨hv_mem, hvY⟩
        simp [Digraph.outDegree, hN, hcond]
    let X_used := X.filter PathMem
    let Y_used := Y.filter PathMem
    have hX_used_card : X_used.card = m := by
      have hex_head : ∀ i : Fin ps.length, ∃ u ∈ X, u ∈ ps.get i ∧
          ∀ z ∈ ps.get i, z ∈ X → z = u := by
        intro i
        obtain ⟨u, b, t, heq, huX, _, _, _, hnoX, _⟩ := hclean (ps.get i) (List.get_mem ps i)
        refine ⟨u, huX, by rw [heq]; exact List.mem_cons_self .., fun z hz hzX => ?_⟩
        rw [heq] at hz
        rcases List.mem_cons.mp hz with rfl | hzt
        · rfl
        · exact False.elim (hnoX z hzt hzX)
      choose g hgX hg_mem hg_uniq using hex_head
      have hcard_eq : X_used.card = (Finset.univ : Finset (Fin ps.length)).card := by
        symm
        refine Finset.card_bij (fun i _ => g i)
          (fun i _ => Finset.mem_filter.mpr ⟨hgX i, ps.get i, List.get_mem ps i, hg_mem i⟩)
          (fun i₁ _ i₂ _ heq => ?_)
          (fun x hx => ?_)
        · by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (List.pairwise_iff_get.mp hpw i₁ i₂ hlt) (hg_mem i₁) (heq ▸ hg_mem i₂)
          · exact (List.pairwise_iff_get.mp hpw i₂ i₁ hgt) (hg_mem i₂) (heq ▸ hg_mem i₁)
        · obtain ⟨hxX, p, hp, hxp⟩ := Finset.mem_filter.mp hx
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
          exact ⟨i, Finset.mem_univ i, (hg_uniq i x hxp hxX).symm⟩
      rw [hcard_eq, Finset.card_univ, Fintype.card_fin, hlen]
    have hex_x₀ : ∃ x₀ ∈ X, ¬ PathMem x₀ := by
      have hlt : X_used.card < X.card := by omega
      obtain ⟨x₀, hx₀X, hx₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨x₀, hx₀X, fun hpm => hx₀_not (Finset.mem_filter.mpr ⟨hx₀X, hpm⟩)⟩
    obtain ⟨x₀, hx₀X, hx₀_free⟩ := hex_x₀
    have hY_used_le : Y_used.card ≤ m := by
      have hex_end : ∀ y ∈ Y_used, ∃ i : Fin ps.length, y ∈ ps.get i := by
        intro y hy
        obtain ⟨_, p, hp, hyp⟩ := Finset.mem_filter.mp hy
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
        exact ⟨i, hyp⟩
      choose idx hidx using hex_end
      have hpos_ps : 0 < ps.length ∨ Y_used = ∅ := by
        by_cases h0 : ps.length = 0
        · right
          refine Finset.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
          obtain ⟨_, p, hp, _⟩ := Finset.mem_filter.mp hy
          have : ps = [] := List.eq_nil_of_length_eq_zero h0
          subst this; exact List.not_mem_nil hp
        · left; omega
      rcases hpos_ps with hpos_len | hY_emp
      · have : Y_used.card ≤ (Finset.univ : Finset (Fin ps.length)).card := by
          refine Finset.card_le_card_of_injOn (fun y =>
            if hy : y ∈ Y_used then idx y hy else ⟨0, hpos_len⟩)
            (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
          intro y₁ hy₁ y₂ hy₂ heq
          rw [Finset.mem_coe] at hy₁ hy₂
          simp only [hy₁, hy₂, ↓reduceDIte] at heq
          let i := idx y₁ hy₁
          have hm₁ : y₁ ∈ ps.get i := hidx y₁ hy₁
          have hm₂ : y₂ ∈ ps.get i := by dsimp [i]; rw [heq]; exact hidx y₂ hy₂
          obtain ⟨a, b, t, heq_p, _, _, _, _, _, hnoY⟩ := hclean (ps.get i) (List.get_mem ps i)
          have hy₁Y := (Finset.mem_filter.mp hy₁).1
          have hy₂Y := (Finset.mem_filter.mp hy₂).1
          have h1b : y₁ = b := by by_contra hne; exact hnoY y₁ hm₁ hne hy₁Y
          have h2b : y₂ = b := by by_contra hne; exact hnoY y₂ hm₂ hne hy₂Y
          exact h1b.trans h2b.symm
        simpa [hlen] using this
      · simp [hY_emp]
    have hex_y₀ : ∃ y₀ ∈ Y, ¬ PathMem y₀ := by
      have hlt : Y_used.card < Y.card := by omega
      obtain ⟨y₀, hy₀Y, hy₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨y₀, hy₀Y, fun hpm => hy₀_not (Finset.mem_filter.mpr ⟨hy₀Y, hpm⟩)⟩
    obtain ⟨y₀, hy₀Y, hy₀_free⟩ := hex_y₀
    let R := residualDigraph G Φ₀
    let W : Finset (V × Bool) :=
      Finset.univ.filter (fun z => ∃ l : List (V × Bool), R.IsWalk (x₀, false) z l)
    have hmem_W : ∀ z, z ∈ W ↔ ∃ l : List (V × Bool), R.IsWalk (x₀, false) z l := by
      intro z; simp [W]
    have hW_step : ∀ a b, a ∈ W → R.Adj a b → b ∈ W := by
      intro a b ha hab
      obtain ⟨l, hl⟩ := (hmem_W a).mp ha
      exact (hmem_W b).mpr ⟨l ++ [b], hl.append ⟨hab, rfl⟩⟩
    have hx₀_W : (x₀, false) ∈ W := (hmem_W _).mpr ⟨[], rfl⟩
    have hy₀_W : (y₀, true) ∈ W := by
      by_contra hy₀_notW
      let S : Finset V := Finset.univ.filter (fun v => (v, false) ∈ W ∧ (v, true) ∉ W)
      have hS_pm : ∀ v ∈ S, PathMem v := by
        intro v hv
        obtain ⟨hvf, hvt⟩ := (Finset.mem_filter.mp hv).2
        by_contra hnot
        have hadjR : R.Adj (v, false) (v, true) :=
          Or.inl ⟨Or.inl ⟨rfl, rfl, rfl⟩, by simp [Φ₀, hnot]⟩
        exact hvt (hW_step _ _ hvf hadjR)
      have hback : ∀ p ∈ ps, ∀ l₁ l₂ l₃ : List V, ∀ u v : V,
          p = l₁ ++ u :: l₂ ++ v :: l₃ → (v, false) ∈ W → (u, true) ∈ W := by
        intro p hp l₁ l₂
        induction l₂ generalizing l₁ with
        | nil =>
          intro l₃ u v heq hvf
          have hstep : PathStep u v := ⟨p, hp, l₁, l₃, by simpa [List.append_assoc] using heq⟩
          have hadjR : R.Adj (v, false) (u, true) := Or.inr (Or.inr ⟨rfl, rfl, hstep⟩)
          exact hW_step _ _ hvf hadjR
        | cons w l₂' ih =>
          intro l₃ u v heq hvf
          have heq' : p = (l₁ ++ [u]) ++ w :: l₂' ++ v :: l₃ := by
            simpa [List.append_assoc] using heq
          have hwt : (w, true) ∈ W := ih (l₁ ++ [u]) l₃ w v heq' hvf
          have hw_pm : PathMem w := ⟨p, hp, by
            rw [heq]; exact List.mem_append_left _
              (List.mem_append_right _ (List.mem_cons_of_mem u (List.mem_cons_self ..)))⟩
          have hadj1 : R.Adj (w, true) (w, false) := Or.inr (Or.inl ⟨rfl, rfl, rfl, hw_pm⟩)
          have hwf : (w, false) ∈ W := hW_step _ _ hwt hadj1
          have hstep_uw : PathStep u w := ⟨p, hp, l₁, l₂' ++ v :: l₃, by
            simpa [List.append_assoc] using heq⟩
          have hadj2 : R.Adj (w, false) (u, true) := Or.inr (Or.inr ⟨rfl, rfl, hstep_uw⟩)
          exact hW_step _ _ hwf hadj2
      have hS_card_le : S.card ≤ m := by
        by_cases h0 : ps.length = 0
        · have hS_emp : S = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
              obtain ⟨p, hp, _⟩ := hS_pm v hv
              have : ps = [] := List.eq_nil_of_length_eq_zero h0
              subst this; exact List.not_mem_nil hp
          simp [hS_emp]
        · have hpos_len : 0 < ps.length := by omega
          have hex_p : ∀ v ∈ S, ∃ i : Fin ps.length, v ∈ ps.get i := by
            intro v hv
            obtain ⟨p, hp, hvp⟩ := hS_pm v hv
            obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
            exact ⟨i, hvp⟩
          choose sIdx hsIdx using hex_p
          have : S.card ≤ (Finset.univ : Finset (Fin ps.length)).card := by
            refine Finset.card_le_card_of_injOn
              (fun v => if hv : v ∈ S then sIdx v hv else ⟨0, hpos_len⟩)
              (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
            intro v₁ hv₁ v₂ hv₂ heq
            rw [Finset.mem_coe] at hv₁ hv₂
            simp only [hv₁, hv₂, ↓reduceDIte] at heq
            by_contra hne
            let p := ps.get (sIdx v₁ hv₁)
            have hp : p ∈ ps := List.get_mem ps _
            have hm₁ : v₁ ∈ p := hsIdx v₁ hv₁
            have hm₂ : v₂ ∈ p := by dsimp [p]; rw [heq]; exact hsIdx v₂ hv₂
            obtain ⟨l₁, r₁, hs₁⟩ := List.append_of_mem hm₁
            have hm₂' : v₂ ∈ l₁ ++ v₁ :: r₁ := hs₁ ▸ hm₂
            rcases List.mem_append.mp hm₂' with h_before | h_after
            · obtain ⟨a, b, hs₂⟩ := List.append_of_mem h_before
              have heq_p : p = a ++ v₂ :: b ++ v₁ :: r₁ := by
                simp [hs₁, hs₂, List.append_assoc]
              have hv₂t := hback p hp a b r₁ v₂ v₁ heq_p (Finset.mem_filter.mp hv₁).2.1
              exact (Finset.mem_filter.mp hv₂).2.2 hv₂t
            · rcases List.mem_cons.mp h_after with rfl | h_strict_after
              · exact hne rfl
              · obtain ⟨a, b, hs₂⟩ := List.append_of_mem h_strict_after
                have heq_p : p = l₁ ++ v₁ :: a ++ v₂ :: b := by
                  simp [hs₁, hs₂, List.append_assoc]
                have hv₁t := hback p hp l₁ a b v₁ v₂ heq_p (Finset.mem_filter.mp hv₂).2.1
                exact (Finset.mem_filter.mp hv₁).2.2 hv₁t
          simpa [hlen] using this
      have hx₀_notS : x₀ ∉ S := fun h => hx₀_free (hS_pm x₀ h)
      have hy₀_notS : y₀ ∉ S := fun h => hy₀_free (hS_pm y₀ h)
      obtain ⟨lD, hwalkD, havoidS⟩ := hconn S (by omega) x₀ y₀ hx₀_notS hy₀_notS
      have hx₀_trueW : (x₀, true) ∈ W := by
        by_contra hnot
        exact hx₀_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_W, hnot⟩)
      have hprop : ∀ {u : V} {l : List V},
          D.IsWalk u y₀ l → (∀ z ∈ l, z ∉ S) → (u, true) ∈ W → (y₀, true) ∈ W := by
        intro u l
        induction l generalizing u with
        | nil =>
          intro hw _ hut
          simp only [Digraph.IsWalk] at hw
          rwa [← hw]
        | cons v rest ih =>
          intro ⟨huv, hrest⟩ havoid hut
          have hv_notS : v ∉ S := havoid v (List.mem_cons_self ..)
          have hvf : (v, false) ∈ W := by
            by_cases hstep : PathStep u v
            · obtain ⟨lR, hlR⟩ := (hmem_W (u, true)).mp hut
              have hne_lR : lR ≠ [] := by
                rintro rfl; simp only [Digraph.IsWalk] at hlR; cases hlR
              let initR := lR.dropLast
              have hlR_eq : initR ++ [(u, true)] = lR := by
                rw [← hlR.getLast_eq hne_lR]
                exact List.dropLast_append_getLast hne_lR
              rw [← hlR_eq] at hlR
              obtain ⟨z_prev, hw_prev, hlast_step⟩ := hlR.split
              have hz_prev_W : z_prev ∈ W := (hmem_W z_prev).mpr ⟨initR, hw_prev⟩
              have hadj_prev : R.Adj z_prev (u, true) := hlast_step.1
              have hu_pm : PathMem u := (hStep_mem u v hstep).1
              rcases hadj_prev with ⟨hG_prev, hnotΦ_prev⟩ | hΦ_rev
              · rcases hG_prev with ⟨hz2, _, hzeq⟩ | ⟨_, hfalse, _⟩
                · cases z_prev with
                  | mk zw zb =>
                    dsimp only at hz2 hzeq
                    subst hz2 hzeq
                    exact False.elim (hnotΦ_prev (Or.inl ⟨rfl, rfl, rfl, hu_pm⟩))
                · cases hfalse
              · rcases hΦ_rev with ⟨hfalse, _⟩ | ⟨_, hz2, hstep_uz⟩
                · cases hfalse
                · cases z_prev with
                  | mk zw zb =>
                    dsimp only at hz2 hstep_uz
                    subst hz2
                    have hzw_eq : zw = v := hStep_out_uniq u zw v hstep_uz hstep
                    rwa [← hzw_eq]
            · have hadjR : R.Adj (u, true) (v, false) :=
                Or.inl ⟨Or.inr ⟨rfl, rfl, huv⟩, by
                  rintro (⟨h1, _⟩ | ⟨_, _, hs⟩)
                  · cases h1
                  · exact hstep hs⟩
              exact hW_step _ _ hut hadjR
          have hvt : (v, true) ∈ W := by
            by_contra hnot
            exact hv_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvf, hnot⟩)
          exact ih hrest (fun z hz => havoid z (List.mem_cons_of_mem v hz)) hvt
      exact hy₀_notW (hprop hwalkD (fun z hz => havoidS z (List.mem_cons_of_mem x₀ hz)) hx₀_trueW)
    obtain ⟨q₀, hq₀⟩ := (hmem_W (y₀, true)).mp hy₀_W
    obtain ⟨q, hq_walk, hq_nd, _⟩ := hq₀.exists_nodup_subwalk (le_refl q₀.length)
    obtain ⟨Φ₁, hΦ₁_sub, hΦ₁_bal⟩ :=
      exists_augmented_subdigraph (splitDigraph_no_digon D) Φ₀ hΦ₀_sub hq_nd hq_walk
    let X_act := insert x₀ X_used
    let Y_act := insert y₀ Y_used
    have hx₀_not_Xused : x₀ ∉ X_used := by simp [X_used, hx₀_free]
    have hX_act_card : X_act.card = m + 1 := by
      rw [Finset.card_insert_of_notMem hx₀_not_Xused, hX_used_card]
    have hX_act_sub : X_act ⊆ X :=
      Finset.insert_subset_iff.mpr ⟨hx₀X, Finset.filter_subset _ _⟩
    have hY_act_sub : Y_act ⊆ Y :=
      Finset.insert_subset_iff.mpr ⟨hy₀Y, Finset.filter_subset _ _⟩
    have hΦ₁_out_false_le1 : ∀ v : V, Φ₁.outDegree (v, false) ≤ 1 := by
      intro v
      have hsubN : Φ₁.outNeighbors (v, false) ⊆ G.outNeighbors (v, false) :=
        fun z hz => G.mem_outNeighbors.mpr (hΦ₁_sub _ _ (Φ₁.mem_outNeighbors.mp hz))
      have := Finset.card_le_card hsubN
      rwa [outNeighbors_splitDigraph_false, Finset.card_singleton] at this
    have hΦ₁_in_true_le1 : ∀ v : V, Φ₁.inDegree (v, true) ≤ 1 := by
      intro v
      have hsubN : Φ₁.inNeighbors (v, true) ⊆ G.inNeighbors (v, true) :=
        fun z hz => G.mem_inNeighbors.mpr (hΦ₁_sub _ _ (Φ₁.mem_inNeighbors.mp hz))
      have := Finset.card_le_card hsubN
      rwa [inNeighbors_splitDigraph_true, Finset.card_singleton] at this
    have hbal₀_false : ∀ v : V, nodeBal Φ₀ (v, false) = if v ∈ X_used then 1 else 0 := by
      intro v
      simp only [nodeBal, hΦ₀_out_false, hΦ₀_in_false, X_used, Finset.mem_filter]
      by_cases hpm : PathMem v <;> by_cases hvX : v ∈ X <;> simp [hpm, hvX]
    have hbal₀_true : ∀ v : V, nodeBal Φ₀ (v, true) = if v ∈ Y_used then -1 else 0 := by
      intro v
      simp only [nodeBal, hΦ₀_out_true, hΦ₀_in_true, Y_used, Finset.mem_filter]
      by_cases hpm : PathMem v <;> by_cases hvY : v ∈ Y <;> simp [hpm, hvY]
    have hΦ₁_false : ∀ v : V,
        (v ∈ X_act → Φ₁.outDegree (v, false) = 1 ∧ Φ₁.inDegree (v, false) = 0) ∧
        (v ∉ X_act → Φ₁.outDegree (v, false) = Φ₁.inDegree (v, false)) := by
      intro v
      have hb := hΦ₁_bal (v, false)
      rw [hbal₀_false] at hb
      have hne_yt : ¬ ((v, false) = (y₀, true)) := by simp
      simp only [hne_yt, ↓reduceIte] at hb
      have heq_x0 : ((v, false) = (x₀, false)) ↔ (v = x₀) := by simp
      have hle := hΦ₁_out_false_le1 v
      simp only [nodeBal, heq_x0] at hb
      constructor
      · intro hv
        have hb1 : (Φ₁.outDegree (v, false) : ℤ) - (Φ₁.inDegree (v, false) : ℤ) = 1 := by
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · simp [hx₀_not_Xused] at hb; omega
          · have hne : v ≠ x₀ := fun h => hx₀_not_Xused (h ▸ hv')
            simp [hv', hne] at hb; omega
        omega
      · intro hv
        have h1 : v ≠ x₀ := fun h => hv (h ▸ Finset.mem_insert_self _ _)
        have h2 : v ∉ X_used := fun h => hv (Finset.mem_insert_of_mem h)
        simp [h1, h2] at hb; omega
    have hΦ₁_true : ∀ v : V,
        (v ∈ Y_act → Φ₁.inDegree (v, true) = 1 ∧ Φ₁.outDegree (v, true) = 0) ∧
        (v ∉ Y_act → Φ₁.outDegree (v, true) = Φ₁.inDegree (v, true)) := by
      intro v
      have hb := hΦ₁_bal (v, true)
      rw [hbal₀_true] at hb
      have hne_xf : ¬ ((v, true) = (x₀, false)) := by simp
      simp only [hne_xf, ↓reduceIte] at hb
      have heq_y0 : ((v, true) = (y₀, true)) ↔ (v = y₀) := by simp
      have hle := hΦ₁_in_true_le1 v
      simp only [nodeBal, heq_y0] at hb
      have hy₀_not_Yused : y₀ ∉ Y_used := by simp [Y_used, hy₀_free]
      constructor
      · intro hv
        have hb1 : (Φ₁.outDegree (v, true) : ℤ) - (Φ₁.inDegree (v, true) : ℤ) = -1 := by
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · simp [hy₀_not_Yused] at hb; omega
          · have hne : v ≠ y₀ := fun h => hy₀_not_Yused (h ▸ hv')
            simp [hv', hne] at hb; omega
        omega
      · intro hv
        have h1 : v ≠ y₀ := fun h => hv (h ▸ Finset.mem_insert_self _ _)
        have h2 : v ∉ Y_used := fun h => hv (Finset.mem_insert_of_mem h)
        simp [h1, h2] at hb; omega
    let Step₁ : V → V → Prop := fun a b => Φ₁.Adj (a, true) (b, false)
    have hStep₁_adj : ∀ a b, Step₁ a b → D.Adj a b := by
      intro a b h
      rcases hΦ₁_sub _ _ h with ⟨h1, _⟩ | ⟨_, _, hadj⟩
      · cases h1
      · exact hadj
    have hStep₁_inj : ∀ u₁ u₂ z, Step₁ u₁ z → Step₁ u₂ z → u₁ = u₂ := by
      intro u₁ u₂ z h1 h2
      have hm1 : (u₁, true) ∈ Φ₁.inNeighbors (z, false) := Φ₁.mem_inNeighbors.mpr h1
      have hm2 : (u₂, true) ∈ Φ₁.inNeighbors (z, false) := Φ₁.mem_inNeighbors.mpr h2
      have hle_in : Φ₁.inDegree (z, false) ≤ 1 := by
        by_cases hz : z ∈ X_act
        · rw [((hΦ₁_false z).1 hz).2]; omega
        · rw [← (hΦ₁_false z).2 hz]; exact hΦ₁_out_false_le1 z
      have : (u₁, true) = (u₂, true) :=
        Finset.card_le_one.mp hle_in (u₁, true) hm1 (u₂, true) hm2
      exact (Prod.mk.inj this).1
    have hStep₁_src : ∀ x ∈ X_act, ∀ u, ¬ Step₁ u x := by
      intro x hx u hux
      have hpos : 0 < Φ₁.inDegree (x, false) :=
        Finset.card_pos.mpr ⟨(u, true), Φ₁.mem_inNeighbors.mpr hux⟩
      have hzero := ((hΦ₁_false x).1 hx).2
      omega
    have hActive_next : ∀ v : V, Φ₁.outDegree (v, false) = 1 → v ∉ Y_act →
        ∃ w : V, Step₁ v w := by
      intro v hout1 hvY
      have hsubN : Φ₁.outNeighbors (v, false) ⊆ {(v, true)} := by
        rw [← outNeighbors_splitDigraph_false D v]
        exact fun z hz => G.mem_outNeighbors.mpr (hΦ₁_sub _ _ (Φ₁.mem_outNeighbors.mp hz))
      have heqN : Φ₁.outNeighbors (v, false) = {(v, true)} :=
        Finset.eq_of_subset_of_card_le hsubN (by rw [Finset.card_singleton, ← Digraph.outDegree, hout1])
      have hadj_vt : Φ₁.Adj (v, false) (v, true) :=
        Φ₁.mem_outNeighbors.mp (by rw [heqN]; simp)
      have hin_vt_pos : 0 < Φ₁.inDegree (v, true) :=
        Finset.card_pos.mpr ⟨(v, false), Φ₁.mem_inNeighbors.mpr hadj_vt⟩
      have hout_vt_pos : 0 < Φ₁.outDegree (v, true) := by
        rw [(hΦ₁_true v).2 hvY]; exact hin_vt_pos
      obtain ⟨⟨w, b⟩, hwb⟩ := Finset.card_pos.mp hout_vt_pos
      have hadj_wb := Φ₁.mem_outNeighbors.mp hwb
      rcases hΦ₁_sub _ _ hadj_wb with ⟨h1, _⟩ | ⟨_, hb, _⟩
      · cases h1
      · dsimp only at hb; subst hb; exact ⟨w, hadj_wb⟩
    have hStep₁_active : ∀ u w : V, Step₁ u w → Φ₁.outDegree (w, false) = 1 := by
      intro u w huw
      have hin_pos : 0 < Φ₁.inDegree (w, false) :=
        Finset.card_pos.mpr ⟨(u, true), Φ₁.mem_inNeighbors.mpr huw⟩
      have hw_notX : w ∉ X_act := fun hw => by
        have := ((hΦ₁_false w).1 hw).2; omega
      have hle := hΦ₁_out_false_le1 w
      have heq := (hΦ₁_false w).2 hw_notX
      omega
    let fuel₀ := Fintype.card V
    have htrace_walk : ∀ (fuel : ℕ) (v : V),
        Φ₁.outDegree (v, false) = 1 →
        (∃ y ∈ Y_act, D.IsWalk v y (traceFlowAux Φ₁ Y_act fuel v)) ∨
        (traceFlowAux Φ₁ Y_act fuel v).length = fuel := by
      intro fuel
      induction fuel with
      | zero => intro _ _; exact Or.inr rfl
      | succ f ih =>
        intro v hout1
        simp only [traceFlowAux]
        by_cases hvY : v ∈ Y_act
        · simp only [hvY, ↓reduceIte]
          exact Or.inl ⟨v, hvY, rfl⟩
        · have hex := hActive_next v hout1 hvY
          simp only [hvY, ↓reduceIte]
          split_ifs with hex'
          · let w := Classical.choose hex'
            have hvw : Step₁ v w := Classical.choose_spec hex'
            rcases ih w (hStep₁_active v w hvw) with ⟨y, hyY, hwy⟩ | hlen_f
            · exact Or.inl ⟨y, hyY, ⟨hStep₁_adj v w hvw, hwy⟩⟩
            · exact Or.inr (by simp [w, hlen_f])
          · exact absurd hex hex'
    have htrace_hits_Y : ∀ x ∈ X_act,
        ∃ y ∈ Y_act, D.IsWalk x y (traceFlowAux Φ₁ Y_act fuel₀ x) := by
      intro x hx
      have hout1 := ((hΦ₁_false x).1 hx).1
      rcases htrace_walk fuel₀ x hout1 with hhit | hlen_full
      · exact hhit
      · have hnd_x : (x :: traceFlowAux Φ₁ Y_act fuel₀ x).Nodup :=
          nodup_of_stepChain_source hStep₁_inj (hStep₁_src x hx)
            (traceFlowAux_stepChain Φ₁ Y_act fuel₀ x)
        have hcard_le : (x :: traceFlowAux Φ₁ Y_act fuel₀ x).length ≤ Fintype.card V := by
          rw [← List.toFinset_card_of_nodup hnd_x]
          exact Finset.card_le_univ _
        simp only [List.length_cons, hlen_full, fuel₀] at hcard_le
        omega
    have hex_clean_x : ∀ x ∈ X_act, ∃ p : List V,
        IsCleanPath D X Y p ∧ ∀ z ∈ p, z ∈ x :: traceFlowAux Φ₁ Y_act fuel₀ x := by
      intro x hx
      obtain ⟨y, hyY, hwalk_xy⟩ := htrace_hits_Y x hx
      exact exists_clean_subpath hXY (hX_act_sub hx) (hY_act_sub hyY) hwalk_xy
    choose cleanOf hcleanOf_is hcleanOf_sub using hex_clean_x
    let xl := X_act.toList
    have hxl_nd : xl.Nodup := Finset.nodup_toList X_act
    have hxl_len : xl.length = m + 1 := by rw [Finset.length_toList, hX_act_card]
    let ps_new : List (List V) :=
      xl.attach.map (fun ⟨x, hx⟩ => cleanOf x (Finset.mem_toList.mp hx))
    refine ⟨ps_new, ?_, ?_, ?_⟩
    · simp [ps_new, hxl_len]
    · intro p hp
      simp only [ps_new, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hp
      obtain ⟨x, hx_xl, rfl⟩ := hp
      exact hcleanOf_is x (Finset.mem_toList.mp hx_xl)
    · rw [List.pairwise_map]
      have hnd_att : xl.attach.Nodup := hxl_nd.attach
      rw [List.pairwise_iff_get]
      intro i j hij
      let xi := xl.attach.get i
      let xj := xl.attach.get j
      have hxi_mem : xi.1 ∈ X_act := Finset.mem_toList.mp xi.2
      have hxj_mem : xj.1 ∈ X_act := Finset.mem_toList.mp xj.2
      have hne_ij : xi.1 ≠ xj.1 := by
        intro heq
        have : xi = xj := Subtype.ext heq
        exact (ne_of_lt hij) ((List.Nodup.get_inj_iff hnd_att).mp this)
      have hdisj_raw := disjoint_of_stepChain_sources hStep₁_inj hne_ij
        (hStep₁_src xi.1 hxi_mem) (hStep₁_src xj.1 hxj_mem)
        (traceFlowAux_stepChain Φ₁ Y_act fuel₀ xi.1)
        (traceFlowAux_stepChain Φ₁ Y_act fuel₀ xj.1)
      intro z hzi hzj
      exact hdisj_raw (hcleanOf_sub xi.1 hxi_mem z hzi) (hcleanOf_sub xj.1 hxj_mem z hzj)

/-! ### Four-cycle helpers and Bai–Manoussakis proof of `f(3) = 5` -/

private theorem four_le_length_of_no_digon_no_tri {V : Type*} {D : Digraph V} {c : List V}
    (hno2 : ∀ u v, D.Adj u v → ¬ D.Adj v u)
    (hno3 : ∀ a b d, D.Adj a b → D.Adj b d → D.Adj d a → False)
    (hc : D.IsCycle c) : 4 ≤ c.length := by
  cases c with
  | nil => exact False.elim hc
  | cons x₁ t₁ =>
    cases t₁ with
    | nil => exact False.elim (D.loopless x₁ hc.2.1)
    | cons x₂ t₂ =>
      cases t₂ with
      | nil => exact False.elim (hno2 x₁ x₂ hc.2.1 hc.2.2.1)
      | cons x₃ t₃ =>
        cases t₃ with
        | nil => exact False.elim (hno3 x₁ x₂ x₃ hc.2.1 hc.2.2.1 hc.2.2.2.1)
        | cons _ _ => simp

private theorem unique_in_head_of_four_cycle {V : Type*} [DecidableEq V] {D : Digraph V}
    (hno2 : ∀ u v, D.Adj u v → ¬ D.Adj v u)
    (hno3 : ∀ a b d, D.Adj a b → D.Adj b d → D.Adj d a → False)
    {a b c d u : V} (hc : D.IsCycle [a, b, c, d])
    (hu : u ∈ ({a, b, c, d} : Finset V)) (hua : D.Adj u a) : u = d := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact False.elim (D.loopless u hua)
  · exact False.elim (hno2 a u hc.2.1 hua)
  · exact False.elim (hno3 a b u hc.2.1 hc.2.2.1 hua)
  · rfl

private theorem isCycle4_fourth {V : Type*} {D : Digraph V} {a b c d : V}
    (hc : D.IsCycle [a, b, c, d]) : D.Adj d a :=
  hc.2.2.2.2.1

private theorem finset4_rot1 {V : Type*} [DecidableEq V] (a b c d : V) :
    ({b, c, d, a} : Finset V) = {a, b, c, d} := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
         fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩

private theorem finset4_rot2 {V : Type*} [DecidableEq V] (a b c d : V) :
    ({c, d, a, b} : Finset V) = {a, b, c, d} :=
  (finset4_rot1 b c d a).trans (finset4_rot1 a b c d)

private theorem finset4_rot3 {V : Type*} [DecidableEq V] (a b c d : V) :
    ({d, a, b, c} : Finset V) = {a, b, c, d} :=
  (finset4_rot1 c d a b).trans (finset4_rot2 a b c d)

private theorem unique_in_of_four_cycle {V : Type*} [DecidableEq V] {D : Digraph V}
    (hno2 : ∀ u v, D.Adj u v → ¬ D.Adj v u)
    (hno3 : ∀ a b d, D.Adj a b → D.Adj b d → D.Adj d a → False)
    {a b c d v u₁ u₂ : V} (hc : D.IsCycle [a, b, c, d])
    (hv : v ∈ ({a, b, c, d} : Finset V))
    (hu₁ : u₁ ∈ ({a, b, c, d} : Finset V)) (hu₂ : u₂ ∈ ({a, b, c, d} : Finset V))
    (h1 : D.Adj u₁ v) (h2 : D.Adj u₂ v) : u₁ = u₂ := by
  have hc1 : D.IsCycle [b, c, d, a] := hc.rotate_one
  have hc2 : D.IsCycle [c, d, a, b] := hc1.rotate_one
  have hc3 : D.IsCycle [d, a, b, c] := hc2.rotate_one
  have hs1 := finset4_rot1 a b c d
  have hs2 := finset4_rot2 a b c d
  have hs3 := finset4_rot3 a b c d
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · rw [unique_in_head_of_four_cycle hno2 hno3 hc hu₁ h1,
        unique_in_head_of_four_cycle hno2 hno3 hc hu₂ h2]
  · rw [← hs1] at hu₁ hu₂
    rw [unique_in_head_of_four_cycle hno2 hno3 hc1 hu₁ h1,
        unique_in_head_of_four_cycle hno2 hno3 hc1 hu₂ h2]
  · rw [← hs2] at hu₁ hu₂
    rw [unique_in_head_of_four_cycle hno2 hno3 hc2 hu₁ h1,
        unique_in_head_of_four_cycle hno2 hno3 hc2 hu₂ h2]
  · rw [← hs3] at hu₁ hu₂
    rw [unique_in_head_of_four_cycle hno2 hno3 hc3 hu₁ h1,
        unique_in_head_of_four_cycle hno2 hno3 hc3 hu₂ h2]

/-- Lichiardopol–Pór–Sereni (2009) / Bai–Manoussakis (2018): every nonempty finite simple loopless
digraph with minimum out-degree at least `5` contains `3` pairwise vertex-disjoint directed cycles. -/
theorem validOutDegreeThreshold_three_five : ValidOutDegreeThreshold 3 5 := by
  by_contra hnot
  obtain ⟨n, hn_pos, D, hreg, hno, hmin⟩ := exists_minOrder_outRegular_counterexample hnot
  have hno2 : ∀ u v : Fin n, D.Adj u v → ¬ D.Adj v u := by
    intro u v huv hvu
    have hne_uv : u ≠ v := fun h => D.loopless u (h ▸ huv)
    let S2 : Finset (Fin n) := {u, v}
    have hS2 : S2.card = 2 := Finset.card_pair hne_uv
    have hn_ge6 : 6 ≤ n := by
      let v₀ : Fin n := ⟨0, hn_pos⟩
      have := D.outDegree_le_card_sub_one v₀
      rw [hreg v₀, Fintype.card_fin] at this; omega
    have hex_z : ∃ z : Fin n, z ∉ S2 := by
      have : S2.card < (Finset.univ : Finset (Fin n)).card := by simp [hS2]; omega
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card this
      exact ⟨z, hz⟩
    obtain ⟨z₀, hz₀⟩ := hex_z
    have : Nonempty {z : Fin n // z ∉ S2} := ⟨⟨z₀, hz₀⟩⟩
    have hd_compl : ∀ w : {z : Fin n // z ∉ S2}, 3 ≤ (D.induce (· ∉ S2)).outDegree w := by
      intro w
      have hge := D.outDegree_induce_compl_ge S2 w
      rw [hreg w.1, hS2] at hge; omega
    have hrest := HasDisjointCycles.of_validOutDegreeThreshold
      (D.induce (· ∉ S2)) validOutDegreeThreshold_two_three hd_compl
    have hc2 : D.IsCycle [u, v] := ⟨by simp [hne_uv], huv, hvu, rfl⟩
    have hP : ∀ x ∈ ([u, v] : List (Fin n)), ¬ (x ∉ S2) := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [S2]
    exact hno (Digraph.HasDisjointCycles.cons_of_disjoint hc2 hP hrest)
  have hn_ge11 : 11 ≤ n := by
    have harcs := two_mul_sum_arcs_le_of_no_digon D Finset.univ (fun u _ w _ => hno2 u w)
    have hsum : (∑ u ∈ (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter (fun w => D.Adj u w)).card) = n * 5 := by
      have : ∀ u : Fin n, (Finset.univ.filter (fun w => D.Adj u w)).card = 5 :=
        fun u => by simpa [Digraph.outDegree, Digraph.outNeighbors] using hreg u
      simp [this]
    rw [hsum, Finset.card_univ, Fintype.card_fin] at harcs
    rcases n with _ | m
    · omega
    · simp only [Nat.add_sub_cancel] at harcs; nlinarith
  obtain ⟨hin_pos, hcommon_nd⟩ :=
    inDegree_pos_and_common_inNeighbor hn_pos (by norm_num : 1 ≤ 5) D hreg hno hmin
  have hcommon : ∀ x y : Fin n, D.Adj x y → ∃ w : Fin n, D.Adj w x ∧ D.Adj w y :=
    fun x y hxy => hcommon_nd x y hxy (hno2 x y hxy)
  have hin_cycle : ∀ v : Fin n, ∃ c : List (Fin n),
      D.IsCycle c ∧ ∀ z ∈ c, z ∈ D.inNeighbors v := by
    intro v
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin_pos v)
    have : Nonempty {x : Fin n // x ∈ D.inNeighbors v} := ⟨⟨u₀, hu₀⟩⟩
    let Din := D.induce (· ∈ D.inNeighbors v)
    have hDin_in : ∀ z : {x : Fin n // x ∈ D.inNeighbors v}, 0 < Din.inDegree z := by
      intro z
      obtain ⟨w, hwz, hwv⟩ := hcommon z.1 v (D.mem_inNeighbors.mp z.2)
      exact Finset.card_pos.mpr ⟨⟨w, D.mem_inNeighbors.mpr hwv⟩, Din.mem_inNeighbors.mpr hwz⟩
    obtain ⟨c_sub, hc_sub⟩ := Din.exists_isCycle_of_inDegree_pos hDin_in
    refine ⟨c_sub.map Subtype.val,
      hc_sub.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h), ?_⟩
    intro z hz; rw [List.mem_map] at hz; obtain ⟨u, _, rfl⟩ := hz; exact u.2
  have hconn3 : ∀ S : Finset (Fin n), S.card < 3 → ∀ a b : Fin n, a ∉ S → b ∉ S →
      ∃ l : List (Fin n), D.IsWalk a b l ∧ ∀ z ∈ a :: l, z ∉ S := by
    intro S hS_card a b haS hbS
    by_contra hnowalk
    let B : Finset (Fin n) := Finset.univ.filter (fun w =>
      ∃ l : List (Fin n), D.IsWalk a w l ∧ ∀ z ∈ a :: l, z ∉ S)
    have haB : a ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ a, [], rfl,
      fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact haS⟩
    have hb_notB : b ∉ B := fun h => hnowalk (Finset.mem_filter.mp h).2
    have hB_closed : ∀ u ∈ B, ∀ w : Fin n, D.Adj u w → w ∉ S → w ∈ B := by
      intro u hu w huw hwS
      obtain ⟨l, hl, hav⟩ := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, l ++ [w], hl.append ⟨huw, rfl⟩, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact haS
      · rcases List.mem_append.mp hz' with hzl | hzw
        · exact hav z (List.mem_cons_of_mem a hzl)
        · simp only [List.mem_singleton] at hzw; subst hzw; exact hwS
    have : Nonempty {w : Fin n // w ∈ B} := ⟨⟨a, haB⟩⟩
    let DB := D.induce (· ∈ B)
    have hDB_deg : ∀ u : {w : Fin n // w ∈ B}, 3 ≤ DB.outDegree u := by
      intro u
      have hsub_BS : D.outNeighbors u.1 ⊆ B ∪ S := by
        intro w hw
        by_cases hwS : w ∈ S
        · exact Finset.mem_union_right B hwS
        · exact Finset.mem_union_left S (hB_closed u.1 u.2 w (D.mem_outNeighbors.mp hw) hwS)
      have heq_inter : DB.outDegree u = (D.outNeighbors u.1 ∩ B).card := by
        simp only [Digraph.outDegree]
        refine Finset.card_bij (fun z _ => z.1)
          (fun z hz => Finset.mem_inter.mpr ⟨D.mem_outNeighbors.mpr (DB.mem_outNeighbors.mp hz), z.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun z hz => ⟨⟨z, (Finset.mem_inter.mp hz).2⟩,
            DB.mem_outNeighbors.mpr (D.mem_outNeighbors.mp (Finset.mem_inter.mp hz).1), rfl⟩)
      have hle_sum : (D.outNeighbors u.1).card ≤ (D.outNeighbors u.1 ∩ B).card + S.card := by
        have h1 : D.outNeighbors u.1 ⊆ (D.outNeighbors u.1 ∩ B) ∪ S := by
          intro w hw
          rcases Finset.mem_union.mp (hsub_BS hw) with hwB | hwS
          · exact Finset.mem_union_left S (Finset.mem_inter.mpr ⟨hw, hwB⟩)
          · exact Finset.mem_union_right _ hwS
        exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      have h5 : (D.outNeighbors u.1).card = 5 := hreg u.1
      omega
    have hB_cyc2 : DB.HasDisjointCycles 2 :=
      HasDisjointCycles.of_validOutDegreeThreshold DB validOutDegreeThreshold_two_three hDB_deg
    obtain ⟨cb, hcb, hcb_in⟩ := hin_cycle b
    have hcb_notB : ∀ z ∈ cb, z ∉ B := by
      intro z hz hzB
      exact hb_notB (hB_closed z hzB b (D.mem_inNeighbors.mp (hcb_in z hz)) hbS)
    obtain ⟨cb', hcb', _⟩ := hcb.induce_of_forall (P := (· ∉ B)) hcb_notB
    have hnotB_cyc1 : (D.induce (· ∉ B)).HasDisjointCycles 1 :=
      Digraph.hasDisjointCycles_one_iff.mpr ⟨cb', hcb'⟩
    exact hno (Digraph.HasDisjointCycles.add_of_disjoint (fun _ h1 h2 => h2 h1) hB_cyc2 hnotB_cyc1)
  have hno3 : ∀ x₁ x₂ x₃ : Fin n, D.Adj x₁ x₂ → D.Adj x₂ x₃ → D.Adj x₃ x₁ → False := by
    intro x₁ x₂ x₃ h12 h23 h31
    have hne12 : x₁ ≠ x₂ := fun h => D.loopless x₁ (h ▸ h12)
    have hne23 : x₂ ≠ x₃ := fun h => D.loopless x₂ (h ▸ h23)
    have hne13 : x₁ ≠ x₃ := fun h => hno2 x₁ x₂ h12 (h ▸ h23)
    have htri : D.IsCycle [x₁, x₂, x₃] := by
      simp [Digraph.IsCycle, Digraph.IsWalk, hne12, hne23, hne13, h12, h23, h31]
    let X : Finset (Fin n) := {x₁, x₂, x₃}
    have hX_card : X.card = 3 := by simp [X, hne12, hne23, hne13]
    have hex_outX : ∃ w : Fin n, w ∉ X := by
      have : X.card < (Finset.univ : Finset (Fin n)).card := by simp [hX_card]; omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card this
      exact ⟨w, hw⟩
    obtain ⟨w₀, hw₀⟩ := hex_outX
    have : Nonempty {w : Fin n // w ∉ X} := ⟨⟨w₀, hw₀⟩⟩
    let H := D.induce (· ∉ X)
    have hH_ge2 : ∀ u : {w : Fin n // w ∉ X}, 2 ≤ H.outDegree u := by
      intro u
      have hge := D.outDegree_induce_compl_ge X u
      rw [hreg u.1, hX_card] at hge; omega
    let Bad : Finset {w : Fin n // w ∉ X} := Finset.univ.filter (fun u => H.outDegree u < 3)
    by_cases hBad_le2 : Bad.card ≤ 2
    · have hH_cyc2 : H.HasDisjointCycles 2 := hasDisjointCycles_two_of_two_defects H hH_ge2 hBad_le2
      have hP : ∀ z ∈ ([x₁, x₂, x₃] : List (Fin n)), ¬ (z ∉ X) := by
        intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> simp [X]
      exact hno (Digraph.HasDisjointCycles.cons_of_disjoint htri hP hH_cyc2)
    · have hBad_ge3 : 3 ≤ Bad.card := by omega
      obtain ⟨Y_sub, hY_sub, hY_sub_card⟩ := Finset.exists_subset_card_eq hBad_ge3
      let Y : Finset (Fin n) := Y_sub.map ⟨Subtype.val, Subtype.val_injective⟩
      have hY_card : Y.card = 3 := by rw [Finset.card_map, hY_sub_card]
      have hXY : Disjoint X Y := by
        rw [Finset.disjoint_right]
        intro y hy
        simp only [Y, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists] at hy
        obtain ⟨_, hu_notX, _, rfl⟩ := hy
        exact hu_notX
      have hY_dom_X : ∀ y ∈ Y, ∀ x ∈ X, D.Adj y x := by
        intro y hy
        simp only [Y, Finset.mem_map, Function.Embedding.coeFn_mk] at hy
        obtain ⟨u, huY, rfl⟩ := hy
        have huBad : u ∈ Bad := hY_sub huY
        have hlt3 : H.outDegree u < 3 := (Finset.mem_filter.mp huBad).2
        have hH_eq : H.outDegree u = (D.outNeighbors u.1 \ X).card := by
          simp only [Digraph.outDegree]
          refine Finset.card_bij (fun z _ => z.1)
            (fun z hz => Finset.mem_sdiff.mpr ⟨D.mem_outNeighbors.mpr (H.mem_outNeighbors.mp hz), z.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun z hz => ⟨⟨z, (Finset.mem_sdiff.mp hz).2⟩,
              H.mem_outNeighbors.mpr (D.mem_outNeighbors.mp (Finset.mem_sdiff.mp hz).1), rfl⟩)
        have hsum_part := Finset.card_inter_add_card_sdiff (D.outNeighbors u.1) X
        have h5 : (D.outNeighbors u.1).card = 5 := hreg u.1
        have h3_le : 3 ≤ (D.outNeighbors u.1 ∩ X).card := by omega
        have heq_X : D.outNeighbors u.1 ∩ X = X :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        intro x hx
        have hx_mem : x ∈ D.outNeighbors u.1 ∩ X := by rwa [heq_X]
        exact D.mem_outNeighbors.mp (Finset.mem_inter.mp hx_mem).1
      obtain ⟨ps, hps_len, hps_clean, hps_pw⟩ :=
        exists_disjoint_cleanPaths_of_connectivity D hXY hX_card hY_card hconn3 3 (le_refl 3)
      refine hno ⟨ps, hps_len, ?_, hps_pw⟩
      intro p hp
      obtain ⟨u, v, t, rfl, huX, hvY, hnd, hw, _, _⟩ := hps_clean p hp
      exact ⟨hnd, hw.append ⟨hY_dom_X v hvY u huX, rfl⟩⟩
  have hout_acyc : ∀ v : Fin n, (D.induce (· ∈ D.outNeighbors v)).IsAcyclic := by
    intro v c_plus_sub hc_plus_sub
    let c_plus := c_plus_sub.map Subtype.val
    have hc_plus : D.IsCycle c_plus :=
      hc_plus_sub.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h)
    have hsub_plus : ∀ z ∈ c_plus, D.Adj v z := by
      intro z hz; rw [List.mem_map] at hz; obtain ⟨u, _, rfl⟩ := hz
      exact D.mem_outNeighbors.mp u.2
    obtain ⟨c_minus, hc_minus, hsub_minus, hmin_cm, _, hin_uniq_cm⟩ :=
      exists_shortest_cycle_of_cycle_in_finset (hin_cycle v)
    let C_minus : Finset (Fin n) := c_minus.toFinset
    have hmem_Cm : ∀ z, z ∈ C_minus ↔ z ∈ c_minus := fun _ => List.mem_toFinset
    have hCm_in : ∀ z ∈ C_minus, D.Adj z v :=
      fun z hz => D.mem_inNeighbors.mp (hsub_minus z ((hmem_Cm z).mp hz))
    let M : Finset (Fin n) := Finset.univ.filter (fun u =>
      u ∉ C_minus ∧ ∃ z ∈ C_minus, D.Adj u z)
    have hM_nonempty : ∃ u : Fin n, u ∈ M := by
      cases hc_m_eq : c_minus with
      | nil => exact False.elim (hc_minus.ne_nil hc_m_eq)
      | cons a tail =>
        cases ht_eq : tail with
        | nil =>
          have hc' : D.IsCycle [a] := by simpa [hc_m_eq, ht_eq] using hc_minus
          exact False.elim (D.loopless a hc'.2.1)
        | cons b rest =>
          have hc' : D.IsCycle (a :: b :: rest) := by simpa [hc_m_eq, ht_eq] using hc_minus
          have hab : D.Adj a b := hc'.2.1
          have ha : a ∈ c_minus := by simp [hc_m_eq]
          have hb : b ∈ c_minus := by simp [hc_m_eq, ht_eq]
          obtain ⟨w, hwa, hwb⟩ := hcommon a b hab
          have hw_not : w ∉ C_minus := by
            intro hw
            have hwa_eq : w = a := hin_uniq_cm b hb w ((hmem_Cm w).mp hw) hwb a ha hab
            exact D.loopless a (hwa_eq ▸ hwa)
          exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_not, a, (hmem_Cm a).mpr ha, hwa⟩⟩
    obtain ⟨m₀, hm₀⟩ := hM_nonempty
    have : Nonempty {u : Fin n // u ∈ M} := ⟨⟨m₀, hm₀⟩⟩
    have hM_disj_plus : ∀ u ∈ M, u ∉ c_plus := by
      intro u hu hup
      obtain ⟨_, z, hzCm, huz⟩ := (Finset.mem_filter.mp hu).2
      exact hno3 v u z (hsub_plus u hup) huz (hCm_in z hzCm)
    have hCm_disj_plus : ∀ u ∈ c_minus, u ∉ c_plus := by
      intro u hu hup
      exact hno2 u v (hCm_in u ((hmem_Cm u).mpr hu)) (hsub_plus u hup)
    have hM_acyc : (D.induce (· ∈ M)).IsAcyclic := by
      intro cM_sub hcM_sub
      let cM := cM_sub.map Subtype.val
      have hcM : D.IsCycle cM :=
        hcM_sub.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h)
      have hM_mem : ∀ z ∈ cM, z ∈ M := by
        intro z hz; rw [List.mem_map] at hz; obtain ⟨u, _, rfl⟩ := hz; exact u.2
      refine hno ⟨[c_minus, c_plus, cM], rfl, ?_, ?_⟩
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> assumption
      · rw [List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
        · intro c' hc'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl
          · exact fun z h1 h2 => hCm_disj_plus z h1 h2
          · exact fun z h1 h2 => (Finset.mem_filter.mp (hM_mem z h2)).2.1 ((hmem_Cm z).mpr h1)
        · intro c' hc'
          simp only [List.mem_singleton] at hc'
          subst hc'
          exact fun z h1 h2 => hM_disj_plus z (hM_mem z h2) h1
    obtain ⟨x_src, hx_src0⟩ := (D.induce (· ∈ M)).exists_source_of_isAcyclic hM_acyc
    have hx_no_inM : ∀ w ∈ M, ¬ D.Adj w x_src.1 := by
      intro w hw hwx
      have hpos : 0 < (D.induce (· ∈ M)).inDegree x_src :=
        Finset.card_pos.mpr ⟨⟨w, hw⟩, (D.induce (· ∈ M)).mem_inNeighbors.mpr hwx⟩
      omega
    obtain ⟨_, y₀, hy₀Cm, hxy₀⟩ := (Finset.mem_filter.mp x_src.2).2
    let S_dom : Finset (Fin n) := C_minus.filter (fun z => D.Adj z x_src.1)
    have hSdom_nonempty : ∃ z : Fin n, z ∈ S_dom := by
      obtain ⟨w, hwx, hwy₀⟩ := hcommon x_src.1 y₀ hxy₀
      have hwCm : w ∈ C_minus := by
        by_contra hnot
        exact hx_no_inM w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hnot, y₀, hy₀Cm, hwy₀⟩) hwx
      exact ⟨w, Finset.mem_filter.mpr ⟨hwCm, hwx⟩⟩
    obtain ⟨s₀, hs₀⟩ := hSdom_nonempty
    have : Nonempty {z : Fin n // z ∈ S_dom} := ⟨⟨s₀, hs₀⟩⟩
    let D_dom := D.induce (· ∈ S_dom)
    have hDdom_in : ∀ z : {u : Fin n // u ∈ S_dom}, 0 < D_dom.inDegree z := by
      intro z
      obtain ⟨hzCm, hzx⟩ := Finset.mem_filter.mp z.2
      obtain ⟨w, hwz, hwx⟩ := hcommon z.1 x_src.1 hzx
      have hwCm : w ∈ C_minus := by
        by_contra hnot
        exact hx_no_inM w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hnot, z.1, hzCm, hwz⟩) hwx
      exact Finset.card_pos.mpr ⟨⟨w, Finset.mem_filter.mpr ⟨hwCm, hwx⟩⟩,
        D_dom.mem_inNeighbors.mpr hwz⟩
    obtain ⟨cdom_sub, hcdom_sub⟩ := D_dom.exists_isCycle_of_inDegree_pos hDdom_in
    let cdom := cdom_sub.map Subtype.val
    have hcdom : D.IsCycle cdom :=
      hcdom_sub.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h)
    have hcdom_subS : ∀ z ∈ cdom, z ∈ S_dom := by
      intro z hz; rw [List.mem_map] at hz; obtain ⟨u, _, rfl⟩ := hz; exact u.2
    have hcdom_inV : ∀ z ∈ cdom, z ∈ D.inNeighbors v :=
      fun z hz => hsub_minus z ((hmem_Cm z).mp (Finset.mem_filter.mp (hcdom_subS z hz)).1)
    have hlen_ge : c_minus.length ≤ cdom.length := hmin_cm cdom hcdom hcdom_inV
    have hlen_le : cdom.length ≤ S_dom.card := hcdom.length_le_card_of_subset S_dom hcdom_subS
    have hCm_card : C_minus.card = c_minus.length := List.toFinset_card_of_nodup hc_minus.nodup
    have hSdom_eq : S_dom = C_minus :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hy₀_dom : y₀ ∈ S_dom := by rwa [hSdom_eq]
    exact hno2 x_src.1 y₀ hxy₀ (Finset.mem_filter.mp hy₀_dom).2
  let IsShortestInCycle : Fin n → List (Fin n) → Prop := fun v c =>
    D.IsCycle c ∧ (∀ z ∈ c, z ∈ D.inNeighbors v) ∧
    (∀ c' : List (Fin n), D.IsCycle c' → (∀ z ∈ c', z ∈ D.inNeighbors v) → c.length ≤ c'.length)
  let D' : Digraph (Fin n) :=
    { Adj := fun u v => ∃ c, IsShortestInCycle v c ∧ u ∈ c
      loopless := fun v ⟨c, hc, hvc⟩ => D.loopless v (D.mem_inNeighbors.mp (hc.2.1 v hvc)) }
  have hD'_sub : ∀ u v : Fin n, D'.Adj u v → D.Adj u v :=
    fun u v ⟨c, hc, huc⟩ => D.mem_inNeighbors.mp (hc.2.1 u huc)
  have hD'_succ : ∀ u v : Fin n, D'.Adj u v → ∃ w : Fin n, D.Adj u w ∧ D'.Adj w v := by
    intro u v ⟨c, ⟨hc, hsub, hmin_c⟩, huc⟩
    obtain ⟨tail, hrot_cyc, hrot_mem⟩ := hc.rotate_to_head huc
    have hrot_len : (u :: tail).length = c.length := by
      have htf : (u :: tail).toFinset = c.toFinset := by
        ext z; simp only [List.mem_toFinset]; exact hrot_mem z
      rw [← List.toFinset_card_of_nodup hrot_cyc.nodup, htf, List.toFinset_card_of_nodup hc.nodup]
    cases tail with
    | nil => exact False.elim (D.loopless u hrot_cyc.2.1)
    | cons w rest =>
      refine ⟨w, hrot_cyc.2.1, u :: w :: rest, ⟨hrot_cyc, ?_, ?_⟩,
        List.mem_cons_of_mem u (List.mem_cons_self ..)⟩
      · intro z hz; exact hsub z ((hrot_mem z).mp hz)
      · intro c' hc' hsub'; rw [hrot_len]; exact hmin_c c' hc' hsub'
  have hD'_in_ge4 : ∀ v : Fin n, 4 ≤ D'.inDegree v := by
    intro v
    obtain ⟨c, hc, hsub, hmin_c, _, _⟩ := exists_shortest_cycle_of_cycle_in_finset (hin_cycle v)
    have h4 : 4 ≤ c.length := four_le_length_of_no_digon_no_tri hno2 hno3 hc
    have hsub_D' : ∀ z ∈ c, z ∈ D'.inNeighbors v :=
      fun z hz => D'.mem_inNeighbors.mpr ⟨c, ⟨hc, hsub, hmin_c⟩, hz⟩
    exact h4.trans (hc.length_le_card_of_subset (D'.inNeighbors v) hsub_D')
  have hD'_out_le4 : ∀ u : Fin n, D'.outDegree u ≤ 4 := by
    intro u
    by_contra hgt
    have hsubN : D'.outNeighbors u ⊆ D.outNeighbors u :=
      fun v hv => D.mem_outNeighbors.mpr (hD'_sub u v (D'.mem_outNeighbors.mp hv))
    have h5 : (D.outNeighbors u).card = 5 := hreg u
    have heqN : D'.outNeighbors u = D.outNeighbors u :=
      Finset.eq_of_subset_of_card_le hsubN (by rw [Digraph.outDegree] at hgt; omega)
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [h5]; norm_num)
    have : Nonempty {z : Fin n // z ∈ D.outNeighbors u} := ⟨⟨v₀, hv₀⟩⟩
    let Dout := D.induce (· ∈ D.outNeighbors u)
    have hDout_in : ∀ z : {x : Fin n // x ∈ D.outNeighbors u}, 0 < Dout.inDegree z := by
      intro z
      have hzD' : D'.Adj u z.1 := D'.mem_outNeighbors.mp (by rw [heqN]; exact z.2)
      obtain ⟨w, huw, hwz⟩ := hD'_succ u z.1 hzD'
      exact Finset.card_pos.mpr ⟨⟨w, D.mem_outNeighbors.mpr huw⟩,
        Dout.mem_inNeighbors.mpr (hD'_sub w z.1 hwz)⟩
    obtain ⟨c_out, hc_out⟩ := Dout.exists_isCycle_of_inDegree_pos hDout_in
    exact hout_acyc u c_out hc_out
  have hD'_in_eq4 : ∀ v : Fin n, D'.inDegree v = 4 := by
    have hle_sum : ∑ v : Fin n, D'.inDegree v ≤ (Finset.univ : Finset (Fin n)).card * 4 := by
      rw [D'.sum_inDegree_eq_sum_outDegree]
      calc
        ∑ u ∈ (Finset.univ : Finset (Fin n)), D'.outDegree u
            ≤ ∑ _u ∈ (Finset.univ : Finset (Fin n)), 4 :=
          Finset.sum_le_sum (fun u _ => hD'_out_le4 u)
        _ = (Finset.univ : Finset (Fin n)).card * 4 := by simp
    have hge_sum : (Finset.univ : Finset (Fin n)).card * 4 ≤ ∑ v : Fin n, D'.inDegree v := by
      calc
        (Finset.univ : Finset (Fin n)).card * 4
            = ∑ _v ∈ (Finset.univ : Finset (Fin n)), 4 := by simp
        _ ≤ ∑ v ∈ (Finset.univ : Finset (Fin n)), D'.inDegree v :=
          Finset.sum_le_sum (fun v _ => hD'_in_ge4 v)
    have hsum_eq : ∑ _v ∈ (Finset.univ : Finset (Fin n)), 4 =
        ∑ v ∈ (Finset.univ : Finset (Fin n)), D'.inDegree v := by
      simp only [Finset.sum_const, smul_eq_mul]; omega
    exact fun v =>
      ((Finset.sum_eq_sum_iff_of_le (fun x _ => hD'_in_ge4 x)).mp hsum_eq v (Finset.mem_univ v)).symm
  have hD'_out_eq4 : ∀ u : Fin n, D'.outDegree u = 4 := by
    have hsum_eq : ∑ u ∈ (Finset.univ : Finset (Fin n)), D'.outDegree u =
        ∑ _u ∈ (Finset.univ : Finset (Fin n)), 4 := by
      rw [← D'.sum_inDegree_eq_sum_outDegree]
      simp [hD'_in_eq4]
    exact fun u =>
      (Finset.sum_eq_sum_iff_of_le (fun x _ => hD'_out_le4 x)).mp hsum_eq u (Finset.mem_univ u)
  have hD'_in_fourCycle : ∀ v : Fin n, ∃ a b c d : Fin n,
      D.IsCycle [a, b, c, d] ∧ D'.inNeighbors v = {a, b, c, d} := by
    intro v
    obtain ⟨c₀, hc₀, hsub₀, hmin₀, _, _⟩ := exists_shortest_cycle_of_cycle_in_finset (hin_cycle v)
    have hsub_tf : c₀.toFinset ⊆ D'.inNeighbors v := by
      intro z hz
      exact D'.mem_inNeighbors.mpr ⟨c₀, ⟨hc₀, hsub₀, hmin₀⟩, List.mem_toFinset.mp hz⟩
    have h4_le : 4 ≤ c₀.length := four_le_length_of_no_digon_no_tri hno2 hno3 hc₀
    have htf_card : c₀.toFinset.card = c₀.length := List.toFinset_card_of_nodup hc₀.nodup
    have hcard4 : (D'.inNeighbors v).card = 4 := hD'_in_eq4 v
    have hlen4 : c₀.length = 4 := by
      have := Finset.card_le_card hsub_tf; omega
    have htf_eq : c₀.toFinset = D'.inNeighbors v :=
      Finset.eq_of_subset_of_card_le hsub_tf (by omega)
    rcases c₀ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> try (simp at hlen4)
    refine ⟨a, b, c, d, hc₀, ?_⟩
    rw [← htf_eq]; ext z; simp
  have hD'_adj_iff : ∀ u v : Fin n,
      D'.Adj u v ↔ (D.Adj u v ∧ ∃ w : Fin n, D.Adj u w ∧ D'.Adj w v) := by
    intro u v
    constructor
    · intro huv
      exact ⟨hD'_sub u v huv, hD'_succ u v huv⟩
    · rintro ⟨huv, w₀, huw₀, hw₀v⟩
      by_contra hnotD'
      have hsubN : insert v (D'.outNeighbors u) ⊆ D.outNeighbors u := by
        refine Finset.insert_subset_iff.mpr ⟨D.mem_outNeighbors.mpr huv, ?_⟩
        exact fun z hz => D.mem_outNeighbors.mpr (hD'_sub u z (D'.mem_outNeighbors.mp hz))
      have hv_not : v ∉ D'.outNeighbors u := fun h => hnotD' (D'.mem_outNeighbors.mp h)
      have hcard_ins : (insert v (D'.outNeighbors u)).card = 5 := by
        rw [Finset.card_insert_of_notMem hv_not, ← Digraph.outDegree, hD'_out_eq4 u]
      have heqN : insert v (D'.outNeighbors u) = D.outNeighbors u :=
        Finset.eq_of_subset_of_card_le hsubN (by rw [← Digraph.outDegree, hreg u, hcard_ins])
      have : Nonempty {z : Fin n // z ∈ D.outNeighbors u} := ⟨⟨v, D.mem_outNeighbors.mpr huv⟩⟩
      let Dout := D.induce (· ∈ D.outNeighbors u)
      have hDout_in : ∀ z : {x : Fin n // x ∈ D.outNeighbors u}, 0 < Dout.inDegree z := by
        intro z
        have hz_ins : z.1 ∈ insert v (D'.outNeighbors u) := by rw [heqN]; exact z.2
        rcases Finset.mem_insert.mp hz_ins with hzv | hzD'
        · subst hzv
          exact Finset.card_pos.mpr ⟨⟨w₀, D.mem_outNeighbors.mpr huw₀⟩,
            Dout.mem_inNeighbors.mpr (hD'_sub w₀ z.1 hw₀v)⟩
        · obtain ⟨w, huw, hwz⟩ := hD'_succ u z.1 (D'.mem_outNeighbors.mp hzD')
          exact Finset.card_pos.mpr ⟨⟨w, D.mem_outNeighbors.mpr huw⟩,
            Dout.mem_inNeighbors.mpr (hD'_sub w z.1 hwz)⟩
      obtain ⟨c_out, hc_out⟩ := Dout.exists_isCycle_of_inDegree_pos hDout_in
      exact hout_acyc u c_out hc_out
  -- Unique `D`-in-neighbor inside any `D'.inNeighbors w`
  have hD'_in_uniq_D : ∀ w v u₁ u₂ : Fin n,
      v ∈ D'.inNeighbors w → u₁ ∈ D'.inNeighbors w → u₂ ∈ D'.inNeighbors w →
      D.Adj u₁ v → D.Adj u₂ v → u₁ = u₂ := by
    intro w v u₁ u₂ hv hu₁ hu₂ h1 h2
    obtain ⟨p, q, r, s, hpqrs, hNw⟩ := hD'_in_fourCycle w
    rw [hNw] at hv hu₁ hu₂
    exact unique_in_of_four_cycle hno2 hno3 hpqrs hv hu₁ hu₂ h1 h2
  -- Claim 6: `D'` contains no `4`-cycle
  have hD'_no_fourCycle : ∀ a b c d : Fin n, ¬ D'.IsCycle [a, b, c, d] := by
    intro a b c d hcD'
    have hcD : D.IsCycle [a, b, c, d] := by
      simpa using hcD'.map_injective id Function.injective_id (fun u v h => hD'_sub u v h)
    let S4 : Finset (Fin n) := {a, b, c, d}
    have hS4_tf : ([a, b, c, d] : List (Fin n)).toFinset = S4 := by ext z; simp [S4]
    have hS4_card : S4.card = 4 := by
      rw [← hS4_tf, List.toFinset_card_of_nodup hcD.nodup]; rfl
    have hout_inter_le3 : ∀ u : Fin n, u ∉ S4 → (D.outNeighbors u ∩ S4).card ≤ 3 := by
      intro u _
      by_contra hgt
      have heq_S4 : D.outNeighbors u ∩ S4 = S4 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hall_out : ∀ z ∈ ([a, b, c, d] : List (Fin n)), z ∈ D.outNeighbors u := by
        intro z hz
        have hzS4 : z ∈ S4 := by rw [← hS4_tf]; exact List.mem_toFinset.mpr hz
        rw [← heq_S4] at hzS4
        exact (Finset.mem_inter.mp hzS4).1
      obtain ⟨c_sub, hc_sub, _⟩ := hcD.induce_of_forall (P := (· ∈ D.outNeighbors u)) hall_out
      exact hout_acyc u c_sub hc_sub
    have hex_outS4 : ∃ w : Fin n, w ∉ S4 := by
      have : S4.card < (Finset.univ : Finset (Fin n)).card := by simp [hS4_card]; omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card this
      exact ⟨w, hw⟩
    obtain ⟨w₀, hw₀⟩ := hex_outS4
    have : Nonempty {w : Fin n // w ∉ S4} := ⟨⟨w₀, hw₀⟩⟩
    let H4 := D.induce (· ∉ S4)
    have hH4_deg_eq : ∀ u : {w : Fin n // w ∉ S4},
        H4.outDegree u = (D.outNeighbors u.1 \ S4).card := by
      intro u
      simp only [Digraph.outDegree]
      refine Finset.card_bij (fun z _ => z.1)
        (fun z hz => Finset.mem_sdiff.mpr ⟨D.mem_outNeighbors.mpr (H4.mem_outNeighbors.mp hz), z.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, (Finset.mem_sdiff.mp hz).2⟩,
          H4.mem_outNeighbors.mpr (D.mem_outNeighbors.mp (Finset.mem_sdiff.mp hz).1), rfl⟩)
    have hH4_ge2 : ∀ u : {w : Fin n // w ∉ S4}, 2 ≤ H4.outDegree u := by
      intro u
      have hpart := Finset.card_inter_add_card_sdiff (D.outNeighbors u.1) S4
      have h5 : (D.outNeighbors u.1).card = 5 := hreg u.1
      have hle3 := hout_inter_le3 u.1 u.2
      rw [hH4_deg_eq u]; omega
    let Bad4 : Finset {w : Fin n // w ∉ S4} := Finset.univ.filter (fun u => H4.outDegree u < 3)
    by_cases hBad4_le2 : Bad4.card ≤ 2
    · have hcyc2 := hasDisjointCycles_two_of_two_defects H4 hH4_ge2 hBad4_le2
      have hP : ∀ z ∈ ([a, b, c, d] : List (Fin n)), ¬ (z ∉ S4) := by
        intro z hz; rw [← List.mem_toFinset, hS4_tf] at hz; exact fun h => h hz
      exact hno (Digraph.HasDisjointCycles.cons_of_disjoint hcD hP hcyc2)
    · have hBad4_ge3 : 3 ≤ Bad4.card := by omega
      obtain ⟨T3, hT3_sub, hT3_card⟩ := Finset.exists_subset_card_eq hBad4_ge3
      obtain ⟨ux, uy, uz, hxy_u, hxz_u, hyz_u, hT3_eq⟩ := Finset.card_eq_three.mp hT3_card
      let x := ux.1; let y := uy.1; let z := uz.1
      have hxy : x ≠ y := fun h => hxy_u (Subtype.ext h)
      have hxz : x ≠ z := fun h => hxz_u (Subtype.ext h)
      have hyz : y ≠ z := fun h => hyz_u (Subtype.ext h)
      have hit3 : ∀ u ∈ ({ux, uy, uz} : Finset {w : Fin n // w ∉ S4}),
          (D.outNeighbors u.1 ∩ S4).card = 3 := by
        intro u hu
        have huBad : u ∈ Bad4 := hT3_sub (by rwa [hT3_eq])
        have hlt3 : H4.outDegree u < 3 := (Finset.mem_filter.mp huBad).2
        rw [hH4_deg_eq u] at hlt3
        have hpart := Finset.card_inter_add_card_sdiff (D.outNeighbors u.1) S4
        have h5 : (D.outNeighbors u.1).card = 5 := hreg u.1
        have hle3 := hout_inter_le3 u.1 u.2
        omega
      have hx3 : (D.outNeighbors x ∩ S4).card = 3 := hit3 ux (by simp)
      have hy3 : (D.outNeighbors y ∩ S4).card = 3 := hit3 uy (by simp)
      have hz3 : (D.outNeighbors z ∩ S4).card = 3 := hit3 uz (by simp)
      -- No arc from `S4` to `{x, y, z}`
      have no_head_to_3 : ∀ p q r s u : Fin n,
          D.IsCycle [p, q, r, s] →
          (D.outNeighbors u ∩ {p, q, r, s}).card = 3 → ¬ D.Adj p u := by
        intro p q r s u hpq hu3 hpu
        have hnot_up : p ∉ D.outNeighbors u := fun h => hno2 p u hpu (D.mem_outNeighbors.mp h)
        have hsub3 : D.outNeighbors u ∩ {p, q, r, s} ⊆ {q, r, s} := by
          intro v hv
          obtain ⟨hvu, hv4⟩ := Finset.mem_inter.mp hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv4 ⊢
          rcases hv4 with rfl | hrest
          · exact absurd hvu hnot_up
          · exact hrest
        have hcard_qrs : ({q, r, s} : Finset (Fin n)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        have heq3 : D.outNeighbors u ∩ {p, q, r, s} = {q, r, s} :=
          Finset.eq_of_subset_of_card_le hsub3 (by omega)
        have hs_in : s ∈ D.outNeighbors u ∩ {p, q, r, s} := by rw [heq3]; simp
        exact hno3 p u s hpu (D.mem_outNeighbors.mp (Finset.mem_inter.mp hs_in).1)
          (isCycle4_fourth hpq)
      have hno_S4_to : ∀ v ∈ S4, ∀ u : Fin n, (D.outNeighbors u ∩ S4).card = 3 → ¬ D.Adj v u := by
        intro v hv u hu3
        have hc1 := hcD.rotate_one
        have hc2 := hc1.rotate_one
        have hc3 := hc2.rotate_one
        have hs1 : ({b, c, d, a} : Finset (Fin n)) = S4 := finset4_rot1 a b c d
        have hs2 : ({c, d, a, b} : Finset (Fin n)) = S4 := finset4_rot2 a b c d
        have hs3 : ({d, a, b, c} : Finset (Fin n)) = S4 := finset4_rot3 a b c d
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with hva | hvb | hvc | hvd
        · rw [hva]; exact no_head_to_3 a b c d u hcD hu3
        · rw [hvb]; exact no_head_to_3 b c d a u hc1 (by rwa [hs1])
        · rw [hvc]; exact no_head_to_3 c d a b u hc2 (by rwa [hs2])
        · rw [hvd]; exact no_head_to_3 d a b c u hc3 (by rwa [hs3])
      -- Pigeonhole: at least one vertex `v₀ ∈ S4` is hit by all three of `x, y, z`
      let Miss := ((S4 \ D.outNeighbors x) ∪ (S4 \ D.outNeighbors y)) ∪ (S4 \ D.outNeighbors z)
      have hmiss_one : ∀ u : Fin n, (D.outNeighbors u ∩ S4).card = 3 →
          (S4 \ D.outNeighbors u).card = 1 := by
        intro u hu3
        have hp := Finset.card_inter_add_card_sdiff S4 (D.outNeighbors u)
        rw [Finset.inter_comm] at hp
        omega
      have hMiss_card : Miss.card ≤ 3 := by
        calc
          Miss.card ≤ ((S4 \ D.outNeighbors x) ∪ (S4 \ D.outNeighbors y)).card +
              (S4 \ D.outNeighbors z).card := Finset.card_union_le _ _
          _ ≤ (S4 \ D.outNeighbors x).card + (S4 \ D.outNeighbors y).card +
              (S4 \ D.outNeighbors z).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ = 3 := by rw [hmiss_one x hx3, hmiss_one y hy3, hmiss_one z hz3]
      obtain ⟨v₀, hv₀S4, hv₀_notMiss⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (by omega : Miss.card < S4.card)
      simp only [Miss, Finset.mem_union, Finset.mem_sdiff, hv₀S4, true_and, not_or,
        Classical.not_not] at hv₀_notMiss
      have hxv₀ : D.Adj x v₀ := D.mem_outNeighbors.mp hv₀_notMiss.1.1
      have hyv₀ : D.Adj y v₀ := D.mem_outNeighbors.mp hv₀_notMiss.1.2
      have hzv₀ : D.Adj z v₀ := D.mem_outNeighbors.mp hv₀_notMiss.2
      -- Rotate `[a, b, c, d]` in `D'` so `v₀` is at the head
      have hrot_v₀ : ∃ b' c' d' : Fin n,
          D'.IsCycle [v₀, b', c', d'] ∧ ({v₀, b', c', d'} : Finset (Fin n)) = S4 := by
        have hc1' := hcD'.rotate_one
        have hc2' := hc1'.rotate_one
        have hc3' := hc2'.rotate_one
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv₀S4
        rcases hv₀S4 with hva | hvb | hvc | hvd
        · refine ⟨b, c, d, ?_, ?_⟩
          · rwa [hva]
          · simp [S4, hva]
        · refine ⟨c, d, a, ?_, ?_⟩
          · rwa [hvb]
          · rw [hvb]; exact finset4_rot1 a b c d
        · refine ⟨d, a, b, ?_, ?_⟩
          · rwa [hvc]
          · rw [hvc]; exact finset4_rot2 a b c d
        · refine ⟨a, b, c, ?_, ?_⟩
          · rwa [hvd]
          · rw [hvd]; exact finset4_rot3 a b c d
      obtain ⟨b', c', d', hcD'_rot, hS4_rot⟩ := hrot_v₀
      -- Not all three of `x, y, z` have `D'`-arcs to `v₀`
      have hnot_all3_D' : ¬ (D'.Adj x v₀ ∧ D'.Adj y v₀ ∧ D'.Adj z v₀) := by
        rintro ⟨hxD', hyD', hzD'⟩
        have hd'v₀ : D'.Adj d' v₀ := isCycle4_fourth hcD'_rot
        have hd'S4 : d' ∈ S4 := by rw [← hS4_rot]; simp
        let F4 : Finset (Fin n) := {d', x, y, z}
        have hF4_sub : F4 ⊆ D'.inNeighbors v₀ := by
          intro w hw; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> exact D'.mem_inNeighbors.mpr ‹_›
        have hF4_card : F4.card = 4 := by
          have hdx : d' ≠ x := fun h => ux.2 (by dsimp [x] at h; rwa [← h])
          have hdy : d' ≠ y := fun h => uy.2 (by dsimp [y] at h; rwa [← h])
          have hdz : d' ≠ z := fun h => uz.2 (by dsimp [z] at h; rwa [← h])
          simp [F4, hdx, hdy, hdz, hxy, hxz, hyz]
        have hF4_eq : F4 = D'.inNeighbors v₀ :=
          Finset.eq_of_subset_of_card_le hF4_sub (by rw [← Digraph.inDegree, hD'_in_eq4 v₀, hF4_card])
        obtain ⟨p₁, p₂, p₃, p₄, hp_cyc, hp_set⟩ := hD'_in_fourCycle v₀
        have hd'_in_p : d' ∈ ([p₁, p₂, p₃, p₄] : List (Fin n)) := by
          have : d' ∈ ({p₁, p₂, p₃, p₄} : Finset (Fin n)) := by
            rw [← hp_set, ← hF4_eq]; simp [F4]
          simpa using this
        obtain ⟨tail, hrot_p, hmem_p⟩ := hp_cyc.rotate_to_head hd'_in_p
        cases tail with
        | nil => exact D.loopless d' hrot_p.2.1
        | cons u_next _ =>
          have hd'u : D.Adj d' u_next := hrot_p.2.1
          have hu_ne : u_next ≠ d' := fun h => D.loopless d' (h ▸ hd'u)
          have hu_F4 : u_next ∈ F4 := by
            rw [hF4_eq, hp_set]
            have := (hmem_p u_next).mp (List.mem_cons_of_mem d' (List.mem_cons_self ..))
            simpa using this
          simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hu_F4
          rcases hu_F4 with rfl | rfl | rfl | rfl
          · exact hu_ne rfl
          · exact hno_S4_to d' hd'S4 x hx3 hd'u
          · exact hno_S4_to d' hd'S4 y hy3 hd'u
          · exact hno_S4_to d' hd'S4 z hz3 hd'u
      -- Symmetric finisher once one of `{x, y, z}` lacks a `D'`-arc to `v₀`
      have finish_c6 : ∀ u₁ u₂ u₃ : Fin n,
          u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
          (D.outNeighbors u₁ ∩ S4).card = 3 →
          (D.outNeighbors u₂ ∩ S4).card = 3 →
          (D.outNeighbors u₃ ∩ S4).card = 3 →
          D.Adj u₁ v₀ → D.Adj u₂ v₀ → D.Adj u₃ v₀ →
          ¬ D'.Adj u₁ v₀ → False := by
        intro u₁ u₂ u₃ h12 h13 h23 hu₁3 hu₂3 hu₃3 hu₁v hu₂v hu₃v hnot_u₁
        have hd'v₀ : D'.Adj d' v₀ := isCycle4_fourth hcD'_rot
        have hv₀b' : D'.Adj v₀ b' := hcD'_rot.2.1
        have hnot_u₁d' : ¬ D.Adj u₁ d' := fun h =>
          hnot_u₁ ((hD'_adj_iff u₁ v₀).mpr ⟨hu₁v, d', h, hd'v₀⟩)
        have hit_b' : ∀ u : Fin n, (D.outNeighbors u ∩ S4).card = 3 → ¬ D.Adj u d' → D.Adj u b' := by
          intro u hu3 hnot_ud'
          have hsub3 : D.outNeighbors u ∩ S4 ⊆ {v₀, b', c'} := by
            intro w hw
            obtain ⟨hwu, hwS⟩ := Finset.mem_inter.mp hw
            rw [← hS4_rot] at hwS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwS ⊢
            rcases hwS with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact absurd (D.mem_outNeighbors.mp hwu) hnot_ud'
          have hle3 : ({v₀, b', c'} : Finset (Fin n)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
          have heq3 : D.outNeighbors u ∩ S4 = {v₀, b', c'} :=
            Finset.eq_of_subset_of_card_le hsub3 (by omega)
          have hb'_in : b' ∈ D.outNeighbors u ∩ S4 := by rw [heq3]; simp
          exact D.mem_outNeighbors.mp (Finset.mem_inter.mp hb'_in).1
        have hu₁b'_D' : D'.Adj u₁ b' :=
          (hD'_adj_iff u₁ b').mpr ⟨hit_b' u₁ hu₁3 hnot_u₁d', v₀, hu₁v, hv₀b'⟩
        have hu₂d' : D.Adj u₂ d' := by
          by_contra hnot2
          have hu₂b'_D' : D'.Adj u₂ b' :=
            (hD'_adj_iff u₂ b').mpr ⟨hit_b' u₂ hu₂3 hnot2, v₀, hu₂v, hv₀b'⟩
          exact h12 (hD'_in_uniq_D b' v₀ u₁ u₂
            (D'.mem_inNeighbors.mpr hv₀b')
            (D'.mem_inNeighbors.mpr hu₁b'_D')
            (D'.mem_inNeighbors.mpr hu₂b'_D') hu₁v hu₂v)
        have hu₃d' : D.Adj u₃ d' := by
          by_contra hnot3
          have hu₃b'_D' : D'.Adj u₃ b' :=
            (hD'_adj_iff u₃ b').mpr ⟨hit_b' u₃ hu₃3 hnot3, v₀, hu₃v, hv₀b'⟩
          exact h13 (hD'_in_uniq_D b' v₀ u₁ u₃
            (D'.mem_inNeighbors.mpr hv₀b')
            (D'.mem_inNeighbors.mpr hu₁b'_D')
            (D'.mem_inNeighbors.mpr hu₃b'_D') hu₁v hu₃v)
        have hu₂v_D' : D'.Adj u₂ v₀ := (hD'_adj_iff u₂ v₀).mpr ⟨hu₂v, d', hu₂d', hd'v₀⟩
        have hu₃v_D' : D'.Adj u₃ v₀ := (hD'_adj_iff u₃ v₀).mpr ⟨hu₃v, d', hu₃d', hd'v₀⟩
        exact h23 (hD'_in_uniq_D v₀ d' u₂ u₃
          (D'.mem_inNeighbors.mpr hd'v₀)
          (D'.mem_inNeighbors.mpr hu₂v_D')
          (D'.mem_inNeighbors.mpr hu₃v_D') hu₂d' hu₃d')
      by_cases hxvD' : D'.Adj x v₀
      · by_cases hyvD' : D'.Adj y v₀
        · have hnot_z : ¬ D'.Adj z v₀ := fun hzD' => hnot_all3_D' ⟨hxvD', hyvD', hzD'⟩
          exact finish_c6 z x y hxz.symm hyz.symm hxy hz3 hx3 hy3 hzv₀ hxv₀ hyv₀ hnot_z
        · exact finish_c6 y x z hxy.symm hyz hxz hy3 hx3 hz3 hyv₀ hxv₀ hzv₀ hyvD'
      · exact finish_c6 x y z hxy hxz hyz hx3 hy3 hz3 hxv₀ hyv₀ hzv₀ hxvD'
  -- Final two-step consecutive-`D'`-arc `4`-cycle contradiction
  have rotate_missing_D' : ∀ a b c d : Fin n, D.IsCycle [a, b, c, d] →
      ∃ x₁ x₂ x₃ x₄ : Fin n,
        D.IsCycle [x₁, x₂, x₃, x₄] ∧
        ({x₁, x₂, x₃, x₄} : Finset (Fin n)) = {a, b, c, d} ∧
        ¬ D'.Adj x₄ x₁ := by
    intro a b c d hc
    have hc1 := hc.rotate_one
    have hc2 := hc1.rotate_one
    have hc3 := hc2.rotate_one
    by_cases hda : D'.Adj d a
    · by_cases hab : D'.Adj a b
      · by_cases hbc : D'.Adj b c
        · have hnot_cd : ¬ D'.Adj c d := fun hcd =>
            hD'_no_fourCycle a b c d ⟨hc.1, hab, hbc, hcd, hda, rfl⟩
          exact ⟨d, a, b, c, hc3, finset4_rot3 a b c d, hnot_cd⟩
        · exact ⟨c, d, a, b, hc2, finset4_rot2 a b c d, hbc⟩
      · exact ⟨b, c, d, a, hc1, finset4_rot1 a b c d, hab⟩
    · exact ⟨a, b, c, d, hc, rfl, hda⟩
  have step_four_cycle : ∀ x₁ x₂ x₃ x₄ : Fin n,
      D.IsCycle [x₁, x₂, x₃, x₄] → ¬ D'.Adj x₄ x₁ →
      ∃ y₁ : Fin n, D.IsCycle [x₁, x₂, x₃, y₁] ∧ D'.Adj x₃ y₁ ∧ D'.Adj y₁ x₁ := by
    intro x₁ x₂ x₃ x₄ hcx hnot41
    have disj_inN : ∀ p₁ p₂ p₃ p₄ : Fin n,
        D.IsCycle [p₁, p₂, p₃, p₄] → ¬ D'.Adj p₄ p₁ →
        ∀ w ∈ ([p₁, p₂, p₃, p₄] : List (Fin n)), w ∉ D'.inNeighbors p₁ := by
      intro p₁ p₂ p₃ p₄ hcp hnot_p w hw hw_in
      have hwp₁ : D'.Adj w p₁ := D'.mem_inNeighbors.mp hw_in
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact D'.loopless w hwp₁
      · exact hno2 p₁ w hcp.2.1 (hD'_sub w p₁ hwp₁)
      · exact hno3 p₁ p₂ w hcp.2.1 hcp.2.2.1 (hD'_sub w p₁ hwp₁)
      · exact hnot_p hwp₁
    obtain ⟨ya, yb, yc, yd, hcy₀, hNx₁⟩ := hD'_in_fourCycle x₁
    obtain ⟨y₁, y₂, y₃, y₄, hcy, hset_y, hnot_y41⟩ := rotate_missing_D' ya yb yc yd hcy₀
    have hy_eq_Nx₁ : ({y₁, y₂, y₃, y₄} : Finset (Fin n)) = D'.inNeighbors x₁ :=
      hset_y.trans hNx₁.symm
    have hy₁x₁ : D'.Adj y₁ x₁ := D'.mem_inNeighbors.mp (by rw [← hy_eq_Nx₁]; simp)
    obtain ⟨za, zb, zc, zd, hcz, hNy₁⟩ := hD'_in_fourCycle y₁
    have hdisj_xy : List.Disjoint [x₁, x₂, x₃, x₄] [y₁, y₂, y₃, y₄] := by
      intro w hwx hwy
      have hw_set : w ∈ ({y₁, y₂, y₃, y₄} : Finset (Fin n)) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hwy
        simp [hwy]
      rw [hy_eq_Nx₁] at hw_set
      exact disj_inN x₁ x₂ x₃ x₄ hcx hnot41 w hwx hw_set
    have hdisj_yz : List.Disjoint [y₁, y₂, y₃, y₄] [za, zb, zc, zd] := by
      intro w hwy hwz
      have hw_set : w ∈ ({za, zb, zc, zd} : Finset (Fin n)) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hwz
        simp [hwz]
      rw [← hNy₁] at hw_set
      exact disj_inN y₁ y₂ y₃ y₄ hcy hnot_y41 w hwy hw_set
    have hhit_xz : ∃ w ∈ ([x₁, x₂, x₃, x₄] : List (Fin n)), w ∈ D'.inNeighbors y₁ := by
      by_contra hmiss
      push Not at hmiss
      have hdisj_xz : List.Disjoint [x₁, x₂, x₃, x₄] [za, zb, zc, zd] := by
        intro w hwx hwz
        have hw_set : w ∈ ({za, zb, zc, zd} : Finset (Fin n)) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hwz
          simp [hwz]
        rw [← hNy₁] at hw_set
        exact hmiss w hwx hw_set
      refine hno ⟨[[x₁, x₂, x₃, x₄], [y₁, y₂, y₃, y₄], [za, zb, zc, zd]], rfl, ?_, ?_⟩
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> assumption
      · rw [List.pairwise_cons, List.pairwise_cons]
        refine ⟨?_, ?_, List.pairwise_singleton _ _⟩
        · intro c' hc'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl
          · exact hdisj_xy
          · exact hdisj_xz
        · intro c' hc'
          simp only [List.mem_singleton] at hc'
          subst hc'
          exact hdisj_yz
    obtain ⟨w, hwx, hw_Ny₁⟩ := hhit_xz
    have hwy₁ : D'.Adj w y₁ := D'.mem_inNeighbors.mp hw_Ny₁
    have hx₃y₁ : D'.Adj x₃ y₁ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwx
      rcases hwx with rfl | rfl | rfl | rfl
      · exact False.elim (hno2 y₁ w (hD'_sub y₁ w hy₁x₁) (hD'_sub w y₁ hwy₁))
      · exact False.elim (hno3 y₁ x₁ w (hD'_sub y₁ x₁ hy₁x₁) hcx.2.1 (hD'_sub w y₁ hwy₁))
      · exact hwy₁
      · exact False.elim (hnot41 ((hD'_adj_iff w x₁).mpr ⟨isCycle4_fourth hcx, y₁, hD'_sub w y₁ hwy₁, hy₁x₁⟩))
    have hy₁_not_x : y₁ ∉ ([x₁, x₂, x₃, x₄] : List (Fin n)) :=
      fun h => hdisj_xy h (by simp)
    have hnd_new : ([x₁, x₂, x₃, y₁] : List (Fin n)).Nodup := by
      have hnd_x := hcx.1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_x hy₁_not_x ⊢
      refine ⟨⟨hnd_x.1.1, hnd_x.1.2.1, Ne.symm hy₁_not_x.1⟩,
        ⟨hnd_x.2.1.1, Ne.symm hy₁_not_x.2.1⟩, Ne.symm hy₁_not_x.2.2.1, not_false, List.nodup_nil⟩
    exact ⟨y₁, ⟨hnd_new, hcx.2.1, hcx.2.2.1, hD'_sub x₃ y₁ hx₃y₁, hD'_sub y₁ x₁ hy₁x₁, rfl⟩,
      hx₃y₁, hy₁x₁⟩
  -- Pass 1: obtain a `4`-cycle in `D` with two consecutive `D'`-arcs
  let v₀ : Fin n := ⟨0, hn_pos⟩
  obtain ⟨a₀, b₀, c₀, d₀, hc₀_init, _⟩ := hD'_in_fourCycle v₀
  obtain ⟨x₁, x₂, x₃, x₄, hcx, _, hnot41⟩ := rotate_missing_D' a₀ b₀ c₀ d₀ hc₀_init
  obtain ⟨y₁, hc_two, hx₃y₁, hy₁x₁⟩ := step_four_cycle x₁ x₂ x₃ x₄ hcx hnot41
  have hc_ab : D.IsCycle [x₃, y₁, x₁, x₂] := hc_two.rotate_one.rotate_one
  -- Pass 2: obtain a `4`-cycle in `D'`, contradicting `hD'_no_fourCycle`
  by_cases h23 : D'.Adj x₂ x₃
  · have hnot_12 : ¬ D'.Adj x₁ x₂ := fun h12 =>
      hD'_no_fourCycle x₃ y₁ x₁ x₂ ⟨hc_ab.1, hx₃y₁, hy₁x₁, h12, h23, rfl⟩
    have hc_rot3 : D.IsCycle [x₂, x₃, y₁, x₁] := hc_ab.rotate_one.rotate_one.rotate_one
    obtain ⟨y', hcy', hy₁y', hy'x₂⟩ := step_four_cycle x₂ x₃ y₁ x₁ hc_rot3 hnot_12
    exact hD'_no_fourCycle x₂ x₃ y₁ y' ⟨hcy'.1, h23, hx₃y₁, hy₁y', hy'x₂, rfl⟩
  · obtain ⟨y', hcy', hx₁y', hy'x₃⟩ := step_four_cycle x₃ y₁ x₁ x₂ hc_ab h23
    exact hD'_no_fourCycle x₃ y₁ x₁ y' ⟨hcy'.1, hx₃y₁, hy₁x₁, hx₁y', hy'x₃, rfl⟩

theorem bermondThomassenNumber_three : bermondThomassenNumber 3 = 5 := by
  apply le_antisymm
  · exact bermondThomassenNumber_le_of_valid validOutDegreeThreshold_three_five
  · exact two_mul_sub_one_le_bermondThomassenNumber (by norm_num) validOutDegreeThreshold_three_five

end TruthMines.Results.BermondThomassenDisjointCycles
