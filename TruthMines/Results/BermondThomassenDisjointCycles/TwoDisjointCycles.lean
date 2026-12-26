module

public import TruthMines.Results.BermondThomassenDisjointCycles.MinCounterexampleOrder


/-!
# Two Vertex-Disjoint Directed Cycles: Thomassen's `f(2) = 3` and the Two-Defect Theorem

Self-contained proofs of the base `2`-cycle packing theorems:

* `validOutDegreeThreshold_two_three` and `bermondThomassenNumber_two`: Carsten Thomassen's theorem
  (*Combinatorica* 3 (1983), 393–396) that every finite simple loopless digraph with minimum
  out-degree at least `3` contains `2` vertex-disjoint directed cycles (`f(2) = 3`), proved via
  arc-reversal duality on a minimum-order `3`-regular oriented counterexample.
* `hasDisjointCycles_two_of_two_defects`: Theorem 3 of Lichiardopol, Pór, and Sereni
  (*SIAM J. Discrete Math.* 23(2) (2009), 979–992), strengthening Thomassen's theorem to allow up to
  two vertices of out-degree `2` while all other vertices have out-degree at least `3`.
-/

@[expose] public section

namespace TruthMines.Results.BermondThomassenDisjointCycles

open scoped BigOperators
open Classical

/-! ### Elementary degree-sum and short-cycle helpers -/

private theorem eq_const_of_forall_ge_of_sum_eq {α : Type*} (S : Finset α) (f : α → ℕ) (c : ℕ)
    (hge : ∀ x ∈ S, c ≤ f x) (hsum : ∑ x ∈ S, f x = S.card * c) :
    ∀ x ∈ S, f x = c := by
  have hsum' : ∑ _x ∈ S, c = ∑ x ∈ S, f x := by
    rw [Finset.sum_const, smul_eq_mul, hsum]
  exact fun x hx => ((Finset.sum_eq_sum_iff_of_le hge).mp hsum' x hx).symm

theorem Digraph.IsCycle.three_le_length_of_no_digon {V : Type*} {D : Digraph V} {c : List V}
    (hno2 : ∀ u v, D.Adj u v → ¬ D.Adj v u) (hc : D.IsCycle c) :
    3 ≤ c.length := by
  cases c with
  | nil => exact False.elim hc
  | cons u t =>
    cases t with
    | nil => exact False.elim (D.loopless u hc.2.1)
    | cons v rest =>
      cases rest with
      | nil =>
        exact False.elim (hno2 u v hc.2.1 hc.2.2.1)
      | cons w _ => simp

theorem Digraph.IsCycle.length_le_card_of_subset {V : Type*} {D : Digraph V} {c : List V}
    (hc : D.IsCycle c) (S : Finset V) (hsub : ∀ x ∈ c, x ∈ S) :
    c.length ≤ S.card := by
  have hnd := hc.nodup
  have htf : c.toFinset ⊆ S := by
    intro x hx; exact hsub x (List.mem_toFinset.mp hx)
  calc
    c.length = c.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ S.card := Finset.card_le_card htf

/-! ### Thomassen's theorem `f(2) = 3` -/

/-- Thomassen (1983): every nonempty finite simple loopless digraph with minimum out-degree at least
`3` contains `2` pairwise vertex-disjoint directed cycles. -/
theorem validOutDegreeThreshold_two_three : ValidOutDegreeThreshold 2 3 := by
  by_contra hnot
  obtain ⟨n, hn_pos, D, hreg, hno, hmin⟩ := exists_minOrder_outRegular_counterexample hnot
  have hn_ge4 : 4 ≤ n := by
    let v₀ : Fin n := ⟨0, hn_pos⟩
    have := D.outDegree_le_card_sub_one v₀
    rw [hreg v₀, Fintype.card_fin] at this
    omega
  have hno2 : ∀ u v : Fin n, D.Adj u v → ¬ D.Adj v u := by
    intro u v huv hvu
    have hne_uv : u ≠ v := fun h => D.loopless u (h ▸ huv)
    let S2 : Finset (Fin n) := {u, v}
    have hS2 : S2.card = 2 := Finset.card_pair hne_uv
    have hex_z : ∃ z : Fin n, z ∉ S2 := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (fun z (_ : z ∈ (Finset.univ : Finset (Fin n))) => hall z)
      rw [Finset.card_univ, Fintype.card_fin, hS2] at this; omega
    obtain ⟨z₀, hz₀⟩ := hex_z
    have : Nonempty {z : Fin n // z ∉ S2} := ⟨⟨z₀, hz₀⟩⟩
    have hd_compl : ∀ w : {z : Fin n // z ∉ S2}, 1 ≤ (D.induce (· ∉ S2)).outDegree w := by
      intro w
      have hge := D.outDegree_induce_compl_ge S2 w
      rw [hreg w.1, hS2] at hge
      exact le_trans (by norm_num : 1 ≤ 3 - 2) hge
    have hrest := HasDisjointCycles.of_validOutDegreeThreshold
      (D.induce (· ∉ S2)) validOutDegreeThreshold_one_one hd_compl
    have hc2 : D.IsCycle [u, v] := ⟨by simp [hne_uv], huv, hvu, rfl⟩
    have hP : ∀ x ∈ ([u, v] : List (Fin n)), ¬ (x ∉ S2) := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [S2]
    exact hno (Digraph.HasDisjointCycles.cons_of_disjoint hc2 hP hrest)
  have hin_cycle : ∀ (G : Digraph (Fin n)),
      (∀ v, G.outDegree v = 3) →
      (∀ u v, G.Adj u v → ¬ G.Adj v u) →
      ¬ G.HasDisjointCycles 2 →
      ∀ v : Fin n, ∃ c : List (Fin n), G.IsCycle c ∧ ∀ x ∈ c, x ∈ G.inNeighbors v := by
    intro G hGreg hGno2 hGno v
    obtain ⟨hGin, hGcom⟩ :=
      inDegree_pos_and_common_inNeighbor hn_pos (by norm_num : 1 ≤ 3) G hGreg hGno hmin
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hGin v)
    have : Nonempty {x : Fin n // x ∈ G.inNeighbors v} := ⟨⟨u₀, hu₀⟩⟩
    let Gin := G.induce (· ∈ G.inNeighbors v)
    have hGin_deg : ∀ z : {x : Fin n // x ∈ G.inNeighbors v}, 0 < Gin.inDegree z := by
      intro z
      have hzv := G.mem_inNeighbors.mp z.2
      obtain ⟨w, hwz, hwv⟩ := hGcom z.1 v hzv (hGno2 z.1 v hzv)
      refine Finset.card_pos.mpr ⟨⟨w, G.mem_inNeighbors.mpr hwv⟩, ?_⟩
      rw [Digraph.mem_inNeighbors]; exact hwz
    obtain ⟨c_sub, hc_sub⟩ := Gin.exists_isCycle_of_inDegree_pos hGin_deg
    refine ⟨c_sub.map Subtype.val,
      hc_sub.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h), ?_⟩
    intro x hx; rw [List.mem_map] at hx; obtain ⟨z, _, rfl⟩ := hx; exact z.2
  have hin_ge3 : ∀ v : Fin n, 3 ≤ D.inDegree v := by
    intro v
    obtain ⟨c, hc, hsub⟩ := hin_cycle D hreg hno2 hno v
    exact (hc.three_le_length_of_no_digon hno2).trans (hc.length_le_card_of_subset _ hsub)
  have hin_eq3 : ∀ v : Fin n, D.inDegree v = 3 := by
    have hsum : ∑ v : Fin n, D.inDegree v = (Finset.univ : Finset (Fin n)).card * 3 := by
      rw [D.sum_inDegree_eq_sum_outDegree]
      simp [hreg]
    exact fun v => eq_const_of_forall_ge_of_sum_eq Finset.univ D.inDegree 3
      (fun x _ => hin_ge3 x) hsum v (Finset.mem_univ v)
  -- Apply `hin_cycle` to `D.reverse`!
  have hrev_reg : ∀ v : Fin n, D.reverse.outDegree v = 3 := by
    intro v; rw [D.outDegree_reverse, hin_eq3 v]
  have hrev_no2 : ∀ u v : Fin n, D.reverse.Adj u v → ¬ D.reverse.Adj v u :=
    fun u v huv hvu => hno2 v u huv hvu
  have hrev_no : ¬ D.reverse.HasDisjointCycles 2 := by
    rw [Digraph.hasDisjointCycles_reverse_iff]; exact hno
  let v₀ : Fin n := ⟨0, hn_pos⟩
  obtain ⟨c₁, hc₁, hsub₁⟩ := hin_cycle D hreg hno2 hno v₀
  obtain ⟨c₂_rev, hc₂_rev, hsub₂_rev⟩ := hin_cycle D.reverse hrev_reg hrev_no2 hrev_no v₀
  let c₂ : List (Fin n) := Digraph.reverseCycle c₂_rev
  have hc₂ : D.IsCycle c₂ := by simpa using hc₂_rev.reverse
  have hsub₂ : ∀ x ∈ c₂, x ∈ D.outNeighbors v₀ := by
    intro x hx
    rw [Digraph.mem_reverseCycle] at hx
    simpa using hsub₂_rev x hx
  obtain ⟨c₁', hc₁', _⟩ := hc₁.induce_of_forall (P := (· ∈ D.inNeighbors v₀)) hsub₁
  obtain ⟨c₂', hc₂', _⟩ := hc₂.induce_of_forall (P := (· ∈ D.outNeighbors v₀)) hsub₂
  have h1 : (D.induce (· ∈ D.inNeighbors v₀)).HasDisjointCycles 1 :=
    Digraph.hasDisjointCycles_one_iff.mpr ⟨c₁', hc₁'⟩
  have h2 : (D.induce (· ∈ D.outNeighbors v₀)).HasDisjointCycles 1 :=
    Digraph.hasDisjointCycles_one_iff.mpr ⟨c₂', hc₂'⟩
  have hdisj : ∀ x : Fin n, x ∈ D.inNeighbors v₀ → x ∈ D.outNeighbors v₀ → False :=
    fun x h1x h2x => hno2 x v₀ (D.mem_inNeighbors.mp h1x) (D.mem_outNeighbors.mp h2x)
  exact hno (Digraph.HasDisjointCycles.add_of_disjoint hdisj h1 h2)

theorem bermondThomassenNumber_two : bermondThomassenNumber 2 = 3 := by
  apply le_antisymm
  · exact bermondThomassenNumber_le_of_valid validOutDegreeThreshold_two_three
  · exact two_mul_sub_one_le_bermondThomassenNumber (by norm_num) validOutDegreeThreshold_two_three

/-! ### Lichiardopol–Pór–Sereni Theorem 3 (at most two vertices of out-degree `2`) -/

private def HasTwoDefectProfile {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  (∀ v : V, 2 ≤ D.outDegree v) ∧
  ((Finset.univ.filter (fun v : V => D.outDegree v < 3)).card ≤ 2)

private theorem exists_pruned_twoDefect {V : Type*} [Fintype V] (D₀ : Digraph V)
    (hp : HasTwoDefectProfile D₀) :
    ∃ D : Digraph V,
      (∀ u v, D.Adj u v → D₀.Adj u v) ∧
      (∀ v, D.outDegree v = 2 ∨ D.outDegree v = 3) ∧
      ((Finset.univ.filter (fun v : V => D.outDegree v = 2)).card ≤ 2) := by
  let target : V → ℕ := fun v => if D₀.outDegree v < 3 then 2 else 3
  have hle : ∀ v : V, target v ≤ D₀.outDegree v := by
    intro v; dsimp [target]
    have := hp.1 v
    split_ifs <;> omega
  have hsub : ∀ v : V, ∃ S : Finset V, S ⊆ D₀.outNeighbors v ∧ S.card = target v :=
    fun v => Finset.exists_subset_card_eq (hle v)
  choose S hS_sub hS_card using hsub
  let D : Digraph V :=
    { Adj := fun u v => v ∈ S u
      loopless := fun v hv => D₀.not_mem_outNeighbors_self v (hS_sub v hv) }
  have hdeg : ∀ v : V, D.outDegree v = target v := by
    intro v
    have heq : D.outNeighbors v = S v := by ext w; simp [D]
    rw [Digraph.outDegree, heq, hS_card v]
  refine ⟨D, fun u v h => D₀.mem_outNeighbors.mp (hS_sub u h), ?_, ?_⟩
  · intro v; rw [hdeg v]; dsimp [target]; split_ifs <;> omega
  · have hfeq : Finset.univ.filter (fun v : V => D.outDegree v = 2) =
        Finset.univ.filter (fun v : V => D₀.outDegree v < 3) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdeg v, target]
      split_ifs with hlt <;> simp [hlt]
    rw [hfeq]; exact hp.2

theorem hasDisjointCycles_two_of_two_defects_fin :
    ∀ (n : ℕ) (_ : 0 < n) (D : Digraph (Fin n)),
      (∀ v, 2 ≤ D.outDegree v) →
      ((Finset.univ.filter (fun v : Fin n => D.outDegree v < 3)).card ≤ 2) →
      D.HasDisjointCycles 2 := by
  by_contra hnot
  push Not at hnot
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ D : Digraph (Fin n),
      HasTwoDefectProfile D ∧ ¬ D.HasDisjointCycles 2 := by
    obtain ⟨n, hn, D, hd2, hdef, hno⟩ := hnot
    exact ⟨n, hn, D, ⟨hd2, hdef⟩, hno⟩
  obtain ⟨n, hn_eq⟩ : ∃ n, n = Nat.find hex := ⟨_, rfl⟩
  have hspec := Nat.find_spec hex
  rw [← hn_eq] at hspec
  obtain ⟨hn_pos, D₀, hp₀, hno₀⟩ := hspec
  have hmin : ∀ m : ℕ, 0 < m → m < n → ∀ D' : Digraph (Fin m),
      HasTwoDefectProfile D' → D'.HasDisjointCycles 2 := by
    intro m hm_pos hm_lt D' hp'
    by_contra hno'
    rw [hn_eq] at hm_lt
    exact Nat.find_min hex hm_lt ⟨hm_pos, D', hp', hno'⟩
  clear hn_eq hex hnot
  obtain ⟨D, hD_sub, hD_23, hZ_le2⟩ := exists_pruned_twoDefect D₀ hp₀
  have hno : ¬ D.HasDisjointCycles 2 := fun h =>
    hno₀ (h.map_injective id Function.injective_id (fun _ _ huv => hD_sub _ _ huv))
  let Z : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => D.outDegree v = 2)
  have hZ_card : Z.card ≤ 2 := hZ_le2
  have hmem_Z : ∀ v : Fin n, v ∈ Z ↔ D.outDegree v = 2 := by simp [Z]
  have hd_ge2 : ∀ v : Fin n, 2 ≤ D.outDegree v := by
    intro v; rcases hD_23 v with h | h <;> omega
  have hn_ge4 : 4 ≤ n := by
    let v₀ : Fin n := ⟨0, hn_pos⟩
    have hv₀ := D.outDegree_le_card_sub_one v₀
    have hd₀ := hd_ge2 v₀
    rw [Fintype.card_fin] at hv₀
    have hn_ge3 : 3 ≤ n := by omega
    by_contra hlt4
    have hn3 : n = 3 := by omega
    have hall2 : Z = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true, hmem_Z]
      have hv := D.outDegree_le_card_sub_one v
      have hdv := hd_ge2 v
      rw [Fintype.card_fin] at hv
      omega
    have : Z.card = 3 := by rw [hall2, Finset.card_univ, Fintype.card_fin, hn3]
    omega
  -- Property (A): every digon `{u, v}` is dominated by a vertex `z ∈ Z` (`D.outNeighbors z = {u, v}`)
  have propA : ∀ u v : Fin n, u ≠ v → D.Adj u v → D.Adj v u →
      ∃ z ∈ Z, z ≠ u ∧ z ≠ v ∧ D.outNeighbors z = {u, v} := by
    intro u v hne huv hvu
    let S2 : Finset (Fin n) := {u, v}
    have hS2 : S2.card = 2 := Finset.card_pair hne
    have hex_w : ∃ w : Fin n, w ∉ S2 := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card (fun x (_ : x ∈ (Finset.univ : Finset (Fin n))) => hall x)
      rw [Finset.card_univ, Fintype.card_fin, hS2] at this; omega
    obtain ⟨w₀, hw₀⟩ := hex_w
    have : Nonempty {w : Fin n // w ∉ S2} := ⟨⟨w₀, hw₀⟩⟩
    let H := D.induce (· ∉ S2)
    have hH_acyc : H.IsAcyclic := by
      intro c hc
      have hc2 : D.IsCycle [u, v] := ⟨by simp [hne], huv, hvu, rfl⟩
      have hP : ∀ x ∈ ([u, v] : List (Fin n)), ¬ (x ∉ S2) := by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp [S2]
      exact hno (Digraph.HasDisjointCycles.cons_of_disjoint hc2 hP
        (Digraph.hasDisjointCycles_one_iff.mpr ⟨c, hc⟩))
    obtain ⟨z, hz_sink⟩ := H.exists_sink_of_isAcyclic hH_acyc
    have hsub_S2 : D.outNeighbors z.1 ⊆ S2 := by
      intro x hx
      by_contra hxS2
      have hmemH : (⟨x, hxS2⟩ : {w : Fin n // w ∉ S2}) ∈ H.outNeighbors z := by
        rw [Digraph.mem_outNeighbors]
        exact D.mem_outNeighbors.mp hx
      have hpos : 0 < H.outDegree z := Finset.card_pos.mpr ⟨⟨x, hxS2⟩, hmemH⟩
      omega
    have hcard_le : D.outDegree z.1 ≤ 2 := by
      rw [← hS2]; exact Finset.card_le_card hsub_S2
    have hdeg2 : D.outDegree z.1 = 2 := le_antisymm hcard_le (hd_ge2 z.1)
    have heq_S2 : D.outNeighbors z.1 = S2 :=
      Finset.eq_of_subset_of_card_le hsub_S2 (by rw [hS2, Digraph.outDegree] at *; omega)
    have hz_not : z.1 ∉ S2 := z.2
    simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
    exact ⟨z.1, (hmem_Z z.1).mpr hdeg2, hz_not.1, hz_not.2, heq_S2⟩
  -- Corollary of Property (A): `D` contains no symmetric triangle `a ↔ b ↔ c ↔ a`
  have no_symm_tri : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
      D.Adj a b → D.Adj b a → D.Adj b c → D.Adj c b → D.Adj a c → D.Adj c a → False := by
    intro a b c hab hbc hac hab1 hab2 hbc1 hbc2 hac1 hac2
    obtain ⟨z₁, hz₁Z, _, _, hN₁⟩ := propA a b hab hab1 hab2
    obtain ⟨z₂, hz₂Z, _, _, hN₂⟩ := propA b c hbc hbc1 hbc2
    obtain ⟨z₃, hz₃Z, _, _, hN₃⟩ := propA a c hac hac1 hac2
    have h12 : z₁ ≠ z₂ := by
      intro h; subst h
      have hc_in : c ∈ ({a, b} : Finset (Fin n)) := by rw [← hN₁, hN₂]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
      rcases hc_in with rfl | rfl
      · exact hac rfl
      · exact hbc rfl
    have h13 : z₁ ≠ z₃ := by
      intro h; subst h
      have hc_in : c ∈ ({a, b} : Finset (Fin n)) := by rw [← hN₁, hN₃]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
      rcases hc_in with rfl | rfl
      · exact hac rfl
      · exact hbc rfl
    have h23 : z₂ ≠ z₃ := by
      intro h; subst h
      have ha_in : a ∈ ({b, c} : Finset (Fin n)) := by rw [← hN₂, hN₃]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
      rcases ha_in with rfl | rfl
      · exact hab rfl
      · exact hac rfl
    let T3 : Finset (Fin n) := {z₁, z₂, z₃}
    have hT3_sub : T3 ⊆ Z := by
      intro x hx; simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hT3_card : T3.card = 3 := by
      simp [T3, h12, h13, h23]
    have := Finset.card_le_card hT3_sub
    omega
  -- Helper transporting `HasTwoDefectProfile` across an injective degree-preserving map
  have lift_profile : ∀ (W : Type) [Fintype W] (G : Digraph W) (f : W → Fin n),
      Function.Injective f → (∀ w : W, G.outDegree w = D.outDegree (f w)) →
      Fintype.card W = n - 1 → G.HasDisjointCycles 2 := by
    intro W _ G f hinj hdegf hcardW
    let e := (Fintype.equivFin W).trans (finCongr hcardW)
    have hpG : HasTwoDefectProfile (G.mapEquiv e) := by
      refine ⟨?_, ?_⟩
      · intro w
        rw [G.outDegree_mapEquiv e w, hdegf]
        exact hd_ge2 _
      · let badG := Finset.univ.filter (fun w : Fin (n - 1) => (G.mapEquiv e).outDegree w < 3)
        have hbad_le : badG.card ≤ Z.card := by
          refine Finset.card_le_card_of_injOn (fun w => f (e.symm w)) ?_ ?_
          · intro w hw
            dsimp only [badG] at hw
            rw [Finset.mem_coe] at hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              G.outDegree_mapEquiv e w, hdegf] at hw
            have hge := hd_ge2 (f (e.symm w))
            rw [Finset.mem_coe, hmem_Z]
            dsimp only
            omega
          · intro w₁ _ w₂ _ heq
            exact e.symm.injective (hinj heq)
        exact hbad_le.trans hZ_card
    have hcyc := hmin (n - 1) (by omega) (by omega) (G.mapEquiv e) hpG
    exact (Digraph.mapEquiv_hasDisjointCycles_iff G e 2).mp hcyc
  -- Property (B): every vertex has `0 < D.inDegree v` and every arc is dominated
  have hin_pos : ∀ v : Fin n, 0 < D.inDegree v := by
    intro v
    by_contra h0
    have hin0 : D.inDegree v = 0 := by omega
    have hno_in : ∀ u : Fin n, ¬ D.Adj u v := by
      intro u huv
      have : 0 < (D.inNeighbors v).card := Finset.card_pos.mpr ⟨u, D.mem_inNeighbors.mpr huv⟩
      rw [← Digraph.inDegree, hin0] at this; omega
    let D' := D.induce (· ≠ v)
    have hdeg' : ∀ u : {x : Fin n // x ≠ v}, D'.outDegree u = D.outDegree u.1 := by
      intro u
      simp only [Digraph.outDegree]
      refine Finset.card_bij (fun (z : {x : Fin n // x ≠ v}) _ => z.1)
        (fun z hz => D.mem_outNeighbors.mpr (D'.mem_outNeighbors.mp hz))
        (fun _ _ _ _ h => Subtype.ext h) ?_
      intro z hz
      have hadj := D.mem_outNeighbors.mp hz
      exact ⟨⟨z, fun h => hno_in u.1 (h ▸ hadj)⟩, D'.mem_outNeighbors.mpr hadj, rfl⟩
    have hcard' : Fintype.card {x : Fin n // x ≠ v} = n - 1 := by simp [Fintype.card_subtype_compl]
    have hcyc' := lift_profile {x : Fin n // x ≠ v} D' Subtype.val Subtype.val_injective hdeg' hcard'
    exact hno (hcyc'.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h))
  have hcommon : ∀ x y : Fin n, D.Adj x y → ∃ w : Fin n, D.Adj w x ∧ D.Adj w y := by
    intro x y hxy
    by_cases hyx : D.Adj y x
    · have hne : x ≠ y := fun h => D.loopless x (h ▸ hxy)
      obtain ⟨z, _, _, _, hNz⟩ := propA x y hne hxy hyx
      refine ⟨z, ?_, ?_⟩
      · exact D.mem_outNeighbors.mp (by rw [hNz]; simp)
      · exact D.mem_outNeighbors.mp (by rw [hNz]; simp)
    · by_contra hnocom
      push Not at hnocom
      let D' := D.contractArc x y
      have hdeg' : ∀ u : {v : Fin n // v ≠ x}, D'.outDegree u = D.outDegree u.1 := by
        intro u
        convert D.outDegree_contractArc hxy hyx (fun z ⟨h1, h2⟩ => hnocom z h1 h2) u
      have hcard' : Fintype.card {v : Fin n // v ≠ x} = n - 1 := by simp [Fintype.card_subtype_compl]
      have hcyc' := lift_profile {v : Fin n // v ≠ x} D' Subtype.val Subtype.val_injective hdeg' hcard'
      exact hno (hcyc'.of_contractArc hxy)
  have hin_cycle : ∀ v : Fin n, ∃ c : List (Fin n),
      D.IsCycle c ∧ ∀ x ∈ c, x ∈ D.inNeighbors v := by
    intro v
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin_pos v)
    have : Nonempty {x : Fin n // x ∈ D.inNeighbors v} := ⟨⟨u₀, hu₀⟩⟩
    let Din := D.induce (· ∈ D.inNeighbors v)
    have hDin_in : ∀ z : {x : Fin n // x ∈ D.inNeighbors v}, 0 < Din.inDegree z := by
      intro z
      obtain ⟨w, hwz, hwv⟩ := hcommon z.1 v (D.mem_inNeighbors.mp z.2)
      refine Finset.card_pos.mpr ⟨⟨w, D.mem_inNeighbors.mpr hwv⟩, ?_⟩
      rw [Digraph.mem_inNeighbors]; exact hwz
    obtain ⟨c_sub, hc_sub⟩ := Din.exists_isCycle_of_inDegree_pos hDin_in
    refine ⟨c_sub.map Subtype.val,
      hc_sub.map_injective Subtype.val Subtype.val_injective (fun _ _ h => h), ?_⟩
    intro x hx; rw [List.mem_map] at hx; obtain ⟨z, _, rfl⟩ := hx; exact z.2
  -- Every cycle in `D` must intersect every digon `{a, b}`
  have cycle_hits_digon : ∀ (a b : Fin n), a ≠ b → D.Adj a b → D.Adj b a →
      ∀ (c : List (Fin n)), D.IsCycle c → a ∈ c ∨ b ∈ c := by
    intro a b hab hab1 hab2 c hc
    by_contra hmiss
    push Not at hmiss
    have hc2 : D.IsCycle [a, b] := ⟨by simp [hab], hab1, hab2, rfl⟩
    let P_ab : Fin n → Prop := fun x => x ≠ a ∧ x ≠ b
    have hP_avoid : ∀ x ∈ ([a, b] : List (Fin n)), ¬ P_ab x := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [P_ab]
    obtain ⟨c', hc', _⟩ := hc.induce_of_forall (P := P_ab) (fun x hxc =>
      ⟨fun h => hmiss.1 (h ▸ hxc), fun h => hmiss.2 (h ▸ hxc)⟩)
    exact hno (Digraph.HasDisjointCycles.cons_of_disjoint hc2 hP_avoid
      (Digraph.hasDisjointCycles_one_iff.mpr ⟨c', hc'⟩))
  -- Symmetric finisher from any digon `u ↔ v` and its dominator `z ∈ Z` with `u → z`!
  have finish_from_digon : ∀ u v z : Fin n,
      u ≠ v → D.Adj u v → D.Adj v u →
      z ∈ Z → z ≠ u → z ≠ v → D.outNeighbors z = {u, v} →
      D.Adj u z → False := by
    intro u v z huv huv1 huv2 hzZ hzu hzv hNz huz
    have hzu_adj : D.Adj z u := D.mem_outNeighbors.mp (by rw [hNz]; simp)
    have hzv_adj : D.Adj z v := D.mem_outNeighbors.mp (by rw [hNz]; simp)
    obtain ⟨z', hz'Z, hz'z, hz'u, hNz'⟩ := propA z u hzu hzu_adj huz
    have hz'z_adj : D.Adj z' z := D.mem_outNeighbors.mp (by rw [hNz']; simp)
    have hz'u_adj : D.Adj z' u := D.mem_outNeighbors.mp (by rw [hNz']; simp)
    have hz'_ne_v : z' ≠ v := by
      rintro rfl
      exact no_symm_tri u z' z huv hzv.symm hzu.symm huv1 huv2 hz'z_adj hzv_adj huz hzu_adj
    -- Since `z, z' ∈ Z`, `z ≠ z'`, and `Z.card ≤ 2`, we have `Z = {z, z'}`
    have hZ_eq : Z = {z, z'} := by
      have hsub_Z : ({z, z'} : Finset (Fin n)) ⊆ Z := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub_Z
        (hZ_card.trans (by rw [Finset.card_pair hz'z.symm]))).symm
    obtain ⟨cz', hcz', hsub_z'⟩ := hin_cycle z'
    rcases cycle_hits_digon z u hzu hzu_adj huz cz' hcz' with hzc | huc
    · have hzz' : D.Adj z z' := D.mem_inNeighbors.mp (hsub_z' z hzc)
      have hz'_in : z' ∈ ({u, v} : Finset (Fin n)) := by
        rw [← hNz]; exact D.mem_outNeighbors.mpr hzz'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'_in
      rcases hz'_in with rfl | rfl
      · exact hz'u rfl
      · exact hz'_ne_v rfl
    · have huz' : D.Adj u z' := D.mem_inNeighbors.mp (hsub_z' u huc)
      obtain ⟨z'', hz''Z, hz''u, hz''z', hNz''⟩ := propA u z' hz'u.symm huz' hz'u_adj
      rw [hZ_eq, Finset.mem_insert, Finset.mem_singleton] at hz''Z
      rcases hz''Z with rfl | rfl
      · have hz'_in : z' ∈ ({u, v} : Finset (Fin n)) := by
          rw [← hNz, hNz'']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'_in
        rcases hz'_in with rfl | rfl
        · exact hz'u rfl
        · exact hz'_ne_v rfl
      · exact hz''z' rfl
  -- Check whether `∀ v, 3 ≤ D.inDegree v` or some `w₀` has `D.inDegree w₀ ≤ 2`
  by_cases hall_in3 : ∀ v : Fin n, 3 ≤ D.inDegree v
  · have hrev_3 : ∀ v : Fin n, 3 ≤ D.reverse.outDegree v := by
      intro v; rw [D.outDegree_reverse]; exact hall_in3 v
    have hcyc_rev := validOutDegreeThreshold_two_three n hn_pos D.reverse hrev_3
    rw [Digraph.hasDisjointCycles_reverse_iff] at hcyc_rev
    exact hno hcyc_rev
  · push Not at hall_in3
    obtain ⟨w₀, hw₀_lt3⟩ := hall_in3
    obtain ⟨cw, hcw, hsub_w⟩ := hin_cycle w₀
    have hlen_le2 : cw.length ≤ 2 := by
      have := hcw.length_le_card_of_subset (D.inNeighbors w₀) hsub_w
      rw [← Digraph.inDegree] at this
      omega
    have hlen_eq2 : cw.length = 2 := le_antisymm hlen_le2 hcw.two_le_length
    -- Extract the digon `[u, v]` from `cw` of length `2`
    obtain ⟨u, v, rfl⟩ : ∃ u v : Fin n, cw = [u, v] := by
      cases cw with
      | nil => simp at hlen_eq2
      | cons u t =>
        cases t with
        | nil => simp at hlen_eq2
        | cons v rest =>
          cases rest with
          | nil => exact ⟨u, v, rfl⟩
          | cons _ _ => simp at hlen_eq2
    have huv : u ≠ v := by simpa using hcw.1
    have huv1 : D.Adj u v := hcw.2.1
    have huv2 : D.Adj v u := hcw.2.2.1
    obtain ⟨z, hzZ, hzu, hzv, hNz⟩ := propA u v huv huv1 huv2
    obtain ⟨cz, hcz, hsub_z⟩ := hin_cycle z
    rcases cycle_hits_digon u v huv huv1 huv2 cz hcz with huc | hvc
    · exact finish_from_digon u v z huv huv1 huv2 hzZ hzu hzv hNz
        (D.mem_inNeighbors.mp (hsub_z u huc))
    · have hNz_symm : D.outNeighbors z = {v, u} := by rw [hNz, Finset.pair_comm]
      exact finish_from_digon v u z huv.symm huv2 huv1 hzZ hzv hzu hNz_symm
        (D.mem_inNeighbors.mp (hsub_z v hvc))

/-- Lichiardopol–Pór–Sereni (2009), Theorem 3: every nonempty finite simple loopless digraph in
which every vertex has out-degree at least `2` and at most two vertices have out-degree `2` (all
other vertices having out-degree at least `3`) contains `2` pairwise vertex-disjoint directed
cycles. -/
theorem hasDisjointCycles_two_of_two_defects {V : Type*} [Fintype V] [Nonempty V]
    (D : Digraph V) (hd2 : ∀ v : V, 2 ≤ D.outDegree v)
    (hdef : (Finset.univ.filter (fun v : V => D.outDegree v < 3)).card ≤ 2) :
    D.HasDisjointCycles 2 := by
  let e := Fintype.equivFin V
  rw [← Digraph.mapEquiv_hasDisjointCycles_iff D e 2]
  refine hasDisjointCycles_two_of_two_defects_fin (Fintype.card V) Fintype.card_pos
    (D.mapEquiv e) (fun w => by rw [D.outDegree_mapEquiv e w]; exact hd2 _) ?_
  refine le_trans ?_ hdef
  refine Finset.card_le_card_of_injOn (fun w => e.symm w) ?_
    (fun _ _ _ _ h => e.symm.injective h)
  intro w hw
  rw [Finset.mem_coe] at hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, D.outDegree_mapEquiv e w] at hw
  rw [Finset.mem_coe, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hw⟩

end TruthMines.Results.BermondThomassenDisjointCycles
