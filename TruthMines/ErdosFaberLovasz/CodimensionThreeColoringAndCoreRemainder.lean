import TruthMines.ErdosFaberLovasz.ExtremalLinearSpacesAndMethodBarriers

/-!
# Codimension-Three Large-Edge Coloring, Order-Six Solution, and Strictly Smaller Core Remainder

Proves an explicit closed-form `n`-edge-coloring theorem for every linear hypergraph on `Fin n`
containing a hyperedge of cardinality at least `n - 3` (`n ≥ 6`, and `≥ n - 2` for `n ≥ 4`),
together with universal `n`-edge-colorability of `2`-uniform linear hypergraphs (`n ≥ 1`):

1. **Two-Uniform Linear Hypergraphs (`isEdgeColorable_of_forall_card_eq_two`)**: Every linear
   hypergraph on `Fin n` (`1 ≤ n`) whose hyperedges all have size `2` is `n`-edge-colorable via
   embedding into `completeTwoGraph n`.
2. **Codimension-Two and Codimension-Three Large-Edge Coloring
   (`isEdgeColorable_of_exists_edge_card_ge_sub_two`,
   `isEdgeColorable_of_exists_edge_card_ge_sub_three`)**: Every linear hypergraph on `Fin n`
   (`6 ≤ n`) containing an edge `eBase` with `n - 3 ≤ eBase.card` is `n`-edge-colorable by cyclic
   cross-pair coloring modulo `n - 3` coupled with a defect-shifted matching when all three pairs
   of `Finset.univ \ eBase` lie in `3`-edges meeting `eBase`.
3. **Unconditional Search-Free Proof up to Order Six (`erdosFaberLovasz_holds_up_to_six`,
   `cliqueUnionColorableAt_up_to_six`)**: Settles `1 ≤ n ≤ 6` without exhaustive search.
4. **Strictly Smaller Critical-Core Remainder Beyond Kirchweger–Peitl–Szeider (§3.4)
   (`IsStrictlyReducedCore`)**: Shrinks the critical-subgraph reduction of
   Kirchweger–Peitl–Szeider (*SAT 2023*, §3.4 & Corollary 10) to orders `n ≥ 7` and cores
   `C ⊆ H.edges` satisfying `n + 3 ≤ |C|`, codimension-four edge-size upper bound
   `2 ≤ |e| ≤ n - 4` on **all** edges of `H`, presence of a `(≥ 3)`-edge in `C`, small-edge
   equal-cardinality concentration `|e|² ≤ sameCardDegree_C(e)` for some `e ∈ C` with `|e|² ≤ n`,
   and presence of a `2`-edge in `C` whenever `n ≤ 8`.
-/

namespace TruthMines.ErdosFaberLovasz

namespace LinearHypergraph

private theorem ite_true_of {α : Type*} {p : Prop} [Decidable p] (hp : p) {a b : α} :
    (if p then a else b) = a := by simp [hp]

private theorem ite_false_of {α : Type*} {p : Prop} [Decidable p] (hnp : ¬ p) {a b : α} :
    (if p then a else b) = b := by simp [hnp]

private theorem dite_true_of {α : Type*} {p : Prop} [Decidable p] (hp : p)
    {a : p → α} {b : ¬ p → α} :
    (if h : p then a h else b h) = a hp := by simp [hp]


/-- Subset monotonicity of `IsEdgeColorableOn`. -/
private theorem isEdgeColorableOn_subset {n k : ℕ} {A B : Finset (Finset (Fin n))}
    (hAB : A ⊆ B) (hB : IsEdgeColorableOn B k) : IsEdgeColorableOn A k := by
  rcases hB with ⟨c, hc⟩
  exact ⟨c, fun e he f hf hef hinter => hc e (hAB he) f (hAB hf) hef hinter⟩

/-- In a linear hypergraph, at most one edge contains any given pair of distinct vertices. -/
theorem eq_of_mem_edges_of_two_mem {n : ℕ} (H : LinearHypergraph n)
    {e f : Finset (Fin n)} (he : e ∈ H.edges) (hf : f ∈ H.edges)
    {p q : Fin n} (hpq : p ≠ q)
    (hpe : p ∈ e) (hqe : q ∈ e) (hpf : p ∈ f) (hqf : q ∈ f) :
    e = f := by
  by_contra hef
  have hsub : ({p, q} : Finset (Fin n)) ⊆ e ∩ f := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact Finset.mem_inter.mpr ⟨hpe, hpf⟩
    · rw [Finset.mem_singleton.mp hv']
      exact Finset.mem_inter.mpr ⟨hqe, hqf⟩
  have htwo : 2 ≤ (e ∩ f).card := by
    rw [← Finset.card_pair hpq]
    exact Finset.card_le_card hsub
  have hone := H.inter_card_le_one e he f hf hef
  omega

/-- Every `2`-uniform linear hypergraph on `Fin n` (`1 ≤ n`) is `n`-edge-colorable. -/
theorem isEdgeColorable_of_forall_card_eq_two {n : ℕ} (hn : 1 ≤ n)
    (H : LinearHypergraph n) (htwo : ∀ e ∈ H.edges, e.card = 2) :
    H.IsEdgeColorable n := by
  have hsub : H.edges ⊆ (completeTwoGraph n).edges := by
    intro e he
    simp [completeTwoGraph, Finset.mem_powersetCard, htwo e he]
  have hKn : (completeTwoGraph n).IsEdgeColorable n := by
    rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
    · have ht : 1 ≤ t := by omega
      exact (completeTwoGraph (2 * t)).isEdgeColorable_mono
        (completeTwoGraph_even_isEdgeColorable_pred ht) (by omega)
    · exact completeTwoGraph_odd_isEdgeColorable t
  exact isEdgeColorableOn_subset hsub hKn

/-- Every linear hypergraph containing an edge of cardinality `≥ n - 1` (`2 ≤ n`) is
`n`-edge-colorable. -/
theorem isEdgeColorable_of_exists_edge_card_ge_sub_one {n : ℕ} (hn : 2 ≤ n)
    (H : LinearHypergraph n) {eBase : Finset (Fin n)} (heBase : eBase ∈ H.edges)
    (hcard : n - 1 ≤ eBase.card) :
    H.IsEdgeColorable n := by
  have heLe : eBase.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ eBase)
  let B : Finset (Fin n) := Finset.univ \ eBase
  have hBcard : B.card = n - eBase.card := by
    dsimp [B]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ eBase), Finset.card_univ, Fintype.card_fin]
  rcases Nat.eq_or_lt_of_le hcard with hEqSubOne | hGtSubOne
  · have hBeqOne : B.card = 1 := by omega
    rcases Finset.card_eq_one.mp hBeqOne with ⟨x, hBx⟩
    have hxNot : x ∉ eBase := by
      have hxB : x ∈ B := hBx ▸ Finset.mem_singleton_self x
      exact (Finset.mem_sdiff.mp hxB).2
    let col : Finset (Fin n) → Fin n := fun e =>
      if e = eBase then x
      else if hne : (e ∩ eBase).Nonempty then (e ∩ eBase).min' hne
      else x
    refine ⟨col, ?_⟩
    have hother : ∀ {e : Finset (Fin n)}, e ∈ H.edges → e ≠ eBase →
        ∃ u ∈ eBase, e = {u, x} ∧ col e = u := by
      intro e he hne
      have hinterLe : (e ∩ eBase).card ≤ 1 := H.inter_card_le_one e he eBase heBase hne
      have hpart : e = (e ∩ eBase) ∪ (e ∩ B) := by
        ext v
        simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        tauto
      have hdisj : Disjoint (e ∩ eBase) (e ∩ B) := by
        rw [Finset.disjoint_left]
        intro v hvA hvB
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvB).2).2 (Finset.mem_inter.mp hvA).2
      have hcardSum : e.card = (e ∩ eBase).card + (e ∩ B).card := by
        conv_lhs => rw [hpart]
        exact Finset.card_union_of_disjoint hdisj
      have heB_le : (e ∩ B).card ≤ 1 := by
        calc
          (e ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
          _ = 1 := hBeqOne
      have heGeTwo : 2 ≤ e.card := H.card_ge_two e he
      have hcardA : (e ∩ eBase).card = 1 := by omega
      have hcardB : (e ∩ B).card = 1 := by omega
      rcases Finset.card_eq_one.mp hcardA with ⟨u, huEq⟩
      have huMem : u ∈ eBase := (Finset.mem_inter.mp (huEq ▸ Finset.mem_singleton_self u)).2
      have heB_eq : e ∩ B = {x} := by
        apply Finset.eq_of_subset_of_card_le
        · rw [← hBx]; exact Finset.inter_subset_right
        · rw [Finset.card_singleton, hcardB]
      have he_eq : e = {u, x} := by
        rw [hpart, huEq, heB_eq]
        ext v; simp
      have hneA : (e ∩ eBase).Nonempty := ⟨u, huEq ▸ Finset.mem_singleton_self u⟩
      have hminA : (e ∩ eBase).min' hneA = u :=
        Finset.mem_singleton.mp (huEq ▸ Finset.min'_mem (e ∩ eBase) hneA)
      refine ⟨u, huMem, he_eq, ?_⟩
      simp [col, hne, hneA, hminA]
    intro e he f hf hef hinter hcolEq
    by_cases heB : e = eBase
    · have hfNe : f ≠ eBase := fun h => hef (heB.trans h.symm)
      rcases hother hf hfNe with ⟨u, huBase, _, hcolf⟩
      have hcole : col e = x := by simp [col, heB]
      rw [hcole, hcolf] at hcolEq
      exact hxNot (hcolEq ▸ huBase)
    · by_cases hfB : f = eBase
      · rcases hother he heB with ⟨u, huBase, _, hcole⟩
        have hcolf : col f = x := by simp [col, hfB]
        rw [hcole, hcolf] at hcolEq
        exact hxNot (hcolEq.symm ▸ huBase)
      · rcases hother he heB with ⟨u, _, heEq, hcole⟩
        rcases hother hf hfB with ⟨v, _, hfEq, hcolf⟩
        rw [hcole, hcolf] at hcolEq
        exact hef (heEq.trans (by rw [hcolEq, ← hfEq]))
  · have heEqN : eBase.card = n := by omega
    have heUniv : eBase = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ eBase) (by simp [heEqN])
    refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    intro e he f hf hef _
    exfalso
    have heEqBase : e = eBase := by
      by_contra hne
      have hinter := H.inter_card_le_one e he eBase heBase hne
      rw [heUniv, Finset.inter_univ] at hinter
      have htwo := H.card_ge_two e he
      omega
    have hfEqBase : f = eBase := by
      by_contra hne
      have hinter := H.inter_card_le_one f hf eBase heBase hne
      rw [heUniv, Finset.inter_univ] at hinter
      have htwo := H.card_ge_two f hf
      omega
    exact hef (heEqBase.trans hfEqBase.symm)

/-- Partition identity for any edge `e` relative to `eBase` and `B = Finset.univ \ eBase`. -/
private theorem edge_inter_compl_card_add {n : ℕ} (e eBase : Finset (Fin n)) :
    e = (e ∩ eBase) ∪ (e ∩ (Finset.univ \ eBase)) ∧
    e.card = (e ∩ eBase).card + (e ∩ (Finset.univ \ eBase)).card := by
  have hpart : e = (e ∩ eBase) ∪ (e ∩ (Finset.univ \ eBase)) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint (e ∩ eBase) (e ∩ (Finset.univ \ eBase)) := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvB).2).2 (Finset.mem_inter.mp hvA).2
  refine ⟨hpart, ?_⟩
  conv_lhs => rw [hpart]
  exact Finset.card_union_of_disjoint hdisj

/-- When `(e ∩ eBase).card = 1` and `(e ∩ B).card = 1` for `B = Finset.univ \ eBase`, `e` is a
cross-pair `{u, w}` with `u ∈ eBase`, `w ∈ B`, and `(e ∩ eBase).min' _ = u`. -/
private theorem cross_pair_decomposition {n : ℕ} {e eBase : Finset (Fin n)}
    (hcardA : (e ∩ eBase).card = 1)
    (hcardB : (e ∩ (Finset.univ \ eBase)).card = 1) :
    ∃ u ∈ eBase, ∃ w ∈ Finset.univ \ eBase,
      e = {u, w} ∧
      ∃ hne : (e ∩ eBase).Nonempty, (e ∩ eBase).min' hne = u := by
  rcases Finset.card_eq_one.mp hcardA with ⟨u, huEq⟩
  rcases Finset.card_eq_one.mp hcardB with ⟨w, hwEq⟩
  have huMem : u ∈ eBase := (Finset.mem_inter.mp (huEq ▸ Finset.mem_singleton_self u)).2
  have hwMem : w ∈ Finset.univ \ eBase :=
    (Finset.mem_inter.mp (hwEq ▸ Finset.mem_singleton_self w)).2
  have hpart := (edge_inter_compl_card_add e eBase).1
  have heEq : e = {u, w} := by
    rw [hpart, huEq, hwEq]
    ext v; simp
  have hne : (e ∩ eBase).Nonempty := ⟨u, huEq ▸ Finset.mem_singleton_self u⟩
  have hmin : (e ∩ eBase).min' hne = u :=
    Finset.mem_singleton.mp (huEq ▸ Finset.min'_mem (e ∩ eBase) hne)
  exact ⟨u, huMem, w, hwMem, heEq, hne, hmin⟩

/-- Modular cancellation on `Fin k`: if `a < k`, `b < k`, `s < k`, `t < k`, then
`(a + s) % k = (b + s) % k → a = b`, and `(a + s) % k = (a + t) % k → s = t`. -/
private theorem mod_add_cancel_both {k a b s t : ℕ} (ha : a < k) (hb : b < k)
    (hs : s < k) (ht : t < k) :
    ((a + s) % k = (b + s) % k → a = b) ∧
    ((a + s) % k = (a + t) % k → s = t) := by
  have hright : ∀ {p q r : ℕ}, p < k → q < k → r < k → (p + r) % k = (q + r) % k → p = q := by
    intro p q r hp hq hr hEq
    have hval : ∀ {m : ℕ}, m < 2 * k → m % k = if m < k then m else m - k := by
      intro m hm
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hval (by omega), hval (by omega)] at hEq
    split_ifs at hEq <;> omega
  refine ⟨fun h => hright ha hb hs h, fun h => ?_⟩
  rw [Nat.add_comm a s, Nat.add_comm a t] at h
  exact hright hs ht ha h

/-- Every linear hypergraph on `Fin n` (`4 ≤ n`) containing an edge of cardinality `≥ n - 2` is
`n`-edge-colorable. -/
theorem isEdgeColorable_of_exists_edge_card_ge_sub_two {n : ℕ} (hn : 4 ≤ n)
    (H : LinearHypergraph n) {eBase : Finset (Fin n)} (heBase : eBase ∈ H.edges)
    (hcard : n - 2 ≤ eBase.card) :
    H.IsEdgeColorable n := by
  by_cases hgeSubOne : n - 1 ≤ eBase.card
  · exact H.isEdgeColorable_of_exists_edge_card_ge_sub_one (by omega) heBase hgeSubOne
  have heCard : eBase.card = n - 2 := by omega
  let k := n - 2
  have hkGeTwo : 2 ≤ k := by omega
  let B : Finset (Fin n) := Finset.univ \ eBase
  have hBcard : B.card = 2 := by
    dsimp [B]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ eBase), Finset.card_univ, Fintype.card_fin,
      heCard]
    omega
  rcases Finset.card_eq_two.mp hBcard with ⟨x, y, hxy, hBxy⟩
  have hxNot : x ∉ eBase :=
    (Finset.mem_sdiff.mp (hBxy ▸ Finset.mem_insert_self x {y})).2
  have hyNot : y ∉ eBase :=
    (Finset.mem_sdiff.mp (hBxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).2
  have _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rcases exists_injOn_finset_of_card_le eBase (Finset.univ : Finset (Fin k))
      (by simp [heCard, k]) with ⟨idx, _, hidxInj⟩
  let col : Finset (Fin n) → Fin n := fun e =>
    if e = eBase then ⟨k, by omega⟩
    else if x ∈ e ∧ y ∈ e then ⟨k + 1, by omega⟩
    else if hne : (e ∩ eBase).Nonempty then
      let u := (e ∩ eBase).min' hne
      let sh := if x ∈ e then 0 else 1
      ⟨((idx u).val + sh) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩
    else ⟨0, by omega⟩
  have hcross : ∀ {e : Finset (Fin n)}, e ∈ H.edges → e ≠ eBase → ¬ (x ∈ e ∧ y ∈ e) →
      ∃ u ∈ eBase, ((e = {u, x} ∧ (col e).val = (idx u).val) ∨
        (e = {u, y} ∧ (col e).val = ((idx u).val + 1) % k)) := by
    intro e he hne hnotXY
    have hinterLe : (e ∩ eBase).card ≤ 1 := H.inter_card_le_one e he eBase heBase hne
    have hsum := (edge_inter_compl_card_add e eBase).2
    have heB_sub : e ∩ B ⊆ {x, y} := by rw [← hBxy]; exact Finset.inter_subset_right
    have heB_ne : e ∩ B ≠ {x, y} := by
      intro hEq
      apply hnotXY
      have hxM : x ∈ e ∩ B := hEq ▸ Finset.mem_insert_self x {y}
      have hyM : y ∈ e ∩ B := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
      exact ⟨(Finset.mem_inter.mp hxM).1, (Finset.mem_inter.mp hyM).1⟩
    have heB_lt : (e ∩ B).card < 2 := by
      have hle : (e ∩ B).card ≤ ({x, y} : Finset (Fin n)).card := Finset.card_le_card heB_sub
      rw [Finset.card_pair hxy] at hle
      rcases Nat.eq_or_lt_of_le hle with hEq2 | hLt2
      · exfalso
        exact heB_ne (Finset.eq_of_subset_of_card_le heB_sub (by rw [Finset.card_pair hxy, hEq2]))
      · exact hLt2
    have heGeTwo : 2 ≤ e.card := H.card_ge_two e he
    have hcardA : (e ∩ eBase).card = 1 := by dsimp [B] at heB_lt; omega
    have hcardB : (e ∩ (Finset.univ \ eBase)).card = 1 := by dsimp [B] at heB_lt; omega
    rcases cross_pair_decomposition hcardA hcardB with ⟨u, huBase, w, hwB, heEq, hneA, hminA⟩
    have hwXY : w = x ∨ w = y := by
      change w ∈ B at hwB
      rw [hBxy, Finset.mem_insert, Finset.mem_singleton] at hwB
      exact hwB
    refine ⟨u, huBase, ?_⟩
    rcases hwXY with hwx | hwy
    · subst w
      left
      refine ⟨heEq, ?_⟩
      have hxIn : x ∈ e := heEq ▸ by simp
      dsimp only [col]
      rw [ite_false_of hne, ite_false_of hnotXY, dite_true_of hneA]
      simp only [hminA, hxIn, ↓reduceIte, Nat.add_zero]
      exact Nat.mod_eq_of_lt (idx u).isLt
    · subst w
      right
      refine ⟨heEq, ?_⟩
      have hxNotIn : x ∉ e := by
        rw [heEq]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hxNot (h ▸ huBase), hxy⟩
      dsimp only [col]
      rw [ite_false_of hne, ite_false_of hnotXY, dite_true_of hneA]
      simp only [hminA, hxNotIn, ↓reduceIte]
  refine ⟨col, ?_⟩
  intro e he f hf hef hinter hcolEq
  have hvalEq : (col e).val = (col f).val := congrArg Fin.val hcolEq
  by_cases heB : e = eBase
  · have hve : (col e).val = k := by dsimp only [col]; rw [ite_true_of heB]
    by_cases hfB : f = eBase
    · exact hef (heB.trans hfB.symm)
    · by_cases hfXY : x ∈ f ∧ y ∈ f
      · have hvf : (col f).val = k + 1 := by dsimp only [col]; rw [ite_false_of hfB, ite_true_of hfXY]
        omega
      · rcases hcross hf hfB hfXY with ⟨v, _, ⟨_, hvf⟩ | ⟨_, hvf⟩⟩
        · have := (idx v).isLt; omega
        · have : ((idx v).val + 1) % k < k := Nat.mod_lt _ (by omega)
          omega
  · by_cases hfB : f = eBase
    · have hvf : (col f).val = k := by dsimp only [col]; rw [ite_true_of hfB]
      by_cases heXY : x ∈ e ∧ y ∈ e
      · have hve : (col e).val = k + 1 := by dsimp only [col]; rw [ite_false_of heB, ite_true_of heXY]
        omega
      · rcases hcross he heB heXY with ⟨u, _, ⟨_, hve⟩ | ⟨_, hve⟩⟩
        · have := (idx u).isLt; omega
        · have : ((idx u).val + 1) % k < k := Nat.mod_lt _ (by omega)
          omega
    · by_cases heXY : x ∈ e ∧ y ∈ e
      · have hve : (col e).val = k + 1 := by dsimp only [col]; rw [ite_false_of heB, ite_true_of heXY]
        by_cases hfXY : x ∈ f ∧ y ∈ f
        · exact hef (H.eq_of_mem_edges_of_two_mem he hf hxy heXY.1 heXY.2 hfXY.1 hfXY.2)
        · rcases hcross hf hfB hfXY with ⟨v, _, ⟨_, hvf⟩ | ⟨_, hvf⟩⟩
          · have := (idx v).isLt; omega
          · have : ((idx v).val + 1) % k < k := Nat.mod_lt _ (by omega)
            omega
      · by_cases hfXY : x ∈ f ∧ y ∈ f
        · have hvf : (col f).val = k + 1 := by dsimp only [col]; rw [ite_false_of hfB, ite_true_of hfXY]
          rcases hcross he heB heXY with ⟨u, _, ⟨_, hve⟩ | ⟨_, hve⟩⟩
          · have := (idx u).isLt; omega
          · have : ((idx u).val + 1) % k < k := Nat.mod_lt _ (by omega)
            omega
        · rcases hcross he heB heXY with ⟨u, huBase, ⟨heEq, hve⟩ | ⟨heEq, hve⟩⟩ <;>
            rcases hcross hf hfB hfXY with ⟨v, hvBase, ⟨hfEq, hvf⟩ | ⟨hfEq, hvf⟩⟩
          · rw [hve, hvf] at hvalEq
            have huv : u = v := hidxInj huBase hvBase (Fin.ext hvalEq)
            exact hef (heEq.trans (by rw [huv, ← hfEq]))
          · rcases hinter with ⟨z, hz⟩
            rw [heEq, hfEq, Finset.mem_inter] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            have huv : u = v := by
              rcases hz.1 with rfl | rfl <;> rcases hz.2 with h1 | h2
              · exact h1
              · exact False.elim (hyNot (h2 ▸ huBase))
              · exact False.elim (hxNot (h1 ▸ hvBase))
              · exact False.elim (hxy h2)
            subst huv
            rw [hve, hvf] at hvalEq
            have hlt := (idx u).isLt
            have hvalEq' : ((idx u).val + 0) % k = ((idx u).val + 1) % k := by
              rw [Nat.add_zero, Nat.mod_eq_of_lt hlt]
              exact hvalEq
            have h01 := (mod_add_cancel_both hlt hlt (by omega) (by omega)).2 hvalEq'
            omega
          · rcases hinter with ⟨z, hz⟩
            rw [heEq, hfEq, Finset.mem_inter] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            have huv : u = v := by
              rcases hz.1 with rfl | rfl <;> rcases hz.2 with h1 | h2
              · exact h1
              · exact False.elim (hxNot (h2 ▸ huBase))
              · exact False.elim (hyNot (h1 ▸ hvBase))
              · exact False.elim (hxy h2.symm)
            subst huv
            rw [hve, hvf] at hvalEq
            have hlt := (idx u).isLt
            have hvalEq' : ((idx u).val + 1) % k = ((idx u).val + 0) % k := by
              calc
                ((idx u).val + 1) % k = (idx u).val := hvalEq
                _ = ((idx u).val + 0) % k := by rw [Nat.add_zero, Nat.mod_eq_of_lt hlt]
            have h10 := (mod_add_cancel_both hlt hlt (by omega) (by omega)).2 hvalEq'
            omega
          · rw [hve, hvf] at hvalEq
            have hEqIdx := (mod_add_cancel_both (idx u).isLt (idx v).isLt
              (s := 1) (t := 1) (by omega) (by omega)).1 hvalEq
            have huv : u = v := hidxInj huBase hvBase (Fin.ext hEqIdx)
            exact hef (heEq.trans (by rw [huv, ← hfEq]))

/-- Cyclic shift index `{0, 1, 2}` for a vertex `w` relative to an ordered triple `(x, y, z)`. -/
private def tripleShift {n : ℕ} (x y : Fin n) (w : Fin n) : ℕ :=
  if w = x then 0 else if w = y then 1 else 2

private theorem tripleShift_lt_three {n : ℕ} (x y w : Fin n) :
    tripleShift x y w < 3 := by
  unfold tripleShift
  split_ifs <;> omega

private theorem tripleShift_eq_iff_on_triple {n : ℕ} {x y z w w' : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hw : w = x ∨ w = y ∨ w = z) (hw' : w' = x ∨ w' = y ∨ w' = z) :
    tripleShift x y w = tripleShift x y w' ↔ w = w' := by
  constructor
  · intro hEq
    rcases hw with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl
    · rfl
    · simp [tripleShift, hxy.symm] at hEq
    · simp [tripleShift, hxz.symm, hyz.symm] at hEq
    · simp [tripleShift, hxy.symm] at hEq
    · rfl
    · simp [tripleShift, hxy.symm, hxz.symm, hyz.symm] at hEq
    · simp [tripleShift, hxz.symm, hyz.symm] at hEq
    · simp [tripleShift, hxy.symm, hxz.symm, hyz.symm] at hEq
    · rfl
  · intro h; rw [h]

/-- Cyclic cross-pair properness modulo `k` (`3 ≤ k`): any two distinct intersecting cross-pairs
`{u, w}` and `{v, w'}` (`u, v ∈ eBase`, `w, w' ∈ {x, y, z}` outside `eBase`) have distinct cyclic
colors `((idx u).val + tripleShift x y w) % k`. -/
private theorem cyclic_cross_three_ne {n k : ℕ} (hk : 3 ≤ k)
    {eBase : Finset (Fin n)} {idx : Fin n → Fin k} (hidxInj : Set.InjOn idx (eBase : Set (Fin n)))
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxNot : x ∉ eBase) (hyNot : y ∉ eBase) (hzNot : z ∉ eBase)
    {u v w w' : Fin n} (hu : u ∈ eBase) (hv : v ∈ eBase)
    (hw : w = x ∨ w = y ∨ w = z) (hw' : w' = x ∨ w' = y ∨ w' = z)
    (hnePair : ({u, w} : Finset (Fin n)) ≠ {v, w'})
    (hinter : (({u, w} ∩ {v, w'} : Finset (Fin n))).Nonempty) :
    ((idx u).val + tripleShift x y w) % k ≠ ((idx v).val + tripleShift x y w') % k := by
  have hwNot : w ∉ eBase := by
    rcases hw with rfl | rfl | rfl <;> assumption
  have hw'Not : w' ∉ eBase := by
    rcases hw' with rfl | rfl | rfl <;> assumption
  rcases hinter with ⟨p, hp⟩
  rw [Finset.mem_inter] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  have huv_or_ww : u = v ∨ w = w' := by
    rcases hp.1 with rfl | rfl <;> rcases hp.2 with h1 | h2
    · exact Or.inl h1
    · exact False.elim (hw'Not (h2 ▸ hu))
    · exact False.elim (hwNot (h1 ▸ hv))
    · exact Or.inr h2
  intro hmodEq
  have hsh_lt : tripleShift x y w < k := lt_of_lt_of_le (tripleShift_lt_three x y w) hk
  have hsh'_lt : tripleShift x y w' < k := lt_of_lt_of_le (tripleShift_lt_three x y w') hk
  rcases huv_or_ww with rfl | rfl
  · have hshEq := (mod_add_cancel_both (idx u).isLt (idx u).isLt hsh_lt hsh'_lt).2 hmodEq
    have hww := (tripleShift_eq_iff_on_triple hxy hxz hyz hw hw').mp hshEq
    exact hnePair (by rw [hww])
  · have hidxEq := (mod_add_cancel_both (idx u).isLt (idx v).isLt hsh_lt hsh_lt).1 hmodEq
    have huv := hidxInj hu hv (Fin.ext hidxEq)
    exact hnePair (by rw [huv])

/-- Classification of edges `e ≠ eBase` when `Finset.univ \ eBase = {x, y, z}` and no edge contains
all three of `{x, y, z}`: either `e` contains one of `{x, y}`, `{y, z}`, `{z, x}`, or `e` is a
cross-pair `{u, w}` with `u ∈ eBase` and `w ∈ {x, y, z}`. -/
private theorem classify_compl_three_edge {n : ℕ} (H : LinearHypergraph n)
    {eBase : Finset (Fin n)} (heBase : eBase ∈ H.edges)
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hBxyz : Finset.univ \ eBase = {x, y, z})
    (hnoAll : ∀ f ∈ H.edges, ¬ (x ∈ f ∧ y ∈ f ∧ z ∈ f))
    {e : Finset (Fin n)} (he : e ∈ H.edges) (hne : e ≠ eBase) :
    ((x ∈ e ∧ y ∈ e) ∨ (y ∈ e ∧ z ∈ e) ∨ (z ∈ e ∧ x ∈ e)) ∨
      (¬ (x ∈ e ∧ y ∈ e) ∧ ¬ (y ∈ e ∧ z ∈ e) ∧ ¬ (z ∈ e ∧ x ∈ e) ∧
        ∃ u ∈ eBase, ∃ w, (w = x ∨ w = y ∨ w = z) ∧ e = {u, w} ∧
          ∃ hneA : (e ∩ eBase).Nonempty, (e ∩ eBase).min' hneA = u) := by
  by_cases hpair : (x ∈ e ∧ y ∈ e) ∨ (y ∈ e ∧ z ∈ e) ∨ (z ∈ e ∧ x ∈ e)
  · exact Or.inl hpair
  · have hnotXY : ¬ (x ∈ e ∧ y ∈ e) := fun h => hpair (Or.inl h)
    have hnotYZ : ¬ (y ∈ e ∧ z ∈ e) := fun h => hpair (Or.inr (Or.inl h))
    have hnotZX : ¬ (z ∈ e ∧ x ∈ e) := fun h => hpair (Or.inr (Or.inr h))
    right
    refine ⟨hnotXY, hnotYZ, hnotZX, ?_⟩
    have hinterLe : (e ∩ eBase).card ≤ 1 := H.inter_card_le_one e he eBase heBase hne
    have hsum := (edge_inter_compl_card_add e eBase).2
    have heB_sub : e ∩ (Finset.univ \ eBase) ⊆ {x, y, z} := by
      rw [hBxyz]; exact Finset.inter_subset_right
    have heB_le_one : (e ∩ (Finset.univ \ eBase)).card ≤ 1 := by
      by_contra hgt
      have hgeTwo : 2 ≤ (e ∩ (Finset.univ \ eBase)).card := by omega
      rcases Finset.exists_subset_card_eq hgeTwo with ⟨P, hPsub, hPcard⟩
      rcases Finset.card_eq_two.mp hPcard with ⟨p, q, hpq, rfl⟩
      have hpT : p ∈ ({x, y, z} : Finset (Fin n)) := heB_sub (hPsub (by simp))
      have hqT : q ∈ ({x, y, z} : Finset (Fin n)) := heB_sub (hPsub (by simp))
      have hpe : p ∈ e := (Finset.mem_inter.mp (hPsub (by simp))).1
      have hqe : q ∈ e := (Finset.mem_inter.mp (hPsub (by simp))).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpT hqT
      rcases hpT with rfl | rfl | rfl <;> rcases hqT with rfl | rfl | rfl
      · exact hpq rfl
      · exact hnotXY ⟨hpe, hqe⟩
      · exact hnotZX ⟨hqe, hpe⟩
      · exact hnotXY ⟨hqe, hpe⟩
      · exact hpq rfl
      · exact hnotYZ ⟨hpe, hqe⟩
      · exact hnotZX ⟨hpe, hqe⟩
      · exact hnotYZ ⟨hqe, hpe⟩
      · exact hpq rfl
    have heGeTwo : 2 ≤ e.card := H.card_ge_two e he
    have hcardA : (e ∩ eBase).card = 1 := by omega
    have hcardB : (e ∩ (Finset.univ \ eBase)).card = 1 := by omega
    rcases cross_pair_decomposition hcardA hcardB with ⟨u, huBase, w, hwB, heEq, hneA, hminA⟩
    rw [hBxyz, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwB
    have _ := hnoAll
    exact ⟨u, huBase, w, hwB, heEq, hneA, hminA⟩

/-- Helper coloring when `Finset.univ \ eBase = {x, y, z}`, no edge contains `{x, y, z}`, and no
edge containing `{x, y}` meets `eBase`. -/
private theorem color_compl_three_no_threeEdge_xy {n : ℕ} (hn : 6 ≤ n)
    (H : LinearHypergraph n) {eBase : Finset (Fin n)} (heBase : eBase ∈ H.edges)
    (heCard : eBase.card = n - 3)
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hBxyz : Finset.univ \ eBase = {x, y, z})
    (hnoAll : ∀ f ∈ H.edges, ¬ (x ∈ f ∧ y ∈ f ∧ z ∈ f))
    (hnoXYBase : ¬ ∃ f ∈ H.edges, x ∈ f ∧ y ∈ f ∧ (f ∩ eBase).Nonempty) :
    H.IsEdgeColorable n := by
  let k := n - 3
  have hk : 3 ≤ k := by omega
  have hxNot : x ∉ eBase :=
    (Finset.mem_sdiff.mp (hBxyz ▸ Finset.mem_insert_self x {y, z})).2
  have hyNot : y ∉ eBase :=
    (Finset.mem_sdiff.mp (hBxyz ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y {z}))).2
  have hzNot : z ∉ eBase :=
    (Finset.mem_sdiff.mp (hBxyz ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))).2
  have _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rcases exists_injOn_finset_of_card_le eBase (Finset.univ : Finset (Fin k))
      (by simp [heCard, k]) with ⟨idx, _, hidxInj⟩
  let col : Finset (Fin n) → Fin n := fun e =>
    if e = eBase ∨ (x ∈ e ∧ y ∈ e) then ⟨k, by omega⟩
    else if y ∈ e ∧ z ∈ e then ⟨k + 1, by omega⟩
    else if z ∈ e ∧ x ∈ e then ⟨k + 2, by omega⟩
    else if hne : (e ∩ eBase).Nonempty then
      let u := (e ∩ eBase).min' hne
      let sh := if x ∈ e then 0 else if y ∈ e then 1 else 2
      ⟨((idx u).val + sh) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩
    else ⟨0, by omega⟩
  have hcrossVal : ∀ {e : Finset (Fin n)} {u w : Fin n},
      e ≠ eBase → ¬ (x ∈ e ∧ y ∈ e) → ¬ (y ∈ e ∧ z ∈ e) → ¬ (z ∈ e ∧ x ∈ e) →
      u ∈ eBase → (w = x ∨ w = y ∨ w = z) → e = {u, w} →
      (∃ hneA : (e ∩ eBase).Nonempty, (e ∩ eBase).min' hneA = u) →
      (col e).val = ((idx u).val + tripleShift x y w) % k := by
    intro e u w hne hnotXY hnotYZ hnotZX huBase hw heEq ⟨hneA, hminA⟩
    have hnotOr : ¬ (e = eBase ∨ (x ∈ e ∧ y ∈ e)) := not_or.mpr ⟨hne, hnotXY⟩
    have hshEq : (if x ∈ e then 0 else if y ∈ e then 1 else 2) = tripleShift x y w := by
      rw [heEq]
      rcases hw with hwx | hwy | hwz
      · subst w; simp [tripleShift]
      · subst w
        have hxNotUW : x ∉ ({u, y} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hxNot (h ▸ huBase), hxy⟩
        simp [tripleShift, hxNotUW, hxy.symm]
      · subst w
        have hxNotUW : x ∉ ({u, z} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hxNot (h ▸ huBase), hxz⟩
        have hyNotUW : y ∉ ({u, z} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hyNot (h ▸ huBase), hyz⟩
        simp [tripleShift, hxNotUW, hyNotUW, hxz.symm, hyz.symm]
    dsimp only [col]
    rw [ite_false_of hnotOr, ite_false_of hnotYZ, ite_false_of hnotZX, dite_true_of hneA]
    simp only [hminA, hshEq]
  refine ⟨col, ?_⟩
  intro e he f hf hef hinter hcolEq
  have hvalEq : (col e).val = (col f).val := congrArg Fin.val hcolEq
  have hval_cases : ∀ {g : Finset (Fin n)}, g ∈ H.edges →
      ((g = eBase ∨ (x ∈ g ∧ y ∈ g)) ∧ (col g).val = k) ∨
      ((y ∈ g ∧ z ∈ g) ∧ (col g).val = k + 1) ∨
      ((z ∈ g ∧ x ∈ g) ∧ (col g).val = k + 2) ∨
      ((col g).val < k ∧ ∃ u ∈ eBase, ∃ w, (w = x ∨ w = y ∨ w = z) ∧ g = {u, w} ∧
        (col g).val = ((idx u).val + tripleShift x y w) % k) := by
    intro g hg
    by_cases hg0 : g = eBase ∨ (x ∈ g ∧ y ∈ g)
    · exact Or.inl ⟨hg0, by dsimp only [col]; rw [ite_true_of hg0]⟩
    · have hgNe : g ≠ eBase := fun h => hg0 (Or.inl h)
      have hgNotXY : ¬ (x ∈ g ∧ y ∈ g) := fun h => hg0 (Or.inr h)
      by_cases hgYZ : y ∈ g ∧ z ∈ g
      · exact Or.inr (Or.inl ⟨hgYZ, by dsimp only [col]; rw [ite_false_of hg0, ite_true_of hgYZ]⟩)
      · by_cases hgZX : z ∈ g ∧ x ∈ g
        · exact Or.inr (Or.inr (Or.inl
            ⟨hgZX, by dsimp only [col]; rw [ite_false_of hg0, ite_false_of hgYZ, ite_true_of hgZX]⟩))
        · rcases classify_compl_three_edge H heBase hxy hxz hyz hBxyz hnoAll hg hgNe with
            hpair | ⟨_, _, _, u, huB, w, hw, hgEq, hmin⟩
          · exfalso; tauto
          · have hv := hcrossVal hgNe hgNotXY hgYZ hgZX huB hw hgEq hmin
            refine Or.inr (Or.inr (Or.inr ⟨?_, u, huB, w, hw, hgEq, hv⟩))
            rw [hv]
            exact Nat.mod_lt _ (by omega)
  rcases hval_cases he with ⟨he0, hve⟩ | ⟨heYZ, hve⟩ | ⟨heZX, hve⟩ | ⟨hveLt, u, huB, w, hw, heEq, hve⟩ <;>
    rcases hval_cases hf with ⟨hf0, hvf⟩ | ⟨hfYZ, hvf⟩ | ⟨hfZX, hvf⟩ | ⟨hvfLt, v, hvB, w', hw', hfEq, hvf⟩
  · rcases he0 with heEqB | heXY <;> rcases hf0 with hfEqB | hfXY
    · exact hef (heEqB.trans hfEqB.symm)
    · rw [heEqB] at hinter
      exact hnoXYBase ⟨f, hf, hfXY.1, hfXY.2, Finset.inter_comm eBase f ▸ hinter⟩
    · rw [hfEqB] at hinter
      exact hnoXYBase ⟨e, he, heXY.1, heXY.2, hinter⟩
    · exact hef (H.eq_of_mem_edges_of_two_mem he hf hxy heXY.1 heXY.2 hfXY.1 hfXY.2)
  · omega
  · omega
  · omega
  · omega
  · exact hef (H.eq_of_mem_edges_of_two_mem he hf hyz heYZ.1 heYZ.2 hfYZ.1 hfYZ.2)
  · omega
  · omega
  · omega
  · omega
  · exact hef (H.eq_of_mem_edges_of_two_mem he hf hxz.symm heZX.1 heZX.2 hfZX.1 hfZX.2)
  · omega
  · omega
  · omega
  · omega
  · rw [hve, hvf] at hvalEq
    have hneUW : ({u, w} : Finset (Fin n)) ≠ {v, w'} := by
      rw [← heEq, ← hfEq]; exact hef
    have hinterUW : (({u, w} ∩ {v, w'} : Finset (Fin n))).Nonempty := by
      rw [← heEq, ← hfEq]; exact hinter
    exact cyclic_cross_three_ne hk hidxInj hxy hxz hyz hxNot hyNot hzNot
      huB hvB hw hw' hneUW hinterUW hvalEq

private theorem color_compl_three_has_top {n : ℕ} (hn : 6 ≤ n)
    (H : LinearHypergraph n) {eBase : Finset (Fin n)} (heBase : eBase ∈ H.edges)
    (heCard : eBase.card = n - 3)
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hBxyz : Finset.univ \ eBase = {x, y, z})
    (hallThree : ∃ f ∈ H.edges, x ∈ f ∧ y ∈ f ∧ z ∈ f) :
    H.IsEdgeColorable n := by
  let k := n - 3
  have hk : 3 ≤ k := by omega
  have hxNot : x ∉ eBase :=
    (Finset.mem_sdiff.mp (hBxyz ▸ Finset.mem_insert_self x {y, z})).2
  have hyNot : y ∉ eBase :=
    (Finset.mem_sdiff.mp (hBxyz ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y {z}))).2
  have hzNot : z ∉ eBase :=
    (Finset.mem_sdiff.mp (hBxyz ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))).2
  have _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rcases exists_injOn_finset_of_card_le eBase (Finset.univ : Finset (Fin k))
      (by simp [heCard, k]) with ⟨idx, _, hidxInj⟩
  let col : Finset (Fin n) → Fin n := fun e =>
    if e = eBase then ⟨k, by omega⟩
    else if x ∈ e ∧ y ∈ e ∧ z ∈ e then ⟨k + 1, by omega⟩
    else if hne : (e ∩ eBase).Nonempty then
      let u := (e ∩ eBase).min' hne
      let sh := if x ∈ e then 0 else if y ∈ e then 1 else 2
      ⟨((idx u).val + sh) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩
    else ⟨0, by omega⟩
  rcases hallThree with ⟨fTop, hfTop, hxTop, hyTop, hzTop⟩
  have hnoOtherPair : ∀ {e : Finset (Fin n)}, e ∈ H.edges → e ≠ eBase →
      ¬ (x ∈ e ∧ y ∈ e ∧ z ∈ e) →
      ∃ u ∈ eBase, ∃ w, (w = x ∨ w = y ∨ w = z) ∧ e = {u, w} ∧
        (col e).val = ((idx u).val + tripleShift x y w) % k := by
    intro e he hne hnotTop
    have hefTop : e ≠ fTop := fun hEq => hnotTop (hEq ▸ ⟨hxTop, hyTop, hzTop⟩)
    have hnotXY : ¬ (x ∈ e ∧ y ∈ e) := fun h =>
      hefTop (H.eq_of_mem_edges_of_two_mem he hfTop hxy h.1 h.2 hxTop hyTop)
    have hnotYZ : ¬ (y ∈ e ∧ z ∈ e) := fun h =>
      hefTop (H.eq_of_mem_edges_of_two_mem he hfTop hyz h.1 h.2 hyTop hzTop)
    have hnotZX : ¬ (z ∈ e ∧ x ∈ e) := fun h =>
      hefTop (H.eq_of_mem_edges_of_two_mem he hfTop hxz.symm h.1 h.2 hzTop hxTop)
    have hinterLe : (e ∩ eBase).card ≤ 1 := H.inter_card_le_one e he eBase heBase hne
    have hsum := (edge_inter_compl_card_add e eBase).2
    have heB_sub : e ∩ (Finset.univ \ eBase) ⊆ {x, y, z} := by
      rw [hBxyz]; exact Finset.inter_subset_right
    have heB_le_one : (e ∩ (Finset.univ \ eBase)).card ≤ 1 := by
      by_contra hgt
      have hgeTwo : 2 ≤ (e ∩ (Finset.univ \ eBase)).card := by omega
      rcases Finset.exists_subset_card_eq hgeTwo with ⟨P, hPsub, hPcard⟩
      rcases Finset.card_eq_two.mp hPcard with ⟨p, q, hpq, rfl⟩
      have hpT : p ∈ ({x, y, z} : Finset (Fin n)) := heB_sub (hPsub (by simp))
      have hqT : q ∈ ({x, y, z} : Finset (Fin n)) := heB_sub (hPsub (by simp))
      have hpe : p ∈ e := (Finset.mem_inter.mp (hPsub (by simp))).1
      have hqe : q ∈ e := (Finset.mem_inter.mp (hPsub (by simp))).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpT hqT
      rcases hpT with rfl | rfl | rfl <;> rcases hqT with rfl | rfl | rfl
      · exact hpq rfl
      · exact hnotXY ⟨hpe, hqe⟩
      · exact hnotZX ⟨hqe, hpe⟩
      · exact hnotXY ⟨hqe, hpe⟩
      · exact hpq rfl
      · exact hnotYZ ⟨hpe, hqe⟩
      · exact hnotZX ⟨hpe, hqe⟩
      · exact hnotYZ ⟨hqe, hpe⟩
      · exact hpq rfl
    have heGeTwo : 2 ≤ e.card := H.card_ge_two e he
    have hcardA : (e ∩ eBase).card = 1 := by omega
    have hcardB : (e ∩ (Finset.univ \ eBase)).card = 1 := by omega
    rcases cross_pair_decomposition hcardA hcardB with ⟨u, huBase, w, hwB, heEq, hneA, hminA⟩
    rw [hBxyz, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwB
    have hshEq : (if x ∈ e then 0 else if y ∈ e then 1 else 2) = tripleShift x y w := by
      rw [heEq]
      rcases hwB with hwx | hwy | hwz
      · subst w; simp [tripleShift]
      · subst w
        have hxNotUW : x ∉ ({u, y} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hxNot (h ▸ huBase), hxy⟩
        simp [tripleShift, hxNotUW, hxy.symm]
      · subst w
        have hxNotUW : x ∉ ({u, z} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hxNot (h ▸ huBase), hxz⟩
        have hyNotUW : y ∉ ({u, z} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hyNot (h ▸ huBase), hyz⟩
        simp [tripleShift, hxNotUW, hyNotUW, hxz.symm, hyz.symm]
    refine ⟨u, huBase, w, hwB, heEq, ?_⟩
    dsimp only [col]
    rw [ite_false_of hne, ite_false_of hnotTop, dite_true_of hneA]
    simp only [hminA, hshEq]
  refine ⟨col, ?_⟩
  intro e he f hf hef hinter hcolEq
  have hvalEq : (col e).val = (col f).val := congrArg Fin.val hcolEq
  by_cases heB : e = eBase
  · have hve : (col e).val = k := by dsimp only [col]; rw [ite_true_of heB]
    by_cases hfB : f = eBase
    · exact hef (heB.trans hfB.symm)
    · by_cases hfT : x ∈ f ∧ y ∈ f ∧ z ∈ f
      · have hvf : (col f).val = k + 1 := by dsimp only [col]; rw [ite_false_of hfB, ite_true_of hfT]
        omega
      · rcases hnoOtherPair hf hfB hfT with ⟨v, _, w', _, _, hvf⟩
        have : ((idx v).val + tripleShift x y w') % k < k := Nat.mod_lt _ (by omega)
        omega
  · by_cases hfB : f = eBase
    · have hvf : (col f).val = k := by dsimp only [col]; rw [ite_true_of hfB]
      by_cases heT : x ∈ e ∧ y ∈ e ∧ z ∈ e
      · have hve : (col e).val = k + 1 := by dsimp only [col]; rw [ite_false_of heB, ite_true_of heT]
        omega
      · rcases hnoOtherPair he heB heT with ⟨u, _, w, _, _, hve⟩
        have : ((idx u).val + tripleShift x y w) % k < k := Nat.mod_lt _ (by omega)
        omega
    · by_cases heT : x ∈ e ∧ y ∈ e ∧ z ∈ e
      · have hve : (col e).val = k + 1 := by dsimp only [col]; rw [ite_false_of heB, ite_true_of heT]
        by_cases hfT : x ∈ f ∧ y ∈ f ∧ z ∈ f
        · exact hef (H.eq_of_mem_edges_of_two_mem he hf hxy heT.1 heT.2.1 hfT.1 hfT.2.1)
        · rcases hnoOtherPair hf hfB hfT with ⟨v, _, w', _, _, hvf⟩
          have : ((idx v).val + tripleShift x y w') % k < k := Nat.mod_lt _ (by omega)
          omega
      · by_cases hfT : x ∈ f ∧ y ∈ f ∧ z ∈ f
        · have hvf : (col f).val = k + 1 := by dsimp only [col]; rw [ite_false_of hfB, ite_true_of hfT]
          rcases hnoOtherPair he heB heT with ⟨u, _, w, _, _, hve⟩
          have : ((idx u).val + tripleShift x y w) % k < k := Nat.mod_lt _ (by omega)
          omega
        · rcases hnoOtherPair he heB heT with ⟨u, huB, w, hw, heEq, hve⟩
          rcases hnoOtherPair hf hfB hfT with ⟨v, hvB, w', hw', hfEq, hvf⟩
          rw [hve, hvf] at hvalEq
          have hneUW : ({u, w} : Finset (Fin n)) ≠ {v, w'} := by
            rw [← heEq, ← hfEq]; exact hef
          have hinterUW : (({u, w} ∩ {v, w'} : Finset (Fin n))).Nonempty := by
            rw [← heEq, ← hfEq]; exact hinter
          exact cyclic_cross_three_ne hk hidxInj hxy hxz hyz hxNot hyNot hzNot
            huB hvB hw hw' hneUW hinterUW hvalEq

private theorem color_compl_three_all_threeEdges {n : ℕ} (hn : 6 ≤ n)
    (H : LinearHypergraph n) {eBase : Finset (Fin n)} (heBase : eBase ∈ H.edges)
    (heCard : eBase.card = n - 3)
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hBxyz : Finset.univ \ eBase = {x, y, z})
    (hnoAll : ∀ f ∈ H.edges, ¬ (x ∈ f ∧ y ∈ f ∧ z ∈ f))
    (hhitXY : ∃ f ∈ H.edges, x ∈ f ∧ y ∈ f ∧ (f ∩ eBase).Nonempty)
    (hhitYZ : ∃ f ∈ H.edges, y ∈ f ∧ z ∈ f ∧ (f ∩ eBase).Nonempty) :
    H.IsEdgeColorable n := by
  let k := n - 3
  have hk : 3 ≤ k := by omega
  have hxNot : x ∉ eBase :=
    (Finset.mem_sdiff.mp (hBxyz ▸ Finset.mem_insert_self x {y, z})).2
  have hyNot : y ∉ eBase :=
    (Finset.mem_sdiff.mp (hBxyz ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y {z}))).2
  have hzNot : z ∉ eBase :=
    (Finset.mem_sdiff.mp (hBxyz ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))).2
  have _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  rcases hhitXY with ⟨eXY, heXY_mem, hxXY, hyXY, ua, huaInter⟩
  rcases hhitYZ with ⟨eYZ, heYZ_mem, hyYZ, hzYZ, ub, hubInter⟩
  have huaBase : ua ∈ eBase := (Finset.mem_inter.mp huaInter).2
  have huaInXY : ua ∈ eXY := (Finset.mem_inter.mp huaInter).1
  have hubBase : ub ∈ eBase := (Finset.mem_inter.mp hubInter).2
  have hubInYZ : ub ∈ eYZ := (Finset.mem_inter.mp hubInter).1
  -- Exact shapes `eXY = {ua, x, y}` and `eYZ = {ub, y, z}`.
  have hthree_shape : ∀ {f : Finset (Fin n)} {p q r u0 : Fin n},
      f ∈ H.edges → p ∈ f → q ∈ f → r ∉ f →
      Finset.univ \ eBase = {p, q, r} → u0 ∈ f ∩ eBase →
      f = {u0, p, q} := by
    intro f p q r u0 hf hp hq hrNot hBperm hu0Inter
    have hneB : f ≠ eBase := fun h =>
      (Finset.mem_sdiff.mp (hBperm ▸ Finset.mem_insert_self p {q, r})).2 (h ▸ hp)
    have hinterLe : (f ∩ eBase).card ≤ 1 := H.inter_card_le_one f hf eBase heBase hneB
    have hA : f ∩ eBase = {u0} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu0Inter)
        (by simpa using hinterLe)).symm
    have hBpart : f ∩ (Finset.univ \ eBase) = {p, q} := by
      ext v
      simp only [hBperm, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvf, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hrNot hvf)
      · rintro (rfl | rfl)
        · exact ⟨hp, Or.inl rfl⟩
        · exact ⟨hq, Or.inr (Or.inl rfl)⟩
    rw [(edge_inter_compl_card_add f eBase).1, hA, hBpart]
    ext v; simp; tauto
  have hzNotXY : z ∉ eXY := fun hz => hnoAll eXY heXY_mem ⟨hxXY, hyXY, hz⟩
  have hxNotYZ : x ∉ eYZ := fun hx => hnoAll eYZ heYZ_mem ⟨hx, hyYZ, hzYZ⟩
  have heXY_eq : eXY = {ua, x, y} :=
    hthree_shape heXY_mem hxXY hyXY hzNotXY hBxyz huaInter
  have heYZ_eq : eYZ = {ub, y, z} := by
    have hBperm : Finset.univ \ eBase = {y, z, x} := by
      rw [hBxyz]; ext v; simp; tauto
    exact hthree_shape heYZ_mem hyYZ hzYZ hxNotYZ hBperm hubInter
  -- Choose `uAlt ∈ eBase \ {ua, ub}` (nonempty since `eBase.card = k ≥ 3`).
  have hlt_card : ({ua, ub} : Finset (Fin n)).card < eBase.card := by
    have hle2 : ({ua, ub} : Finset (Fin n)).card ≤ 2 := Finset.card_insert_le ua {ub}
    omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt_card with ⟨uAlt, huAltBase, huAltNot⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huAltNot
  rcases huAltNot with ⟨huAlt_ne_ua, huAlt_ne_ub⟩
  -- Build `idx : Fin n → Fin k` injective on `eBase` with `idx ua = 0` and `idx uAlt = 1`.
  let zeroK : Fin k := ⟨0, by omega⟩
  let oneK : Fin k := ⟨1, by omega⟩
  let sRest : Finset (Fin n) := (eBase.erase ua).erase uAlt
  let tRest : Finset (Fin k) := ((Finset.univ : Finset (Fin k)).erase zeroK).erase oneK
  have hsRestCard : sRest.card = k - 2 := by
    have huAltMemErase : uAlt ∈ eBase.erase ua :=
      Finset.mem_erase.mpr ⟨huAlt_ne_ua, huAltBase⟩
    dsimp [sRest]
    rw [Finset.card_erase_of_mem huAltMemErase, Finset.card_erase_of_mem huaBase, heCard]
    omega
  have htRestCard : tRest.card = k - 2 := by
    have honeMemErase : oneK ∈ (Finset.univ : Finset (Fin k)).erase zeroK := by
      rw [Finset.mem_erase]
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp [oneK, zeroK] at this; omega,
        Finset.mem_univ _⟩
    dsimp [tRest]
    rw [Finset.card_erase_of_mem honeMemErase, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    omega
  rcases exists_injOn_finset_of_card_le sRest tRest (by omega) with
    ⟨idxRest, hidxRestMem, hidxRestInj⟩
  let idx : Fin n → Fin k := fun u =>
    if u = ua then zeroK else if u = uAlt then oneK else idxRest u
  have hidx_ua : (idx ua).val = 0 := by simp [idx, zeroK]
  have hidx_uAlt : (idx uAlt).val = 1 := by simp [idx, huAlt_ne_ua, oneK]
  have hidxRest_gt : ∀ {u : Fin n}, u ∈ eBase → u ≠ ua → u ≠ uAlt → 2 ≤ (idxRest u).val := by
    intro u hu hneA hneAlt
    have huS : u ∈ sRest :=
      Finset.mem_erase.mpr ⟨hneAlt, Finset.mem_erase.mpr ⟨hneA, hu⟩⟩
    have hmT := hidxRestMem u huS
    simp only [tRest, Finset.mem_erase, Finset.mem_univ, and_true] at hmT
    have hne1 : (idxRest u).val ≠ 1 := fun h => hmT.1 (Fin.ext h)
    have hne0 : (idxRest u).val ≠ 0 := fun h => hmT.2 (Fin.ext h)
    omega
  have hidxInj : Set.InjOn idx (eBase : Set (Fin n)) := by
    intro u hu v hv hEq
    have hvEq : (idx u).val = (idx v).val := congrArg Fin.val hEq
    by_cases huA : u = ua <;> by_cases hvA : v = ua
    · exact huA.trans hvA.symm
    · subst huA
      by_cases hvAlt : v = uAlt
      · subst hvAlt; rw [hidx_ua, hidx_uAlt] at hvEq; omega
      · have := hidxRest_gt hv hvA hvAlt
        simp only [idx, ↓reduceIte, hvA, hvAlt, zeroK] at hvEq; omega
    · subst hvA
      by_cases huAlt : u = uAlt
      · subst huAlt; rw [hidx_uAlt, hidx_ua] at hvEq; omega
      · have := hidxRest_gt hu huA huAlt
        simp only [idx, ↓reduceIte, huA, huAlt, zeroK] at hvEq; omega
    · by_cases huAlt : u = uAlt <;> by_cases hvAlt : v = uAlt
      · exact huAlt.trans hvAlt.symm
      · subst huAlt
        have := hidxRest_gt hv hvA hvAlt
        simp only [idx, ↓reduceIte, huA, hvA, hvAlt, oneK] at hvEq; omega
      · subst hvAlt
        have := hidxRest_gt hu huA huAlt
        simp only [idx, ↓reduceIte, huA, huAlt, hvA, oneK] at hvEq; omega
      · simp only [idx, huA, huAlt, hvA, hvAlt, ↓reduceIte] at hEq
        exact hidxRestInj
          (Finset.mem_erase.mpr ⟨huAlt, Finset.mem_erase.mpr ⟨huA, hu⟩⟩)
          (Finset.mem_erase.mpr ⟨hvAlt, Finset.mem_erase.mpr ⟨hvA, hv⟩⟩) hEq
  -- Defect-shifted `n`-coloring:
  let col : Finset (Fin n) → Fin n := fun e =>
    if e = eBase then ⟨k + 2, by omega⟩
    else if z ∈ e ∧ x ∈ e then ⟨k + 1, by omega⟩
    else if (y ∈ e ∧ z ∈ e) ∨ e = {uAlt, x} then ⟨k, by omega⟩
    else if x ∈ e ∧ y ∈ e then ⟨1, by omega⟩
    else if hne : (e ∩ eBase).Nonempty then
      let u := (e ∩ eBase).min' hne
      let sh := if x ∈ e then 0 else if y ∈ e then 1 else 2
      ⟨((idx u).val + sh) % k, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)⟩
    else ⟨0, by omega⟩
  have hstate : ∀ {g : Finset (Fin n)}, g ∈ H.edges →
      (g = eBase ∧ (col g).val = k + 2) ∨
      ((z ∈ g ∧ x ∈ g) ∧ (col g).val = k + 1) ∨
      ((g = eYZ ∨ g = {uAlt, x}) ∧ (col g).val = k) ∨
      (g = eXY ∧ (col g).val = 1) ∨
      ((col g).val < k ∧ g ≠ {uAlt, x} ∧ ∃ u ∈ eBase, ∃ w,
        (w = x ∨ w = y ∨ w = z) ∧ g = {u, w} ∧
        (col g).val = ((idx u).val + tripleShift x y w) % k) := by
    intro g hg
    by_cases hgB : g = eBase
    · exact Or.inl ⟨hgB, by dsimp only [col]; rw [ite_true_of hgB]⟩
    · by_cases hgZX : z ∈ g ∧ x ∈ g
      · exact Or.inr (Or.inl ⟨hgZX, by dsimp only [col]; rw [ite_false_of hgB, ite_true_of hgZX]⟩)
      · by_cases hgK : (y ∈ g ∧ z ∈ g) ∨ g = {uAlt, x}
        · refine Or.inr (Or.inr (Or.inl
            ⟨?_, by dsimp only [col]; rw [ite_false_of hgB, ite_false_of hgZX, ite_true_of hgK]⟩))
          rcases hgK with hgYZ | hgEq
          · exact Or.inl (H.eq_of_mem_edges_of_two_mem hg heYZ_mem hyz hgYZ.1 hgYZ.2 hyYZ hzYZ)
          · exact Or.inr hgEq
        · have hnotYZ : ¬ (y ∈ g ∧ z ∈ g) := fun h => hgK (Or.inl h)
          have hneAltX : g ≠ {uAlt, x} := fun h => hgK (Or.inr h)
          by_cases hgXY : x ∈ g ∧ y ∈ g
          · refine Or.inr (Or.inr (Or.inr (Or.inl
              ⟨?_, by dsimp only [col]; rw [ite_false_of hgB, ite_false_of hgZX, ite_false_of hgK, ite_true_of hgXY]⟩)))
            exact H.eq_of_mem_edges_of_two_mem hg heXY_mem hxy hgXY.1 hgXY.2 hxXY hyXY
          · rcases classify_compl_three_edge H heBase hxy hxz hyz hBxyz hnoAll hg hgB with
              hpair | ⟨_, _, _, u, huB, w, hw, hgEq, hneA, hminA⟩
            · exfalso; tauto
            · have hshEq : (if x ∈ g then 0 else if y ∈ g then 1 else 2) =
                  tripleShift x y w := by
                rw [hgEq]
                rcases hw with hwx | hwy | hwz
                · subst w; simp [tripleShift]
                · subst w
                  have hxNotUW : x ∉ ({u, y} : Finset (Fin n)) := by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h => hxNot (h ▸ huB), hxy⟩
                  simp [tripleShift, hxNotUW, hxy.symm]
                · subst w
                  have hxNotUW : x ∉ ({u, z} : Finset (Fin n)) := by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h => hxNot (h ▸ huB), hxz⟩
                  have hyNotUW : y ∉ ({u, z} : Finset (Fin n)) := by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h => hyNot (h ▸ huB), hyz⟩
                  simp [tripleShift, hxNotUW, hyNotUW, hxz.symm, hyz.symm]
              have hv : (col g).val = ((idx u).val + tripleShift x y w) % k := by
                dsimp only [col]
                rw [ite_false_of hgB, ite_false_of hgZX, ite_false_of hgK, ite_false_of hgXY, dite_true_of hneA]
                simp only [hminA, hshEq]
              refine Or.inr (Or.inr (Or.inr (Or.inr
                ⟨by rw [hv]; exact Nat.mod_lt _ (by omega), hneAltX, u, huB, w, hw, hgEq, hv⟩)))
  -- Helper: `eXY = {ua, x, y}` cannot intersect a remaining cross-pair `{u, w}` of color `1`.
  have hXY_cross : ∀ {g : Finset (Fin n)} {u w : Fin n},
      g ∈ H.edges → g ≠ {uAlt, x} → u ∈ eBase → (w = x ∨ w = y ∨ w = z) →
      g = {u, w} → (eXY ∩ g).Nonempty →
      ((idx u).val + tripleShift x y w) % k ≠ 1 := by
    intro g u w hg hneAltX huB hw hgEq hinterG hmod1
    rcases hw with hwx | hwy | hwz
    · subst w
      simp only [tripleShift, ↓reduceIte, Nat.add_zero] at hmod1
      rw [Nat.mod_eq_of_lt (idx u).isLt] at hmod1
      have huEqAlt : u = uAlt := hidxInj huB huAltBase (Fin.ext (hmod1.trans hidx_uAlt.symm))
      exact hneAltX (hgEq.trans (by rw [huEqAlt]))
    · subst w
      have hsh1 : tripleShift x y y = 1 := by simp [tripleShift, hxy.symm]
      rw [hsh1] at hmod1
      have hmod1' : ((idx u).val + 1) % k = (0 + 1) % k :=
        hmod1.trans (Nat.mod_eq_of_lt (a := 1) (b := k) (by omega)).symm
      have huVal0 : (idx u).val = 0 :=
        (mod_add_cancel_both (idx u).isLt (by omega)
          (s := 1) (t := 1) (by omega) (by omega)).1 hmod1'
      have huEqA : u = ua := hidxInj huB huaBase (Fin.ext (huVal0.trans hidx_ua.symm))
      have hua_ne_y : ua ≠ y := fun h => hyNot (h ▸ huaBase)
      have hua_in_g : ua ∈ g := by rw [hgEq, huEqA]; simp
      have hy_in_g : y ∈ g := by rw [hgEq]; simp
      have hgEqXY : g = eXY :=
        H.eq_of_mem_edges_of_two_mem hg heXY_mem hua_ne_y hua_in_g hy_in_g huaInXY hyXY
      have hxInG : x ∈ g := hgEqXY ▸ hxXY
      rw [hgEq] at hxInG
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxInG
      rcases hxInG with hxu | hxy'
      · exact hxNot (hxu ▸ huB)
      · exact hxy hxy'
    · subst w
      rcases hinterG with ⟨p, hp⟩
      rw [heXY_eq, hgEq, Finset.mem_inter] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      have huEqA : u = ua := by
        rcases hp.1 with rfl | rfl | rfl <;> rcases hp.2 with h1 | h2
        · exact h1.symm
        · exact False.elim (hzNot (h2 ▸ huaBase))
        · exact False.elim (hxNot (h1 ▸ huB))
        · exact False.elim (hxz h2)
        · exact False.elim (hyNot (h1 ▸ huB))
        · exact False.elim (hyz h2)
      subst huEqA
      have hsh2 : tripleShift x y z = 2 := by simp [tripleShift, hxz.symm, hyz.symm]
      rw [hsh2, hidx_ua, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hmod1
      omega
  have hdisj_YZ_altX : ¬ (eYZ ∩ {uAlt, x}).Nonempty := by
    rintro ⟨p, hp⟩
    rw [heYZ_eq, Finset.mem_inter] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp.2 with rfl | rfl
    · rcases hp.1 with h1 | h2 | h3
      · exact huAlt_ne_ub h1
      · exact hyNot (h2 ▸ huAltBase)
      · exact hzNot (h3 ▸ huAltBase)
    · rcases hp.1 with h1 | h2 | h3
      · exact hxNot (h1 ▸ hubBase)
      · exact hxy h2
      · exact hxz h3
  refine ⟨col, ?_⟩
  intro e he f hf hef hinter hcolEq
  have hvalEq : (col e).val = (col f).val := congrArg Fin.val hcolEq
  rcases hstate he with ⟨he0, hve⟩ | ⟨heZX, hve⟩ | ⟨heK, hve⟩ | ⟨heXY', hve⟩ |
      ⟨hveLt, hneAltXe, u, huB, w, hw, heEq, hve⟩ <;>
    rcases hstate hf with ⟨hf0, hvf⟩ | ⟨hfZX, hvf⟩ | ⟨hfK, hvf⟩ | ⟨hfXY', hvf⟩ |
      ⟨hvfLt, hneAltXf, v, hvB, w', hw', hfEq, hvf⟩
  · exact hef (he0.trans hf0.symm)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact hef (H.eq_of_mem_edges_of_two_mem he hf hxz.symm heZX.1 heZX.2 hfZX.1 hfZX.2)
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases heK with heEqYZ | heEqAlt <;> rcases hfK with hfEqYZ | hfEqAlt
    · exact hef (heEqYZ.trans hfEqYZ.symm)
    · rw [heEqYZ, hfEqAlt] at hinter
      exact hdisj_YZ_altX hinter
    · rw [heEqAlt, hfEqYZ] at hinter
      exact hdisj_YZ_altX (Finset.inter_comm eYZ _ ▸ hinter)
    · exact hef (heEqAlt.trans hfEqAlt.symm)
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact hef (heXY'.trans hfXY'.symm)
  · rw [hve, hvf] at hvalEq
    rw [heXY'] at hinter
    exact hXY_cross hf hneAltXf hvB hw' hfEq hinter hvalEq.symm
  · omega
  · omega
  · omega
  · rw [hve, hvf] at hvalEq
    rw [hfXY'] at hinter
    exact hXY_cross he hneAltXe huB hw heEq (Finset.inter_comm eXY e ▸ hinter) hvalEq
  · rw [hve, hvf] at hvalEq
    have hneUW : ({u, w} : Finset (Fin n)) ≠ {v, w'} := by
      rw [← heEq, ← hfEq]; exact hef
    have hinterUW : (({u, w} ∩ {v, w'} : Finset (Fin n))).Nonempty := by
      rw [← heEq, ← hfEq]; exact hinter
    exact cyclic_cross_three_ne hk hidxInj hxy hxz hyz hxNot hyNot hzNot
      huB hvB hw hw' hneUW hinterUW hvalEq

/-- **Codimension-Three Large-Edge Coloring Theorem**: every linear hypergraph on `Fin n` (`6 ≤ n`)
containing an edge `eBase ∈ H.edges` of cardinality at least `n - 3` admits a proper
`n`-edge-coloring. -/
theorem isEdgeColorable_of_exists_edge_card_ge_sub_three {n : ℕ} (hn : 6 ≤ n)
    (H : LinearHypergraph n) {eBase : Finset (Fin n)} (heBase : eBase ∈ H.edges)
    (hcard : n - 3 ≤ eBase.card) :
    H.IsEdgeColorable n := by
  by_cases hgeSubTwo : n - 2 ≤ eBase.card
  · exact H.isEdgeColorable_of_exists_edge_card_ge_sub_two (by omega) heBase hgeSubTwo
  have heCard : eBase.card = n - 3 := by omega
  have hBcard : (Finset.univ \ eBase).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ eBase), Finset.card_univ, Fintype.card_fin,
      heCard]
    omega
  rcases Finset.card_eq_three.mp hBcard with ⟨x, y, z, hxy, hxz, hyz, hBxyz⟩
  by_cases hallThree : ∃ f ∈ H.edges, x ∈ f ∧ y ∈ f ∧ z ∈ f
  · exact color_compl_three_has_top hn H heBase heCard hxy hxz hyz hBxyz hallThree
  have hnoAll : ∀ f ∈ H.edges, ¬ (x ∈ f ∧ y ∈ f ∧ z ∈ f) := fun f hf hxyz =>
    hallThree ⟨f, hf, hxyz⟩
  by_cases hhitXY : ∃ f ∈ H.edges, x ∈ f ∧ y ∈ f ∧ (f ∩ eBase).Nonempty
  · by_cases hhitYZ : ∃ f ∈ H.edges, y ∈ f ∧ z ∈ f ∧ (f ∩ eBase).Nonempty
    · by_cases hhitZX : ∃ f ∈ H.edges, z ∈ f ∧ x ∈ f ∧ (f ∩ eBase).Nonempty
      · exact color_compl_three_all_threeEdges hn H heBase heCard hxy hxz hyz hBxyz hnoAll
          hhitXY hhitYZ
      · have hByzx : Finset.univ \ eBase = {z, x, y} := by
          rw [hBxyz]; ext v; simp; tauto
        exact color_compl_three_no_threeEdge_xy hn H heBase heCard hxz.symm hyz.symm hxy
          hByzx (fun f hf ⟨hz, hx, hy⟩ => hnoAll f hf ⟨hx, hy, hz⟩) hhitZX
    · have hByzx : Finset.univ \ eBase = {y, z, x} := by
        rw [hBxyz]; ext v; simp; tauto
      exact color_compl_three_no_threeEdge_xy hn H heBase heCard hyz hxy.symm hxz.symm
        hByzx (fun f hf ⟨hy, hz, hx⟩ => hnoAll f hf ⟨hx, hy, hz⟩) hhitYZ
  · exact color_compl_three_no_threeEdge_xy hn H heBase heCard hxy hxz hyz
      hBxyz hnoAll hhitXY

end LinearHypergraph

/-! ## Search-Free Solution up to Order Six and Strictly Smaller Core Remainder -/

/-- Equal-cardinality intersecting degree of `e` inside an edge subcollection `C`. -/
def sameCardDegreeIn {n : ℕ} (C : Finset (Finset (Fin n))) (e : Finset (Fin n)) : ℕ :=
  (C.filter (fun f => f ≠ e ∧ (e ∩ f).Nonempty ∧ f.card = e.card)).card

/-- **Unconditional Search-Free Solution of the Erdős–Faber–Lovász Conjecture for `1 ≤ n ≤ 6`**:
for `n ≤ 5` this follows from `erdosFaberLovasz_holds_up_to_five`, while for `n = 6` any linear
hypergraph either has all edges of size `2` (`isEdgeColorable_of_forall_card_eq_two`) or contains
an edge of size `≥ 3 = 6 - 3` (`isEdgeColorable_of_exists_edge_card_ge_sub_three`). -/
theorem erdosFaberLovasz_holds_up_to_six {n : ℕ} (hn1 : 1 ≤ n) (hn6 : n ≤ 6) :
    ∀ H : LinearHypergraph n, H.IsEdgeColorable n := by
  by_cases hn5 : n ≤ 5
  · exact erdosFaberLovasz_holds_up_to_five hn1 hn5
  · have hnEq : n = 6 := by omega
    subst hnEq
    intro H
    by_cases hlarge : ∃ e ∈ H.edges, 3 ≤ e.card
    · rcases hlarge with ⟨eBase, heBase, hcard⟩
      exact H.isEdgeColorable_of_exists_edge_card_ge_sub_three (by decide) heBase (by omega)
    · push Not at hlarge
      refine H.isEdgeColorable_of_forall_card_eq_two (by decide) fun e he => ?_
      have hge := H.card_ge_two e he
      have hlt := hlarge e he
      omega

/-- Unconditional verification of `CliqueUnionColorableAt n` for all orders `1 ≤ n ≤ 6`. -/
theorem cliqueUnionColorableAt_up_to_six {n : ℕ} (hn1 : 1 ≤ n) (hn6 : n ≤ 6) :
    CliqueUnionColorableAt n :=
  (cliqueUnionColorableAt_iff_linearHypergraphEdgeColorable hn1).mpr
    (erdosFaberLovasz_holds_up_to_six hn1 hn6)

namespace LinearHypergraph

/-- **Strictly Reduced Counterexample-Core Predicate** sharpening Kirchweger–Peitl–Szeider
(*SAT 2023*, §3.4 & Corollary 10): a linear space `H` on `Fin n` carries a core `C ⊆ H.edges`
satisfying:
1. `n + 3 ≤ C.card` (versus `n + 1` from minimum degree `≥ n` alone);
2. `∀ e ∈ C, n ≤ (edgeNeighborsIn C e).card`;
3. `∀ e ∈ H.edges, 2 ≤ e.card ∧ e.card ≤ n - 4` (codimension-four exclusion of all edges of size
   `n - 3, n - 2, n - 1, n`);
4. `∃ e ∈ C, 3 ≤ e.card` (non-`2`-uniformity);
5. `∃ e ∈ C, e.card * e.card ≤ n ∧ e.card * e.card ≤ sameCardDegreeIn C e` (small-edge equal-size
   concentration);
6. `(n ≤ 8 → ∃ e ∈ C, e.card = 2)` (Chang–Lawler exclusion of `(≥ 3)`-uniform cores for `n ≤ 8`);
7. `∀ e ∈ H.edges, e ∉ C → e.card = 2`. -/
def IsStrictlyReducedCore {n : ℕ} (H : LinearHypergraph n) : Prop :=
  H.IsLinearSpace ∧
    (∀ e ∈ H.edges, 2 ≤ e.card ∧ e.card ≤ n - 4) ∧
    ∃ C : Finset (Finset (Fin n)),
      C ⊆ H.edges ∧
      n + 3 ≤ C.card ∧
      (∀ e ∈ C, n ≤ (edgeNeighborsIn C e).card) ∧
      (∃ e ∈ C, 3 ≤ e.card) ∧
      (∃ e ∈ C, e.card * e.card ≤ n ∧ e.card * e.card ≤ sameCardDegreeIn C e) ∧
      (n ≤ 8 → ∃ e ∈ C, e.card = 2) ∧
      (∀ e ∈ H.edges, e ∉ C → e.card = 2)

/-- **Strictly Reduced Critical-Core Equivalence (`n ≥ 7`)**: at every order `n ≥ 7`,
`n`-edge-colorability of all linear hypergraphs on `Fin n` is equivalent to `n`-edge-colorability
of strictly reduced linear spaces (`IsStrictlyReducedCore`). -/
theorem linearHypergraphEdgeColorable_iff_strictlyReducedCore {n : ℕ} (hn7 : 7 ≤ n) :
    (∀ H : LinearHypergraph n, H.IsEdgeColorable n) ↔
      (∀ H : LinearHypergraph n, H.IsStrictlyReducedCore → H.IsEdgeColorable n) := by
  have hn1 : 1 ≤ n := by omega
  have hn6 : 6 ≤ n := by omega
  constructor
  · intro hall H _
    exact hall H
  · intro hstrict H
    by_contra hnot
    rcases exists_minimal_nonColorable_core hn1 H.edges hnot with ⟨C, hCH, _, hCnot, hCdeg⟩
    have hCge : ∀ e ∈ C, 2 ≤ e.card := fun e he => H.card_ge_two e (hCH he)
    have hCinter : ∀ e ∈ C, ∀ f ∈ C, e ≠ f → (e ∩ f).card ≤ 1 :=
      fun e he f hf hef => H.inter_card_le_one e (hCH he) f (hCH hf) hef
    let Hsub : LinearHypergraph n := ⟨C, hCge, hCinter⟩
    let Hcore : LinearHypergraph n := linearSpaceCompletionOfEdges C hCge hCinter
    have hCHcore : C ⊆ Hcore.edges := subset_linearSpaceCompletionOfEdges C hCge hCinter
    have hHsub_not : ¬ Hsub.IsEdgeColorable n := hCnot
    -- 1. Core size `n + 3 ≤ C.card`.
    have hcardGe : n + 3 ≤ C.card :=
      critical_core_card_ge_add_three (by omega) Hcore hCHcore hCnot hCdeg
    -- 2. Every edge of `C` (and hence every edge of `Hcore`) has `2 ≤ |e| ≤ n - 4`.
    have hC_le_sub_four : ∀ e ∈ C, e.card ≤ n - 4 := by
      intro e he
      by_contra hgt
      exact hHsub_not
        (Hsub.isEdgeColorable_of_exists_edge_card_ge_sub_three hn6 he (by omega))
    have hHcore_bounds : ∀ e ∈ Hcore.edges, 2 ≤ e.card ∧ e.card ≤ n - 4 := by
      intro e he
      refine ⟨Hcore.card_ge_two e he, ?_⟩
      by_cases heC : e ∈ C
      · exact hC_le_sub_four e heC
      · have htwo := card_eq_two_of_notMem_linearSpaceCompletionOfEdges C hCge hCinter he heC
        omega
    -- 3. `C` contains at least one `(≥ 3)`-edge.
    have hexThree : ∃ e ∈ C, 3 ≤ e.card := by
      by_contra hnoThree
      push Not at hnoThree
      apply hHsub_not
      refine Hsub.isEdgeColorable_of_forall_card_eq_two hn1 fun e he => ?_
      have hge := hCge e he
      have hlt := hnoThree e he
      omega
    -- 4. Small-edge equal-cardinality concentration in `C`.
    have hexSmall : ∃ e ∈ C, e.card * e.card ≤ n ∧ e.card * e.card ≤ sameCardDegreeIn C e := by
      by_contra hnoSmall
      push Not at hnoSmall
      apply hHsub_not
      refine Hsub.isEdgeColorable_of_sameCardDegree_lt_sq hn1 fun e he hsq => ?_
      have hsameEq : Hsub.sameCardDegree e = sameCardDegreeIn C e := rfl
      rw [hsameEq]
      exact hnoSmall e he hsq
    -- 5. For `n ≤ 8`, `C` contains a `2`-edge.
    have hexTwoLeEight : n ≤ 8 → ∃ e ∈ C, e.card = 2 := by
      intro hn8
      by_contra hnoTwo
      push Not at hnoTwo
      apply hHsub_not
      refine Hsub.isEdgeColorable_threePlus_up_to_eight hn1 hn8 fun e he => ?_
      have hge := hCge e he
      have hne2 := hnoTwo e he
      omega
    have hHcore_strict : Hcore.IsStrictlyReducedCore :=
      ⟨isLinearSpace_linearSpaceCompletionOfEdges C hCge hCinter,
       hHcore_bounds,
       C, hCHcore, hcardGe, hCdeg, hexThree, hexSmall, hexTwoLeEight,
       fun e he heNotC => card_eq_two_of_notMem_linearSpaceCompletionOfEdges C hCge hCinter he heNotC⟩
    exact hCnot (isEdgeColorableOn_subset hCHcore (hstrict Hcore hHcore_strict))

/-- Explicit strictly-reduced non-`n`-colorable core extraction for any non-`n`-colorable linear
hypergraph at order `n ≥ 7`. -/
theorem exists_strictlyReduced_nonColorable_core {n : ℕ} (hn7 : 7 ≤ n)
    {H : LinearHypergraph n} (hnot : ¬ H.IsEdgeColorable n) :
    ∃ (Hcore : LinearHypergraph n) (C : Finset (Finset (Fin n))),
      Hcore.IsLinearSpace ∧
      (∀ e ∈ Hcore.edges, 2 ≤ e.card ∧ e.card ≤ n - 4) ∧
      C ⊆ Hcore.edges ∧
      n + 3 ≤ C.card ∧
      C.card ≤ n.choose 2 ∧
      ¬ IsEdgeColorableOn C n ∧
      (∀ e ∈ C, n ≤ (edgeNeighborsIn C e).card) ∧
      (∃ e ∈ C, 3 ≤ e.card) ∧
      (∃ e ∈ C, e.card * e.card ≤ n ∧ e.card * e.card ≤ sameCardDegreeIn C e) ∧
      (n ≤ 8 → ∃ e ∈ C, e.card = 2) ∧
      (∀ e ∈ Hcore.edges, e ∉ C → e.card = 2) := by
  have hn1 : 1 ≤ n := by omega
  have hn6 : 6 ≤ n := by omega
  rcases exists_minimal_nonColorable_core hn1 H.edges hnot with ⟨C, hCH, _, hCnot, hCdeg⟩
  have hCge : ∀ e ∈ C, 2 ≤ e.card := fun e he => H.card_ge_two e (hCH he)
  have hCinter : ∀ e ∈ C, ∀ f ∈ C, e ≠ f → (e ∩ f).card ≤ 1 :=
    fun e he f hf hef => H.inter_card_le_one e (hCH he) f (hCH hf) hef
  let Hsub : LinearHypergraph n := ⟨C, hCge, hCinter⟩
  let Hcore : LinearHypergraph n := linearSpaceCompletionOfEdges C hCge hCinter
  have hCHcore : C ⊆ Hcore.edges := subset_linearSpaceCompletionOfEdges C hCge hCinter
  have hcardGe : n + 3 ≤ C.card :=
    critical_core_card_ge_add_three (by omega) Hcore hCHcore hCnot hCdeg
  have hcardLe : C.card ≤ n.choose 2 :=
    le_trans (Finset.card_le_card hCHcore) Hcore.edges_card_le_choose_two
  have hC_le_sub_four : ∀ e ∈ C, e.card ≤ n - 4 := by
    intro e he
    by_contra hgt
    exact hCnot (Hsub.isEdgeColorable_of_exists_edge_card_ge_sub_three hn6 he (by omega))
  have hHcore_bounds : ∀ e ∈ Hcore.edges, 2 ≤ e.card ∧ e.card ≤ n - 4 := by
    intro e he
    refine ⟨Hcore.card_ge_two e he, ?_⟩
    by_cases heC : e ∈ C
    · exact hC_le_sub_four e heC
    · have htwo := card_eq_two_of_notMem_linearSpaceCompletionOfEdges C hCge hCinter he heC
      omega
  have hexThree : ∃ e ∈ C, 3 ≤ e.card := by
    by_contra hnoThree
    push Not at hnoThree
    apply hCnot
    refine Hsub.isEdgeColorable_of_forall_card_eq_two hn1 fun e he => ?_
    have hge := hCge e he
    have hlt := hnoThree e he
    omega
  have hexSmall : ∃ e ∈ C, e.card * e.card ≤ n ∧ e.card * e.card ≤ sameCardDegreeIn C e := by
    by_contra hnoSmall
    push Not at hnoSmall
    apply hCnot
    refine Hsub.isEdgeColorable_of_sameCardDegree_lt_sq hn1 fun e he hsq => ?_
    exact hnoSmall e he hsq
  have hexTwoLeEight : n ≤ 8 → ∃ e ∈ C, e.card = 2 := by
    intro hn8
    by_contra hnoTwo
    push Not at hnoTwo
    apply hCnot
    refine Hsub.isEdgeColorable_threePlus_up_to_eight hn1 hn8 fun e he => ?_
    have hge := hCge e he
    have hne2 := hnoTwo e he
    omega
  exact ⟨Hcore, C, isLinearSpace_linearSpaceCompletionOfEdges C hCge hCinter,
    hHcore_bounds, hCHcore, hcardGe, hcardLe, hCnot, hCdeg, hexThree, hexSmall, hexTwoLeEight,
    fun e he heNotC => card_eq_two_of_notMem_linearSpaceCompletionOfEdges C hCge hCinter he heNotC⟩

end LinearHypergraph

end TruthMines.ErdosFaberLovasz
