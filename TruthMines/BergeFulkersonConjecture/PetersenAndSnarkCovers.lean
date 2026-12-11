import TruthMines.BergeFulkersonConjecture.DefsAndCoreEquivalences

/-!
# The Petersen Snark: Non-3-Edge-Colorability and Explicit Fulkerson Cover

This module constructs the **Petersen graph** `petersenGraph : SimpleGraph (Fin 10)` and proves in
pure-kernel Lean 4 (`0 native_decide`):
* `petersenGraph_isCubic`: `petersenGraph` is 3-regular.
* `petersenGraph_isBridgeless`: `petersenGraph` is bridgeless.
* `petersenGraph_not_isThreeEdgeColorable`: `petersenGraph` is **not** 3-edge-colorable (a snark),
  proved via a clean parity-matching obstruction on the outer 5-cycle and inner 5-pentagram.
* `petersenGraph_hasFulkersonCover`: `petersenGraph` admits an explicit Fulkerson
  6-perfect-matching double cover (five rotations of a 1-spoke matching plus the all-spokes matching).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.BergeFulkersonConjecture

open SimpleGraph

/-- Adjacency relation on `Fin 10` for the Petersen graph:
vertices `0..4` form the outer 5-cycle, vertices `5..9` form the inner 5-pentagram (step `±2 mod 5`),
and `i` is joined by a spoke to `i + 5` for `0 ≤ i < 5`. -/
def petersenAdj (u v : Fin 10) : Prop :=
  (u.val < 5 ∧ v.val < 5 ∧ ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)) ∨
  (5 ≤ u.val ∧ 5 ≤ v.val ∧ ((u.val + 2) % 5 = v.val % 5 ∨ (v.val + 2) % 5 = u.val % 5)) ∨
  (u.val < 5 ∧ v.val = u.val + 5) ∨
  (v.val < 5 ∧ u.val = v.val + 5)

instance : DecidableRel petersenAdj := by
  intro u v
  unfold petersenAdj
  infer_instance

/-- The **Petersen graph** on `Fin 10`. -/
def petersenGraph : SimpleGraph (Fin 10) where
  Adj := petersenAdj
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hu, hv, h⟩ | ⟨hu, hv, h⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact Or.inl ⟨hv, hu, h.symm⟩
    · exact Or.inr (Or.inl ⟨hv, hu, h.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hu, hv⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hv, hu⟩))⟩
  loopless := ⟨fun u h => by fin_cases u <;> revert h <;> decide⟩

instance : DecidableRel petersenGraph.Adj :=
  inferInstanceAs (DecidableRel petersenAdj)

theorem petersenGraph_isCubic : IsCubic petersenGraph := by
  intro v
  fin_cases v <;> rfl

/-- Helper: given four intermediate vertices `a, b, c` forming a 4-step walk `u - a - b - c - v` in
`petersenGraph \ {s(u, v)}`, we get `(petersenGraph \ fromEdgeSet {s(u, v)}).Reachable u v`. -/
private lemma petersen_four_step {u a b c v : Fin 10}
    (h1 : petersenAdj u a ∧ s(u, a) ≠ s(u, v))
    (h2 : petersenAdj a b ∧ s(a, b) ≠ s(u, v))
    (h3 : petersenAdj b c ∧ s(b, c) ≠ s(u, v))
    (h4 : petersenAdj c v ∧ s(c, v) ≠ s(u, v)) :
    (petersenGraph \ fromEdgeSet {s(u, v)}).Reachable u v := by
  let H : SimpleGraph (Fin 10) := petersenGraph \ fromEdgeSet {s(u, v)}
  have ha1 : H.Adj u a := by
    rw [SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj]
    exact ⟨h1.1, fun h => h1.2 h.1⟩
  have ha2 : H.Adj a b := by
    rw [SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj]
    exact ⟨h2.1, fun h => h2.2 h.1⟩
  have ha3 : H.Adj b c := by
    rw [SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj]
    exact ⟨h3.1, fun h => h3.2 h.1⟩
  have ha4 : H.Adj c v := by
    rw [SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj]
    exact ⟨h4.1, fun h => h4.2 h.1⟩
  exact (Walk.cons ha1 (Walk.cons ha2 (Walk.cons ha3 (Walk.cons ha4 Walk.nil)))).reachable

private lemma ite_true_local {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_false_local {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private def petersenDetour (u v : Fin 10) : Fin 10 × Fin 10 × Fin 10 :=
  if u.val < 5 ∧ v.val < 5 then
    if (u.val + 1) % 5 = v.val then
      (⟨(u.val + 4) % 5, by omega⟩, ⟨(u.val + 3) % 5, by omega⟩, ⟨(u.val + 2) % 5, by omega⟩)
    else
      (⟨(u.val + 1) % 5, by omega⟩, ⟨(u.val + 2) % 5, by omega⟩, ⟨(u.val + 3) % 5, by omega⟩)
  else if 5 ≤ u.val ∧ 5 ≤ v.val then
    if (u.val + 2) % 5 = v.val % 5 then
      (⟨5 + (u.val + 3) % 5, by omega⟩, ⟨5 + (u.val + 1) % 5, by omega⟩, ⟨5 + (u.val + 4) % 5, by omega⟩)
    else
      (⟨5 + (u.val + 2) % 5, by omega⟩, ⟨5 + (u.val + 4) % 5, by omega⟩, ⟨5 + (u.val + 1) % 5, by omega⟩)
  else if u.val < 5 then
    (⟨(u.val + 1) % 5, by omega⟩, ⟨5 + (u.val + 1) % 5, by omega⟩, ⟨5 + (u.val + 3) % 5, by omega⟩)
  else
    (⟨5 + (v.val + 3) % 5, by omega⟩, ⟨5 + (v.val + 1) % 5, by omega⟩, ⟨(v.val + 1) % 5, by omega⟩)

private lemma petersenDetour_spec :
    ∀ u v : Fin 10, petersenAdj u v →
      (petersenAdj u (petersenDetour u v).1 ∧ s(u, (petersenDetour u v).1) ≠ s(u, v)) ∧
      (petersenAdj (petersenDetour u v).1 (petersenDetour u v).2.1 ∧
        s((petersenDetour u v).1, (petersenDetour u v).2.1) ≠ s(u, v)) ∧
      (petersenAdj (petersenDetour u v).2.1 (petersenDetour u v).2.2 ∧
        s((petersenDetour u v).2.1, (petersenDetour u v).2.2) ≠ s(u, v)) ∧
      (petersenAdj (petersenDetour u v).2.2 v ∧ s((petersenDetour u v).2.2, v) ≠ s(u, v)) := by
  decide

/-- Every edge of `petersenGraph` lies on a 5-cycle (hence `petersenGraph` is bridgeless). -/
theorem petersenGraph_isBridgeless : IsBridgeless petersenGraph := by
  intro u v huv
  have h := petersenDetour_spec u v huv
  exact petersen_four_step h.1 h.2.1 h.2.2.1 h.2.2.2

theorem petersenGraph_isBridgelessCubic : IsBridgelessCubic petersenGraph :=
  ⟨petersenGraph_isCubic, petersenGraph_isBridgeless⟩

section NonThreeEdgeColorable

private def outerV (i : Fin 5) : Fin 10 := ⟨i.val, by omega⟩
private def innerV (i : Fin 5) : Fin 10 := ⟨i.val + 5, by omega⟩

private lemma outerEdge_mem {i j : Fin 5} (h : (i.val + 1) % 5 = j.val) :
    s(outerV i, outerV j) ∈ petersenGraph.edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  exact Or.inl ⟨i.isLt, j.isLt, Or.inl h⟩

private lemma innerEdge_mem {i j : Fin 5} (h : (i.val + 2) % 5 = j.val) :
    s(innerV i, innerV j) ∈ petersenGraph.edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  refine Or.inr (Or.inl ⟨by dsimp [innerV]; omega, by dsimp [innerV]; omega, Or.inl ?_⟩)
  dsimp [innerV]
  omega

private lemma spokeEdge_mem (i : Fin 5) :
    s(outerV i, innerV i) ∈ petersenGraph.edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  exact Or.inr (Or.inr (Or.inl ⟨i.isLt, rfl⟩))

/-- **Pure-kernel snark proof**: `petersenGraph` is not 3-edge-colorable.
Any 3-edge-coloring must use each of the 3 colors an odd number of times on the 5 spokes, forcing
some color `k₀` to appear on 3 spokes and leaving 2 non-`k₀` spokes whose endpoints must be
adjacent on both the outer 5-cycle and the inner 5-pentagram—an impossibility. -/
theorem petersenGraph_not_isThreeEdgeColorable : ¬ IsThreeEdgeColorable petersenGraph := by
  rintro ⟨c, hc⟩
  let spokeCol : Fin 5 → Fin 3 := fun i => c (s(outerV i, innerV i))
  let S : Fin 3 → Finset (Fin 5) := fun k => Finset.univ.filter (fun i => spokeCol i = k)
  -- Helper: on any 5-cycle with step `step` (1 for outer, 2 for inner), if two vertices are the
  -- unique ones not having spoke color `k`, they must be adjacent in that 5-cycle.
  have hparity : ∀ k : Fin 3, (S k).card = 1 ∨ (S k).card = 3 ∨ (S k).card = 5 := by
    intro k
    -- Each vertex i ∉ S k has a unique outer neighbor j ∉ S k with outer edge (i, j) of color k.
    let f : Fin 5 → Fin 5 := fun i =>
      if c (s(outerV i, outerV (i + 1))) = k then i + 1 else i + 4
    have hf_inv : ∀ i : Fin 5, i ∉ S k → f i ∉ S k ∧ f (f i) = i ∧ f i ≠ i := by
      intro i hi
      rw [Finset.mem_filter, not_and] at hi
      have hsp : spokeCol i ≠ k := hi (Finset.mem_univ i)
      -- At outerV i, the three incident edges have distinct colors in Fin 3, so one has color k.
      have h1 : c (s(outerV i, outerV (i + 1))) = k ∨ c (s(outerV i, outerV (i + 4))) = k := by
        have hd1 : c (s(outerV i, outerV (i + 1))) ≠ spokeCol i := by
          apply hc (outerEdge_mem (i := i) (j := i + 1) (by fin_cases i <;> decide)) (spokeEdge_mem i)
          · intro heq; fin_cases i <;> revert heq <;> decide
          · exact ⟨outerV i, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        have hd2 : c (s(outerV i, outerV (i + 4))) ≠ spokeCol i := by
          have hrev : s(outerV i, outerV (i + 4)) = s(outerV (i + 4), outerV i) := Sym2.eq_swap
          rw [hrev]
          apply hc (outerEdge_mem (i := i + 4) (j := i) (by fin_cases i <;> decide)) (spokeEdge_mem i)
          · intro heq; fin_cases i <;> revert heq <;> decide
          · exact ⟨outerV i, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
        have hd3 : c (s(outerV i, outerV (i + 1))) ≠ c (s(outerV i, outerV (i + 4))) := by
          have hrev : s(outerV i, outerV (i + 4)) = s(outerV (i + 4), outerV i) := Sym2.eq_swap
          rw [hrev]
          apply hc (outerEdge_mem (i := i) (j := i + 1) (by fin_cases i <;> decide))
            (outerEdge_mem (i := i + 4) (j := i) (by fin_cases i <;> decide))
          · intro heq; fin_cases i <;> revert heq <;> decide
          · exact ⟨outerV i, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
        have hc0 := (spokeCol i).isLt
        have hc1 := (c (s(outerV i, outerV (i + 1)))).isLt
        have hc2 := (c (s(outerV i, outerV (i + 4)))).isLt
        have hk := k.isLt
        fin_cases k <;> omega
      by_cases hplus : c (s(outerV i, outerV (i + 1))) = k
      · have hne : spokeCol (i + 1) ≠ k := by
          intro hsp1
          have hd := hc (outerEdge_mem (i := i) (j := i + 1) (by fin_cases i <;> decide)) (spokeEdge_mem (i + 1))
            (by intro heq; fin_cases i <;> revert heq <;> decide)
            ⟨outerV (i + 1), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
          exact hd (hplus.trans hsp1.symm)
        have hback : c (s(outerV (i + 1), outerV ((i + 1) + 1))) ≠ k := by
          intro hnext
          have hd := hc (outerEdge_mem (i := i) (j := i + 1) (by fin_cases i <;> decide))
            (outerEdge_mem (i := i + 1) (j := (i + 1) + 1) (by fin_cases i <;> decide))
            (by intro heq; fin_cases i <;> revert heq <;> decide)
            ⟨outerV (i + 1), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
          exact hd (hplus.trans hnext.symm)
        refine ⟨?_, ?_, ?_⟩
        · dsimp [f]; rw [ite_true_local hplus]; simp [S]; exact hne
        · dsimp [f]; rw [ite_true_local hplus, ite_false_local hback]; fin_cases i <;> rfl
        · dsimp [f]; rw [ite_true_local hplus]; fin_cases i <;> decide
      · have hminus : c (s(outerV i, outerV (i + 4))) = k := h1.resolve_left hplus
        have hne : spokeCol (i + 4) ≠ k := by
          intro hsp4
          have hrev : s(outerV i, outerV (i + 4)) = s(outerV (i + 4), outerV i) := Sym2.eq_swap
          have hd := hc (hrev ▸ outerEdge_mem (i := i + 4) (j := i) (by fin_cases i <;> decide))
            (spokeEdge_mem (i + 4))
            (by intro heq; fin_cases i <;> revert heq <;> decide)
            ⟨outerV (i + 4), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
          exact hd (hminus.trans hsp4.symm)
        have hback : c (s(outerV (i + 4), outerV ((i + 4) + 1))) = k := by
          have h1eq : (i + 4 : Fin 5) + 1 = i := by fin_cases i <;> rfl
          rw [h1eq, Sym2.eq_swap]; exact hminus
        refine ⟨?_, ?_, ?_⟩
        · dsimp [f]; rw [ite_false_local hplus]; simp [S]; exact hne
        · dsimp [f]; rw [ite_false_local hplus, ite_true_local hback]; fin_cases i <;> rfl
        · dsimp [f]; rw [ite_false_local hplus]; fin_cases i <;> decide
    -- Any finite set admitting a fixed-point-free involution has even cardinality; hence `(Fin 5 \ S k).card` is even.
    let T := Finset.univ \ S k
    have hT_even : Even T.card := by
      have hpair : ∀ x ∈ T, f x ∈ T ∧ f (f x) = x ∧ f x ≠ x := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rcases hf_inv x hx.2 with ⟨hn, hff, hne⟩
        exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩, hff, hne⟩
      by_contra hodd
      have hsum : ∑ x ∈ T, (if x < f x then (2 : ℕ) else 0) = T.card := by
        have hbij : ∑ x ∈ T, (if x < f x then (1 : ℕ) else 0) +
            ∑ x ∈ T, (if f x < x then (1 : ℕ) else 0) = T.card := by
          rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne := (hpair x hx).2.2
          rcases lt_trichotomy x (f x) with hlt | heq | hgt
          · simp [hlt, lt_asymm hlt]
          · exact False.elim (hne heq.symm)
          · simp [hgt, lt_asymm hgt]
        have hinv_sum : ∑ x ∈ T, (if f x < x then (1 : ℕ) else 0) =
            ∑ x ∈ T, (if x < f x then (1 : ℕ) else 0) := by
          refine Finset.sum_bij (fun x _ => f x) ?_ ?_ ?_ ?_
          · intro x hx; exact (hpair x hx).1
          · intro x hx y hy hxy
            have hx2 := (hpair x hx).2.1
            have hy2 := (hpair y hy).2.1
            rw [← hx2, ← hy2, hxy]
          · intro y hy
            exact ⟨f y, (hpair y hy).1, (hpair y hy).2.1⟩
          · intro x hx; rw [(hpair x hx).2.1]
        rw [hinv_sum] at hbij
        calc
          ∑ x ∈ T, (if x < f x then (2 : ℕ) else 0) =
              ∑ x ∈ T, ((if x < f x then (1 : ℕ) else 0) + (if x < f x then (1 : ℕ) else 0)) := by
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> omega
          _ = ∑ x ∈ T, (if x < f x then (1 : ℕ) else 0) +
              ∑ x ∈ T, (if x < f x then (1 : ℕ) else 0) := Finset.sum_add_distrib
          _ = T.card := hbij
      have h2dvd : 2 ∣ T.card := by
        rw [← hsum]
        refine Finset.dvd_sum fun x _ => by split_ifs <;> simp
      exact hodd (even_iff_two_dvd.mpr h2dvd)
    have hsum_card : T.card + (S k).card = 5 := by
      have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 5)) (S k)
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
      exact h
    obtain ⟨m, hm⟩ := hT_even
    omega
  -- Sum of |S 0| + |S 1| + |S 2| = 5 forces one of them to have card 3
  have htot : (S 0).card + (S 1).card + (S 2).card = 5 := by
    have hdisj01 : Disjoint (S 0) (S 1) := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      simp only [S, Finset.mem_filter] at hx0 hx1; exact absurd (hx0.2.symm.trans hx1.2) (by decide)
    have hdisj012 : Disjoint (S 0 ∪ S 1) (S 2) := by
      rw [Finset.disjoint_left]; intro x hx01 hx2
      simp only [S, Finset.mem_union, Finset.mem_filter] at hx01 hx2
      rcases hx01 with hx0 | hx1
      · exact absurd (hx0.2.symm.trans hx2.2) (by decide)
      · exact absurd (hx1.2.symm.trans hx2.2) (by decide)
    have hunion : S 0 ∪ S 1 ∪ S 2 = Finset.univ := by
      ext x; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hx := (spokeCol x).isLt; omega
    calc
      (S 0).card + (S 1).card + (S 2).card = (S 0 ∪ S 1).card + (S 2).card := by
        rw [Finset.card_union_of_disjoint hdisj01]
      _ = (S 0 ∪ S 1 ∪ S 2).card := (Finset.card_union_of_disjoint hdisj012).symm
      _ = 5 := by rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hk0 : ∃ k₀ : Fin 3, (S k₀).card = 3 := by
    rcases hparity 0 with h0 | h0 | h0 <;>
    rcases hparity 1 with h1 | h1 | h1 <;>
    rcases hparity 2 with h2 | h2 | h2 <;>
    first | exact ⟨0, h0⟩ | exact ⟨1, h1⟩ | exact ⟨2, h2⟩ | omega
  rcases hk0 with ⟨k₀, hk₀⟩
  have hcomp_card : (Finset.univ \ S k₀).card = 2 := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 5)) (S k₀)
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hk₀] at h
    omega
  rcases Finset.card_eq_two.mp hcomp_card with ⟨a, b, hab, hcomp_eq⟩
  have ha_ns : spokeCol a ≠ k₀ := by
    have ha_mem : a ∈ Finset.univ \ S k₀ := by rw [hcomp_eq]; exact Finset.mem_insert_self _ _
    rw [Finset.mem_sdiff, Finset.mem_filter] at ha_mem
    exact fun h => ha_mem.2 ⟨Finset.mem_univ a, h⟩
  have hb_ns : spokeCol b ≠ k₀ := by
    have hb_mem : b ∈ Finset.univ \ S k₀ := by
      rw [hcomp_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [Finset.mem_sdiff, Finset.mem_filter] at hb_mem
    exact fun h => hb_mem.2 ⟨Finset.mem_univ b, h⟩
  -- Every other vertex x ∉ {a, b} has spokeCol x = k₀
  have hother_sp : ∀ x : Fin 5, x ≠ a → x ≠ b → spokeCol x = k₀ := by
    intro x hxa hxb
    by_contra hx
    have hx_mem : x ∈ Finset.univ \ S k₀ := by
      rw [Finset.mem_sdiff, Finset.mem_filter]; exact ⟨Finset.mem_univ x, fun h => hx h.2⟩
    rw [hcomp_eq, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with rfl | rfl <;> contradiction
  -- At outerV a, one of its two outer edges has color k₀; its other endpoint must have spokeCol ≠ k₀, hence = b!
  have hout_adj : (a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val := by
    have h1 : c (s(outerV a, outerV (a + 1))) = k₀ ∨ c (s(outerV a, outerV (a + 4))) = k₀ := by
      have hd1 : c (s(outerV a, outerV (a + 1))) ≠ spokeCol a := by
        apply hc (outerEdge_mem (i := a) (j := a + 1) (by fin_cases a <;> decide)) (spokeEdge_mem a)
          (by intro heq; fin_cases a <;> revert heq <;> decide)
          ⟨outerV a, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      have hd2 : c (s(outerV a, outerV (a + 4))) ≠ spokeCol a := by
        have hrev : s(outerV a, outerV (a + 4)) = s(outerV (a + 4), outerV a) := Sym2.eq_swap
        rw [hrev]
        apply hc (outerEdge_mem (i := a + 4) (j := a) (by fin_cases a <;> decide)) (spokeEdge_mem a)
          (by intro heq; fin_cases a <;> revert heq <;> decide)
          ⟨outerV a, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      have hd3 : c (s(outerV a, outerV (a + 1))) ≠ c (s(outerV a, outerV (a + 4))) := by
        have hrev : s(outerV a, outerV (a + 4)) = s(outerV (a + 4), outerV a) := Sym2.eq_swap
        rw [hrev]
        apply hc (outerEdge_mem (i := a) (j := a + 1) (by fin_cases a <;> decide))
          (outerEdge_mem (i := a + 4) (j := a) (by fin_cases a <;> decide))
          (by intro heq; fin_cases a <;> revert heq <;> decide)
          ⟨outerV a, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
      have hs := (spokeCol a).isLt
      have h1lt := (c (s(outerV a, outerV (a + 1)))).isLt
      have h2lt := (c (s(outerV a, outerV (a + 4)))).isLt
      have hk := k₀.isLt
      fin_cases k₀ <;> omega
    rcases h1 with hplus | hminus
    · have hne_sp : spokeCol (a + 1) ≠ k₀ := by
        intro hsp
        have hd := hc (outerEdge_mem (i := a) (j := a + 1) (by fin_cases a <;> decide)) (spokeEdge_mem (a + 1))
          (by intro heq; fin_cases a <;> revert heq <;> decide)
          ⟨outerV (a + 1), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
        exact hd (hplus.trans hsp.symm)
      have hb_eq : a + 1 = b := by
        by_contra hne
        exact hne_sp (hother_sp (a + 1) (by fin_cases a <;> decide) hne)
      rw [← hb_eq]; left; fin_cases a <;> decide
    · have hne_sp : spokeCol (a + 4) ≠ k₀ := by
        intro hsp
        have hrev : s(outerV a, outerV (a + 4)) = s(outerV (a + 4), outerV a) := Sym2.eq_swap
        have hd := hc (hrev ▸ outerEdge_mem (i := a + 4) (j := a) (by fin_cases a <;> decide))
          (spokeEdge_mem (a + 4))
          (by intro heq; fin_cases a <;> revert heq <;> decide)
          ⟨outerV (a + 4), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
        exact hd (hminus.trans hsp.symm)
      have hb_eq : a + 4 = b := by
        by_contra hne
        exact hne_sp (hother_sp (a + 4) (by fin_cases a <;> decide) hne)
      rw [← hb_eq]; right; fin_cases a <;> decide
  -- Identically, at innerV a, one of its two inner edges has color k₀; its other endpoint must be innerV b!
  have hin_adj : (a.val + 2) % 5 = b.val ∨ (b.val + 2) % 5 = a.val := by
    have h1 : c (s(innerV a, innerV (a + 2))) = k₀ ∨ c (s(innerV a, innerV (a + 3))) = k₀ := by
      have hd1 : c (s(innerV a, innerV (a + 2))) ≠ spokeCol a := by
        apply hc (innerEdge_mem (i := a) (j := a + 2) (by fin_cases a <;> decide))
          (spokeEdge_mem a)
          (by intro heq; fin_cases a <;> revert heq <;> decide)
          ⟨innerV a, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
      have hd2 : c (s(innerV a, innerV (a + 3))) ≠ spokeCol a := by
        rw [show s(innerV a, innerV (a + 3)) = s(innerV (a + 3), innerV a) from Sym2.eq_swap]
        apply hc (innerEdge_mem (i := a + 3) (j := a) (by fin_cases a <;> decide))
          (spokeEdge_mem a)
          (by intro heq; fin_cases a <;> revert heq <;> decide)
          ⟨innerV a, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
      have hd3 : c (s(innerV a, innerV (a + 2))) ≠ c (s(innerV a, innerV (a + 3))) := by
        rw [show s(innerV a, innerV (a + 3)) = s(innerV (a + 3), innerV a) from Sym2.eq_swap]
        apply hc (innerEdge_mem (i := a) (j := a + 2) (by fin_cases a <;> decide))
          (innerEdge_mem (i := a + 3) (j := a) (by fin_cases a <;> decide))
          (by intro heq; fin_cases a <;> revert heq <;> decide)
          ⟨innerV a, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
      have hs := (spokeCol a).isLt
      have h1lt := (c (s(innerV a, innerV (a + 2)))).isLt
      have h2lt := (c (s(innerV a, innerV (a + 3)))).isLt
      have hk := k₀.isLt
      fin_cases k₀ <;> omega
    rcases h1 with hplus | hminus
    · have hne_sp : spokeCol (a + 2) ≠ k₀ := by
        intro hsp
        have hd := hc (innerEdge_mem (i := a) (j := a + 2) (by fin_cases a <;> decide))
          (spokeEdge_mem (a + 2))
          (by intro heq; fin_cases a <;> revert heq <;> decide)
          ⟨innerV (a + 2), Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
        exact hd (hplus.trans hsp.symm)
      have hb_eq : a + 2 = b := by
        by_contra hne
        exact hne_sp (hother_sp (a + 2) (by fin_cases a <;> decide) hne)
      rw [← hb_eq]; left; fin_cases a <;> decide
    · have hne_sp : spokeCol (a + 3) ≠ k₀ := by
        intro hsp
        have hrev : s(innerV a, innerV (a + 3)) = s(innerV (a + 3), innerV a) := Sym2.eq_swap
        have hd := hc (hrev ▸ innerEdge_mem (i := a + 3) (j := a) (by fin_cases a <;> decide))
          (spokeEdge_mem (a + 3))
          (by intro heq; fin_cases a <;> revert heq <;> decide)
          ⟨innerV (a + 3), Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
        exact hd (hminus.trans hsp.symm)
      have hb_eq : a + 3 = b := by
        by_contra hne
        exact hne_sp (hother_sp (a + 3) (by fin_cases a <;> decide) hne)
      rw [← hb_eq]; right; fin_cases a <;> decide
  fin_cases a <;> fin_cases b <;> revert hout_adj hin_adj <;> decide

end NonThreeEdgeColorable

section ExplicitFulkersonCover

private def rotTen (k : Fin 5) (v : Fin 10) : Fin 10 :=
  if v.val < 5 then ⟨(v.val + k.val) % 5, by omega⟩
  else ⟨5 + (v.val + k.val) % 5, by omega⟩

private def rotEdge (k : Fin 5) (e : Sym2 (Fin 10)) : Sym2 (Fin 10) :=
  e.map (rotTen k)

private def baseMatching : Finset (Sym2 (Fin 10)) :=
  {s(0, 5), s(1, 2), s(3, 4), s(6, 8), s(7, 9)}

private def spokesMatching : Finset (Sym2 (Fin 10)) :=
  {s(0, 5), s(1, 6), s(2, 7), s(3, 8), s(4, 9)}

/-- The six canonical perfect matchings of `petersenGraph`: the five rotations of
`{s(0, 5), s(1, 2), s(3, 4), s(6, 8), s(7, 9)}` and the all-spokes matching
`{s(0, 5), s(1, 6), s(2, 7), s(3, 8), s(4, 9)}`. -/
def petersenFulkerson (i : Fin 6) : Finset (Sym2 (Fin 10)) :=
  if h : i.val < 5 then baseMatching.image (rotEdge ⟨i.val, h⟩)
  else spokesMatching

lemma petersenFulkerson_isPerfectMatching (i : Fin 6) :
    IsPerfectMatching petersenGraph (petersenFulkerson i) := by
  refine ⟨?_, ?_⟩
  · intro e he
    fin_cases i <;> revert e he <;> decide
  · intro v
    fin_cases i <;> fin_cases v <;> rfl

/-- **Explicit Fulkerson cover of the Petersen snark**: the five rotations of
`{s(0, 5), s(1, 2), s(3, 4), s(6, 8), s(7, 9)}` together with `{s(0, 5), s(1, 6), s(2, 7), s(3, 8), s(4, 9)}`
form six perfect matchings covering every edge of `petersenGraph` with multiplicity exactly `2`. -/
theorem petersenGraph_hasFulkersonCover : HasFulkersonCover petersenGraph := by
  refine ⟨petersenFulkerson, petersenFulkerson_isPerfectMatching, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    have h_all : ∀ a b : Fin 10, s(a, b) ∈ petersenGraph.edgeFinset →
        (Finset.univ.filter (fun i => s(a, b) ∈ petersenFulkerson i)).card = 2 := by
      decide
    exact h_all u v he

/-- Four-perfect-matching edge covering (`χ'_e(G) ≤ 4`): four perfect matchings covering every
edge of `G` at least once. -/
def HasFourMatchingCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ M : Fin 4 → Finset (Sym2 V),
    (∀ i : Fin 4, IsPerfectMatching G (M i)) ∧
    ∀ e ∈ G.edgeFinset, 1 ≤ (Finset.univ.filter (fun i : Fin 4 => e ∈ M i)).card

private def anchorZero : Fin 3 → Sym2 (Fin 10)
  | 0 => s(0, 1)
  | 1 => s(0, 4)
  | _ => s(0, 5)

private def anchorTwo : Fin 3 → Sym2 (Fin 10)
  | 0 => s(1, 2)
  | 1 => s(2, 3)
  | _ => s(2, 7)

private def anchorEight : Fin 3 → Sym2 (Fin 10)
  | 0 => s(3, 8)
  | 1 => s(5, 8)
  | _ => s(6, 8)

private def anchorNine : Fin 3 → Sym2 (Fin 10)
  | 0 => s(4, 9)
  | 1 => s(6, 9)
  | _ => s(7, 9)

private def candidatePetersenMatching (a b c d : Fin 3) : Finset (Sym2 (Fin 10)) :=
  ({anchorZero a, anchorTwo b, anchorEight c, anchorNine d} : Finset (Sym2 (Fin 10))) ∪
  (if a ≠ 0 ∧ b ≠ 0 then {s(1, 6)} else ∅) ∪
  (if b ≠ 1 ∧ c ≠ 0 then {s(3, 4)} else ∅) ∪
  (if a ≠ 2 ∧ c ≠ 1 then {s(5, 7)} else ∅)

private lemma petersen_unique_incident {M : Finset (Sym2 (Fin 10))}
    (hM : IsPerfectMatching petersenGraph M) (v : Fin 10)
    (e₀ e₁ e₂ : Sym2 (Fin 10))
    (hlist : ∀ e ∈ petersenGraph.edgeFinset, v ∈ e → e = e₀ ∨ e = e₁ ∨ e = e₂)
    (hinc : v ∈ e₀ ∧ v ∈ e₁ ∧ v ∈ e₂)
    (hne : e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₁ ≠ e₂) :
    (e₀ ∈ M ∧ e₁ ∉ M ∧ e₂ ∉ M) ∨
    (e₀ ∉ M ∧ e₁ ∈ M ∧ e₂ ∉ M) ∨
    (e₀ ∉ M ∧ e₁ ∉ M ∧ e₂ ∈ M) := by
  rcases Finset.card_eq_one.mp (hM.2 v) with ⟨e, he⟩
  have he_mem : e ∈ M.filter (fun x => v ∈ x) := by
    rw [he]; exact Finset.mem_singleton_self e
  rw [Finset.mem_filter] at he_mem
  have honly : ∀ x : Sym2 (Fin 10), x ∈ M → v ∈ x → x = e := by
    intro x hx hv
    have hx_mem : x ∈ M.filter (fun y => v ∈ y) := Finset.mem_filter.mpr ⟨hx, hv⟩
    rwa [he, Finset.mem_singleton] at hx_mem
  rcases hlist e (hM.1 he_mem.1) he_mem.2 with rfl | rfl | rfl
  · exact Or.inl ⟨he_mem.1, fun h1 => hne.1 (honly e₁ h1 hinc.2.1).symm,
      fun h2 => hne.2.1 (honly e₂ h2 hinc.2.2).symm⟩
  · exact Or.inr (Or.inl ⟨fun h0 => hne.1 (honly e₀ h0 hinc.1), he_mem.1,
      fun h2 => hne.2.2 (honly e₂ h2 hinc.2.2).symm⟩)
  · exact Or.inr (Or.inr ⟨fun h0 => hne.2.1 (honly e₀ h0 hinc.1),
      fun h1 => hne.2.2 (honly e₁ h1 hinc.2.1), he_mem.1⟩)

/-- **Complete classification of perfect matchings of the Petersen snark**:
a subset `M` of edges is a perfect matching of `petersenGraph` if and only if it equals one of the
six matchings `petersenFulkerson i` (`i : Fin 6`). -/
theorem petersenGraph_perfectMatching_iff (M : Finset (Sym2 (Fin 10))) :
    IsPerfectMatching petersenGraph M ↔ ∃ i : Fin 6, M = petersenFulkerson i := by
  constructor
  · intro hM
    have h0 := petersen_unique_incident hM 0 (s(0, 1)) (s(0, 4)) (s(0, 5))
      (by decide) (by decide) (by decide)
    have h2 := petersen_unique_incident hM 2 (s(1, 2)) (s(2, 3)) (s(2, 7))
      (by decide) (by decide) (by decide)
    have h8 := petersen_unique_incident hM 8 (s(3, 8)) (s(5, 8)) (s(6, 8))
      (by decide) (by decide) (by decide)
    have h9 := petersen_unique_incident hM 9 (s(4, 9)) (s(6, 9)) (s(7, 9))
      (by decide) (by decide) (by decide)
    have h1 := petersen_unique_incident hM 1 (s(0, 1)) (s(1, 2)) (s(1, 6))
      (by decide) (by decide) (by decide)
    have h3 := petersen_unique_incident hM 3 (s(2, 3)) (s(3, 8)) (s(3, 4))
      (by decide) (by decide) (by decide)
    have h5 := petersen_unique_incident hM 5 (s(0, 5)) (s(5, 8)) (s(5, 7))
      (by decide) (by decide) (by decide)
    have ha : ∃ a : Fin 3, ∀ k : Fin 3, anchorZero k ∈ M ↔ k = a := by
      rcases h0 with ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩
      · refine ⟨0, fun k => ?_⟩; fin_cases k <;> simp [anchorZero, p, q, r]
      · refine ⟨1, fun k => ?_⟩; fin_cases k <;> simp [anchorZero, p, q, r]
      · refine ⟨2, fun k => ?_⟩; fin_cases k <;> simp [anchorZero, p, q, r]
    have hb : ∃ b : Fin 3, ∀ k : Fin 3, anchorTwo k ∈ M ↔ k = b := by
      rcases h2 with ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩
      · refine ⟨0, fun k => ?_⟩; fin_cases k <;> simp [anchorTwo, p, q, r]
      · refine ⟨1, fun k => ?_⟩; fin_cases k <;> simp [anchorTwo, p, q, r]
      · refine ⟨2, fun k => ?_⟩; fin_cases k <;> simp [anchorTwo, p, q, r]
    have hc : ∃ c : Fin 3, ∀ k : Fin 3, anchorEight k ∈ M ↔ k = c := by
      rcases h8 with ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩
      · refine ⟨0, fun k => ?_⟩; fin_cases k <;> simp [anchorEight, p, q, r]
      · refine ⟨1, fun k => ?_⟩; fin_cases k <;> simp [anchorEight, p, q, r]
      · refine ⟨2, fun k => ?_⟩; fin_cases k <;> simp [anchorEight, p, q, r]
    have hd : ∃ d : Fin 3, ∀ k : Fin 3, anchorNine k ∈ M ↔ k = d := by
      rcases h9 with ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩
      · refine ⟨0, fun k => ?_⟩; fin_cases k <;> simp [anchorNine, p, q, r]
      · refine ⟨1, fun k => ?_⟩; fin_cases k <;> simp [anchorNine, p, q, r]
      · refine ⟨2, fun k => ?_⟩; fin_cases k <;> simp [anchorNine, p, q, r]
    rcases ha with ⟨a, ha⟩
    rcases hb with ⟨b, hb⟩
    rcases hc with ⟨c, hc⟩
    rcases hd with ⟨d, hd⟩
    have hrem1 : s(1, 6) ∈ M ↔ (a ≠ 0 ∧ b ≠ 0) := by
      have ha0 : s(0, 1) ∈ M ↔ a = 0 := (ha 0).trans eq_comm
      have hb0 : s(1, 2) ∈ M ↔ b = 0 := (hb 0).trans eq_comm
      rcases h1 with ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩
      · exact ⟨fun h => False.elim (r h), fun h => False.elim (h.1 (ha0.mp p))⟩
      · exact ⟨fun h => False.elim (r h), fun h => False.elim (h.2 (hb0.mp q))⟩
      · exact ⟨fun _ => ⟨fun h => p (ha0.mpr h), fun h => q (hb0.mpr h)⟩, fun _ => r⟩
    have hrem3 : s(3, 4) ∈ M ↔ (b ≠ 1 ∧ c ≠ 0) := by
      have hb1 : s(2, 3) ∈ M ↔ b = 1 := (hb 1).trans eq_comm
      have hc0 : s(3, 8) ∈ M ↔ c = 0 := (hc 0).trans eq_comm
      rcases h3 with ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩
      · exact ⟨fun h => False.elim (r h), fun h => False.elim (h.1 (hb1.mp p))⟩
      · exact ⟨fun h => False.elim (r h), fun h => False.elim (h.2 (hc0.mp q))⟩
      · exact ⟨fun _ => ⟨fun h => p (hb1.mpr h), fun h => q (hc0.mpr h)⟩, fun _ => r⟩
    have hrem5 : s(5, 7) ∈ M ↔ (a ≠ 2 ∧ c ≠ 1) := by
      have ha2 : s(0, 5) ∈ M ↔ a = 2 := (ha 2).trans eq_comm
      have hc1 : s(5, 8) ∈ M ↔ c = 1 := (hc 1).trans eq_comm
      rcases h5 with ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩
      · exact ⟨fun h => False.elim (r h), fun h => False.elim (h.1 (ha2.mp p))⟩
      · exact ⟨fun h => False.elim (r h), fun h => False.elim (h.2 (hc1.mp q))⟩
      · exact ⟨fun _ => ⟨fun h => p (ha2.mpr h), fun h => q (hc1.mpr h)⟩, fun _ => r⟩
    have hcand_spec_all : ∀ a₀ b₀ c₀ d₀ : Fin 3,
        (∀ k : Fin 3, anchorZero k ∈ candidatePetersenMatching a₀ b₀ c₀ d₀ ↔ k = a₀) ∧
        (∀ k : Fin 3, anchorTwo k ∈ candidatePetersenMatching a₀ b₀ c₀ d₀ ↔ k = b₀) ∧
        (∀ k : Fin 3, anchorEight k ∈ candidatePetersenMatching a₀ b₀ c₀ d₀ ↔ k = c₀) ∧
        (∀ k : Fin 3, anchorNine k ∈ candidatePetersenMatching a₀ b₀ c₀ d₀ ↔ k = d₀) ∧
        (s(1, 6) ∈ candidatePetersenMatching a₀ b₀ c₀ d₀ ↔ (a₀ ≠ 0 ∧ b₀ ≠ 0)) ∧
        (s(3, 4) ∈ candidatePetersenMatching a₀ b₀ c₀ d₀ ↔ (b₀ ≠ 1 ∧ c₀ ≠ 0)) ∧
        (s(5, 7) ∈ candidatePetersenMatching a₀ b₀ c₀ d₀ ↔ (a₀ ≠ 2 ∧ c₀ ≠ 1)) ∧
        candidatePetersenMatching a₀ b₀ c₀ d₀ ⊆ petersenGraph.edgeFinset := by
      decide
    have hcand_spec := hcand_spec_all a b c d
    have h_exhaust : ∀ e ∈ petersenGraph.edgeFinset,
        (∃ k : Fin 3, e = anchorZero k) ∨
        (∃ k : Fin 3, e = anchorTwo k) ∨
        (∃ k : Fin 3, e = anchorEight k) ∨
        (∃ k : Fin 3, e = anchorNine k) ∨
        e = s(1, 6) ∨ e = s(3, 4) ∨ e = s(5, 7) := by
      decide
    have hMeq : M = candidatePetersenMatching a b c d := by
      ext e
      by_cases he : e ∈ petersenGraph.edgeFinset
      · rcases h_exhaust e he with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | rfl | rfl
        · exact (ha k).trans (hcand_spec.1 k).symm
        · exact (hb k).trans (hcand_spec.2.1 k).symm
        · exact (hc k).trans (hcand_spec.2.2.1 k).symm
        · exact (hd k).trans (hcand_spec.2.2.2.1 k).symm
        · exact hrem1.trans hcand_spec.2.2.2.2.1.symm
        · exact hrem3.trans hcand_spec.2.2.2.2.2.1.symm
        · exact hrem5.trans hcand_spec.2.2.2.2.2.2.1.symm
      · exact ⟨fun hm => False.elim (he (hM.1 hm)),
          fun hc_mem => False.elim (he (hcand_spec.2.2.2.2.2.2.2 hc_mem))⟩
    have hvalid : ∀ a₀ b₀ c₀ d₀ : Fin 3,
        (∀ v : Fin 10, ((candidatePetersenMatching a₀ b₀ c₀ d₀).filter (fun e => v ∈ e)).card = 1) →
        ∃ i : Fin 6, candidatePetersenMatching a₀ b₀ c₀ d₀ = petersenFulkerson i := by
      decide
    rw [hMeq]
    exact hvalid a b c d (hMeq ▸ hM.2)
  · rintro ⟨i, rfl⟩
    exact petersenFulkerson_isPerfectMatching i

/-- **Sharpness of Berge's 5-matching bound (`χ'_e(Petersen) = 5`)**:
no four perfect matchings of `petersenGraph` can cover all `15` of its edges. -/
theorem petersenGraph_not_hasFourMatchingCover : ¬ HasFourMatchingCover petersenGraph := by
  rintro ⟨M, hM, hcov⟩
  choose idx hidx using fun r : Fin 4 => (petersenGraph_perfectMatching_iff (M r)).mp (hM r)
  let im : Finset (Fin 6) := Finset.univ.image idx
  have him_le : im.card ≤ 4 := by
    calc
      im.card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 4 := by rw [Finset.card_univ, Fintype.card_fin]
  have hcomp_ge : 2 ≤ (Finset.univ \ im).card := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 6)) im
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h
    have hsub : (im.card ≤ 4) := him_le
    omega
  have hone_lt : 1 < (Finset.univ \ im).card := by omega
  rcases Finset.one_lt_card.mp hone_lt with ⟨i₁, hi₁, i₂, hi₂, hne⟩
  have hmiss_pair : ∀ a b : Fin 6, a ≠ b →
      ∃ e ∈ petersenGraph.edgeFinset, ∀ j : Fin 6, j ≠ a → j ≠ b → e ∉ petersenFulkerson j := by
    decide
  rcases hmiss_pair i₁ i₂ hne with ⟨e, he, hmiss⟩
  have hempty : (Finset.univ.filter (fun r : Fin 4 => e ∈ M r)) = ∅ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rw [hidx r]
    have h1 : idx r ≠ i₁ := by
      intro h; rw [Finset.mem_sdiff] at hi₁
      exact hi₁.2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩)
    have h2 : idx r ≠ i₂ := by
      intro h; rw [Finset.mem_sdiff] at hi₂
      exact hi₂.2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h⟩)
    exact hmiss (idx r) h1 h2
  have h1le := hcov e he
  rw [hempty, Finset.card_empty] at h1le
  omega

/-- **Uniqueness of the Petersen Fulkerson cover up to `S_6` permutation**:
every Fulkerson 6-perfect-matching double cover of `petersenGraph` is obtained by permuting the
six matchings of `petersenFulkerson`. -/
theorem petersenGraph_fulkersonCover_unique_up_to_perm
    (M : Fin 6 → Finset (Sym2 (Fin 10)))
    (hM : ∀ i : Fin 6, IsPerfectMatching petersenGraph (M i))
    (hcov : ∀ e ∈ petersenGraph.edgeFinset, (Finset.univ.filter (fun i : Fin 6 => e ∈ M i)).card = 2) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ i : Fin 6, M i = petersenFulkerson (σ i) := by
  choose f hf using fun i : Fin 6 => (petersenGraph_perfectMatching_iff (M i)).mp (hM i)
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ hfeq
    by_contra hr_ne
    have hex_third : ∃ r₃ : Fin 6, r₃ ≠ r₁ ∧ r₃ ≠ r₂ := by
      by_cases h01 : (0 : Fin 6) ≠ r₁ ∧ (0 : Fin 6) ≠ r₂
      · exact ⟨0, h01.1, h01.2⟩
      · by_cases h11 : (1 : Fin 6) ≠ r₁ ∧ (1 : Fin 6) ≠ r₂
        · exact ⟨1, h11.1, h11.2⟩
        · refine ⟨2, ?_, ?_⟩ <;> omega
    rcases hex_third with ⟨r₃, hr₃₁, hr₃₂⟩
    have hinter : ∀ a b : Fin 6,
        ∃ e ∈ petersenGraph.edgeFinset, e ∈ petersenFulkerson a ∧ e ∈ petersenFulkerson b := by
      decide
    rcases hinter (f r₁) (f r₃) with ⟨e, he, he1, he3⟩
    have hsub : ({r₁, r₂, r₃} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun i : Fin 6 => e ∈ M i) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, ?_⟩
      rcases hx with hx | hx | hx
      · rw [hx, hf r₁]; exact he1
      · rw [hx, hf r₂, ← hfeq]; exact he1
      · rw [hx, hf r₃]; exact he3
    have hcard3 : ({r₁, r₂, r₃} : Finset (Fin 6)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hr_ne, hr₃₁.symm]),
          Finset.card_insert_of_notMem (by simp [hr₃₂.symm]),
          Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hcard3, hcov e he] at hle
    omega
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩), hf⟩

/-- **Jaeger's Petersen coloring (1988)**: an edge map `φ : Sym2 V → Sym2 (Fin 10)` sending
`G.edgeFinset` into `petersenGraph.edgeFinset` such that at every vertex `v : V` there is a
target vertex `u : Fin 10` for which `φ` restricts to a bijection between the edges of `G`
incident to `v` and the edges of `petersenGraph` incident to `u`. -/
def HasPetersenColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ φ : Sym2 V → Sym2 (Fin 10),
    (∀ e ∈ G.edgeFinset, φ e ∈ petersenGraph.edgeFinset) ∧
    ∀ v : V, ∃ u : Fin 10,
      (∀ e ∈ G.edgeFinset, v ∈ e → u ∈ φ e) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, v ∈ e₁ → v ∈ e₂ → φ e₁ = φ e₂ → e₁ = e₂) ∧
      (∀ f ∈ petersenGraph.edgeFinset, u ∈ f → ∃ e ∈ G.edgeFinset, v ∈ e ∧ φ e = f)

/-- **Functorial pullback along Petersen colorings (Jaeger 1988)**: every finite simple graph
admitting a Petersen coloring admits a Fulkerson 6-perfect-matching double cover. -/
theorem hasFulkersonCover_of_hasPetersenColoring
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hP : HasPetersenColoring G) : HasFulkersonCover G := by
  rcases hP with ⟨φ, hφ_edge, hφ_loc⟩
  rcases petersenGraph_hasFulkersonCover with ⟨MP, hMP, hMP_cov⟩
  let M : Fin 6 → Finset (Sym2 V) := fun i => G.edgeFinset.filter (fun e => φ e ∈ MP i)
  refine ⟨M, fun i => ⟨Finset.filter_subset _ _, fun v => ?_⟩, fun e he => ?_⟩
  · rcases hφ_loc v with ⟨u, hinc, hinj, hsurj⟩
    rcases Finset.card_eq_one.mp ((hMP i).2 u) with ⟨f₀, hf₀⟩
    have hf₀_mem : f₀ ∈ (MP i).filter (fun f => u ∈ f) := by
      rw [hf₀]; exact Finset.mem_singleton_self f₀
    rw [Finset.mem_filter] at hf₀_mem
    rcases hsurj f₀ ((hMP i).1 hf₀_mem.1) hf₀_mem.2 with ⟨e₀, he₀G, hve₀, hφe₀⟩
    have hfeq : (M i).filter (fun e => v ∈ e) = {e₀} := by
      ext e
      simp only [M, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨heG, hφeM⟩, hve⟩
        have huφe : u ∈ φ e := hinc e heG hve
        have hφ_in : φ e ∈ (MP i).filter (fun f => u ∈ f) := Finset.mem_filter.mpr ⟨hφeM, huφe⟩
        rw [hf₀, Finset.mem_singleton] at hφ_in
        exact hinj e heG e₀ he₀G hve hve₀ (hφ_in.trans hφe₀.symm)
      · rintro rfl
        exact ⟨⟨he₀G, hφe₀.symm ▸ hf₀_mem.1⟩, hve₀⟩
    rw [hfeq, Finset.card_singleton]
  · have hfilt : Finset.univ.filter (fun i : Fin 6 => e ∈ M i) =
        Finset.univ.filter (fun i : Fin 6 => φ e ∈ MP i) := by
      ext i
      simp [M, he]
    rw [hfilt]
    exact hMP_cov (φ e) (hφ_edge e he)

end ExplicitFulkersonCover

end TruthMines.BergeFulkersonConjecture
