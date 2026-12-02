import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Definitions for Weak Saturation of Double Broom Graphs

This module defines graph weak `H`-saturation (`H`-bootstrap percolation in complete host graphs),
minimum weakly saturated and totally minimum weakly saturated graphs (following Roman Vasquez,
*Minimum Weakly Saturated Graphs and Bootstrap Percolation in General Host Graphs*,
`arXiv:2609.01851`), the double broom graph family `doubleBroom`, and the fundamental equivalence
between minimum weak saturation and self-percolation of `embedWithIsolates H q`.
-/

set_option autoImplicit false

namespace TruthMines.DoubleBroomWeakSaturation

open SimpleGraph

section WeakSaturation

variable {α β γ : Type*}

/-- Add the single edge `s(x, y)` to `G` (a no-op if `x = y` or `G.Adj x y`). -/
def addEdge (G : SimpleGraph β) (x y : β) : SimpleGraph β :=
  G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}

@[simp]
lemma addEdge_adj {G : SimpleGraph β} {x y u v : β} :
    (addEdge G x y).Adj u v ↔ G.Adj u v ∨ (s(u, v) = s(x, y) ∧ u ≠ v) := by
  simp [addEdge, SimpleGraph.fromEdgeSet_adj]

lemma addEdge_adj_iff {G : SimpleGraph β} {x y u v : β} (hxy : x ≠ y) :
    (addEdge G x y).Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  rw [addEdge_adj, Sym2.eq_iff]
  constructor
  · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hxy.symm⟩

lemma le_addEdge (G : SimpleGraph β) (x y : β) : G ≤ addEdge G x y :=
  le_sup_left

lemma addEdge_comm (G : SimpleGraph β) (x y : β) : addEdge G x y = addEdge G y x := by
  simp [addEdge, Sym2.eq_swap]

lemma addEdge_eq_self_of_adj {G : SimpleGraph β} {x y : β} (hadj : G.Adj x y) :
    addEdge G x y = G := by
  ext u v
  rw [addEdge_adj]
  constructor
  · rintro (h | ⟨heq, _⟩)
    · exact h
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
  · exact Or.inl

lemma addEdge_le_of_le_of_adj {G K : SimpleGraph β} {x y : β}
    (hle : G ≤ K) (hadj : K.Adj x y) : addEdge G x y ≤ K := by
  intro u v huv
  rw [addEdge_adj] at huv
  rcases huv with h | ⟨heq, _⟩
  · exact hle h
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm

open Classical in
lemma edgeFinset_addEdge_card [Fintype β] (G : SimpleGraph β)
    {x y : β} (hxy : x ≠ y) (hnot : ¬ G.Adj x y) :
    (addEdge G x y).edgeFinset.card = G.edgeFinset.card + 1 := by
  have hset : (addEdge G x y).edgeFinset = insert s(x, y) G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert]
      rw [addEdge_adj]
      constructor
      · rintro (h | ⟨heq, _⟩)
        · exact Or.inr h
        · exact Or.inl heq
      · rintro (heq | h)
        · right
          refine ⟨heq, ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxy
          · exact hxy.symm
        · exact Or.inl h
  have hnotmem : s(x, y) ∉ G.edgeFinset := by
    simp [mem_edgeFinset, hnot]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- Adding `s(x, y)` to `G` yields a copy of `H` in `addEdge G x y` that uses `s(x, y)`. -/
def CreatesCopy (H : SimpleGraph α) (G : SimpleGraph β) (x y : β) : Prop :=
  ∃ emb : α ↪ β,
    (∀ u v, H.Adj u v → (addEdge G x y).Adj (emb u) (emb v)) ∧
    ∃ u v, H.Adj u v ∧ s(emb u, emb v) = s(x, y)

lemma CreatesCopy.ne {H : SimpleGraph α} {G : SimpleGraph β} {x y : β}
    (hcopy : CreatesCopy H G x y) : x ≠ y := by
  rcases hcopy with ⟨emb, _, u, v, hadj, heq⟩
  have hne : emb u ≠ emb v := fun h => H.ne_of_adj hadj (emb.injective h)
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne
  · exact hne.symm

lemma CreatesCopy.symm {H : SimpleGraph α} {G : SimpleGraph β} {x y : β}
    (hcopy : CreatesCopy H G x y) : CreatesCopy H G y x := by
  rcases hcopy with ⟨emb, hhom, u, v, hadj, heq⟩
  refine ⟨emb, ?_, u, v, hadj, ?_⟩
  · intro a b hab
    rw [addEdge_comm]
    exact hhom a b hab
  · rw [heq, Sym2.eq_swap]

lemma CreatesCopy.mono {H : SimpleGraph α} {G G' : SimpleGraph β} {x y : β}
    (hle : G ≤ G') (hcopy : CreatesCopy H G x y) : CreatesCopy H G' x y := by
  rcases hcopy with ⟨emb, hhom, u, v, hadj, heq⟩
  refine ⟨emb, ?_, u, v, hadj, heq⟩
  intro a b hab
  have h := hhom a b hab
  rw [addEdge_adj] at h ⊢
  rcases h with hG | hxy
  · exact Or.inl (hle hG)
  · exact Or.inr hxy

lemma CreatesCopy.map_iso {H : SimpleGraph α} {G : SimpleGraph β} {G' : SimpleGraph γ}
    (iso : G ≃g G') {x y : β} (hcopy : CreatesCopy H G x y) :
    CreatesCopy H G' (iso x) (iso y) := by
  rcases hcopy with ⟨emb, hhom, u, v, hadj, heq⟩
  refine ⟨emb.trans iso.toEquiv.toEmbedding, ?_, u, v, hadj, ?_⟩
  · intro a b hab
    have h := hhom a b hab
    rw [addEdge_adj] at h ⊢
    rcases h with hG | ⟨hpair, hne⟩
    · exact Or.inl ((iso.map_rel_iff).mpr hG)
    · right
      refine ⟨?_, fun heqIso => hne (iso.injective heqIso)⟩
      rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp [ha, hb]
      · simp [ha, hb, Sym2.eq_swap]
  · rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp [hu, hv]
    · simp [hu, hv, Sym2.eq_swap]

lemma CreatesCopy.congr_left {H : SimpleGraph α} {H' : SimpleGraph γ} {G : SimpleGraph β}
    (iso : H ≃g H') {x y : β} (hcopy : CreatesCopy H G x y) :
    CreatesCopy H' G x y := by
  rcases hcopy with ⟨emb, hhom, u, v, hadj, heq⟩
  refine ⟨iso.symm.toEquiv.toEmbedding.trans emb, ?_, iso u, iso v,
    (iso.map_rel_iff).mpr hadj, ?_⟩
  · intro a b hab
    exact hhom (iso.symm a) (iso.symm b) ((iso.symm.map_rel_iff).mpr hab)
  · simpa using heq

/-- `G` is weakly `H`-saturated in the complete graph `⊤` on `β`: missing edges can be added one by
one, each creating a new copy of `H`, until `⊤` is reached. -/
inductive WeaklySaturated (H : SimpleGraph α) : SimpleGraph β → Prop
  | top : WeaklySaturated H ⊤
  | step {G : SimpleGraph β} {x y : β} (hxy : x ≠ y) (hnot : ¬ G.Adj x y)
      (hcopy : CreatesCopy H G x y) (hnext : WeaklySaturated H (addEdge G x y)) :
      WeaklySaturated H G

/-- A graph `K` is `H`-closed if no missing edge of `K` can create a copy of `H`. -/
def IsClosed (H : SimpleGraph α) (K : SimpleGraph β) : Prop :=
  ∀ x y, x ≠ y → ¬ K.Adj x y → ¬ CreatesCopy H K x y

/-- If `G` is contained in a proper `H`-closed graph `K`, then `G` is not weakly `H`-saturated. -/
theorem not_weaklySaturated_of_le_closed {H : SimpleGraph α} {G K : SimpleGraph β}
    (hle : G ≤ K) (hclosed : IsClosed H K) (hne : K ≠ ⊤) : ¬ WeaklySaturated H G := by
  intro hsat
  induction hsat with
  | top =>
    exact hne (top_unique hle)
  | @step cur x y hxy _ hcopy _ ih =>
    by_cases hadjK : K.Adj x y
    · exact ih (addEdge_le_of_le_of_adj hle hadjK)
    · exact hclosed x y hxy hadjK (hcopy.mono hle)

/-- `PercolatesTo H G G'` holds when `G'` is reachable from `G` by finitely many `H`-bootstrap
edge additions (allowing redundant additions of already-present edges). -/
inductive PercolatesTo (H : SimpleGraph α) : SimpleGraph β → SimpleGraph β → Prop
  | refl (G : SimpleGraph β) : PercolatesTo H G G
  | step {G G' : SimpleGraph β} {x y : β}
      (hcopy : CreatesCopy H G x y)
      (hnext : PercolatesTo H (addEdge G x y) G') :
      PercolatesTo H G G'

lemma PercolatesTo.trans {H : SimpleGraph α} {G Gmid G' : SimpleGraph β}
    (hpre : PercolatesTo H G Gmid) (hpost : PercolatesTo H Gmid G') :
    PercolatesTo H G G' := by
  induction hpre with
  | refl => exact hpost
  | step hcopy _ ih => exact PercolatesTo.step hcopy (ih hpost)

lemma PercolatesTo.weaklySaturated {H : SimpleGraph α} {G : SimpleGraph β}
    (hperc : PercolatesTo H G ⊤) : WeaklySaturated H G := by
  suffices h : ∀ Gcur Gtarget, PercolatesTo H Gcur Gtarget → Gtarget = ⊤ → WeaklySaturated H Gcur from
    h G ⊤ hperc rfl
  intro Gcur Gtarget hrel
  induction hrel with
  | refl Gcur =>
    rintro rfl
    exact WeaklySaturated.top
  | @step Gcur Gtarget x y hcopy _ ih =>
    intro htop
    have hnext := ih htop
    by_cases hadj : Gcur.Adj x y
    · rwa [addEdge_eq_self_of_adj hadj] at hnext
    · exact WeaklySaturated.step hcopy.ne hadj hcopy hnext

/-- Parallel round lemma: if `G ≤ G'` on a finite vertex type and every edge of `G'` missing from
`G` already creates a copy of `H` over `G`, then `PercolatesTo H G G'`. -/
theorem percolatesTo_of_forall_createsCopy [Fintype β]
    {H : SimpleGraph α} {G G' : SimpleGraph β}
    (hle : G ≤ G')
    (hstep : ∀ x y, G'.Adj x y → ¬ G.Adj x y → CreatesCopy H G x y) :
    PercolatesTo H G G' := by
  classical
  suffices h : ∀ count : ℕ, ∀ Gcur : SimpleGraph β,
      Gcur ≤ G' →
      (G'.edgeFinset \ Gcur.edgeFinset).card = count →
      (∀ x y, G'.Adj x y → ¬ Gcur.Adj x y → CreatesCopy H Gcur x y) →
      PercolatesTo H Gcur G' from
    h (G'.edgeFinset \ G.edgeFinset).card G hle rfl hstep
  intro count
  induction count with
  | zero =>
    intro Gcur hcur hcard _
    have hempty : G'.edgeFinset \ Gcur.edgeFinset = ∅ := Finset.card_eq_zero.mp hcard
    have hsub : G'.edgeFinset ⊆ Gcur.edgeFinset := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have heq : Gcur = G' := by
      refine le_antisymm hcur ?_
      intro u v huv
      have hmem : s(u, v) ∈ G'.edgeFinset := by simp [mem_edgeFinset, huv]
      exact (mem_edgeFinset.mp (hsub hmem))
    rw [heq]
    exact PercolatesTo.refl G'
  | succ rem ih =>
    intro Gcur hcur hcard hcurCreates
    have hnonempty : (G'.edgeFinset \ Gcur.edgeFinset).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hnonempty with ⟨edge, hedge⟩
    induction edge using Sym2.ind with
    | _ x y =>
      have hmemG' : G'.Adj x y := by
        have := (Finset.mem_sdiff.mp hedge).1
        exact mem_edgeFinset.mp this
      have hnotGcur : ¬ Gcur.Adj x y := by
        have := (Finset.mem_sdiff.mp hedge).2
        simpa [mem_edgeFinset] using this
      have hcopy : CreatesCopy H Gcur x y := hcurCreates x y hmemG' hnotGcur
      let Gnext := addEdge Gcur x y
      have hnextLe : Gnext ≤ G' := addEdge_le_of_le_of_adj hcur hmemG'
      have hcurLeNext : Gcur ≤ Gnext := le_addEdge Gcur x y
      have hsdiff : G'.edgeFinset \ Gnext.edgeFinset =
          (G'.edgeFinset \ Gcur.edgeFinset).erase s(x, y) := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_sdiff, Finset.mem_erase, mem_edgeFinset, mem_edgeSet,
            Gnext, addEdge_adj]
          constructor
          · rintro ⟨hG', hnotNext⟩
            refine ⟨?_, hG', fun h => hnotNext (Or.inl h)⟩
            intro heq
            exact hnotNext (Or.inr ⟨heq, G'.ne_of_adj hG'⟩)
          · rintro ⟨hne, hG', hnotCur⟩
            refine ⟨hG', ?_⟩
            rintro (h | ⟨heq, _⟩)
            · exact hnotCur h
            · exact hne heq
      have hnextCard : (G'.edgeFinset \ Gnext.edgeFinset).card = rem := by
        rw [hsdiff, Finset.card_erase_of_mem hedge, hcard]
        omega
      have hnextCreates : ∀ u v, G'.Adj u v → ¬ Gnext.Adj u v → CreatesCopy H Gnext u v := by
        intro u v huv hnotNext
        have hnotCur : ¬ Gcur.Adj u v := fun h => hnotNext (hcurLeNext h)
        exact (hcurCreates u v huv hnotCur).mono hcurLeNext
      exact PercolatesTo.step hcopy (ih Gnext hnextLe hnextCard hnextCreates)

lemma WeaklySaturated.map_iso {H : SimpleGraph α} {G : SimpleGraph β} {G' : SimpleGraph γ}
    (iso : G ≃g G') (hsat : WeaklySaturated H G) : WeaklySaturated H G' := by
  induction hsat generalizing G' with
  | top =>
    have htop : G' = ⊤ := by
      ext u v
      simp only [top_adj]
      constructor
      · exact G'.ne_of_adj
      · intro hne
        have hpre : iso.symm u ≠ iso.symm v := fun h => hne (iso.symm.injective h)
        have hadj : (⊤ : SimpleGraph β).Adj (iso.symm u) (iso.symm v) := hpre
        simpa using (iso.map_rel_iff).mpr hadj
    rw [htop]
    exact WeaklySaturated.top
  | @step cur x y hxy hnot hcopy _ ih =>
    have hne' : iso x ≠ iso y := fun h => hxy (iso.injective h)
    have hnot' : ¬ G'.Adj (iso x) (iso y) := fun h => hnot ((iso.map_rel_iff).mp h)
    have hcopy' : CreatesCopy H G' (iso x) (iso y) := hcopy.map_iso iso
    let isoNext : addEdge cur x y ≃g addEdge G' (iso x) (iso y) :=
      { toEquiv := iso.toEquiv
        map_rel_iff' := by
          intro u v
          rw [addEdge_adj, addEdge_adj]
          constructor
          · rintro (h | ⟨heq, hne⟩)
            · exact Or.inl ((iso.map_rel_iff).mp h)
            · right
              refine ⟨?_, fun h => hne (by rw [h])⟩
              rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · rw [iso.injective hu, iso.injective hv]
              · rw [iso.injective hu, iso.injective hv, Sym2.eq_swap]
          · rintro (h | ⟨heq, hne⟩)
            · exact Or.inl ((iso.map_rel_iff).mpr h)
            · right
              refine ⟨?_, fun h => hne (iso.injective h)⟩
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap }
    exact WeaklySaturated.step hne' hnot' hcopy' (ih isoNext)

lemma WeaklySaturated.congr_left {H : SimpleGraph α} {H' : SimpleGraph γ} {G : SimpleGraph β}
    (iso : H ≃g H') (hsat : WeaklySaturated H G) : WeaklySaturated H' G := by
  induction hsat with
  | top => exact WeaklySaturated.top
  | step hxy hnot hcopy _ ih =>
    exact WeaklySaturated.step hxy hnot (hcopy.congr_left iso) ih

open Classical in
lemma edgeFinset_card_congr [Fintype α] [Fintype γ] {H : SimpleGraph α} {H' : SimpleGraph γ}
    (iso : H ≃g H') : H'.edgeFinset.card = H.edgeFinset.card := by
  refine Finset.card_bij (fun e _ => Sym2.map iso.symm e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, Sym2.map_mk] at he ⊢
      exact (iso.symm.map_rel_iff).mpr he
  · intro eA _ eB _ heq
    have hcomp : Sym2.map iso (Sym2.map iso.symm eA) = Sym2.map iso (Sym2.map iso.symm eB) :=
      congrArg (Sym2.map iso) heq
    simpa [Sym2.map_map] using hcomp
  · intro e he
    refine ⟨Sym2.map iso e, ?_, by simp [Sym2.map_map]⟩
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, Sym2.map_mk] at he ⊢
      exact (iso.map_rel_iff).mpr he

open Classical in
/-- Minimum weakly saturated graph (Vasquez, `arXiv:2609.01851`, Section 2.1): there exists a
complete host graph on `hostOrder ≥ |V(H)|` vertices containing a weakly `H`-saturated spanning
subgraph with `|E(H)| - 1` edges (written `|E(G)| + 1 = |E(H)|` so edgeless graphs are excluded). -/
def IsMinimumWeaklySaturated [Fintype α] (H : SimpleGraph α) : Prop :=
  ∃ (hostOrder : ℕ) (_ : Fintype.card α ≤ hostOrder) (G : SimpleGraph (Fin hostOrder)),
    G.edgeFinset.card + 1 = H.edgeFinset.card ∧ WeaklySaturated H G

open Classical in
/-- Totally minimum weakly saturated graph (Vasquez, `arXiv:2609.01851`, Section 2.1): for every
`hostOrder ≥ |V(H)|`, the complete graph on `hostOrder` vertices contains a weakly `H`-saturated
spanning subgraph with `|E(H)| - 1` edges (written `|E(G)| + 1 = |E(H)|` so edgeless graphs are
excluded). -/
def IsTotallyMinimumWeaklySaturated [Fintype α] (H : SimpleGraph α) : Prop :=
  ∀ (hostOrder : ℕ), Fintype.card α ≤ hostOrder →
    ∃ G : SimpleGraph (Fin hostOrder),
      G.edgeFinset.card + 1 = H.edgeFinset.card ∧ WeaklySaturated H G

lemma IsTotallyMinimumWeaklySaturated.isMinimumWeaklySaturated [Fintype α] {H : SimpleGraph α}
    (htot : IsTotallyMinimumWeaklySaturated H) : IsMinimumWeaklySaturated H := by
  rcases htot (Fintype.card α) le_rfl with ⟨G, hcard, hsat⟩
  exact ⟨Fintype.card α, le_rfl, G, hcard, hsat⟩

lemma IsMinimumWeaklySaturated.congr [Fintype α] [Fintype γ] {H : SimpleGraph α}
    {H' : SimpleGraph γ} (iso : H ≃g H') (hmin : IsMinimumWeaklySaturated H) :
    IsMinimumWeaklySaturated H' := by
  classical
  rcases hmin with ⟨hostOrder, hle, G, hcard, hsat⟩
  have hcardV : Fintype.card γ = Fintype.card α := Fintype.card_congr iso.symm.toEquiv
  have hcardE : H'.edgeFinset.card = H.edgeFinset.card := edgeFinset_card_congr iso
  exact ⟨hostOrder, hcardV ▸ hle, G, hcardE ▸ hcard, hsat.congr_left iso⟩

lemma IsTotallyMinimumWeaklySaturated.congr [Fintype α] [Fintype γ] {H : SimpleGraph α}
    {H' : SimpleGraph γ} (iso : H ≃g H') (htot : IsTotallyMinimumWeaklySaturated H) :
    IsTotallyMinimumWeaklySaturated H' := by
  classical
  intro hostOrder hle
  have hcardV : Fintype.card γ = Fintype.card α := Fintype.card_congr iso.symm.toEquiv
  rcases htot hostOrder (hcardV ▸ hle) with ⟨G, hcard, hsat⟩
  have hcardE : H'.edgeFinset.card = H.edgeFinset.card := edgeFinset_card_congr iso
  exact ⟨G, hcardE ▸ hcard, hsat.congr_left iso⟩

/-- Disjoint union of `H` with `isolates` isolated vertices (`H ⊔ isolates K_1`). -/
def embedWithIsolates (H : SimpleGraph α) (isolates : ℕ) : SimpleGraph (α ⊕ Fin isolates) where
  Adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b => H.Adj a b
    | _, _ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v
    · exact h.symm
    · exact h.elim
    · exact h.elim
    · exact h.elim⟩
  loopless := ⟨by
    intro u
    cases u <;> simp⟩

@[simp]
lemma embedWithIsolates_adj_inl_inl {H : SimpleGraph α} {isolates : ℕ} {a b : α} :
    (embedWithIsolates H isolates).Adj (Sum.inl a) (Sum.inl b) ↔ H.Adj a b := Iff.rfl

@[simp]
lemma embedWithIsolates_adj_inr_left {H : SimpleGraph α} {isolates : ℕ}
    {j : Fin isolates} {v : α ⊕ Fin isolates} :
    ¬ (embedWithIsolates H isolates).Adj (Sum.inr j) v := by
  cases v <;> simp [embedWithIsolates]

@[simp]
lemma embedWithIsolates_adj_inr_right {H : SimpleGraph α} {isolates : ℕ}
    {u : α ⊕ Fin isolates} {j : Fin isolates} :
    ¬ (embedWithIsolates H isolates).Adj u (Sum.inr j) := by
  cases u <;> simp [embedWithIsolates]

open Classical in
lemma embedWithIsolates_edgeFinset_card [Fintype α] (H : SimpleGraph α) (isolates : ℕ) :
    (embedWithIsolates H isolates).edgeFinset.card = H.edgeFinset.card := by
  refine (Finset.card_bij (fun e _ => Sym2.map Sum.inl e) ?_ ?_ ?_).symm
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, Sym2.map_mk] at he ⊢
      exact he
  · intro eA _ eB _ heq
    exact Sym2.map.injective Sum.inl_injective heq
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet] at he
      cases u with
      | inr j => exact (embedWithIsolates_adj_inr_left he).elim
      | inl a =>
        cases v with
        | inr j => exact (embedWithIsolates_adj_inr_right he).elim
        | inl b =>
          exact ⟨s(a, b), by rw [mem_edgeFinset]; exact he, rfl⟩

open Classical in
/-- Deleting a single edge from `embedWithIsolates H isolates` produces a graph with `|E(H)| - 1`
edges that weakly `H`-saturates whenever `embedWithIsolates H isolates` does. -/
lemma exists_min_weaklySaturated_of_embedWithIsolates [Fintype α] {H : SimpleGraph α}
    (hedge : ∃ u v, H.Adj u v) {isolates : ℕ}
    (hsat : WeaklySaturated H (embedWithIsolates H isolates)) :
    ∃ G : SimpleGraph (Fin (Fintype.card α + isolates)),
      G.edgeFinset.card + 1 = H.edgeFinset.card ∧ WeaklySaturated H G := by
  rcases hedge with ⟨uEdge, vEdge, hadjEdge⟩
  let Gfull := embedWithIsolates H isolates
  let x : α ⊕ Fin isolates := Sum.inl uEdge
  let y : α ⊕ Fin isolates := Sum.inl vEdge
  let Gminus : SimpleGraph (α ⊕ Fin isolates) := Gfull \ SimpleGraph.fromEdgeSet {s(x, y)}
  have hxy : x ≠ y := fun h => H.ne_of_adj hadjEdge (Sum.inl.inj h)
  have hnot : ¬ Gminus.Adj x y := by
    simp [Gminus, SimpleGraph.fromEdgeSet_adj, hxy]
  have hadd : addEdge Gminus x y = Gfull := by
    ext u v
    rw [addEdge_adj]
    simp only [Gminus, sdiff_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hG, _⟩ | ⟨heq, _⟩)
      · exact hG
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadjEdge
        · exact hadjEdge.symm
    · intro hG
      by_cases heq : s(u, v) = s(x, y)
      · exact Or.inr ⟨heq, Gfull.ne_of_adj hG⟩
      · exact Or.inl ⟨hG, fun h => heq h.1⟩
  have hcopy : CreatesCopy H Gminus x y := by
    refine ⟨Function.Embedding.inl, ?_, uEdge, vEdge, hadjEdge, rfl⟩
    intro a b hab
    rw [hadd]
    exact hab
  have hsatMinus : WeaklySaturated H Gminus :=
    WeaklySaturated.step hxy hnot hcopy (hadd ▸ hsat)
  have hcardAdd : (addEdge Gminus x y).edgeFinset.card = Gminus.edgeFinset.card + 1 := by
    convert edgeFinset_addEdge_card Gminus hxy hnot
  have hcardMinus : Gminus.edgeFinset.card + 1 = H.edgeFinset.card := by
    have haddEq : (addEdge Gminus x y).edgeFinset.card = H.edgeFinset.card := by
      rw [← embedWithIsolates_edgeFinset_card H isolates]
      convert congrArg (fun K : SimpleGraph (α ⊕ Fin isolates) => K.edgeFinset.card) hadd
    omega
  have hcardSum : Fintype.card (α ⊕ Fin isolates) = Fintype.card α + isolates := by
    simp [Fintype.card_sum]
  let eqv : (α ⊕ Fin isolates) ≃ Fin (Fintype.card α + isolates) :=
    Fintype.equivFinOfCardEq hcardSum
  let Gfin : SimpleGraph (Fin (Fintype.card α + isolates)) :=
    Gminus.map eqv.toEmbedding
  let iso : Gminus ≃g Gfin :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro u v
        simp only [Gfin, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨a, b, hab, ha, hb⟩
          rw [← eqv.injective ha, ← eqv.injective hb]
          exact hab
        · intro huv
          exact ⟨u, v, huv, rfl, rfl⟩ }
  refine ⟨Gfin, ?_, hsatMinus.map_iso iso⟩
  have hcardEq : Gfin.edgeFinset.card = Gminus.edgeFinset.card := by
    convert edgeFinset_card_congr iso
  have hcardFin : Gfin.edgeFinset.card + 1 = H.edgeFinset.card := by
    rw [hcardEq]
    exact hcardMinus
  convert hcardFin

open Classical in
/-- Conversely, any weakly `H`-saturated graph on `hostOrder ≥ |V(H)|` vertices with `|E(H)| - 1`
edges enters a graph isomorphic to `embedWithIsolates H (hostOrder - |V(H)|)` at its very first
step, so `embedWithIsolates H (hostOrder - |V(H)|)` is weakly `H`-saturated. -/
lemma weaklySaturated_embedWithIsolates_of_min [Fintype α] {H : SimpleGraph α}
    {hostOrder : ℕ} (hle : Fintype.card α ≤ hostOrder)
    {G : SimpleGraph (Fin hostOrder)} (hcard : G.edgeFinset.card + 1 = H.edgeFinset.card)
    (hsat : WeaklySaturated H G) :
    WeaklySaturated H (embedWithIsolates H (hostOrder - Fintype.card α)) := by
  cases hsat with
  | top =>
    exfalso
    let embFin : α ↪ Fin hostOrder :=
      (Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb hle)
    have hleEdges : H.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin hostOrder)).edgeFinset.card := by
      refine Finset.card_le_card_of_injOn (Sym2.map embFin) ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_coe, mem_edgeFinset, mem_edgeSet, Sym2.map_mk, top_adj] at he ⊢
          exact fun h => H.ne_of_adj he (embFin.injective h)
      · intro eA _ eB _ heq
        exact Sym2.map.injective embFin.injective heq
    have htopCard : (⊤ : SimpleGraph (Fin hostOrder)).edgeFinset.card + 1 = H.edgeFinset.card := by
      convert hcard
    omega
  | @step _ x y hxy hnot hcopy hnext =>
    let Gstep := addEdge G x y
    have hstepCard : Gstep.edgeFinset.card = H.edgeFinset.card := by
      have hadd := edgeFinset_addEdge_card G hxy hnot
      change Gstep.edgeFinset.card = G.edgeFinset.card + 1 at hadd
      omega
    rcases hcopy with ⟨emb, hhom, _⟩
    have hmapSub : H.edgeFinset.image (Sym2.map emb) ⊆ Gstep.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨ePre, hePre, rfl⟩
      induction ePre using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeFinset, mem_edgeSet, Sym2.map_mk] at hePre ⊢
        exact hhom u v hePre
    have hmapCard : (H.edgeFinset.image (Sym2.map emb)).card = Gstep.edgeFinset.card := by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective emb.injective), hstepCard]
    have hmapEq : H.edgeFinset.image (Sym2.map emb) = Gstep.edgeFinset :=
      Finset.eq_of_subset_of_card_le hmapSub (by omega)
    let imgSet : Finset (Fin hostOrder) := Finset.univ.image emb
    have himgCard : imgSet.card = Fintype.card α := by
      rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ]
    let compSet : Finset (Fin hostOrder) := Finset.univ \ imgSet
    have hcompCard : compSet.card = hostOrder - Fintype.card α := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, himgCard]
    let compEquiv : Fin (hostOrder - Fintype.card α) ≃ {w : Fin hostOrder // w ∈ compSet} :=
      (Fintype.equivFinOfCardEq (by simp [hcompCard])).symm
    let toFin : α ⊕ Fin (hostOrder - Fintype.card α) → Fin hostOrder
      | Sum.inl a => emb a
      | Sum.inr j => (compEquiv j).val
    have htoFinInj : Function.Injective toFin := by
      intro u v heq
      cases u with
      | inl a =>
        cases v with
        | inl b => exact congrArg Sum.inl (emb.injective heq)
        | inr j =>
          have hmem : emb a ∈ imgSet := Finset.mem_image_of_mem emb (Finset.mem_univ a)
          have hnotmem : (compEquiv j).val ∉ imgSet := (Finset.mem_sdiff.mp (compEquiv j).property).2
          have hvalEq : emb a = (compEquiv j).val := heq
          exact (hnotmem (hvalEq ▸ hmem)).elim
      | inr i =>
        cases v with
        | inl b =>
          have hmem : emb b ∈ imgSet := Finset.mem_image_of_mem emb (Finset.mem_univ b)
          have hnotmem : (compEquiv i).val ∉ imgSet := (Finset.mem_sdiff.mp (compEquiv i).property).2
          have hvalEq : emb b = (compEquiv i).val := heq.symm
          exact (hnotmem (hvalEq ▸ hmem)).elim
        | inr j =>
          exact congrArg Sum.inr (compEquiv.injective (Subtype.ext heq))
    have hcardDom : Fintype.card (α ⊕ Fin (hostOrder - Fintype.card α)) =
        Fintype.card (Fin hostOrder) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    let eqv : (α ⊕ Fin (hostOrder - Fintype.card α)) ≃ Fin hostOrder :=
      Equiv.ofBijective toFin ((Fintype.bijective_iff_injective_and_card toFin).mpr ⟨htoFinInj, hcardDom⟩)
    let isoFwd : embedWithIsolates H (hostOrder - Fintype.card α) ≃g Gstep :=
      { toEquiv := eqv
        map_rel_iff' := by
          intro u v
          constructor
          · intro hadj
            have hmem : s(eqv u, eqv v) ∈ Gstep.edgeFinset := by
              simp [mem_edgeFinset, hadj]
            rw [← hmapEq] at hmem
            rcases Finset.mem_image.mp hmem with ⟨ePre, hePre, heq⟩
            induction ePre using Sym2.ind with
            | _ a b =>
              simp only [mem_edgeFinset, mem_edgeSet] at hePre
              simp only [Sym2.map_mk] at heq
              have haEq : eqv (Sum.inl a) = emb a := rfl
              have hbEq : eqv (Sum.inl b) = emb b := rfl
              rw [← haEq, ← hbEq] at heq
              rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · have hu' := eqv.injective hu
                have hv' := eqv.injective hv
                rw [← hu', ← hv']
                exact hePre
              · have hu' := eqv.injective hu
                have hv' := eqv.injective hv
                rw [← hu', ← hv']
                exact hePre.symm
          · intro hadj
            cases u with
            | inr i => exact (embedWithIsolates_adj_inr_left hadj).elim
            | inl a =>
              cases v with
              | inr j => exact (embedWithIsolates_adj_inr_right hadj).elim
              | inl b => exact hhom a b hadj }
    exact hnext.map_iso isoFwd.symm

/-- Fundamental reduction: a finite simple graph `H` with at least one edge is minimum weakly
saturated if and only if `embedWithIsolates H isolates` is weakly `H`-saturated for some
`isolates : ℕ`. -/
theorem isMinimumWeaklySaturated_iff_exists_embedWithIsolates [Fintype α] {H : SimpleGraph α}
    (hedge : ∃ u v, H.Adj u v) :
    IsMinimumWeaklySaturated H ↔ ∃ isolates : ℕ, WeaklySaturated H (embedWithIsolates H isolates) := by
  constructor
  · rintro ⟨hostOrder, hle, G, hcard, hsat⟩
    exact ⟨hostOrder - Fintype.card α, weaklySaturated_embedWithIsolates_of_min hle hcard hsat⟩
  · rintro ⟨isolates, hsat⟩
    rcases exists_min_weaklySaturated_of_embedWithIsolates hedge hsat with ⟨G, hcard, hsatG⟩
    exact ⟨Fintype.card α + isolates, Nat.le_add_right _ _, G, hcard, hsatG⟩

/-- Fundamental reduction for total minimum weak saturation: a finite simple graph `H` with at least
one edge is totally minimum weakly saturated if and only if `embedWithIsolates H isolates` is weakly
`H`-saturated for every `isolates : ℕ`. -/
theorem isTotallyMinimumWeaklySaturated_iff_forall_embedWithIsolates [Fintype α] {H : SimpleGraph α}
    (hedge : ∃ u v, H.Adj u v) :
    IsTotallyMinimumWeaklySaturated H ↔
      ∀ isolates : ℕ, WeaklySaturated H (embedWithIsolates H isolates) := by
  constructor
  · intro htot isolates
    rcases htot (Fintype.card α + isolates) (Nat.le_add_right _ _) with ⟨G, hcard, hsat⟩
    have hsub := weaklySaturated_embedWithIsolates_of_min (Nat.le_add_right _ _) hcard hsat
    have hsimp : Fintype.card α + isolates - Fintype.card α = isolates := Nat.add_sub_cancel_left _ _
    exact hsimp ▸ hsub
  · intro hall hostOrder hle
    have hsat := hall (hostOrder - Fintype.card α)
    rcases exists_min_weaklySaturated_of_embedWithIsolates hedge hsat with ⟨G, hcard, hsatG⟩
    have hadd : Fintype.card α + (hostOrder - Fintype.card α) = hostOrder := Nat.add_sub_of_le hle
    exact hadd ▸ ⟨G, hcard, hsatG⟩

end WeakSaturation

section DoubleBroom

/-- Vertices of the double broom `B(leftLeaves, rightLeaves, spineLen)`: a path backbone of
`spineLen + 1` vertices together with `leftLeaves` leaves attached to `spine 0` and `rightLeaves`
leaves attached to `spine spineLen`. -/
inductive DoubleBroomVertex (leftLeaves rightLeaves spineLen : ℕ) : Type
  | spine (idx : Fin (spineLen + 1))
  | leftLeaf (idx : Fin leftLeaves)
  | rightLeaf (idx : Fin rightLeaves)
  deriving DecidableEq

/-- Canonical equivalence between `DoubleBroomVertex` and a sum of `Fin` types. -/
def doubleBroomVertexEquiv (leftLeaves rightLeaves spineLen : ℕ) :
    DoubleBroomVertex leftLeaves rightLeaves spineLen ≃
      Fin (spineLen + 1) ⊕ (Fin leftLeaves ⊕ Fin rightLeaves) where
  toFun
    | .spine idx => Sum.inl idx
    | .leftLeaf idx => Sum.inr (Sum.inl idx)
    | .rightLeaf idx => Sum.inr (Sum.inr idx)
  invFun
    | Sum.inl idx => .spine idx
    | Sum.inr (Sum.inl idx) => .leftLeaf idx
    | Sum.inr (Sum.inr idx) => .rightLeaf idx
  left_inv := by intro v; cases v <;> rfl
  right_inv := by rintro (idx | idx | idx) <;> rfl

instance instFintypeDoubleBroomVertex (leftLeaves rightLeaves spineLen : ℕ) :
    Fintype (DoubleBroomVertex leftLeaves rightLeaves spineLen) :=
  Fintype.ofEquiv _ (doubleBroomVertexEquiv leftLeaves rightLeaves spineLen).symm

lemma card_doubleBroomVertex (leftLeaves rightLeaves spineLen : ℕ) :
    Fintype.card (DoubleBroomVertex leftLeaves rightLeaves spineLen) =
      leftLeaves + rightLeaves + spineLen + 1 := by
  rw [Fintype.card_congr (doubleBroomVertexEquiv leftLeaves rightLeaves spineLen)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Adjacency relation of the double broom `B(leftLeaves, rightLeaves, spineLen)`. -/
def doubleBroomAdj (leftLeaves rightLeaves spineLen : ℕ) :
    DoubleBroomVertex leftLeaves rightLeaves spineLen →
    DoubleBroomVertex leftLeaves rightLeaves spineLen → Prop
  | .spine idxA, .spine idxB => idxA.val + 1 = idxB.val ∨ idxB.val + 1 = idxA.val
  | .leftLeaf _, .spine idx => idx.val = 0
  | .spine idx, .leftLeaf _ => idx.val = 0
  | .rightLeaf _, .spine idx => idx.val = spineLen
  | .spine idx, .rightLeaf _ => idx.val = spineLen
  | _, _ => False

instance instDecidableRelDoubleBroomAdj (leftLeaves rightLeaves spineLen : ℕ) :
    DecidableRel (doubleBroomAdj leftLeaves rightLeaves spineLen) := by
  intro u v
  cases u <;> cases v <;> unfold doubleBroomAdj <;> infer_instance

/-- The double broom graph `B(leftLeaves, rightLeaves, spineLen)`: an `leftLeaves`-star and a
`rightLeaves`-star whose centers are joined by a path of `spineLen` edges. -/
def doubleBroom (leftLeaves rightLeaves spineLen : ℕ) :
    SimpleGraph (DoubleBroomVertex leftLeaves rightLeaves spineLen) where
  Adj := doubleBroomAdj leftLeaves rightLeaves spineLen
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp [doubleBroomAdj] at h ⊢ <;> omega⟩
  loopless := ⟨by
    intro u
    cases u <;> simp [doubleBroomAdj]⟩

instance instDecidableRelDoubleBroom (leftLeaves rightLeaves spineLen : ℕ) :
    DecidableRel (doubleBroom leftLeaves rightLeaves spineLen).Adj :=
  instDecidableRelDoubleBroomAdj leftLeaves rightLeaves spineLen

lemma doubleBroom_has_edge {leftLeaves rightLeaves spineLen : ℕ} (hspine : 1 ≤ spineLen) :
    ∃ u v, (doubleBroom leftLeaves rightLeaves spineLen).Adj u v :=
  ⟨.spine ⟨0, by omega⟩, .spine ⟨1, by omega⟩, Or.inl rfl⟩

/-- Exact edge count of the double broom `B(leftLeaves, rightLeaves, spineLen)`. -/
theorem doubleBroom_edgeFinset_card (leftLeaves rightLeaves spineLen : ℕ) :
    (doubleBroom leftLeaves rightLeaves spineLen).edgeFinset.card =
      leftLeaves + rightLeaves + spineLen := by
  classical
  let toEdge : Fin spineLen ⊕ (Fin leftLeaves ⊕ Fin rightLeaves) →
      Sym2 (DoubleBroomVertex leftLeaves rightLeaves spineLen)
    | Sum.inl idx => s(.spine idx.castSucc, .spine idx.succ)
    | Sum.inr (Sum.inl idx) => s(.leftLeaf idx, .spine ⟨0, Nat.succ_pos _⟩)
    | Sum.inr (Sum.inr idx) => s(.rightLeaf idx, .spine ⟨spineLen, Nat.lt_succ_self _⟩)
  have hcard :
      (Finset.univ : Finset (Fin spineLen ⊕ (Fin leftLeaves ⊕ Fin rightLeaves))).card =
        (doubleBroom leftLeaves rightLeaves spineLen).edgeFinset.card := by
    refine Finset.card_bij (fun item _ => toEdge item) ?_ ?_ ?_
    · rintro (idx | idx | idx) _
      · rw [mem_edgeFinset]
        exact Or.inl rfl
      · rw [mem_edgeFinset]
        exact rfl
      · rw [mem_edgeFinset]
        exact rfl
    · rintro (idxA | idxA | idxA) _ (idxB | idxB | idxB) _ heq
      · simp only [toEdge, Sym2.eq_iff] at heq
        rcases heq with ⟨hA, _⟩ | ⟨hA, hB⟩
        · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj hA)
          exact congrArg Sum.inl (Fin.ext hv)
        · have hvA := congrArg Fin.val (DoubleBroomVertex.spine.inj hA)
          have hvB := congrArg Fin.val (DoubleBroomVertex.spine.inj hB)
          simp at hvA hvB
          omega
      · simp [toEdge] at heq
      · simp [toEdge] at heq
      · simp [toEdge] at heq
      · simp only [toEdge, Sym2.eq_iff] at heq
        rcases heq with ⟨hA, _⟩ | ⟨hA, _⟩
        · exact congrArg (Sum.inr ∘ Sum.inl) (DoubleBroomVertex.leftLeaf.inj hA)
        · cases hA
      · simp [toEdge] at heq
      · simp [toEdge] at heq
      · simp [toEdge] at heq
      · simp only [toEdge, Sym2.eq_iff] at heq
        rcases heq with ⟨hA, _⟩ | ⟨hA, _⟩
        · exact congrArg (Sum.inr ∘ Sum.inr) (DoubleBroomVertex.rightLeaf.inj hA)
        · cases hA
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeFinset, mem_edgeSet] at he
        cases u with
        | spine idxA =>
          cases v with
          | spine idxB =>
            rcases he with hlt | hgt
            · refine ⟨Sum.inl ⟨idxA.val, by omega⟩, Finset.mem_univ _, ?_⟩
              simp only [toEdge, Sym2.eq_iff]
              left
              exact ⟨rfl, congrArg DoubleBroomVertex.spine (Fin.ext (by simp [hlt]))⟩
            · refine ⟨Sum.inl ⟨idxB.val, by omega⟩, Finset.mem_univ _, ?_⟩
              simp only [toEdge, Sym2.eq_iff]
              right
              exact ⟨rfl, congrArg DoubleBroomVertex.spine (Fin.ext (by simp [hgt]))⟩
          | leftLeaf leafIdx =>
            have hzero : idxA.val = 0 := he
            refine ⟨Sum.inr (Sum.inl leafIdx), Finset.mem_univ _, ?_⟩
            simp only [toEdge, Sym2.eq_iff]
            right
            exact ⟨trivial, congrArg DoubleBroomVertex.spine (Fin.ext hzero.symm)⟩
          | rightLeaf leafIdx =>
            have hend : idxA.val = spineLen := he
            refine ⟨Sum.inr (Sum.inr leafIdx), Finset.mem_univ _, ?_⟩
            simp only [toEdge, Sym2.eq_iff]
            right
            exact ⟨trivial, congrArg DoubleBroomVertex.spine (Fin.ext hend.symm)⟩
        | leftLeaf leafIdx =>
          cases v with
          | spine idxB =>
            have hzero : idxB.val = 0 := he
            refine ⟨Sum.inr (Sum.inl leafIdx), Finset.mem_univ _, ?_⟩
            simp only [toEdge, Sym2.eq_iff]
            left
            exact ⟨trivial, congrArg DoubleBroomVertex.spine (Fin.ext hzero.symm)⟩
          | leftLeaf _ => exact he.elim
          | rightLeaf _ => exact he.elim
        | rightLeaf leafIdx =>
          cases v with
          | spine idxB =>
            have hend : idxB.val = spineLen := he
            refine ⟨Sum.inr (Sum.inr leafIdx), Finset.mem_univ _, ?_⟩
            simp only [toEdge, Sym2.eq_iff]
            left
            exact ⟨trivial, congrArg DoubleBroomVertex.spine (Fin.ext hend.symm)⟩
          | leftLeaf _ => exact he.elim
          | rightLeaf _ => exact he.elim
  rw [← hcard, Finset.card_univ]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Reversing the backbone gives an isomorphism
`doubleBroom leftLeaves rightLeaves spineLen ≃g doubleBroom rightLeaves leftLeaves spineLen`. -/
def doubleBroom_symm (leftLeaves rightLeaves spineLen : ℕ) :
    doubleBroom leftLeaves rightLeaves spineLen ≃g
      doubleBroom rightLeaves leftLeaves spineLen where
  toFun
    | .spine idx => .spine ⟨spineLen - idx.val, by omega⟩
    | .leftLeaf idx => .rightLeaf idx
    | .rightLeaf idx => .leftLeaf idx
  invFun
    | .spine idx => .spine ⟨spineLen - idx.val, by omega⟩
    | .leftLeaf idx => .rightLeaf idx
    | .rightLeaf idx => .leftLeaf idx
  left_inv := by
    intro v
    cases v with
    | spine idx =>
      simp only [DoubleBroomVertex.spine.injEq]
      ext
      dsimp
      omega
    | leftLeaf _ => rfl
    | rightLeaf _ => rfl
  right_inv := by
    intro v
    cases v with
    | spine idx =>
      simp only [DoubleBroomVertex.spine.injEq]
      ext
      dsimp
      omega
    | leftLeaf _ => rfl
    | rightLeaf _ => rfl
  map_rel_iff' := by
    intro u v
    cases u with
    | spine idxA =>
      cases v with
      | spine idxB =>
        dsimp [doubleBroom, doubleBroomAdj]
        have hA := idxA.isLt
        have hB := idxB.isLt
        omega
      | leftLeaf _ =>
        dsimp [doubleBroom, doubleBroomAdj]
        have hA := idxA.isLt
        omega
      | rightLeaf _ =>
        dsimp [doubleBroom, doubleBroomAdj]
        have hA := idxA.isLt
        omega
    | leftLeaf _ =>
      cases v with
      | spine idxB =>
        dsimp [doubleBroom, doubleBroomAdj]
        have hB := idxB.isLt
        omega
      | leftLeaf _ => simp [doubleBroom, doubleBroomAdj]
      | rightLeaf _ => simp [doubleBroom, doubleBroomAdj]
    | rightLeaf _ =>
      cases v with
      | spine idxB =>
        dsimp [doubleBroom, doubleBroomAdj]
        have hB := idxB.isLt
        omega
      | leftLeaf _ => simp [doubleBroom, doubleBroomAdj]
      | rightLeaf _ => simp [doubleBroom, doubleBroomAdj]

/-- In a nondegenerate double broom (`leftLeaves, rightLeaves, spineLen ≥ 1`), the vertices of
degree at least `2` are precisely the `spineLen + 1` spine vertices. -/
lemma doubleBroom_degree_ge_two_iff {leftLeaves rightLeaves spineLen : ℕ}
    (hleft : 1 ≤ leftLeaves) (hright : 1 ≤ rightLeaves) (hspine : 1 ≤ spineLen)
    (v : DoubleBroomVertex leftLeaves rightLeaves spineLen) :
    2 ≤ (doubleBroom leftLeaves rightLeaves spineLen).degree v ↔
      ∃ idx : Fin (spineLen + 1), v = .spine idx := by
  classical
  cases v with
  | leftLeaf leafIdx =>
    constructor
    · intro hdeg
      have hsub : (doubleBroom leftLeaves rightLeaves spineLen).neighborFinset (.leftLeaf leafIdx) ⊆
          {.spine ⟨0, Nat.succ_pos _⟩} := by
        intro w hw
        rw [mem_neighborFinset] at hw
        cases w with
        | spine idx =>
          simp only [Finset.mem_singleton, DoubleBroomVertex.spine.injEq]
          exact Fin.ext hw
        | leftLeaf _ => exact hw.elim
        | rightLeaf _ => exact hw.elim
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      change ((doubleBroom leftLeaves rightLeaves spineLen).neighborFinset (.leftLeaf leafIdx)).card ≥ 2 at hdeg
      omega
    · rintro ⟨_, h⟩
      cases h
  | rightLeaf leafIdx =>
    constructor
    · intro hdeg
      have hsub : (doubleBroom leftLeaves rightLeaves spineLen).neighborFinset (.rightLeaf leafIdx) ⊆
          {.spine ⟨spineLen, Nat.lt_succ_self _⟩} := by
        intro w hw
        rw [mem_neighborFinset] at hw
        cases w with
        | spine idx =>
          simp only [Finset.mem_singleton, DoubleBroomVertex.spine.injEq]
          exact Fin.ext hw
        | leftLeaf _ => exact hw.elim
        | rightLeaf _ => exact hw.elim
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      change ((doubleBroom leftLeaves rightLeaves spineLen).neighborFinset (.rightLeaf leafIdx)).card ≥ 2 at hdeg
      omega
    · rintro ⟨_, h⟩
      cases h
  | spine idx =>
    constructor
    · intro _
      exact ⟨idx, rfl⟩
    · intro _
      change 2 ≤ ((doubleBroom leftLeaves rightLeaves spineLen).neighborFinset (.spine idx)).card
      by_cases hzero : idx.val = 0
      · have hpair :
            ({DoubleBroomVertex.leftLeaf ⟨0, hleft⟩,
              DoubleBroomVertex.spine ⟨1, by omega⟩} :
              Finset (DoubleBroomVertex leftLeaves rightLeaves spineLen)) ⊆
            (doubleBroom leftLeaves rightLeaves spineLen).neighborFinset (.spine idx) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [mem_neighborFinset]
          rcases hw with rfl | rfl
          · exact hzero
          · exact Or.inl (by dsimp; omega)
        have hcard :
            ({DoubleBroomVertex.leftLeaf ⟨0, hleft⟩,
              DoubleBroomVertex.spine ⟨1, by omega⟩} :
              Finset (DoubleBroomVertex leftLeaves rightLeaves spineLen)).card = 2 := by
          rw [Finset.card_pair]
          intro h
          cases h
        exact hcard ▸ Finset.card_le_card hpair
      · by_cases hend : idx.val = spineLen
        · have hpair :
              ({DoubleBroomVertex.rightLeaf ⟨0, hright⟩,
                DoubleBroomVertex.spine ⟨spineLen - 1, by omega⟩} :
                Finset (DoubleBroomVertex leftLeaves rightLeaves spineLen)) ⊆
              (doubleBroom leftLeaves rightLeaves spineLen).neighborFinset (.spine idx) := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rw [mem_neighborFinset]
            rcases hw with rfl | rfl
            · exact hend
            · exact Or.inr (by dsimp; omega)
          have hcard :
              ({DoubleBroomVertex.rightLeaf ⟨0, hright⟩,
                DoubleBroomVertex.spine ⟨spineLen - 1, by omega⟩} :
                Finset (DoubleBroomVertex leftLeaves rightLeaves spineLen)).card = 2 := by
            rw [Finset.card_pair]
            intro h
            cases h
          exact hcard ▸ Finset.card_le_card hpair
        · have hpair :
              ({DoubleBroomVertex.spine ⟨idx.val - 1, by omega⟩,
                DoubleBroomVertex.spine ⟨idx.val + 1, by omega⟩} :
                Finset (DoubleBroomVertex leftLeaves rightLeaves spineLen)) ⊆
              (doubleBroom leftLeaves rightLeaves spineLen).neighborFinset (.spine idx) := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rw [mem_neighborFinset]
            rcases hw with rfl | rfl
            · exact Or.inr (by dsimp; omega)
            · exact Or.inl rfl
          have hcard :
              ({DoubleBroomVertex.spine ⟨idx.val - 1, by omega⟩,
                DoubleBroomVertex.spine ⟨idx.val + 1, by omega⟩} :
                Finset (DoubleBroomVertex leftLeaves rightLeaves spineLen)).card = 2 := by
            rw [Finset.card_pair]
            intro h
            have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj h)
            dsimp at hv
            omega
          exact hcard ▸ Finset.card_le_card hpair

lemma doubleBroom_card_degree_ge_two {leftLeaves rightLeaves spineLen : ℕ}
    (hleft : 1 ≤ leftLeaves) (hright : 1 ≤ rightLeaves) (hspine : 1 ≤ spineLen) :
    (Finset.univ.filter (fun v => 2 ≤ (doubleBroom leftLeaves rightLeaves spineLen).degree v)).card =
      spineLen + 1 := by
  classical
  have hbij :
      (Finset.univ : Finset (Fin (spineLen + 1))).card =
        (Finset.univ.filter (fun v => 2 ≤ (doubleBroom leftLeaves rightLeaves spineLen).degree v)).card := by
    refine Finset.card_bij (fun idx _ => DoubleBroomVertex.spine idx) ?_ ?_ ?_
    · intro idx _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (doubleBroom_degree_ge_two_iff hleft hright hspine (.spine idx)).mpr ⟨idx, rfl⟩
    · intro idxA _ idxB _ heq
      exact DoubleBroomVertex.spine.inj heq
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases (doubleBroom_degree_ge_two_iff hleft hright hspine v).mp hv with ⟨idx, rfl⟩
      exact ⟨idx, Finset.mem_univ idx, rfl⟩
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

/-- Any graph isomorphism between nondegenerate double brooms preserves the backbone length. -/
theorem doubleBroom_spineLen_eq_of_iso
    {leftA rightA spineA leftB rightB spineB : ℕ}
    (hleftA : 1 ≤ leftA) (hrightA : 1 ≤ rightA) (hspineA : 1 ≤ spineA)
    (hleftB : 1 ≤ leftB) (hrightB : 1 ≤ rightB) (hspineB : 1 ≤ spineB)
    (iso : doubleBroom leftA rightA spineA ≃g doubleBroom leftB rightB spineB) :
    spineA = spineB := by
  classical
  have hdeg : ∀ v, (doubleBroom leftB rightB spineB).degree (iso v) =
      (doubleBroom leftA rightA spineA).degree v := by
    intro v
    exact iso.degree_eq v
  have hbij :
      (Finset.univ.filter (fun v => 2 ≤ (doubleBroom leftA rightA spineA).degree v)).card =
      (Finset.univ.filter (fun w => 2 ≤ (doubleBroom leftB rightB spineB).degree w)).card := by
    refine Finset.card_bij (fun v _ => iso v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [hdeg v]
      exact hv
    · intro u _ v _ heq
      exact iso.injective heq
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨iso.symm w, ?_, iso.apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h := hdeg (iso.symm w)
      rw [iso.apply_symm_apply w] at h
      omega
  rw [doubleBroom_card_degree_ge_two hleftA hrightA hspineA,
    doubleBroom_card_degree_ge_two hleftB hrightB hspineB] at hbij
  omega

end DoubleBroom

end TruthMines.DoubleBroomWeakSaturation
