module

public import TruthMines.Results.MetricTSPOneTwoGap.FractionalTwoMatching

/-!
# `2`-Regular Cycle Decomposition and Balinski Half-Integrality for `(1,2)`-TSP

Proves that any `2`-regular off-diagonal edge set decomposes into pairwise vertex-disjoint simple
cycles of length at least `3`, eliminates even fractional cycles via `±1` alternating
perturbations, proves `y e = 1 / 2` on all remaining odd fractional cycles by alternating-sum
telescoping, and establishes `exists_halfIntegral_f2m` without increasing `lpCost c`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset

/-- An off-diagonal edge set `E ⊆ edgeFinset N` in which every vertex has degree `0` or `2`. -/
def IsTwoRegularEdges {N : ℕ} (E : Finset (Sym2 (Fin N))) : Prop :=
  E ⊆ edgeFinset N ∧
  ∀ v : Fin N,
    (E.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))).card = 0 ∨
    (E.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))).card = 2

/-- Given `s(u, v) ∈ E` in a `2`-regular edge set `E`, `v` has a second neighbor `w ≠ u` with
`s(v, w) ∈ E`, and `{s(u, v), s(v, w)}` exhausts all `E`-edges incident to `v`. -/
lemma exists_other_neighbor_of_twoRegular {N : ℕ} {E : Finset (Sym2 (Fin N))}
    (hReg : IsTwoRegularEdges E) {u v : Fin N} (huvE : s(u, v) ∈ E) :
    ∃ w : Fin N, w ≠ u ∧ w ≠ v ∧ s(v, w) ∈ E ∧
      (E.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))) = {s(u, v), s(v, w)} := by
  classical
  have huv_ne : u ≠ v := mem_edgeFinset_iff.mp (hReg.1 huvE)
  let Iv := E.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))
  have huv_Iv : s(u, v) ∈ Iv :=
    mem_filter.mpr ⟨huvE, (mem_cutEdges_singleton_iff v huv_ne).mpr (Or.inr rfl)⟩
  have hcard2 : Iv.card = 2 := by
    rcases hReg.2 v with h0 | h2
    · exfalso
      change Iv.card = 0 at h0
      have hpos : 0 < Iv.card := Finset.card_pos.mpr ⟨s(u, v), huv_Iv⟩
      omega
    · exact h2
  have hErase1 : (Iv.erase s(u, v)).card = 1 := by
    have := Finset.card_erase_add_one huv_Iv
    omega
  obtain ⟨e₂, he₂_eq⟩ := Finset.card_eq_one.mp hErase1
  have he₂_mem : e₂ ∈ Iv.erase s(u, v) := he₂_eq ▸ mem_singleton_self e₂
  obtain ⟨he₂_ne, he₂_Iv⟩ := mem_erase.mp he₂_mem
  obtain ⟨he₂_E, he₂_cut⟩ := mem_filter.mp he₂_Iv
  have hIv_eq : Iv = {s(u, v), e₂} := by
    ext f
    by_cases hf : f = s(u, v)
    · subst hf; simp [huv_Iv]
    · have : f ∈ Iv ↔ f ∈ Iv.erase s(u, v) := ⟨fun h => mem_erase.mpr ⟨hf, h⟩, mem_of_mem_erase⟩
      rw [this, he₂_eq]
      simp [hf]
  induction e₂ using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := mem_edgeFinset_iff.mp (hReg.1 he₂_E)
    rcases (mem_cutEdges_singleton_iff v hab).mp he₂_cut with hva | hvb
    · rw [← hva] at he₂_E hIv_eq he₂_ne
      have hbu : b ≠ u := fun h => he₂_ne (by rw [h, Sym2.eq_swap])
      exact ⟨b, hbu, hva.symm ▸ hab.symm, he₂_E, hIv_eq⟩
    · have hau : a ≠ u := fun h => he₂_ne (by rw [h, hvb])
      have hswap : s(a, b) = s(v, a) := by rw [hvb, Sym2.eq_swap]
      refine ⟨a, hau, hvb ▸ hab, ?_, ?_⟩
      · rwa [← hswap]
      · rwa [← hswap]

/-- A simple cycle of length `len ≥ 3` in `Fin N`, parameterized injectively by `Fin len`. -/
structure SimpleCycle (N : ℕ) where
  len : ℕ
  len_ge_three : 3 ≤ len
  verts : Fin len → Fin N
  inj : Function.Injective verts

namespace SimpleCycle

def next {N : ℕ} (C : SimpleCycle N) (i : Fin C.len) : Fin C.len :=
  ⟨(i.1 + 1) % C.len, Nat.mod_lt _ (by have := C.len_ge_three; omega)⟩

def prev {N : ℕ} (C : SimpleCycle N) (i : Fin C.len) : Fin C.len :=
  ⟨(i.1 + C.len - 1) % C.len, Nat.mod_lt _ (by have := C.len_ge_three; omega)⟩

lemma next_prev {N : ℕ} (C : SimpleCycle N) (i : Fin C.len) : C.next (C.prev i) = i := by
  ext
  dsimp [next, prev]
  have hlen := C.len_ge_three
  have hi := i.2
  by_cases h0 : i.1 = 0
  · rw [h0, Nat.zero_add]
    have hlt : C.len - 1 < C.len := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have h1 : i.1 + C.len - 1 = (i.1 - 1) + C.len := by omega
    have hlt : i.1 - 1 < C.len := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, show i.1 - 1 + 1 = i.1 by omega,
      Nat.mod_eq_of_lt hi]

lemma prev_next {N : ℕ} (C : SimpleCycle N) (i : Fin C.len) : C.prev (C.next i) = i := by
  ext
  dsimp [next, prev]
  have hlen := C.len_ge_three
  have hi := i.2
  by_cases hlast : i.1 + 1 = C.len
  · rw [hlast, Nat.mod_self, Nat.zero_add]
    have hlt : C.len - 1 < C.len := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · have hlt : i.1 + 1 < C.len := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : i.1 + 1 + C.len - 1 = i.1 + C.len := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

lemma next_ne_self {N : ℕ} (C : SimpleCycle N) (i : Fin C.len) : C.next i ≠ i := by
  intro h
  have hv : ((i.1 + 1) % C.len) = i.1 := congrArg Fin.val h
  have hlen := C.len_ge_three
  have hi := i.2
  by_cases hlast : i.1 + 1 = C.len
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

lemma prev_ne_self {N : ℕ} (C : SimpleCycle N) (i : Fin C.len) : C.prev i ≠ i := by
  intro h
  have := congrArg C.next h
  rw [C.next_prev] at this
  exact C.next_ne_self i this.symm

def edge {N : ℕ} (C : SimpleCycle N) (i : Fin C.len) : Sym2 (Fin N) :=
  s(C.verts i, C.verts (C.next i))

lemma edge_injective {N : ℕ} (C : SimpleCycle N) : Function.Injective C.edge := by
  intro i j hij
  dsimp [edge] at hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact C.inj h1
  · exfalso
    have hij1 : i = C.next j := C.inj h1
    have hij2 : C.next i = j := C.inj h2
    subst hij1
    have hval : ((j.1 + 1) % C.len + 1) % C.len = j.1 := congrArg Fin.val hij2
    have hlen := C.len_ge_three
    have hj := j.2
    by_cases h1lt : j.1 + 1 < C.len
    · rw [Nat.mod_eq_of_lt h1lt] at hval
      by_cases h2lt : j.1 + 2 < C.len
      · rw [Nat.mod_eq_of_lt h2lt] at hval; omega
      · have h2eq : j.1 + 2 = C.len := by omega
        rw [show j.1 + 1 + 1 = C.len by omega, Nat.mod_self] at hval; omega
    · have h1eq : j.1 + 1 = C.len := by omega
      rw [h1eq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega

noncomputable def vertFinset {N : ℕ} (C : SimpleCycle N) : Finset (Fin N) :=
  Finset.univ.image C.verts

noncomputable def cEdgeFinset {N : ℕ} (C : SimpleCycle N) : Finset (Sym2 (Fin N)) :=
  Finset.univ.image C.edge

lemma card_vertFinset {N : ℕ} (C : SimpleCycle N) : C.vertFinset.card = C.len := by
  dsimp [vertFinset]
  rw [Finset.card_image_of_injective _ C.inj, Finset.card_fin]

lemma card_cEdgeFinset {N : ℕ} (C : SimpleCycle N) : C.cEdgeFinset.card = C.len := by
  dsimp [cEdgeFinset]
  rw [Finset.card_image_of_injective _ C.edge_injective, Finset.card_fin]

lemma edge_mem_cutEdges_singleton_iff {N : ℕ} (C : SimpleCycle N) (i : Fin C.len) (v : Fin N) :
    C.edge i ∈ cutEdges ({v} : Finset (Fin N)) ↔ v = C.verts i ∨ v = C.verts (C.next i) := by
  dsimp [edge]
  have hne : C.verts i ≠ C.verts (C.next i) := fun h => C.next_ne_self i (C.inj h).symm
  exact mem_cutEdges_singleton_iff v hne

lemma filter_cEdgeFinset_cut_of_eq {N : ℕ} (C : SimpleCycle N) (i : Fin C.len) :
    (C.cEdgeFinset.filter fun e => e ∈ cutEdges ({C.verts i} : Finset (Fin N))) =
      {C.edge (C.prev i), C.edge i} := by
  classical
  ext e
  simp only [cEdgeFinset, mem_filter, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨j, rfl⟩, hcut⟩
    rw [C.edge_mem_cutEdges_singleton_iff] at hcut
    rcases hcut with h1 | h2
    · right; exact congrArg C.edge (C.inj h1).symm
    · left
      have hj : C.next j = i := (C.inj h2).symm
      rw [← hj, C.prev_next]
  · rintro (rfl | rfl)
    · refine ⟨⟨C.prev i, rfl⟩, (C.edge_mem_cutEdges_singleton_iff _ _).mpr (Or.inr ?_)⟩
      rw [C.next_prev]
    · exact ⟨⟨i, rfl⟩, (C.edge_mem_cutEdges_singleton_iff _ _).mpr (Or.inl rfl)⟩

lemma filter_cEdgeFinset_cut_of_notMem {N : ℕ} (C : SimpleCycle N) {v : Fin N}
    (hv : v ∉ C.vertFinset) :
    (C.cEdgeFinset.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rcases mem_filter.mp he with ⟨heC, hcut⟩
  rcases mem_image.mp heC with ⟨j, _, rfl⟩
  rw [C.edge_mem_cutEdges_singleton_iff] at hcut
  rcases hcut with rfl | rfl
  · exact hv (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
  · exact hv (mem_image.mpr ⟨C.next j, mem_univ _, rfl⟩)

end SimpleCycle

private lemma openChainEdges_prefix_sub {N : ℕ} :
    ∀ (L₁ L₂ : List (Fin N)),
      ∀ e ∈ openChainEdges L₁, e ∈ openChainEdges (L₁ ++ L₂)
  | [], _, _, h => by simp [openChainEdges] at h
  | [_], _, _, h => by simp [openChainEdges] at h
  | a :: b :: tl, L₂, e, he => by
    simp only [List.cons_append, openChainEdges, List.mem_cons] at he ⊢
    rcases he with rfl | htl
    · exact Or.inl rfl
    · exact Or.inr (openChainEdges_prefix_sub (b :: tl) L₂ e htl)

private lemma nodup_prefix_of_append {N : ℕ} {L₁ L₂ : List (Fin N)}
    (h : (L₁ ++ L₂).Nodup) : L₁.Nodup :=
  (List.nodup_append.mp h).1

private lemma getElem_succ_mem_openChainEdges {N : ℕ} :
    ∀ (L : List (Fin N)) (k : ℕ) (hk : k + 1 < L.length),
      s(L[k]'(Nat.lt_of_succ_lt hk), L[k + 1]'hk) ∈ openChainEdges L
  | [], _, hk => by simp at hk
  | [_], _, hk => by simp at hk
  | a :: b :: tl, 0, _ => by simp [openChainEdges]
  | a :: b :: tl, k + 1, hk => by
    have hk' : k + 1 < (b :: tl).length := by simp at hk ⊢; omega
    have ih := getElem_succ_mem_openChainEdges (b :: tl) k hk'
    simp only [openChainEdges, List.mem_cons]
    exact Or.inr ih

private lemma grow_cycle_from_chain {N : ℕ} {E : Finset (Sym2 (Fin N))}
    (hReg : IsTwoRegularEdges E) :
    ∀ (rem : ℕ) (v u : Fin N) (rest : List (Fin N)),
      N - (v :: u :: rest).length ≤ rem →
      (v :: u :: rest).Nodup →
      (∀ e ∈ openChainEdges (v :: u :: rest), e ∈ E) →
      ∃ C : SimpleCycle N, C.cEdgeFinset ⊆ E
  | rem, v, u, rest, hrem, hnd, hE => by
    classical
    have huvE : s(u, v) ∈ E := by
      rw [Sym2.eq_swap]
      exact hE s(v, u) (by simp [openChainEdges])
    obtain ⟨w, hwu, hwv, hvwE, _⟩ := exists_other_neighbor_of_twoRegular hReg huvE
    by_cases hw_mem : w ∈ v :: u :: rest
    · simp only [List.mem_cons] at hw_mem
      rcases hw_mem with rfl | rfl | hw_rest
      · exact absurd rfl hwv
      · exact absurd rfl hwu
      · obtain ⟨mid, tail, hrest_eq⟩ := List.append_of_mem hw_rest
        let L : List (Fin N) := v :: u :: (mid ++ [w])
        have hP_eq : v :: u :: rest = L ++ tail := by
          simp [L, hrest_eq]
        have hL_nd : L.Nodup := nodup_prefix_of_append (hP_eq ▸ hnd)
        have hL_len : 3 ≤ L.length := by simp [L]
        let C : SimpleCycle N :=
          { len := L.length
            len_ge_three := hL_len
            verts := fun i => L[i.1]'i.2
            inj := fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp hij) }
        refine ⟨C, ?_⟩
        intro e he
        rcases mem_image.mp he with ⟨i, _, rfl⟩
        dsimp [SimpleCycle.edge, SimpleCycle.next, C]
        have hi_lt : i.1 < L.length := i.2
        by_cases hlt : i.1 + 1 < L.length
        · have hmod : (i.1 + 1) % L.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
          simp only [hmod]
          have hmemL : s(L[i.1]'hi_lt, L[i.1 + 1]'hlt) ∈ openChainEdges L :=
            getElem_succ_mem_openChainEdges L i.1 hlt
          exact hE _ (hP_eq ▸ openChainEdges_prefix_sub L tail _ hmemL)
        · have heq : i.1 + 1 = L.length := by omega
          have hmod : (i.1 + 1) % L.length = 0 := by rw [heq, Nat.mod_self]
          simp only [hmod]
          have h0 : L[0]'(by omega) = v := rfl
          have hlast : L[i.1]'hi_lt = w := by
            have hidx : i.1 = mid.length + 1 + 1 := by simp [L] at heq; omega
            simp [L, hidx]
          rw [h0, hlast, Sym2.eq_swap]
          exact hvwE
    · have hlen_le : (v :: u :: rest).length ≤ N := by
        have h1 := List.toFinset_card_of_nodup hnd
        have h2 : (v :: u :: rest).toFinset.card ≤ (Finset.univ : Finset (Fin N)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        rw [Finset.card_univ, Fintype.card_fin, h1] at h2
        exact h2
      have hltN : (v :: u :: rest).length < N := by
        by_contra hge
        have heqN : (v :: u :: rest).toFinset.card = (Finset.univ : Finset (Fin N)).card := by
          rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fin]
          omega
        have huniv : (v :: u :: rest).toFinset = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
        exact hw_mem (List.mem_toFinset.mp (huniv.symm ▸ mem_univ w))
      cases rem with
      | zero => omega
      | succ rem' =>
        have hnd' : (w :: v :: u :: rest).Nodup := List.nodup_cons.mpr ⟨hw_mem, hnd⟩
        have hE' : ∀ e ∈ openChainEdges (w :: v :: u :: rest), e ∈ E := by
          intro e he
          change e ∈ s(w, v) :: openChainEdges (v :: u :: rest) at he
          rcases List.mem_cons.mp he with rfl | htl
          · rw [Sym2.eq_swap]; exact hvwE
          · exact hE e htl
        exact grow_cycle_from_chain hReg rem' w v (u :: rest)
          (by simp only [List.length_cons] at hrem hltN ⊢; omega) hnd' hE'

/-- Every nonempty `2`-regular edge set `E` contains at least one `SimpleCycle N`. -/
lemma exists_simpleCycle_of_twoRegular {N : ℕ} {E : Finset (Sym2 (Fin N))}
    (hReg : IsTwoRegularEdges E) (hne : E.Nonempty) :
    ∃ C : SimpleCycle N, C.cEdgeFinset ⊆ E := by
  rcases hne with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := mem_edgeFinset_iff.mp (hReg.1 he₀)
    have hnd : ([v, u] : List (Fin N)).Nodup := by simp [huv.symm]
    have hE : ∀ e ∈ openChainEdges ([v, u] : List (Fin N)), e ∈ E := by
      intro e he
      simp only [openChainEdges, List.mem_singleton] at he
      subst he
      rwa [Sym2.eq_swap]
    exact grow_cycle_from_chain hReg N v u [] (by omega) hnd hE

/-- Removing a `SimpleCycle N` from a `2`-regular edge set leaves a smaller `2`-regular edge set
touching none of `C.vertFinset`. -/
lemma sdiff_isTwoRegular_of_simpleCycle {N : ℕ} {E : Finset (Sym2 (Fin N))}
    (hReg : IsTwoRegularEdges E) {C : SimpleCycle N} (hSub : C.cEdgeFinset ⊆ E) :
    IsTwoRegularEdges (E \ C.cEdgeFinset) ∧
    (∀ v ∈ C.vertFinset,
      ((E \ C.cEdgeFinset).filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))) = ∅) ∧
    (E \ C.cEdgeFinset).card < E.card := by
  classical
  have hFilterEq : ∀ v : Fin N,
      ((E \ C.cEdgeFinset).filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))) =
        (E.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))) \
          (C.cEdgeFinset.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))) := by
    intro v; ext e
    simp only [mem_filter, mem_sdiff]
    tauto
  have hDisjVert : ∀ v ∈ C.vertFinset,
      ((E \ C.cEdgeFinset).filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))) = ∅ := by
    intro v hv
    rcases mem_image.mp hv with ⟨i, _, rfl⟩
    rw [hFilterEq]
    let Iv := E.filter fun e => e ∈ cutEdges ({C.verts i} : Finset (Fin N))
    let Cv := C.cEdgeFinset.filter fun e => e ∈ cutEdges ({C.verts i} : Finset (Fin N))
    have hCvSub : Cv ⊆ Iv := Finset.filter_subset_filter _ hSub
    have hCvCard : Cv.card = 2 := by
      dsimp [Cv]
      rw [C.filter_cEdgeFinset_cut_of_eq i, Finset.card_pair]
      exact fun h => C.prev_ne_self i (C.edge_injective h)
    have hIvCard : Iv.card = 2 := by
      rcases hReg.2 (C.verts i) with h0 | h2
      · change Iv.card = 0 at h0
        have := Finset.card_le_card hCvSub; omega
      · exact h2
    have hEq : Cv = Iv := Finset.eq_of_subset_of_card_le hCvSub (by omega)
    change Iv \ Cv = ∅
    rw [hEq]
    exact Finset.sdiff_self Iv
  refine ⟨⟨Subset.trans sdiff_subset hReg.1, ?_⟩, hDisjVert, ?_⟩
  · intro v
    by_cases hv : v ∈ C.vertFinset
    · left; rw [hDisjVert v hv, card_empty]
    · rw [hFilterEq, C.filter_cEdgeFinset_cut_of_notMem hv, sdiff_empty]
      exact hReg.2 v
  · have h0 : Fin C.len := ⟨0, by have := C.len_ge_three; omega⟩
    have he₀C : C.edge h0 ∈ C.cEdgeFinset := mem_image.mpr ⟨h0, mem_univ h0, rfl⟩
    have hSubErase : E \ C.cEdgeFinset ⊆ E.erase (C.edge h0) := by
      intro e he
      rcases mem_sdiff.mp he with ⟨heE, heNotC⟩
      exact mem_erase.mpr ⟨fun hEq => heNotC (hEq ▸ he₀C), heE⟩
    exact lt_of_le_of_lt (Finset.card_le_card hSubErase) (Finset.card_erase_lt_of_mem (hSub he₀C))

/-- **Complete `2`-Regular Simple-Cycle Decomposition**:
Every `2`-regular off-diagonal edge set `E` partitions into pairwise vertex-disjoint simple cycles
of length `≥ 3`. -/
theorem decompose_twoRegularEdges {N : ℕ} :
    ∀ (k : ℕ) {E : Finset (Sym2 (Fin N))},
      E.card ≤ k → IsTwoRegularEdges E →
      ∃ cycles : List (SimpleCycle N),
        cycles.Pairwise (fun A B => Disjoint A.vertFinset B.vertFinset) ∧
        (∀ C ∈ cycles, C.cEdgeFinset ⊆ E) ∧
        (∀ e ∈ E, ∃ C ∈ cycles, e ∈ C.cEdgeFinset)
  | k, E, hk, hReg => by
    classical
    by_cases hne : E.Nonempty
    · obtain ⟨C, hSub⟩ := exists_simpleCycle_of_twoRegular hReg hne
      obtain ⟨hReg', hZeroOnC, hlt⟩ := sdiff_isTwoRegular_of_simpleCycle hReg hSub
      cases k with
      | zero =>
        have hpos := Finset.card_pos.mpr hne
        omega
      | succ k' =>
        obtain ⟨rest, hPwRest, hSubRest, hCovRest⟩ :=
          decompose_twoRegularEdges k' (by omega) hReg'
        have hDisjAll : ∀ D ∈ rest, Disjoint C.vertFinset D.vertFinset := by
          intro D hD
          rw [Finset.disjoint_left]
          intro v hvC hvD
          rcases mem_image.mp hvD with ⟨j, _, rfl⟩
          have heD : D.edge j ∈ E \ C.cEdgeFinset :=
            hSubRest D hD (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
          have hcut : D.edge j ∈ cutEdges ({D.verts j} : Finset (Fin N)) :=
            (D.edge_mem_cutEdges_singleton_iff j _).mpr (Or.inl rfl)
          have hmemEmpty :
              D.edge j ∈ ((E \ C.cEdgeFinset).filter fun e =>
                e ∈ cutEdges ({D.verts j} : Finset (Fin N))) :=
            mem_filter.mpr ⟨heD, hcut⟩
          rw [hZeroOnC _ hvC] at hmemEmpty
          exact notMem_empty _ hmemEmpty
        refine ⟨C :: rest, List.pairwise_cons.mpr ⟨hDisjAll, hPwRest⟩, ?_, ?_⟩
        · intro D hD
          rcases List.mem_cons.mp hD with rfl | hDr
          · exact hSub
          · exact Subset.trans (hSubRest D hDr) sdiff_subset
        · intro e he
          by_cases heC : e ∈ C.cEdgeFinset
          · exact ⟨C, List.mem_cons_self, heC⟩
          · obtain ⟨D, hDr, heD⟩ := hCovRest e (mem_sdiff.mpr ⟨he, heC⟩)
            exact ⟨D, List.mem_cons_of_mem C hDr, heD⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨[], List.Pairwise.nil, by simp, by simp⟩

/-- Eliminates an even fractional cycle `C` (`C.len % 2 = 0`) via `±1` alternating perturbation. -/
lemma step_shrink_of_even_cycle {N : ℕ} (c : Sym2 (Fin N) → ℝ)
    {y : Sym2 (Fin N) → ℝ} (hy : IsF2M y)
    {C : SimpleCycle N} (hSub : C.cEdgeFinset ⊆ fracEdges y) (hEven : C.len % 2 = 0) :
    ∃ y' : Sym2 (Fin N) → ℝ,
      IsF2M y' ∧ lpCost c y' ≤ lpCost c y ∧ (fracEdges y').card < (fracEdges y).card := by
  classical
  let w : Fin C.len → ℝ := fun i => if i.1 % 2 = 0 then 1 else -1
  let Δ : Sym2 (Fin N) → ℝ := fun e =>
    if h : ∃ i : Fin C.len, C.edge i = e then w (Classical.choose h) else 0
  have hΔ_edge : ∀ i : Fin C.len, Δ (C.edge i) = w i := by
    intro i
    have hex : ∃ j : Fin C.len, C.edge j = C.edge i := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := C.edge_injective (Classical.choose_spec hex)
    simp [Δ, hex, hch]
  have hSupp : ∀ e, e ∉ fracEdges y → Δ e = 0 := by
    intro e he
    by_cases hex : ∃ i : Fin C.len, C.edge i = e
    · rcases hex with ⟨i, rfl⟩
      exact absurd (hSub (mem_image.mpr ⟨i, mem_univ i, rfl⟩)) he
    · simp [Δ, hex]
  have h0 : Fin C.len := ⟨0, by have := C.len_ge_three; omega⟩
  have hNz : ∃ e ∈ fracEdges y, Δ e ≠ 0 :=
    ⟨C.edge h0, hSub (mem_image.mpr ⟨h0, mem_univ h0, rfl⟩), by
      rw [hΔ_edge h0]
      dsimp [w]
      split_ifs <;> norm_num⟩
  have hZeroDeg : ∀ v : Fin N, cutSum Δ {v} = 0 := by
    intro v
    dsimp [cutSum]
    have hSubFilt :
        C.cEdgeFinset.filter (fun e => e ∈ cutEdges ({v} : Finset (Fin N))) ⊆
          cutEdges ({v} : Finset (Fin N)) := by
      intro e he; exact (mem_filter.mp he).2
    have hEqSum :
        (∑ e ∈ cutEdges ({v} : Finset (Fin N)), Δ e) =
          ∑ e ∈ C.cEdgeFinset.filter (fun e => e ∈ cutEdges ({v} : Finset (Fin N))), Δ e := by
      symm
      refine Finset.sum_subset hSubFilt ?_
      intro e heCut heNot
      have hnotC : e ∉ C.cEdgeFinset := fun heC => heNot (mem_filter.mpr ⟨heC, heCut⟩)
      have hno : ¬∃ i : Fin C.len, C.edge i = e := by
        rintro ⟨i, rfl⟩; exact hnotC (mem_image.mpr ⟨i, mem_univ i, rfl⟩)
      simp [Δ, hno]
    rw [hEqSum]
    by_cases hv : v ∈ C.vertFinset
    · rcases mem_image.mp hv with ⟨i, _, rfl⟩
      rw [C.filter_cEdgeFinset_cut_of_eq i, Finset.sum_pair
        (fun h => C.prev_ne_self i (C.edge_injective h)), hΔ_edge, hΔ_edge]
      have hlen := C.len_ge_three
      have hi := i.2
      have hprev_val : (C.prev i).1 = (i.1 + C.len - 1) % C.len := rfl
      change (if (C.prev i).1 % 2 = 0 then (1 : ℝ) else -1) +
        (if i.1 % 2 = 0 then (1 : ℝ) else -1) = 0
      rw [hprev_val]
      by_cases hi0 : i.1 = 0
      · rw [hi0, Nat.zero_add]
        have h1 : (C.len - 1) % C.len = C.len - 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have hodd : (C.len - 1) % 2 = 1 := by omega
        simp [hodd]
      · have h1 : (i.1 + C.len - 1) % C.len = i.1 - 1 := by
          have h2 : i.1 + C.len - 1 = (i.1 - 1) + C.len := by omega
          have hlt1 : i.1 - 1 < C.len := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
        rw [h1]
        by_cases hip : i.1 % 2 = 0
        · have : (i.1 - 1) % 2 = 1 := by omega
          simp [hip, this]
        · have : (i.1 - 1) % 2 = 0 := by omega
          simp [hip, this]
    · rw [C.filter_cEdgeFinset_cut_of_notMem hv, sum_empty]
  exact step_shrink_fracEdges_of_perturbation c hy Δ hSupp hNz hZeroDeg

private lemma sum_neg_one_pow_odd :
    ∀ r : ℕ, (∑ k ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ k) = 1
  | 0 => by simp
  | r + 1 => by
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, sum_neg_one_pow_odd r]
    have h1 : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
      rw [pow_succ, h1]; ring
    linarith

/-- On a `2`-regular `fracEdges y`, every odd simple cycle `C` (`C.len % 2 = 1`) forces
`y (C.edge i) = 1 / 2` on all its edges. -/
lemma eq_half_of_odd_cycle {N : ℕ} {y : Sym2 (Fin N) → ℝ} (hy : IsF2M y)
    (hReg : IsTwoRegularEdges (fracEdges y))
    {C : SimpleCycle N} (hSub : C.cEdgeFinset ⊆ fracEdges y) (hOdd : C.len % 2 = 1) :
    ∀ i : Fin C.len, y (C.edge i) = (1 : ℝ) / 2 := by
  classical
  have hAdjSum : ∀ j : Fin C.len, y (C.edge (C.prev j)) + y (C.edge j) = 1 := by
    intro j
    let v := C.verts j
    let Iv := fracInc y v
    let Cv := C.cEdgeFinset.filter fun e => e ∈ cutEdges ({v} : Finset (Fin N))
    have hCvSub : Cv ⊆ Iv := Finset.filter_subset_filter _ hSub
    have hCvEq : Cv = {C.edge (C.prev j), C.edge j} := C.filter_cEdgeFinset_cut_of_eq j
    have hne_pair : C.edge (C.prev j) ≠ C.edge j :=
      fun h => C.prev_ne_self j (C.edge_injective h)
    have hCvCard : Cv.card = 2 := by rw [hCvEq, Finset.card_pair hne_pair]
    have hIvCard : Iv.card = 2 := by
      rcases hReg.2 v with h0 | h2
      · change Iv.card = 0 at h0
        have := Finset.card_le_card hCvSub; omega
      · exact h2
    have hIvEq : Iv = {C.edge (C.prev j), C.edge j} :=
      (Finset.eq_of_subset_of_card_le hCvSub (by omega)).symm.trans hCvEq
    let R := cutEdges ({v} : Finset (Fin N)) \ Iv
    have hSubCut : Iv ⊆ cutEdges ({v} : Finset (Fin N)) := by
      intro e he; exact (mem_filter.mp he).2
    have hSplitCut :
        cutSum y {v} = (∑ e ∈ Iv, y e) + ∑ e ∈ R, y e := by
      dsimp [cutSum, R]
      rw [Finset.sum_sdiff_eq_sub hSubCut]
      ring
    have hPairSum : (∑ e ∈ Iv, y e) = y (C.edge (C.prev j)) + y (C.edge j) := by
      rw [hIvEq, Finset.sum_pair hne_pair]
    let R₁ := R.filter fun e => y e = 1
    have hRSum : (∑ e ∈ R, y e) = (R₁.card : ℝ) := by
      have h1 : (∑ e ∈ R, y e) = ∑ e ∈ R, if y e = 1 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun e heR => ?_
        rcases mem_sdiff.mp heR with ⟨heCut, heNotIv⟩
        have heEdge : e ∈ edgeFinset N := cutEdges_subset_edgeFinset _ heCut
        have heNotF : e ∉ fracEdges y := fun hf => heNotIv (mem_filter.mpr ⟨hf, heCut⟩)
        rcases eq_zero_or_one_of_not_mem_fracEdges hy heEdge heNotF with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [h1, ← Finset.sum_filter]
      simp [R₁]
    have he1_frac : C.edge (C.prev j) ∈ fracEdges y :=
      hSub (mem_image.mpr ⟨C.prev j, mem_univ _, rfl⟩)
    have he2_frac : C.edge j ∈ fracEdges y :=
      hSub (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    obtain ⟨_, h1_gt, h1_lt⟩ := mem_fracEdges_iff.mp he1_frac
    obtain ⟨_, h2_gt, h2_lt⟩ := mem_fracEdges_iff.mp he2_frac
    have hcut2 : cutSum y {v} = 2 := hy.2.2 v
    rw [hSplitCut, hPairSum, hRSum] at hcut2
    have hk_gt : (0 : ℝ) < (R₁.card : ℝ) := by linarith
    have hk_lt : (R₁.card : ℝ) < 2 := by linarith
    have hk_nat1 : 0 < R₁.card := by exact_mod_cast hk_gt
    have hk_nat2 : R₁.card < 2 := by exact_mod_cast hk_lt
    have hk1 : R₁.card = 1 := by omega
    rw [hk1] at hcut2
    norm_num at hcut2
    linarith
  intro i
  let sh : ℕ → Fin C.len := fun k =>
    ⟨(i.1 + k) % C.len, Nat.mod_lt _ (by have := C.len_ge_three; omega)⟩
  have hsh_succ : ∀ k : ℕ, C.prev (sh (k + 1)) = sh k := by
    intro k
    have hnext : C.next (sh k) = sh (k + 1) := by
      ext
      dsimp [SimpleCycle.next, sh]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [← hnext, C.prev_next]
  let f : ℕ → ℝ := fun k => (-1 : ℝ) ^ k * y (C.edge (sh k))
  have hterm : ∀ k : ℕ,
      f k - f (k + 1) = (-1 : ℝ) ^ k * (y (C.edge (sh k)) + y (C.edge (sh (k + 1)))) := by
    intro k
    dsimp [f]
    rw [pow_succ]
    ring
  have htele :
      (∑ k ∈ Finset.range C.len, (f k - f (k + 1))) = f 0 - f C.len :=
    Finset.sum_range_sub' f C.len
  have hsum_ones :
      (∑ k ∈ Finset.range C.len, (f k - f (k + 1))) =
        ∑ k ∈ Finset.range C.len, (-1 : ℝ) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hterm k, ← hsh_succ k, hAdjSum (sh (k + 1)), mul_one]
  obtain ⟨r, hr⟩ : ∃ r, C.len = 2 * r + 1 := ⟨C.len / 2, by omega⟩
  have hrhs : (∑ k ∈ Finset.range C.len, (-1 : ℝ) ^ k) = 1 := by
    rw [hr]; exact sum_neg_one_pow_odd r
  have hf0 : f 0 = y (C.edge i) := by
    have h0 : sh 0 = i := by
      ext; dsimp [sh]; simp [Nat.mod_eq_of_lt i.2]
    dsimp [f]; rw [h0]; ring
  have hfL : f C.len = - y (C.edge i) := by
    have hL : sh C.len = i := by
      ext; dsimp [sh]; simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hpow : (-1 : ℝ) ^ C.len = -1 := by
      rw [hr, pow_add, pow_mul]; norm_num
    dsimp [f]; rw [hL, hpow]; ring
  linarith

/-- For any `IsF2M y` under `(1,2)`-metric `c`, `lpCost c y = (N : ℝ) + costTwoSum c y`. -/
lemma lpCost_eq_add_costTwoSum_of_isF2M {N : ℕ} {c y : Sym2 (Fin N) → ℝ}
    (hc : IsOneTwoMetric c) (hy : IsF2M y) :
    lpCost c y = (N : ℝ) + costTwoSum c y := by
  classical
  have hsum_y : (∑ e ∈ edgeFinset N, y e) = (N : ℝ) := by
    have hdeg := sum_cutSum_singleton_eq_two_mul_sum_edgeFinset y
    have hall2 : (∑ v : Fin N, cutSum y {v}) = 2 * (N : ℝ) := by
      have : (∑ v : Fin N, cutSum y {v}) = ∑ _v : Fin N, (2 : ℝ) :=
        Finset.sum_congr rfl fun v _ => hy.2.2 v
      rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    linarith
  have hsplit :
      lpCost c y = (∑ e ∈ edgeFinset N, y e) + costTwoSum c y := by
    dsimp [lpCost, costTwoSum, costTwoEdges]
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rcases hc.2 e he with h1 | h2
    · simp [h1]
    · simp [h2]; ring
  linarith

/-- Predicate stating that `y` is a half-integral fractional `2`-matching whose fractional edges
are partitioned into the pairwise vertex-disjoint odd simple cycles `oddCycles` of weight `1 / 2`. -/
def IsHalfIntegralF2M {N : ℕ} (y : Sym2 (Fin N) → ℝ) (oddCycles : List (SimpleCycle N)) : Prop :=
  IsF2M y ∧
  (∀ C ∈ oddCycles, C.len % 2 = 1) ∧
  oddCycles.Pairwise (fun A B => Disjoint A.vertFinset B.vertFinset) ∧
  (∀ C ∈ oddCycles, C.cEdgeFinset ⊆ fracEdges y) ∧
  (∀ e ∈ fracEdges y, ∃ C ∈ oddCycles, e ∈ C.cEdgeFinset) ∧
  (∀ e ∈ fracEdges y, y e = (1 : ℝ) / 2)

theorem exists_halfIntegral_f2m_of_isF2M {N : ℕ} (c : Sym2 (Fin N) → ℝ) :
    ∀ (k : ℕ) {y : Sym2 (Fin N) → ℝ},
      (fracEdges y).card ≤ k → IsF2M y →
      ∃ (y' : Sym2 (Fin N) → ℝ) (oddCycles : List (SimpleCycle N)),
        IsHalfIntegralF2M y' oddCycles ∧ lpCost c y' ≤ lpCost c y ∧
        (fracEdges y').card ≤ (fracEdges y).card
  | k, y, hk, hy => by
    classical
    by_cases hdeg3 : ∃ v ∈ fracVerts y, 3 ≤ (fracInc y v).card
    · rcases hdeg3 with ⟨v₀, hv₀, h3⟩
      obtain ⟨y₁, hy₁, hcost₁, hlt₁⟩ := step_shrink_of_deg_ge_three c hy hv₀ h3
      cases k with
      | zero => omega
      | succ k' =>
        obtain ⟨y', cyc', hHI, hcost', hcard'⟩ :=
          exists_halfIntegral_f2m_of_isF2M c k' (by omega) hy₁
        exact ⟨y', cyc', hHI, le_trans hcost' hcost₁, le_trans hcard' (le_of_lt hlt₁)⟩
    · push Not at hdeg3
      have hReg : IsTwoRegularEdges (fracEdges y) := by
        refine ⟨Finset.filter_subset _ _, fun v => ?_⟩
        by_cases hv : v ∈ fracVerts y
        · right
          have hge2 := two_le_card_fracInc hy hv
          have hlt3 := hdeg3 v hv
          dsimp [fracInc] at hge2 hlt3
          omega
        · left
          have hnot : ¬(fracInc y v).Nonempty := fun hne =>
            hv (mem_filter.mpr ⟨mem_univ v, hne⟩)
          rw [Finset.not_nonempty_iff_eq_empty] at hnot
          dsimp [fracInc] at hnot
          simp [hnot]
      obtain ⟨cycles, hPw, hSub, hCov⟩ := decompose_twoRegularEdges (fracEdges y).card le_rfl hReg
      by_cases heven : ∃ C ∈ cycles, C.len % 2 = 0
      · rcases heven with ⟨C, hC, hCe⟩
        obtain ⟨y₁, hy₁, hcost₁, hlt₁⟩ := step_shrink_of_even_cycle c hy (hSub C hC) hCe
        cases k with
        | zero => omega
        | succ k' =>
          obtain ⟨y', cyc', hHI, hcost', hcard'⟩ :=
            exists_halfIntegral_f2m_of_isF2M c k' (by omega) hy₁
          exact ⟨y', cyc', hHI, le_trans hcost' hcost₁, le_trans hcard' (le_of_lt hlt₁)⟩
      · push Not at heven
        have hOdd : ∀ C ∈ cycles, C.len % 2 = 1 := by
          intro C hC
          have := heven C hC
          omega
        have hHalf : ∀ e ∈ fracEdges y, y e = (1 : ℝ) / 2 := by
          intro e he
          obtain ⟨C, hC, heC⟩ := hCov e he
          rcases mem_image.mp heC with ⟨i, _, rfl⟩
          exact eq_half_of_odd_cycle hy hReg (hSub C hC) (hOdd C hC) i
        exact ⟨y, cycles, ⟨hy, hOdd, hPw, hSub, hCov, hHalf⟩, le_rfl, le_rfl⟩

/-- **Balinski Half-Integrality Theorem for Subtour-LP Points**:
Every feasible `x ∈ subtourLP N` (`3 ≤ N`) admits a half-integral fractional `2`-matching `y`
with `lpCost c y ≤ lpCost c x`. -/
theorem exists_halfIntegral_f2m {N : ℕ} (hN : 3 ≤ N) (c : Sym2 (Fin N) → ℝ)
    {x : Sym2 (Fin N) → ℝ} (hx : x ∈ subtourLP N) :
    ∃ (y : Sym2 (Fin N) → ℝ) (oddCycles : List (SimpleCycle N)),
      IsHalfIntegralF2M y oddCycles ∧ lpCost c y ≤ lpCost c x := by
  obtain ⟨hy₀, hcost₀⟩ := isF2M_zeroDiag_of_mem_subtourLP hN hx
  obtain ⟨y, cyc, hHI, hle, _⟩ := exists_halfIntegral_f2m_of_isF2M c (fracEdges _).card le_rfl hy₀
  exact ⟨y, cyc, hHI, hle.trans (le_of_eq (hcost₀ c))⟩

end TruthMines.Results.MetricTSPOneTwoGap
