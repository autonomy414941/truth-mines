module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import TruthMines.Results.ErdosMatchingNearPerfect.Shifting

/-!
# Core traces, lexicographically first absent residual set, matching blocks, and board weight reduction.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ErdosMatchingNearPerfect

open scoped BigOperators

/-! ## Core Traces, Residual Set, Matching Blocks, and Board Reduction -/

lemma finset_partition_of_sum_card {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (Pool : Finset α) (sz : ι → ℕ) (hsum : ∑ i : ι, sz i = Pool.card) :
    ∃ P : ι → Finset α,
      (∀ i, P i ⊆ Pool) ∧
      (∀ i, (P i).card = sz i) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      Finset.univ.biUnion P = Pool := by
  have hcard : Fintype.card (Σ i : ι, Fin (sz i)) = Fintype.card {x // x ∈ Pool} := by
    rw [Fintype.card_sigma, Fintype.card_coe]
    simpa using hsum
  let e : (Σ i : ι, Fin (sz i)) ≃ {x // x ∈ Pool} := Fintype.equivOfCardEq hcard
  let P : ι → Finset α := fun i =>
    Finset.univ.image (fun j : Fin (sz i) => (e ⟨i, j⟩).1)
  have hSub : ∀ i, P i ⊆ Pool := by
    intro i x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact (e ⟨i, j⟩).2
  have hCard : ∀ i, (P i).card = sz i := by
    intro i
    have hinj : Function.Injective (fun j : Fin (sz i) => (e ⟨i, j⟩).1) := by
      intro j₁ j₂ h
      have he : e ⟨i, j₁⟩ = e ⟨i, j₂⟩ := Subtype.ext h
      have hsig : (⟨i, j₁⟩ : Σ i : ι, Fin (sz i)) = ⟨i, j₂⟩ := e.injective he
      exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hDisj : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rcases Finset.mem_image.mp hxi with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hxj with ⟨b, _, hEq⟩
    have he : e ⟨i, a⟩ = e ⟨j, b⟩ := Subtype.ext hEq.symm
    have hsig : (⟨i, a⟩ : Σ i : ι, Fin (sz i)) = ⟨j, b⟩ := e.injective he
    exact hij (Sigma.mk.inj_iff.mp hsig).1
  refine ⟨P, hSub, hCard, hDisj, ?_⟩
  have hUsub : Finset.univ.biUnion P ⊆ Pool := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
    exact hSub i hxi
  have hUcard : (Finset.univ.biUnion P).card = Pool.card := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hDisj i j hij)]
    simp_rw [hCard]
    exact hsum
  exact Finset.eq_of_subset_of_card_le hUsub (le_of_eq hUcard.symm)

abbrev BoardVert (k : ℕ) : Type := Fin (k - 1) ⊕ (Fin k × Fin k)

def boardG0 (k : ℕ) : Finset (BoardVert k) :=
  Finset.univ.image Sum.inl

def boardBlock (k : ℕ) (r : Fin k) : Finset (BoardVert k) :=
  Finset.univ.image (fun y : Fin k => Sum.inr (r, y))

def boardWidth (k : ℕ) (X : Finset (BoardVert k)) : ℕ :=
  (Finset.univ.filter (fun r : Fin k => (X ∩ boardBlock k r).Nonempty)).card

def boardRes (k : ℕ) (X : Finset (BoardVert k)) : ℕ :=
  (X ∩ boardG0 k).card

structure IsAbstractBoardSystem (k : ℕ) (A : Finset (Finset (BoardVert k))) : Prop where
  upward : ∀ ⦃X : Finset (BoardVert k)⦄, X ∈ A →
    ∀ ⦃Y : Finset (BoardVert k)⦄, X ⊆ Y → Y.card ≤ k → Y ∈ A
  matchingFree : IsMatchingFree (k + 1) A
  zero_edges : ∀ (r : Fin k) (hk0 : 0 < k),
    insert (Sum.inr (r, ⟨0, hk0⟩)) (boardG0 k) ∈ A
  pos_width : ∀ ⦃X : Finset (BoardVert k)⦄, X ∈ A → 1 ≤ boardWidth k X

noncomputable def boardWeight (s k b c d : ℕ) : ℝ :=
  (b.choose (k - d) : ℝ) / ((s - c).choose (k - c) : ℝ)

lemma orderEmbOfFin_zero_le {α : Type*} [LinearOrder α] {S : Finset α} {k : ℕ}
    (hS : S.card = k) (hk0 : 0 < k) {y : α} (hy : y ∈ S) :
    S.orderEmbOfFin hS ⟨0, hk0⟩ ≤ y := by
  have hyRange : y ∈ Set.range (S.orderEmbOfFin hS) := by
    rw [Finset.range_orderEmbOfFin]
    exact hy
  rcases hyRange with ⟨idx, rfl⟩
  exact (S.orderEmbOfFin hS).monotone (Nat.zero_le idx.1)

lemma boards_containing_card {s k : ℕ} (_hks : k ≤ s)
    (S : Finset (Fin s)) (hc : S.card ≤ k) :
    (((Finset.univ : Finset (Fin s)).powersetCard k).filter (fun I => S ⊆ I)).card =
      (s - S.card).choose (k - S.card) := by
  let c := S.card
  let target := ((Finset.univ : Finset (Fin s)) \ S).powersetCard (k - c)
  have hBij :
      (((Finset.univ : Finset (Fin s)).powersetCard k).filter (fun I => S ⊆ I)).card =
        target.card := by
    refine Finset.card_bij (fun I _ => I \ S) ?_ ?_ ?_
    · intro I hI
      rcases Finset.mem_filter.mp hI with ⟨hIk, hSI⟩
      have hIcard : I.card = k := (Finset.mem_powersetCard.mp hIk).2
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro r hr
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, (Finset.mem_sdiff.mp hr).2⟩
      · have h1 := Finset.card_sdiff_add_card_inter I S
        rw [Finset.inter_eq_right.mpr hSI, hIcard] at h1
        dsimp [c]; omega
    · intro I₁ hI₁ I₂ hI₂ hEq
      have hS₁ : S ⊆ I₁ := (Finset.mem_filter.mp hI₁).2
      have hS₂ : S ⊆ I₂ := (Finset.mem_filter.mp hI₂).2
      rw [← Finset.sdiff_union_of_subset hS₁, ← Finset.sdiff_union_of_subset hS₂, hEq]
    · intro J hJ
      rcases Finset.mem_powersetCard.mp hJ with ⟨hJsub, hJcard⟩
      have hDisj : Disjoint J S := by
        rw [Finset.disjoint_left]
        intro r hrJ hrS
        exact (Finset.mem_sdiff.mp (hJsub hrJ)).2 hrS
      refine ⟨J ∪ S, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨fun r _ => Finset.mem_univ r, ?_⟩, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hDisj, hJcard]
        dsimp [c]; omega
      · ext r
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hrJ | hrS, hnS⟩
          · exact hrJ
          · exact False.elim (hnS hrS)
        · intro hrJ
          exact ⟨Or.inl hrJ, Finset.disjoint_left.mp hDisj hrJ⟩
  rw [hBij, Finset.card_powersetCard]
  have hUnivS : ((Finset.univ : Finset (Fin s)) \ S).card = s - S.card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin s)) S
    rw [Finset.inter_eq_right.mpr (fun r _ => Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin] at h1
    omega
  rw [hUnivS]

lemma upper_bound_of_board_inequality
    (k s n : ℕ) (hk : 2 ≤ k) (hks : k ≤ s) (hn : k * (s + 1) ≤ n)
    (hBoardIneq : ∀ A : Finset (Finset (BoardVert k)),
      IsAbstractBoardSystem k A →
      (∀ X ∈ A, X.card ≤ k) →
      ∑ T ∈ A.filter (fun X => X.card < k),
          boardWeight s k (n - (k * (s + 1) - 1)) (boardWidth k T) T.card ≤
        ∑ Y ∈ ((Finset.univ : Finset (BoardVert k)).powersetCard k) \ A,
          boardWeight s k (n - (k * (s + 1) - 1)) (boardWidth k Y) k) :
    erdosMatchingNum k n s = (k * (s + 1) - 1).choose k := by
  let m : ℕ := k * (s + 1) - 1
  let b : ℕ := n - m
  have hk0 : 0 < k := by omega
  have hm_eq : m + 1 = k * (s + 1) := by
    have : 1 ≤ k * (s + 1) := Nat.mul_pos hk0 (Nat.succ_pos s)
    omega
  have hm_lt_n : m < n := by omega
  have hb_eq : n - m = b := rfl
  -- Lower bound from clique attainment
  obtain ⟨F_clq, hU_clq, hM_clq, hC_clq⟩ :=
    erdos_matching_clique_attained k s n (by omega) hn
  have hLow : m.choose k ≤ erdosMatchingNum k n s :=
    hC_clq ▸ card_le_erdosMatchingNum hU_clq hM_clq
  -- Upper bound via shifted extremal hypergraph F
  obtain ⟨F, hUF, hMF, hShift, hCardF⟩ := exists_shifted_extremal k n s
  suffices hUpper : F.card ≤ m.choose k by
    dsimp only [m] at hLow hUpper
    omega
  let C : Finset (Fin n) := Finset.univ.filter (fun v => v.1 < m)
  have hC_card : C.card = m := coreVerts_card n m (le_of_lt hm_lt_n)
  let v_ext : Fin n := ⟨m, hm_lt_n⟩
  have hv_ext_not_C : v_ext ∉ C := by simp [C, v_ext]
  -- Define core trace family T_fam
  let T_fam : Finset (Finset (Fin n)) := F.image (fun E => E ∩ C)
  have hT_sub_C : ∀ T ∈ T_fam, T ⊆ C ∧ T.card ≤ k := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨E, hEF, rfl⟩
    refine ⟨Finset.inter_subset_right, ?_⟩
    exact (Finset.card_le_card Finset.inter_subset_left).trans_eq (hUF E hEF)
  -- Upward closure of T_fam up to size k inside C
  have hT_upward : ∀ ⦃T T' : Finset (Fin n)⦄,
      T ∈ T_fam → T ⊆ T' → T' ⊆ C → T'.card ≤ k → T' ∈ T_fam := by
    intro T T' hT hTT' hT'C hT'k
    rcases Finset.mem_image.mp hT with ⟨E, hEF, rfl⟩
    have hEcard : E.card = k := hUF E hEF
    have hDiffLe : (T' \ (E ∩ C)).card ≤ (E \ (E ∩ C)).card := by
      have h1 := Finset.card_sdiff_add_card_inter T' (E ∩ C)
      have h2 := Finset.card_sdiff_add_card_inter E (E ∩ C)
      rw [Finset.inter_eq_right.mpr hTT'] at h1
      rw [Finset.inter_eq_right.mpr Finset.inter_subset_left] at h2
      omega
    obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hDiffLe
    let K : Finset (Fin n) := E \ D
    have hDE : D ⊆ E := hDsub.trans Finset.sdiff_subset
    have hKE : K ⊆ E := Finset.sdiff_subset
    have hEK_eq : E \ K = D := by
      ext v
      simp only [K, Finset.mem_sdiff]
      constructor
      · rintro ⟨hvE, hn⟩
        by_contra hnotD
        exact hn ⟨hvE, hnotD⟩
      · intro hvD
        exact ⟨hDE hvD, fun h => h.2 hvD⟩
    let R : Finset (Fin n) := T' \ (E ∩ C)
    have hDisjKR : Disjoint K R := by
      rw [Finset.disjoint_left]
      intro v hvK hvR
      have hvE : v ∈ E := (Finset.mem_sdiff.mp hvK).1
      have hvC : v ∈ C := hT'C (Finset.mem_sdiff.mp hvR).1
      exact (Finset.mem_sdiff.mp hvR).2 (Finset.mem_inter.mpr ⟨hvE, hvC⟩)
    have hRcard : R.card = (E \ K).card := by rw [hEK_eq, hDcard]
    have hLe : ∀ x ∈ R, ∀ y ∈ E \ K, x ≤ y := by
      intro x hxR y hyEK
      have hxC : x.1 < m := (Finset.mem_filter.mp (hT'C (Finset.mem_sdiff.mp hxR).1)).2
      rw [hEK_eq] at hyEK
      have hyD := hDsub hyEK
      have hyE : y ∈ E := (Finset.mem_sdiff.mp hyD).1
      have hyNotC : y ∉ C := fun hC => (Finset.mem_sdiff.mp hyD).2 (Finset.mem_inter.mpr ⟨hyE, hC⟩)
      have hyGe : m ≤ y.1 := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hyNotC
        exact hyNotC
      exact Fin.le_def.mpr (by omega)
    have hNewF : K ∪ R ∈ F := hShift.replace_le hEF hKE hDisjKR hRcard hLe
    refine Finset.mem_image.mpr ⟨K ∪ R, hNewF, ?_⟩
    have hKC : K ∩ C = E ∩ C := by
      ext v
      simp only [K, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hvE, _⟩, hvC⟩; exact ⟨hvE, hvC⟩
      · rintro ⟨hvE, hvC⟩
        refine ⟨⟨hvE, fun hvD => ?_⟩, hvC⟩
        exact (Finset.mem_sdiff.mp (hDsub hvD)).2 (Finset.mem_inter.mpr ⟨hvE, hvC⟩)
    have hRC : R ∩ C = R := Finset.inter_eq_left.mpr (Finset.sdiff_subset.trans hT'C)
    rw [Finset.union_inter_distrib_right, hKC, hRC, Finset.union_sdiff_of_subset hTT']
  -- Size-k core subsets belong to T_fam iff they belong to F
  have hT_card_k : ∀ ⦃E : Finset (Fin n)⦄, E ⊆ C → E.card = k → (E ∈ T_fam ↔ E ∈ F) := by
    intro E hEC hEk
    constructor
    · intro hET
      rcases Finset.mem_image.mp hET with ⟨E', hE'F, hEq⟩
      have hSub : E ⊆ E' := hEq ▸ Finset.inter_subset_left
      have hEq' : E = E' := Finset.eq_of_subset_of_card_le hSub (by rw [hUF E' hE'F, hEk])
      exact hEq' ▸ hE'F
    · intro hEF
      exact Finset.mem_image.mpr ⟨E, hEF, Finset.inter_eq_left.mpr hEC⟩
  -- T_fam has no (s + 1) pairwise disjoint traces
  have hT_matchingFree : IsMatchingFree (s + 1) T_fam := by
    rintro ⟨M, hMT, hMDisj, hMCard⟩
    have hUsubC : M.biUnion id ⊆ C := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨T, hTM, hvT⟩
      exact (hT_sub_C T (hMT hTM)).1 hvT
    have hUcard : (M.biUnion id).card = ∑ T ∈ M, T.card := Finset.card_biUnion hMDisj
    have hUle : (M.biUnion id).card ≤ m := (Finset.card_le_card hUsubC).trans_eq hC_card
    let Pool : Finset (Fin n) := insert v_ext (C \ M.biUnion id)
    have hvNot : v_ext ∉ C \ M.biUnion id :=
      fun h => hv_ext_not_C (Finset.mem_sdiff.mp h).1
    have hPoolCard : Pool.card = (m + 1) - ∑ T ∈ M, T.card := by
      rw [Finset.card_insert_of_notMem hvNot]
      have h1 := Finset.card_sdiff_add_card_inter C (M.biUnion id)
      rw [Finset.inter_eq_right.mpr hUsubC, hC_card, hUcard] at h1
      omega
    have hSumDeficit : ∑ T : {x // x ∈ M}, (k - T.1.card) = Pool.card := by
      rw [Finset.univ_eq_attach, Finset.sum_attach M (fun T => k - T.card)]
      have hle_k : ∀ T ∈ M, T.card ≤ k := fun T hTM => (hT_sub_C T (hMT hTM)).2
      have hAdd : ∑ T ∈ M, (k - T.card) + ∑ T ∈ M, T.card = ∑ _T ∈ M, k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T hTM => Nat.sub_add_cancel (hle_k T hTM)
      have hMk : ∑ _T ∈ M, k = m + 1 := by
        rw [Finset.sum_const, hMCard, smul_eq_mul, mul_comm, ← hm_eq]
      rw [hPoolCard]
      omega
    obtain ⟨P, hPsub, hPcard, hPdisj, _⟩ :=
      finset_partition_of_sum_card Pool (fun T : {x // x ∈ M} => k - T.1.card) hSumDeficit
    let extEdge : {x // x ∈ M} → Finset (Fin n) := fun T => T.1 ∪ P T
    have hExtDisjT : ∀ T : {x // x ∈ M}, Disjoint T.1 (P T) := by
      intro T
      rw [Finset.disjoint_left]
      intro v hvT hvP
      have hvPool := hPsub T hvP
      have hvU : v ∈ M.biUnion id := Finset.mem_biUnion.mpr ⟨T.1, T.2, hvT⟩
      have hvC : v ∈ C := hUsubC hvU
      rcases Finset.mem_insert.mp hvPool with rfl | hvDiff
      · exact hv_ext_not_C hvC
      · exact (Finset.mem_sdiff.mp hvDiff).2 hvU
    have hExtMemF : ∀ T : {x // x ∈ M}, extEdge T ∈ F := by
      intro T
      rcases Finset.mem_image.mp (hMT T.2) with ⟨E, hEF, hEC⟩
      have hTE : T.1 ⊆ E := hEC ▸ Finset.inter_subset_left
      have hCardET : (E \ T.1).card = k - T.1.card := by
        have h1 := Finset.card_sdiff_add_card_inter E T.1
        rw [Finset.inter_eq_right.mpr hTE, hUF E hEF] at h1
        omega
      refine hShift.replace_le hEF hTE (hExtDisjT T) ((hPcard T).trans hCardET.symm) ?_
      intro x hxP y hyET
      have hxPool := hPsub T hxP
      have hxLe : x.1 ≤ m := by
        rcases Finset.mem_insert.mp hxPool with rfl | hxDiff
        · exact le_rfl
        · exact le_of_lt (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxDiff).1).2
      have hyE : y ∈ E := (Finset.mem_sdiff.mp hyET).1
      have hyNotT : y ∉ T.1 := (Finset.mem_sdiff.mp hyET).2
      have hyNotC : y ∉ C := fun hyC => hyNotT (hEC ▸ Finset.mem_inter.mpr ⟨hyE, hyC⟩)
      have hyGe : m ≤ y.1 := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hyNotC
        exact hyNotC
      exact Fin.le_def.mpr (by omega)
    have hExtPairwise : ∀ a b : {x // x ∈ M}, a ≠ b → Disjoint (extEdge a) (extEdge b) := by
      intro a b hab
      have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      have hTT : Disjoint a.1 b.1 := hMDisj a.2 b.2 hne
      have hPP : Disjoint (P a) (P b) := hPdisj a b hab
      have hTP : Disjoint a.1 (P b) := by
        rw [Finset.disjoint_left]
        intro v hva hvP
        have hvU : v ∈ M.biUnion id := Finset.mem_biUnion.mpr ⟨a.1, a.2, hva⟩
        rcases Finset.mem_insert.mp (hPsub b hvP) with rfl | hvDiff
        · exact hv_ext_not_C (hUsubC hvU)
        · exact (Finset.mem_sdiff.mp hvDiff).2 hvU
      have hPT : Disjoint (P a) b.1 := by
        rw [Finset.disjoint_right]
        intro v hvb hvP
        have hvU : v ∈ M.biUnion id := Finset.mem_biUnion.mpr ⟨b.1, b.2, hvb⟩
        rcases Finset.mem_insert.mp (hPsub a hvP) with rfl | hvDiff
        · exact hv_ext_not_C (hUsubC hvU)
        · exact (Finset.mem_sdiff.mp hvDiff).2 hvU
      dsimp [extEdge]
      exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hTT, hTP⟩, Finset.disjoint_union_right.mpr ⟨hPT, hPP⟩⟩
    have hExtInj : Function.Injective extEdge := by
      intro a b hEq
      by_contra hab
      have hDisj := hExtPairwise a b hab
      rw [hEq, Finset.disjoint_self_iff_empty] at hDisj
      have hCardK : (extEdge b).card = k := hUF (extEdge b) (hExtMemF b)
      rw [hDisj, Finset.card_empty] at hCardK
      omega
    refine hMF ⟨Finset.univ.image extEdge, ?_, ?_, ?_⟩
    · intro E hE
      rcases Finset.mem_image.mp hE with ⟨a, _, rfl⟩
      exact hExtMemF a
    · intro E₁ hE₁ E₂ hE₂ hne
      rcases Finset.mem_image.mp hE₁ with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hE₂ with ⟨b, _, rfl⟩
      exact hExtPairwise a b (fun h => hne (congrArg extEdge h))
    · rw [Finset.card_image_of_injective _ hExtInj, Finset.card_univ, Fintype.card_coe, hMCard]
  -- Existence of an absent (k - 1)-subset of C
  have hAbsentNonempty : (C.powersetCard (k - 1) \ T_fam).Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
    let sz : Fin (s + 1) → ℕ := fun i => if i.1 < s then k else k - 1
    have hSumSz : ∑ i : Fin (s + 1), sz i = C.card := by
      rw [hC_card]
      have hSplit :
          ∑ i : Fin (s + 1), sz i =
            ∑ _i ∈ (Finset.univ : Finset (Fin (s + 1))).filter (fun i => i.1 < s), k +
            ∑ _i ∈ (Finset.univ : Finset (Fin (s + 1))).filter (fun i => ¬ i.1 < s), (k - 1) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (s + 1)))
          (fun i : Fin (s + 1) => i.1 < s) sz]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          dsimp [sz]; split_ifs with h; rfl; exact False.elim (h (Finset.mem_filter.mp hi).2)
        · refine Finset.sum_congr rfl fun i hi => ?_
          dsimp [sz]; split_ifs with h; exact False.elim ((Finset.mem_filter.mp hi).2 h); rfl
      have hCardLt :
          ((Finset.univ : Finset (Fin (s + 1))).filter (fun i => i.1 < s)).card = s :=
        coreVerts_card (s + 1) s (Nat.le_succ s)
      have hCardGe :
          ((Finset.univ : Finset (Fin (s + 1))).filter (fun i => ¬ i.1 < s)).card = 1 := by
        have hTot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (s + 1)))) (fun i : Fin (s + 1) => i.1 < s)
        rw [hCardLt, Finset.card_univ, Fintype.card_fin] at hTot
        omega
      rw [hSplit, Finset.sum_const, Finset.sum_const, hCardLt, hCardGe]
      simp only [smul_eq_mul, one_mul]
      have hks_mul : s * k = k * s := Nat.mul_comm _ _
      have hmul_succ : k * (s + 1) = k * s + k := Nat.mul_succ k s
      omega
    obtain ⟨P, hPsub, hPcard, hPdisj, _⟩ := finset_partition_of_sum_card C sz hSumSz
    have hPMem : ∀ i : Fin (s + 1), P i ∈ T_fam := by
      intro i
      by_cases his : i.1 < s
      · have hPiCard : (P i).card = k := by simpa [sz, his] using hPcard i
        obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq (by rw [hPiCard]; omega : k - 1 ≤ (P i).card)
        have hQT : Q ∈ T_fam := hEmpty (Finset.mem_powersetCard.mpr ⟨hQP.trans (hPsub i), hQcard⟩)
        exact hT_upward hQT hQP (hPsub i) (le_of_eq hPiCard)
      · have hPiCard : (P i).card = k - 1 := by simpa [sz, his] using hPcard i
        exact hEmpty (Finset.mem_powersetCard.mpr ⟨hPsub i, hPiCard⟩)
    have hPInj : Function.Injective P := by
      intro i j hEq
      by_contra hij
      have hDisj := hPdisj i j hij
      rw [hEq, Finset.disjoint_self_iff_empty] at hDisj
      have hPos : 0 < (P j).card := by
        rw [hPcard j]; dsimp [sz]; split_ifs <;> omega
      rw [hDisj, Finset.card_empty] at hPos
      omega
    refine hT_matchingFree ⟨Finset.univ.image P, ?_, ?_, ?_⟩
    · intro X hX; rcases Finset.mem_image.mp hX with ⟨i, _, rfl⟩; exact hPMem i
    · intro X₁ hX₁ X₂ hX₂ hne
      rcases Finset.mem_image.mp hX₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hX₂ with ⟨j, _, rfl⟩
      exact hPdisj i j (fun h => hne (congrArg P h))
    · rw [Finset.card_image_of_injective _ hPInj, Finset.card_univ, Fintype.card_fin]
  -- Choose absent (k - 1)-set G0 minimizing vertex sum
  obtain ⟨G0, hG0mem, hG0min⟩ :=
    Finset.exists_min_image (C.powersetCard (k - 1) \ T_fam) (fun G => ∑ u ∈ G, u.1) hAbsentNonempty
  have hG0pow : G0 ∈ C.powersetCard (k - 1) := (Finset.mem_sdiff.mp hG0mem).1
  have hG0notT : G0 ∉ T_fam := (Finset.mem_sdiff.mp hG0mem).2
  have hG0subC : G0 ⊆ C := (Finset.mem_powersetCard.mp hG0pow).1
  have hG0card : G0.card = k - 1 := (Finset.mem_powersetCard.mp hG0pow).2
  -- G0 ∪ {v_ext} is absent from F, so adding it yields an s-matching in F disjoint from G0
  let E_probe : Finset (Fin n) := insert v_ext G0
  have hv_not_G0 : v_ext ∉ G0 := fun h => hv_ext_not_C (hG0subC h)
  have hProbeCard : E_probe.card = k := by
    rw [Finset.card_insert_of_notMem hv_not_G0, hG0card]; omega
  have hProbeNotF : E_probe ∉ F := by
    intro hInF
    have hInter : E_probe ∩ C = G0 := by
      ext v
      simp only [E_probe, Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hvG, hvC⟩
        · exact False.elim (hv_ext_not_C hvC)
        · exact hvG
      · intro hvG
        exact ⟨Or.inr hvG, hG0subC hvG⟩
    exact hG0notT (Finset.mem_image.mpr ⟨E_probe, hInF, hInter⟩)
  have hInsertNotFree : ¬ IsMatchingFree (s + 1) (insert E_probe F) := by
    intro hFree
    have hUins : IsUniform k (insert E_probe F) := by
      intro E hE
      rcases Finset.mem_insert.mp hE with rfl | hEF
      · exact hProbeCard
      · exact hUF E hEF
    have hLe := card_le_erdosMatchingNum hUins hFree
    rw [Finset.card_insert_of_notMem hProbeNotF, ← hCardF] at hLe
    omega
  unfold IsMatchingFree at hInsertNotFree
  push Not at hInsertNotFree
  rcases hInsertNotFree with ⟨M_full, hMfullSub, hMfullDisj, hMfullCard⟩
  have hProbeInM : E_probe ∈ M_full := by
    by_contra hNotM
    have hSubF : M_full ⊆ F := by
      intro E hEM
      rcases Finset.mem_insert.mp (hMfullSub hEM) with rfl | hEF
      · exact False.elim (hNotM hEM)
      · exact hEF
    exact hMF ⟨M_full, hSubF, hMfullDisj, hMfullCard⟩
  let M0 : Finset (Finset (Fin n)) := M_full.erase E_probe
  have hM0subF : M0 ⊆ F := by
    intro E hEM0
    rcases Finset.mem_erase.mp hEM0 with ⟨hne, hEM⟩
    rcases Finset.mem_insert.mp (hMfullSub hEM) with rfl | hEF
    · exact False.elim (hne rfl)
    · exact hEF
  have hM0card : M0.card = s := by
    rw [Finset.card_erase_of_mem hProbeInM, hMfullCard]; rfl
  have hM0disj : IsMatching M0 := isMatching_subset (Finset.erase_subset E_probe M_full) hMfullDisj
  have hM0disjG0 : ∀ E ∈ M0, Disjoint E G0 := by
    intro E hEM0
    have hne : E ≠ E_probe := (Finset.mem_erase.mp hEM0).1
    have hDisjProbe : Disjoint E E_probe := hMfullDisj (Finset.mem_of_mem_erase hEM0) hProbeInM hne
    exact hDisjProbe.mono_right (Finset.subset_insert v_ext G0)
  -- Compress M0 into C \ G0 to obtain blocks G : Fin s → Finset (Fin n)
  let eM0 : Fin s ≃ {x // x ∈ M0} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hM0card])
  let CG : Finset (Fin n) := C \ G0
  have hCGcard : CG.card = k * s := by
    have h1 := Finset.card_sdiff_add_card_inter C G0
    rw [Finset.inter_eq_right.mpr hG0subC, hC_card, hG0card] at h1
    have hmul_succ : k * (s + 1) = k * s + k := Nat.mul_succ k s
    dsimp only [CG]
    omega
  have hM0coreSub : Finset.univ.biUnion (fun r : Fin s => (eM0 r).1 ∩ C) ⊆ CG := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨r, _, hvr⟩
    rcases Finset.mem_inter.mp hvr with ⟨hvE, hvC⟩
    exact Finset.mem_sdiff.mpr ⟨hvC, Finset.disjoint_left.mp (hM0disjG0 _ (eM0 r).2) hvE⟩
  have hM0coreDisj : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ →
      Disjoint ((eM0 r₁).1 ∩ C) ((eM0 r₂).1 ∩ C) := by
    intro r₁ r₂ hne
    have hEne : (eM0 r₁).1 ≠ (eM0 r₂).1 :=
      fun h => hne (eM0.injective (Subtype.ext h))
    exact (hM0disj (eM0 r₁).2 (eM0 r₂).2 hEne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  let Rem : Finset (Fin n) := CG \ Finset.univ.biUnion (fun r : Fin s => (eM0 r).1 ∩ C)
  have hSumRem : ∑ r : Fin s, (k - ((eM0 r).1 ∩ C).card) = Rem.card := by
    have hUcard :
        (Finset.univ.biUnion (fun r : Fin s => (eM0 r).1 ∩ C)).card =
          ∑ r : Fin s, ((eM0 r).1 ∩ C).card :=
      Finset.card_biUnion (fun r₁ _ r₂ _ hne => hM0coreDisj r₁ r₂ hne)
    have h1 := Finset.card_sdiff_add_card_inter CG
      (Finset.univ.biUnion (fun r : Fin s => (eM0 r).1 ∩ C))
    rw [Finset.inter_eq_right.mpr hM0coreSub, hCGcard, hUcard] at h1
    dsimp only [Rem] at h1 ⊢
    have hAdd :
        ∑ r : Fin s, (k - ((eM0 r).1 ∩ C).card) + ∑ r : Fin s, ((eM0 r).1 ∩ C).card = k * s := by
      rw [← Finset.sum_add_distrib]
      calc
        ∑ r : Fin s, (k - ((eM0 r).1 ∩ C).card + ((eM0 r).1 ∩ C).card) = ∑ _r : Fin s, k := by
          refine Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel ?_
          exact (Finset.card_le_card Finset.inter_subset_left).trans_eq
            (hUF _ (hM0subF (eM0 r).2))
        _ = k * s := by simp [Nat.mul_comm]
    omega
  obtain ⟨PRem, hPRemSub, hPRemCard, hPRemDisj, hPRemUnion⟩ :=
    finset_partition_of_sum_card Rem (fun r : Fin s => k - ((eM0 r).1 ∩ C).card) hSumRem
  let G : Fin s → Finset (Fin n) := fun r => ((eM0 r).1 ∩ C) ∪ PRem r
  have hG_disj_part : ∀ r : Fin s, Disjoint ((eM0 r).1 ∩ C) (PRem r) := by
    intro r
    rw [Finset.disjoint_left]
    intro v hvIC hvP
    have hvRem := hPRemSub r hvP
    exact (Finset.mem_sdiff.mp hvRem).2 (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hvIC⟩)
  have hG_card : ∀ r : Fin s, (G r).card = k := by
    intro r
    rw [Finset.card_union_of_disjoint (hG_disj_part r), hPRemCard r]
    have : ((eM0 r).1 ∩ C).card ≤ k :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (hUF _ (hM0subF (eM0 r).2))
    omega
  have hG_memF : ∀ r : Fin s, G r ∈ F := by
    intro r
    let E := (eM0 r).1
    have hEF : E ∈ F := hM0subF (eM0 r).2
    have hKE : E ∩ C ⊆ E := Finset.inter_subset_left
    have hCardEK : (E \ (E ∩ C)).card = k - (E ∩ C).card := by
      have h1 := Finset.card_sdiff_add_card_inter E (E ∩ C)
      rw [Finset.inter_eq_right.mpr hKE, hUF E hEF] at h1
      omega
    refine hShift.replace_le hEF hKE (hG_disj_part r) ((hPRemCard r).trans hCardEK.symm) ?_
    intro x hxP y hyEK
    have hxCG : x ∈ CG := (Finset.mem_sdiff.mp (hPRemSub r hxP)).1
    have hxLt : x.1 < m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxCG).1).2
    have hyE : y ∈ E := (Finset.mem_sdiff.mp hyEK).1
    have hyNotC : y ∉ C := fun hyC => (Finset.mem_sdiff.mp hyEK).2 (Finset.mem_inter.mpr ⟨hyE, hyC⟩)
    have hyGe : m ≤ y.1 := by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hyNotC
      exact hyNotC
    exact Fin.le_def.mpr (by omega)
  have hG_subCG : ∀ r : Fin s, G r ⊆ CG := by
    intro r v hv
    rcases Finset.mem_union.mp hv with hvIC | hvP
    · exact hM0coreSub (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hvIC⟩)
    · exact (Finset.mem_sdiff.mp (hPRemSub r hvP)).1
  have hG_disj : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → Disjoint (G r₁) (G r₂) := by
    intro r₁ r₂ hne
    have h11 := hM0coreDisj r₁ r₂ hne
    have h22 := hPRemDisj r₁ r₂ hne
    have h12 : Disjoint ((eM0 r₁).1 ∩ C) (PRem r₂) := by
      rw [Finset.disjoint_left]
      intro v hvIC hvP
      exact (Finset.mem_sdiff.mp (hPRemSub r₂ hvP)).2
        (Finset.mem_biUnion.mpr ⟨r₁, Finset.mem_univ r₁, hvIC⟩)
    have h21 : Disjoint (PRem r₁) ((eM0 r₂).1 ∩ C) := by
      rw [Finset.disjoint_right]
      intro v hvIC hvP
      exact (Finset.mem_sdiff.mp (hPRemSub r₁ hvP)).2
        (Finset.mem_biUnion.mpr ⟨r₂, Finset.mem_univ r₂, hvIC⟩)
    dsimp [G]
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨h11, h12⟩, Finset.disjoint_union_right.mpr ⟨h21, h22⟩⟩
  have hG_union : Finset.univ.biUnion G = CG := by
    have hSub : Finset.univ.biUnion G ⊆ CG := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨r, _, hvr⟩
      exact hG_subCG r hvr
    have hCard : (Finset.univ.biUnion G).card = CG.card := by
      rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => hG_disj r₁ r₂ hne), hCGcard]
      simp [hG_card, Nat.mul_comm]
    exact Finset.eq_of_subset_of_card_le hSub (le_of_eq hCard.symm)
  -- Guaranteed edge G0 ∪ {min(G r)} ∈ F for each block r : Fin s
  have hG_min_edge : ∀ r : Fin s,
      insert ((G r).orderEmbOfFin (hG_card r) ⟨0, hk0⟩) G0 ∈ F := by
    intro r
    let vmin := (G r).orderEmbOfFin (hG_card r) ⟨0, hk0⟩
    have hvminG : vmin ∈ G r := Finset.orderEmbOfFin_mem (G r) (hG_card r) ⟨0, hk0⟩
    have hvminCG : vmin ∈ CG := hG_subCG r hvminG
    have hvminC : vmin ∈ C := (Finset.mem_sdiff.mp hvminCG).1
    have hvminNotG0 : vmin ∉ G0 := (Finset.mem_sdiff.mp hvminCG).2
    have hG0ne : G0.Nonempty := Finset.card_pos.mp (by omega)
    let wmax := G0.max' hG0ne
    have hwmaxG0 : wmax ∈ G0 := Finset.max'_mem G0 hG0ne
    by_cases hgt : wmax < vmin
    · -- Shift G r \ {vmin} onto G0
      have hKsub : ({vmin} : Finset (Fin n)) ⊆ G r := Finset.singleton_subset_iff.mpr hvminG
      have hDisj : Disjoint ({vmin} : Finset (Fin n)) G0 :=
        Finset.disjoint_singleton_left.mpr hvminNotG0
      have hCardDiff : G0.card = (G r \ {vmin}).card := by
        have h1 := Finset.card_sdiff_add_card_inter (G r) {vmin}
        rw [Finset.inter_eq_right.mpr hKsub, hG_card r, Finset.card_singleton] at h1
        rw [hG0card]; omega
      have hLe : ∀ x ∈ G0, ∀ y ∈ G r \ {vmin}, x ≤ y := by
        intro x hxG0 y hyDiff
        have hxW : x ≤ wmax := Finset.le_max' G0 x hxG0
        have hyG : y ∈ G r := (Finset.mem_sdiff.mp hyDiff).1
        have hvY : vmin ≤ y := orderEmbOfFin_zero_le (hG_card r) hk0 hyG
        exact hxW.trans ((le_of_lt hgt).trans hvY)
      have hInF := hShift.replace_le (hG_memF r) hKsub hDisj hCardDiff hLe
      have hEqSet : ({vmin} : Finset (Fin n)) ∪ G0 = insert vmin G0 := Finset.singleton_union vmin G0
      rwa [hEqSet] at hInF
    · -- Replace wmax by vmin < wmax: vertex sum strictly decreases, so G0' ∈ T_fam
      have hlt : vmin < wmax :=
        lt_of_le_of_ne (not_lt.mp hgt) (fun h => hvminNotG0 (h ▸ hwmaxG0))
      let G0' : Finset (Fin n) := insert vmin (G0.erase wmax)
      have hvminNotErase : vmin ∉ G0.erase wmax :=
        fun h => hvminNotG0 (Finset.mem_of_mem_erase h)
      have hG0'subC : G0' ⊆ C := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huE
        · exact hvminC
        · exact hG0subC (Finset.mem_of_mem_erase huE)
      have hG0'card : G0'.card = k - 1 := by
        rw [Finset.card_insert_of_notMem hvminNotErase, Finset.card_erase_of_mem hwmaxG0, hG0card]
        omega
      have hSumLt : ∑ u ∈ G0', u.1 < ∑ u ∈ G0, u.1 := by
        dsimp [G0']
        rw [Finset.sum_insert hvminNotErase]
        have hsumG0 := Finset.add_sum_erase G0 (fun u : Fin n => u.1) hwmaxG0
        have hlt_val : vmin.1 < wmax.1 := hlt
        omega
      have hG0'inT : G0' ∈ T_fam := by
        by_contra hNotT
        have hMemDiff : G0' ∈ C.powersetCard (k - 1) \ T_fam :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨hG0'subC, hG0'card⟩, hNotT⟩
        have hMinLe := hG0min G0' hMemDiff
        omega
      have hSubIns : G0' ⊆ insert vmin G0 := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huE
        · exact Finset.mem_insert_self vmin G0
        · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase huE)
      have hInsSubC : insert vmin G0 ⊆ C := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huG0
        · exact hvminC
        · exact hG0subC huG0
      have hInsCard : (insert vmin G0).card = k := by
        rw [Finset.card_insert_of_notMem hvminNotG0, hG0card]; omega
      have hInsInT : insert vmin G0 ∈ T_fam :=
        hT_upward hG0'inT hSubIns hInsSubC (le_of_eq hInsCard)
      exact (hT_card_k hInsSubC hInsCard).mp hInsInT
  -- Global active blocks and positive block width for all traces
  let activeBlocks : Finset (Fin n) → Finset (Fin s) :=
    fun X => Finset.univ.filter (fun r : Fin s => (X ∩ G r).Nonempty)
  have hActive_le_card : ∀ X : Finset (Fin n), (activeBlocks X).card ≤ X.card := by
    intro X
    have hSub : (activeBlocks X).biUnion (fun r => X ∩ G r) ⊆ X := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨r, _, hvr⟩
      exact (Finset.mem_inter.mp hvr).1
    have hDisj : ((activeBlocks X : Set (Fin s))).PairwiseDisjoint (fun r => X ∩ G r) := by
      intro r₁ _ r₂ _ hne
      exact (hG_disj r₁ r₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    calc
      (activeBlocks X).card = ∑ _r ∈ activeBlocks X, 1 := by simp
      _ ≤ ∑ r ∈ activeBlocks X, (X ∩ G r).card := by
        refine Finset.sum_le_sum fun r hr => ?_
        exact Finset.card_pos.mpr (Finset.mem_filter.mp hr).2
      _ = ((activeBlocks X).biUnion (fun r => X ∩ G r)).card := (Finset.card_biUnion hDisj).symm
      _ ≤ X.card := Finset.card_le_card hSub
  have hTrace_pos_width : ∀ T ∈ T_fam, 1 ≤ (activeBlocks T).card := by
    intro T hT
    by_contra hZero
    have hEqZero : (activeBlocks T).card = 0 := by omega
    have hEmpty : activeBlocks T = ∅ := Finset.card_eq_zero.mp hEqZero
    have hSubG0 : T ⊆ G0 := by
      intro v hvT
      have hvC : v ∈ C := (hT_sub_C T hT).1 hvT
      by_contra hvNotG0
      have hvCG : v ∈ CG := Finset.mem_sdiff.mpr ⟨hvC, hvNotG0⟩
      rw [← hG_union] at hvCG
      rcases Finset.mem_biUnion.mp hvCG with ⟨r, _, hvr⟩
      have hrAct : r ∈ activeBlocks T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨v, Finset.mem_inter.mpr ⟨hvT, hvr⟩⟩⟩
      rw [hEmpty] at hrAct
      simp at hrAct
    exact hG0notT (hT_upward hT hSubG0 hG0subC (by omega))
  -- Board vertex sets and board double-counting
  let Boards : Finset (Finset (Fin s)) := (Finset.univ : Finset (Fin s)).powersetCard k
  let boardVerts : Finset (Fin s) → Finset (Fin n) := fun I => G0 ∪ I.biUnion G
  have hSubBoard_iff : ∀ ⦃X : Finset (Fin n)⦄, X ⊆ C →
      ∀ ⦃I : Finset (Fin s)⦄, (X ⊆ boardVerts I ↔ activeBlocks X ⊆ I) := by
    intro X hXC I
    constructor
    · intro hXI r hrAct
      rcases (Finset.mem_filter.mp hrAct).2 with ⟨v, hvXGr⟩
      rcases Finset.mem_inter.mp hvXGr with ⟨hvX, hvGr⟩
      rcases Finset.mem_union.mp (hXI hvX) with hvG0 | hvU
      · exfalso
        exact (Finset.mem_sdiff.mp (hG_subCG r hvGr)).2 hvG0
      · rcases Finset.mem_biUnion.mp hvU with ⟨r', hr'I, hvGr'⟩
        by_cases hrr' : r = r'
        · exact hrr' ▸ hr'I
        · exfalso
          exact Finset.disjoint_left.mp (hG_disj r r' hrr') hvGr hvGr'
    · intro hActI v hvX
      have hvC : v ∈ C := hXC hvX
      by_cases hvG0 : v ∈ G0
      · exact Finset.mem_union_left _ hvG0
      · have hvCG : v ∈ CG := Finset.mem_sdiff.mpr ⟨hvC, hvG0⟩
        rw [← hG_union] at hvCG
        rcases Finset.mem_biUnion.mp hvCG with ⟨r, _, hvGr⟩
        have hrAct : r ∈ activeBlocks X :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, ⟨v, Finset.mem_inter.mpr ⟨hvX, hvGr⟩⟩⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hActI hrAct, hvGr⟩)
  -- Step A: Upper bound (F.card : ℝ) by total weight of T_fam across all boards
  have hF_le_traceSum :
      (F.card : ℝ) ≤ ∑ T ∈ T_fam, (b.choose (k - T.card) : ℝ) := by
    have hFib : F.card ≤ ∑ T ∈ T_fam, b.choose (k - T.card) := by
      rw [Finset.card_eq_sum_card_image (fun E => E ∩ C) F]
      refine Finset.sum_le_sum fun T hT => ?_
      have hInj : Set.InjOn (fun E : Finset (Fin n) => E \ C)
          (F.filter (fun E => E ∩ C = T) : Set (Finset (Fin n))) := by
        intro E₁ hE₁ E₂ hE₂ hDiffEq
        have h1 : E₁ ∩ C = T := (Finset.mem_filter.mp hE₁).2
        have h2 : E₂ ∩ C = T := (Finset.mem_filter.mp hE₂).2
        have hd : E₁ \ C = E₂ \ C := hDiffEq
        rw [← Finset.sdiff_union_inter E₁ C, ← Finset.sdiff_union_inter E₂ C, hd, h1, h2]
      have hMaps : Set.MapsTo (fun E : Finset (Fin n) => E \ C)
          (F.filter (fun E => E ∩ C = T) : Set (Finset (Fin n)))
          (((Finset.univ : Finset (Fin n)) \ C).powersetCard (k - T.card) :
            Set (Finset (Fin n))) := by
        intro E hE
        rcases Finset.mem_filter.mp hE with ⟨hEF, hEC⟩
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ E) (Finset.Subset.refl C), ?_⟩
        have h1 := Finset.card_sdiff_add_card_inter E C
        rw [hEC, hUF E hEF] at h1
        dsimp only; omega
      have hExtCard : ((Finset.univ : Finset (Fin n)) \ C).card = b := by
        have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) C
        rw [Finset.inter_eq_right.mpr (Finset.subset_univ C),
          Finset.card_univ, Fintype.card_fin, hC_card] at h1
        dsimp [b]; omega
      calc
        (F.filter (fun E => E ∩ C = T)).card
            ≤ (((Finset.univ : Finset (Fin n)) \ C).powersetCard (k - T.card)).card :=
          Finset.card_le_card_of_injOn _ hMaps hInj
        _ = b.choose (k - T.card) := by rw [Finset.card_powersetCard, hExtCard]
    exact_mod_cast hFib
  have hTraceSum_eq_Boards :
      ∑ T ∈ T_fam, (b.choose (k - T.card) : ℝ) =
        ∑ I ∈ Boards, ∑ T ∈ T_fam.filter (fun T => T ⊆ boardVerts I),
          boardWeight s k b (activeBlocks T).card T.card := by
    calc
      ∑ T ∈ T_fam, (b.choose (k - T.card) : ℝ)
          = ∑ T ∈ T_fam,
              ∑ _I ∈ Boards.filter (fun I => T ⊆ boardVerts I),
                boardWeight s k b (activeBlocks T).card T.card := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTc : (activeBlocks T).card ≤ k :=
          (hActive_le_card T).trans (hT_sub_C T hT).2
        have hFiltEq :
            Boards.filter (fun I => T ⊆ boardVerts I) =
              Boards.filter (fun I => activeBlocks T ⊆ I) := by
          refine Finset.filter_congr fun I _ => @hSubBoard_iff T (hT_sub_C T hT).1 I
        rw [hFiltEq, Finset.sum_const, boards_containing_card hks (activeBlocks T) hTc,
          nsmul_eq_mul]
        dsimp [boardWeight]
        have hPos : 0 < (s - (activeBlocks T).card).choose (k - (activeBlocks T).card) :=
          Nat.choose_pos (by omega)
        have hNe : (((s - (activeBlocks T).card).choose (k - (activeBlocks T).card) : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hPos)
        exact (mul_div_cancel₀ _ hNe).symm
      _ = ∑ I ∈ Boards, ∑ T ∈ T_fam.filter (fun T => T ⊆ boardVerts I),
            boardWeight s k b (activeBlocks T).card T.card := by
        simp only [Finset.sum_filter]
        exact Finset.sum_comm
  -- Step B: Exact identity for (m.choose k : ℝ) across all boards
  have hCliqueSum_eq_Boards :
      (m.choose k : ℝ) =
        ∑ I ∈ Boards, ∑ E ∈ (boardVerts I).powersetCard k,
          boardWeight s k b (activeBlocks E).card k := by
    have hCk : (C.powersetCard k).card = m.choose k := by
      rw [Finset.card_powersetCard, hC_card]
    calc
      (m.choose k : ℝ) = ∑ _E ∈ C.powersetCard k, (1 : ℝ) := by
        rw [Finset.sum_const, hCk, nsmul_eq_mul, mul_one]
      _ = ∑ E ∈ C.powersetCard k,
            ∑ _I ∈ Boards.filter (fun I => E ⊆ boardVerts I),
              boardWeight s k b (activeBlocks E).card k := by
        refine Finset.sum_congr rfl fun E hE => ?_
        rcases Finset.mem_powersetCard.mp hE with ⟨hEC, hEk⟩
        have hEc : (activeBlocks E).card ≤ k := (hActive_le_card E).trans_eq hEk
        have hFiltEq :
            Boards.filter (fun I => E ⊆ boardVerts I) =
              Boards.filter (fun I => activeBlocks E ⊆ I) :=
          Finset.filter_congr fun I _ => @hSubBoard_iff E hEC I
        rw [hFiltEq, Finset.sum_const, boards_containing_card hks (activeBlocks E) hEc,
          nsmul_eq_mul]
        dsimp [boardWeight]
        rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
        have hPos : 0 < (s - (activeBlocks E).card).choose (k - (activeBlocks E).card) :=
          Nat.choose_pos (by omega)
        have hNe : (((s - (activeBlocks E).card).choose (k - (activeBlocks E).card) : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hPos)
        exact (mul_div_cancel₀ _ hNe).symm
      _ = ∑ I ∈ Boards, ∑ E ∈ (C.powersetCard k).filter (fun E => E ⊆ boardVerts I),
            boardWeight s k b (activeBlocks E).card k := by
        simp only [Finset.sum_filter]
        exact Finset.sum_comm
      _ = ∑ I ∈ Boards, ∑ E ∈ (boardVerts I).powersetCard k,
            boardWeight s k b (activeBlocks E).card k := by
        refine Finset.sum_congr rfl fun I _ => ?_
        have hBoardSubC : boardVerts I ⊆ C := by
          intro v hv
          rcases Finset.mem_union.mp hv with hvG0 | hvU
          · exact hG0subC hvG0
          · rcases Finset.mem_biUnion.mp hvU with ⟨r, _, hvr⟩
            exact (Finset.mem_sdiff.mp (hG_subCG r hvr)).1
        have hEqPow :
            (C.powersetCard k).filter (fun E => E ⊆ boardVerts I) =
              (boardVerts I).powersetCard k := by
          ext E
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨_, hEk⟩, hEB⟩; exact ⟨hEB, hEk⟩
          · rintro ⟨hEB, hEk⟩; exact ⟨⟨hEB.trans hBoardSubC, hEk⟩, hEB⟩
        rw [hEqPow]
  -- Step C: Compare each concrete board I via abstract board embedding
  have hBoardWise : ∀ I ∈ Boards,
      ∑ T ∈ T_fam.filter (fun T => T ⊆ boardVerts I),
          boardWeight s k b (activeBlocks T).card T.card ≤
        ∑ E ∈ (boardVerts I).powersetCard k,
          boardWeight s k b (activeBlocks E).card k := by
    intro I hI
    have hIcard : I.card = k := (Finset.mem_powersetCard.mp hI).2
    let eI : Fin k ↪o Fin s := I.orderEmbOfFin hIcard
    let eG0 : Fin (k - 1) ↪o Fin n := G0.orderEmbOfFin hG0card
    let eB : Fin k → (Fin k ↪o Fin n) := fun r => (G (eI r)).orderEmbOfFin (hG_card (eI r))
    let phi : BoardVert k → Fin n
      | Sum.inl x => eG0 x
      | Sum.inr (r, y) => eB r y
    have hPhiInj : Function.Injective phi := by
      intro u₁ u₂ hEq
      cases u₁ with
      | inl x₁ =>
        cases u₂ with
        | inl x₂ =>
          dsimp [phi] at hEq
          exact congrArg Sum.inl (eG0.injective hEq)
        | inr ry₂ =>
          exfalso
          dsimp [phi] at hEq
          have hxG0 : eG0 x₁ ∈ G0 := Finset.orderEmbOfFin_mem G0 hG0card x₁
          have hyGr : eB ry₂.1 ry₂.2 ∈ G (eI ry₂.1) :=
            Finset.orderEmbOfFin_mem (G (eI ry₂.1)) (hG_card (eI ry₂.1)) ry₂.2
          rw [← hEq] at hyGr
          exact (Finset.mem_sdiff.mp (hG_subCG (eI ry₂.1) hyGr)).2 hxG0
      | inr ry₁ =>
        cases u₂ with
        | inl x₂ =>
          exfalso
          dsimp [phi] at hEq
          have hxG0 : eG0 x₂ ∈ G0 := Finset.orderEmbOfFin_mem G0 hG0card x₂
          have hyGr : eB ry₁.1 ry₁.2 ∈ G (eI ry₁.1) :=
            Finset.orderEmbOfFin_mem (G (eI ry₁.1)) (hG_card (eI ry₁.1)) ry₁.2
          rw [hEq] at hyGr
          exact (Finset.mem_sdiff.mp (hG_subCG (eI ry₁.1) hyGr)).2 hxG0
        | inr ry₂ =>
          rcases ry₁ with ⟨r₁, y₁⟩
          rcases ry₂ with ⟨r₂, y₂⟩
          dsimp [phi] at hEq
          by_cases hr : r₁ = r₂
          · subst hr
            exact congrArg (fun z => Sum.inr (r₁, z)) ((eB r₁).injective hEq)
          · exfalso
            have hy₁ : eB r₁ y₁ ∈ G (eI r₁) :=
              Finset.orderEmbOfFin_mem _ (hG_card _) y₁
            have hy₂ : eB r₂ y₂ ∈ G (eI r₂) :=
              Finset.orderEmbOfFin_mem _ (hG_card _) y₂
            rw [← hEq] at hy₂
            have hneI : eI r₁ ≠ eI r₂ := fun h => hr (eI.injective h)
            exact Finset.disjoint_left.mp (hG_disj _ _ hneI) hy₁ hy₂
    have hPhiUniv : (Finset.univ : Finset (BoardVert k)).image phi = boardVerts I := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, boardVerts, Finset.mem_union,
        Finset.mem_biUnion]
      constructor
      · rintro ⟨u, rfl⟩
        cases u with
        | inl x => exact Or.inl (Finset.orderEmbOfFin_mem G0 hG0card x)
        | inr ry =>
          exact Or.inr ⟨eI ry.1, Finset.orderEmbOfFin_mem I hIcard ry.1,
            Finset.orderEmbOfFin_mem _ (hG_card _) ry.2⟩
      · rintro (hvG0 | ⟨s_idx, hsI, hvGs⟩)
        · have hvR : v ∈ Set.range eG0 := by rwa [Finset.range_orderEmbOfFin]
          rcases hvR with ⟨x, rfl⟩
          exact ⟨Sum.inl x, rfl⟩
        · have hsR : s_idx ∈ Set.range eI := by rwa [Finset.range_orderEmbOfFin]
          rcases hsR with ⟨r, rfl⟩
          have hvR : v ∈ Set.range (eB r) := by rwa [Finset.range_orderEmbOfFin]
          rcases hvR with ⟨y, rfl⟩
          exact ⟨Sum.inr (r, y), rfl⟩
    have hBoardSubC : boardVerts I ⊆ C := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvG0 | hvU
      · exact hG0subC hvG0
      · rcases Finset.mem_biUnion.mp hvU with ⟨r, _, hvr⟩
        exact (Finset.mem_sdiff.mp (hG_subCG r hvr)).1
    have hWidthEq : ∀ X : Finset (BoardVert k),
        (activeBlocks (X.image phi)).card = boardWidth k X := by
      intro X
      have hImgEq :
          (Finset.univ.filter (fun r : Fin k => (X ∩ boardBlock k r).Nonempty)).image eI =
            activeBlocks (X.image phi) := by
        ext s_idx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, activeBlocks]
        constructor
        · rintro ⟨r, ⟨u, hu⟩, rfl⟩
          rcases Finset.mem_inter.mp hu with ⟨huX, huB⟩
          rcases Finset.mem_image.mp huB with ⟨y, _, rfl⟩
          refine ⟨eB r y, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨Sum.inr (r, y), huX, rfl⟩,
            Finset.orderEmbOfFin_mem _ (hG_card _) y⟩⟩
        · rintro ⟨v, hv⟩
          rcases Finset.mem_inter.mp hv with ⟨hvImg, hvGs⟩
          rcases Finset.mem_image.mp hvImg with ⟨u, huX, rfl⟩
          cases u with
          | inl x =>
            exfalso
            have hxG0 : eG0 x ∈ G0 := Finset.orderEmbOfFin_mem G0 hG0card x
            exact (Finset.mem_sdiff.mp (hG_subCG s_idx hvGs)).2 hxG0
          | inr ry =>
            have hyGr : eB ry.1 ry.2 ∈ G (eI ry.1) :=
              Finset.orderEmbOfFin_mem _ (hG_card _) ry.2
            have hsEq : eI ry.1 = s_idx := by
              by_contra hne
              exact Finset.disjoint_left.mp (hG_disj _ _ hne) hyGr hvGs
            refine ⟨ry.1, ⟨Sum.inr ry, Finset.mem_inter.mpr ⟨huX, ?_⟩⟩, hsEq⟩
            exact Finset.mem_image.mpr ⟨ry.2, Finset.mem_univ ry.2, rfl⟩
      dsimp [boardWidth]
      rw [← hImgEq, Finset.card_image_of_injective _ eI.injective]
    -- Define pullback system A on BoardVert k
    let A : Finset (Finset (BoardVert k)) :=
      Finset.univ.filter (fun X => X.card ≤ k ∧ X.image phi ∈ T_fam)
    have hA_card_le : ∀ X ∈ A, X.card ≤ k := fun X hX => (Finset.mem_filter.mp hX).2.1
    have hImgSubC : ∀ X : Finset (BoardVert k), X.image phi ⊆ C := by
      intro X
      have : X.image phi ⊆ (Finset.univ : Finset (BoardVert k)).image phi :=
        Finset.image_subset_image (Finset.subset_univ X)
      exact this.trans (hPhiUniv.symm ▸ hBoardSubC)
    have hSys : IsAbstractBoardSystem k A := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro X hX Y hXY hYk
        have hXT : X.image phi ∈ T_fam := (Finset.mem_filter.mp hX).2.2
        have hSub : X.image phi ⊆ Y.image phi := Finset.image_subset_image hXY
        have hCardY : (Y.image phi).card ≤ k := by
          rw [Finset.card_image_of_injective _ hPhiInj]; exact hYk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hYk,
          hT_upward hXT hSub (hImgSubC Y) hCardY⟩
      · rintro ⟨MA, hMAA, hMADisj, hMACard⟩
        let liftSet : Finset (BoardVert k) → Finset (Fin n) := fun X => X.image phi
        have hLiftInj : Function.Injective liftSet := by
          intro X₁ X₂ hEq
          dsimp [liftSet] at hEq
          ext u
          constructor
          · intro hu
            have hmem : phi u ∈ X₂.image phi := by rw [← hEq]; exact Finset.mem_image_of_mem phi hu
            rcases Finset.mem_image.mp hmem with ⟨u', hu', hphi⟩
            rw [← hPhiInj hphi]; exact hu'
          · intro hu
            have hmem : phi u ∈ X₁.image phi := by rw [hEq]; exact Finset.mem_image_of_mem phi hu
            rcases Finset.mem_image.mp hmem with ⟨u', hu', hphi⟩
            rw [← hPhiInj hphi]; exact hu'
        let M_board : Finset (Finset (Fin n)) := MA.image liftSet
        let M_rest : Finset (Finset (Fin n)) := ((Finset.univ : Finset (Fin s)) \ I).image G
        have hG_inj : Function.Injective G := by
          intro r₁ r₂ hEq
          by_contra hne
          have hDisj := hG_disj r₁ r₂ hne
          rw [hEq, Finset.disjoint_self_iff_empty] at hDisj
          have hCard := hG_card r₂
          rw [hDisj, Finset.card_empty] at hCard
          omega
        have hDisjSets : ∀ X ∈ M_board, ∀ Y ∈ M_rest, Disjoint X Y := by
          intro X hX Y hY
          rcases Finset.mem_image.mp hX with ⟨X₀, _, rfl⟩
          rcases Finset.mem_image.mp hY with ⟨r, hrDiff, rfl⟩
          have hrNotI : r ∉ I := (Finset.mem_sdiff.mp hrDiff).2
          have hXsubB : X₀.image phi ⊆ boardVerts I := by
            rw [← hPhiUniv]; exact Finset.image_subset_image (Finset.subset_univ X₀)
          have hBdisjGr : Disjoint (G0 ∪ I.biUnion G) (G r) := by
            refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
            · rw [Finset.disjoint_right]
              intro v hvGr hvG0
              exact (Finset.mem_sdiff.mp (hG_subCG r hvGr)).2 hvG0
            · rw [Finset.disjoint_left]
              intro v hvU hvGr
              rcases Finset.mem_biUnion.mp hvU with ⟨r', hr'I, hvGr'⟩
              have hne : r' ≠ r := fun h => hrNotI (h ▸ hr'I)
              exact Finset.disjoint_left.mp (hG_disj r' r hne) hvGr' hvGr
          exact hBdisjGr.mono_left hXsubB
        have hDisjFam : Disjoint M_board M_rest := by
          rw [Finset.disjoint_left]
          intro X hXB hXR
          have hD := hDisjSets X hXB X hXR
          rw [Finset.disjoint_self_iff_empty] at hD
          rcases Finset.mem_image.mp hXR with ⟨r, _, hGrEq⟩
          have hCard := hG_card r
          rw [hGrEq, hD, Finset.card_empty] at hCard
          omega
        refine hT_matchingFree ⟨M_board ∪ M_rest, ?_, ?_, ?_⟩
        · intro Z hZ
          rcases Finset.mem_union.mp hZ with hZB | hZR
          · rcases Finset.mem_image.mp hZB with ⟨X₀, hX₀MA, rfl⟩
            exact (Finset.mem_filter.mp (hMAA hX₀MA)).2.2
          · rcases Finset.mem_image.mp hZR with ⟨r, _, rfl⟩
            exact (hT_card_k ((hG_subCG r).trans Finset.sdiff_subset) (hG_card r)).mpr (hG_memF r)
        · intro Z₁ hZ₁ Z₂ hZ₂ hne
          rcases Finset.mem_union.mp hZ₁ with hZ₁B | hZ₁R <;>
            rcases Finset.mem_union.mp hZ₂ with hZ₂B | hZ₂R
          · rcases Finset.mem_image.mp hZ₁B with ⟨X₁, hX₁, rfl⟩
            rcases Finset.mem_image.mp hZ₂B with ⟨X₂, hX₂, rfl⟩
            have hXne : X₁ ≠ X₂ := fun h => hne (congrArg liftSet h)
            have hDX : Disjoint X₁ X₂ := hMADisj hX₁ hX₂ hXne
            change Disjoint (X₁.image phi) (X₂.image phi)
            rw [Finset.disjoint_left] at hDX ⊢
            intro v hv₁ hv₂
            rcases Finset.mem_image.mp hv₁ with ⟨u₁, hu₁, rfl⟩
            rcases Finset.mem_image.mp hv₂ with ⟨u₂, hu₂, hEq⟩
            exact hDX hu₁ (hPhiInj hEq.symm ▸ hu₂)
          · exact hDisjSets Z₁ hZ₁B Z₂ hZ₂R
          · exact (hDisjSets Z₂ hZ₂B Z₁ hZ₁R).symm
          · rcases Finset.mem_image.mp hZ₁R with ⟨r₁, _, rfl⟩
            rcases Finset.mem_image.mp hZ₂R with ⟨r₂, _, rfl⟩
            exact hG_disj r₁ r₂ (fun h => hne (congrArg G h))
        · rw [Finset.card_union_of_disjoint hDisjFam]
          have hC1 : M_board.card = k + 1 := by
            dsimp [M_board]
            rw [Finset.card_image_of_injective _ hLiftInj, hMACard]
          have hC2 : M_rest.card = s - k := by
            dsimp [M_rest]
            rw [Finset.card_image_of_injective _ hG_inj]
            have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin s)) I
            rw [Finset.inter_eq_right.mpr (Finset.subset_univ I),
              Finset.card_univ, Fintype.card_fin, hIcard] at h1
            omega
          omega
      · intro r hk0'
        let X₀ : Finset (BoardVert k) := insert (Sum.inr (r, ⟨0, hk0'⟩)) (boardG0 k)
        have hNotIn : (Sum.inr (r, ⟨0, hk0'⟩) : BoardVert k) ∉ boardG0 k := by
          simp [boardG0]
        have hG0absCard : (boardG0 k).card = k - 1 := by
          dsimp [boardG0]
          rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
        have hX₀card : X₀.card = k := by
          dsimp [X₀]
          rw [Finset.card_insert_of_notMem hNotIn, hG0absCard]; omega
        have hImgG0 : (boardG0 k).image phi = G0 := by
          ext v
          simp only [boardG0, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, ⟨x, rfl⟩, rfl⟩
            exact Finset.orderEmbOfFin_mem G0 hG0card x
          · intro hvG0
            have hvR : v ∈ Set.range eG0 := by rwa [Finset.range_orderEmbOfFin]
            rcases hvR with ⟨x, rfl⟩
            exact ⟨Sum.inl x, ⟨x, rfl⟩, rfl⟩
        have hImgX₀ : X₀.image phi = insert ((G (eI r)).orderEmbOfFin (hG_card (eI r)) ⟨0, hk0⟩) G0 := by
          dsimp [X₀]
          rw [Finset.image_insert, hImgG0]
        have hInF : X₀.image phi ∈ F := by
          rw [hImgX₀]; exact hG_min_edge (eI r)
        have hInT : X₀.image phi ∈ T_fam :=
          (hT_card_k (hImgSubC X₀) (by rw [Finset.card_image_of_injective _ hPhiInj, hX₀card])).mpr hInF
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ X₀, le_of_eq hX₀card, hInT⟩
      · intro X hX
        rw [← hWidthEq X]
        exact hTrace_pos_width _ (Finset.mem_filter.mp hX).2.2
    -- Apply abstract board inequality to A and transport back along phi
    have hAbs := hBoardIneq A hSys hA_card_le
    -- Map A ≃ T_fam.filter (· ⊆ boardVerts I) and powersetCard k (BoardVert k) ≃ powersetCard k (boardVerts I)
    let liftSet : Finset (BoardVert k) → Finset (Fin n) := fun X => X.image phi
    have hLiftInj : Function.Injective liftSet := by
      intro X₁ X₂ hEq
      dsimp [liftSet] at hEq
      ext u
      constructor
      · intro hu
        have hmem : phi u ∈ X₂.image phi := by rw [← hEq]; exact Finset.mem_image_of_mem phi hu
        rcases Finset.mem_image.mp hmem with ⟨u', hu', hphi⟩
        rw [← hPhiInj hphi]; exact hu'
      · intro hu
        have hmem : phi u ∈ X₁.image phi := by rw [hEq]; exact Finset.mem_image_of_mem phi hu
        rcases Finset.mem_image.mp hmem with ⟨u', hu', hphi⟩
        rw [← hPhiInj hphi]; exact hu'
    have hA_image : A.image liftSet = T_fam.filter (fun T => T ⊆ boardVerts I) := by
      ext T
      simp only [A, liftSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨X, ⟨_, hXT⟩, rfl⟩
        refine ⟨hXT, ?_⟩
        rw [← hPhiUniv]
        exact Finset.image_subset_image (Finset.subset_univ X)
      · rintro ⟨hTT, hTB⟩
        let X : Finset (BoardVert k) := Finset.univ.filter (fun u => phi u ∈ T)
        have hXimg : X.image phi = T := by
          ext v
          simp only [X, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, huT, rfl⟩; exact huT
          · intro hvT
            have hvUniv : v ∈ (Finset.univ : Finset (BoardVert k)).image phi := by
              rw [hPhiUniv]; exact hTB hvT
            rcases Finset.mem_image.mp hvUniv with ⟨u, _, rfl⟩
            exact ⟨u, hvT, rfl⟩
        have hXcard : X.card ≤ k := by
          have : (X.image phi).card ≤ k := hXimg ▸ (hT_sub_C T hTT).2
          rwa [Finset.card_image_of_injective _ hPhiInj] at this
        exact ⟨X, ⟨hXcard, hXimg ▸ hTT⟩, hXimg⟩
    have hPow_image :
        ((Finset.univ : Finset (BoardVert k)).powersetCard k).image liftSet =
          (boardVerts I).powersetCard k := by
      ext E
      simp only [liftSet, Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨Y, hYk, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [← hPhiUniv]; exact Finset.image_subset_image (Finset.subset_univ Y)
        · rw [Finset.card_image_of_injective _ hPhiInj, hYk]
      · rintro ⟨hEB, hEk⟩
        let Y : Finset (BoardVert k) := Finset.univ.filter (fun u => phi u ∈ E)
        have hYimg : Y.image phi = E := by
          ext v
          simp only [Y, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, huE, rfl⟩; exact huE
          · intro hvE
            have hvUniv : v ∈ (Finset.univ : Finset (BoardVert k)).image phi := by
              rw [hPhiUniv]; exact hEB hvE
            rcases Finset.mem_image.mp hvUniv with ⟨u, _, rfl⟩
            exact ⟨u, hvE, rfl⟩
        have hYcard : Y.card = k := by
          have : (Y.image phi).card = k := hYimg ▸ hEk
          rwa [Finset.card_image_of_injective _ hPhiInj] at this
        exact ⟨Y, hYcard, hYimg⟩
    have hSumA :
        ∑ T ∈ T_fam.filter (fun T => T ⊆ boardVerts I),
            boardWeight s k b (activeBlocks T).card T.card =
          ∑ X ∈ A.filter (fun X => X.card < k),
            boardWeight s k b (boardWidth k X) X.card +
          ∑ X ∈ A.filter (fun X => ¬ X.card < k),
            boardWeight s k b (boardWidth k X) k := by
      rw [← hA_image, Finset.sum_image (fun x _ y _ h => hLiftInj h)]
      have hTerm : ∀ X ∈ A,
          boardWeight s k b (activeBlocks (liftSet X)).card (liftSet X).card =
            boardWeight s k b (boardWidth k X) X.card := by
        intro X _
        dsimp [liftSet]
        rw [hWidthEq X, Finset.card_image_of_injective _ hPhiInj]
      rw [Finset.sum_congr rfl hTerm,
        ← Finset.sum_filter_add_sum_filter_not A (fun X => X.card < k)]
      congr 1
      refine Finset.sum_congr rfl fun X hX => ?_
      have hXk : X.card = k := by
        have hle := hA_card_le X (Finset.mem_filter.mp hX).1
        have hge := (Finset.mem_filter.mp hX).2
        omega
      rw [hXk]
    have hA_eq_inter :
        A.filter (fun X => ¬ X.card < k) =
          ((Finset.univ : Finset (BoardVert k)).powersetCard k) ∩ A := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hXA, hge⟩
        have hle := hA_card_le X hXA
        exact ⟨by omega, hXA⟩
      · rintro ⟨hXk, hXA⟩
        exact ⟨hXA, by omega⟩
    have hSumPow :
        ∑ E ∈ (boardVerts I).powersetCard k,
            boardWeight s k b (activeBlocks E).card k =
          ∑ Y ∈ ((Finset.univ : Finset (BoardVert k)).powersetCard k) \ A,
            boardWeight s k b (boardWidth k Y) k +
          ∑ Y ∈ ((Finset.univ : Finset (BoardVert k)).powersetCard k) ∩ A,
            boardWeight s k b (boardWidth k Y) k := by
      rw [← hPow_image, Finset.sum_image (fun x _ y _ h => hLiftInj h)]
      have hTerm : ∀ Y ∈ (Finset.univ : Finset (BoardVert k)).powersetCard k,
          boardWeight s k b (activeBlocks (liftSet Y)).card k =
            boardWeight s k b (boardWidth k Y) k := by
        intro Y _; dsimp [liftSet]; rw [hWidthEq Y]
      rw [Finset.sum_congr rfl hTerm]
      have hSplitPow := Finset.sum_sdiff (s₁ := ((Finset.univ : Finset (BoardVert k)).powersetCard k) ∩ A)
        (s₂ := (Finset.univ : Finset (BoardVert k)).powersetCard k)
        (f := fun Y => boardWeight s k b (boardWidth k Y) k)
        Finset.inter_subset_left
      have hSdiffEq :
          ((Finset.univ : Finset (BoardVert k)).powersetCard k) \
            (((Finset.univ : Finset (BoardVert k)).powersetCard k) ∩ A) =
          ((Finset.univ : Finset (BoardVert k)).powersetCard k) \ A := by
        ext Y; simp [Finset.mem_sdiff]
      rw [hSdiffEq] at hSplitPow
      exact hSplitPow.symm
    rw [hSumA, hA_eq_inter, hSumPow]
    linarith [hAbs]
  -- Combine across all boards
  have hTotalReal : (F.card : ℝ) ≤ (m.choose k : ℝ) := by
    calc
      (F.card : ℝ) ≤ ∑ T ∈ T_fam, (b.choose (k - T.card) : ℝ) := hF_le_traceSum
      _ = ∑ I ∈ Boards, ∑ T ∈ T_fam.filter (fun T => T ⊆ boardVerts I),
            boardWeight s k b (activeBlocks T).card T.card := hTraceSum_eq_Boards
      _ ≤ ∑ I ∈ Boards, ∑ E ∈ (boardVerts I).powersetCard k,
            boardWeight s k b (activeBlocks E).card k :=
          Finset.sum_le_sum hBoardWise
      _ = (m.choose k : ℝ) := hCliqueSum_eq_Boards.symm
  exact Nat.cast_le.mp hTotalReal

end TruthMines.Results.ErdosMatchingNearPerfect
