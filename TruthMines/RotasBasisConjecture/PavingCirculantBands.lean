import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card
import TruthMines.RotasBasisConjecture.CommonFlagCirculantBands

/-!
# All-Length Circulant Rectangular Rota Decompositions for Paving Matroids

Jim Geelen and Peter J. Humphries (*"Rota's basis conjecture for paving matroids"*, *SIAM J.
Discrete Math.* **20**(4) (2006), 1042–1045, Theorem 1.1) proved the square (`r × r`) multi-paving
theorem: given `r` pairwise disjoint bases `B_0, …, B_{r-1}` of `r` (not necessarily identical)
rank-`r` paving matroids `M_0, …, M_{r-1}` on a common ground set, their union partitions into `r`
transversals `T_0, …, T_{r-1}` with `T_j` a base of `M_j`. In that square case `m = r`, circulant
window indexing reduces to transversal indexing by re-indexing each row's permutation, and arbitrary
ground sets reduce to finite ground sets by restricting to `⋃ i, B_i`.

When `m = n + 1 > r`, a circulant `r`-band decomposition instead asks for `m` `r`-element
transversals whose row supports are the prescribed length-`r` cyclic intervals
`{j, j - 1, …, j - (r - 1)} mod m` of `r` cyclically consecutive distinct rows rather than all `m`
rows (while for `1 ≤ m < r`, each length-`r` cyclic window `{j, j - 1, …, j - (r - 1)} mod m` wraps
around modulo `m` and draws multiple distinct elements from repeated rows so that its `r`-element
image remains an injective base of `M_j`). Row re-indexing cannot deduce `m > r` circulant `r`-band
decompositions from the square `r × r` theorem, and all-length `r_s × (n + 1)` circulant `r_s`-band
decompositions are the exact building blocks required to glue a rank-`r_s` paving minor quotient
inside an `(n + 1) × (n + 1)` common-flag Rota array whenever `r_s < n + 1`.

This module establishes the **all-length circulant rectangular Rota decomposition theorem for
pairwise disjoint bases of paving matroid families** (`multi_paving_circulant_band_rota`) together
with its single-matroid all-rank specialization (`paving_disjoint_circulant_band_rota`) used by
`CommonFlagPavingGluing.lean`:

1. **Textbook Paving Matroids & Minor Contraction Closure** (`IsPaving`,
   `isPaving_iff_indep_of_isBase`, `IsPaving.contract_singleton_restrict`): a matroid `M` is paving
   iff every circuit has `ℕ∞`-cardinality at least that of every base (`B.encard ≤ C.encard`),
   characterized on rank-`r` matroids by independence of all subsets of `M.E` of size `< r`.
2. **Orbit-Decomposed Cyclic Paving Daisy-Chain Theorem** (`paving_update_isBase_or`,
   `paving_cyclic_daisy_chain`): for any `r ≥ 3`, cyclic length `m = n + 1 ≥ 1`, shift `d : ℕ`, and
   pairwise disjoint `r`-element bases `A i` of rank-`r` paving matroids `M i`, decomposing
   `Fin (n + 1)` into cyclic shift orbits and double-counting bad transitions (`r * (r - 1) > r`)
   yields `k : Fin (n + 1) → Fin r` such that replacing `A j (k j)` by
   `A (cycSub j d) (k (cycSub j d))` gives a base of `M j` for every `j`.
3. **Rank-3 Multi-Paving Circulant Band Theorem via 1-Row Twist** (`universal_one_row_twist`,
   `multi_paving_rank3_circulant`): combines `d = 2` daisy-chaining, a 2-SAT transition walk across
   rows `2, …, n`, and a direct 1-row twist on row `0` across all cyclic lengths `m = n + 1 ≥ 1` and
   `m` paving matroids `M_0, …, M_{m-1}`.
4. **All-Rank Inductive Contraction & Single-Matroid All-Rank Specialization**
   (`multi_paving_circulant_band_rota`, `paving_disjoint_circulant_band_rota`): in the inductive
   step from rank `r + 1` to rank `r`, applies `paving_cyclic_daisy_chain` at shift `d = r` and
   contracts each window's `d = r` daisy-chain element to reduce to rank `r`, yielding prescribed
   circulant `r`-band decompositions across all `r ≥ 3` and all `m = n + 1 ≥ 1`.
-/

set_option autoImplicit false

namespace TruthMines.RotasBasisConjecture

open Matroid

/-! ## Section 1: Paving Matroids and Minor Contraction-Restriction Closure -/

/-- A matroid `M : Matroid α` is a **paving matroid** (Welsh 1976; Oxley 1992; Geelen–Humphries
2006) if every circuit of `M` has cardinality at least the rank of `M`, expressed without
finiteness assumptions as `B.encard ≤ C.encard` for every circuit `C` and every base `B` of `M`. -/
def IsPaving {α : Type*} (M : Matroid α) : Prop :=
  ∀ ⦃C : Set α⦄, M.IsCircuit C → ∀ ⦃B : Set α⦄, M.IsBase B → B.encard ≤ C.encard

/-- On any matroid possessing a finite `r`-element base `B₀`, `IsPaving M` holds if and only if
every finite subset `I ⊆ M.E` of cardinality `< r` is independent in `M`. -/
theorem isPaving_iff_indep_of_isBase {α : Type*} {M : Matroid α} {B₀ : Set α} {r : ℕ}
    (hB₀ : M.IsBase B₀) (hfin : B₀.Finite) (hcard : B₀.ncard = r) :
    IsPaving M ↔ ∀ ⦃I : Set α⦄, I ⊆ M.E → I.Finite → I.ncard < r → M.Indep I := by
  have hB₀_enc : B₀.encard = (r : ℕ∞) := by rw [← hfin.cast_ncard_eq, hcard]
  constructor
  · intro hP I hIE hIfin hIlt
    by_contra hnotI
    have hDep : M.Dep I := Matroid.dep_iff.mpr ⟨hnotI, hIE⟩
    obtain ⟨C, hCI, hC⟩ := hDep.exists_isCircuit_subset
    have hle : B₀.encard ≤ I.encard := (hP hC hB₀).trans (Set.encard_le_encard hCI)
    rw [hB₀_enc, ← hIfin.cast_ncard_eq] at hle
    exact (not_le_of_gt hIlt) (Nat.cast_le.mp hle)
  · intro hind C hC B hB
    rw [hB.encard_eq_encard_of_isBase hB₀, hB₀_enc]
    by_cases hCfin : C.Finite
    · rw [← hCfin.cast_ncard_eq]
      rw [Nat.cast_le]
      by_contra hlt
      have hI : M.Indep C := hind hC.dep.subset_ground hCfin (Nat.lt_of_not_ge hlt)
      exact (Matroid.dep_iff.mp hC.dep).1 hI
    · have hCinf : C.Infinite := hCfin
      rw [hCinf.encard_eq]
      exact le_top

/-- In a matroid possessing a finite `r`-element base `B₀`, any independent set `I` of finite
cardinality `≥ r` is a base of `M`. -/
lemma isBase_of_indep_of_ncard_ge {α : Type*} {M : Matroid α} {B₀ I : Set α} {r : ℕ}
    (hB₀ : M.IsBase B₀) (hfin₀ : B₀.Finite) (hcard₀ : B₀.ncard = r)
    (hI : M.Indep I) (hcardI : r ≤ I.ncard) : M.IsBase I := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  have hBfin : B.Finite := hB₀.finite_of_finite hfin₀ hB
  have hBcard : B.ncard = r := by rw [hB.ncard_eq_ncard_of_isBase hB₀, hcard₀]
  have heq : I = B := Set.eq_of_subset_of_ncard_le hIB (by omega) hBfin
  rwa [heq]

/-- Contracting a single non-loop element `e` from a rank-`r` paving matroid `M` (`r ≥ 2`) and
restricting to a subset `E' ⊆ M.E \ {e}` containing an `(r - 1)`-element set `B'` with
`M.IsBase (insert e B')` produces a rank-`(r - 1)` paving matroid `M' = (M ／ {e}) ↾ E'` whose
bases `W` are characterized by `M.IsBase (insert e W)`. -/
theorem IsPaving.contract_singleton_restrict {α : Type*} {M : Matroid α} {B₀ B' E' : Set α}
    {e : α} {r : ℕ} (hP : IsPaving M) (hB₀ : M.IsBase B₀) (hfin₀ : B₀.Finite)
    (hcard₀ : B₀.ncard = r) (hE'_sub : E' ⊆ M.E) (he_notMem : e ∉ E')
    (hB'_sub : B' ⊆ E') (hB'_fin : B'.Finite) (hB'_card : B'.ncard = r - 1)
    (hBase_ins : M.IsBase (insert e B')) :
    let M' := (M ／ ({e} : Set α)) ↾ E'
    IsPaving M' ∧ M'.IsBase B' ∧ ∀ ⦃W : Set α⦄, W ⊆ E' → (M'.IsBase W ↔ M.IsBase (insert e W)) := by
  intro M'
  have he_mem : e ∈ M.E := hBase_ins.subset_ground (Set.mem_insert e B')
  have he_ind : M.Indep ({e} : Set α) :=
    hBase_ins.indep.subset (Set.singleton_subset_iff.mpr (Set.mem_insert e B'))
  have he_rest_base : (M ↾ ({e} : Set α)).IsBase ({e} : Set α) := by
    refine (he_ind.indep_restrict_of_subset Set.Subset.rfl).isBase_of_maximal (fun K hK heK => ?_)
    exact Set.Subset.antisymm heK hK.subset_ground
  have h_quot_iff : ∀ ⦃W : Set α⦄, W ⊆ E' →
      ((M ／ ({e} : Set α)).IsBase W ↔ M.IsBase (insert e W)) := by
    intro W hWE'
    rw [minor_quotient_isBase_iff he_rest_base]
    have hdj : Disjoint ({e} : Set α) W :=
      Set.disjoint_singleton_left.mpr (fun heW => he_notMem (hWE' heW))
    have hunion : W ∪ ({e} : Set α) = insert e W := Set.union_singleton
    rw [hunion]
    exact ⟨fun h => h.1, fun h => ⟨h, hdj⟩⟩
  have hB'_quot : (M ／ ({e} : Set α)).IsBase B' := (h_quot_iff hB'_sub).mpr hBase_ins
  have h_rest_iff : ∀ ⦃W : Set α⦄, W ⊆ E' →
      (M'.IsBase W ↔ (M ／ ({e} : Set α)).IsBase W) := by
    intro W hWE'
    constructor
    · intro hW
      exact isBase_of_restrict_isBase_of_isBase_subset hB'_quot hB'_sub hW
    · intro hW
      refine (hW.indep.indep_restrict_of_subset hWE').isBase_of_maximal (fun K hK hWK => ?_)
      exact hW.eq_of_subset_indep (Matroid.restrict_indep_iff.mp hK).1 hWK
  have hB'_M' : M'.IsBase B' := (h_rest_iff hB'_sub).mpr hB'_quot
  have hP' : IsPaving M' := by
    rw [isPaving_iff_indep_of_isBase hB'_M' hB'_fin hB'_card]
    intro I hIE' hIfin hIlt
    have hIE'_set : I ⊆ E' := by simpa [M'] using hIE'
    have he_notI : e ∉ I := fun heI => he_notMem (hIE'_set heI)
    have hins_sub : insert e I ⊆ M.E := Set.insert_subset he_mem (hIE'_set.trans hE'_sub)
    have hins_fin : (insert e I).Finite := hIfin.insert e
    have hins_card : (insert e I).ncard < r := by
      rw [Set.ncard_insert_of_notMem he_notI hIfin]
      omega
    have hins_ind : M.Indep (insert e I) :=
      (isPaving_iff_indep_of_isBase hB₀ hfin₀ hcard₀).mp hP hins_sub hins_fin hins_card
    have hdj : Disjoint I ({e} : Set α) := Set.disjoint_singleton_right.mpr he_notI
    have hI_quot : (M ／ ({e} : Set α)).Indep I :=
      he_ind.contract_indep_iff.mpr ⟨hdj, by rwa [Set.union_singleton]⟩
    exact hI_quot.indep_restrict_of_subset hIE'_set
  exact ⟨hP', hB'_M', fun W hWE' => (h_rest_iff hWE').trans (h_quot_iff hWE')⟩

/-! ## Section 2: Single-Step Replacement Uniqueness and Orbit-Decomposed Cyclic Daisy-Chain -/

lemma update_injective_of_notMem {α : Type*} {r : ℕ} [DecidableEq (Fin r)]
    {f : Fin r → α} (hf : Function.Injective f) {y : α} (hy : y ∉ Set.range f) (k : Fin r) :
    Function.Injective (Function.update f k y) := by
  intro a b hab
  by_cases hak : a = k <;> by_cases hbk : b = k
  · rw [hak, hbk]
  · subst hak
    rw [Function.update_self, Function.update_of_ne hbk] at hab
    exact (hy ⟨b, hab.symm⟩).elim
  · subst hbk
    rw [Function.update_of_ne hak, Function.update_self] at hab
    exact (hy ⟨a, hab⟩).elim
  · rw [Function.update_of_ne hak, Function.update_of_ne hbk] at hab
    exact hf hab

/-- **Single-Step Paving Bad-Element Uniqueness**:
In any paving matroid `M` with injective `r`-element base `f : Fin r → α` and external ground
element `y ∈ M.E \ Set.range f`, for any two distinct positions `k₁ ≠ k₂ : Fin r`, replacing either
`f k₁` or `f k₂` by `y` produces a base of `M` (at most one index of `f` fails to exchange with
`y`). -/
theorem paving_update_isBase_or {α : Type*} {M : Matroid α} {r : ℕ} [DecidableEq (Fin r)]
    (hP : IsPaving M) {f : Fin r → α} (hf : Function.Injective f) (hBf : M.IsBase (Set.range f))
    {y : α} (hyE : y ∈ M.E) (hy_not : y ∉ Set.range f) {k₁ k₂ : Fin r} (hne : k₁ ≠ k₂) :
    M.IsBase (Set.range (Function.update f k₁ y)) ∨
    M.IsBase (Set.range (Function.update f k₂ y)) := by
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 k₁)
  have hfin_f : (Set.range f).Finite := Set.finite_range f
  have hcard_f : (Set.range f).ncard = r := by
    rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin]
  let g₁ := Function.update f k₁ y
  let g₂ := Function.update f k₂ y
  have hg₁_inj : Function.Injective g₁ := update_injective_of_notMem hf hy_not k₁
  have hg₂_inj : Function.Injective g₂ := update_injective_of_notMem hf hy_not k₂
  have hg₁_fin : (Set.range g₁).Finite := Set.finite_range g₁
  have hg₁_card : (Set.range g₁).ncard = r := by
    rw [Set.ncard_range_of_injective hg₁_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hg₂_card : (Set.range g₂).ncard = r := by
    rw [Set.ncard_range_of_injective hg₂_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hfk₂_mem : f k₂ ∈ Set.range g₁ := ⟨k₂, by dsimp [g₁]; rw [Function.update_of_ne hne.symm]⟩
  let I : Set α := Set.range g₁ \ {f k₂}
  have hI_fin : I.Finite := hg₁_fin.sdiff
  have hI_card : I.ncard = r - 1 := by
    have hnot : f k₂ ∉ I := fun h => h.2 rfl
    have hc : (insert (f k₂) I).ncard = I.ncard + 1 := Set.ncard_insert_of_notMem hnot hI_fin
    have hEq : insert (f k₂) I = Set.range g₁ := Set.insert_sdiff_self_of_mem hfk₂_mem
    rw [hEq, hg₁_card] at hc
    omega
  have hg₁_sub : Set.range g₁ ⊆ M.E := by
    rintro _ ⟨t, rfl⟩
    dsimp [g₁]
    by_cases htk : t = k₁
    · subst htk; rw [Function.update_self]; exact hyE
    · rw [Function.update_of_ne htk]; exact hBf.subset_ground ⟨t, rfl⟩
  have hI_ind : M.Indep I :=
    (isPaving_iff_indep_of_isBase hBf hfin_f hcard_f).mp hP
      (Set.sdiff_subset.trans hg₁_sub) hI_fin (by omega)
  have hI_notBase : ¬M.IsBase I := by
    intro hBI
    have hc := hBI.ncard_eq_ncard_of_isBase hBf
    omega
  obtain ⟨e, ⟨⟨t, rfl⟩, he_notI⟩, he_ind⟩ :=
    hI_ind.exists_insert_of_not_isBase hI_notBase hBf
  have ht_cases : t = k₁ ∨ t = k₂ := by
    by_cases ht1 : t = k₁
    · exact Or.inl ht1
    · by_cases ht2 : t = k₂
      · exact Or.inr ht2
      · exfalso
        apply he_notI
        refine ⟨⟨t, ?_⟩, ?_⟩
        · dsimp [g₁]; rw [Function.update_of_ne ht1]
        · simp only [Set.mem_singleton_iff]; exact fun h => ht2 (hf h)
  rcases ht_cases with htk | htk
  · subst t
    right
    have hEq : insert (f k₁) I = Set.range g₂ := by
      ext z
      simp only [I, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨⟨s, rfl⟩, hzne⟩)
        · exact ⟨k₁, by dsimp [g₂]; rw [Function.update_of_ne hne]⟩
        · dsimp [g₁] at hzne ⊢
          by_cases hs1 : s = k₁
          · subst hs1; rw [Function.update_self]
            exact ⟨k₂, by dsimp [g₂]; rw [Function.update_self]⟩
          · rw [Function.update_of_ne hs1] at hzne ⊢
            have hs2 : s ≠ k₂ := fun h => hzne (congrArg f h)
            exact ⟨s, by dsimp [g₂]; rw [Function.update_of_ne hs2]⟩
      · rintro ⟨s, rfl⟩
        dsimp [g₂]
        by_cases hs2 : s = k₂
        · rw [hs2, Function.update_self]
          right
          refine ⟨⟨k₁, by dsimp [g₁]; rw [Function.update_self]⟩, ?_⟩
          exact fun h => hy_not ⟨k₂, h.symm⟩
        · rw [Function.update_of_ne hs2]
          by_cases hs1 : s = k₁
          · rw [hs1]; left; rfl
          · right
            refine ⟨⟨s, by dsimp [g₁]; rw [Function.update_of_ne hs1]⟩, ?_⟩
            exact fun h => hs2 (hf h)
    rw [hEq] at he_ind
    exact isBase_of_indep_of_ncard_ge hBf hfin_f hcard_f he_ind (by rw [hg₂_card])
  · subst t
    left
    have hEq : insert (f k₂) I = Set.range g₁ := Set.insert_sdiff_self_of_mem hfk₂_mem
    rw [hEq] at he_ind
    exact isBase_of_indep_of_ncard_ge hBf hfin_f hcard_f he_ind (by rw [hg₁_card])

private lemma exists_good_succ {r : ℕ} (hr : 2 ≤ r) {Good : Fin r → Fin r → Prop}
    (hU : ∀ a b₁ b₂ : Fin r, b₁ ≠ b₂ → Good a b₁ ∨ Good a b₂) (a : Fin r) :
    ∃ b : Fin r, Good a b := by
  let b₀ : Fin r := ⟨0, by omega⟩
  let b₁ : Fin r := ⟨1, by omega⟩
  have hne : b₀ ≠ b₁ := fun h => by have := congrArg Fin.val h; dsimp [b₀, b₁] at this; omega
  rcases hU a b₀ b₁ hne with h0 | h1
  · exact ⟨b₀, h0⟩
  · exact ⟨b₁, h1⟩

private lemma exists_col_few_bad_and_close {r : ℕ} (hr : 3 ≤ r)
    {GoodLast : Fin r → Fin r → Prop}
    (hUL : ∀ a b₁ b₂ : Fin r, b₁ ≠ b₂ → GoodLast a b₁ ∨ GoodLast a b₂) :
    ∃ b₀ : Fin r, ∀ (GoodPrev : Fin r → Prop),
      (∀ c₁ c₂ : Fin r, c₁ ≠ c₂ → GoodPrev c₁ ∨ GoodPrev c₂) →
      ∃ c : Fin r, GoodPrev c ∧ GoodLast c b₀ := by
  classical
  let badRow : Fin r → Finset (Fin r) := fun a => Finset.univ.filter (fun b => ¬GoodLast a b)
  let badCol : Fin r → Finset (Fin r) := fun b => Finset.univ.filter (fun a => ¬GoodLast a b)
  have hRow_le : ∀ a : Fin r, (badRow a).card ≤ 1 := by
    intro a
    rw [Finset.card_le_one]
    intro b₁ hb₁ b₂ hb₂
    simp only [badRow, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
    by_contra hne
    rcases hUL a b₁ b₂ hne with h1 | h2
    · exact hb₁ h1
    · exact hb₂ h2
  have hSum_eq : (∑ a : Fin r, (badRow a).card) = ∑ b : Fin r, (badCol b).card := by
    simp only [badRow, badCol, Finset.card_filter]
    exact Finset.sum_comm
  have hSum_le : (∑ b : Fin r, (badCol b).card) ≤ r := by
    rw [← hSum_eq]
    calc ∑ a : Fin r, (badRow a).card
        ≤ ∑ _a : Fin r, 1 := Finset.sum_le_sum (fun a _ => hRow_le a)
      _ = r := by simp
  have hex_b₀ : ∃ b₀ : Fin r, (badCol b₀).card < r - 1 := by
    by_contra hall
    have hall' : ∀ b : Fin r, r - 1 ≤ (badCol b).card :=
      fun b => Nat.le_of_not_lt (fun h => hall ⟨b, h⟩)
    have hge : r * (r - 1) ≤ ∑ b : Fin r, (badCol b).card := by
      calc r * (r - 1)
          = ∑ _b : Fin r, (r - 1) := by simp
        _ ≤ ∑ b : Fin r, (badCol b).card := Finset.sum_le_sum (fun b _ => hall' b)
    have h2 : 2 ≤ r - 1 := by omega
    have hmul : r * 2 ≤ r * (r - 1) := Nat.mul_le_mul_left r h2
    omega
  obtain ⟨b₀, hb₀⟩ := hex_b₀
  refine ⟨b₀, fun GoodPrev hUP => ?_⟩
  let badPrev : Finset (Fin r) := Finset.univ.filter (fun c => ¬GoodPrev c)
  have hPrev_le : badPrev.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro c₁ hc₁ c₂ hc₂
    simp only [badPrev, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    by_contra hne
    rcases hUP c₁ c₂ hne with h1 | h2
    · exact hc₁ h1
    · exact hc₂ h2
  have hUnion_lt : (badPrev ∪ badCol b₀).card < (Finset.univ : Finset (Fin r)).card := by
    have hle := Finset.card_union_le badPrev (badCol b₀)
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hnot_sub : ¬((Finset.univ : Finset (Fin r)) ⊆ badPrev ∪ badCol b₀) :=
    fun hsub => (not_le_of_gt hUnion_lt) (Finset.card_le_card hsub)
  obtain ⟨c, _, hc_not⟩ := Finset.not_subset.mp hnot_sub
  simp only [Finset.mem_union, badPrev, badCol, Finset.mem_filter, Finset.mem_univ, true_and,
    not_or, not_not] at hc_not
  exact ⟨c, hc_not.1, hc_not.2⟩

/-- Cyclic forward shift `i ↦ (i + d) mod (n + 1)` on `Fin (n + 1)`, inverse to `j ↦ cycSub j d`. -/
def cycShift {n : ℕ} (d : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun i := ⟨(i.1 + d) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  invFun j := cycSub j d
  left_inv i := by
    apply fin_eq_of_add_mod_eq (m := d)
    rw [cycSub_add_mod]
  right_inv j := by
    ext
    exact cycSub_add_mod j d

private lemma exists_pos_iterate_eq {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    ∃ p : ℕ, 0 < p ∧ (σ^[p]) i = i := by
  let f : Fin (m + 1) → Fin m := fun t => (σ^[t.1]) i
  have hlt : Fintype.card (Fin m) < Fintype.card (Fin (m + 1)) := by simp
  obtain ⟨t₁, t₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hne_val : t₁.1 ≠ t₂.1 := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne_val with h12 | h21
  · refine ⟨t₂.1 - t₁.1, by omega, ?_⟩
    apply σ.injective.iterate t₁.1
    rw [← Function.iterate_add_apply, show t₁.1 + (t₂.1 - t₁.1) = t₂.1 by omega]
    exact heq.symm
  · refine ⟨t₁.1 - t₂.1, by omega, ?_⟩
    apply σ.injective.iterate t₂.1
    rw [← Function.iterate_add_apply, show t₂.1 + (t₁.1 - t₂.1) = t₁.1 by omega]
    exact heq

private noncomputable def permPeriod {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) : ℕ :=
  by classical exact Nat.find (exists_pos_iterate_eq σ i)

private lemma permPeriod_pos {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    0 < permPeriod σ i := by
  classical exact (Nat.find_spec (exists_pos_iterate_eq σ i)).1

private lemma iterate_permPeriod {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    (σ^[permPeriod σ i]) i = i := by
  classical exact (Nat.find_spec (exists_pos_iterate_eq σ i)).2

private lemma iterate_mul_permPeriod {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    ∀ q : ℕ, (σ^[permPeriod σ i * q]) i = i
  | 0 => rfl
  | q + 1 => by
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, iterate_mul_permPeriod σ i q,
      iterate_permPeriod]

private lemma iterate_mod_permPeriod {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) (t : ℕ) :
    (σ^[t]) i = (σ^[t % permPeriod σ i]) i := by
  conv_lhs => rw [← Nat.div_add_mod t (permPeriod σ i), add_comm, Function.iterate_add_apply,
    iterate_mul_permPeriod]

private lemma iterate_inj_lt_permPeriod {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m)
    {a b : ℕ} (ha : a < permPeriod σ i) (hb : b < permPeriod σ i)
    (heq : (σ^[a]) i = (σ^[b]) i) : a = b := by
  classical
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hab | hba
  · have hfix : (σ^[b - a]) i = i := by
      apply σ.injective.iterate a
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]
      exact heq.symm
    exact Nat.find_min (exists_pos_iterate_eq σ i) (show b - a < permPeriod σ i by omega)
      ⟨by omega, hfix⟩
  · have hfix : (σ^[a - b]) i = i := by
      apply σ.injective.iterate b
      rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]
      exact heq
    exact Nat.find_min (exists_pos_iterate_eq σ i) (show a - b < permPeriod σ i by omega)
      ⟨by omega, hfix⟩

private def SameOrbit {m : ℕ} (σ : Equiv.Perm (Fin m)) (i j : Fin m) : Prop :=
  ∃ t : ℕ, (σ^[t]) i = j

private lemma sameOrbit_refl {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) : SameOrbit σ i i :=
  ⟨0, rfl⟩

private lemma sameOrbit_trans {m : ℕ} {σ : Equiv.Perm (Fin m)} {i j l : Fin m}
    (h1 : SameOrbit σ i j) (h2 : SameOrbit σ j l) : SameOrbit σ i l := by
  rcases h1 with ⟨t₁, rfl⟩
  rcases h2 with ⟨t₂, rfl⟩
  exact ⟨t₂ + t₁, by rw [Function.iterate_add_apply]⟩

private lemma sameOrbit_symm {m : ℕ} {σ : Equiv.Perm (Fin m)} {i j : Fin m}
    (h : SameOrbit σ i j) : SameOrbit σ j i := by
  rcases h with ⟨t, rfl⟩
  let L := permPeriod σ i
  have hL : 0 < L := permPeriod_pos σ i
  have hmod : t % L < L := Nat.mod_lt t hL
  refine ⟨L - t % L, ?_⟩
  rw [iterate_mod_permPeriod σ i t, ← Function.iterate_add_apply]
  have hsum : L - t % L + t % L = L := by omega
  rw [hsum]
  exact iterate_permPeriod σ i

private noncomputable def orbitRep {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    Fin (n + 1) := by
  classical
  exact (Finset.univ.filter (fun x => SameOrbit σ i x)).min'
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, sameOrbit_refl σ i⟩⟩

private lemma orbitRep_eq_of_sameOrbit {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    {i j : Fin (n + 1)} (hij : SameOrbit σ i j) : orbitRep σ i = orbitRep σ j := by
  classical
  have hset : Finset.univ.filter (fun x => SameOrbit σ i x) =
      Finset.univ.filter (fun x => SameOrbit σ j x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => sameOrbit_trans (sameOrbit_symm hij) h, fun h => sameOrbit_trans hij h⟩
  dsimp [orbitRep]
  congr 1

private lemma sameOrbit_orbitRep {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    SameOrbit σ (orbitRep σ i) i := by
  classical
  have hmem := Finset.min'_mem (Finset.univ.filter (fun x => SameOrbit σ i x))
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, sameOrbit_refl σ i⟩⟩
  exact sameOrbit_symm (Finset.mem_filter.mp hmem).2

private lemma exists_lt_permPeriod_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    ∃ t : Fin (permPeriod σ (orbitRep σ j)), (σ^[t.1]) (orbitRep σ j) = j := by
  obtain ⟨t, ht⟩ := sameOrbit_orbitRep σ j
  let i₀ := orbitRep σ j
  have hL : 0 < permPeriod σ i₀ := permPeriod_pos σ i₀
  refine ⟨⟨t % permPeriod σ i₀, Nat.mod_lt t hL⟩, ?_⟩
  rw [← iterate_mod_permPeriod σ i₀ t, ht]

private noncomputable def orbitIdx {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    Fin (permPeriod σ (orbitRep σ j)) :=
  Classical.choose (exists_lt_permPeriod_eq σ j)

private lemma orbitIdx_spec {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    (σ^[(orbitIdx σ j).1]) (orbitRep σ j) = j :=
  Classical.choose_spec (exists_lt_permPeriod_eq σ j)

private def prevFin {L : ℕ} (hL : 0 < L) (t : Fin L) : Fin L :=
  if t.1 = 0 then ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  else ⟨t.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.1 1) t.2⟩

private lemma prevFin_of_zero {L : ℕ} (hL : 0 < L) {t : Fin L} (ht0 : t.1 = 0) :
    prevFin hL t = ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ := by
  simp [prevFin, ht0]

private lemma prevFin_of_ne_zero {L : ℕ} (hL : 0 < L) {t : Fin L} (ht0 : t.1 ≠ 0) :
    prevFin hL t = ⟨t.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.1 1) t.2⟩ := by
  simp [prevFin, ht0]

/-- **Orbit-Decomposed Cyclic Paving Daisy-Chain Theorem**:
For any rank `r ≥ 3`, cyclic length `m = n + 1`, cyclic shift `d : ℕ`, pairwise disjoint
`r`-element bases `A : Fin (n + 1) → Fin r → α` of rank-`r` paving matroids
`M : Fin (n + 1) → Matroid α` (each containing all rows `Set.range (A l)` in its ground set), there
exist indices `k : Fin (n + 1) → Fin r` such that for every `j : Fin (n + 1)`, replacing
`A j (k j)` by `A (cycSub j d) (k (cycSub j d))` yields a base of `M j`. -/
theorem paving_cyclic_daisy_chain {α : Type*} {r n : ℕ} [DecidableEq (Fin r)]
    (hr : 3 ≤ r) (d : ℕ) (A : Fin (n + 1) → Fin r → α) (M : Fin (n + 1) → Matroid α)
    (hA : ∀ i : Fin (n + 1), Function.Injective (A i) ∧ (M i).IsBase (Set.range (A i)))
    (hP : ∀ i : Fin (n + 1), IsPaving (M i))
    (hGround : ∀ i l : Fin (n + 1), Set.range (A l) ⊆ (M i).E)
    (hDisj : Pairwise fun i₁ i₂ => Disjoint (Set.range (A i₁)) (Set.range (A i₂))) :
    ∃ k : Fin (n + 1) → Fin r,
      ∀ j : Fin (n + 1),
        (M j).IsBase (Set.range (Function.update (A j) (k j)
          (A (cycSub j d) (k (cycSub j d))))) := by
  classical
  let σ : Equiv.Perm (Fin (n + 1)) := cycShift d
  let Good : Fin (n + 1) → Fin (n + 1) → Fin r → Fin r → Prop := fun u v a b =>
    (M v).IsBase (Set.range (Function.update (A v) b (A u a)))
  have hGood_or : ∀ {u v : Fin (n + 1)}, u ≠ v → ∀ (a b₁ b₂ : Fin r), b₁ ≠ b₂ →
      Good u v a b₁ ∨ Good u v a b₂ := by
    intro u v huv a b₁ b₂ hbne
    have hyE : A u a ∈ (M v).E := hGround v u ⟨a, rfl⟩
    have hy_not : A u a ∉ Set.range (A v) :=
      Set.disjoint_left.mp (hDisj huv) ⟨a, rfl⟩
    exact paving_update_isBase_or (hP v) (hA v).1 (hA v).2 hyE hy_not hbne
  have hSingleOrbit : ∀ i₀ : Fin (n + 1),
      ∃ korb : Fin (permPeriod σ i₀) → Fin r,
        ∀ t : Fin (permPeriod σ i₀),
          let tprev := prevFin (permPeriod_pos σ i₀) t
          Good ((σ^[tprev.1]) i₀) ((σ^[t.1]) i₀) (korb tprev) (korb t) := by
    intro i₀
    let L := permPeriod σ i₀
    have hL_pos : 0 < L := permPeriod_pos σ i₀
    by_cases hL1 : L = 1
    · refine ⟨fun _ => ⟨0, by omega⟩, fun t => ?_⟩
      intro tprev
      have ht0 : t.1 = 0 := by omega
      have htp0 : tprev.1 = 0 := by omega
      dsimp only [Good]
      rw [ht0, htp0]
      change (M i₀).IsBase (Set.range (Function.update (A i₀) ⟨0, by omega⟩ (A i₀ ⟨0, by omega⟩)))
      rw [Function.update_eq_self]
      exact (hA i₀).2
    · have hL2 : 2 ≤ L := by omega
      let orb : Fin L → Fin (n + 1) := fun t => (σ^[t.1]) i₀
      have horb_inj : Function.Injective orb := fun t₁ t₂ h =>
        Fin.ext (iterate_inj_lt_permPeriod σ i₀ t₁.2 t₂.2 h)
      let tLast : Fin L := ⟨L - 1, Nat.sub_lt hL_pos Nat.one_pos⟩
      let tZero : Fin L := ⟨0, hL_pos⟩
      have hLast_ne_Zero : orb tLast ≠ orb tZero :=
        fun h => absurd (congrArg Fin.val (horb_inj h)) (by dsimp [tLast, tZero]; omega)
      obtain ⟨b₀, hb₀_close⟩ :=
        exists_col_few_bad_and_close hr (hGood_or hLast_ne_Zero)
      have hChain : ∀ m : ℕ, (hm : m ≤ L - 2) →
          ∃ seq : Fin (m + 1) → Fin r, seq 0 = b₀ ∧
            ∀ s : Fin m, Good (orb ⟨s.1, by omega⟩) (orb ⟨s.1 + 1, by omega⟩)
              (seq s.castSucc) (seq s.succ) := by
        intro m
        induction m with
        | zero =>
          intro _
          exact ⟨fun _ => b₀, rfl, fun s => Fin.elim0 s⟩
        | succ m ih =>
          intro hm
          obtain ⟨seq₀, hseq₀_0, hseq₀_step⟩ := ih (by omega)
          have hne_step : orb ⟨m, by omega⟩ ≠ orb ⟨m + 1, by omega⟩ :=
            fun h => absurd (congrArg Fin.val (horb_inj h)) (by dsimp; omega)
          obtain ⟨b_next, hb_next⟩ :=
            exists_good_succ (by omega) (hGood_or hne_step) (seq₀ (Fin.last m))
          refine ⟨Fin.snoc seq₀ b_next, ?_, fun s => ?_⟩
          · have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
            rw [h0, Fin.snoc_castSucc, hseq₀_0]
          · by_cases hs : s.1 < m
            · let s' : Fin m := ⟨s.1, hs⟩
              have hsc : s.castSucc = s'.castSucc.castSucc := Fin.ext rfl
              have hss : s.succ = s'.succ.castSucc := Fin.ext rfl
              rw [hsc, hss, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hseq₀_step s'
            · have hs_eq : s.1 = m := by omega
              have hsc : s.castSucc = (Fin.last m).castSucc := Fin.ext hs_eq
              have hss : s.succ = Fin.last (m + 1) := Fin.ext (by dsimp [Fin.last]; omega)
              rw [hsc, hss, Fin.snoc_castSucc, Fin.snoc_last]
              simpa [hs_eq] using hb_next
      obtain ⟨seq, hseq0, hseq_step⟩ := hChain (L - 2) (le_refl _)
      let tPenult : Fin L := ⟨L - 2, by omega⟩
      have hPenult_ne_Last : orb tPenult ≠ orb tLast :=
        fun h => absurd (congrArg Fin.val (horb_inj h)) (by dsimp [tPenult, tLast]; omega)
      let a_penult : Fin r := seq (Fin.last (L - 2))
      obtain ⟨c_last, hc_prev, hc_close⟩ :=
        hb₀_close (Good (orb tPenult) (orb tLast) a_penult)
          (hGood_or hPenult_ne_Last a_penult)
      let korb : Fin L → Fin r := fun t =>
        if t.1 < L - 1 then seq ⟨min t.1 (L - 2), by omega⟩ else c_last
      have hkorb_lt : ∀ {u : Fin L} (hu : u.1 < L - 1), korb u = seq ⟨u.1, by omega⟩ := by
        intro u hu
        simp only [korb, hu, ↓reduceIte]
        congr 1; ext; dsimp; omega
      have hkorb_last : korb tLast = c_last := by
        simp [korb, tLast]
      refine ⟨korb, fun t => ?_⟩
      dsimp only
      by_cases ht0 : t.1 = 0
      · have ht_eq : t = tZero := Fin.ext ht0
        rw [prevFin_of_zero hL_pos ht0, ht_eq]
        have hk0 : korb tZero = b₀ := by
          rw [hkorb_lt (show tZero.1 < L - 1 by dsimp [tZero]; omega)]
          exact hseq0
        change Good (orb tLast) (orb tZero) (korb tLast) (korb tZero)
        rw [hkorb_last, hk0]
        exact hc_close
      · rw [prevFin_of_ne_zero hL_pos ht0]
        let tprv : Fin L := ⟨t.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le t.1 1) t.2⟩
        change Good (orb tprv) (orb t) (korb tprv) (korb t)
        by_cases ht_lt : t.1 < L - 1
        · have ht1 : 1 ≤ t.1 := Nat.pos_of_ne_zero ht0
          rw [hkorb_lt ht_lt, hkorb_lt (show tprv.1 < L - 1 by dsimp [tprv]; omega)]
          let s : Fin (L - 2) := ⟨t.1 - 1, by omega⟩
          have hs_val : s.1 = t.1 - 1 := rfl
          have hs_step := hseq_step s
          have h1 : (⟨s.1, by omega⟩ : Fin L) = tprv := Fin.ext rfl
          have h2 : (⟨s.1 + 1, by omega⟩ : Fin L) = t :=
            Fin.ext (by dsimp; rw [hs_val]; omega)
          have h3 : s.castSucc = (⟨tprv.1, by omega⟩ : Fin (L - 2 + 1)) := Fin.ext rfl
          have h4 : s.succ = (⟨t.1, by omega⟩ : Fin (L - 2 + 1)) :=
            Fin.ext (by dsimp; rw [hs_val]; omega)
          rwa [h1, h2, h3, h4] at hs_step
        · have ht_last : t.1 = L - 1 := by omega
          have ht_eq : t = tLast := Fin.ext ht_last
          have hprv_eq : tprv = tPenult := Fin.ext (by dsimp [tprv, tPenult]; omega)
          rw [ht_eq, hprv_eq, hkorb_last]
          have hkP : korb tPenult = a_penult := by
            rw [hkorb_lt (show tPenult.1 < L - 1 by dsimp [tPenult]; omega)]
            rfl
          rw [hkP]
          exact hc_prev
  choose korb hkorb using hSingleOrbit
  have hkorb_cast : ∀ {i₁ i₂ : Fin (n + 1)} (heq : i₁ = i₂) (u : Fin (permPeriod σ i₁)),
      korb i₁ u = korb i₂ (Fin.cast (by rw [heq]) u) := by
    intro i₁ i₂ heq u; subst heq; rfl
  let k : Fin (n + 1) → Fin r := fun j => korb (orbitRep σ j) (orbitIdx σ j)
  refine ⟨k, fun j => ?_⟩
  let i₀ := orbitRep σ j
  have hL_pos : 0 < permPeriod σ i₀ := permPeriod_pos σ i₀
  have hsame_prev : SameOrbit σ j (σ.symm j) := sameOrbit_symm ⟨1, by simp⟩
  have hrep_prev : orbitRep σ (cycSub j d) = i₀ :=
    orbitRep_eq_of_sameOrbit σ (sameOrbit_symm hsame_prev)
  let t : Fin (permPeriod σ i₀) := orbitIdx σ j
  have ht_spec : (σ^[t.1]) i₀ = j := orbitIdx_spec σ j
  let tprev : Fin (permPeriod σ i₀) := prevFin hL_pos t
  have htprev_spec : (σ^[tprev.1]) i₀ = cycSub j d := by
    apply σ.injective
    have hrhs : σ (cycSub j d) = j := σ.apply_symm_apply j
    rw [hrhs, ← ht_spec, ← Function.iterate_succ_apply' σ tprev.1 i₀]
    by_cases ht0 : t.1 = 0
    · have htp : tprev.1 = permPeriod σ i₀ - 1 := by
        dsimp [tprev]; rw [prevFin_of_zero hL_pos ht0]
      rw [htp, ht0, show (permPeriod σ i₀ - 1).succ = permPeriod σ i₀ by omega]
      exact iterate_permPeriod σ i₀
    · have htp : tprev.1 = t.1 - 1 := by
        dsimp [tprev]; rw [prevFin_of_ne_zero hL_pos ht0]
      rw [htp, show (t.1 - 1).succ = t.1 by omega]
  have hidx_prev : Fin.cast (by rw [hrep_prev]) (orbitIdx σ (cycSub j d)) = tprev := by
    let u : Fin (permPeriod σ i₀) := Fin.cast (by rw [hrep_prev]) (orbitIdx σ (cycSub j d))
    have hu_spec : (σ^[u.1]) i₀ = cycSub j d := by
      have h0 := orbitIdx_spec σ (cycSub j d)
      have hu_val : u.1 = (orbitIdx σ (cycSub j d)).1 := rfl
      rw [hu_val, ← hrep_prev]
      exact h0
    exact Fin.ext (iterate_inj_lt_permPeriod σ i₀ u.2 tprev.2 (hu_spec.trans htprev_spec.symm))
  have hk_prev : k (cycSub j d) = korb i₀ tprev := by
    dsimp [k]
    rw [hkorb_cast hrep_prev (orbitIdx σ (cycSub j d)), hidx_prev]
  have hstep := hkorb i₀ t
  dsimp only [Good] at hstep
  change (M ((σ^[t.1]) i₀)).IsBase
    (Set.range (Function.update (A ((σ^[t.1]) i₀)) (korb i₀ t)
      (A ((σ^[tprev.1]) i₀) (korb i₀ tprev)))) at hstep
  rw [ht_spec, htprev_spec, ← hk_prev] at hstep
  exact hstep

/-! ## Section 3: Rank-3 Multi-Paving Circulant Band Theorem via 1-Row Twist -/

/-- Three elements forming a base of `M` (`M.IsBase {a, b, c}`). -/
def IsBase3 {α : Type*} (M : Matroid α) (a b c : α) : Prop :=
  M.IsBase ({a, b, c} : Set α)

private lemma isBase3_of_set_eq {α : Type*} {M : Matroid α} {a b c a' b' c' : α}
    (h : IsBase3 M a b c) (heq : ({a, b, c} : Set α) = {a', b', c'}) :
    IsBase3 M a' b' c' := by
  dsimp [IsBase3] at h ⊢
  rwa [← heq]

private lemma isBase3_perm {α : Type*} {M : Matroid α} {a b c : α} (h : IsBase3 M a b c) :
    IsBase3 M b a c ∧ IsBase3 M a c b ∧ IsBase3 M c b a ∧
    IsBase3 M b c a ∧ IsBase3 M c a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact isBase3_of_set_eq h (by ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

/-- **Four-Point Line Transitivity in Rank-3 Paving Matroids**:
In a rank-3 paving matroid `M`, if `a ≠ b` lie in `M.E` and neither `{a, b, c}` nor `{a, b, d}` is a
base of `M`, then `{a, c, d}` is not a base of `M`. -/
lemma paving3_collinear {α : Type*} {M : Matroid α} {B₀ : Set α}
    (hP : IsPaving M) (hB₀ : M.IsBase B₀) (hfin₀ : B₀.Finite) (hcard₀ : B₀.ncard = 3)
    {a b c d : α} (hab : a ≠ b) (haE : a ∈ M.E) (hbE : b ∈ M.E)
    (hnc : ¬IsBase3 M a b c) (hnd : ¬IsBase3 M a b d) :
    ¬IsBase3 M a c d := by
  intro hacd
  let I : Set α := {a, b}
  have hIfin : I.Finite := (Set.finite_singleton b).insert a
  have hnot_ab : a ∉ ({b} : Set α) := by simpa using hab
  have hIcard : I.ncard = 2 := by
    rw [Set.ncard_insert_of_notMem hnot_ab (Set.finite_singleton b), Set.ncard_singleton]
  have hIsub : I ⊆ M.E := by
    intro x hx
    simp only [I, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have hI_ind : M.Indep I :=
    (isPaving_iff_indep_of_isBase hB₀ hfin₀ hcard₀).mp hP hIsub hIfin (by omega)
  have hI_notB : ¬M.IsBase I := by
    intro hBI
    have hc := hBI.ncard_eq_ncard_of_isBase hB₀
    omega
  obtain ⟨e, ⟨heT, henotI⟩, he_ind⟩ := hI_ind.exists_insert_of_not_isBase hI_notB hacd
  have he_card : (insert e I).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem henotI hIfin, hIcard]
  have he_base : M.IsBase (insert e I) :=
    isBase_of_indep_of_ncard_ge hB₀ hfin₀ hcard₀ he_ind (by omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heT
  rcases heT with rfl | rfl | rfl
  · exact henotI (by simp [I])
  · exact hnc (isBase3_of_set_eq he_base (by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))
  · exact hnd (isBase3_of_set_eq he_base (by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto))

/-- **Pair Exchange in Rank-3 Paving Matroids**:
If `{u₀, u₁, w}` is a base of a rank-3 paving matroid `M` and `v ∈ M.E` satisfies `v ≠ w`, then at
least one of `{u₀, v, w}` or `{u₁, v, w}` is a base of `M`. -/
lemma paving3_exchange {α : Type*} {M : Matroid α} {B₀ : Set α}
    (hP : IsPaving M) (hB₀ : M.IsBase B₀) (hfin₀ : B₀.Finite) (hcard₀ : B₀.ncard = 3)
    {u₀ u₁ v w : α} (hBase : IsBase3 M u₀ u₁ w) (hvE : v ∈ M.E) (hvw : v ≠ w) :
    IsBase3 M u₀ v w ∨ IsBase3 M u₁ v w := by
  by_contra hnor
  have h1 : ¬IsBase3 M w v u₀ := fun h => hnor (Or.inl (isBase3_perm h).2.2.1)
  have h2 : ¬IsBase3 M w v u₁ := fun h => hnor (Or.inr (isBase3_perm h).2.2.1)
  have hwE : w ∈ M.E := hBase.subset_ground (by simp)
  have h3 : ¬IsBase3 M w u₀ u₁ :=
    paving3_collinear hP hB₀ hfin₀ hcard₀ hvw.symm hwE hvE h1 h2
  exact h3 (isBase3_perm hBase).2.2.2.2

private def swap2 : Fin 2 → Fin 2 := Equiv.swap 0 1

private lemma swap2_swap2 (b : Fin 2) : swap2 (swap2 b) = b := by
  fin_cases b <;> rfl

private lemma swap2_ne (b : Fin 2) : swap2 b ≠ b := by
  fin_cases b <;> decide

private lemma eq_swap2_of_ne {a b : Fin 2} (hne : a ≠ b) : b = swap2 a := by
  fin_cases a <;> fin_cases b
  · exact (hne rfl).elim
  · rfl
  · rfl
  · exact (hne rfl).elim

private lemma perm3_of_triple (i₀ i₁ i₂ : Fin 3) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i₀ ∧ σ 1 = i₁ ∧ σ 2 = i₂ := by
  revert i₀ i₁ i₂ h01 h02 h12
  decide

/-- **Universal 1-Row Twist Lemma for Rank-3 Multi-Paving Circulant Windows**:
Given three rank-3 paving matroids `M₀, M₁, M₂`, row `0` (`r₀ = ![p₀ 0, p₀ 1, z₀]`), row `1` pair
`p₁`, row `2` pair `q₂`, row `n` pair `q_n`, and daisy-chain elements `z_nm1, z_n` satisfying the
`d = 2` daisy-chain base conditions `{p₀ 0, p₀ 1, z_nm1} ∈ B(M₀)`, `{p₁ 0, p₁ 1, z_n} ∈ B(M₁)`, and
`{q₂ 0, q₂ 1, z₀} ∈ B(M₂)`, there exist a permutation `σ₀` of row `0`, a bit `b₁ : Fin 2` for row
`1` (fixing `z₁`), and a bit `β : Fin 2` simultaneously satisfying windows `0`, `1`, and `2`. -/
theorem universal_one_row_twist {α : Type*}
    {M₀ M₁ M₂ : Matroid α} {B₀ B₁ B₂ : Set α}
    (hP₀ : IsPaving M₀) (hB₀_wit : M₀.IsBase B₀) (hf₀ : B₀.Finite) (hc₀ : B₀.ncard = 3)
    (hP₁ : IsPaving M₁) (hB₁_wit : M₁.IsBase B₁) (hf₁ : B₁.Finite) (hc₁ : B₁.ncard = 3)
    (hP₂ : IsPaving M₂) (hB₂_wit : M₂.IsBase B₂) (hf₂ : B₂.Finite) (hc₂ : B₂.ncard = 3)
    (r₀ : Fin 3 → α) (p₁ q₂ q_n : Fin 2 → α) (z_nm1 z_n : α)
    (h_qn_E : ∀ β, q_n β ∈ M₀.E) (h_r0_E0 : ∀ t, r₀ t ∈ M₀.E)
    (h_r0_E1 : ∀ t, r₀ t ∈ M₁.E) (h_r0_E2 : ∀ t, r₀ t ∈ M₂.E)
    (h_p1_E2 : ∀ b, p₁ b ∈ M₂.E)
    (h_qn_ne_znm1 : ∀ β, q_n β ≠ z_nm1)
    (h_r0_ne_znm1 : ∀ t, r₀ t ≠ z_nm1)
    (h_r0_ne_zn : ∀ t, r₀ t ≠ z_n)
    (h_p1_ne_z0 : ∀ b, p₁ b ≠ r₀ 2)
    (h_q2_ne_p1 : ∀ β b, q₂ β ≠ p₁ b)
    (h_q2_ne_r0 : ∀ β t, q₂ β ≠ r₀ t)
    (h_z0_ne_p0 : ∀ c : Fin 2, r₀ 2 ≠ r₀ c.castSucc)
    (hDaisy₀ : IsBase3 M₀ (r₀ 0) (r₀ 1) z_nm1)
    (hDaisy₁ : IsBase3 M₁ (p₁ 0) (p₁ 1) z_n)
    (hDaisy₂ : IsBase3 M₂ (q₂ 0) (q₂ 1) (r₀ 2)) :
    ∃ (σ₀ : Equiv.Perm (Fin 3)) (b₁ β : Fin 2),
      IsBase3 M₀ (r₀ (σ₀ 0)) (q_n β) z_nm1 ∧
      IsBase3 M₁ (p₁ (swap2 b₁)) (r₀ (σ₀ 1)) z_n ∧
      IsBase3 M₂ (q₂ β) (p₁ b₁) (r₀ (σ₀ 2)) := by
  by_contra h_none
  have hTry : ∀ (i₀ i₁ i₂ : Fin 3), i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
      ∀ (b₁ β : Fin 2),
        IsBase3 M₀ (r₀ i₀) (q_n β) z_nm1 →
        IsBase3 M₁ (p₁ (swap2 b₁)) (r₀ i₁) z_n →
        ¬IsBase3 M₂ (q₂ β) (p₁ b₁) (r₀ i₂) := by
    intro i₀ i₁ i₂ h01 h02 h12 b₁ β hw0 hw1 hw2
    obtain ⟨σ₀, hs0, hs1, hs2⟩ := perm3_of_triple i₀ i₁ i₂ h01 h02 h12
    exact h_none ⟨σ₀, b₁, β, hs0.symm ▸ hw0, hs1.symm ▸ hw1, hs2.symm ▸ hw2⟩
  have hex_M0 : ∀ β : Fin 2, ∃ c : Fin 2, IsBase3 M₀ (r₀ c.castSucc) (q_n β) z_nm1 := by
    intro β
    rcases paving3_exchange hP₀ hB₀_wit hf₀ hc₀ hDaisy₀ (h_qn_E β) (h_qn_ne_znm1 β) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have hex_M1 : ∀ t : Fin 3, ∃ b₁ : Fin 2, IsBase3 M₁ (p₁ (swap2 b₁)) (r₀ t) z_n := by
    intro t
    rcases paving3_exchange hP₁ hB₁_wit hf₁ hc₁ hDaisy₁ (h_r0_E1 t) (h_r0_ne_zn t) with h | h
    · exact ⟨1, h⟩
    · exact ⟨0, h⟩
  have hBoth_b1_false : ∀ β : Fin 2,
      ¬(IsBase3 M₂ (q₂ β) (p₁ 0) (r₀ 2) ∧ IsBase3 M₂ (q₂ β) (p₁ 1) (r₀ 2)) := by
    rintro β ⟨hw2_0, hw2_1⟩
    obtain ⟨c₀, hw0⟩ := hex_M0 β
    obtain ⟨b₁, hw1⟩ := hex_M1 (swap2 c₀).castSucc
    have h01 : c₀.castSucc ≠ (swap2 c₀).castSucc :=
      fun h => swap2_ne c₀ (Fin.castSucc_inj.mp h).symm
    have h02 : c₀.castSucc ≠ (2 : Fin 3) := by fin_cases c₀ <;> decide
    have h12 : (swap2 c₀).castSucc ≠ (2 : Fin 3) := by fin_cases c₀ <;> decide
    have hw2 : IsBase3 M₂ (q₂ β) (p₁ b₁) (r₀ 2) := by
      fin_cases b₁
      · exact hw2_0
      · exact hw2_1
    exact hTry c₀.castSucc (swap2 c₀).castSucc 2 h01 h02 h12 b₁ β hw0 hw1 hw2
  have hex_βa : ∃ β_a : Fin 2, IsBase3 M₂ (q₂ β_a) (p₁ 0) (r₀ 2) := by
    rcases paving3_exchange hP₂ hB₂_wit hf₂ hc₂ hDaisy₂ (h_p1_E2 0) (h_p1_ne_z0 0) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  have hex_βb : ∃ β_b : Fin 2, IsBase3 M₂ (q₂ β_b) (p₁ 1) (r₀ 2) := by
    rcases paving3_exchange hP₂ hB₂_wit hf₂ hc₂ hDaisy₂ (h_p1_E2 1) (h_p1_ne_z0 1) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  obtain ⟨β_a, h2_a⟩ := hex_βa
  obtain ⟨β_b, h2_b⟩ := hex_βb
  have hβ_ne : β_a ≠ β_b := fun h => hBoth_b1_false β_a ⟨h2_a, h ▸ h2_b⟩
  have hβ_eq : β_b = swap2 β_a := eq_swap2_of_ne hβ_ne
  have hn2_a1 : ¬IsBase3 M₂ (q₂ β_a) (p₁ 1) (r₀ 2) :=
    fun h => hBoth_b1_false β_a ⟨h2_a, h⟩
  have hn2_b0 : ¬IsBase3 M₂ (q₂ β_b) (p₁ 0) (r₀ 2) :=
    fun h => hBoth_b1_false β_b ⟨h, h2_b⟩
  obtain ⟨c_a, h0_a⟩ := hex_M0 β_a
  obtain ⟨c_b, h0_b⟩ := hex_M0 β_b
  have hn1_a : ¬IsBase3 M₁ (p₁ 1) (r₀ (swap2 c_a).castSucc) z_n := by
    intro hw1
    have h01 : c_a.castSucc ≠ (swap2 c_a).castSucc :=
      fun h => swap2_ne c_a (Fin.castSucc_inj.mp h).symm
    exact hTry c_a.castSucc (swap2 c_a).castSucc 2 h01
      (by fin_cases c_a <;> decide) (by fin_cases c_a <;> decide) 0 β_a h0_a hw1 h2_a
  have h1_a : IsBase3 M₁ (p₁ 0) (r₀ (swap2 c_a).castSucc) z_n := by
    rcases paving3_exchange hP₁ hB₁_wit hf₁ hc₁ hDaisy₁
      (h_r0_E1 (swap2 c_a).castSucc) (h_r0_ne_zn (swap2 c_a).castSucc) with h | h
    · exact h
    · exact (hn1_a h).elim
  have hn1_b : ¬IsBase3 M₁ (p₁ 0) (r₀ (swap2 c_b).castSucc) z_n := by
    intro hw1
    have h01 : c_b.castSucc ≠ (swap2 c_b).castSucc :=
      fun h => swap2_ne c_b (Fin.castSucc_inj.mp h).symm
    exact hTry c_b.castSucc (swap2 c_b).castSucc 2 h01
      (by fin_cases c_b <;> decide) (by fin_cases c_b <;> decide) 1 β_b h0_b hw1 h2_b
  have h1_b : IsBase3 M₁ (p₁ 1) (r₀ (swap2 c_b).castSucc) z_n := by
    rcases paving3_exchange hP₁ hB₁_wit hf₁ hc₁ hDaisy₁
      (h_r0_E1 (swap2 c_b).castSucc) (h_r0_ne_zn (swap2 c_b).castSucc) with h | h
    · exact (hn1_b h).elim
    · exact h
  have hc_ne : c_a ≠ c_b := fun h => hn1_a (h ▸ h1_b)
  have hc_eq : c_b = swap2 c_a := eq_swap2_of_ne hc_ne
  have hn0_ba : ¬IsBase3 M₀ (r₀ c_b.castSucc) (q_n β_a) z_nm1 := by
    intro hw0
    have h01 : c_b.castSucc ≠ (swap2 c_b).castSucc :=
      fun h => swap2_ne c_b (Fin.castSucc_inj.mp h).symm
    exact hTry c_b.castSucc (swap2 c_b).castSucc 2 h01
      (by fin_cases c_b <;> decide) (by fin_cases c_b <;> decide) 0 β_a hw0 h1_b h2_a
  have h0_qn_pair : IsBase3 M₀ (q_n β_a) (q_n β_b) z_nm1 := by
    by_contra hnot
    have hznm1_E : z_nm1 ∈ M₀.E := hDaisy₀.subset_ground (by simp)
    have h1 : ¬IsBase3 M₀ z_nm1 (q_n β_a) (r₀ c_b.castSucc) :=
      fun h => hn0_ba (isBase3_perm h).2.2.1
    have h2 : ¬IsBase3 M₀ z_nm1 (q_n β_a) (q_n β_b) :=
      fun h => hnot (isBase3_perm h).2.2.2.1
    have h3 : ¬IsBase3 M₀ z_nm1 (r₀ c_b.castSucc) (q_n β_b) :=
      paving3_collinear hP₀ hB₀_wit hf₀ hc₀ (h_qn_ne_znm1 β_a).symm hznm1_E (h_qn_E β_a) h1 h2
    exact h3 (isBase3_perm h0_b).2.2.2.2
  have hKill : ∀ (b_s β_s c_s : Fin 2),
      IsBase3 M₀ (r₀ 2) (q_n β_s) z_nm1 →
      IsBase3 M₀ (r₀ c_s.castSucc) (q_n β_s) z_nm1 →
      IsBase3 M₀ (r₀ (swap2 c_s).castSucc) (q_n (swap2 β_s)) z_nm1 →
      IsBase3 M₁ (p₁ (swap2 b_s)) (r₀ c_s.castSucc) z_n →
      IsBase3 M₁ (p₁ b_s) (r₀ (swap2 c_s).castSucc) z_n →
      IsBase3 M₂ (q₂ β_s) (p₁ b_s) (r₀ 2) →
      ¬IsBase3 M₂ (q₂ β_s) (p₁ (swap2 b_s)) (r₀ 2) →
      ¬IsBase3 M₂ (q₂ (swap2 β_s)) (p₁ b_s) (r₀ 2) → False := by
    intro b_s β_s c_s hz0 h0_1 h0_2 h1_1 h1_2 h2_1 hn2_1 hn2_2
    have hcs_ne : c_s.castSucc ≠ (swap2 c_s).castSucc :=
      fun h => swap2_ne c_s (Fin.castSucc_inj.mp h).symm
    have hc2_1 : (2 : Fin 3) ≠ c_s.castSucc := by fin_cases c_s <;> decide
    have hc2_2 : (2 : Fin 3) ≠ (swap2 c_s).castSucc := by fin_cases c_s <;> decide
    have hn_tw1 : ¬IsBase3 M₂ (q₂ β_s) (p₁ b_s) (r₀ (swap2 c_s).castSucc) :=
      hTry 2 c_s.castSucc (swap2 c_s).castSucc hc2_1 hc2_2 hcs_ne b_s β_s hz0 h1_1
    have hn_tw2 : ¬IsBase3 M₂ (q₂ β_s) (p₁ (swap2 b_s)) (r₀ c_s.castSucc) :=
      hTry 2 (swap2 c_s).castSucc c_s.castSucc hc2_2 hc2_1 hcs_ne.symm (swap2 b_s) β_s hz0
        (by rwa [swap2_swap2])
    have hq2_E : ∀ β, q₂ β ∈ M₂.E := by
      intro β
      fin_cases β
      · exact hDaisy₂.subset_ground (by simp)
      · exact hDaisy₂.subset_ground (by simp)
    have hDaisy₂_sym : IsBase3 M₂ (r₀ 2) (q₂ β_s) (q₂ (swap2 β_s)) := by
      fin_cases β_s
      · exact (isBase3_perm hDaisy₂).2.2.2.2
      · exact (isBase3_perm hDaisy₂).2.2.1
    have hz1_or : IsBase3 M₁ (p₁ (swap2 b_s)) (r₀ 2) z_n ∨ IsBase3 M₁ (p₁ b_s) (r₀ 2) z_n := by
      rcases paving3_exchange hP₁ hB₁_wit hf₁ hc₁ hDaisy₁ (h_r0_E1 2) (h_r0_ne_zn 2) with h | h
      · fin_cases b_s
        · exact Or.inr h
        · exact Or.inl h
      · fin_cases b_s
        · exact Or.inl h
        · exact Or.inr h
    rcases hz1_or with hz1_swap | hz1_same
    · have hn_tw3 : ¬IsBase3 M₂ (q₂ (swap2 β_s)) (p₁ b_s) (r₀ c_s.castSucc) :=
        hTry (swap2 c_s).castSucc 2 c_s.castSucc hc2_2.symm hcs_ne.symm hc2_1 b_s (swap2 β_s)
          h0_2 hz1_swap
      have hL1 : ¬IsBase3 M₂ (q₂ (swap2 β_s)) (r₀ 2) (r₀ c_s.castSucc) :=
        paving3_collinear hP₂ hB₂_wit hf₂ hc₂ (h_q2_ne_p1 (swap2 β_s) b_s)
          (hq2_E (swap2 β_s)) (h_p1_E2 b_s) hn2_2 hn_tw3
      have hL2 : ¬IsBase3 M₂ (q₂ β_s) (r₀ 2) (r₀ c_s.castSucc) :=
        paving3_collinear hP₂ hB₂_wit hf₂ hc₂ (h_q2_ne_p1 β_s (swap2 b_s))
          (hq2_E β_s) (h_p1_E2 (swap2 b_s)) hn2_1 hn_tw2
      have hL1' : ¬IsBase3 M₂ (r₀ 2) (r₀ c_s.castSucc) (q₂ (swap2 β_s)) :=
        fun h => hL1 (isBase3_perm h).2.2.2.2
      have hL2' : ¬IsBase3 M₂ (r₀ 2) (r₀ c_s.castSucc) (q₂ β_s) :=
        fun h => hL2 (isBase3_perm h).2.2.2.2
      have hL3 : ¬IsBase3 M₂ (r₀ 2) (q₂ β_s) (q₂ (swap2 β_s)) :=
        paving3_collinear hP₂ hB₂_wit hf₂ hc₂ (h_z0_ne_p0 c_s)
          (h_r0_E2 2) (h_r0_E2 c_s.castSucc) hL2' hL1'
      exact hL3 hDaisy₂_sym
    · have hn_tw4 : ¬IsBase3 M₂ (q₂ β_s) (p₁ (swap2 b_s)) (r₀ (swap2 c_s).castSucc) :=
        hTry c_s.castSucc 2 (swap2 c_s).castSucc hc2_1.symm hcs_ne hc2_2 (swap2 b_s) β_s
          h0_1 (by rwa [swap2_swap2])
      have h_tw1' : ¬IsBase3 M₂ (q₂ β_s) (r₀ (swap2 c_s).castSucc) (p₁ b_s) :=
        fun h => hn_tw1 (isBase3_perm h).2.1
      have h_tw4' : ¬IsBase3 M₂ (q₂ β_s) (r₀ (swap2 c_s).castSucc) (p₁ (swap2 b_s)) :=
        fun h => hn_tw4 (isBase3_perm h).2.1
      have hL_p1 : ¬IsBase3 M₂ (q₂ β_s) (p₁ (swap2 b_s)) (p₁ b_s) :=
        paving3_collinear hP₂ hB₂_wit hf₂ hc₂ (h_q2_ne_r0 β_s (swap2 c_s).castSucc)
          (hq2_E β_s) (h_r0_E2 (swap2 c_s).castSucc) h_tw4' h_tw1'
      have hL_fin : ¬IsBase3 M₂ (q₂ β_s) (p₁ b_s) (r₀ 2) :=
        paving3_collinear hP₂ hB₂_wit hf₂ hc₂ (h_q2_ne_p1 β_s (swap2 b_s))
          (hq2_E β_s) (h_p1_E2 (swap2 b_s)) hL_p1 hn2_1
      exact hL_fin h2_1
  rcases paving3_exchange hP₀ hB₀_wit hf₀ hc₀ h0_qn_pair (h_r0_E0 2) (h_r0_ne_znm1 2) with
    hz_a | hz_b
  · have h1_b' : IsBase3 M₁ (p₁ (swap2 0)) (r₀ c_a.castSucc) z_n := by
      have htmp := h1_b; rw [hc_eq, swap2_swap2] at htmp; exact htmp
    exact hKill 0 β_a c_a
      (isBase3_perm hz_a).1 h0_a (by rwa [← hc_eq, ← hβ_eq])
      h1_b' h1_a
      h2_a hn2_a1 (by rwa [← hβ_eq])
  · have h1_a' : IsBase3 M₁ (p₁ (swap2 1)) (r₀ c_b.castSucc) z_n := by
      have htmp := h1_a; rw [← hc_eq] at htmp; exact htmp
    exact hKill 1 β_b c_b
      (isBase3_perm hz_b).1 h0_b (by rwa [hc_eq, swap2_swap2, hβ_eq, swap2_swap2])
      h1_a' h1_b
      h2_b hn2_b0 (by rwa [hβ_eq, swap2_swap2])

private def permOfBit (b : Fin 2) : Equiv.Perm (Fin 3) :=
  if b = 0 then Equiv.swap 0 1 else Equiv.refl (Fin 3)

private lemma permOfBit_zero (b : Fin 2) : permOfBit b 0 = (swap2 b).castSucc := by
  fin_cases b <;> rfl

private lemma permOfBit_one (b : Fin 2) : permOfBit b 1 = b.castSucc := by
  fin_cases b <;> rfl

private lemma permOfBit_two (b : Fin 2) : permOfBit b 2 = 2 := by
  fin_cases b <;> rfl

private lemma range_comp_perm {α β : Type*} (f : α → β) (e : Equiv.Perm α) :
    Set.range (f ∘ e) = Set.range f := by
  ext y
  simp only [Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨x, h⟩ => ⟨e x, h⟩, fun ⟨x, h⟩ => ⟨e.symm x, by simpa using h⟩⟩

private lemma range_fin3 {α : Type*} (f : Fin 3 → α) :
    Set.range f = ({f 0, f 1, f 2} : Set α) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, rfl⟩; fin_cases s <;> tauto
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- **Rank-3 Multi-Paving All-Length Circulant Band Theorem**:
For every cyclic length `m = n + 1 ≥ 1`, every family of `n + 1` pairwise disjoint `3`-element rows
`A : Fin (n + 1) → Fin 3 → α`, and every `(n + 1)`-tuple of rank-`3` paving matroids
`M : Fin (n + 1) → Matroid α` (each containing all rows in its ground set and having `A i` as a
base of `M i`), there exist row permutations `π : Fin (n + 1) → Equiv.Perm (Fin 3)` such that every
circulant `3`-window `s ↦ A (cycSub j s.1) (π (cycSub j s.1) s)` is an injective base of `M j`. -/
theorem multi_paving_rank3_circulant {α : Type*} (n : ℕ)
    (A : Fin (n + 1) → Fin 3 → α) (M : Fin (n + 1) → Matroid α)
    (hA : ∀ i : Fin (n + 1), Function.Injective (A i) ∧ (M i).IsBase (Set.range (A i)))
    (hP : ∀ i : Fin (n + 1), IsPaving (M i))
    (hGround : ∀ i l : Fin (n + 1), Set.range (A l) ⊆ (M i).E)
    (hDisj : Pairwise fun i₁ i₂ => Disjoint (Set.range (A i₁)) (Set.range (A i₂))) :
    ∃ π : Fin (n + 1) → Equiv.Perm (Fin 3),
      ∀ j : Fin (n + 1),
        Function.Injective (fun s : Fin 3 => A (cycSub j s.1) (π (cycSub j s.1) s)) ∧
        (M j).IsBase (Set.range (fun s : Fin 3 => A (cycSub j s.1) (π (cycSub j s.1) s))) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun _ => Equiv.refl (Fin 3), fun j => ?_⟩
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have hcyc : ∀ s : Fin 3, cycSub (0 : Fin 1) s.1 = 0 := fun _ => Fin.ext (by omega)
    simpa [hcyc] using hA 0
  · by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨k, hk⟩ := paving_cyclic_daisy_chain (by decide) 1 A M hA hP hGround hDisj
      let π : Fin 2 → Equiv.Perm (Fin 3) := fun i => Equiv.swap 1 (k i)
      refine ⟨π, fun j => ?_⟩
      let j' : Fin 2 := cycSub j 1
      have hne_jj' : j' ≠ j := by fin_cases j <;> decide
      let g : Fin 3 → α := Function.update (A j) (k j) (A j' (k j'))
      have hy_not : A j' (k j') ∉ Set.range (A j) :=
        Set.disjoint_left.mp (hDisj hne_jj') ⟨k j', rfl⟩
      have hg_inj : Function.Injective g := update_injective_of_notMem (hA j).1 hy_not (k j)
      have hw_eq : (fun s : Fin 3 => A (cycSub j s.1) (π (cycSub j s.1) s)) = g ∘ (π j) := by
        funext s
        dsimp only [Function.comp_apply, g, π]
        fin_cases s
        · have hc0 : cycSub j 0 = j := cycSub_zero_eq j
          change A (cycSub j 0) ((Equiv.swap (1 : Fin 3) (k (cycSub j 0))) 0) =
            Function.update (A j) (k j) (A j' (k j')) ((Equiv.swap (1 : Fin 3) (k j)) 0)
          rw [hc0]
          have hne01 : (Equiv.swap (1 : Fin 3) (k j)) 0 ≠ k j := by
            have h1 : (Equiv.swap (1 : Fin 3) (k j)) 1 = k j := Equiv.swap_apply_left 1 (k j)
            exact fun h => absurd ((Equiv.swap 1 (k j)).injective (h.trans h1.symm)) (by decide)
          rw [Function.update_of_ne hne01]
        · change A j' ((Equiv.swap (1 : Fin 3) (k j')) 1) =
            Function.update (A j) (k j) (A j' (k j')) ((Equiv.swap (1 : Fin 3) (k j)) 1)
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Function.update_self]
        · have hc2 : cycSub j 2 = j := by fin_cases j <;> decide
          change A (cycSub j 2) ((Equiv.swap (1 : Fin 3) (k (cycSub j 2))) 2) =
            Function.update (A j) (k j) (A j' (k j')) ((Equiv.swap (1 : Fin 3) (k j)) 2)
          rw [hc2]
          have hne21 : (Equiv.swap (1 : Fin 3) (k j)) 2 ≠ k j := by
            have h1 : (Equiv.swap (1 : Fin 3) (k j)) 1 = k j := Equiv.swap_apply_left 1 (k j)
            exact fun h => absurd ((Equiv.swap 1 (k j)).injective (h.trans h1.symm)) (by decide)
          rw [Function.update_of_ne hne21]
      rw [hw_eq]
      refine ⟨hg_inj.comp (π j).injective, ?_⟩
      rw [range_comp_perm]
      exact hk j
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨k, hk⟩ := paving_cyclic_daisy_chain (by decide) 2 A M hA hP hGround hDisj
      let τ : Fin (n + 1) → Equiv.Perm (Fin 3) := fun i => Equiv.swap 2 (k i)
      let A' : Fin (n + 1) → Fin 3 → α := fun i s => A i (τ i s)
      have hA'_inj : ∀ i, Function.Injective (A' i) :=
        fun i => (hA i).1.comp (τ i).injective
      have hA'_range : ∀ i, Set.range (A' i) = Set.range (A i) :=
        fun i => range_comp_perm (A i) (τ i)
      have hB_fin : ∀ i, (Set.range (A i)).Finite := fun i => Set.finite_range (A i)
      have hB_card : ∀ i, (Set.range (A i)).ncard = 3 := fun i => by
        rw [Set.ncard_range_of_injective (hA i).1, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hDisj_elem : ∀ {i₁ i₂ : Fin (n + 1)}, i₁ ≠ i₂ → ∀ s₁ s₂ : Fin 3,
          A' i₁ s₁ ≠ A' i₂ s₂ := by
        intro i₁ i₂ hne s₁ s₂ heq
        apply Set.disjoint_left.mp (hDisj hne) (by rw [← hA'_range i₁]; exact ⟨s₁, rfl⟩)
        rw [← hA'_range i₂]
        exact ⟨s₂, heq.symm⟩
      have hDaisy : ∀ j : Fin (n + 1),
          IsBase3 (M j) (A' j 0) (A' j 1) (A' (cycSub j 2) 2) := by
        intro j
        have hEq : ({A' j 0, A' j 1, A' (cycSub j 2) 2} : Set α) =
            Set.range (Function.update (A j) (k j) (A (cycSub j 2) (k (cycSub j 2)))) := by
          have hk2 : ∀ i, τ i 2 = k i := fun i => Equiv.swap_apply_left 2 (k i)
          have h0_ne : τ j 0 ≠ k j := fun h =>
            absurd ((τ j).injective (h.trans (hk2 j).symm)) (by decide)
          have h1_ne : τ j 1 ≠ k j := fun h =>
            absurd ((τ j).injective (h.trans (hk2 j).symm)) (by decide)
          rw [← range_comp_perm _ (τ j), range_fin3]
          dsimp only [Function.comp_apply, A']
          rw [Function.update_of_ne h0_ne, Function.update_of_ne h1_ne, hk2 j, Function.update_self,
            hk2 (cycSub j 2)]
        dsimp [IsBase3]
        rw [hEq]
        exact hk j
      let p : Fin (n + 1) → Fin 2 → α := fun i b => A' i b.castSucc
      let z : Fin (n + 1) → α := fun i => A' i 2
      have hcyc_ge : ∀ (m s : ℕ) (hm : m < n + 1) (hs : s ≤ m),
          cycSub (⟨m, hm⟩ : Fin (n + 1)) s = ⟨m - s, by omega⟩ := by
        intro m s hm hs
        ext
        dsimp [cycSub]
        rw [Nat.mod_eq_of_lt (by omega : s < n + 1)]
        have h1 : m + (n + 1) - s = (m - s) + (n + 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hWalk : ∀ (β : Fin 2) (d : ℕ) (hd : 2 + d ≤ n),
          ∃ seq : Fin (d + 1) → Fin 2, seq 0 = β ∧
            ∀ t : Fin d,
              IsBase3 (M ⟨2 + t.1 + 1, by omega⟩)
                (p ⟨2 + t.1 + 1, by omega⟩ (swap2 (seq t.succ)))
                (p ⟨2 + t.1, by omega⟩ (seq t.castSucc))
                (z ⟨2 + t.1 - 1, by omega⟩) := by
        intro β d
        induction d with
        | zero =>
          intro _
          exact ⟨fun _ => β, rfl, fun t => Fin.elim0 t⟩
        | succ d ih =>
          intro hd
          obtain ⟨seq₀, hseq₀_0, hseq₀_step⟩ := ih (by omega)
          let jNext : Fin (n + 1) := ⟨2 + d + 1, by omega⟩
          let jPrev : Fin (n + 1) := ⟨2 + d, by omega⟩
          let jPrev2 : Fin (n + 1) := ⟨2 + d - 1, by omega⟩
          have hBaseNext : IsBase3 (M jNext) (p jNext 0) (p jNext 1) (z jPrev2) := by
            have hd_step := hDaisy jNext
            have hc2 : cycSub jNext 2 = jPrev2 := by
              rw [hcyc_ge (2 + d + 1) 2 (by omega) (by omega)]
              ext; dsimp [jPrev2]; omega
            rwa [hc2] at hd_step
          have hvE : p jPrev (seq₀ (Fin.last d)) ∈ (M jNext).E :=
            hGround jNext jPrev (by rw [← hA'_range]; exact ⟨_, rfl⟩)
          have hvw : p jPrev (seq₀ (Fin.last d)) ≠ z jPrev2 :=
            hDisj_elem (fun h => by have := congrArg Fin.val h; dsimp [jPrev, jPrev2] at this; omega)
              _ _
          obtain ⟨b_next, hb_next⟩ : ∃ b_next : Fin 2,
              IsBase3 (M jNext) (p jNext (swap2 b_next))
                (p jPrev (seq₀ (Fin.last d))) (z jPrev2) := by
            rcases paving3_exchange (hP jNext) (hA jNext).2 (hB_fin jNext) (hB_card jNext)
              hBaseNext hvE hvw with h0 | h1
            · exact ⟨1, h0⟩
            · exact ⟨0, h1⟩
          refine ⟨Fin.snoc seq₀ b_next, ?_, fun t => ?_⟩
          · have h0 : (0 : Fin (d + 2)) = (0 : Fin (d + 1)).castSucc := rfl
            rw [h0, Fin.snoc_castSucc, hseq₀_0]
          · by_cases ht : t.1 < d
            · let t' : Fin d := ⟨t.1, ht⟩
              have htc : t.castSucc = t'.castSucc.castSucc := Fin.ext rfl
              have hts : t.succ = t'.succ.castSucc := Fin.ext rfl
              rw [htc, hts, Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hseq₀_step t'
            · have ht_eq : t.1 = d := by omega
              have htc : t.castSucc = (Fin.last d).castSucc := Fin.ext ht_eq
              have hts : t.succ = Fin.last (d + 1) := Fin.ext (by dsimp [Fin.last]; omega)
              rw [htc, hts, Fin.snoc_castSucc, Fin.snoc_last]
              have hjN : (⟨2 + t.1 + 1, by omega⟩ : Fin (n + 1)) = jNext :=
                Fin.ext (by dsimp [jNext]; omega)
              have hjP : (⟨2 + t.1, by omega⟩ : Fin (n + 1)) = jPrev :=
                Fin.ext (by dsimp [jPrev]; omega)
              have hjP2 : (⟨2 + t.1 - 1, by omega⟩ : Fin (n + 1)) = jPrev2 :=
                Fin.ext (by dsimp [jPrev2]; omega)
              rwa [hjN, hjP, hjP2]
      obtain ⟨seq0, hseq0_0, hseq0_step⟩ := hWalk 0 (n - 2) (by omega)
      obtain ⟨seq1, hseq1_0, hseq1_step⟩ := hWalk 1 (n - 2) (by omega)
      let iOne : Fin (n + 1) := ⟨1, by omega⟩
      let iTwo : Fin (n + 1) := ⟨2, by omega⟩
      let iLast : Fin (n + 1) := ⟨n, by omega⟩
      have hiOne_val : iOne.1 = 1 := rfl
      have hiTwo_val : iTwo.1 = 2 := rfl
      have hiLast_val : iLast.1 = n := rfl
      let i0_2 : Fin (n + 1) := cycSub 0 2
      let i1_2 : Fin (n + 1) := cycSub iOne 2
      have hi0_2_val : i0_2.1 = n - 1 := by
        dsimp [i0_2, cycSub]
        rw [Nat.mod_eq_of_lt (by omega : 2 < n + 1)]
        have h1 : 0 + (n + 1) - 2 = n - 1 := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hi1_2_eq : i1_2 = iLast := by
        ext
        dsimp [i1_2, iOne, iLast, cycSub]
        rw [Nat.mod_eq_of_lt (by omega : 2 < n + 1)]
        have h1 : 1 + (n + 1) - 2 = n := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hc2_2 : cycSub iTwo 2 = 0 := by
        dsimp [iTwo]
        rw [hcyc_ge 2 2 (by omega) (le_refl 2)]
        rfl
      let e0 : Fin 2 := seq0 (Fin.last (n - 2))
      let e1 : Fin 2 := seq1 (Fin.last (n - 2))
      have hCore : ∃ (σ₀ : Equiv.Perm (Fin 3)) (b₁ β : Fin 2),
          let seq := if β = 0 then seq0 else seq1
          IsBase3 (M 0) (A' 0 (σ₀ 0)) (p iLast (seq (Fin.last (n - 2)))) (z i0_2) ∧
          IsBase3 (M iOne) (p iOne (swap2 b₁)) (A' 0 (σ₀ 1)) (z i1_2) ∧
          IsBase3 (M iTwo) (p iTwo (swap2 β)) (p iOne b₁) (A' 0 (σ₀ 2)) := by
        have h0_ne_Last : (0 : Fin (n + 1)) ≠ iLast :=
          fun h => by have := congrArg Fin.val h; simp [hiLast_val] at this; omega
        have h0_ne_i02 : (0 : Fin (n + 1)) ≠ i0_2 :=
          fun h => by have := congrArg Fin.val h; simp [hi0_2_val] at this; omega
        have hLast_ne_i02 : iLast ≠ i0_2 :=
          fun h => by have := congrArg Fin.val h; rw [hiLast_val, hi0_2_val] at this; omega
        have h1_ne_0 : iOne ≠ 0 :=
          fun h => by have := congrArg Fin.val h; simp [hiOne_val] at this
        have h2_ne_0 : iTwo ≠ 0 :=
          fun h => by have := congrArg Fin.val h; simp [hiTwo_val] at this
        have h2_ne_1 : iTwo ≠ iOne :=
          fun h => by have := congrArg Fin.val h; rw [hiTwo_val, hiOne_val] at this; omega
        have hDaisy2_0 : IsBase3 (M iTwo) (p iTwo 0) (p iTwo 1) (A' 0 2) := by
          have hd := hDaisy iTwo; rwa [hc2_2] at hd
        by_cases he : e0 = e1
        · have hw0_ex : ∃ b₀ : Fin 2,
              IsBase3 (M 0) (p 0 (swap2 b₀)) (p iLast e0) (z i0_2) := by
            have hvE : p iLast e0 ∈ (M 0).E :=
              hGround 0 iLast (by rw [← hA'_range]; exact ⟨_, rfl⟩)
            rcases paving3_exchange (hP 0) (hA 0).2 (hB_fin 0) (hB_card 0)
              (hDaisy 0) hvE (hDisj_elem hLast_ne_i02 _ _) with h | h
            · exact ⟨1, h⟩
            · exact ⟨0, h⟩
          obtain ⟨b₀, hw0⟩ := hw0_ex
          have hw1_ex : ∃ b₁ : Fin 2,
              IsBase3 (M iOne) (p iOne (swap2 b₁)) (p 0 b₀) (z i1_2) := by
            have hvE : p 0 b₀ ∈ (M iOne).E :=
              hGround iOne 0 (by rw [← hA'_range]; exact ⟨_, rfl⟩)
            have h0_ne_i12 : (0 : Fin (n + 1)) ≠ i1_2 := by
              rw [hi1_2_eq]; exact h0_ne_Last
            rcases paving3_exchange (hP iOne) (hA iOne).2 (hB_fin iOne) (hB_card iOne)
              (hDaisy iOne) hvE (hDisj_elem h0_ne_i12 _ _) with h | h
            · exact ⟨1, h⟩
            · exact ⟨0, h⟩
          obtain ⟨b₁, hw1⟩ := hw1_ex
          have hw2_ex : ∃ β : Fin 2,
              IsBase3 (M iTwo) (p iTwo (swap2 β)) (p iOne b₁) (A' 0 2) := by
            have hvE : p iOne b₁ ∈ (M iTwo).E :=
              hGround iTwo iOne (by rw [← hA'_range]; exact ⟨_, rfl⟩)
            rcases paving3_exchange (hP iTwo) (hA iTwo).2 (hB_fin iTwo) (hB_card iTwo)
              hDaisy2_0 hvE (hDisj_elem h1_ne_0 _ _) with h | h
            · exact ⟨1, h⟩
            · exact ⟨0, h⟩
          obtain ⟨β, hw2⟩ := hw2_ex
          refine ⟨permOfBit b₀, b₁, β, ?_⟩
          dsimp only
          have hend : (if β = 0 then seq0 else seq1) (Fin.last (n - 2)) = e0 := by
            fin_cases β
            · rfl
            · exact he.symm
          rw [permOfBit_zero, permOfBit_one, permOfBit_two, hend]
          exact ⟨hw0, hw1, hw2⟩
        · let q₂ : Fin 2 → α := fun β => p iTwo (swap2 β)
          let q_n : Fin 2 → α := fun β =>
            p iLast ((if β = 0 then seq0 else seq1) (Fin.last (n - 2)))
          have hDaisy₂_q : IsBase3 (M iTwo) (q₂ 0) (q₂ 1) (A' 0 2) :=
            (isBase3_perm hDaisy2_0).1
          obtain ⟨σ₀, b₁, β, hw0, hw1, hw2⟩ :=
            universal_one_row_twist
              (hP 0) (hA 0).2 (hB_fin 0) (hB_card 0)
              (hP iOne) (hA iOne).2 (hB_fin iOne) (hB_card iOne)
              (hP iTwo) (hA iTwo).2 (hB_fin iTwo) (hB_card iTwo)
              (A' 0) (p iOne) q₂ q_n (z i0_2) (z i1_2)
              (fun β => hGround 0 iLast (by rw [← hA'_range]; exact ⟨_, rfl⟩))
              (fun t => hGround 0 0 (by rw [← hA'_range]; exact ⟨t, rfl⟩))
              (fun t => hGround iOne 0 (by rw [← hA'_range]; exact ⟨t, rfl⟩))
              (fun t => hGround iTwo 0 (by rw [← hA'_range]; exact ⟨t, rfl⟩))
              (fun b => hGround iTwo iOne (by rw [← hA'_range]; exact ⟨_, rfl⟩))
              (fun _ => hDisj_elem hLast_ne_i02 _ _)
              (fun _ => hDisj_elem h0_ne_i02 _ _)
              (fun _ => hDisj_elem (hi1_2_eq.symm ▸ h0_ne_Last) _ _)
              (fun _ => hDisj_elem h1_ne_0 _ _)
              (fun _ _ => hDisj_elem h2_ne_1 _ _)
              (fun _ _ => hDisj_elem h2_ne_0 _ _)
              (fun c => fun h => absurd (hA'_inj 0 h) (by fin_cases c <;> decide))
              (hDaisy 0) (hDaisy iOne) hDaisy₂_q
          exact ⟨σ₀, b₁, β, hw0, hw1, hw2⟩
      obtain ⟨σ₀, b₁, β, hw0, hw1, hw2⟩ := hCore
      let seq : Fin (n - 2 + 1) → Fin 2 := if β = 0 then seq0 else seq1
      have hseq_0 : seq 0 = β := by
        fin_cases β
        · exact hseq0_0
        · exact hseq1_0
      have hseq_step : ∀ t : Fin (n - 2),
          IsBase3 (M ⟨2 + t.1 + 1, by omega⟩)
            (p ⟨2 + t.1 + 1, by omega⟩ (swap2 (seq t.succ)))
            (p ⟨2 + t.1, by omega⟩ (seq t.castSucc))
            (z ⟨2 + t.1 - 1, by omega⟩) := by
        fin_cases β
        · exact hseq0_step
        · exact hseq1_step
      let π' : Fin (n + 1) → Equiv.Perm (Fin 3) := fun i =>
        if i.1 = 0 then σ₀
        else if i.1 = 1 then permOfBit b₁
        else permOfBit (seq ⟨min (i.1 - 2) (n - 2), by omega⟩)
      have hπ'_0 : π' 0 = σ₀ := by simp [π']
      have hπ'_1 : π' iOne = permOfBit b₁ := by simp [π', iOne]
      have hπ'_ge2 : ∀ {u : Fin (n + 1)}, 2 ≤ u.1 →
          π' u = permOfBit (seq ⟨u.1 - 2, by omega⟩) := by
        intro u h2u
        have hu0 : u.1 ≠ 0 := by omega
        have hu1 : u.1 ≠ 1 := by omega
        simp only [π', hu0, hu1, ↓reduceIte]
        congr 2; ext; dsimp; omega
      let π : Fin (n + 1) → Equiv.Perm (Fin 3) := fun i => (π' i).trans (τ i)
      refine ⟨π, fun j => ?_⟩
      have hwin_eq : (fun s : Fin 3 => A (cycSub j s.1) (π (cycSub j s.1) s)) =
          fun s : Fin 3 => A' (cycSub j s.1) (π' (cycSub j s.1) s) := by
        funext s; rfl
      rw [hwin_eq]
      refine ⟨?_, ?_⟩
      · intro s₁ s₂ heq
        by_contra hs_ne
        have hcyc_ne : cycSub j s₁.1 ≠ cycSub j s₂.1 := by
          intro hceq
          have hmod1 := cycSub_add_mod j s₁.1
          have hmod2 := cycSub_add_mod j s₂.1
          rw [hceq] at hmod1
          have hadd : ((cycSub j s₂.1).1 + s₁.1) % (n + 1) =
              ((cycSub j s₂.1).1 + s₂.1) % (n + 1) := hmod1.trans hmod2.symm
          let u₁ : Fin (n + 1) := ⟨s₁.1, by omega⟩
          let u₂ : Fin (n + 1) := ⟨s₂.1, by omega⟩
          have hu : u₁ = u₂ := fin_eq_of_add_mod_eq (m := (cycSub j s₂.1).1) (by
            dsimp [u₁, u₂]; rw [Nat.add_comm u₁.1, Nat.add_comm u₂.1]; exact hadd)
          have hval_eq : u₁.1 = u₂.1 := congrArg Fin.val hu
          exact hs_ne (Fin.ext hval_eq)
        exact hDisj_elem hcyc_ne _ _ heq
      · rw [range_fin3]
        change IsBase3 (M j)
          (A' (cycSub j 0) (π' (cycSub j 0) 0))
          (A' (cycSub j 1) (π' (cycSub j 1) 1))
          (A' (cycSub j 2) (π' (cycSub j 2) 2))
        rw [cycSub_zero_eq]
        by_cases hj0 : j.1 = 0
        · have hj_eq : j = 0 := Fin.ext hj0
          subst hj_eq
          have hc0_1 : cycSub (0 : Fin (n + 1)) 1 = iLast := by
            ext; dsimp [cycSub, iLast]
            rw [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
            have h1 : 0 + (n + 1) - 1 = n := by omega
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          have hc0_2 : cycSub (0 : Fin (n + 1)) 2 = i0_2 := rfl
          by_cases hn_eq2 : n = 2
          · subst hn_eq2
            have hi0_2_eq1 : i0_2 = iOne := Fin.ext (by rw [hi0_2_val, hiOne_val])
            rw [hc0_1, hc0_2, hi0_2_eq1, hπ'_0, hπ'_ge2 (by rw [hiLast_val]), hπ'_1]
            have hlast_idx : (⟨iLast.1 - 2, by omega⟩ : Fin (2 - 2 + 1)) = Fin.last (2 - 2) :=
              Fin.ext rfl
            rw [permOfBit_one, permOfBit_two, hlast_idx, ← hi0_2_eq1]
            exact hw0
          · have hi0_2_ge2 : 2 ≤ i0_2.1 := by rw [hi0_2_val]; omega
            rw [hc0_1, hc0_2, hπ'_0, hπ'_ge2 (by rw [hiLast_val]; omega), hπ'_ge2 hi0_2_ge2]
            have hlast_idx : (⟨iLast.1 - 2, by omega⟩ : Fin (n - 2 + 1)) = Fin.last (n - 2) :=
              Fin.ext rfl
            rw [permOfBit_one, permOfBit_two, hlast_idx]
            exact hw0
        · by_cases hj1 : j.1 = 1
          · have hj_eq : j = iOne := Fin.ext hj1
            subst hj_eq
            have hc1_1 : cycSub iOne 1 = 0 := by
              dsimp [iOne]; rw [hcyc_ge 1 1 (by omega) (le_refl 1)]; rfl
            have hc1_2 : cycSub iOne 2 = i1_2 := rfl
            have hi1_2_ge2 : 2 ≤ i1_2.1 := by rw [hi1_2_eq, hiLast_val]; exact hn2
            rw [hc1_1, hc1_2, hπ'_1, hπ'_0, hπ'_ge2 hi1_2_ge2,
              permOfBit_zero, permOfBit_two]
            exact hw1
          · by_cases hj2 : j.1 = 2
            · have hj_eq : j = iTwo := Fin.ext hj2
              subst hj_eq
              have hc2_1 : cycSub iTwo 1 = iOne := by
                dsimp [iTwo]; rw [hcyc_ge 2 1 (by omega) (by omega)]
              rw [hc2_1, hc2_2, hπ'_ge2 (le_refl 2), hπ'_1, hπ'_0]
              have h0_idx : (⟨iTwo.1 - 2, by omega⟩ : Fin (n - 2 + 1)) = 0 :=
                Fin.ext rfl
              rw [h0_idx, hseq_0, permOfBit_zero, permOfBit_one]
              exact hw2
            · have hj3 : 3 ≤ j.1 := by omega
              let t : Fin (n - 2) := ⟨j.1 - 3, by omega⟩
              let j3 : Fin (n + 1) := ⟨2 + t.1 + 1, by omega⟩
              have hj_eq : j = j3 := Fin.ext (by dsimp [j3, t]; omega)
              suffices hgoal3 : IsBase3 (M j3)
                  (A' j3 (π' j3 0))
                  (A' (cycSub j3 1) (π' (cycSub j3 1) 1))
                  (A' (cycSub j3 2) (π' (cycSub j3 2) 2)) by
                rwa [hj_eq]
              have hc_1 : cycSub j3 1 = ⟨2 + t.1, by omega⟩ := by
                dsimp [j3]
                rw [hcyc_ge (2 + t.1 + 1) 1 (by omega) (by omega)]
                rfl
              have hc_2 : cycSub j3 2 = ⟨2 + t.1 - 1, by omega⟩ := by
                dsimp [j3]
                rw [hcyc_ge (2 + t.1 + 1) 2 (by omega) (by omega)]
                ext; dsimp; omega
              rw [hc_1, hc_2,
                hπ'_ge2 (show 2 ≤ j3.1 by dsimp [j3]; omega),
                hπ'_ge2 (show 2 ≤ (⟨2 + t.1, by omega⟩ : Fin (n + 1)).1 by dsimp; omega),
                permOfBit_zero, permOfBit_one]
              have hs_idx : (⟨j3.1 - 2, by omega⟩ : Fin (n - 2 + 1)) = t.succ :=
                Fin.ext (by dsimp [j3, Fin.succ]; omega)
              have hc_idx : (⟨2 + t.1 - 2, by omega⟩ : Fin (n - 2 + 1)) = t.castSucc :=
                Fin.ext (by dsimp; omega)
              rw [hs_idx, hc_idx]
              by_cases ht0 : t.1 = 0
              · have h1_eq : (⟨2 + t.1 - 1, by omega⟩ : Fin (n + 1)) = iOne :=
                  Fin.ext (by change 2 + t.1 - 1 = 1; omega)
                rw [h1_eq, hπ'_1, permOfBit_two]
                have hstep_t := hseq_step t
                rwa [h1_eq] at hstep_t
              · rw [hπ'_ge2 (show 2 ≤ (⟨2 + t.1 - 1, by omega⟩ : Fin (n + 1)).1 by dsimp; omega),
                  permOfBit_two]
                exact hseq_step t

/-! ## Section 4: All-Rank Multi-Paving and Single-Paving Circulant Rectangular & Square Rota -/

/-- Lift a permutation `σ : Equiv.Perm (Fin r)` to `Equiv.Perm (Fin (r + 1))` fixing `Fin.last r`. -/
def extendPermLast {r : ℕ} (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 1)) where
  toFun x := if hx : x.1 < r then (σ ⟨x.1, hx⟩).castSucc else Fin.last r
  invFun x := if hx : x.1 < r then (σ.symm ⟨x.1, hx⟩).castSucc else Fin.last r
  left_inv x := by
    by_cases hx : x.1 < r
    · simp only [hx, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
      exact Fin.ext rfl
    · have hlast : x = Fin.last r := Fin.ext (by dsimp [Fin.last]; omega)
      subst hlast
      simp
  right_inv x := by
    by_cases hx : x.1 < r
    · simp only [hx, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
      exact Fin.ext rfl
    · have hlast : x = Fin.last r := Fin.ext (by dsimp [Fin.last]; omega)
      subst hlast
      simp

@[simp] lemma extendPermLast_castSucc {r : ℕ} (σ : Equiv.Perm (Fin r)) (s : Fin r) :
    extendPermLast σ s.castSucc = (σ s).castSucc := by
  simp [extendPermLast, s.2]

@[simp] lemma extendPermLast_last {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    extendPermLast σ (Fin.last r) = Fin.last r := by
  simp [extendPermLast]

private lemma inductive_paving_step {α : Type*} {r n : ℕ} (hr : 3 ≤ r)
    (ih : ∀ (A : Fin (n + 1) → Fin r → α) (M : Fin (n + 1) → Matroid α),
      (∀ i : Fin (n + 1), Function.Injective (A i) ∧ (M i).IsBase (Set.range (A i))) →
      (∀ i : Fin (n + 1), IsPaving (M i)) →
      (∀ i l : Fin (n + 1), Set.range (A l) ⊆ (M i).E) →
      (Pairwise fun i₁ i₂ => Disjoint (Set.range (A i₁)) (Set.range (A i₂))) →
      ∃ π : Fin (n + 1) → Equiv.Perm (Fin r),
        ∀ j : Fin (n + 1),
          Function.Injective (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s)) ∧
          (M j).IsBase (Set.range (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s))))
    (A : Fin (n + 1) → Fin (r + 1) → α) (M : Fin (n + 1) → Matroid α)
    (hA : ∀ i : Fin (n + 1), Function.Injective (A i) ∧ (M i).IsBase (Set.range (A i)))
    (hP : ∀ i : Fin (n + 1), IsPaving (M i))
    (hGround : ∀ i l : Fin (n + 1), Set.range (A l) ⊆ (M i).E)
    (hDisj : Pairwise fun i₁ i₂ => Disjoint (Set.range (A i₁)) (Set.range (A i₂))) :
    ∃ π : Fin (n + 1) → Equiv.Perm (Fin (r + 1)),
      ∀ j : Fin (n + 1),
        Function.Injective (fun s : Fin (r + 1) => A (cycSub j s.1) (π (cycSub j s.1) s)) ∧
        (M j).IsBase (Set.range (fun s : Fin (r + 1) => A (cycSub j s.1) (π (cycSub j s.1) s))) := by
  obtain ⟨k, hk⟩ :=
    paving_cyclic_daisy_chain (show 3 ≤ r + 1 by omega) r A M hA hP hGround hDisj
  let τ : Fin (n + 1) → Equiv.Perm (Fin (r + 1)) := fun i => Equiv.swap (Fin.last r) (k i)
  let A' : Fin (n + 1) → Fin (r + 1) → α := fun i t => A i (τ i t)
  have hA'_inj : ∀ i, Function.Injective (A' i) := fun i => (hA i).1.comp (τ i).injective
  have hA'_range : ∀ i, Set.range (A' i) = Set.range (A i) :=
    fun i => range_comp_perm (A i) (τ i)
  let x : Fin (n + 1) → α := fun i => A' i (Fin.last r)
  let B' : Fin (n + 1) → Fin r → α := fun i s => A' i s.castSucc
  have hB'_inj : ∀ i, Function.Injective (B' i) :=
    fun i s₁ s₂ h => Fin.castSucc_inj.mp (hA'_inj i h)
  have hB'_sub_A : ∀ i, Set.range (B' i) ⊆ Set.range (A i) := by
    intro i _ ⟨s, hs⟩
    rw [← hs, ← hA'_range i]
    exact ⟨s.castSucc, rfl⟩
  let E' : Set α := ⋃ l : Fin (n + 1), Set.range (B' l)
  have hE'_sub : ∀ j : Fin (n + 1), E' ⊆ (M j).E := by
    intro j
    refine Set.iUnion_subset (fun l => (hB'_sub_A l).trans (hGround j l))
  have hx_not_E' : ∀ i : Fin (n + 1), x i ∉ E' := by
    intro i hmem
    rw [Set.mem_iUnion] at hmem
    rcases hmem with ⟨l, s, hxs⟩
    by_cases hil : i = l
    · subst hil
      have heq : s.castSucc = Fin.last r := hA'_inj i hxs
      exact Fin.castSucc_ne_last s heq
    · exact Set.disjoint_left.mp (hDisj hil)
        (by rw [← hA'_range i]; exact ⟨Fin.last r, rfl⟩)
        (hB'_sub_A l ⟨s, hxs⟩)
  have hInsert_eq : ∀ j : Fin (n + 1),
      insert (x (cycSub j r)) (Set.range (B' j)) =
        Set.range (Function.update (A j) (k j) (A (cycSub j r) (k (cycSub j r)))) := by
    intro j
    have hτ_last : ∀ i, τ i (Fin.last r) = k i := fun i => Equiv.swap_apply_left (Fin.last r) (k i)
    have hx_eq : ∀ i, x i = A i (k i) := fun i => by dsimp [x, A']; rw [hτ_last]
    rw [hx_eq (cycSub j r), ← range_comp_perm _ (τ j)]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_range, Function.comp_apply]
    constructor
    · rintro (rfl | ⟨s, rfl⟩)
      · exact ⟨Fin.last r, by rw [hτ_last j, Function.update_self]⟩
      · refine ⟨s.castSucc, ?_⟩
        have hne : τ j s.castSucc ≠ k j := by
          rw [← hτ_last j]
          exact fun h => absurd ((τ j).injective h) (Fin.castSucc_ne_last s)
        rw [Function.update_of_ne hne]
    · rintro ⟨t, rfl⟩
      by_cases ht : t = Fin.last r
      · subst ht
        rw [hτ_last j, Function.update_self]
        exact Or.inl rfl
      · obtain ⟨s, rfl⟩ := Fin.eq_castSucc_of_ne_last ht
        have hne : τ j s.castSucc ≠ k j := by
          rw [← hτ_last j]
          exact fun h => absurd ((τ j).injective h) (Fin.castSucc_ne_last s)
        rw [Function.update_of_ne hne]
        exact Or.inr ⟨s, rfl⟩
  let M' : Fin (n + 1) → Matroid α := fun j => ((M j) ／ ({x (cycSub j r)} : Set α)) ↾ E'
  have hMinor : ∀ j : Fin (n + 1),
      IsPaving (M' j) ∧ (M' j).IsBase (Set.range (B' j)) ∧
        ∀ ⦃W : Set α⦄, W ⊆ E' →
          ((M' j).IsBase W ↔ (M j).IsBase (insert (x (cycSub j r)) W)) := by
    intro j
    have hfin₀ : (Set.range (A j)).Finite := Set.finite_range (A j)
    have hcard₀ : (Set.range (A j)).ncard = r + 1 := by
      rw [Set.ncard_range_of_injective (hA j).1, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hB'_fin : (Set.range (B' j)).Finite := Set.finite_range (B' j)
    have hB'_card : (Set.range (B' j)).ncard = (r + 1) - 1 := by
      rw [Set.ncard_range_of_injective (hB'_inj j), Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    have hB'_sub : Set.range (B' j) ⊆ E' := Set.subset_iUnion (fun l => Set.range (B' l)) j
    have hBase_ins : (M j).IsBase (insert (x (cycSub j r)) (Set.range (B' j))) := by
      rw [hInsert_eq j]; exact hk j
    exact (hP j).contract_singleton_restrict (hA j).2 hfin₀ hcard₀
      (hE'_sub j) (hx_not_E' (cycSub j r)) hB'_sub hB'_fin hB'_card hBase_ins
  have hB'_Disj : Pairwise fun i₁ i₂ => Disjoint (Set.range (B' i₁)) (Set.range (B' i₂)) :=
    fun _ _ hne => (hDisj hne).mono (hB'_sub_A _) (hB'_sub_A _)
  have hB'_Ground : ∀ i l : Fin (n + 1), Set.range (B' l) ⊆ (M' i).E := by
    intro i l
    change Set.range (B' l) ⊆ E'
    exact Set.subset_iUnion (fun l => Set.range (B' l)) l
  obtain ⟨π_sub, hπ_sub⟩ :=
    ih B' M' (fun i => ⟨hB'_inj i, (hMinor i).2.1⟩) (fun i => (hMinor i).1) hB'_Ground hB'_Disj
  let π' : Fin (n + 1) → Equiv.Perm (Fin (r + 1)) := fun i => extendPermLast (π_sub i)
  let π : Fin (n + 1) → Equiv.Perm (Fin (r + 1)) := fun i => (π' i).trans (τ i)
  refine ⟨π, fun j => ?_⟩
  let w_sub : Fin r → α := fun s => B' (cycSub j s.1) (π_sub (cycSub j s.1) s)
  let w : Fin (r + 1) → α := fun t => A' (cycSub j t.1) (π' (cycSub j t.1) t)
  have hw_eq : (fun t : Fin (r + 1) => A (cycSub j t.1) (π (cycSub j t.1) t)) = w := rfl
  rw [hw_eq]
  have hw_cast : ∀ s : Fin r, w s.castSucc = w_sub s := by
    intro s
    dsimp [w, w_sub, B', π']
    rw [extendPermLast_castSucc]
  have hw_last : w (Fin.last r) = x (cycSub j r) := by
    dsimp [w, x, π']
    rw [extendPermLast_last]
  have hw_sub_E' : Set.range w_sub ⊆ E' := by
    rintro _ ⟨s, rfl⟩
    exact Set.mem_iUnion.mpr ⟨cycSub j s.1, π_sub (cycSub j s.1) s, rfl⟩
  have hw_range : Set.range w = insert (x (cycSub j r)) (Set.range w_sub) := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨t, rfl⟩
      by_cases ht : t = Fin.last r
      · subst ht; exact Or.inl hw_last
      · obtain ⟨s, rfl⟩ := Fin.eq_castSucc_of_ne_last ht
        exact Or.inr ⟨s, (hw_cast s).symm⟩
    · rintro (rfl | ⟨s, rfl⟩)
      · exact ⟨Fin.last r, hw_last⟩
      · exact ⟨s.castSucc, hw_cast s⟩
  refine ⟨?_, ?_⟩
  · intro t₁ t₂ heq
    by_cases h1 : t₁ = Fin.last r <;> by_cases h2 : t₂ = Fin.last r
    · rw [h1, h2]
    · subst h1
      obtain ⟨s₂, rfl⟩ := Fin.eq_castSucc_of_ne_last h2
      rw [hw_last, hw_cast] at heq
      exact (hx_not_E' (cycSub j r) (hw_sub_E' ⟨s₂, heq.symm⟩)).elim
    · subst h2
      obtain ⟨s₁, rfl⟩ := Fin.eq_castSucc_of_ne_last h1
      rw [hw_cast, hw_last] at heq
      exact (hx_not_E' (cycSub j r) (hw_sub_E' ⟨s₁, heq⟩)).elim
    · obtain ⟨s₁, rfl⟩ := Fin.eq_castSucc_of_ne_last h1
      obtain ⟨s₂, rfl⟩ := Fin.eq_castSucc_of_ne_last h2
      rw [hw_cast, hw_cast] at heq
      exact congrArg Fin.castSucc ((hπ_sub j).1 heq)
  · rw [hw_range]
    exact ((hMinor j).2.2 hw_sub_E').mp (hπ_sub j).2

/-- **Multi-Matroid All-Length Circulant Rectangular Rota Theorem for Paving Matroids**:
For every rank `r ≥ 3`, every cyclic length `m = n + 1 ≥ 1`, every family of `n + 1` pairwise
disjoint `r`-element row enumerations `A : Fin (n + 1) → Fin r → α`, and every `(n + 1)`-tuple of
rank-`r` paving matroids `M : Fin (n + 1) → Matroid α` (each containing all rows in its ground set
and having `A i` as a base of `M i`), there exist row permutations
`π : Fin (n + 1) → Equiv.Perm (Fin r)` such that for every `j : Fin (n + 1)`, the circulant
diagonal `r`-window `s ↦ A (cycSub j s.1) (π (cycSub j s.1) s)` is an injective base of `M j`.

For `m = n + 1 = r`, this recovers Geelen and Humphries (*SIAM J. Discrete Math.* 20 (2006),
1042–1045, Theorem 1.1) up to row permutation re-indexing and restriction to `⋃ i, Set.range (A i)`.
Its new content lies in arbitrary non-square cyclic lengths `m = n + 1` (in particular `m > r`),
realizing prescribed length-`r` circulant window supports `{j, j - 1, …, j - (r - 1)} mod m` across
`m` pairwise disjoint rows. -/
theorem multi_paving_circulant_band_rota {α : Type*} {r : ℕ} (hr : 3 ≤ r) (n : ℕ)
    (A : Fin (n + 1) → Fin r → α) (M : Fin (n + 1) → Matroid α)
    (hA : ∀ i : Fin (n + 1), Function.Injective (A i) ∧ (M i).IsBase (Set.range (A i)))
    (hP : ∀ i : Fin (n + 1), IsPaving (M i))
    (hGround : ∀ i l : Fin (n + 1), Set.range (A l) ⊆ (M i).E)
    (hDisj : Pairwise fun i₁ i₂ => Disjoint (Set.range (A i₁)) (Set.range (A i₂))) :
    ∃ π : Fin (n + 1) → Equiv.Perm (Fin r),
      ∀ j : Fin (n + 1),
        Function.Injective (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s)) ∧
        (M j).IsBase (Set.range (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s))) := by
  have hMain : ∀ d : ℕ,
      ∀ (A₀ : Fin (n + 1) → Fin (3 + d) → α) (M₀ : Fin (n + 1) → Matroid α),
        (∀ i : Fin (n + 1), Function.Injective (A₀ i) ∧ (M₀ i).IsBase (Set.range (A₀ i))) →
        (∀ i : Fin (n + 1), IsPaving (M₀ i)) →
        (∀ i l : Fin (n + 1), Set.range (A₀ l) ⊆ (M₀ i).E) →
        (Pairwise fun i₁ i₂ => Disjoint (Set.range (A₀ i₁)) (Set.range (A₀ i₂))) →
        ∃ π : Fin (n + 1) → Equiv.Perm (Fin (3 + d)),
          ∀ j : Fin (n + 1),
            Function.Injective (fun s : Fin (3 + d) => A₀ (cycSub j s.1) (π (cycSub j s.1) s)) ∧
            (M₀ j).IsBase
              (Set.range (fun s : Fin (3 + d) => A₀ (cycSub j s.1) (π (cycSub j s.1) s))) := by
    intro d
    induction d with
    | zero =>
      intro A₀ M₀ hA₀ hP₀ hG₀ hD₀
      exact multi_paving_rank3_circulant n A₀ M₀ hA₀ hP₀ hG₀ hD₀
    | succ d ih =>
      intro A₀ M₀ hA₀ hP₀ hG₀ hD₀
      exact inductive_paving_step (show 3 ≤ 3 + d by omega) ih A₀ M₀ hA₀ hP₀ hG₀ hD₀
  have hr_eq : 3 + (r - 3) = r := by omega
  revert A hA hGround hDisj
  rw [← hr_eq]
  intro A hA hGround hDisj
  exact hMain (r - 3) A M hA hP hGround hDisj

/-- **Single-Matroid All-Rank Disjoint Circulant Rectangular Rota Theorem for Paving Matroids**:
For every paving matroid `M : Matroid α`, every rank `r ≥ 1`, every `n : ℕ`, and every `n + 1`
pairwise disjoint injective `r`-element bases `A : Fin (n + 1) → Fin r → α` of `M`, `A` admits a
circulant `r`-band Rota decomposition in `M`. -/
theorem paving_disjoint_circulant_band_rota {α : Type*} {M : Matroid α} (hP : IsPaving M)
    {r : ℕ} (hr1 : 1 ≤ r) (n : ℕ) (A : Fin (n + 1) → Fin r → α)
    (hA : ∀ i : Fin (n + 1), Function.Injective (A i) ∧ M.IsBase (Set.range (A i)))
    (hDisj : Pairwise fun i₁ i₂ => Disjoint (Set.range (A i₁)) (Set.range (A i₂))) :
    ∃ π : Fin (n + 1) → Equiv.Perm (Fin r),
      ∀ j : Fin (n + 1),
        Function.Injective (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s)) ∧
        M.IsBase (Set.range (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s))) := by
  by_cases hr3 : r ≤ 3
  · exact circulant_rank_le3_rectangular_rota M hr1 hr3 n A hA
  · exact multi_paving_circulant_band_rota (by omega) n A (fun _ => M) hA (fun _ => hP)
      (fun _ l => (hA l).2.subset_ground) hDisj

end TruthMines.RotasBasisConjecture
