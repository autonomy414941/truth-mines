module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterCountQuery

/-! Exact bitset pruning specification. Every output bit is decided
against the unchanged source family, and the finite-prefix
invariant records completed entries. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Sparsification Finset FiniteStackTM2.Structured

structure BitsPrefix {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (n : ℕ) (xs : List ℕ) : Prop where
  length : xs.length=(clauseBase m)^k
  bound : ∀ x∈xs, x≤1
  value : ∀ i<n, xs[i]?.getD 0=(if i∈familyCodes k F then 1 else 0)

theorem BitsPrefix.zero {m k : ℕ} (F : ClauseFamily (Fin m)) (xs : List ℕ)
    (hl : xs.length=(clauseBase m)^k) (hb : ∀ x∈xs, x≤1) : BitsPrefix k F 0 xs :=
  ⟨hl,hb,fun i hi => by omega⟩

theorem BitsPrefix.size {m k n : ℕ} {F : ClauseFamily (Fin m)} {xs : List ℕ} (h : BitsPrefix k F n xs) :
    (encodeCells xs).length≤2*((clauseBase m)^k) := by
  simpa [h.length] using encodeCells_length_le_of_all_le xs 1 h.bound

theorem BitsPrefix.setNext {m k n : ℕ} {F : ClauseFamily (Fin m)} {xs : List ℕ}
    (h : BitsPrefix k F n xs) (hn : n<xs.length) :
    BitsPrefix k F (n+1) (xs.set n (if n∈familyCodes k F then 1 else 0)) := by
  let v := if n∈familyCodes k F then 1 else 0
  have hv : v≤1 := by dsimp [v]; split <;> omega
  constructor
  · simpa using h.length
  · intro x hx
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
    have hi' : i<xs.length := by simpa using hi
    rw [List.getElem_set] at he
    by_cases hh : n=i
    · subst i
      have he' : v=x := by simpa [v] using he
      exact he' ▸ hv
    · have hh' : xs[i]'hi'=x := by simpa [hh] using he
      exact hh' ▸ h.bound _ (List.getElem_mem hi')
  · intro i hi
    have hi' : i<xs.length := by omega
    have hi'' : i<(xs.set n v).length := by simpa using hi'
    rw [List.getElem?_eq_getElem hi'',Option.getD_some,List.getElem_set]
    by_cases hh : n=i
    · simp [hh,v]
    · have he := h.value i (by omega)
      rw [List.getElem?_eq_getElem hi',Option.getD_some] at he
      simpa [hh] using he

theorem BitsPrefix.complete {m k : ℕ} {F : ClauseFamily (Fin m)} {xs : List ℕ}
    (h : BitsPrefix k F ((clauseBase m)^k) xs) : FamilyBits k F xs :=
  ⟨h.length,fun i hi => h.value i (h.length ▸ hi)⟩

theorem code_prune_iff {m k : ℕ} (F : ClauseFamily (Fin m)) (hw : ∀ D∈F, D.card≤k) (i : ℕ) :
    i∈familyCodes k (prune F) ↔ i∈familyCodes k F ∧
      (RegisterFamilyCount.eligibleClauses k F false i 0).card=0 := by
  rw [RegisterFamilyCount.eligibleClauses_strict]
  constructor
  · intro hi
    obtain ⟨D,hD,hcode⟩ := mem_image.mp hi
    have hd := mem_filter.mp hD
    refine ⟨mem_image.mpr ⟨D,hd.1,hcode⟩,?_⟩
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro E hE
    have he := mem_filter.mp hE
    rw [← hcode,decodeClause_clauseCode (hw D hd.1)] at he
    exact hd.2 ⟨E,he.1,he.2⟩
  · rintro ⟨hi,hno⟩
    obtain ⟨D,hD,hcode⟩ := mem_image.mp hi
    refine mem_image.mpr ⟨D,mem_filter.mpr ⟨hD,?_⟩,hcode⟩
    rintro ⟨E,hE,he⟩
    have hmem : E∈F.filter (· ⊂ decodeClause m k i) := by
      rw [mem_filter,← hcode,decodeClause_clauseCode (hw D hD)]
      exact ⟨hE,he⟩
    rw [card_eq_zero] at hno
    rw [hno] at hmem
    exact notMem_empty _ hmem

end TruthMines.Core.Complexity.SubexponentialSAT
