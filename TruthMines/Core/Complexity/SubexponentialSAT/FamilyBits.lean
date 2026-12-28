module

public import TruthMines.Core.Complexity.SubexponentialSAT.ClauseEncoding
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterArrayOps

/-! Canonical finite bitsets of fixed-width clause families. The
representation includes the empty clause and deduplicates repeated
clauses exactly. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Sparsification Finset FiniteStackTM2.Structured

def familyCodes {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) : Finset ℕ :=
  F.image (clauseCode k)

structure FamilyBits {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (xs : List ℕ) : Prop where
  length : xs.length=(clauseBase m)^k
  value : ∀ i<xs.length, xs[i]?.getD 0=(if i∈familyCodes k F then 1 else 0)

theorem FamilyBits.empty (m k : ℕ) :
    FamilyBits k (∅ : ClauseFamily (Fin m)) (List.replicate ((clauseBase m)^k) 0) := by
  constructor
  · simp
  · intro i hi
    simp [List.getElem?_eq_getElem hi,familyCodes]

theorem FamilyBits.all_le {m k : ℕ} {F : ClauseFamily (Fin m)} {xs : List ℕ}
    (h : FamilyBits k F xs) : ∀ n∈xs, n≤1 := by
  intro n hn
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hn
  have hv := h.value i hi
  rw [List.getElem?_eq_getElem hi,Option.getD_some,he] at hv
  rw [hv]
  split <;> omega

theorem FamilyBits.size {m k : ℕ} {F : ClauseFamily (Fin m)} {xs : List ℕ}
    (h : FamilyBits k F xs) :
    (encodeCells xs).length≤2*((clauseBase m)^k) := by
  have he := encodeCells_length_le_of_all_le xs 1 h.all_le
  simpa [h.length] using he

theorem FamilyBits.insert {m k : ℕ} {F : ClauseFamily (Fin m)} {xs : List ℕ}
    (h : FamilyBits k F xs) (c : Finset (Fin m)) (hc : c.card≤k) :
    FamilyBits k (insert c F) (xs.set (clauseCode k c) 1) := by
  have hidx : clauseCode k c<xs.length := by rw [h.length]; exact clauseCode_bound hc
  constructor
  · simpa using h.length
  · intro i hi
    have hi' : i<xs.length := by simpa using hi
    rw [List.getElem?_eq_getElem hi,Option.getD_some,List.getElem_set]
    have he : familyCodes k (Insert.insert c F)=Insert.insert (clauseCode k c) (familyCodes k F) := by
      simp [familyCodes]
    rw [he]
    by_cases hh : clauseCode k c=i
    · simp [hh]
    · have hv := h.value i hi'
      rw [List.getElem?_eq_getElem hi',Option.getD_some] at hv
      simpa [hh,Ne.symm hh] using hv

theorem FamilyBits.read_iff {m k : ℕ} {F : ClauseFamily (Fin m)} {xs : List ℕ}
    (h : FamilyBits k F xs) (hw : ∀ c∈F, c.card≤k) (z : ℕ) (hz : z<xs.length) :
    xs[z]?.getD 0=1 ↔ ∃ c∈F, clauseCode k c=z ∧ decodeClause m k z=c := by
  rw [h.value z hz]
  constructor
  · intro he
    have hm : z∈familyCodes k F := by
      by_contra hn; simp [hn] at he
    obtain ⟨c,hc,hcode⟩ := mem_image.mp hm
    exact ⟨c,hc,hcode,by rw [← hcode,decodeClause_clauseCode (hw c hc)]⟩
  · rintro ⟨c,hc,hcode,_⟩
    simp [show z∈familyCodes k F from mem_image.mpr ⟨c,hc,hcode⟩]

end TruthMines.Core.Complexity.SubexponentialSAT
