module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterFamilyCountLoop

/-! The exact finite-prefix semantics of adding all petals of a
selected flower. The source clause family is fixed throughout. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset Sparsification

theorem positionalDigits_zero (b k : ℕ) : positionalDigits b k 0=List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [positionalDigits,List.replicate_succ,ih]

@[simp] theorem decodeClause_zero (m k : ℕ) : decodeClause m k 0=∅ := by
  ext i
  simp [decodeClause,positionalDigits_zero]

def petalsPrefix {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (j z n : ℕ) :
    ClauseFamily (Fin m) :=
  ((flowerClauses F j (decodeClause m k z)).filter (fun c => clauseCode k c < n)).image
    (fun c => c \ decodeClause m k z)

def addedPrefix {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (j z n : ℕ) : ClauseFamily (Fin m) :=
  F∪petalsPrefix k F j z n

@[simp] theorem addedPrefix_zero {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (j z : ℕ) :
    addedPrefix k F j z 0=F := by simp [addedPrefix,petalsPrefix]

theorem addedPrefix_succ {m : ℕ} (k : ℕ) (F : ClauseFamily (Fin m)) (hw : ∀ c∈F, c.card≤k)
    (j z i : ℕ) :
    addedPrefix k F j z (i+1)=
      if RegisterFamilyCount.eligible k F true z j i then
        insert (decodeClause m k i \ decodeClause m k z) (addedPrefix k F j z i)
      else addedPrefix k F j z i := by
  unfold addedPrefix petalsPrefix
  let G := flowerClauses F j (decodeClause m k z)
  have hG : ∀ c∈G, c.card≤k := fun c hc => hw c (mem_filter.mp hc).1
  have he : RegisterFamilyCount.eligible k F true z j i ↔
      ∃ c∈G, clauseCode k c=i := by
    unfold RegisterFamilyCount.eligible familyCodes
    change (i ∈ F.image (clauseCode k) ∧ (decodeClause m k i).card=j ∧
      decodeClause m k z ⊆ decodeClause m k i) ↔ ∃ c∈G, clauseCode k c=i
    constructor
    · rintro ⟨hi,hcard,hsub⟩
      obtain ⟨c,hc,hci⟩ := mem_image.mp hi
      refine ⟨c,mem_filter.mpr ⟨hc,?_⟩,hci⟩
      rw [← hci,decodeClause_clauseCode (hw c hc)] at hcard hsub
      exact ⟨hcard,hsub⟩
    · rintro ⟨c,hc,rfl⟩
      have he := mem_filter.mp hc
      exact ⟨mem_image.mpr ⟨c,he.1,rfl⟩,by simpa [decodeClause_clauseCode (hw c he.1)] using he.2⟩
  by_cases hp : RegisterFamilyCount.eligible k F true z j i
  · obtain ⟨c,hc,hci⟩ := he.mp hp
    have hfilter : G.filter (fun d => clauseCode k d < i+1)=insert c (G.filter (fun d => clauseCode k d < i)) := by
      ext d
      simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨hd,hdi⟩
        by_cases hlt : clauseCode k d < i
        · exact Or.inr ⟨hd,hlt⟩
        · exact Or.inl (clauseCode_injective_on (hG d hd) (hG c hc) (by omega))
      · rintro (rfl|⟨hd,hdi⟩)
        · exact ⟨hc,by omega⟩
        · exact ⟨hd,by omega⟩
    rw [show flowerClauses F j (decodeClause m k z)=G from rfl,hfilter,image_insert,ite_eq_left hp]
    rw [← hci,decodeClause_clauseCode (hG c hc),union_insert]
  · have hfilter : G.filter (fun d => clauseCode k d < i+1)=G.filter (fun d => clauseCode k d < i) := by
      ext d
      simp only [mem_filter]
      constructor
      · rintro ⟨hd,hdi⟩
        by_cases hlt : clauseCode k d < i
        · exact ⟨hd,hlt⟩
        · exact False.elim (hp (he.mpr ⟨d,hd,by omega⟩))
      · rintro ⟨hd,hdi⟩
        exact ⟨hd,by omega⟩
    rw [show flowerClauses F j (decodeClause m k z)=G from rfl,hfilter,ite_eq_right hp]

theorem addedPrefix_full {m : ℕ} {k : ℕ} {F : ClauseFamily (Fin m)} {threshold : ℕ→ℕ}
    (hw : ∀ c∈F, c.card≤k) (w : Flower F threshold) (z : ℕ)
    (hh : w.heart=decodeClause m k z) :
    addedPrefix k F w.j z ((clauseBase m)^k)=F∪w.petals := by
  unfold addedPrefix petalsPrefix Flower.petals
  rw [hh]
  congr 2
  ext c
  simp only [mem_filter]
  exact ⟨And.left,fun hc => ⟨hc,clauseCode_bound (hw c (mem_filter.mp hc).1)⟩⟩

end TruthMines.Core.Complexity.SubexponentialSAT
