module

public import TruthMines.Core.Complexity.SubexponentialSAT.DenseFamily
public import TruthMines.Core.Complexity.SubexponentialSAT.DenseRenaming
public import TruthMines.Core.Complexity.SubexponentialSAT.ClauseEncoding

/-! The terminal state of the actual dense-label routine supplies the
exact native labeling, including the exact support cardinality. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open CookLevin Sparsification Finset
open FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- The span arrays at the output of the parser are kept unchanged by
dense renaming. -/
structure NativeLayout (a : RegisterDense.Arrays A) (M : Registers S A) (φ : CNF) : Prop where
  raw : M.array (a 0) = (encodeCNF φ).map tokenCode
  starts : M.array (a 1) = (occurrenceRecords φ).map (fun p => p.1.start)
  lengths : M.array (a 2) = (occurrenceRecords φ).map (fun p => p.1.length)

omit [DecidableEq S] [DecidableEq A] in
theorem NativeLayout.nameAt {a : RegisterDense.Arrays A} {M : Registers S A} {φ : CNF}
    (h : NativeLayout a M φ) (i : Occurrence φ) :
    RegisterDense.nameAt a M i.val =
      RegisterSlice.span ((encodeCNF φ).map tokenCode)
        (occurrence φ i).1.start (occurrence φ i).1.length := by
  unfold RegisterDense.nameAt RegisterDense.startAt RegisterDense.lengthAt occurrence
  rw [h.raw,h.starts,h.lengths]
  simp

omit [DecidableEq S] [DecidableEq A] in
theorem NativeLayout.nameAt_eq_iff {a : RegisterDense.Arrays A} {M : Registers S A} {φ : CNF}
    (h : NativeLayout a M φ) (i j : Occurrence φ) :
    RegisterDense.nameAt a M i.val = RegisterDense.nameAt a M j.val ↔
      (occurrence φ i).2.var = (occurrence φ j).2.var := by
  rw [h.nameAt i,h.nameAt j]
  have hm (i : Occurrence φ) : occurrence φ i ∈ formulaSpans φ 0 0 := by
    have hh : occurrence φ i ∈ occurrenceRecords φ := List.getElem_mem i.isLt
    simpa [occurrenceRecords] using hh
  exact span_name_eq_iff φ _ _ (hm i) (hm j)

omit [DecidableEq S] [DecidableEq A] in
def NativeLayout.labeling {a : RegisterDense.Arrays A} {M : Registers S A} {φ : CNF} {d : ℕ}
    (h : NativeLayout a M φ) (hp : RegisterDense.DensePrefix a M (occurrenceRecords φ).length d) :
    Labeling φ d where
  label i := ⟨RegisterDense.labelAt a M i.val,hp.range i.val i.isLt⟩
  equal_iff i j := by
    rw [Fin.ext_iff,hp.relation i.val i.isLt j.val j.isLt,h.nameAt_eq_iff i j]
  onto v := by
    obtain ⟨i,hi,hv⟩ := hp.occupied v.val v.isLt
    exact ⟨⟨i,hi⟩,Fin.ext hv⟩

omit [DecidableEq S] [DecidableEq A] in
theorem NativeLayout.denseCard {a : RegisterDense.Arrays A} {M : Registers S A} {φ : CNF} {d : ℕ}
    (h : NativeLayout a M φ) (hp : RegisterDense.DensePrefix a M (occurrenceRecords φ).length d) :
    d = (usedVariables φ).card := (h.labeling hp).card_eq

/-- Arithmetic coding of a signed dense literal. The same ordering is
used by the actual clause bitset. -/
def signedIndex (d : ℕ) : (Fin d × Bool) ≃ Fin (2*d) where
  toFun p := ⟨2*p.1.val+p.2.toNat,by
    have h := p.1.isLt
    cases p.2 <;> simp_all; omega⟩
  invFun i := (⟨i.val/2,by have h := i.isLt; omega⟩, i.val%2 = 1)
  left_inv p := by
    rcases p with ⟨i,b⟩
    cases b <;> simp
    apply Fin.ext
    change (2*i.val+1)/2 = i.val
    omega
  right_inv i := by
    apply Fin.ext
    change 2*(i.val/2)+Bool.toNat (decide (i.val%2 = 1)) = i.val
    by_cases h : i.val%2=1 <;> simp [h] <;> omega

@[simp] theorem signedIndex_val (d : ℕ) (p : Fin d × Bool) :
    (signedIndex d p).val = 2*p.1.val+p.2.toNat := rfl

noncomputable def Labeling.indexedFamily {φ : CNF} {d : ℕ} (L : Labeling φ d) :
    ClauseFamily (Fin (2*d)) := L.family.image (fun c => c.map (signedIndex d).toEmbedding)

theorem Labeling.indexedFamily_width {φ : CNF} {d k : ℕ} (L : Labeling φ d)
    (hw : ∀ c ∈ φ, c.length ≤ k) : ∀ C ∈ L.indexedFamily, C.card ≤ k := by
  intro C hC
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hC
  rw [card_map]
  exact L.family_width hw D hD

end TruthMines.Core.Complexity.SubexponentialSAT

