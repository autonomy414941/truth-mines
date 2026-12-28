module

public import TruthMines.Core.Complexity.SubexponentialSAT.RadixTrace

/-! Ternary bounded-weight enumeration realizes exactly the nested
support/subsupport sums, without first visiting all 3^D words. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped Classical
open Finset

def supportPairWord {D : ℕ} (H U : Finset (Fin D)) : List ℕ :=
  List.ofFn fun i => if i∈H then if i∈U then 2 else 1 else 0

@[simp] theorem supportPairWord_length {D : ℕ} (H U : Finset (Fin D)) :
    (supportPairWord H U).length=D := by simp [supportPairWord]

theorem supportPairWord_valid {D : ℕ} (H U : Finset (Fin D)) :
    radixValid 3 (supportPairWord H U) := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  by_cases h : i∈H <;> by_cases hu : i∈U <;> simp [h,hu]

theorem radixWeight_ofFn {D : ℕ} (f : Fin D→ℕ) :
    radixWeight (List.ofFn f)=∑ i : Fin D,digitWeight (f i) := by
  induction D with
  | zero => simp [radixWeight]
  | succ D ih => rw [List.ofFn_succ,radixWeight,Fin.sum_univ_succ,ih]

theorem supportPairWord_weight {D : ℕ} (H U : Finset (Fin D)) :
    radixWeight (supportPairWord H U)=H.card := by
  rw [supportPairWord,radixWeight_ofFn]
  have he (i : Fin D) : digitWeight (if i∈H then if i∈U then 2 else 1 else 0)=
      if i∈H then 1 else 0 := by
    by_cases h : i∈H <;> by_cases hu : i∈U <;> simp [h,hu,digitWeight]
  simp_rw [he]
  simp

theorem exists_supportPairWord {D : ℕ} {xs : List ℕ} (hl : xs.length=D) (hv : radixValid 3 xs) :
    ∃ H U : Finset (Fin D), U⊆H ∧ H.card=radixWeight xs ∧ supportPairWord H U=xs := by
  let f : Fin D→ℕ := fun i => xs[i.val]'(by rw [hl]; exact i.isLt)
  let H := univ.filter fun i : Fin D => f i≠0
  let U := univ.filter fun i : Fin D => f i=2
  have hsub : U⊆H := by intro i hi; simp [U,H] at hi ⊢; omega
  have he : supportPairWord H U=xs := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hi'
      have hiD : i<D := by simpa using hi
      have hf : f ⟨i,hiD⟩<3 := hv _ (List.getElem_mem hi')
      change xs[i]'hi'<3 at hf
      simp only [supportPairWord,List.getElem_ofFn]
      simp only [H,U,mem_filter,mem_univ,true_and,f]
      by_cases h0 : xs[i]'hi'=0 <;> by_cases h2 : xs[i]'hi'=2 <;> simp [h0,h2] ; omega
  exact ⟨H,U,hsub,by rw [← he,supportPairWord_weight],he⟩

def supportPairs (D R : ℕ) : Finset (Σ _ : Finset (Fin D), Finset (Fin D)) :=
  (univ.filter fun H : Finset (Fin D) => H.card≤R).sigma fun H => H.powerset

theorem supportPairs_card (D R : ℕ) : (supportPairs D R).card=smallSupportPairs (Fin D) R := by
  simp [supportPairs,smallSupportPairs,Finset.card_sigma]

theorem supportPairWord_image (D R : ℕ) :
    (supportPairs D R).image (fun p => supportPairWord p.1 p.2)=validRadixWords 3 D R := by
  ext xs
  constructor
  · intro h
    obtain ⟨⟨H,U⟩,hp,rfl⟩ := mem_image.mp h
    have hh : H.card≤R := by simpa [supportPairs] using (mem_sigma.mp hp).1
    exact mem_validRadixWords.mpr ⟨supportPairWord_valid H U,supportPairWord_length H U,
      by simpa [supportPairWord_weight] using hh⟩
  · intro h
    obtain ⟨hv,hl,hw⟩ := mem_validRadixWords.mp h
    obtain ⟨H,U,hsub,hh,he⟩ := exists_supportPairWord hl hv
    refine mem_image.mpr ⟨⟨H,U⟩,?_,he⟩
    simp [supportPairs,hsub,hh,hw]

theorem validRadixWords_ternary_card_le (D R : ℕ) :
    (validRadixWords 3 D R).card≤smallSupportPairs (Fin D) R := by
  rw [← supportPairWord_image,← supportPairs_card D R]
  exact card_image_le

end TruthMines.Core.Complexity.SubexponentialSAT
