module

public import TruthMines.Core.Complexity.SubexponentialSAT.LeafMeasurementEval

/-! Decoding the exact shifted measurement digits used by the machine.
The enumeration has all and only the original measurement tuples. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset Sparsification
open scoped BigOperators Polynomial Classical

noncomputable def measureWordSize (g Q b R : ℕ) : ℕ := (g*b)*((exceptionalModes (Fin g) Q R).card)
def measureRadix (g Q : ℕ) : ℕ := 2*((g*g)^Q)+1

noncomputable def decodeMeasurement {g Q b : ℕ} (R : ℕ) (xs : List ℕ) : Fin g→GroupMeasurements (Fin g) Q b R :=
  if h : ∃ y : Fin g→GroupMeasurements (Fin g) Q b R,MeasurementTable.word R y=xs then Classical.choose h
  else fun _ _ => ⟨0,by simp; positivity⟩

theorem decodeMeasurement_word {g Q b : ℕ} (R : ℕ) (y : Fin g→GroupMeasurements (Fin g) Q b R) :
    decodeMeasurement R (MeasurementTable.word R y)=y := by
  unfold decodeMeasurement
  have h : ∃ z : Fin g→GroupMeasurements (Fin g) Q b R,MeasurementTable.word R z=MeasurementTable.word R y := ⟨y,rfl⟩
  rw [dite_eq_left h]
  exact MeasurementTable.word_injective R (Classical.choose_spec h)

theorem word_decodeMeasurement {g Q b : ℕ} (R : ℕ) (xs : List ℕ) (hl : xs.length=measureWordSize g Q b R)
    (hv : radixValid (measureRadix g Q) xs) : MeasurementTable.word R (decodeMeasurement R xs : Fin g→GroupMeasurements (Fin g) Q b R)=xs := by
  have h := MeasurementTable.word_surjective (g:=g) (Q:=Q) (b:=b) R xs hl hv
  unfold decodeMeasurement
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem measurementWords_eq {g Q b : ℕ} (R : ℕ) :
    (univ.image (MeasurementTable.word (g:=g) (Q:=Q) (b:=b) R) : Finset (List ℕ))=
      validRadixWords (measureRadix g Q) (measureWordSize g Q b R) (measureWordSize g Q b R) := by
  ext xs
  constructor
  · intro h
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    exact mem_validRadixWords.mpr ⟨MeasurementTable.word_valid R y,MeasurementTable.word_length R y,
      (radixWeight_le_length _).trans_eq (MeasurementTable.word_length R y)⟩
  · intro h
    obtain ⟨hv,hl,_⟩ := mem_validRadixWords.mp h
    exact mem_image.mpr ⟨decodeMeasurement R xs,mem_univ _,word_decodeMeasurement R xs hl hv⟩

structure SupportSpec {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) where
  t : Fin Q
  H : Finset (Fin d)
  U : Finset (Fin d)
  sub : U⊆H

noncomputable def SupportSpec.measureSpec {d k Q g b R : ℕ} {C : Context d k Q g b} (F : SupportSpec C R) (xs : List ℕ) :
    MeasurementSpec C R := ⟨F.t,F.H,F.U,F.sub,decodeMeasurement R xs⟩

noncomputable def measurementWordContribution {d k Q g b R : ℕ} {C : Context d k Q g b} (F : SupportSpec C R)
    (p : ℕ) (xs : List ℕ) : Polynomial (ZMod p) :=
  measurementContribution (F.measureSpec xs) p

theorem measurementWordContribution_sum {d k Q g b R p : ℕ} {C : Context d k Q g b} (F : SupportSpec C R) :
    (∑ xs∈validRadixWords (measureRadix g Q) (measureWordSize g Q b R) (measureWordSize g Q b R),
        measurementWordContribution F p xs)=ringGroupedSum (S:=ZMod p) (familyIncidences C.G) C.L R F.t F.H F.U := by
  rw [←measurementWords_eq (g:=g) (Q:=Q) (b:=b) R,sum_image]
  · unfold ringGroupedSum
    apply sum_congr rfl
    intro y _
    unfold measurementWordContribution measurementContribution groupContribution SupportSpec.measureSpec MeasurementSpec.groupSpec
    dsimp only
    rw [decodeMeasurement_word]
    apply prod_congr rfl
    intro a _
    apply sum_congr (by ext x; simp)
    intro x _
    rfl
  · exact fun x _ y _ he => MeasurementTable.word_injective R he

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
