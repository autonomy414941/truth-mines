module

public import TruthMines.Core.Complexity.SubexponentialSAT.CoefficientTable

/-! Row-major finite measurement choices, using a centered integer
digit for every group/copy/mode triple. This is an exact bijection,
including the case of an empty exceptional-mode set. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset GroupLabel FiniteStackTM2.Structured BoundedLanguage.Expression RegisterBinary
open scoped Classical

def measurementDigit (D : ℕ) : MeasurementValue D≃Fin (2*D+1) where
  toFun x := ⟨(x.val+D).toNat,by
    obtain ⟨hl,hh⟩ := mem_Icc.mp x.prop
    omega⟩
  invFun i := ⟨(i.val : ℤ)-D,mem_Icc.mpr ⟨by omega,by have := i.isLt; omega⟩⟩
  left_inv x := by
    apply Subtype.ext
    obtain ⟨hl,hh⟩ := mem_Icc.mp x.prop
    change ((x.val+D).toNat : ℤ)-D=x.val
    omega
  right_inv i := by apply Fin.ext; simp

theorem measurementDigit_value (D : ℕ) (x : MeasurementValue D) :
    ((measurementDigit D x).val : ℤ)=x.val+D := by
  change ((x.val+D).toNat : ℤ)=x.val+D
  obtain ⟨hl,hh⟩ := mem_Icc.mp x.prop
  omega

theorem measurementDigit_residue (D : ℕ) (x : MeasurementValue D) :
    ((x.val+(D:ℤ) : ℤ) : ZMod (2*D+1)).val=(measurementDigit D x).val := by
  rw [← measurementDigit_value D x,Int.cast_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (measurementDigit D x).isLt]

noncomputable def anyPairEquiv (a b : ℕ) : Fin a×Fin b≃Fin (a*b) :=
  Equiv.ofBijective (fun i => addressedGroup i.1 i.2) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j h => Prod.ext (addressedGroup_inj (by have := i.2.isLt; omega) h).1
        (addressedGroup_inj (by have := i.2.isLt; omega) h).2,by simp⟩)

@[simp] theorem anyPairEquiv_apply {a b : ℕ} (i : Fin a) (j : Fin b) :
    anyPairEquiv a b (i,j)=addressedGroup i j := rfl

namespace MeasurementTable

variable {Q g b : ℕ}
local notation "D" => ((g*g)^Q)

noncomputable def modeEquiv (R : ℕ) : ↥(exceptionalModes (Fin g) Q R)≃Fin ((exceptionalModes (Fin g) Q R).card) :=
  (Fintype.equivFin _).trans (finCongr (Fintype.card_coe _))

noncomputable def index (R : ℕ) (a : Fin g) (c : Fin b) (m : ↥(exceptionalModes (Fin g) Q R)) :
    Fin ((g*b)*((exceptionalModes (Fin g) Q R).card)) :=
  addressedGroup (addressedGroup a c) (modeEquiv R m)

noncomputable def indexEquiv (R : ℕ) : (Fin g×Fin b)×↥(exceptionalModes (Fin g) Q R)≃Fin ((g*b)*((exceptionalModes (Fin g) Q R).card)) :=
  ((anyPairEquiv g b).prodCongr (modeEquiv R)).trans (anyPairEquiv (g*b) ((exceptionalModes (Fin g) Q R).card))

@[simp] theorem indexEquiv_apply (R : ℕ) (a : Fin g) (c : Fin b) (m : ↥(exceptionalModes (Fin g) Q R)) :
    indexEquiv R ((a,c),m)=index R a c m := rfl

theorem labelCard : Fintype.card (ArrayLabel (Fin Q) (Fin g))=D := by simp [ArrayLabel]

def measurementCast (x : MeasurementValue (Fintype.card (ArrayLabel (Fin Q) (Fin g)))) : MeasurementValue D :=
  ⟨x.val,by simpa [labelCard] using x.prop⟩

noncomputable def value (R : ℕ) (y : Fin g→GroupMeasurements (Fin g) Q b R) (z : Fin ((g*b)*((exceptionalModes (Fin g) Q R).card))) : ℕ :=
  let ((a,c),m) := (indexEquiv R).symm z
  (measurementDigit D (measurementCast (y a (c,m)))).val

theorem value_index (R : ℕ) (y : Fin g→GroupMeasurements (Fin g) Q b R)
    (a : Fin g) (c : Fin b) (m : ↥(exceptionalModes (Fin g) Q R)) :
    value R y (index R a c m)=(measurementDigit D (measurementCast (y a (c,m)))).val := by
  unfold value
  rw [← indexEquiv_apply R a c m,Equiv.symm_apply_apply]

theorem value_lt (R : ℕ) (y : Fin g→GroupMeasurements (Fin g) Q b R) (z : Fin ((g*b)*((exceptionalModes (Fin g) Q R).card))) :
    value R y z<2*D+1 := by
  unfold value
  split
  exact (measurementDigit D _).isLt

noncomputable def word (R : ℕ) (y : Fin g→GroupMeasurements (Fin g) Q b R) : List ℕ :=
  List.ofFn (value R y)

theorem word_length (R : ℕ) (y : Fin g→GroupMeasurements (Fin g) Q b R) :
    (word R y).length=(g*b)*((exceptionalModes (Fin g) Q R).card) := by simp [word]

theorem word_valid (R : ℕ) (y : Fin g→GroupMeasurements (Fin g) Q b R) :
    radixValid (2*D+1) (word R y) := by
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  exact value_lt R y i

theorem word_injective (R : ℕ) :
    Function.Injective (word (g:=g) (b:=b) (Q:=Q) R) := by
  intro y z h
  funext a j
  rcases j with ⟨c,m⟩
  let u := index R a c m
  have he := congrArg (fun xs : List ℕ => xs[u.val]?.getD 0) h
  have hv (y : Fin g→GroupMeasurements (Fin g) Q b R) :
      (word R y)[u.val]?.getD 0=value R y u := (ArraySpec.ofFn _).value u
  rw [hv,hv,value_index,value_index] at he
  have hD := (measurementDigit D).injective (Fin.ext he)
  exact Subtype.ext (congrArg (fun v : MeasurementValue D => v.val) hD)

theorem word_surjective (R : ℕ) (xs : List ℕ) (hLen : xs.length=(g*b)*((exceptionalModes (Fin g) Q R).card))
    (hValid : radixValid (2*D+1) xs) :
    ∃ y : Fin g→GroupMeasurements (Fin g) Q b R,word R y=xs := by
  let y : Fin g→GroupMeasurements (Fin g) Q b R := fun a (c,m) =>
    let j := index R a c m
    let v : Fin (2*D+1) := ⟨xs[j.val]'(by rw [hLen]; exact j.isLt),hValid _ (List.getElem_mem _)⟩
    let x := (measurementDigit D).symm v
    ⟨x.val,by simp⟩
  refine ⟨y,List.ext_getElem (by simp [word,hLen]) ?_⟩
  intro j hj hj'
  let z : Fin ((g*b)*((exceptionalModes (Fin g) Q R).card)) := ⟨j,by simpa [word] using hj⟩
  rcases hInv : (indexEquiv R).symm z with ⟨⟨a,c⟩,m⟩
  have hz : index R a c m=z := by
    -- Recover the address using the inverse equivalence.
    rw [← indexEquiv_apply]
    rw [← hInv,Equiv.apply_symm_apply]
  rw [show (word R y)[j]'hj=value R y z from by simp [word,z]]
  rw [← hz,value_index]
  unfold y
  have he : measurementCast (⟨((measurementDigit D).symm
        ⟨xs[(index R a c m).val]'(by rw [hLen]; exact (index R a c m).isLt),hValid _ (List.getElem_mem _)⟩).val,
        by simp⟩ :
        MeasurementValue (Fintype.card (ArrayLabel (Fin Q) (Fin g))))=
      (measurementDigit D).symm ⟨xs[(index R a c m).val]'(by rw [hLen]; exact (index R a c m).isLt),hValid _ (List.getElem_mem _)⟩ := rfl
  rw [he,Equiv.apply_symm_apply]
  change xs[(index R a c m).val]'_=xs[j]'hj'
  have hJ := congrArg Fin.val hz
  simp [hJ,z]

end MeasurementTable

end TruthMines.Core.Complexity.SubexponentialSAT
