module

public import TruthMines.Core.Complexity.SubexponentialSAT.LayoutRate
public import Mathlib.Data.Nat.Bitwise

/-! Explicit native binary index codes for the seed search. The
balancing argument is independent of the choice of color names;
here color digits are genuine binary natural residues. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped Classical
open Finset

def binaryIndex (d : ℕ) (n : Fin (2^d)) : Fin d→ZMod 2 :=
  fun i => ((n.val/2^i.val)%2 : ℕ)

theorem binaryIndex_injective (d : ℕ) : Function.Injective (binaryIndex d) := by
  intro n m h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<d
  · have he := congrArg ZMod.val (congrFun h ⟨i,hi⟩)
    simp only [binaryIndex,ZMod.val_natCast,Nat.mod_mod] at he
    simp [Nat.testBit_eq_decide_div_mod_eq,he]
  · have hd : d ≤ i := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0<2) hd
    rw [Nat.testBit_lt_two_pow (n.isLt.trans_le hp),Nat.testBit_lt_two_pow (m.isLt.trans_le hp)]

noncomputable def binaryIndexEquiv (d : ℕ) : Fin (2^d) ≃ (Fin d→ZMod 2) :=
  Equiv.ofBijective (binaryIndex d) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨binaryIndex_injective d,by simp⟩)

noncomputable def nativeCode (n d : ℕ) (h : n≤2^d) : Fin n ↪ (Fin d→ZMod 2) :=
  (Fin.castLEEmb h).trans (binaryIndexEquiv d).toEmbedding

@[simp] theorem nativeCode_apply (n d : ℕ) (h : n≤2^d) (v : Fin n) (i : Fin d) :
    nativeCode n d h v i=((v.val/2^i.val)%2 : ℕ) := rfl

noncomputable def explicitColorSchedule {Q s d : ℕ} (seed : BinaryScheduleSeed Q s d)
    (x : Fin d→ZMod 2) : Fin Q→Fin (2^s) :=
  fun t => (binaryIndexEquiv s).symm (binarySchedule seed x t)

noncomputable def colorPerm (s : ℕ) : Fin (2^s) ≃ Fin (2^s) :=
  (binaryColors s).symm.trans (binaryIndexEquiv s).symm

theorem explicitColor_eq {Q s d : ℕ} (seed : BinaryScheduleSeed Q s d) (x : Fin d→ZMod 2) (t : Fin Q) :
    explicitColorSchedule seed x t=colorPerm s (colorSchedule seed x t) := by
  simp [explicitColorSchedule,colorSchedule,colorPerm]

theorem bucketSize_relabel {X A B : Type} [Fintype X] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (f : X→A) (b : B) :
    bucketSize (fun x => e (f x)) b=bucketSize f (e.symm b) := by
  have he : (univ.filter fun x : X => e (f x)=b)=(univ.filter fun x : X => f x=e.symm b) := by
    ext x
    simp [Equiv.eq_symm_apply]
  rw [bucketSize_eq_card,bucketSize_eq_card,he]

noncomputable def pairedColorPerm (Q s : ℕ) :
    ArrayLabel (Fin Q) (Fin (2^s)) ≃ ArrayLabel (Fin Q) (Fin (2^s)) where
  toFun a t := (colorPerm s (a t).1,colorPerm s (a t).2)
  invFun a t := ((colorPerm s).symm (a t).1,(colorPerm s).symm (a t).2)
  left_inv a := by funext t; simp
  right_inv a := by funext t; simp

variable {V E I : Type} [Fintype V] [Fintype E] [Fintype I] [DecidableEq V] [DecidableEq E]

omit [Fintype E] in
/-- The polynomial-size seed family contains an acceptable schedule
with the actual binary-digit color labels, not merely some arbitrary
noncomputable naming of the groups. -/
theorem exists_balanced_explicit_schedules {Q s dv de kv ke : ℕ} (hQ : 0<Q)
    (hI : 0<Fintype.card I) (hV : 0<Fintype.card V)
    (vCode : V ↪ (Fin dv→ZMod 2)) (eCode : E ↪ (Fin de→ZMod 2))
    (var : I→V) (factor : I→E)
    (hv : ∀ v,(univ.filter fun i : I => var i=v).card≤kv)
    (he : ∀ e,(univ.filter fun i : I => factor i=e).card≤ke)
    (hM : (kv+ke+1)*Fintype.card (ArrayLabel (Fin Q) (Fin (2^s)))^2≤Fintype.card I)
    (hN : (kv+ke+1)*Q*(2^s)^2≤Fintype.card V) :
    ∃ z : BinaryScheduleSeed Q s dv × BinaryScheduleSeed Q s de,
      (∀ a : ArrayLabel (Fin Q) (Fin (2^s)),bucketSize
        (fun i t => (explicitColorSchedule z.1 (vCode (var i)) t,
          explicitColorSchedule z.2 (eCode (factor i)) t)) a ≤
        2*(Fintype.card I : ℝ)/Fintype.card (ArrayLabel (Fin Q) (Fin (2^s)))) ∧
      ∀ t : Fin Q,∀ g : Fin (2^s),bucketSize (fun v => explicitColorSchedule z.1 (vCode v) t) g≤
        2*(Fintype.card V : ℝ)/(2:ℝ)^s := by
  obtain ⟨z,hz,hg⟩ := exists_balanced_binary_schedules hQ hI hV vCode eCode var factor hv he hM hN
  refine ⟨z,?_,?_⟩
  · intro a
    simp_rw [explicitColor_eq]
    change bucketSize (fun i => pairedColorPerm Q s (pairedSchedule vCode eCode var factor z i)) a≤_
    rw [bucketSize_relabel]
    exact hz _
  · intro t g
    simp_rw [explicitColor_eq]
    rw [bucketSize_relabel]
    exact hg t _

end TruthMines.Core.Complexity.SubexponentialSAT
