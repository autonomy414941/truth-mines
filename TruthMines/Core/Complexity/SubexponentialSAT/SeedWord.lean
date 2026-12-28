module

public import TruthMines.Core.Complexity.SubexponentialSAT.ScheduleTable
public import TruthMines.Core.Complexity.SubexponentialSAT.ExpressionRadixFramed

/-! Every pair of binary linear-coloring matrices appears among the
ordinary binary words of the corresponding runtime length. The
indices here agree exactly with the table evaluator's row strides. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset
open scoped Classical

def seedIndex {Q s w : ℕ} (t : Fin Q) (j : Fin s) (l : Fin w) : Fin (Q*(s*w)) :=
  finProdFinEquiv (t,finProdFinEquiv (j,l))

theorem seedIndex_val {Q s w : ℕ} (t : Fin Q) (j : Fin s) (l : Fin w) :
    (seedIndex t j l).val=t.val*(s*w)+j.val*w+l.val := by
  simp [seedIndex,finProdFinEquiv]
  ring

def seedWord {Q s w : ℕ} (z : BinaryScheduleSeed Q s w) : List ℕ :=
  List.ofFn fun i : Fin (Q*(s*w)) =>
    let a := finProdFinEquiv.symm i
    let b := finProdFinEquiv.symm a.2
    (z a.1 b.1 b.2).val

theorem seedWord_length {Q s w : ℕ} (z : BinaryScheduleSeed Q s w) :
    (seedWord z).length=Q*(s*w) := by simp [seedWord]

theorem seedWord_valid {Q s w : ℕ} (z : BinaryScheduleSeed Q s w) : radixValid 2 (seedWord z) := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact ZMod.val_lt _

theorem seedWord_at {Q s w : ℕ} (z : BinaryScheduleSeed Q s w) (t : Fin Q) (j : Fin s) (l : Fin w) :
    (seedWord z)[t.val*(s*w)+j.val*w+l.val]?.getD 0=(z t j l).val := by
  rw [← seedIndex_val t j l]
  have hi : (seedIndex t j l).val<(seedWord z).length := by rw [seedWord_length]; exact (seedIndex t j l).isLt
  rw [List.getElem?_eq_getElem hi,Option.getD_some]
  simp only [seedWord,List.getElem_ofFn]
  have he : (⟨(seedIndex t j l).val,by exact (seedIndex t j l).isLt⟩ : Fin (Q*(s*w)))=seedIndex t j l := rfl
  rw [he]
  simp [seedIndex]

def readSeed (Q s w base : ℕ) (xs : List ℕ) : BinaryScheduleSeed Q s w :=
  fun t j l => (xs[base+t.val*(s*w)+j.val*w+l.val]?.getD 0 : ℕ)

theorem readSeed_at {Q s w base : ℕ} {xs : List ℕ} (hL : base+Q*(s*w)≤xs.length)
    (hV : radixValid 2 xs) (t : Fin Q) (j : Fin s) (l : Fin w) :
    (readSeed Q s w base xs t j l).val=xs[base+t.val*(s*w)+j.val*w+l.val]?.getD 0 := by
  have hi := (seedIndex t j l).isLt
  rw [seedIndex_val] at hi
  have hidx : base+t.val*(s*w)+j.val*w+l.val<xs.length := by omega
  rw [readSeed,ZMod.val_natCast,List.getElem?_eq_getElem hidx,Option.getD_some]
  exact Nat.mod_eq_of_lt (hV _ (List.getElem_mem hidx))

def seedPairWord {Q s dv de : ℕ} (z : BinaryScheduleSeed Q s dv × BinaryScheduleSeed Q s de) : List ℕ :=
  seedWord z.1++seedWord z.2

def seedPairLength (Q s dv de : ℕ) : ℕ := Q*(s*dv)+Q*(s*de)

theorem seedPairWord_length {Q s dv de : ℕ} (z : BinaryScheduleSeed Q s dv × BinaryScheduleSeed Q s de) :
    (seedPairWord z).length=seedPairLength Q s dv de := by simp [seedPairWord,seedPairLength,seedWord_length]

theorem seedPairWord_valid {Q s dv de : ℕ} (z : BinaryScheduleSeed Q s dv × BinaryScheduleSeed Q s de) :
    radixValid 2 (seedPairWord z) := by
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact seedWord_valid z.1 x h
  · exact seedWord_valid z.2 x h

def readSeedPair (Q s dv de : ℕ) (xs : List ℕ) : BinaryScheduleSeed Q s dv × BinaryScheduleSeed Q s de :=
  (readSeed Q s dv 0 xs,readSeed Q s de (Q*(s*dv)) xs)

theorem readSeedPair_word {Q s dv de : ℕ} (z : BinaryScheduleSeed Q s dv × BinaryScheduleSeed Q s de) :
    readSeedPair Q s dv de (seedPairWord z)=z := by
  apply Prod.ext
  · funext t j l
    have hi := (seedIndex t j l).isLt
    rw [seedIndex_val] at hi
    have hlt : t.val*(s*dv)+j.val*dv+l.val<(seedWord z.1).length := by rw [seedWord_length]; exact hi
    apply ZMod.val_injective 2
    simp only [readSeedPair,readSeed,Nat.zero_add,ZMod.val_natCast,seedPairWord,List.getElem?_append_left hlt,seedWord_at]
    exact Nat.mod_eq_of_lt (ZMod.val_lt _)
  · funext t j l
    have hlt : (seedWord z.1).length≤Q*(s*dv)+t.val*(s*de)+j.val*de+l.val := by rw [seedWord_length]; omega
    apply ZMod.val_injective 2
    simp only [readSeedPair,readSeed,ZMod.val_natCast,seedPairWord,List.getElem?_append_right hlt,seedWord_length]
    rw [show Q*(s*dv)+t.val*(s*de)+j.val*de+l.val-Q*(s*dv)=t.val*(s*de)+j.val*de+l.val by omega,seedWord_at]
    exact Nat.mod_eq_of_lt (ZMod.val_lt _)

theorem seedPairWord_mem {Q s dv de : ℕ} (z : BinaryScheduleSeed Q s dv × BinaryScheduleSeed Q s de) :
    seedPairWord z∈validRadixWords 2 (seedPairLength Q s dv de) (seedPairLength Q s dv de) :=
  mem_validRadixWords.mpr ⟨seedPairWord_valid z,seedPairWord_length z,
    (radixWeight_le_length _).trans_eq (seedPairWord_length z)⟩

theorem seedSearch_card_le (Q s dv de d n : ℕ) (hd : 2^dv≤2*(d+1)) (hn : 2^de≤2*(n+1)) :
    (validRadixWords 2 (seedPairLength Q s dv de) (seedPairLength Q s dv de)).card≤
      (2*(d+1))^(Q*s)*(2*(n+1))^(Q*s) := by
  apply (validRadixWords_card_le _ _ _).trans
  unfold seedPairLength
  rw [pow_add,show Q*(s*dv)=dv*(Q*s) by ring,show Q*(s*de)=de*(Q*s) by ring,pow_mul 2 dv (Q*s),pow_mul 2 de (Q*s)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hd _) (Nat.pow_le_pow_left hn _)

end TruthMines.Core.Complexity.SubexponentialSAT
