module

public import TruthMines.Results.GenericCayleyOrderTwo.IntegralCritical
public import TruthMines.Results.GenericCayleyOrderTwo.FiniteCritical
import Mathlib.Data.Fintype.Card

/-! The known generic factor count as part of the full group-type
interpretation of the corrected-fold correspondence. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo
open TruthMines.Core.GroupTheory.FiniteAbelianTwoPrimary
open TruthMines.Core.GroupTheory.NaturalMultiples
open scoped Classical BigOperators

/-- Split the unrestricted finite divisor group by its degree. -/
def degreeSplitBinary (d : ℕ) : (Vertex d → ZMod 2) ≃ ZMod 2 × DegreeZero (ZMod 2) d where
  toFun x := (degree (ZMod 2) d x, ⟨x-Pi.single 0 (degree (ZMod 2) d x),by
    change degree (ZMod 2) d (x-Pi.single 0 (degree (ZMod 2) d x))=0
    rw [map_sub]
    have h (a : ZMod 2) : degree (ZMod 2) d (Pi.single 0 a)=a := by simp [degree]
    rw [h,sub_self]⟩)
  invFun p := p.2.val+Pi.single 0 p.1
  left_inv x := by change x-Pi.single 0 (degree (ZMod 2) d x)+_ = x; abel
  right_inv p := by
    have hp : degree (ZMod 2) d p.2.val=0 := p.2.property
    have hh (a : ZMod 2) : degree (ZMod 2) d (Pi.single 0 a)=a := by simp [degree]
    apply Prod.ext
    · change degree (ZMod 2) d (p.2.val+Pi.single 0 p.1)=p.1
      rw [map_add,hp,hh,zero_add]
    · apply Subtype.ext
      change p.2.val+Pi.single 0 p.1-Pi.single 0 (degree (ZMod 2) d (p.2.val+Pi.single 0 p.1))=p.2.val
      rw [map_add,hp,hh,zero_add,add_sub_cancel_right]

theorem degreeZero_binary_card (d : ℕ) : Nat.card (DegreeZero (ZMod 2) d)=2^(2^d-1) := by
  have h := Nat.card_congr (degreeSplitBinary d)
  rw [Nat.card_prod] at h
  have hz : Nat.card (ZMod 2)=2 := by simp
  have hv : Nat.card (Vertex d → ZMod 2)=2^(2^d) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun]
    simp [Vertex]
  rw [hz,hv] at h
  have hp : 2^(2^d) = 2*2^(2^d-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_pow d 2 (by decide : 0<2))]
    rw [pow_succ']
  rw [hp] at h
  exact (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h).symm

/-- Gao et al.'s generic mod-two count follows from the same elimination
used at arbitrary precision. It supplies the padding by order-two
factors in the full group-type correspondence. -/
theorem generic_binary_count (d : ℕ) (w : Vertex (d+1) → ℕ) (hw : generic w) (hc : connected w) :
    Nat.card (ModMultiple 2 (TwoPrimary (CriticalGroup w)))=2^(2^d-1) := by
  letI := critical_finite _ _ hc
  obtain ⟨e,he⟩ := exists_split _ _ hw
  obtain ⟨⟨q,_,_,hq⟩,hall⟩ := forward_precision d 0 w e he
  obtain ⟨_,⟨iso⟩⟩ := hall q hq
  have hzero : ringLaplacian (Residue 0) (fun y => 2*q y)=0 := by
    rw [ringLaplacian_twice,two_zero_bring (by decide : (2:Residue 0)=0),zero_mul]
  have hm : (ringIntoAugZero (0 : BRing (Residue 0) d) (map_zero _)).range=⊥ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      change ringIntoAugZero 0 _ y=0
      apply Subtype.ext
      exact zero_mul _
    · intro hx
      rw [AddSubgroup.mem_bot] at hx
      subst x
      exact ⟨0,map_zero _⟩
  let E := (primary_mod_equiv (A:=CriticalGroup w) 1).trans
    ((integral_critical_mod 0 w).trans (iso.trans
      ((augCokernel_laplacian (R:=Residue 0) (fun y => 2*q y)).symm.trans
        ((augCokernel_congr _ _ _ _ hzero).trans
          ((QuotientAddGroup.quotientAddEquivOfEq hm).trans
            (QuotientAddGroup.quotientBot.trans (coeffDegreeEquiv (Residue 0) d)))))))
  exact (Nat.card_congr E.toEquiv).trans (degreeZero_binary_card d)

end TruthMines.Results.GenericCayleyOrderTwo
