module

public import TruthMines.Results.StabilizerBarrier.Frame

/-!
# Binary centralizers and propagation of signed eigenvalues
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

namespace Frame

variable (F : Frame Ω l)

def binary (p : Label l → Prop) (hp : p 0)
    (hadd : ∀ a b, p a → p b → p (a+b)) : Submodule Bit (Label l) where
  carrier := {a | p a}
  zero_mem' := hp
  add_mem' := hadd _ _
  smul_mem' c a ha := by
    have h : c = 0 ∨ c = 1 := by
      have := ZMod.val_lt c
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ this) with hc|hc
      · left
        apply ZMod.val_injective 2
        rw [ZMod.val_zero]
        omega
      · right
        apply ZMod.val_injective 2
        rw [ZMod.val_one]
        exact hc
    change p (c • a)
    rcases h with rfl|rfl
    · simpa using hp
    · simpa using ha

def cent (a : Label l) : Submodule Bit (Label l) :=
  binary (fun b => Commute (F.W a) (F.W b)) (by rw [F.identity]; exact Commute.one_right _)
    (by
      intro b c hb hc
      obtain ⟨z,_,hz⟩ := F.combine b c
      rw [hz]
      change Commute (F.W a) (F.W b) at hb
      change Commute (F.W a) (F.W c) at hc
      show _ * _ = _ * _
      rw [mul_smul_comm, smul_mul_assoc, (hb.mul_right hc).eq])

theorem mem_cent (a b : Label l) : b ∈ F.cent a ↔ Commute (F.W a) (F.W b) := Iff.rfl

def agree (v x : Vec Ω) : Submodule Bit (Label l) :=
  binary (fun a => ∃ c : ℂ, F.W a v = c • v ∧ F.W a x = c • x)
    (by exact ⟨1, by simp [F.identity], by simp [F.identity]⟩)
    (by
      rintro a b ⟨c,hv,hx⟩ ⟨d,gv,gx⟩
      obtain ⟨z,_,hz⟩ := F.combine a b
      exact ⟨z * (d * c), by simp [hz,gv,hv,smul_smul], by simp [hz,gx,hx,smul_smul]⟩)

theorem agree_of_fixed {a : Label l} {x v : Vec Ω} (hv : F.definite a v)
    (hx : F.signed v a x = x) : a ∈ F.agree v x := by
  have e := F.sign_self hv
  rcases F.signed_cases v a with h|h <;> rw [h] at e hx
  · exact ⟨1,by simpa using e,by simpa using hx⟩
  · exact ⟨-1,by simpa using neg_eq_iff_eq_neg.mp e, by simpa using neg_eq_iff_eq_neg.mp hx⟩

theorem fixed_of_agree {a : Label l} {x v : Vec Ω} (hv : F.definite a v)
    (hv' : v ≠ 0) (h : a ∈ F.agree v x) : F.signed v a x = x := by
  obtain ⟨c,hc,gc⟩ := h
  have huniq (z : ℂ) (hz : F.W a v = z • v) : c = z := by
    have hz' : (c-z) • v = 0 := by rw [sub_smul,← hc,← hz,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz').resolve_right hv')
  have e := F.sign_self hv
  rcases F.signed_cases v a with h|h <;> rw [h] at e ⊢
  · rw [gc,huniq 1 (by simpa using e),one_smul]
  · rw [LinearMap.neg_apply,gc,huniq (-1) (by simpa using neg_eq_iff_eq_neg.mp e)]
    simp

end Frame

end TruthMines.Results.StabilizerBarrier
