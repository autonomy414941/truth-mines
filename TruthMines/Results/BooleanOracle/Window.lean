-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Extend

/-!
# The finite sets of keys at a stage

For a new input length n and clock T, include every inner query of length
at most T and every header with code addresses between n and T. The new
board also contains all rows of parameter n. Earlier prefix lengths do not
need to be represented in the finite network.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Oracle
open Finset Filter Rates Switch
noncomputable section

def keys (T : ℕ) : Finset Key :=
  (range (T+1)).sigma (fun s ↦ (univ : Finset (Cube (Fin s))))

def active (n T : ℕ) : Finset Key :=
  (keys T).filter (fun z ↦ n ≤ pad z.1 ∧ pad z.1 ≤ T)

abbrev Inner (T : ℕ) := ↥(keys T)
abbrev Header (n T : ℕ) := ↥(active n T)
abbrev LocalRoom (n T : ℕ) := Cell (Row n) (Header n T)
abbrev LocalPoint (n T : ℕ) := Addr (Row n) (Header n T) (Word n)
abbrev BoardAt (n T : ℕ) := Bits (Row n) (Header n T) (Word n)
abbrev PortAt (n T : ℕ) := LocalPoint n T ⊕ Inner T

variable {n T : ℕ}

lemma mem_keys {z : Key} : z ∈ keys T ↔ z.1 ≤ T := by
  rcases z with ⟨s,u⟩
  simp [keys]

lemma mem_active {z : Key} : z ∈ active n T ↔ n ≤ pad z.1 ∧ pad z.1 ≤ T := by
  rw [active,mem_filter,mem_keys]
  have := pad_gt z.1
  omega

lemma inner_bound (q : Inner T) : q.val.1 ≤ T := mem_keys.mp q.property

lemma header_bound (h : Header n T) : n ≤ pad h.val.1 ∧ pad h.val.1 ≤ T :=
  mem_active.mp h.property

lemma key_count (T : ℕ) : (keys T).card ≤ (T+1)*2^T := by
  rw [keys,card_sigma]
  refine le_trans (sum_le_card_nsmul _ _ (2^T) ?_) ?_
  · intro s hs
    simp only [card_univ,Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hs))
  · rw [card_range, smul_eq_mul]

lemma inner_size {t : Seq} (ht : Poly t) :
    Exp (fun n ↦ Fintype.card (Inner (t n))) := by
  refine ⟨_,Poly.id.add ht,?_⟩
  filter_upwards [(ht.add (.const 1)).bound] with n hn
  rw [Fintype.card_coe,pow_add]
  exact (key_count _).trans (Nat.mul_le_mul_right _ hn.le)

lemma header_size {t : Seq} (ht : Poly t) :
    Exp (fun n ↦ Fintype.card (Header n (t n))) := by
  obtain ⟨p,hp,he⟩ := inner_size ht
  refine ⟨p,hp,?_⟩
  filter_upwards [he] with n hn
  refine le_trans ?_ hn
  rw [Fintype.card_coe,Fintype.card_coe]
  exact card_le_card (filter_subset _ _)

theorem stage_sizes (J : ℕ) {t : Seq} (ht : Poly t) (hc : ∀ᶠ n in atTop, 1 ≤ t n) :
    ∀ᶠ n in atTop, ∃ k, Feasible J n (t n) k
      (Fintype.card (Header n (t n))) (Fintype.card (Inner (t n))) := by
  obtain ⟨k,_,_,he⟩ := feasible_eventually J ht hc (header_size ht) (inner_size ht)
  exact he.mono (fun n hn ↦ ⟨k n,hn⟩)

def room : LocalRoom n T → Room
  | .inl i => raw n i
  | .inr (h,q) => slot h.val q

lemma room_injective : Function.Injective (room (n := n) (T := T)) := by
  rintro (i|⟨h,q⟩) (j|⟨g,t⟩) he <;> simp [room,raw,slot] at he
  · exact congrArg Sum.inl he
  · obtain ⟨hh,rfl⟩ := he
    rw [hh]

lemma room_lower (u : LocalRoom n T) : n ≤ height (room u) := by
  rcases u with i|⟨h,q⟩
  · simp [room]; omega
  · exact (header_bound h).1

def loc (w : Word n) : ℕ := (Fintype.equivFin (Word n) w).val

lemma loc_injective : Function.Injective (loc (n := n)) :=
  fun _ _ he ↦ (Fintype.equivFin _).injective (Fin.ext he)

lemma loc_fits (hn : 1 ≤ n) (u : LocalRoom n T) (w : Word n) :
    loc w < capacity (room u) := by
  have hw : loc w < Fintype.card (Word n) := (Fintype.equivFin _ w).isLt
  rw [word_count] at hw
  rcases u with i|⟨h,q⟩
  · simp only [room,raw,capacity,show n ≠ 0 by omega,ite_false]
    exact hw.trans_le (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))
  · have hh := (header_bound h).1
    have hs := slot_fits h.val.1
    simp only [room,slot,capacity]
    exact hw.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

def point (a : LocalPoint n T) : Point := (room a.1, loc a.2)

lemma point_injective : Function.Injective (point (n := n) (T := T)) :=
  fun _ _ he ↦ Prod.ext (room_injective (congrArg Prod.fst he)) (loc_injective (congrArg Prod.snd he))

end
end TruthMines.Results.BooleanOracle.Oracle
