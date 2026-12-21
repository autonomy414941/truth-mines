module

public import TruthMines.ErasureGap.Rectangle
public import TruthMines.AdderRate.Capacity

/-!
# Restricted rectangles that can be decoded through the ordinary binary adder
-/

@[expose] public section

noncomputable section

namespace TruthMines.ErasureGap

open Finset Function Real
open scoped Classical

open ErasureMAC

variable {A B C I : Type} {X : A → I → C} {Y : B → I → C}

def output (X : A → I → C) (Y : B → I → C) (z : A × B) (i : I) :=
  channel (X z.1 i) (Y z.2 i)

def FixedOutputs (X : A → I → C) (Y : B → I → C) (K : Finset I)
    (U : Finset A) (V : Finset B) :=
  ∀ i ∈ K, ∃ z, ∀ a ∈ U, ∀ b ∈ V, channel (X a i) (Y b i) = z

theorem restrict_rows [Fintype C] (X : A → I → C) (Y : B → I → C)
    (K : Finset I) (S : Finset A) (T : Finset B) :
    ∃ U ⊆ S, ∃ V ⊆ T, S.card*T.card ≤ 8^K.card*(U.card*V.card) ∧ FixedOutputs X Y K U V := by
  induction K using Finset.induction_on generalizing S T with
  | empty => exact ⟨S,subset_rfl,T,subset_rfl,by simp,by simp [FixedOutputs]⟩
  | @insert i K hi ih =>
    obtain ⟨S',hS,T',hT,hs,z,hz⟩ := one_row S T (fun a ↦ X a i) (fun b ↦ Y b i)
    obtain ⟨U,hU,V,hV,hc,hl⟩ := ih S' T'
    refine ⟨U,hU.trans hS,V,hV.trans hT,?_,?_⟩
    · rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
      exact hs.trans (Nat.mul_le_mul_left 8 hc)
    intro k hk
    rcases mem_insert.mp hk with rfl|hm
    · exact ⟨z,fun a ha b hb ↦ hz a (hU ha) b (hV hb)⟩
    exact hl k hm

def encode (l x : C) : IntegerAdder.Letter 0 := if x = l then 0 else 1

theorem pair_congr {l r x y x' y' : C} (hx : x = l ∨ x = r) (hy : y = l ∨ y = r)
    (hx' : x' = l ∨ x' = r) (hy' : y' = l ∨ y' = r)
    (he : (encode l x).val + (encode l y).val = (encode l x').val + (encode l y').val) :
    channel x y = channel x' y' := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hx' with rfl|rfl <;> rcases hy' with rfl|rfl <;>
    simp_all [encode,channel] <;> split_ifs at * <;> simp_all

variable [Fintype I]

def binaryPrice := exp 1.025793168

theorem restricted_bound (hd : Injective (output X Y)) (l r : I → C)
    {K : Finset I} {U : Finset A} {V : Finset B} (hl : FixedOutputs X Y K U V)
    (hX : ∀ a ∈ U, ∀ i ∉ K, X a i = l i ∨ X a i = r i)
    (hY : ∀ b ∈ V, ∀ i ∉ K, Y b i = l i ∨ Y b i = r i) :
    (U.card:ℝ) * V.card ≤ binaryPrice ^ Kᶜ.card := by
  rcases U.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero,zero_mul]
    unfold binaryPrice
    positivity
  rcases V.eq_empty_or_nonempty with k|k
  · rw [k,card_empty,Nat.cast_zero,mul_zero]
    unfold binaryPrice
    positivity
  let _ : Nonempty U := h.to_subtype
  let _ : Nonempty V := k.to_subtype
  let f (a : U) (i : (Kᶜ : Finset I)) := encode (l i) (X a i)
  let g (b : V) (i : (Kᶜ : Finset I)) := encode (l i) (Y b i)
  have he : IntegerAdder.Decodes f g := by
    intro a b a' b' hh
    have hc : output X Y (a,b) = output X Y (a',b') := by
      funext i
      by_cases hi : i ∈ K
      · obtain ⟨z,hz⟩ := hl i hi
        exact (hz _ a.2 _ b.2).trans (hz _ a'.2 _ b'.2).symm
      exact pair_congr (hX _ a.2 i hi) (hY _ b.2 i hi) (hX _ a'.2 i hi)
        (hY _ b'.2 i hi) (hh ⟨i,mem_compl.mpr hi⟩)
    have h' := Prod.mk.inj (hd hc)
    exact ⟨Subtype.ext h'.1,Subtype.ext h'.2⟩
  have hh := le_exp_of_log_le (AdderRate.binary_adder_log he)
  simp only [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul,exp_nat_mul] at hh
  exact hh

end TruthMines.ErasureGap
