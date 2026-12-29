module

public import TruthMines.Results.ZetaMultiplicity.MixedCentralizers
import all TruthMines.Results.ZetaMultiplicity.StronglyReal

/-!
# Comparing the two torus orders in the mixed case

The orbit of the fixed point of an involution has more than one
element. Counting involutions in this orbit forces the split part
to have smaller order than the nonsplit part.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical
open Finset Subgroup

namespace TruthMines.ZetaMultiplicity.Split

private theorem point_inequality {h j l v d : ℕ} (hj : 2*j < h) (hl : l < h)
    (hv : v ≤ l) (hc : l*j + h = h*v) (hm : 1 < v) (hd : 0 < d)
    (he : v < l → v*d ≤ l) : (1+j)*d < h := by
  have hh : v < l := by
    refine lt_of_le_of_ne hv fun e => ?_
    subst l
    have := Nat.mul_lt_mul_of_pos_left hj (by omega : 0 < v)
    have := Nat.mul_le_mul_right h hm
    nlinarith
  have hu : (1+j)*l < h*v := by nlinarith
  have ht := Nat.mul_lt_mul_of_pos_right hu hd
  have hs := Nat.mul_le_mul_left h (he hh)
  apply Nat.lt_of_mul_lt_mul_left (a := l)
  nlinarith

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)}

private theorem exists_involution (h : 2 ∣ Nat.card H) :
    ∃ x ∈ H, x ≠ 1 ∧ x*x = 1 ∧ ∃ g, MulAut.conj g x = upper 1 1 := by
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := H) 2 h
  have hn : x.val ≠ 1 := fun e => by
    have : x = (1:H) := Subtype.ext e
    simp [this] at hx
  have ht : x.val*x.val = 1 := congrArg Subtype.val
    (show x*x = 1 by simpa only [hx,sq] using pow_orderOf_eq_one x)
  exact ⟨_,x.prop,hn,ht,isConj_iff.mp (single hn ht).symm⟩

private theorem TwoTori.point_bound (h : TwoTori H C D) (hc : SemisimpleCentralizer H C)
    (hn : ¬ IsSplit C) (hd : SemisimpleCentralizer H D) (hs : IsSplit D) :
    (1+invCount H)*Nat.card D < Nat.card H := by
  have h₁ : C ≠ ⊥ := fun e => hn (e.symm ▸ split_bot)
  have h₂ : D ≠ ⊥ := by
    intro e
    have := hd.card_ge
    rw [e,Subgroup.card_bot] at this
    omega
  obtain ⟨x,hx,he,ht,g,hg⟩ := exists_involution (h.even (fun e => hn (e.symm ▸ hs)) h₁ h₂)
  have hj : 2 * invCount H < Nat.card H := by
    have ha := hc.third
    have hb := hd.third
    have hh := partition_size H
    rw [h.cover,card_union_of_disjoint (hc.separate_split hn hs)] at hh
    omega
  have hv : 1 < Nat.card (pointTranslations H g) := by
    rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff_nontrivial]
    exact ⟨⟨⟨x,hx,1,hg.symm⟩,1,fun e => he (congrArg Subtype.val e)⟩⟩
  have hle : pointTranslations H g ≤ pointStabilizer H g := point_le
  have hv' : Nat.card (pointTranslations H g) ≤ Nat.card (pointStabilizer H g) :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle)
  refine point_inequality hj (Subgroup.card_lt_of_lt (nonsplit_proper hc hn g)) hv'
    (point_count hx hg he ht) hv Nat.card_pos ?_
  intro hlt
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp (show ¬ pointStabilizer H g ≤ pointTranslations H g
    from fun e => hlt.ne (congrArg (fun S : Subgroup SL(2,F) => Nat.card S) (le_antisymm hle e)))
  exact h.point_lower hc hn hd hy hy'

theorem TwoTori.mixed_sizes (h : TwoTori H C D) (hn : ¬ IsSplit C) (hs : IsSplit D) :
    Nat.card D < Nat.card C := by
  have hc := h.left.resolve_left (fun e => hn (e.symm ▸ split_bot))
  rcases h.right with e|hd
  · rw [e,Subgroup.card_bot]
    have := hc.card_ge
    omega
  have he : (1 + (invCount H : ℝ)) * Nat.card D < (Nat.card H : ℝ) :=
    by exact_mod_cast h.point_bound hc hn hd hs
  have hp : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  have ht : (0 : ℝ) < Nat.card D := by exact_mod_cast Nat.card_pos
  by_contra! hle
  have hk : (1 : ℝ) / Nat.card D ≤ (1 : ℝ) / Nat.card C :=
    one_div_le_one_div_of_le hp (by exact_mod_cast hle)
  have ha := mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ Nat.card H by positivity)
  have hb : (1 + (invCount H : ℝ)) < Nat.card H * (1 / (Nat.card D : ℝ)) := by
    rw [← mul_div_assoc, mul_one]
    exact (lt_div_iff₀ ht).mpr he
  linarith only [ha,hb,h.size]

end TruthMines.ZetaMultiplicity.Split
