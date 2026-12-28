module

public import TruthMines.Results.ZetaMultiplicity.SemisimpleOrbits

/-!
# A two-term formula for semisimple sums in every subgroup

A self-normalizing torus occurs twice. A missing term is represented
by the trivial subgroup. The resulting formula is symmetric.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical
open Finset

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Fintype G]

def classMean (f : G → ℝ) (H : Subgroup G) : ℝ :=
  (∑ x : H, f x.val) / Nat.card H

theorem mul_classMean (f : G → ℝ) (H : Subgroup G) :
    (Nat.card H : ℝ) * classMean f H = ∑ x : H, f x.val := by
  have := Nat.card_pos (α := H)
  rw [classMean, mul_div_cancel₀ _ (by positivity)]

def offIdentity (f : G → ℝ) (H : Subgroup G) : ℝ :=
  classMean f H - f 1 / Nat.card H

theorem offIdentity_bot (f : G → ℝ) : offIdentity f ⊥ = 0 := by
  rw [offIdentity, classMean]
  simp [Subgroup.mem_bot.mp (default : ↥(⊥ : Subgroup G)).prop]

namespace Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)}

def TorusPart (H C : Subgroup SL(2,F)) : Prop :=
  C = ⊥ ∨ SemisimpleCentralizer H C

structure TwoTori (H C D : Subgroup SL(2,F)) : Prop where
  left : TorusPart H C
  right : TorusPart H D
  cover : regularSet H = bundle H C ∪ bundle H D
  even : C ≠ D → C ≠ ⊥ → D ≠ ⊥ → 2 ∣ Nat.card H
  formula : ∀ f : SL(2,F) → ℝ, (∀ ⦃x y⦄, IsConj x y → f x = f y) →
    2 * ∑ y ∈ regularSet H, f y.val =
      (Nat.card H : ℝ) * (offIdentity f C + offIdentity f D)

omit [CharP F 2] in
theorem TwoTori.symm (h : TwoTori H C D) : TwoTori H D C where
  left := h.right
  right := h.left
  cover := h.cover.trans (union_comm _ _)
  even := fun e a b => h.even (Ne.symm e) b a
  formula := fun f hf => by rw [h.formula f hf, add_comm]

omit [CharP F 2] in
theorem bundle_bot (H : Subgroup SL(2,F)) : bundle H ⊥ = ∅ := by
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨hn,w,hh⟩ := mem_bundle.mp hy
  exact hn ((MulAut.conj w.val).injective ((Subgroup.mem_bot.mp hh).trans (map_one _).symm))

private theorem sum_conjugates (h : SemisimpleCentralizer H C) {n : ℕ}
    (he : Nat.card (reducer H C) = n * Nat.card C)
    (f : SL(2,F) → ℝ) (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y) :
    (n : ℝ) * ∑ y ∈ bundle H C, f y.val = (Nat.card H : ℝ) * offIdentity f C := by
  have := Nat.card_pos (α := C)
  have hh := bundle_sum f hf h.le h.disjoint
  rw [he, Nat.cast_mul] at hh
  rw [offIdentity, classMean, ← sub_div, ← mul_div_assoc, eq_div_iff (by positivity)]
  exact (by linear_combination hh)

theorem twoTori_of_disjoint (h : SemisimpleCentralizer H C)
    (k : SemisimpleCentralizer H D) (hs : Disjoint (bundle H C) (bundle H D)) :
    TwoTori H C D := by
  have he := h.double_of_two k hs
  have hk := k.double_of_two h hs.symm
  have hh := h.cover_of_two k hs
  refine ⟨Or.inr h, Or.inr k, hh, fun _ _ _ => ?_, ?_⟩
  · have hd : Nat.card (reducer H C) ∣ Nat.card H := Subgroup.card_dvd_of_le inf_le_left
    rw [he] at hd
    exact dvd_trans (dvd_mul_right _ _) hd
  · intro f hf
    have hc := sum_conjugates h he f hf
    have hd := sum_conjugates k hk f hf
    rw [hh, sum_union hs]
    push_cast at hc hd
    linear_combination hc + hd

theorem twoTori_with (h : SemisimpleCentralizer H C) : ∃ D, TwoTori H C D := by
  by_cases he : regularSet H = bundle H C
  · rcases h.reducer_card with hn|hn
    · refine ⟨C, Or.inr h, Or.inr h, by rw [he, union_idempotent], fun e => (e rfl).elim, ?_⟩
      intro f hf
      have hh := sum_conjugates h (n := 1) (by rwa [one_mul]) f hf
      rw [he]
      push_cast at hh
      linear_combination 2 * hh
    · refine ⟨⊥, Or.inr h, Or.inl rfl, by rw [he, bundle_bot, union_empty],
        fun _ _ e => (e rfl).elim, ?_⟩
      intro f hf
      have hh := sum_conjugates h hn f hf
      rw [he, offIdentity_bot, add_zero]
      exact_mod_cast hh
  obtain ⟨y,hy,hn⟩ := Finset.not_subset.mp (show ¬regularSet H ⊆ bundle H C from
    fun e => he (Subset.antisymm e h.subset))
  have hk : SemisimpleCentralizer H (H ⊓ cent y.val) :=
    ⟨_,y.prop,mem_regularSet.mp hy,rfl⟩
  exact ⟨_,twoTori_of_disjoint h hk (h.separate hk fun e =>
    hn (e.symm ▸ SemisimpleCentralizer.self hy))⟩

theorem twoTori (H : Subgroup SL(2,F)) : ∃ C D, TwoTori H C D := by
  rcases (regularSet H).eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact ⟨⊥,⊥,Or.inl rfl,Or.inl rfl,by simp [bundle_bot,h],fun e => (e rfl).elim,
      fun f _ => by simp [h,offIdentity_bot]⟩
  exact ⟨H ⊓ cent x.val,twoTori_with ⟨_,x.prop,mem_regularSet.mp hx,rfl⟩⟩

end Split
end TruthMines.ZetaMultiplicity
