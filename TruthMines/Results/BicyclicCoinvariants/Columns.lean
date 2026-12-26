module

public import TruthMines.Results.BicyclicCoinvariants.Tangent

/-!
# Finite cyclic coefficient modules and nilpotent variables
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicCoinvariants

open Finset
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

variable {a b n : ℕ}

theorem endo_count {A : Type} [AddCommGroup A] [Finite A] (u : AddMonoid.End A) :
    Nat.card (A ⧸ u.range) = Nat.card u.ker := by
  let f : A →+ A := u
  change f.range.index = _
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
  rw [AddSubgroup.index_mul_card, mul_comm, ← AddSubgroup.index_ker, AddSubgroup.index_mul_card]

theorem act_mk (Z : Mat p s) (v : Vectors p s) :
    act b n Z (QuotientAddGroup.mk' (shortRelations p s b n) v) =
    QuotientAddGroup.mk' (shortRelations p s b n) (Z *ᵥ v) := rfl

theorem short_count (Z : Mat p s) :
    Nat.card (Short p s b n ⧸ (act b n Z).range) = sizeAt (omegaAt b (Y p s)) Z n := by
  let J := shortRelations p s b n
  let q := QuotientAddGroup.mk' J
  have e : (act b n Z).range = (imageOf Z).map q := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective J x
      exact ⟨_, image_mem Z w, rfl⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨q w, rfl⟩
  change (act b n Z).range.index = _
  rw [e, ← AddSubgroup.index_comap_of_surjective _ (QuotientAddGroup.mk'_surjective J)]
  unfold q
  rw [AddSubgroup.comap_map_eq, QuotientAddGroup.ker_mk', sizeAt]
  unfold J shortRelations
  rw [← sup_assoc, sup_comm (imageOf Z)]

instance finite_short : Finite (Short p s b n) := by
  have h : imageOf (0 : Mat p s) = ⊥ := by
    ext v
    simp [mem_image, eq_comm]
  have he := size_pos (regular_at (p := p) (s := s) b) 0 n
  rw [sizeAt, h, sup_bot_eq] at he
  exact Nat.finite_of_card_ne_zero he.ne'

theorem killed {Z : Mat p s} (h : imageOf Z ≤ shortRelations p s b n) :
    act b n Z = 0 := by
  apply AddMonoid.End.ext
  intro v
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective (shortRelations p s b n) v
  rw [act_mk]
  exact (QuotientAddGroup.eq_zero_iff (Z *ᵥ w)).mpr (h (image_mem _ _))

theorem killed_p : act b n ((p : Mat p s)^n) = 0 := killed le_sup_right

theorem killed_Y : act b n ((Y p s)^(p^b*n)) = 0 := by
  obtain ⟨W, hw⟩ := omega_shape (p := p) (s := s) b
  have he : act b n (omegaAt b (Y p s)) = 0 := killed le_sup_left
  rw [hw, map_add] at he
  have hz := eq_neg_of_add_eq_zero_left (G := AddMonoid.End (Short p s b n)) he
  rw [pow_mul, map_pow, hz, ← map_neg, ← map_pow, ← mul_neg,
    (Nat.cast_commute p (-W)).mul_pow, map_mul, killed_p, zero_mul]

theorem blocks_apply (Z : Mat p s) (f : Columns p s a b n) (g : ZMod (p^a)) :
    blocks a b n Z f g = act b n Z (f g) := rfl

theorem blocks_eq {A B : Mat p s} (h : act b n A = act b n B) :
    blocks a b n A = blocks a b n B :=
  AddMonoid.End.ext _ (fun f ↦ funext (fun g ↦ by rw [blocks_apply, blocks_apply, h]))

theorem rotate_power (f : Columns p s a b n) (g : ZMod (p^a)) (k : ℕ) :
    (rotate p s a b n ^ k) f g = f (g+k) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (rotate p s a b n ^ k) f (g+1) = _
    rw [ih, Nat.cast_succ, add_assoc, add_comm (1 : ZMod (p^a))]

private theorem nil_of_binomial {R : Type} [Ring R] (p : ℕ) [Fact p.Prime] (Z : R)
    (he : (1+Z)^(p^a) = 1) (hp : (p : R)^n = 0) : Z^(p^a*n) = 0 := by
  obtain ⟨W, hw⟩ := binomial_shape p a Z
  rw [he, sub_self] at hw
  rw [pow_mul, eq_neg_of_add_eq_zero_left hw.symm, ← mul_neg, (Nat.cast_commute p (-W)).mul_pow,
    hp, zero_mul]

theorem nilpotent_rotate :
    (rotate p s a b n - 1)^(p^a*n) = 0 := by
  let X := rotate p s a b n - 1
  have hr : (1+X)^(p^a) = 1 := by
    rw [show 1+X=rotate p s a b n by unfold X; abel]
    apply AddMonoid.End.ext
    intro f
    funext g
    rw [rotate_power, ZMod.natCast_self, add_zero]
    rfl
  have hp : blocks a b n ((p : Mat p s)^n) = 0 := by
    rw [← map_zero (blocks a b n)]
    apply blocks_eq
    rw [killed_p, map_zero]
  rw [map_pow, map_natCast] at hp
  exact nil_of_binomial p X hr hp

end TruthMines.Results.BicyclicCoinvariants
