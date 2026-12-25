module

public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# The modular Sidon set for the lower digit

We use the classical Bose–Chowla construction at prime order. Equality
of two sums of logarithms determines both coefficients of a linear
polynomial vanishing at a point outside the ground field.
-/

@[expose] public section

set_option autoImplicit false
namespace TruthMines.Results.GeneralizedSidon
open Finset

/-- Each modular sum determines its summands up to order. -/
def ModularSidon (m : ℕ) (D : Finset ℕ) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, ∀ l ∈ D,
    i + j ≡ k + l [MOD m] → (i = k ∧ j = l) ∨ (i = l ∧ j = k)

private theorem affine_pair {F K : Type*} [Field F] [Field K]
    (ι : F →+* K) (θ : K) (hout : ∀ a, ι a ≠ θ)
    (a b c d : F) (he : (θ + ι a) * (θ + ι b) = (θ + ι c) * (θ + ι d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hs : a + b = c + d := by
    by_contra hn
    apply hout ((c*d - a*b) / (a+b - (c+d)))
    rw [map_div₀, div_eq_iff ((map_ne_zero_iff ι ι.injective).mpr (sub_ne_zero.mpr hn))]
    simp only [map_sub, map_mul, map_add]
    linear_combination -he
  have hp : a*b = c*d := by
    apply ι.injective
    have hs' := congrArg ι hs
    simp only [map_add] at hs'
    simp only [map_mul]
    linear_combination he - θ * hs'
  have hz : (a - c) * (a - d) = 0 := by
    linear_combination a * hs - hp
  rcases mul_eq_zero.mp hz with h | h
  · have eq := sub_eq_zero.mp h
    exact .inl ⟨eq, add_left_cancel (eq ▸ hs : c + b = c + d)⟩
  · have eq := sub_eq_zero.mp h
    rw [eq, add_comm c d] at hs
    exact .inr ⟨eq, add_left_cancel hs⟩

/-- The classical prime-order Bose–Chowla set, represented in `[0,p²-1)`. -/
theorem bose_chowla (p : ℕ) (hp : p.Prime) :
    ∃ D : Finset ℕ, D.card = p ∧ (∀ i ∈ D, i < p^2 - 1) ∧ ModularSidon (p^2 - 1) D := by
  let _ : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p 2
  let ι := algebraMap (ZMod p) K
  have hc : Nat.card K = p^2 := GaloisField.card p 2 (by decide)
  have pl : p < p^2 := by nlinarith [hp.two_le]
  have hn : ¬ Function.Surjective ι := by
    intro hy
    have h := Nat.card_le_card_of_surjective ι hy
    rw [hc, Nat.card_eq_fintype_card, ZMod.card] at h
    omega
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨θ, hout⟩ := hn
  obtain ⟨z, hz⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have ho : orderOf z = p^2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_powers hz, Nat.card_units, hc]
  have hlog (a : ZMod p) : ∃ i : ℕ, i < p^2 - 1 ∧ (↑(z^i) : K) = θ + ι a := by
    have hne : θ + ι a ≠ 0 := by
      intro h
      apply hout (-a)
      rw [map_neg, eq_comm, ← add_eq_zero_iff_eq_neg]
      exact h
    let u := Units.mk0 _ hne
    obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).mp (hz u)
    exact ⟨i % orderOf z, by rw [← ho]; exact Nat.mod_lt _ (by have := hp.two_le; omega),
      by rw [pow_mod_orderOf, hi]; rfl⟩
  choose f hf hval using hlog
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · have hinj : Function.Injective f := by
      intro a b hab
      apply ι.injective
      apply add_left_cancel (a := θ)
      rw [← hval, ← hval, hab]
    rw [card_image_of_injective _ hinj, card_univ, ZMod.card]
  · intro i hi
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    exact hf a
  · intro i hi j hj k hk l hl hs
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    obtain ⟨b, _, rfl⟩ := mem_image.mp hj
    obtain ⟨c, _, rfl⟩ := mem_image.mp hk
    obtain ⟨d, _, rfl⟩ := mem_image.mp hl
    have he : z ^ (f a + f b) = z ^ (f c + f d) := by
      apply pow_eq_pow_iff_modEq.mpr
      rwa [ho]
    rw [pow_add, pow_add] at he
    have h := congrArg (fun u : Kˣ => (u : K)) he
    simp only [Units.val_mul, hval] at h
    rcases affine_pair ι θ hout a b c d h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

end TruthMines.Results.GeneralizedSidon
