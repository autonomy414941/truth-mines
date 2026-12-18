module

public import TruthMines.FractionLattices.Subgroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.FractionLattices
open Matrix

/-! Coordinatewise rounding preserves separation but need not preserve
the subgroup operation. -/

variable {t b d p n : ℕ}

/-- The two residues have cyclic distance strictly less than b. -/
def Near (b : ℕ) (x y : Fin n) : Prop :=
  ∃ k : ℤ, |(x.val : ℤ) - y.val - n * k| < b

theorem Near.refl (hb : 0 < b) (x : Fin n) : Near b x x :=
  ⟨0, by simpa using hb⟩

theorem Near.symm {x y : Fin n} (h : Near b x y) : Near b y x := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, ?_⟩
  rw [show (y.val : ℤ) - x.val - n * -k = -(x.val - y.val - n * k) by ring, abs_neg]
  exact hk

section
variable [NeZero p]

private def down (hn : 0 < n) (x : ZMod p) : Fin n :=
  ⟨n * x.val / p, (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr
    (Nat.mul_lt_mul_of_pos_left x.val_lt hn)⟩

private theorem floor_bounds (hn : 0 < n) (x : ZMod p) :
    (p : ℤ) * (down hn x).val ≤ (n : ℤ) * x.val ∧
    (n : ℤ) * x.val < (p : ℤ) * ((down hn x).val + 1) := by
  constructor
  · exact_mod_cast Nat.mul_div_le (n * x.val) p
  · exact_mod_cast Nat.lt_mul_div_succ (n * x.val) (NeZero.pos p)

private theorem round_close (hn : 0 < n) {x y : ZMod p}
    (h : Near b (down hn x) (down hn y)) :
    ∃ v : ℤ, (v : ZMod p) = x - y ∧ (n : ℤ) * |v| < b * (p : ℤ) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨hl, hu⟩ := abs_lt.mp hk
  obtain ⟨hx, hx'⟩ := floor_bounds hn x
  obtain ⟨hy, hy'⟩ := floor_bounds hn y
  have hp : (0 : ℤ) ≤ p := Nat.cast_nonneg _
  refine ⟨(x.val : ℤ) - y.val - (p : ℤ) * k, by simp, ?_⟩
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℤ) n), ← abs_mul, abs_lt]
  constructor
  · linarith only [hx, hy', mul_le_mul_of_nonneg_left (Int.lt_iff_add_one_le.mp hl) hp]
  · linarith only [hy, hx', mul_le_mul_of_nonneg_left (Int.lt_iff_add_one_le.mp hu) hp]

private theorem round_inj (hn : 0 < n) {H : AddSubgroup (Fin d → ZMod p)}
    (hs : Separated n b H) (x y : H)
    (h : ∀ i, Near b (down hn (x.val i)) (down hn (y.val i))) : x = y := by
  by_contra he
  have hne : x.val - y.val ≠ 0 := sub_ne_zero.mpr fun hv => he (Subtype.ext hv)
  choose v hv hv' using fun i => round_close hn (h i)
  obtain ⟨i, hi⟩ := hs _ (H.sub_mem x.property y.property) hne v hv
  exact (hv' i).not_ge hi

end

theorem rounding (hn : 0 < n) (hb : 0 < b) (hp : 0 < p)
    {H : AddSubgroup (Fin d → ZMod p)} (hs : Separated n b H) :
    ∃ S : Finset (Fin d → Fin n), S.card = Nat.card H ∧
      ∀ x ∈ S, ∀ y ∈ S, (∀ i, Near b (x i) (y i)) → x = y := by
  let : NeZero p := ⟨hp.ne'⟩
  let f (x : H) (i : Fin d) := down hn (x.val i)
  have hf : Function.Injective f := by
    intro x y he
    apply round_inj hn hs
    intro i
    change Near b (f x i) (f y i)
    rw [he]
    exact Near.refl hb _
  refine ⟨univ.image f, ?_, ?_⟩
  · rw [card_image_of_injective _ hf, card_univ, Nat.card_eq_fintype_card]
  · intro x hx y hy h
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hy
    exact congrArg f (round_inj hn hs u v h)

theorem fraction_code (ht : 0 < t) (hb : 0 < b) (a d : ℕ) :
    ∃ S : Finset (Fin d → Fin (width t b a)), S.card = count t b a d ∧
      ∀ x ∈ S, ∀ y ∈ S, (∀ i, Near b (x i) (y i)) → x = y := by
  obtain ⟨H, hcard, hsep⟩ := subgroup ht hb a d
  obtain ⟨S, hS, h⟩ := rounding (width_pos ht hb) hb (count_pos ht hb d) hsep
  exact ⟨S, hS.trans hcard, h⟩

end TruthMines.FractionLattices
