module

public import TruthMines.Results.RuzsaTypical.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stacking modular words

This is the diagonal case of the modular transfer of Hametner and Solymosi.
The least significant layer is first recovered modulo `p`. Since the coefficients
balance, we can cancel this layer and repeat. Finally an extra factor of `s` in
the packing base separates the coordinates of the resulting integer vectors.
-/

open Finset

@[expose] public section

namespace TruthMines.Results.RuzsaTypical

variable {m p s a c : ℕ}

private def join (p : ℕ) (v : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :=
  v.1 i + p * v.2 i

private theorem join_inj {x y : (Fin m → ℕ) × (Fin m → ℕ)} (hp : 0 < p)
    (hx : ∀ i, x.1 i < p) (hy : ∀ i, y.1 i < p) (h : join p x = join p y) :
    x = y := by
  have he : x.1 = y.1 := by
    funext i
    have hh := congrArg (· % p) (congrFun h i)
    simpa only [join, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx i),
      Nat.mod_eq_of_lt (hy i)] using hh
  refine Prod.ext he (funext fun i ↦ ?_)
  have hh := congrFun h i
  simp only [join, he, add_right_inj] at hh
  exact Nat.eq_of_mul_eq_mul_left hp hh

private theorem remove_layer {x y z w t : ℕ} (hp : 0 < p) (ha : a ≤ s) (hc : c ≤ s)
    (he : a * (t + p * x) + (s - a) * (t + p * y) =
      c * (t + p * z) + (s - c) * (t + p * w)) :
    a * x + (s - a) * y = c * z + (s - c) * w := by
  have h (b u v : ℕ) (hb : b ≤ s) :
      b * (t + p * u) + (s - b) * (t + p * v) =
        s * t + p * (b * u + (s - b) * v) := by
    calc
      _ = (b + (s - b)) * t + p * (b * u + (s - b) * v) := by ring
      _ = _ := by rw [Nat.add_sub_of_le hb]
  rw [h a x y ha, h c z w hc] at he
  exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel he)

/-- A modular word set with only diagonal solutions. -/
def WordSet (s a c p : ℕ) (A : Finset (Fin m → ℕ)) : Prop :=
  (∀ x ∈ A, ∀ i, x i < p) ∧
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    (∀ i, (a : ZMod p) * x i + ((s - a : ℕ) : ZMod p) * y i =
      (c : ZMod p) * z i + ((s - c : ℕ) : ZMod p) * w i) →
    x = y ∧ y = z ∧ z = w

private theorem stack {A : Finset (Fin m → ℕ)} (hp : 0 < p) (ha : a ≤ s) (hc : c ≤ s)
    (hA : WordSet s a c p A) (k : ℕ) :
    ∃ B : Finset (Fin m → ℕ), (∀ x ∈ B, ∀ i, x i < p ^ k) ∧ B.card = A.card ^ k ∧
      ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B,
        (∀ i, a * x i + (s - a) * y i = c * z i + (s - c) * w i) →
        x = y ∧ y = z ∧ z = w := by
  induction k with
  | zero =>
    refine ⟨{0}, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨B, hB, hcard, hsol⟩ := ih
    refine ⟨(A ×ˢ B).image (join p), ?_, ?_, ?_⟩
    · intro x hx i
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp hx
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      have hv' := Nat.mul_le_mul_left p (show v i + 1 ≤ p ^ k from hB v hv i)
      have hu' := hA.1 u hu i
      rw [pow_succ']
      change u i + p * v i < _
      rw [Nat.mul_add, Nat.mul_one] at hv'
      omega
    · rw [card_image_of_injOn, card_product, hcard, pow_succ']
      intro x hx y hy h
      exact join_inj hp (hA.1 _ (mem_product.mp hx).1) (hA.1 _ (mem_product.mp hy).1) h
    · intro x hx y hy z hz w hw he
      obtain ⟨⟨u, X⟩, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨⟨v, Y⟩, hv, rfl⟩ := mem_image.mp hy
      obtain ⟨⟨r, Z⟩, hr, rfl⟩ := mem_image.mp hz
      obtain ⟨⟨t, W⟩, ht, rfl⟩ := mem_image.mp hw
      obtain ⟨hu, hX⟩ := mem_product.mp hu
      obtain ⟨hv, hY⟩ := mem_product.mp hv
      obtain ⟨hr, hZ⟩ := mem_product.mp hr
      obtain ⟨ht, hW⟩ := mem_product.mp ht
      obtain ⟨rfl, rfl, rfl⟩ := hA.2 u hu v hv r hr t ht (fun i ↦ by
        have h := congrArg (Nat.cast : ℕ → ZMod p) (he i)
        simpa only [join, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
          add_zero] using h)
      obtain ⟨rfl, rfl, rfl⟩ := hsol X hX Y hY Z hZ W hW
        (fun i ↦ remove_layer (t := u i) hp ha hc (he i))
      exact ⟨rfl, rfl, rfl⟩

private theorem pack_lt {b : ℕ} {x : Fin m → ℕ} (hx : ∀ i, x i < b) :
    Behrend.map b x < b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hu := Nat.mul_le_mul_right b (show Behrend.map b (x ∘ Fin.succ) + 1 ≤ b ^ m from
      ih fun i ↦ hx i.succ)
    rw [add_mul, one_mul] at hu
    rw [Behrend.map_succ', pow_succ]
    have := hx 0
    omega

private theorem weighted_lt {b x y : ℕ} (hs : 0 < s) (ha : a ≤ s) (hx : x < b) (hy : y < b) :
    a * x + (s - a) * y < s * b := by
  have h := Nat.add_le_add (Nat.mul_le_mul_left a (show x + 1 ≤ b from hx))
    (Nat.mul_le_mul_left (s - a) (show y + 1 ≤ b from hy))
  rw [← add_mul, Nat.add_sub_of_le ha, mul_add, mul_add, mul_one, mul_one] at h
  omega

private theorem unpack {b : ℕ} (hs : 0 < s) (ha : a ≤ s) (hc : c ≤ s)
    {x y z w : Fin m → ℕ} (hx : ∀ i, x i < b) (hy : ∀ i, y i < b)
    (hz : ∀ i, z i < b) (hw : ∀ i, w i < b)
    (h : a * (Behrend.map (s * b) x + 1) + (s - a) * (Behrend.map (s * b) y + 1) =
      c * (Behrend.map (s * b) z + 1) + (s - c) * (Behrend.map (s * b) w + 1)) :
    ∀ i, a * x i + (s - a) * y i = c * z i + (s - c) * w i := by
  have he : a • x + (s - a) • y = c • z + (s - c) • w := by
    refine Behrend.map_injOn (d := s * b) ?_ ?_ ?_
    · intro i
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        weighted_lt hs ha (hx i) (hy i)
    · intro i
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        weighted_lt hs hc (hz i) (hw i)
    · simp only [map_add, map_nsmul, smul_eq_mul]
      simp only [mul_add, mul_one] at h
      omega
  intro i
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun he i

/-- Turn a strict modular rate into a strict integer exponent. -/
theorem WordSet.beats {A : Finset (Fin m → ℕ)} {δ : ℝ} (hA : WordSet s a c p A)
    (hs : 0 < s) (ha : a ≤ s) (hc : c ≤ s) (hp : 1 < p) (hm : 0 < m)
    (hδ : 2 / 3 < δ) (hg : ((p : ℝ) ^ δ) ^ m < A.card) :
    BeatsTwoThirds s a c := by
  have hpp : 0 < p := by omega
  have hrate : ((↑(p ^ m) : ℝ) ^ δ) < A.card := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm (m : ℝ),
      Real.rpow_mul_natCast (by positivity)]
    exact hg
  refine beats_of_layers (C := s ^ m) (by positivity) (one_lt_pow₀ hp hm.ne') hδ hrate ?_
  intro k
  obtain ⟨B, hB, hcard, hsol⟩ := stack hpp ha hc hA k
  have hb (x) (hx : x ∈ B) (i) : x i < s * p ^ k :=
    (hB x hx i).trans_le (Nat.le_mul_of_pos_left _ hs)
  refine ⟨B.image (fun x ↦ Behrend.map (s * p ^ k) x + 1), ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    refine mem_Icc.mpr ⟨by omega, ?_⟩
    rw [mul_comm _ (s ^ m), ← pow_mul, mul_comm m k, pow_mul, ← mul_pow]
    exact pack_lt (hb x hx)
  · rw [card_image_of_injOn, hcard]
    intro x hx y hy he
    exact Behrend.map_injOn (hb x hx) (hb y hy) (Nat.add_right_cancel he)
  · intro X hX Y hY Z hZ W hW he
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hY
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hZ
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hW
    obtain ⟨rfl, rfl, rfl⟩ := hsol x hx y hy z hz w hw
      (unpack hs ha hc (hB x hx) (hB y hy) (hB z hz) (hB w hw) he)
    exact ⟨rfl, rfl, rfl⟩

end TruthMines.Results.RuzsaTypical
