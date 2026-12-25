module

public import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.Ring

/-!
# Directions for simultaneous insertions

In a quadratic extension E/K with |K| = q, multiplication by a primitive element
cycles the q + 1 one-dimensional K-subspaces. Use even exponents for positions
and odd exponents for displaced values. The q slopes are the nonzero elements of
K together with the square of the generator. The latter advances the position
exponents by two, possibly wrapping the final exponent back to zero.
-/

@[expose] public section

open Function Fintype

namespace TruthMines.Results.PermutationArrays

/-- Only the period on directions is required of the generator. -/
structure Directions (K E : Type*) [Field K] [Fintype K] [Field E] where
  g : E
  nz : g ≠ 0
  period : orderOf (g ^ (card K - 1)) = card K + 1

namespace Directions

variable {K E : Type*} [Field K] [Fintype K] [Field E]

theorem exists_of_square [Fintype E] (h : card E = card K ^ 2) : Nonempty (Directions K E) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have hq : 1 < card K := Fintype.one_lt_card
  have size : orderOf (g : E) = (card K + 1) * (card K - 1) := by
    rw [orderOf_units, hg, Nat.card_units, Nat.card_eq_fintype_card, h, Nat.mul_sub,
      Nat.add_mul, Nat.mul_one, Nat.one_mul, sq]
    omega
  refine ⟨g, g.ne_zero, ?_⟩
  rw [orderOf_pow_of_dvd (by omega) (by rw [size]; exact dvd_mul_left _ _), size,
    Nat.mul_div_cancel _ (by omega)]

/-- Construct a quadratic extension with its cycle of directions. -/
theorem of_prime_power {q : ℕ} (hq : IsPrimePow q) :
    ∃ (K E : Type) (_ : Field K) (_ : Fintype K) (_ : Field E) (_ : Fintype E) (_ : Algebra K E),
      card K = q ∧ card E = card K ^ 2 ∧ Nonempty (Directions K E) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  let : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let K := GaloisField p k
  let E := FiniteField.Extension K p 2
  let := Fintype.ofFinite K
  let := Fintype.ofFinite E
  have hK : card K = p ^ k := card_eq_nat_card.trans (GaloisField.card p k hk.ne')
  have hE : card E = card K ^ 2 := by
    rw [card_eq_nat_card, card_eq_nat_card]
    exact FiniteField.natCard_extension K p 2
  exact ⟨K, E, _, _, _, _, inferInstance, hK, hE, exists_of_square hE⟩

variable (D : Directions K E) [Algebra K E]

/-- The direction with exponent `i`, including its zero vector. -/
def Along (i : ℕ) (x : E) : Prop := ∃ u : K, x = D.g ^ i * algebraMap K E u

variable {D} {i j : ℕ} {x y : E}

theorem Along.sub (hx : D.Along i x) (hy : D.Along i y) : D.Along i (x - y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u - v, by rw [map_sub, mul_sub]⟩

theorem Along.mul (hx : D.Along i x) (hy : D.Along j y) : D.Along (i + j) (x * y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u * v, by rw [pow_add, map_mul]; ring⟩

theorem Along.power (hx : D.Along i x) (hne : x ≠ 0) :
    x ^ (card K - 1) = (D.g ^ (card K - 1)) ^ i := by
  obtain ⟨u, rfl⟩ := hx
  have hu : u ≠ 0 := fun h => hne (by rw [h, map_zero, mul_zero])
  rw [mul_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one u hu, map_one, mul_one,
    pow_right_comm]

theorem Along.index (hx : D.Along i x) (hy : D.Along j x)
    (hi : i ≤ card K) (hj : j ≤ card K) (hne : x ≠ 0) : i = j := by
  apply pow_injOn_Iio_orderOf (x := D.g ^ (card K - 1))
  · change i < _
    rw [D.period]
    omega
  · change j < _
    rw [D.period]
    omega
  exact (hx.power hne).symm.trans (hy.power hne)

open scoped Classical

variable (D)

/-- The exceptional slope advances by two positions in the cycle of directions. -/
noncomputable def slope (a : K) : E := if a = 0 then D.g ^ 2 else algebraMap K E a

theorem slope_ne (a : K) : D.slope a ≠ 0 := by
  unfold slope
  split
  · exact pow_ne_zero _ D.nz
  · exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr ‹a ≠ 0›

theorem scalar (a : K) : D.Along 0 (algebraMap K E a) :=
  ⟨a, by rw [pow_zero, one_mul]⟩

theorem generator (i : ℕ) : D.Along i (D.g ^ i) :=
  ⟨1, by rw [map_one, mul_one]⟩

theorem slope_injective : Injective D.slope := by
  have hq : 1 < card K := Fintype.one_lt_card
  have diff (a : K) : D.g ^ 2 ≠ algebraMap K E a := by
    intro h
    have h₀ := D.scalar a
    rw [← h] at h₀
    exact (by decide : 2 ≠ 0) ((D.generator 2).index h₀ hq (Nat.zero_le _) (pow_ne_zero _ D.nz))
  intro a b h
  unfold slope at h
  split at h <;> split at h
  · exact ‹a = 0›.trans ‹b = 0›.symm
  · exact (diff b h).elim
  · exact (diff a h.symm).elim
  · exact (algebraMap K E).injective h

theorem spare (a : K) : D.slope a ≠ D.g := by
  have hq : 1 < card K := Fintype.one_lt_card
  have hg : D.Along 1 D.g := by simpa using D.generator 1
  intro h
  unfold slope at h
  split at h
  · rw [← h] at hg
    exact (by decide : 2 ≠ 1) ((D.generator 2).index hg hq (by omega) (pow_ne_zero _ D.nz))
  · rw [← h] at hg
    exact (by decide : 0 ≠ 1) ((D.scalar a).index hg (by omega) (by omega) (h ▸ D.nz))

variable {D} {r : ℕ}

/-- No chosen position direction maps into any chosen value direction. -/
theorem transverse (hr : 2 * r ≤ card K + 1) (a : K) (s t : Fin r)
    (hx : D.Along (2 * s.val) x) (hy : D.Along (2 * t.val + 1) (D.slope a * x)) :
    x = 0 := by
  by_contra hn
  have ne := mul_ne_zero (D.slope_ne a) hn
  unfold slope at hy ne
  split at hy
  · rename_i ha
    rw [ite_eq_left ha] at ne
    have hd := (D.generator 2).mul hx
    by_cases h : 2 + 2 * s.val ≤ card K
    · have := hd.index hy h (by omega) ne
      omega
    have he : 2 + 2 * s.val = orderOf (D.g ^ (card K - 1)) := by rw [D.period]; omega
    have hp := (hd.power ne).symm.trans (hy.power ne)
    rw [he, pow_orderOf_eq_one] at hp
    have heq : 0 = 2 * t.val + 1 := by
      apply pow_injOn_Iio_orderOf (x := D.g ^ (card K - 1))
      · change 0 < _
        rw [D.period]
        omega
      · change 2 * t.val + 1 < _
        rw [D.period]
        omega
      simpa using hp
    omega
  · rename_i ha
    rw [ite_eq_right ha] at ne
    have := ((D.scalar a).mul hx).index hy (by omega) (by omega) ne
    omega

/-- The unique decomposition into two transverse directions gives a usable slot
for each translation and each new symbol. -/
theorem decompose [Fintype E] (hc : card E = card K ^ 2) (hr : 2 * r ≤ card K + 1)
    (D : Directions K E) (a : K) (b : E) (j : Fin r) :
    ∃ x : E, D.Along (2 * j.val) x ∧ D.Along (2 * j.val + 1) (D.slope a * x + b) := by
  let u (t : K) := D.g ^ (2 * j.val) * algebraMap K E t
  let v (t : K) := D.g ^ (2 * j.val + 1) * algebraMap K E t
  let f (z : K × K) := v z.2 - D.slope a * u z.1
  have hu (t : K) : D.Along (2 * j.val) (u t) := ⟨t, rfl⟩
  have hv (t : K) : D.Along (2 * j.val + 1) (v t) := ⟨t, rfl⟩
  have inj : Injective f := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    change v t - D.slope a * u s = v t' - D.slope a * u s' at h
    have he : D.slope a * (u s - u s') = v t - v t' := by
      rw [mul_sub]
      calc
        _ = (D.slope a * u s - D.slope a * u s') + (v t - D.slope a * u s) -
            (v t' - D.slope a * u s') := by rw [h, add_sub_cancel_right]
        _ = _ := by ring
    have eq := transverse hr a j j ((hu s).sub (hu s')) (he.symm ▸ (hv t).sub (hv t'))
    rw [eq, mul_zero] at he
    exact Prod.ext
      ((algebraMap K E).injective (mul_left_cancel₀ (pow_ne_zero _ D.nz) (sub_eq_zero.mp eq)))
      ((algebraMap K E).injective (mul_left_cancel₀ (pow_ne_zero _ D.nz) (sub_eq_zero.mp he.symm)))
  obtain ⟨⟨s, t⟩, h⟩ := ((bijective_iff_injective_and_card f).mpr
    ⟨inj, by rw [card_prod, hc, sq]⟩).surjective b
  refine ⟨u s, hu s, ?_⟩
  change v t - D.slope a * u s = b at h
  rw [← h, add_sub_cancel]
  exact hv t

end Directions
end TruthMines.Results.PermutationArrays
