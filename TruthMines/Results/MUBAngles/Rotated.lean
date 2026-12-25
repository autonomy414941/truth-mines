module

public import TruthMines.Results.MUBAngles.Coordinates
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace TruthMines.Results.MUBAngles

variable {X : Type*} {K : Type*} [Field K] [CharZero K]
  {N m : ℕ} {I : K} {b : X → X → K} (f : Factors N m I b)

namespace Factors

theorem norm_sq (i j : X) : (f.a i j : K)^2 + (f.c i j : K)^2 = (m : K)^2 := by
  exact_mod_cast f.pythagoras i j

include f in
lemma scale_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr f.odd.pos.ne'

omit [CharZero K] in
include f in
lemma fourth_root : I ^ 4 = 1 := by
  have he := f.i_sq
  rw [show 4 = 2*2 by decide, pow_mul, he]
  norm_num

/-- The factor left by a pair of conjugations. At the second moment the
rational point is squared. At the fourth moment it disappears. -/
def target (r : ℕ) (i j : X) := if r = 2 then b i j ^ 2 else f.root i j ^ 4

lemma twisted_product {r : ℕ} (hr : r = 2 ∨ r = 4) (hN : 24 ∣ N)
    (σ τ : K ≃ₐ[ℚ] K) (hp : ∀ z : K, z = 0 ∨ z^N = 1 → σ z * τ z = z^r)
    (hi : r = 2 → ∀ u : K, u ^ 4 = 1 → τ u = u) (i j : X) :
    σ (b i j) * τ (b i j) = f.target r i j := by
  have hiN : I ^ N = 1 := by
    obtain ⟨k,hk⟩ := dvd_trans (by decide : 4 ∣ 24) hN
    rw [hk, pow_mul, f.fourth_root, one_pow]
  have hi' := hp I (.inr hiN)
  have he : σ ((m : K)*b i j) * τ ((m : K)*b i j) =
      (f.root i j)^r * (((f.a i j : K) + f.c i j * σ I) *
        ((f.a i j : K) + f.c i j * τ I)) := by
    rw [f.factor]
    simp only [map_mul, map_add, map_intCast]
    rw [mul_mul_mul_comm, hp _ (f.torsion i j)]
  simp only [map_mul, map_natCast] at he
  rw [mul_mul_mul_comm (m : K)] at he
  apply mul_left_cancel₀ (mul_ne_zero f.scale_ne f.scale_ne)
  rw [he]
  rcases hr with rfl|rfl
  · have ht := hi rfl I f.fourth_root
    rw [ht, sq] at hi'
    have hI : I ≠ 0 := by
      intro h
      have := f.i_sq
      simp [h] at this
    have hs := mul_right_cancel₀ hI hi'
    rw [hs, ht, ← sq, ← mul_pow, ← f.factor, mul_pow, target, ite_eq_left rfl, sq (m : K)]
  · rw [f.fourth_root] at hi'
    have ht : τ I ^ 2 = -1 := by rw [← map_pow, f.i_sq, map_neg, map_one]
    have hs : σ I = -(τ I) := by
      calc
        σ I = -(σ I * τ I) * τ I := by rw [neg_mul, mul_assoc, ← sq, ht]; ring
        _ = _ := by rw [hi', neg_mul, one_mul]
    rw [hs, target, ite_eq_right (by decide : (4 : ℕ) ≠ 2)]
    linear_combination f.root i j ^ 4 * (f.norm_sq i j - (f.c i j : K)^2 * ht)


variable [NeZero N]

omit [CharZero K] in
lemma root_integral (i j : X) : IsIntegral ℤ (f.root i j) := by
  rcases f.torsion i j with ht|ht
  · rw [ht]; exact isIntegral_zero
  apply IsIntegral.of_pow (NeZero.pos N)
  rw [ht]
  exact isIntegral_one

omit [CharZero K] [NeZero N] in
include f in
lemma axis_integral : IsIntegral ℤ I := by
  apply IsIntegral.of_pow (by decide : 0 < 4)
  rw [f.fourth_root]
  exact isIntegral_one

omit [CharZero K] in
include f in
lemma scaled_integral (i j : X) : IsIntegral ℤ ((m : K)*b i j) := by
  rw [f.factor]
  exact (f.root_integral i j).mul ((isIntegral_intCast _).add
    ((isIntegral_intCast _).mul f.axis_integral))

include f in
/-- The square of a Gaussian numerator differs from the square of the
hypotenuse by twice an algebraic integer. Squaring again gains a second two. -/
lemma fourth_difference (i j : X) :
    ∃ t : K, IsIntegral ℤ t ∧
      ((m : K)*b i j)^4 = (m : K)^4 * f.root i j ^ 4 + 4*t := by
  let y := (f.a i j : K) * f.c i j * I - (f.c i j : K)^2
  have hy : IsIntegral ℤ y :=
    (((isIntegral_intCast _).mul (isIntegral_intCast _)).mul f.axis_integral).sub
      ((isIntegral_intCast _).pow _)
  have he : ((f.a i j : K) + f.c i j * I)^2 = (m : K)^2 + 2*y := by
    unfold y
    linear_combination f.norm_sq i j + (f.c i j : K)^2 * f.i_sq
  refine ⟨f.root i j ^ 4 * (y^2 + (m : K)^2*y), ((f.root_integral i j).pow 4).mul
    ((hy.pow 2).add (((isIntegral_natCast _).pow 2).mul hy)), ?_⟩
  rw [f.factor, mul_pow, show ((f.a i j : K) + f.c i j * I)^4 =
    ((m : K)^2 + 2*y)^2 by rw [← he, ← pow_mul]]
  ring

lemma fourth_moment [Fintype X] (i : X) (h : ∑ j, f.root i j ^ 4 = 0) :
    ∃ t : K, IsIntegral ℤ t ∧ ∑ j, ((m : K)*b i j)^4 = 4*t := by
  choose t ht he using f.fourth_difference i
  refine ⟨∑ j, t j, IsIntegral.sum _ (fun j _ => ht j), ?_⟩
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, zero_add]

end Factors

end TruthMines.Results.MUBAngles
