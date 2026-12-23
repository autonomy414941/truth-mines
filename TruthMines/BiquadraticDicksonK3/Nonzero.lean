module

public import TruthMines.BiquadraticDicksonK3.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Nonvanishing at the generic point

The signed discriminant is nonzero by specializing a polynomial identity
at the simple branch point on the second curve. The two ratios do not
have eighth and twentieth powers one, respectively, by independence of the two covers.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

namespace Mark

variable (a : Mark K)

theorem specialize (f : K[X]) (h : f.eval₂ a.coef a.x = 0) (c : K) : f.eval c = 0 := by
  have he : f = 0 := by
    apply (transcendental_iff.mp (RatFunc.transcendental_X (K := K))) f
    apply a.i.injective
    rw [map_zero, aeval_def, RatFunc.algebraMap_eq_C, hom_eval₂]
    exact h
  rw [he, eval_zero]

theorem v_twentieth_ne (c : K) : a.v ^ 20 ≠ a.coef c := by
  intro he
  have h : branch (a.coef a.t) a.x ^ 2 = a.coef c := by
    rw [← a.v_pow, ← he, ← pow_mul]
  let f := ((X ^ 8 - 1) * (X ^ 8 - C a.t)) ^ 2 - C c * (X ^ 8) ^ 2
  have e : f.eval₂ a.coef a.x = 0 := by
    simp only [f, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one, eval₂_C]
    rw [← h, branch]
    field_simp [a.x_ne]
    ring
  have ht := a.specialize f e 0
  simp [f, a.t_ne] at ht

theorem slope_ne (c : K) :
    a.coef a.t / a.x ^ 8 - a.x ^ 8 ≠ a.coef c * a.v ^ 10 := by
  intro he
  let f := C a.t - (X ^ 8) ^ 2 - C c * ((X ^ 8 - 1) * (X ^ 8 - C a.t))
  have e : f.eval₂ a.coef a.x = 0 := by
    simp only [f, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_one, eval₂_C]
    have h : (a.x ^ 8 - 1) * (a.x ^ 8 - a.coef a.t) = a.v ^ 10 * a.x ^ 8 := by
      rw [a.v_pow, branch]
      field_simp [a.x_ne]
      ring
    rw [h, ← mul_assoc, ← he]
    field_simp [a.x_ne]
    ring
  have ht := a.specialize f e 1
  apply a.one_t
  have h : a.t - 1 = 0 := by simpa [f] using ht
  rw [sub_eq_zero.mp h, sub_self]

end Mark

omit [CharZero K] in
private theorem ratio_pow_ne {n : ℕ} {L : Type*} [Field L] (i : K →+* L) (x d : K) (y : L)
    (hd : d ≠ 0) (hy : y ≠ 0) (h : ∀ c, y ^ n ≠ i c) : (i x / (i d * y)) ^ n ≠ 1 := by
  intro he
  apply h ((x / d) ^ n)
  have hd' : i d ≠ 0 := by simpa using i.injective.ne hd
  rw [map_pow, map_div₀, div_pow]
  rw [div_pow, mul_pow, div_eq_iff (mul_ne_zero (pow_ne_zero _ hd') (pow_ne_zero _ hy)),
    one_mul] at he
  rw [he, mul_div_cancel_left₀ _ (pow_ne_zero _ hd')]

namespace Source

variable {p : Parameters K} (P : Source p)

/-- The open where the double-plane chart and the logarithmic Jacobian are regular. -/
structure Regular : Prop where
  q : P.q ≠ 0
  z : P.z - P.z⁻¹ ≠ 0
  s : P.s ^ 7 - P.s ^ 3 ≠ 0
  delta : P.delta ≠ 0

omit [CharZero K] in
theorem regular_of_powers (hz : P.z ^ 8 ≠ 1) (hs : P.s ^ 20 ≠ 1)
    (hd : P.delta ≠ 0) : P.Regular := by
  refine ⟨?_, ?_, ?_, hd⟩
  · intro e
    have he : P.z ^ 2 = -1 := by
      unfold q at e
      field_simp [P.z_ne] at e
      rw [mul_zero] at e
      exact eq_neg_of_add_eq_zero_left e
    apply hz
    rw [show 8 = 2 * 4 by decide, pow_mul, he]
    norm_num
  · intro e
    have he : P.z ^ 2 = 1 := by
      field_simp [P.z_ne] at e
      rw [mul_zero] at e
      exact sub_eq_zero.mp e
    apply hz
    rw [show 8 = 2 * 4 by decide, pow_mul, he, one_pow]
  · intro e
    have he : P.s ^ 4 = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero 3 P.s_ne)
      rw [← pow_add, one_mul]
      exact sub_eq_zero.mp e
    apply hs
    rw [show 20 = 4 * 5 by decide, pow_mul, he, one_pow]

omit [CharZero K] in
theorem Regular.w_ne {P : Source p} (h : P.Regular) : P.w ≠ 0 :=
  mul_ne_zero h.q (div_ne_zero (div_ne_zero h.delta p.one_t) (pow_ne_zero _ P.s_ne))

end Source

namespace Parameters

variable (p : Parameters K)

theorem z_eighth_ne : p.generic.z ^ 8 ≠ 1 :=
  ratio_pow_ne p.right.coef p.left.x (p.left.coef p.a) p.right.x
    (by simpa using p.left.coef.injective.ne p.a_ne) p.right.x_ne
    (fun c => p.right.x_pow_ne c (by decide))

theorem s_twentieth_ne : p.generic.s ^ 20 ≠ 1 :=
  ratio_pow_ne p.right.coef p.left.v (p.left.coef p.d) p.right.v
    (by simpa using p.left.coef.injective.ne p.d_ne) p.right.v_ne p.right.v_twentieth_ne

theorem delta_ne : p.generic.delta ≠ 0 := by
  intro he
  apply p.right.slope_ne ((p.left.coef p.t / p.left.x ^ 8 - p.left.x ^ 8) / p.left.v ^ 10)
  rw [map_div₀, map_sub, map_div₀, map_pow, map_pow]
  let P := p.generic
  let a := p.map p.const
  change a.u / P.y ^ 8 - P.y ^ 8 = (a.t / P.x ^ 8 - P.x ^ 8) / P.v₁ ^ 10 * P.v₂ ^ 10
  change (a.t / P.x ^ 8 - P.x ^ 8) - P.v₁ ^ 10 / P.v₂ ^ 10 * (a.u / P.y ^ 8 - P.y ^ 8) = 0 at he
  rw [sub_eq_zero.mp he]
  field_simp [P.v₁_ne, P.v₂_ne]

theorem regular : p.generic.Regular :=
  p.generic.regular_of_powers p.z_eighth_ne p.s_twentieth_ne p.delta_ne

end Parameters


end TruthMines.BiquadraticDicksonK3
