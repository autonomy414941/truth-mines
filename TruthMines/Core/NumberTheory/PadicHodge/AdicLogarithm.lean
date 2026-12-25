module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.ReesAlgebra
public import Mathlib.Tactic.FieldSimp

/-!
# The logarithm on a complete `ℚ`-algebra

Let `B` be a commutative `ℚ`-algebra which is complete for an ideal `I`. For `u ∈ 1 + I` the series
`log u = ∑ (-1) ^ n (u - 1) ^ (n + 1) / (n + 1)` converges for the `I`-adic topology. Its partial
sums are the values of the truncations of Mathlib's power series `PowerSeries.log`. The limit is
taken with `IsPrecomplete`, so `B` needs no topology.

* `adicLog_sub_logPartial_mem`: the partial sums approximate `adicLog I u`;
* `adicLog_mul`: `log (u v) = log u + log v`;
* `map_adicLog`: compatibility with ring homomorphisms.

The addition formula is proved for partial sums: `log (1 + xT) + log (1 + yT)` and
`log ((1 + xT) (1 + yT))` have the same derivative in `T`, and the coefficient of `T ^ k` of each
partial sum lies in `I ^ k`.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Polynomial

section Partial

variable {B : Type*} [CommRing B] [Algebra ℚ B]

/-- The partial sum of degree `N` of the series `log (1 + x)`. -/
noncomputable def logPartial (N : ℕ) (x : B) : B :=
  ((PowerSeries.log B).trunc (N + 1)).eval x

theorem logPartial_eq_sum (N : ℕ) (x : B) :
    logPartial N x = ∑ n ∈ Finset.range N, ((-1 : ℚ) ^ n / (n + 1)) • x ^ (n + 1) := by
  rw [logPartial, eval, PowerSeries.eval₂_trunc_eq_sum_range, Finset.sum_range_succ']
  simp only [PowerSeries.coeff_log, RingHom.id_apply, Nat.succ_ne_zero, ite_false, ite_true, zero_mul,
    add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Algebra.smul_def, pow_add (-1 : ℚ) n 2]
  norm_num

theorem logPartial_succ (N : ℕ) (x : B) :
    logPartial (N + 1) x = logPartial N x + ((-1 : ℚ) ^ N / (N + 1)) • x ^ (N + 1) := by
  rw [logPartial_eq_sum, logPartial_eq_sum, Finset.sum_range_succ]

@[simp]
theorem logPartial_zero_left (x : B) : logPartial 0 x = 0 := by simp [logPartial_eq_sum]

@[simp]
theorem logPartial_one (x : B) : logPartial 1 x = x := by simp [logPartial_eq_sum]

theorem map_logPartial {B' : Type*} [CommRing B'] [Algebra ℚ B'] (f : B →+* B') (N : ℕ) (x : B) :
    f (logPartial N x) = logPartial N (f x) := by
  simp only [logPartial_eq_sum, map_sum, map_rat_smul, map_pow]

/-- The denominators of the `N`-th partial sum divide `N!`. -/
theorem exists_factorial_mul_logPartial_eq {A : Type*} [CommRing A] (f : A →+* B) (N : ℕ) (x : A) :
    ∃ z : A, (N.factorial : B) * logPartial N (f x) = f z := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(N + 1 : ℕ) * z + (N.factorial : A) * ((-1) ^ N * x ^ (N + 1)), ?_⟩
    have h1 : (((N + 1).factorial : ℕ) : B) * (((-1 : ℚ) ^ N / (N + 1)) • f x ^ (N + 1)) =
        (N.factorial : B) * ((-1) ^ N * f x ^ (N + 1)) := by
      have h2 : (((N + 1).factorial : ℕ) : B) * algebraMap ℚ B ((-1 : ℚ) ^ N / (N + 1)) =
          (N.factorial : B) * (-1) ^ N := by
        have h3 : (((N + 1).factorial : ℕ) : ℚ) * ((-1 : ℚ) ^ N / (N + 1)) =
            (N.factorial : ℚ) * (-1) ^ N := by
          rw [Nat.factorial_succ]
          push_cast
          field_simp
        simpa using congrArg (algebraMap ℚ B) h3
      rw [Algebra.smul_def, ← mul_assoc, h2, mul_assoc]
    rw [logPartial_succ, mul_add, h1, map_add, map_mul, ← hz, Nat.factorial_succ]
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one]
    push_cast
    ring

/-- The derivative of a partial sum, multiplied by `1 + u`, is a geometric sum. -/
theorem one_add_mul_derivative_logPartial (N : ℕ) (u : B[X]) :
    (1 + u) * derivative (logPartial N u) = derivative u * (1 - (-u) ^ N) := by
  have h : derivative (logPartial N u) = derivative u * ∑ n ∈ Finset.range N, (-u) ^ n := by
    rw [logPartial_eq_sum, derivative_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    rw [derivative_smul, derivative_pow, Nat.add_sub_cancel, neg_pow u n]
    have h1 : (C ((n + 1 : ℕ) : B) : B[X]) = ((n : ℚ) + 1) • (1 : B[X]) := by
      rw [Algebra.smul_def, mul_one]
      simp
    have h2 : ((-1 : B[X]) ^ n) = ((-1 : ℚ) ^ n) • (1 : B[X]) := by
      rw [Algebra.smul_def, mul_one]
      simp
    rw [h1, h2]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul]
    rw [div_mul_cancel₀ _ hn, mul_comm]
  rw [h, mul_left_comm]
  congr 1
  have := mul_neg_geom_sum (-u) N
  rwa [sub_neg_eq_add] at this

end Partial

section Ideal

variable {B : Type*} [CommRing B] [Algebra ℚ B] (I : Ideal B)

theorem logPartial_sub_mem {x : B} (hx : x ∈ I) {m n : ℕ} (hmn : m ≤ n) :
    logPartial n x - logPartial m x ∈ I ^ (m + 1) := by
  rw [logPartial_eq_sum, logPartial_eq_sum, ← Finset.sum_range_add_sum_Ico _ hmn,
    add_sub_cancel_left]
  refine Ideal.sum_mem _ fun k hk => ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right
    (Nat.succ_le_succ (Finset.mem_Ico.1 hk).1) (Ideal.pow_mem_pow hx _))

omit [Algebra ℚ B] in
/-- A polynomial whose `k`-th coefficient is in `I ^ k` and whose first coefficients vanish has a
small value at `1`. -/
theorem eval_one_mem_pow {P : B[X]} (hP : P ∈ reesAlgebra I) {N : ℕ}
    (hN : ∀ k ≤ N, P.coeff k = 0) : P.eval 1 ∈ I ^ (N + 1) := by
  rw [eval_eq_sum_range]
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [one_pow, mul_one]
  rcases le_or_gt k N with hk | hk
  · rw [hN k hk]
    exact zero_mem _
  · exact Ideal.pow_le_pow_right hk ((mem_reesAlgebra_iff I P).1 hP k)

/-- The addition formula for partial sums. -/
theorem logPartial_add_sub_mem {x y : B} (hx : x ∈ I) (hy : y ∈ I) (N : ℕ) :
    logPartial N x + logPartial N y - logPartial N (x + y + x * y) ∈ I ^ (N + 1) := by
  let u : B[X] := C x * X
  let v : B[X] := C y * X
  let w : B[X] := u + v + u * v
  let P : B[X] := logPartial N u + logPartial N v - logPartial N w
  have hev : P.eval 1 = logPartial N x + logPartial N y - logPartial N (x + y + x * y) := by
    change evalRingHom 1 P = _
    simp only [P, w, map_sub, map_add, map_mul, map_logPartial]
    simp [u, v]
  rw [← hev]
  have hmon {z : B} (hz : z ∈ I) : C z * X ∈ reesAlgebra I := by
    have h : monomial 1 z ∈ reesAlgebra I :=
      reesAlgebra.monomial_mem.2 (by rwa [pow_one])
    rwa [← C_mul_X_eq_monomial] at h
  have hu : u ∈ reesAlgebra I := hmon hx
  have hv : v ∈ reesAlgebra I := hmon hy
  have hw : w ∈ reesAlgebra I := add_mem (add_mem hu hv) (mul_mem hu hv)
  have hlog {z : B[X]} (hz : z ∈ reesAlgebra I) : logPartial N z ∈ reesAlgebra I := by
    rw [logPartial_eq_sum]
    refine sum_mem fun n _ => ?_
    have h : ((-1 : ℚ) ^ n / (n + 1)) • z ^ (n + 1) =
        algebraMap B B[X] (algebraMap ℚ B ((-1 : ℚ) ^ n / (n + 1))) * z ^ (n + 1) := by
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
    rw [h]
    exact mul_mem (algebraMap_mem _ _) (pow_mem hz _)
  refine eval_one_mem_pow I (sub_mem (add_mem (hlog hu) (hlog hv)) (hlog hw)) ?_
  -- the derivative of `P` is divisible by `X ^ N`
  have hXu : X ∣ u := dvd_mul_left _ _
  have hXv : X ∣ v := dvd_mul_left _ _
  have hXw : X ∣ w := dvd_add (dvd_add hXu hXv) (hXu.mul_right v)
  have hfac : (1 + w) = (1 + u) * (1 + v) := by simp only [w]; ring
  have hdvd : X ^ N ∣ (1 + w) * derivative P := by
    have hu' := one_add_mul_derivative_logPartial N u
    have hv' := one_add_mul_derivative_logPartial N v
    have hw' := one_add_mul_derivative_logPartial N w
    have hdw : derivative w = derivative u * (1 + v) + derivative v * (1 + u) := by
      simp only [w, derivative_add, derivative_mul]
      ring
    have hkey : (1 + w) * derivative P =
        derivative w * (-w) ^ N - (1 + v) * derivative u * (-u) ^ N
          - (1 + u) * derivative v * (-v) ^ N := by
      calc (1 + w) * derivative P
          = (1 + v) * ((1 + u) * derivative (logPartial N u))
            + (1 + u) * ((1 + v) * derivative (logPartial N v))
            - (1 + w) * derivative (logPartial N w) := by
              simp only [P, derivative_sub, derivative_add, hfac]
              ring
        _ = _ := by
              rw [hu', hv', hw', hdw]
              ring
    rw [hkey]
    refine dvd_sub (dvd_sub ?_ ?_) ?_
    · exact (pow_dvd_pow_of_dvd (hXw.neg_right) N).mul_left _
    · exact (pow_dvd_pow_of_dvd (hXu.neg_right) N).mul_left _
    · exact (pow_dvd_pow_of_dvd (hXv.neg_right) N).mul_left _
  have hcop : IsCoprime (X ^ N) (1 + w) := by
    refine IsCoprime.pow_left ?_
    obtain ⟨c, hc⟩ := hXw
    exact ⟨-c, 1, by rw [hc]; ring⟩
  have hder : X ^ N ∣ derivative P := hcop.dvd_of_dvd_mul_left hdvd
  intro k hk
  rcases k with _ | k
  · have h0 : evalRingHom 0 P = 0 := by
      simp only [P, w, map_sub, map_add, map_mul, map_logPartial]
      simp [u, v, logPartial_eq_sum]
    rw [coeff_zero_eq_eval_zero]
    exact h0
  · have h1 := X_pow_dvd_iff.1 hder k (Nat.lt_of_succ_le hk)
    rw [coeff_derivative] at h1
    have hunit : IsUnit ((k : B) + 1) := by
      have h2 : ((k : B) + 1) = algebraMap ℚ B ((k : ℚ) + 1) := by simp
      rw [h2]
      exact (IsUnit.mk0 _ (by positivity)).map _
    exact (hunit.mul_left_eq_zero).1 h1

end Ideal

section Complete

variable {B : Type*} [CommRing B] [Algebra ℚ B] (I : Ideal B)

theorem exists_adicLog [IsPrecomplete I B] {u : B} (hu : u - 1 ∈ I) :
    ∃ L : B, ∀ N, L - logPartial N (u - 1) ∈ I ^ (N + 1) := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) (M := B) inferInstance
    (f := fun N => logPartial N (u - 1)) (fun {m n} hmn => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub]
      exact neg_mem (Ideal.pow_le_pow_right m.le_succ (logPartial_sub_mem I hu hmn)))
  refine ⟨L, fun N => ?_⟩
  have h := hL (N + 1)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
  have h2 := sub_mem (logPartial_sub_mem I hu N.le_succ) h
  simpa using h2

open scoped Classical in
/-- The logarithm of an element `u` of `1 + I`, for the `I`-adic topology. It is `0` if
`u ∉ 1 + I`. -/
noncomputable def adicLog [IsPrecomplete I B] (u : B) : B :=
  if hu : u - 1 ∈ I then (exists_adicLog I hu).choose else 0

theorem adicLog_sub_logPartial_mem [IsPrecomplete I B] {u : B} (hu : u - 1 ∈ I) (N : ℕ) :
    adicLog I u - logPartial N (u - 1) ∈ I ^ (N + 1) := by
  rw [adicLog, dite_eq_left hu]
  exact (exists_adicLog I hu).choose_spec N

variable [IsAdicComplete I B]

omit [Algebra ℚ B] in
theorem eq_zero_of_forall_mem_pow {x : B} (h : ∀ N, x ∈ I ^ (N + 1)) : x = 0 := by
  refine IsHausdorff.haus (I := I) inferInstance x fun n => ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero]
  exact Ideal.pow_le_pow_right n.le_succ (h n)

theorem eq_adicLog {u L : B} (hu : u - 1 ∈ I)
    (hL : ∀ N, L - logPartial N (u - 1) ∈ I ^ (N + 1)) : L = adicLog I u := by
  refine sub_eq_zero.1 (eq_zero_of_forall_mem_pow I fun N => ?_)
  have := sub_mem (hL N) (adicLog_sub_logPartial_mem I hu N)
  simpa using this

theorem adicLog_mem {u : B} (hu : u - 1 ∈ I) : adicLog I u ∈ I := by
  have := adicLog_sub_logPartial_mem I hu 0
  simpa using this

/-- `log u ≡ u - 1` modulo `I ^ 2`. -/
theorem adicLog_sub_mem {u : B} (hu : u - 1 ∈ I) : adicLog I u - (u - 1) ∈ I ^ 2 := by
  simpa using adicLog_sub_logPartial_mem I hu 1

/-- **`log (u v) = log u + log v`** on `1 + I`. -/
theorem adicLog_mul {u v : B} (hu : u - 1 ∈ I) (hv : v - 1 ∈ I) :
    adicLog I (u * v) = adicLog I u + adicLog I v := by
  have huv : u * v - 1 = (u - 1) + (v - 1) + (u - 1) * (v - 1) := by ring
  refine (eq_adicLog I ?_ fun N => ?_).symm
  · rw [huv]
    exact add_mem (add_mem hu hv) (I.mul_mem_right _ hu)
  · have h1 := adicLog_sub_logPartial_mem I hu N
    have h2 := adicLog_sub_logPartial_mem I hv N
    have h3 := logPartial_add_sub_mem I hu hv N
    rw [huv]
    have := add_mem (add_mem h1 h2) h3
    refine (congrArg (· ∈ I ^ (N + 1)) ?_).mp this
    ring

omit [Algebra ℚ B] [IsAdicComplete I B] in
theorem pow_sub_one_mem {u : B} (hu : u - 1 ∈ I) (n : ℕ) : u ^ n - 1 ∈ I :=
  Ideal.mem_of_dvd _ (sub_one_dvd_pow_sub_one u n) hu

@[simp]
theorem adicLog_one : adicLog I (1 : B) = 0 := by
  refine (eq_adicLog I (by simp) fun N => ?_).symm
  simp [logPartial_eq_sum]

theorem adicLog_pow {u : B} (hu : u - 1 ∈ I) (n : ℕ) : adicLog I (u ^ n) = n * adicLog I u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, adicLog_mul I (pow_sub_one_mem I hu n) hu, ih]
    push_cast
    ring

/-- The logarithm commutes with ring homomorphisms which respect the ideals. -/
theorem map_adicLog {B' : Type*} [CommRing B'] [Algebra ℚ B'] {I' : Ideal B'}
    [IsAdicComplete I' B'] (f : B →+* B') (hf : I ≤ I'.comap f) {u : B} (hu : u - 1 ∈ I) :
    f (adicLog I u) = adicLog I' (f u) := by
  have hfu : f u - 1 ∈ I' := by simpa using hf hu
  refine eq_adicLog I' hfu fun N => ?_
  have h1 : I ^ (N + 1) ≤ (I' ^ (N + 1)).comap f :=
    (Ideal.pow_right_mono hf _).trans (Ideal.le_comap_pow f _)
  have h2 := h1 (adicLog_sub_logPartial_mem I hu N)
  rwa [Ideal.mem_comap, map_sub, map_logPartial, map_sub, map_one] at h2

end Complete

end TruthMines.Core.NumberTheory.PadicHodge
