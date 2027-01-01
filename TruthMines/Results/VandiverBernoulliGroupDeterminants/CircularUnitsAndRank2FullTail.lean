module

public import TruthMines.Results.VandiverBernoulliGroupDeterminants.TruncatedPowerSeriesAndCircularUnits
public import TruthMines.Results.VandiverBernoulliGroupDeterminants.ProjectiveLineFourierAndPrime5Witness
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Circular Units, Projective-Line Moment Reconstruction, and Panraksa's Proposition 4.8 (`p ≥ 7`)

For every prime `p ≥ 7` and every exponent `r ≥ 1` with `2r + 1 ≤ p - 2` admissible for
`bernoulliIrregularIndices p`, this module constructs in pure-kernel Lean 4 an integer vector
`v : ElemAbelianGroup p 2 → ℤ` satisfying:
* augmentation matching `∑ x, v x = p^2 = |C_p × C_p|` (for multiplier `n = 1`), and
* exact integer group determinant `groupDet v = p^{p + 3 + 2r}` (and `p^{p + 3 + 2r} * n` for
  arbitrary `n : ℤ`),

formalizing Proposition 4.8 of Chatchawan Panraksa, *Bernoulli numbers and the integer group
determinants of `C_p × C_p`* (`arXiv:2610.15262v2`, November 2026) directly over the cyclic group
ring `(ZMod p → ℤ)` without division by `Φ_p(X)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.VandiverBernoulliGroupDeterminants

open scoped BigOperators
open TruthMines.Core.GroupTheory (prod_zmod_one_sub_pow_isPrimitiveRoot)
open Finset PowerSeries Polynomial

/-! ## Cyclic group ring `(ZMod p → ℤ)` and its three homomorphisms -/

/-- Multiplicative identity `1` in the cyclic group ring `ℤ[ZMod p]`. -/
def cycOne {p : ℕ} [NeZero p] : ZMod p → ℤ :=
  fun t => if t = 0 then 1 else 0

/-- Cyclic convolution `(u * v)(t) = ∑_{x ∈ ZMod p} u(x) v(t - x)` on `ℤ[ZMod p]`. -/
def cycMul {p : ℕ} [NeZero p] (u v : ZMod p → ℤ) : ZMod p → ℤ :=
  fun t => ∑ x : ZMod p, u x * v (t - x)

/-- Iterated cyclic convolution power `u^m` in `ℤ[ZMod p]`. -/
def cycPow {p : ℕ} [NeZero p] (u : ZMod p → ℤ) : ℕ → (ZMod p → ℤ)
  | 0 => cycOne
  | m + 1 => cycMul (cycPow u m) u

/-- Finite product of `Fin m`-indexed elements in `ℤ[ZMod p]`. -/
def cycFinProd {p : ℕ} [NeZero p] : ∀ {m : ℕ}, (Fin m → (ZMod p → ℤ)) → (ZMod p → ℤ)
  | 0, _ => cycOne
  | _ + 1, f => cycMul (f 0) (cycFinProd (fun i => f i.succ))

/-- Augmentation `∑_{t ∈ ZMod p} u(t)` of `u ∈ ℤ[ZMod p]`. -/
def cycAug {p : ℕ} [NeZero p] (u : ZMod p → ℤ) : ℤ :=
  ∑ t : ZMod p, u t

theorem cycAug_one {p : ℕ} [NeZero p] : cycAug (cycOne (p := p)) = 1 := by
  simp [cycAug, cycOne]

theorem cycAug_mul {p : ℕ} [NeZero p] (u v : ZMod p → ℤ) :
    cycAug (cycMul u v) = cycAug u * cycAug v := by
  unfold cycAug cycMul
  rw [Finset.sum_comm]
  have hinner : ∀ x : ZMod p, ∑ t : ZMod p, u x * v (t - x) = u x * ∑ y : ZMod p, v y := by
    intro x
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight x) (fun t => v (t - x)) v (fun _ => rfl)
  simp_rw [hinner, ← Finset.sum_mul]

theorem cycMul_assoc {p : ℕ} [NeZero p] (u v w : ZMod p → ℤ) :
    cycMul (cycMul u v) w = cycMul u (cycMul v w) := by
  ext t
  unfold cycMul
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.addLeft x)
    (fun z => u x * (v z * w (t - x - z)))
    (fun y => u x * v (y - x) * w (t - y))
    fun z => ?_
  have hsub : t - (x + z) = t - x - z := by ring
  change u x * (v z * w (t - x - z)) = u x * v ((x + z) - x) * w (t - (x + z))
  rw [add_sub_cancel_left, hsub]
  ring

theorem cycMul_one {p : ℕ} [NeZero p] (u : ZMod p → ℤ) :
    cycMul u cycOne = u := by
  ext t
  unfold cycMul cycOne
  rw [Finset.sum_eq_single t]
  · simp
  · intro x _ hxt
    have hne : t - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxt)
    simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ t))

theorem cycPow_add {p : ℕ} [NeZero p] (u : ZMod p → ℤ) (A : ℕ) :
    ∀ B : ℕ, cycPow u (A + B) = cycMul (cycPow u A) (cycPow u B)
  | 0 => by rw [Nat.add_zero, cycPow, cycMul_one]
  | B + 1 => by rw [Nat.add_succ, cycPow, cycPow_add u A B, cycPow, cycMul_assoc]

theorem cycPow_mul {p : ℕ} [NeZero p] (u : ZMod p → ℤ) (A : ℕ) :
    ∀ B : ℕ, cycPow u (A * B) = cycPow (cycPow u A) B
  | 0 => rfl
  | B + 1 => by rw [Nat.mul_succ, cycPow_add, cycPow, cycPow_mul u A B]

theorem cycAug_pow {p : ℕ} [NeZero p] (u : ZMod p → ℤ) :
    ∀ m : ℕ, cycAug (cycPow u m) = (cycAug u) ^ m
  | 0 => by rw [cycPow, pow_zero]; exact cycAug_one
  | m + 1 => by rw [cycPow, cycAug_mul, cycAug_pow u m, pow_succ]

/-- Cyclotomic character evaluation `∑_{t ∈ ZMod p} u(t) ζ^{(c t).val}` over `K`. -/
def cycEval {K : Type*} [CommRing K] {p : ℕ} [NeZero p] (ζ : K) (c : ZMod p)
    (u : ZMod p → ℤ) : K :=
  ∑ t : ZMod p, (u t : K) * ζ ^ (c * t).val

theorem cycEval_one {K : Type*} [CommRing K] {p : ℕ} [NeZero p] (ζ : K) (c : ZMod p) :
    cycEval ζ c (cycOne (p := p)) = 1 := by
  simp [cycEval, cycOne]

theorem cycEval_mul {K : Type*} [CommRing K] {p : ℕ} [NeZero p] {ζ : K}
    (h1 : ζ ^ p = 1) (c : ZMod p) (u v : ZMod p → ℤ) :
    cycEval ζ c (cycMul u v) = cycEval ζ c u * cycEval ζ c v := by
  have hpow_mod : ∀ n : ℕ, ζ ^ (n % p) = ζ ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, h1, one_pow, one_mul]
  have hadd : ∀ a b : ZMod p, ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
    intro a b; rw [ZMod.val_add, hpow_mod, pow_add]
  unfold cycEval cycMul
  simp_rw [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x : ZMod p,
      ∑ t : ZMod p, (u x : K) * (v (t - x) : K) * ζ ^ (c * t).val =
        ((u x : K) * ζ ^ (c * x).val) * ∑ y : ZMod p, (v y : K) * ζ ^ (c * y).val := by
    intro x
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight x)
      (fun t => (u x : K) * (v (t - x) : K) * ζ ^ (c * t).val)
      (fun y => ((u x : K) * ζ ^ (c * x).val) * ((v y : K) * ζ ^ (c * y).val))
      fun t => ?_
    change (u x : K) * (v (t - x) : K) * ζ ^ (c * t).val =
      ((u x : K) * ζ ^ (c * x).val) * ((v (t - x) : K) * ζ ^ (c * (t - x)).val)
    have hexp : ζ ^ (c * x).val * ζ ^ (c * (t - x)).val = ζ ^ (c * t).val := by
      rw [← hadd, show c * x + c * (t - x) = c * t by ring]
    calc
      (u x : K) * (v (t - x) : K) * ζ ^ (c * t).val
        = (u x : K) * (v (t - x) : K) * (ζ ^ (c * x).val * ζ ^ (c * (t - x)).val) := by rw [hexp]
      _ = ((u x : K) * ζ ^ (c * x).val) * ((v (t - x) : K) * ζ ^ (c * (t - x)).val) := by ring
  simp_rw [hinner]

theorem cycEval_pow {K : Type*} [CommRing K] {p : ℕ} [NeZero p] {ζ : K}
    (h1 : ζ ^ p = 1) (c : ZMod p) (u : ZMod p → ℤ) :
    ∀ m : ℕ, cycEval ζ c (cycPow u m) = (cycEval ζ c u) ^ m
  | 0 => by rw [cycPow, pow_zero]; exact cycEval_one ζ c
  | m + 1 => by rw [cycPow, cycEval_mul h1, cycEval_pow h1 c u m, pow_succ]

theorem cycEval_finProd {K : Type*} [CommRing K] {p : ℕ} [NeZero p] {ζ : K}
    (h1 : ζ ^ p = 1) (c : ZMod p) :
    ∀ {m : ℕ} (f : Fin m → (ZMod p → ℤ)),
      cycEval ζ c (cycFinProd f) = ∏ i : Fin m, cycEval ζ c (f i)
  | 0, _ => by simp [cycFinProd, cycEval_one]
  | _ + 1, f => by
    rw [cycFinProd, cycEval_mul h1, cycEval_finProd h1 c, Fin.prod_univ_succ]

/-- Truncated exponential power-series evaluation
`Φ_u(T) = ∑_{t ∈ ZMod p} (u(t) : ZMod p) expTrunc p (t T) ∈ PowerSeries (ZMod p)`. -/
noncomputable def cycSeries (p : ℕ) [NeZero p] (u : ZMod p → ℤ) : PowerSeries (ZMod p) :=
  ∑ t : ZMod p, PowerSeries.C (u t : ZMod p) *
    expTrunc p (PowerSeries.C t * PowerSeries.X)

theorem coeff_cycSeries_lt {p k : ℕ} [NeZero p] (hk : k < p) (u : ZMod p → ℤ) :
    PowerSeries.coeff k (cycSeries p u) =
      ((k.factorial : ZMod p))⁻¹ * ∑ t : ZMod p, (u t : ZMod p) * t ^ k := by
  unfold cycSeries expTrunc
  simp only [map_sum, PowerSeries.coeff_C_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    simp; ring
  · intro m _ hmk
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    simp [Ne.symm hmk]
  · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hk))

theorem cycSeries_one (p : ℕ) [Fact p.Prime] :
    cycSeries p (cycOne (p := p)) = 1 := by
  have hp : p.Prime := Fact.out
  unfold cycSeries cycOne
  rw [Finset.sum_eq_single (0 : ZMod p)]
  · simp only [↓reduceIte, Int.cast_one, map_one, one_mul, map_zero, zero_mul]
    unfold expTrunc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
    have hr : ∑ m ∈ (Finset.range p).erase 0,
        PowerSeries.C (((m.factorial : ZMod p))⁻¹) * (0 : PowerSeries (ZMod p)) ^ m = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [zero_pow (Finset.mem_erase.mp hm).1, mul_zero]
    rw [hr, add_zero]; simp
  · intro t _ ht0; simp [ht0]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))

theorem eqMod_cycSeries_mul {p : ℕ} [Fact p.Prime] (u v : ZMod p → ℤ) :
    EqMod p (cycSeries p (cycMul u v)) (cycSeries p u * cycSeries p v) := by
  unfold cycSeries cycMul
  simp_rw [Int.cast_sum, Int.cast_mul, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap : (∑ x : ZMod p, ∑ t : ZMod p,
      PowerSeries.C ((u x : ZMod p) * (v (t - x) : ZMod p)) *
        expTrunc p (PowerSeries.C t * PowerSeries.X)) =
      ∑ x : ZMod p, ∑ y : ZMod p,
        PowerSeries.C ((u x : ZMod p) * (v y : ZMod p)) *
          expTrunc p (PowerSeries.C (x + y) * PowerSeries.X) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Fintype.sum_equiv (Equiv.subRight x)
      (fun t => PowerSeries.C ((u x : ZMod p) * (v (t - x) : ZMod p)) *
        expTrunc p (PowerSeries.C t * PowerSeries.X))
      (fun y => PowerSeries.C ((u x : ZMod p) * (v y : ZMod p)) *
        expTrunc p (PowerSeries.C (x + y) * PowerSeries.X))
      fun t => by simp
  rw [hswap]
  simp_rw [Finset.mul_sum]
  intro k hk
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hexp := expTrunc_add (p := p)
    (L₁ := PowerSeries.C x * PowerSeries.X) (L₂ := PowerSeries.C y * PowerSeries.X)
    (by simp) (by simp)
  have hlin : PowerSeries.C (x + y) * PowerSeries.X =
      PowerSeries.C x * PowerSeries.X + PowerSeries.C y * PowerSeries.X := by
    rw [map_add, add_mul]
  rw [hlin]
  have hterm : EqMod p
      (PowerSeries.C ((u x : ZMod p) * (v y : ZMod p)) *
        expTrunc p (PowerSeries.C x * PowerSeries.X + PowerSeries.C y * PowerSeries.X))
      ((PowerSeries.C (u x : ZMod p) * expTrunc p (PowerSeries.C x * PowerSeries.X)) *
        (PowerSeries.C (v y : ZMod p) * expTrunc p (PowerSeries.C y * PowerSeries.X))) := by
    have hr : (PowerSeries.C (u x : ZMod p) * expTrunc p (PowerSeries.C x * PowerSeries.X)) *
        (PowerSeries.C (v y : ZMod p) * expTrunc p (PowerSeries.C y * PowerSeries.X)) =
        PowerSeries.C ((u x : ZMod p) * (v y : ZMod p)) *
          (expTrunc p (PowerSeries.C x * PowerSeries.X) *
            expTrunc p (PowerSeries.C y * PowerSeries.X)) := by
      rw [map_mul]; ring
    rw [hr]
    exact eqMod_C_mul _ hexp
  exact hterm k hk

theorem eqMod_cycSeries_pow {p : ℕ} [Fact p.Prime] (u : ZMod p → ℤ) :
    ∀ m : ℕ, EqMod p (cycSeries p (cycPow u m)) ((cycSeries p u) ^ m)
  | 0 => by rw [cycPow, pow_zero, cycSeries_one]; exact eqMod_refl p 1
  | m + 1 => by
    rw [cycPow, pow_succ]
    exact eqMod_trans (eqMod_cycSeries_mul _ _)
      (eqMod_mul (eqMod_cycSeries_pow u m) (eqMod_refl p _))

theorem eqMod_cycSeries_finProd {p : ℕ} [Fact p.Prime] :
    ∀ {m : ℕ} (f : Fin m → (ZMod p → ℤ)),
      EqMod p (cycSeries p (cycFinProd f)) (∏ i : Fin m, cycSeries p (f i))
  | 0, _ => by simp [cycFinProd, cycSeries_one, eqMod_refl]
  | _ + 1, f => by
    rw [cycFinProd, Fin.prod_univ_succ]
    exact eqMod_trans (eqMod_cycSeries_mul _ _)
      (eqMod_mul (eqMod_refl p _) (eqMod_cycSeries_finProd _))

/-! ## Circular-Unit Generators in `ℤ[ZMod p]` and Surjectivity of Mod-`p` Logarithms -/

/-- `-1` in `ℤ[ZMod p]`. -/
def cycNegOne {p : ℕ} [NeZero p] : ZMod p → ℤ :=
  fun t => if t = 0 then -1 else 0

/-- Monomial `X^m` (`δ_m`) in `ℤ[ZMod p]`. -/
def cycDelta {p : ℕ} [NeZero p] (m : ZMod p) : ZMod p → ℤ :=
  fun t => if t = m then 1 else 0

/-- `1 - X` in `ℤ[ZMod p]`. -/
def cycOneSubX {p : ℕ} [NeZero p] : ZMod p → ℤ :=
  fun t => (if t = 0 then 1 else 0) - (if t = 1 then 1 else 0)

/-- Circular unit numerator `U_a = ∑_{j=0}^{a-1} X^j` in `ℤ[ZMod p]` for `1 ≤ a < p`. -/
def cycUnitGen {p : ℕ} [NeZero p] (a : ℕ) : ZMod p → ℤ :=
  fun t => if t.val < a then 1 else 0

theorem cycAug_oneSubX {p : ℕ} [NeZero p] : cycAug (cycOneSubX (p := p)) = 0 := by
  simp [cycAug, cycOneSubX, Finset.sum_sub_distrib]

theorem cycEval_negOne {K : Type*} [CommRing K] {p : ℕ} [NeZero p] (ζ : K) (c : ZMod p) :
    cycEval ζ c (cycNegOne (p := p)) = -1 := by
  simp [cycEval, cycNegOne]

theorem cycEval_delta {K : Type*} [CommRing K] {p : ℕ} [NeZero p] (ζ : K) (c m : ZMod p) :
    cycEval ζ c (cycDelta m) = ζ ^ (c * m).val := by
  simp [cycEval, cycDelta]

theorem cycEval_oneSubX {K : Type*} [CommRing K] {p : ℕ} [NeZero p] (ζ : K) (c : ZMod p) :
    cycEval ζ c (cycOneSubX (p := p)) = 1 - ζ ^ c.val := by
  unfold cycEval cycOneSubX
  simp [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem cycSeries_negOne (p : ℕ) [Fact p.Prime] :
    cycSeries p (cycNegOne (p := p)) = -1 := by
  have h1 := cycSeries_one p
  have hneg : cycSeries p (cycNegOne (p := p)) = -cycSeries p (cycOne (p := p)) := by
    unfold cycSeries cycNegOne cycOne
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : t = 0 <;> simp [ht]
  rw [hneg, h1]

theorem cycSeries_delta (p : ℕ) [NeZero p] (m : ZMod p) :
    cycSeries p (cycDelta m) = expTrunc p (PowerSeries.C m * PowerSeries.X) := by
  unfold cycSeries cycDelta
  rw [Finset.sum_eq_single m]
  · simp
  · intro t _ htm; simp [htm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ m))

theorem cycSeries_oneSubX {p : ℕ} [Fact p.Prime] (hp_odd : 3 ≤ p) :
    cycSeries p (cycOneSubX (p := p)) = -(PowerSeries.X * expDivSeries p) := by
  have hp : p.Prime := Fact.out
  have h01 : (0 : ZMod p) ≠ (1 : ZMod p) := by
    intro h; have hv := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hsplit : cycSeries p (cycOneSubX (p := p)) =
      cycSeries p (cycOne (p := p)) - cycSeries p (cycDelta (1 : ZMod p)) := by
    unfold cycSeries cycOneSubX cycOne cycDelta
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Int.cast_sub, map_sub, sub_mul]
  rw [hsplit, cycSeries_one, cycSeries_delta, map_one, one_mul, ← expTrunc_X_sub_one hp]
  ring

/-- Cyclotomic Galois-orbit norm of `cycUnitGen a` (`1 ≤ a < p`) equals `+1`. -/
theorem prod_cycEval_unitGen {K : Type*} [Field K] [CharZero K] {p : ℕ} [NeZero p]
    (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a : ℕ} (ha_lo : 1 ≤ a) (ha_hi : a < p) :
    (∏ c ∈ Finset.univ.erase (0 : ZMod p), cycEval ζ c (cycUnitGen a)) = 1 := by
  classical
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow_mod : ∀ n : ℕ, ζ ^ (n % p) = ζ ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hmul_val : ∀ x y : ZMod p, ζ ^ (x * y).val = (ζ ^ x.val) ^ y.val := by
    intro x y; rw [ZMod.val_mul, hpow_mod, pow_mul]
  have hprod_p := prod_zmod_one_sub_pow_isPrimitiveRoot hζ
  apply mul_left_cancel₀ (a := ∏ c ∈ Finset.univ.erase (0 : ZMod p), (1 - ζ ^ c.val))
    (by rw [hprod_p]; exact hp_ne)
  rw [mul_one, ← Finset.prod_mul_distrib]
  have hterm : ∀ c ∈ Finset.univ.erase (0 : ZMod p),
      (1 - ζ ^ c.val) * cycEval ζ c (cycUnitGen a) = 1 - ζ ^ (c * (a : ZMod p)).val := by
    intro c _
    have hsum_eq : cycEval ζ c (cycUnitGen a) = ∑ j ∈ Finset.range a, (ζ ^ c.val) ^ j := by
      unfold cycEval cycUnitGen
      have hfilter : (∑ t : ZMod p, ((if t.val < a then (1 : ℤ) else 0 : ℤ) : K) * ζ ^ (c * t).val) =
          ∑ t ∈ (Finset.univ : Finset (ZMod p)).filter (fun t => t.val < a), ζ ^ (c * t).val := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases hlt : t.val < a <;> simp [hlt]
      rw [hfilter]
      refine Finset.sum_bij (fun (t : ZMod p) _ => t.val) ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
      · intro t₁ _ t₂ _ h; exact ZMod.val_injective p h
      · intro j hj
        have hj_a : j < a := Finset.mem_range.mp hj
        have hj_p : j < p := lt_trans hj_a ha_hi
        exact ⟨(j : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [ZMod.val_natCast_of_lt hj_p]; exact hj_a⟩, ZMod.val_natCast_of_lt hj_p⟩
      · intro t _; exact hmul_val c t
    rw [hsum_eq]
    have hg := geom_sum_mul (ζ ^ c.val) a
    have hpow_a : (ζ ^ c.val) ^ a = ζ ^ (c * (a : ZMod p)).val := by
      rw [hmul_val, ZMod.val_natCast_of_lt ha_hi]
    calc
      (1 - ζ ^ c.val) * ∑ j ∈ Finset.range a, (ζ ^ c.val) ^ j
        = -((∑ j ∈ Finset.range a, (ζ ^ c.val) ^ j) * (ζ ^ c.val - 1)) := by ring
      _ = -((ζ ^ c.val) ^ a - 1) := by rw [hg]
      _ = 1 - ζ ^ (c * (a : ZMod p)).val := by rw [hpow_a]; ring
  rw [Finset.prod_congr rfl hterm]
  let _ : Fact p.Prime := ⟨hp⟩
  have ha_ne : ((a : ZMod p)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd; have := Nat.le_of_dvd ha_lo hdvd; omega
  refine Finset.prod_bij (fun c _ => c * (a : ZMod p)) ?_ ?_ ?_ ?_
  · intro c hc
    exact Finset.mem_erase.mpr ⟨mul_ne_zero (Finset.mem_erase.mp hc).1 ha_ne, Finset.mem_univ _⟩
  · intro c₁ _ c₂ _ h; exact mul_right_cancel₀ ha_ne h
  · intro d hd
    refine ⟨d * ((a : ZMod p))⁻¹, Finset.mem_erase.mpr
      ⟨mul_ne_zero (Finset.mem_erase.mp hd).1 (inv_ne_zero ha_ne), Finset.mem_univ _⟩, ?_⟩
    rw [inv_mul_cancel_right₀ ha_ne]
  · intro _ _; rfl

private theorem eqMod_expTrunc_natCast_mul_X {p : ℕ} [Fact p.Prime] :
    ∀ j : ℕ, EqMod p (expTrunc p (PowerSeries.C (j : ZMod p) * PowerSeries.X))
      ((expTrunc p PowerSeries.X) ^ j)
  | 0 => by
    have hp : p.Prime := Fact.out
    simp only [Nat.cast_zero, map_zero, zero_mul, pow_zero]
    have hexp0 : expTrunc p 0 = 1 := by
      unfold expTrunc
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
      have hr : ∑ m ∈ (Finset.range p).erase 0,
          PowerSeries.C (((m.factorial : ZMod p))⁻¹) * (0 : PowerSeries (ZMod p)) ^ m = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [zero_pow (Finset.mem_erase.mp hm).1, mul_zero]
      rw [hr, add_zero]; simp
    rw [hexp0]; exact eqMod_refl p 1
  | j + 1 => by
    rw [Nat.cast_succ, map_add, add_mul, map_one, one_mul, pow_succ]
    refine eqMod_trans (expTrunc_add (by simp) (by simp)) ?_
    exact eqMod_mul (eqMod_expTrunc_natCast_mul_X j) (eqMod_refl p _)

/-- Mod-`p` logarithmic coordinates of the `(p - 1)`-st power of `cycUnitGen a` (`1 ≤ a < p`). -/
theorem coeff_logTrunc_unitGen_pow_sub_one {p a : ℕ} [Fact p.Prime]
    (hp_odd : 3 ≤ p) (ha_lo : 1 ≤ a) (ha_hi : a < p) :
    PowerSeries.coeff 0 (cycSeries p (cycPow (cycUnitGen a) (p - 1))) = 1 ∧
    ∀ k < p - 1,
      PowerSeries.coeff k (logTrunc p (cycSeries p (cycPow (cycUnitGen a) (p - 1)))) =
        (1 - (a : ZMod p) ^ k) * PowerSeries.coeff k (logTrunc p (expDivSeries p)) := by
  have hp : p.Prime := Fact.out
  have ha_ne : ((a : ZMod p)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd; have := Nat.le_of_dvd ha_lo hdvd; omega
  have ha_flt : ((a : ZMod p)) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne
  have hUa_series : cycSeries p (cycUnitGen a) =
      ∑ j ∈ Finset.range a, expTrunc p (PowerSeries.C (j : ZMod p) * PowerSeries.X) := by
    unfold cycSeries cycUnitGen
    have hfilter : (∑ t : ZMod p,
        PowerSeries.C ((if t.val < a then (1 : ℤ) else 0 : ℤ) : ZMod p) *
          expTrunc p (PowerSeries.C t * PowerSeries.X)) =
        ∑ t ∈ (Finset.univ : Finset (ZMod p)).filter (fun t => t.val < a),
          expTrunc p (PowerSeries.C t * PowerSeries.X) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hlt : t.val < a <;> simp [hlt]
    rw [hfilter]
    refine Finset.sum_bij (fun (t : ZMod p) _ => t.val) ?_ ?_ ?_ ?_
    · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    · intro t₁ _ t₂ _ h; exact ZMod.val_injective p h
    · intro j hj
      have hj_a : j < a := Finset.mem_range.mp hj
      have hj_p : j < p := lt_trans hj_a ha_hi
      exact ⟨(j : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [ZMod.val_natCast_of_lt hj_p]; exact hj_a⟩, ZMod.val_natCast_of_lt hj_p⟩
    · intro t _; simp
  have hUa_0 : PowerSeries.coeff 0 (cycSeries p (cycUnitGen a)) = (a : ZMod p) := by
    rw [hUa_series, map_sum]
    have ht : ∀ j ∈ Finset.range a,
        PowerSeries.coeff 0 (expTrunc p (PowerSeries.C (j : ZMod p) * PowerSeries.X)) = 1 :=
      fun j _ => coeff_zero_expTrunc (by simp)
    rw [Finset.sum_congr rfl ht]
    simp
  have hpow_0 : PowerSeries.coeff 0 (cycSeries p (cycPow (cycUnitGen a) (p - 1))) = 1 := by
    have heq := eqMod_cycSeries_pow (p := p) (cycUnitGen a) (p - 1) 0 hp.pos
    rw [heq, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hUa_0, ha_flt]
  refine ⟨hpow_0, ?_⟩
  have hUa_geom : EqMod p (cycSeries p (cycUnitGen a))
      (∑ j ∈ Finset.range a, (expTrunc p PowerSeries.X) ^ j) := by
    rw [hUa_series]
    intro k hk
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => eqMod_expTrunc_natCast_mul_X j k hk
  have hX_rel : EqMod p
      (PowerSeries.X * (expDivSeries p * cycSeries p (cycUnitGen a)))
      (PowerSeries.X * (PowerSeries.C (a : ZMod p) *
        PowerSeries.rescale (a : ZMod p) (expDivSeries p))) := by
    have hL : PowerSeries.X * (expDivSeries p * cycSeries p (cycUnitGen a)) =
        (expTrunc p PowerSeries.X - 1) * cycSeries p (cycUnitGen a) := by
      calc
        PowerSeries.X * (expDivSeries p * cycSeries p (cycUnitGen a))
          = (PowerSeries.X * expDivSeries p) * cycSeries p (cycUnitGen a) := by ring
        _ = (expTrunc p PowerSeries.X - 1) * cycSeries p (cycUnitGen a) := by
            rw [← expTrunc_X_sub_one hp]
    have hR : PowerSeries.X * (PowerSeries.C (a : ZMod p) *
        PowerSeries.rescale (a : ZMod p) (expDivSeries p)) =
        expTrunc p (PowerSeries.C (a : ZMod p) * PowerSeries.X) - 1 := by
      have hres := congrArg (PowerSeries.rescale (a : ZMod p)) (expTrunc_X_sub_one hp)
      rw [map_sub, map_one, map_mul, rescale_expTrunc, PowerSeries.rescale_X] at hres
      rw [hres]; ring
    rw [hL, hR]
    refine eqMod_trans (eqMod_mul (eqMod_refl p _) hUa_geom) ?_
    have hg : (expTrunc p PowerSeries.X - 1) *
        (∑ j ∈ Finset.range a, (expTrunc p PowerSeries.X) ^ j) =
        (expTrunc p PowerSeries.X) ^ a - 1 := by
      rw [mul_comm]; exact geom_sum_mul (expTrunc p PowerSeries.X) a
    rw [hg]
    exact eqMod_sub (eqMod_symm (eqMod_expTrunc_natCast_mul_X a)) (eqMod_refl p 1)
  have hdiv_rel : EqMod (p - 1)
      (expDivSeries p * cycSeries p (cycUnitGen a))
      (PowerSeries.C (a : ZMod p) * PowerSeries.rescale (a : ZMod p) (expDivSeries p)) := by
    apply eqMod_of_X_mul
    rwa [Nat.sub_add_cancel hp.pos]
  have hpow_rel : EqMod (p - 1)
      ((expDivSeries p) ^ (p - 1) * cycSeries p (cycPow (cycUnitGen a) (p - 1)))
      ((PowerSeries.rescale (a : ZMod p) (expDivSeries p)) ^ (p - 1)) := by
    have h1 := eqMod_pow hdiv_rel (p - 1)
    rw [mul_pow, mul_pow, ← map_pow, ha_flt, map_one, one_mul] at h1
    have h2 : EqMod (p - 1) (cycSeries p (cycPow (cycUnitGen a) (p - 1)))
        ((cycSeries p (cycUnitGen a)) ^ (p - 1)) :=
      eqMod_mono (by omega) (eqMod_cycSeries_pow (cycUnitGen a) (p - 1))
    exact eqMod_trans (eqMod_mul (eqMod_refl _ _) h2) h1
  have hEdiv0 : PowerSeries.coeff 0 (expDivSeries p) = 1 := coeff_zero_expDivSeries hp_odd
  have hEdiv_pow0 : PowerSeries.coeff 0 ((expDivSeries p) ^ (p - 1)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hEdiv0, one_pow]
  have hres0 : PowerSeries.coeff 0 (PowerSeries.rescale (a : ZMod p) (expDivSeries p)) = 1 := by
    rw [PowerSeries.coeff_rescale, pow_zero, one_mul, hEdiv0]
  have hlog_rel : EqMod (p - 1)
      (PowerSeries.C ((p - 1 : ℕ) : ZMod p) * logTrunc p (expDivSeries p) +
        logTrunc p (cycSeries p (cycPow (cycUnitGen a) (p - 1))))
      (PowerSeries.C ((p - 1 : ℕ) : ZMod p) *
        PowerSeries.rescale (a : ZMod p) (logTrunc p (expDivSeries p))) := by
    have hL1 := eqMod_mono (show p - 1 ≤ p by omega) (logTrunc_mul hEdiv_pow0 hpow_0)
    have hL2 := eqMod_add (eqMod_mono (show p - 1 ≤ p by omega) (logTrunc_pow hEdiv0 (p - 1)))
      (eqMod_refl (p - 1) (logTrunc p (cycSeries p (cycPow (cycUnitGen a) (p - 1)))))
    have hR1 := eqMod_mono (show p - 1 ≤ p by omega) (logTrunc_pow hres0 (p - 1))
    rw [← rescale_logTrunc] at hR1
    exact eqMod_trans (eqMod_symm hL2) (eqMod_trans (eqMod_symm hL1)
      (eqMod_trans (eqMod_logTrunc hpow_rel) hR1))
  intro k hk
  have hck := hlog_rel k hk
  have hp1_cast : (((p - 1 : ℕ) : ZMod p)) = -1 := by
    rw [Nat.cast_sub hp.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    hp1_cast] at hck
  calc
    PowerSeries.coeff k (logTrunc p (cycSeries p (cycPow (cycUnitGen a) (p - 1))))
      = (-1 * PowerSeries.coeff k (logTrunc p (expDivSeries p)) +
          PowerSeries.coeff k (logTrunc p (cycSeries p (cycPow (cycUnitGen a) (p - 1))))) +
          PowerSeries.coeff k (logTrunc p (expDivSeries p)) := by ring
    _ = -1 * ((a : ZMod p) ^ k * PowerSeries.coeff k (logTrunc p (expDivSeries p))) +
          PowerSeries.coeff k (logTrunc p (expDivSeries p)) := by rw [hck]
    _ = (1 - (a : ZMod p) ^ k) * PowerSeries.coeff k (logTrunc p (expDivSeries p)) := by ring

/-! ## Surjectivity of Circular-Unit Logarithmic Coordinates via Lagrange Left-Inverse -/

private theorem circ_nodes_distinct_and_ne_one {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    let M := (p - 3) / 2
    let x : Fin M → ZMod p := fun a => (((a.1 + 2 : ℕ) : ZMod p)) ^ 2
    (∀ a : Fin M, x a ≠ 1) ∧ Function.Injective x := by
  intro M x
  refine ⟨?_, ?_⟩
  · intro a h1
    have hlt : a.1 < M := a.2
    have hsq : (((a.1 + 2 : ℕ) : ZMod p) - 1) * (((a.1 + 2 : ℕ) : ZMod p) + 1) = 0 := by
      calc
        (((a.1 + 2 : ℕ) : ZMod p) - 1) * (((a.1 + 2 : ℕ) : ZMod p) + 1)
          = x a - 1 := by dsimp only [x]; ring
        _ = 0 := sub_eq_zero.mpr h1
    rcases mul_eq_zero.mp hsq with hm | hp_plus
    · have heq : (((a.1 + 2 - 1 : ℕ) : ZMod p)) = 0 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hm
      rw [ZMod.natCast_eq_zero_iff] at heq
      have := Nat.le_of_dvd (by omega) heq; omega
    · have heq : (((a.1 + 3 : ℕ) : ZMod p)) = 0 := by
        rw [show (a.1 + 3 : ℕ) = (a.1 + 2) + 1 by omega, Nat.cast_add, Nat.cast_one]
        exact hp_plus
      rw [ZMod.natCast_eq_zero_iff] at heq
      have := Nat.le_of_dvd (by omega) heq; omega
  · intro a b hab
    by_contra hne
    have hne_val : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
    have ha_lt : a.1 < M := a.2
    have hb_lt : b.1 < M := b.2
    have hdiff : (((a.1 + 2 : ℕ) : ZMod p) - ((b.1 + 2 : ℕ) : ZMod p)) *
        (((a.1 + 2 : ℕ) : ZMod p) + ((b.1 + 2 : ℕ) : ZMod p)) = 0 := by
      calc
        (((a.1 + 2 : ℕ) : ZMod p) - ((b.1 + 2 : ℕ) : ZMod p)) *
            (((a.1 + 2 : ℕ) : ZMod p) + ((b.1 + 2 : ℕ) : ZMod p))
          = x a - x b := by dsimp only [x]; ring
        _ = 0 := sub_eq_zero.mpr hab
    rcases mul_eq_zero.mp hdiff with hsub | hadd
    · have heq_cast : ((a.1 + 2 : ℕ) : ZMod p) = ((b.1 + 2 : ℕ) : ZMod p) :=
        sub_eq_zero.mp hsub
      have ha_p : a.1 + 2 < p := by dsimp only [M] at ha_lt; omega
      have hb_p : b.1 + 2 < p := by dsimp only [M] at hb_lt; omega
      have hva : ((a.1 + 2 : ℕ) : ZMod p).val = a.1 + 2 := ZMod.val_natCast_of_lt ha_p
      have hvb : ((b.1 + 2 : ℕ) : ZMod p).val = b.1 + 2 := ZMod.val_natCast_of_lt hb_p
      have : a.1 + 2 = b.1 + 2 := by rw [← hva, ← hvb, heq_cast]
      omega
    · have hsum_z : (((a.1 + b.1 + 4 : ℕ) : ZMod p)) = 0 := by
        rw [show a.1 + b.1 + 4 = (a.1 + 2) + (b.1 + 2) by omega, Nat.cast_add]
        exact hadd
      rw [ZMod.natCast_eq_zero_iff] at hsum_z
      have hlt_p : a.1 + b.1 + 4 < p := by dsimp only [M] at ha_lt hb_lt; omega
      have := Nat.le_of_dvd (by omega) hsum_z
      omega

private theorem surj_one_sub_pow_matrix {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    let M := (p - 3) / 2
    let x : Fin M → ZMod p := fun a => (((a.1 + 2 : ℕ) : ZMod p)) ^ 2
    ∀ w : Fin M → ZMod p, ∃ u : Fin M → ZMod p,
      ∀ i : Fin M, (∑ a : Fin M, (1 - (x a) ^ (i.1 + 1)) * u a) = w i := by
  classical
  intro M x
  obtain ⟨hx_ne1, hx_inj⟩ := circ_nodes_distinct_and_ne_one (p := p) hp7
  let f : (Fin M → ZMod p) → (Fin M → ZMod p) :=
    fun u i => ∑ a : Fin M, (1 - (x a) ^ (i.1 + 1)) * u a
  suffices hsurj : Function.Surjective f by
    intro w
    obtain ⟨u, hu⟩ := hsurj w
    exact ⟨u, fun i => congrFun hu i⟩
  refine Finite.injective_iff_surjective.mp ?_
  intro u₁ u₂ hfu
  funext a
  let La : (ZMod p)[X] :=
    (Polynomial.X - Polynomial.C 1) *
      ∏ d ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (x d))
  have hLa_deg : La.natDegree ≤ M := by
    have hmon1 : (Polynomial.X - Polynomial.C (1 : ZMod p)).Monic :=
      Polynomial.monic_X_sub_C (1 : ZMod p)
    have hmon2 : (∏ d ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (x d))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun d _ => Polynomial.monic_X_sub_C (x d)
    dsimp only [La]
    rw [Polynomial.natDegree_mul hmon1.ne_zero hmon2.ne_zero,
      Polynomial.natDegree_X_sub_C (1 : ZMod p),
      Polynomial.natDegree_prod_of_monic _ _ (fun d _ => Polynomial.monic_X_sub_C _)]
    have hterm : ∀ d ∈ Finset.univ.erase a,
        (Polynomial.X - Polynomial.C (x d)).natDegree = 1 :=
      fun d _ => Polynomial.natDegree_X_sub_C (x d)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    have hM_pos : 1 ≤ M := by dsimp only [M]; omega
    simp; omega
  have hLa_one : La.eval 1 = 0 := by simp [La]
  have hLa_eval : ∀ z : ZMod p,
      La.eval z = -∑ i : Fin M, La.coeff (i.1 + 1) * (1 - z ^ (i.1 + 1)) := by
    intro z
    have hexpand : ∀ z₀ : ZMod p,
        La.eval z₀ = ∑ k ∈ Finset.range (M + 1), La.coeff k * z₀ ^ k := by
      intro z₀
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hLa_deg)]
    have h1_sum : ∑ k ∈ Finset.range (M + 1), La.coeff k = 0 := by
      have h := hexpand 1
      simp only [one_pow, mul_one] at h
      rw [← h, hLa_one]
    rw [hexpand z]
    have hdiff_sum : (∑ k ∈ Finset.range (M + 1), La.coeff k * z ^ k) -
        (∑ k ∈ Finset.range (M + 1), La.coeff k) =
        -∑ k ∈ (Finset.range (M + 1)).erase 0, La.coeff k * (1 - z ^ k) := by
      rw [← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ M))]
      simp only [pow_zero, mul_one, sub_self, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hbij : (∑ k ∈ (Finset.range (M + 1)).erase 0, La.coeff k * (1 - z ^ k)) =
        ∑ i : Fin M, La.coeff (i.1 + 1) * (1 - z ^ (i.1 + 1)) := by
      symm
      refine Finset.sum_bij (fun (i : Fin M) _ => i.1 + 1) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by have := i.2; omega)⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
      · intro k hk
        have hk0 := (Finset.mem_erase.mp hk).1
        have hklt := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
        exact ⟨⟨k - 1, by dsimp only [M] at hklt ⊢; omega⟩, Finset.mem_univ _,
          Nat.sub_add_cancel (by omega)⟩
      · intro _ _; rfl
    calc
      ∑ k ∈ Finset.range (M + 1), La.coeff k * z ^ k
        = (∑ k ∈ Finset.range (M + 1), La.coeff k * z ^ k) -
            (∑ k ∈ Finset.range (M + 1), La.coeff k) := by rw [h1_sum, sub_zero]
      _ = -∑ k ∈ (Finset.range (M + 1)).erase 0, La.coeff k * (1 - z ^ k) := hdiff_sum
      _ = -∑ i : Fin M, La.coeff (i.1 + 1) * (1 - z ^ (i.1 + 1)) := by rw [hbij]
  have hLa_other : ∀ b : Fin M, b ≠ a → La.eval (x b) = 0 := by
    intro b hba
    dsimp only [La]
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩) ?_)
    simp
  have hLa_self_ne : La.eval (x a) ≠ 0 := by
    dsimp only [La]
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod]
    refine mul_ne_zero (sub_ne_zero.mpr (hx_ne1 a)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro d hd
    have hda : d ≠ a := (Finset.mem_erase.mp hd).1
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (fun h => hda (hx_inj h.symm))
  have hpair : ∀ u : Fin M → ZMod p,
      (-∑ i : Fin M, La.coeff (i.1 + 1) * f u i) = La.eval (x a) * u a := by
    intro u
    dsimp only [f]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    have hinner : ∀ b : Fin M,
        (-∑ i : Fin M, La.coeff (i.1 + 1) * ((1 - (x b) ^ (i.1 + 1)) * u b)) =
          La.eval (x b) * u b := by
      intro b
      calc
        (-∑ i : Fin M, La.coeff (i.1 + 1) * ((1 - (x b) ^ (i.1 + 1)) * u b))
          = (-∑ i : Fin M, La.coeff (i.1 + 1) * (1 - (x b) ^ (i.1 + 1))) * u b := by
              rw [neg_mul, Finset.sum_mul]
              congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        _ = La.eval (x b) * u b := by rw [hLa_eval (x b)]
    rw [Finset.sum_congr rfl (fun b _ => hinner b)]
    refine Finset.sum_eq_single a ?_ ?_
    · intro b _ hba; rw [hLa_other b hba, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ a))
  have heq_eval : La.eval (x a) * u₁ a = La.eval (x a) * u₂ a := by
    rw [← hpair u₁, ← hpair u₂, hfu]
  exact mul_left_cancel₀ hLa_self_ne heq_eval

theorem fac_ne_zero_zmod_of_lt {p : ℕ} [Fact p.Prime] :
    ∀ {m : ℕ}, m < p → ((m.factorial : ZMod p)) ≠ 0
  | 0, _ => by simp
  | m + 1, hm => by
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine mul_ne_zero ?_ (fac_ne_zero_zmod_of_lt (by omega))
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega

/-- **Surjective Realization of Admissible Mod-`p` Logarithms by Circular Units**:
For any prime `p ≥ 7` and any series `L : PowerSeries (ZMod p)` with `coeff 0 L = 0`, vanishing odd
coefficients in `[3, p - 2]`, and vanishing even coefficients `2i` for all
`i ∈ bernoulliIrregularIndices p`, there exists `g : ZMod p → ℤ` such that:
1. `EqMod (p - 1) (cycSeries p g) (-expTrunc p L)`, and
2. `∏_{c ≠ 0} cycEval ζ c g = 1` over every characteristic-zero field `K` and primitive `p`-th root
   `ζ : K`. -/
theorem exists_circular_unit_vec {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (L : PowerSeries (ZMod p))
    (hL0 : PowerSeries.coeff 0 L = 0)
    (hL_odd : ∀ k, 3 ≤ k → k ≤ p - 2 → Odd k → PowerSeries.coeff k L = 0)
    (hL_irreg : ∀ i ∈ bernoulliIrregularIndices p, PowerSeries.coeff (2 * i) L = 0) :
    ∃ g : ZMod p → ℤ,
      EqMod (p - 1) (cycSeries p g) (-expTrunc p L) ∧
      ∀ {K : Type*} [Field K] [CharZero K] {ζ : K}, IsPrimitiveRoot ζ p →
        (∏ c ∈ Finset.univ.erase (0 : ZMod p), cycEval ζ c g) = 1 := by
  have hp : p.Prime := Fact.out
  have hp_odd : 3 ≤ p := by omega
  let M := (p - 3) / 2
  let κ : Fin M → ZMod p := fun i =>
    PowerSeries.coeff (2 * (i.1 + 1)) (logTrunc p (expDivSeries p))
  let w : Fin M → ZMod p := fun i =>
    if h : (i.1 + 1) ∈ bernoulliIrregularIndices p then 0
    else (κ i)⁻¹ * PowerSeries.coeff (2 * (i.1 + 1)) L
  obtain ⟨u, hu⟩ := surj_one_sub_pow_matrix (p := p) hp7 w
  let unitFactors : Fin M → (ZMod p → ℤ) := fun a =>
    cycPow (cycUnitGen (a.1 + 2)) ((p - 1) * (u a).val)
  let U_prod : ZMod p → ℤ := cycFinProd unitFactors
  let L_U : PowerSeries (ZMod p) :=
    ∑ a : Fin M, PowerSeries.C (u a) *
      logTrunc p (cycSeries p (cycPow (cycUnitGen (a.1 + 2)) (p - 1)))
  have hLU_0 : PowerSeries.coeff 0 L_U = 0 := by
    dsimp only [L_U]
    rw [map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have ha_bounds := coeff_logTrunc_unitGen_pow_sub_one (p := p) (a := a.1 + 2) hp_odd
      (by omega) (by have := a.2; dsimp only [M] at this; omega)
    rw [PowerSeries.coeff_C_mul, coeff_zero_logTrunc _ ha_bounds.1, mul_zero]
  let m : ZMod p := PowerSeries.coeff 1 L - PowerSeries.coeff 1 L_U
  let g : ZMod p → ℤ := cycMul cycNegOne (cycMul (cycDelta m) U_prod)
  refine ⟨g, ?_, ?_⟩
  · have hU_log : EqMod p (cycSeries p U_prod) (expTrunc p L_U) := by
      have hprod_eq := eqMod_cycSeries_finProd (p := p) unitFactors
      have hfactor_log : ∀ a : Fin M,
          PowerSeries.coeff 0 (cycSeries p (unitFactors a)) = 1 ∧
            EqMod p (logTrunc p (cycSeries p (unitFactors a)))
              (PowerSeries.C (u a) *
                logTrunc p (cycSeries p (cycPow (cycUnitGen (a.1 + 2)) (p - 1)))) := by
        intro a
        have ha_spec := coeff_logTrunc_unitGen_pow_sub_one (p := p) (a := a.1 + 2) hp_odd
          (by omega) (by have := a.2; dsimp only [M] at this; omega)
        dsimp only [unitFactors]
        rw [cycPow_mul]
        have hser_pow := eqMod_cycSeries_pow (p := p)
          (cycPow (cycUnitGen (a.1 + 2)) (p - 1)) (u a).val
        have hc0 : PowerSeries.coeff 0
            (cycSeries p (cycPow (cycPow (cycUnitGen (a.1 + 2)) (p - 1)) (u a).val)) = 1 := by
          rw [hser_pow 0 hp.pos, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
            ← PowerSeries.coeff_zero_eq_constantCoeff, ha_spec.1, one_pow]
        refine ⟨hc0, ?_⟩
        refine eqMod_trans (eqMod_logTrunc hser_pow) ?_
        have hlp := logTrunc_pow ha_spec.1 (u a).val
        simpa [ZMod.natCast_zmod_val] using hlp
      have hfin_log : ∀ {r : ℕ} (f : Fin r → (ZMod p → ℤ))
          (hf : ∀ i : Fin r, PowerSeries.coeff 0 (cycSeries p (f i)) = 1),
          PowerSeries.coeff 0 (∏ i : Fin r, cycSeries p (f i)) = 1 ∧
            EqMod p (logTrunc p (∏ i : Fin r, cycSeries p (f i)))
              (∑ i : Fin r, logTrunc p (cycSeries p (f i))) := by
        intro r
        induction r with
        | zero =>
          intro f _
          simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty]
          refine ⟨by simp [PowerSeries.coeff_one], ?_⟩
          intro k _
          unfold logTrunc
          rw [sub_self, map_sum, map_zero]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx1 : x ≠ 0 := by have := (Finset.mem_Ico.mp hx).1; omega
          rw [zero_pow hx1, mul_zero, map_zero]
        | succ r ih =>
          intro f hf
          rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
          have hrest := ih (fun i => f i.succ) (fun i => hf i.succ)
          have h0_f0 := hf 0
          have hmul0 : PowerSeries.coeff 0
              (cycSeries p (f 0) * ∏ i : Fin r, cycSeries p (f i.succ)) = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
              ← PowerSeries.coeff_zero_eq_constantCoeff, h0_f0, hrest.1, mul_one]
          refine ⟨hmul0, eqMod_trans (logTrunc_mul h0_f0 hrest.1)
            (eqMod_add (eqMod_refl p _) hrest.2)⟩
      obtain ⟨hprod0, hprod_log⟩ := hfin_log unitFactors (fun a => (hfactor_log a).1)
      have hU0 : PowerSeries.coeff 0 (cycSeries p U_prod) = 1 := by
        rw [hprod_eq 0 hp.pos, hprod0]
      have hlog_U_eq : EqMod p (logTrunc p (cycSeries p U_prod)) L_U := by
        refine eqMod_trans (eqMod_logTrunc hprod_eq) (eqMod_trans hprod_log ?_)
        intro k hk
        dsimp only [L_U]
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun a _ => (hfactor_log a).2 k hk
      exact eqMod_trans (eqMod_symm (expTrunc_logTrunc hU0))
        (eqMod_expTrunc hlog_U_eq)
    have hL_match : EqMod (p - 1) (PowerSeries.C m * PowerSeries.X + L_U) L := by
      intro k hk
      cases k with
      | zero =>
        rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X, mul_zero,
          zero_add, hLU_0, hL0]
      | succ k =>
        cases k with
        | zero =>
          dsimp only [m]
          rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one, sub_add_cancel]
        | succ k =>
          have hk2_lo : 2 ≤ k + 2 := by omega
          have hk2_hi : k + 2 ≤ p - 2 := by omega
          have hXm0 : PowerSeries.coeff (k + 2) (PowerSeries.C m * PowerSeries.X) = 0 := by
            rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]; simp
          rw [map_add, hXm0, zero_add]
          rcases Nat.even_or_odd (k + 2) with ⟨i, hi_eq⟩ | hodd
          · have hp_mod2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
            have hi2 : k + 2 = 2 * i := by omega
            rw [hi2]
            have hi_lo : 1 ≤ i := by omega
            have hi_hi : i ≤ M := by dsimp only [M]; omega
            let idx : Fin M := ⟨i - 1, by dsimp only [M] at hi_hi ⊢; omega⟩
            have hidx_eq : 2 * (idx.1 + 1) = 2 * i := by dsimp only [idx]; omega
            rw [← hidx_eq]
            dsimp only [L_U]
            rw [map_sum]
            have hterm_a : ∀ a : Fin M,
                PowerSeries.coeff (2 * (idx.1 + 1))
                  (PowerSeries.C (u a) *
                    logTrunc p (cycSeries p (cycPow (cycUnitGen (a.1 + 2)) (p - 1)))) =
                  κ idx * ((1 - ((((a.1 + 2 : ℕ) : ZMod p) ^ 2)) ^ (idx.1 + 1)) * u a) := by
              intro a
              have ha_lt : a.1 < (p - 3) / 2 := a.2
              have hidx_lt : idx.1 < (p - 3) / 2 := idx.2
              have ha_spec := (coeff_logTrunc_unitGen_pow_sub_one (p := p) (a := a.1 + 2) hp_odd
                (by omega) (by omega)).2 (2 * (idx.1 + 1)) (by omega)
              rw [PowerSeries.coeff_C_mul, ha_spec, pow_mul]
              dsimp only [κ]
              ring
            rw [Finset.sum_congr rfl (fun a _ => hterm_a a), ← Finset.mul_sum, hu idx]
            dsimp only [w]
            by_cases hirr : (idx.1 + 1) ∈ bernoulliIrregularIndices p
            · simp only [hirr, ↓reduceDIte, mul_zero]
              exact (hL_irreg (idx.1 + 1) hirr).symm
            · simp only [hirr, ↓reduceDIte]
              have hidx_lt : idx.1 < (p - 3) / 2 := idx.2
              have hκ_ne : κ idx ≠ 0 := by
                dsimp only [κ]
                rw [coeff_logTrunc_expDivSeries_even hp_odd (by omega) (by omega)]
                have h1 : (((2 * (idx.1 + 1) : ℕ) : ZMod p))⁻¹ ≠ 0 := by
                  refine inv_ne_zero ?_
                  rw [Ne, ZMod.natCast_eq_zero_iff]
                  intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
                have h2 : (((2 * (idx.1 + 1)).factorial : ZMod p))⁻¹ ≠ 0 :=
                  inv_ne_zero (fac_ne_zero_zmod_of_lt (by omega))
                have h3 : bernoulliMod p (2 * (idx.1 + 1)) ≠ 0 := fun h0 =>
                  hirr ((bernoulliMod_even_eq_zero_iff_mem_irregular (p := p) (i := idx.1 + 1)
                    hp_odd (by omega) (by omega)).mp h0)
                exact mul_ne_zero (mul_ne_zero h1 h2) h3
              rw [mul_inv_cancel_left₀ hκ_ne]
          · have hk3 : 3 ≤ k + 2 := by rcases hodd with ⟨j, hj⟩; omega
            rw [hL_odd (k + 2) hk3 hk2_hi hodd]
            dsimp only [L_U]
            rw [map_sum]
            refine Finset.sum_eq_zero fun a _ => ?_
            have ha_lt : a.1 < (p - 3) / 2 := a.2
            have ha_spec := (coeff_logTrunc_unitGen_pow_sub_one (p := p) (a := a.1 + 2) hp_odd
              (by omega) (by omega)).2 (k + 2) (by omega)
            rw [PowerSeries.coeff_C_mul, ha_spec,
              coeff_logTrunc_expDivSeries_odd hp_odd hk3 hk2_hi hodd, mul_zero, mul_zero]
    have hg_ser : EqMod p (cycSeries p g)
        (-(expTrunc p (PowerSeries.C m * PowerSeries.X) * expTrunc p L_U)) := by
      dsimp only [g]
      refine eqMod_trans (eqMod_cycSeries_mul _ _) ?_
      rw [cycSeries_negOne]
      have hinner := eqMod_trans (eqMod_cycSeries_mul (cycDelta m) U_prod)
        (eqMod_mul (by rw [cycSeries_delta]; exact eqMod_refl p _) hU_log)
      intro k hk
      have hk_in := hinner k hk
      have hneg_mul : ∀ S : PowerSeries (ZMod p), (-1 : PowerSeries (ZMod p)) * S = -S :=
        fun S => by ring
      rw [hneg_mul, map_neg, hk_in, ← map_neg]
    refine eqMod_trans (eqMod_mono (by omega) hg_ser) ?_
    refine eqMod_neg ?_
    refine eqMod_trans (eqMod_mono (by omega) (eqMod_symm (expTrunc_add (by simp) hLU_0))) ?_
    exact eqMod_expTrunc hL_match
  · intro K _ _ ζ hζ
    have hpow_mod : ∀ n : ℕ, ζ ^ (n % p) = ζ ^ n := by
      intro n
      conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    have hmul_val : ∀ x y : ZMod p, ζ ^ (x * y).val = (ζ ^ x.val) ^ y.val := by
      intro x y; rw [ZMod.val_mul, hpow_mod, pow_mul]
    have hev : ∀ c ∈ Finset.univ.erase (0 : ZMod p),
        cycEval ζ c g = -1 * (ζ ^ (c * m).val *
          ∏ a : Fin M, (cycEval ζ c (cycUnitGen (a.1 + 2))) ^ ((p - 1) * (u a).val)) := by
      intro c _
      dsimp only [g, U_prod, unitFactors]
      rw [cycEval_mul hζ.pow_eq_one, cycEval_mul hζ.pow_eq_one, cycEval_negOne,
        cycEval_delta, cycEval_finProd hζ.pow_eq_one]
      congr 2
      exact Finset.prod_congr rfl fun a _ => cycEval_pow hζ.pow_eq_one c _ _
    rw [Finset.prod_congr rfl hev, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hcard : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hp_mod2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have h1 : (∏ _c ∈ Finset.univ.erase (0 : ZMod p), (-1 : K)) = 1 := by
      rw [Finset.prod_const, hcard]
      have heven : Even (p - 1) := ⟨(p - 1) / 2, by omega⟩
      exact heven.neg_one_pow
    have h2 : (∏ c ∈ Finset.univ.erase (0 : ZMod p), ζ ^ (c * m).val) = 1 := by
      have hrew : ∀ c : ZMod p, ζ ^ (c * m).val = (ζ ^ m.val) ^ c.val :=
        fun c => by rw [mul_comm, hmul_val]
      simp_rw [hrew]
      rw [Finset.prod_pow_eq_pow_sum]
      have hbij : (∑ c ∈ Finset.univ.erase (0 : ZMod p), c.val) =
          ∑ j ∈ Finset.range p, j := by
        have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
        rw [← Finset.add_sum_erase (Finset.range p) (fun j => j) h0_mem, zero_add]
        refine Finset.sum_bij (fun (c : ZMod p) _ => c.val) ?_ ?_ ?_ ?_
        · intro c hc
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr c.val_lt⟩
          intro hv0; exact (Finset.mem_erase.mp hc).1 ((ZMod.val_eq_zero c).mp hv0)
        · intro c₁ _ c₂ _ h; exact ZMod.val_injective p h
        · intro j hj
          have hj0 := (Finset.mem_erase.mp hj).1
          have hjlt := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
          refine ⟨(j : ZMod p), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
            ZMod.val_natCast_of_lt hjlt⟩
          intro hz
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt hjlt, ZMod.val_zero] at hv
          exact hj0 hv
        · intro _ _; rfl
      rw [hbij]
      have hgauss : ∑ j ∈ Finset.range p, j = p * ((p - 1) / 2) := by
        have h2s := Finset.sum_range_id_mul_two p
        have hdiv : ((p - 1) / 2) * 2 = p - 1 := by omega
        have hmul : (p * ((p - 1) / 2)) * 2 = p * (p - 1) := by rw [mul_assoc, hdiv]
        omega
      rw [hgauss, pow_mul (ζ ^ m.val), pow_right_comm ζ m.val p, hζ.pow_eq_one,
        one_pow, one_pow]
    have h3 : (∏ c ∈ Finset.univ.erase (0 : ZMod p),
        ∏ a : Fin M, (cycEval ζ c (cycUnitGen (a.1 + 2))) ^ ((p - 1) * (u a).val)) = 1 := by
      rw [Finset.prod_comm]
      refine Finset.prod_eq_one fun a _ => ?_
      have ha_lt : a.1 < (p - 3) / 2 := a.2
      rw [Finset.prod_pow, prod_cycEval_unitGen hp hζ (by omega) (by omega),
        one_pow]
    rw [h1, h2, h3, mul_one, mul_one]

end TruthMines.VandiverBernoulliGroupDeterminants
