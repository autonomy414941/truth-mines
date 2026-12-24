module

public import TruthMines.Core.NumberTheory.Analytic.Waring.SingularSeries
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Algebra.BigOperators.ModEq

/-!
# Exact prime-power densities of the Waring singular series

The reduced-residue Fourier coefficient is the average of the Ramanujan
sum over the full residue tuple space. Summing over divisors, and using
the uniform fibers of reduction between residue spaces, gives the exact
normalized number of congruence solutions. The Chinese remainder theorem
therefore gives multiplicativity and the Euler product.
-/

@[expose] public section

open Finset ArithmeticFunction Complex
open scoped FourierTransform ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace TruthMines.Core.NumberTheory.Analytic

/-- Sum of kth powers of the standard residue representatives. -/
def waringResidueValue {s q : ℕ} (k : ℕ) (x : Fin s → Fin q) : ℕ :=
  ∑ i, (x i).val ^ k

private def residueArgument {s q : ℕ} (k n : ℕ) (x : Fin s → Fin q) : ℕ :=
  waringResidueValue k x + (q-1)*n

/-- Number of ordered solutions to the power-sum congruence. -/
noncomputable def waringCongruenceCount (k s n q : ℕ) : ℕ :=
  Fintype.card { x : Fin s → Fin q // waringResidueValue k x ≡ n [MOD q] }

/-- Normalized genuine congruence count, i.e. q times the proportion of
all residue tuples that solve the congruence. -/
noncomputable def waringLocalDensity (k s n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q ↦ if q = 0 then 0 else (q : ℝ) * waringCongruenceCount k s n q / (q : ℝ)^s, by simp⟩

theorem waringLocalDensity_apply (k s n : ℕ) {q : ℕ} (hq : 0 < q) :
    waringLocalDensity k s n q = (q : ℝ) * waringCongruenceCount k s n q / (q : ℝ)^s := by
  simp [waringLocalDensity, hq.ne']

private theorem residueArgument_dvd {q s : ℕ} (hq : 0 < q) (k n : ℕ)
    (x : Fin s → Fin q) :
    q ∣ residueArgument k n x ↔ waringResidueValue k x ≡ n [MOD q] := by
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff]
  have hq1 : ((q-1 : ℕ) : ZMod q) = -1 := by
    rw [Nat.cast_sub hq, ZMod.natCast_self, zero_sub, Nat.cast_one]
  simp [residueArgument, hq1, add_eq_zero_iff_eq_neg]

private theorem ramanujanSum_modEq {d x y : ℕ} (h : x ≡ y [MOD d]) :
    ramanujanSum d x = ramanujanSum d y := by
  rw [ramanujanSum_eq_divisorCoeff_mul_moebius, ramanujanSum_eq_divisorCoeff_mul_moebius,
    ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hd : i.1 ∣ d := ⟨i.2, ((Nat.mem_divisorsAntidiagonal.mp hi).1).symm⟩
  have h' := h.of_dvd hd
  have hh : i.1 ∣ x ↔ i.1 ∣ y := by
    rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun a ↦ h'.symm.trans a, fun b ↦ h'.trans b⟩
  simp [divisorCoeff_apply, hh]

private theorem complete_pow_residue (k s : ℕ) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    waringCompleteSum k q a ^ s =
      ∑ x : Fin s → Fin q, (𝐞 ((a : ℝ) / q * (waringResidueValue k x : ℝ)) : ℂ) := by
  rw [waringCompleteSum_range_eq k hq, ← Fin.sum_univ_eq_sum_range, Fintype.sum_pow]
  apply sum_congr rfl
  intro x _
  rw [← coe_fourierChar_sum]
  congr 2
  unfold waringResidueValue
  push_cast
  rw [mul_sum]

private theorem waring_coefficient_average (k s n : ℕ) {q : ℕ} (hq : 0 < q) :
    waringCoefficient k s n q =
      (∑ x : Fin s → Fin q, ramanujanSum q (residueArgument k n x)) / (q : ℂ)^s := by
  unfold waringCoefficient
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simp_rw [div_pow, complete_pow_residue k s hq, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [← sum_coprime_fourierChar_eq_ramanujanSum hq]
  apply sum_congr rfl
  intro a _
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, Int.cast_natCast,
    ← fourierChar_add_intCast _ ((a : ℤ)*n)]
  congr 2
  unfold residueArgument
  push_cast [Nat.cast_sub hq]
  field_simp
  ring

private theorem average_ramanujan_reduce {q d : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hdq : d ∣ q) (k s n : ℕ) :
    (∑ x : Fin s → Fin q, ramanujanSum d (residueArgument k n x)) / (q : ℂ)^s =
      (∑ x : Fin s → Fin d, ramanujanSum d (residueArgument k n x)) / (d : ℂ)^s := by
  obtain ⟨m, hm⟩ := hdq
  have hm0 : 0 < m := by
    by_contra! hh
    have : m = 0 := by omega
    simp [this] at hm
    omega
  rw [mul_comm] at hm
  subst q
  let e : ((Fin s → Fin m) × (Fin s → Fin d)) ≃ (Fin s → Fin (m*d)) :=
    (Equiv.arrowProdEquivProdArrow (Fin s) (fun _ ↦ Fin m) (fun _ ↦ Fin d)).symm.trans
      (Equiv.piCongrRight fun _ ↦ finProdFinEquiv)
  have heq : ∀ z : (Fin s → Fin m) × (Fin s → Fin d),
      residueArgument k n (e z) ≡ residueArgument k n z.2 [MOD d] := by
    intro z
    rw [← ZMod.natCast_eq_natCast_iff]
    have hd' : 1 ≤ d := hd
    have hmd' : 1 ≤ m*d := Nat.mul_pos hm0 hd
    simp only [residueArgument, waringResidueValue, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hmd', Nat.cast_sub hd', ZMod.natCast_self, mul_zero, zero_sub,
      Nat.cast_one, Nat.cast_sum, Nat.cast_pow]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [e, finProdFinEquiv]
  have hsum : (∑ x : Fin s → Fin (m*d), ramanujanSum d (residueArgument k n x)) =
      (m : ℂ)^s * ∑ x : Fin s → Fin d, ramanujanSum d (residueArgument k n x) := by
    rw [← e.sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [ramanujanSum_modEq (heq _), sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
  rw [hsum, Nat.cast_mul, mul_pow]
  field_simp [show (m : ℂ) ≠ 0 by exact_mod_cast hm0.ne',
    show (d : ℂ) ≠ 0 by exact_mod_cast hd.ne']

/-- Exact finite divisor-sum identity between reduced Fourier coefficients
and normalized congruence counts, at every positive modulus. -/
theorem waring_sum_divisors_coefficient (k s n : ℕ) {q : ℕ} (hq : 0 < q) :
    ∑ d ∈ q.divisors, waringCoefficient k s n d = (waringLocalDensity k s n q : ℂ) := by
  classical
  calc
    _ = ∑ d ∈ q.divisors,
        (∑ x : Fin s → Fin q, ramanujanSum d (residueArgument k n x)) / (q : ℂ)^s := by
      apply sum_congr rfl
      intro d hd
      have hd0 := Nat.pos_of_mem_divisors hd
      rw [average_ramanujan_reduce hq hd0 (Nat.dvd_of_mem_divisors hd), waring_coefficient_average k s n hd0]
    _ = (∑ x : Fin s → Fin q, ∑ d ∈ q.divisors, ramanujanSum d (residueArgument k n x)) /
        (q : ℂ)^s := by rw [← sum_div, sum_comm]
    _ = _ := by
      simp_rw [sum_divisors_ramanujanSum hq, residueArgument_dvd hq k n]
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
        waringLocalDensity_apply k s n hq]
      push_cast
      have hc : ((univ.filter fun x : Fin s → Fin q ↦ waringResidueValue k x ≡ n [MOD q]).card : ℂ) =
          waringCongruenceCount k s n q := by
        congr 1
        rw [waringCongruenceCount, Fintype.card_subtype]
      rw [hc]
      ring

private noncomputable def coefficientAF (k s n : ℕ) : ArithmeticFunction ℂ :=
  ⟨waringCoefficient k s n, by simp [waringCoefficient]⟩

private noncomputable def densityAF (k s n : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun q ↦ (waringLocalDensity k s n q : ℂ), by simp⟩

private theorem coefficientAF_eq (k s n : ℕ) :
    coefficientAF k s n = densityAF k s n * (μ : ArithmeticFunction ℂ) := by
  have h : coefficientAF k s n * (ζ : ArithmeticFunction ℂ) = densityAF k s n := by
    ext q
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    rw [coe_mul_zeta_apply]
    exact waring_sum_divisors_coefficient k s n hq
  rw [← h, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]

private theorem count_eq_zmod {q : ℕ} (hq : 0 < q) (k s n : ℕ) :
    waringCongruenceCount k s n q =
      let : NeZero q := ⟨hq.ne'⟩
      Fintype.card { x : Fin s → ZMod q // ∑ i, x i ^ k = (n : ZMod q) } := by
  let : NeZero q := ⟨hq.ne'⟩
  apply Fintype.card_congr
  let e : (Fin s → Fin q) ≃ (Fin s → ZMod q) :=
    Equiv.piCongrRight fun _ ↦ (ZMod.finEquiv q).toEquiv
  refine e.subtypeEquiv fun x ↦ ?_
  rw [← ZMod.natCast_eq_natCast_iff]
  have hx (i : Fin s) : e x i = ((x i).val : ZMod q) := by
    apply ZMod.val_injective q
    rw [ZMod.val_natCast_of_lt (x i).isLt]
    cases q with
    | zero => omega
    | succ q => rfl
  simp [waringResidueValue, Nat.cast_sum, hx]

private theorem count_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hqr : q.Coprime r)
    (k s n : ℕ) :
    waringCongruenceCount k s n (q*r) =
      waringCongruenceCount k s n q * waringCongruenceCount k s n r := by
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero r := ⟨hr.ne'⟩
  let : NeZero (q*r) := ⟨(Nat.mul_pos hq hr).ne'⟩
  rw [count_eq_zmod (Nat.mul_pos hq hr), count_eq_zmod hq, count_eq_zmod hr,
    ← Fintype.card_prod]
  apply Fintype.card_congr
  let e : (Fin s → ZMod (q*r)) ≃ ((Fin s → ZMod q) × (Fin s → ZMod r)) :=
    (Equiv.piCongrRight fun _ ↦ (ZMod.chineseRemainder hqr).toEquiv).trans
      (Equiv.arrowProdEquivProdArrow (Fin s) (fun _ ↦ ZMod q) (fun _ ↦ ZMod r))
  let e' := e.subtypeEquiv (p := fun x ↦ ∑ i, x i ^ k = (n : ZMod (q*r)))
    (q := fun x ↦ (∑ i, x.1 i ^ k = (n : ZMod q)) ∧ (∑ i, x.2 i ^ k = (n : ZMod r)))
    (fun x ↦ by
      rw [← (ZMod.chineseRemainder hqr).injective.eq_iff, map_sum, map_natCast]
      simp only [map_pow, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.pow_fst, Prod.pow_snd,
        Prod.fst_natCast, Prod.snd_natCast]
      rfl)
  exact e'.trans (Equiv.subtypeProdEquivProd
    (p := fun x : Fin s → ZMod q ↦ ∑ i, x i ^ k = (n : ZMod q))
    (q := fun x : Fin s → ZMod r ↦ ∑ i, x i ^ k = (n : ZMod r)))

private theorem densityAF_multiplicative (k s n : ℕ) : (densityAF k s n).IsMultiplicative := by
  refine ⟨?_,fun {q r} hqr ↦ ?_⟩
  · change (waringLocalDensity k s n 1 : ℂ) = 1
    rw [waringLocalDensity_apply k s n one_pos]
    have h : waringCongruenceCount k s n 1 = 1 := by
      unfold waringCongruenceCount
      let : Unique {x : Fin s → Fin 1 // waringResidueValue k x ≡ n [MOD 1]} :=
        ⟨⟨fun _ ↦ 0, by simp [Nat.ModEq, Nat.mod_one]⟩, fun _ ↦ Subsingleton.elim _ _⟩
      exact Fintype.card_unique
    simp [h]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  change (waringLocalDensity k s n (q*r) : ℂ) =
    (waringLocalDensity k s n q : ℂ) * (waringLocalDensity k s n r : ℂ)
  rw [waringLocalDensity_apply k s n (Nat.mul_pos hq hr), waringLocalDensity_apply k s n hq,
    waringLocalDensity_apply k s n hr, count_mul hq hr hqr]
  push_cast
  rw [mul_pow]
  ring

theorem waringLocalDensity_multiplicative (k s n : ℕ) :
    (waringLocalDensity k s n).IsMultiplicative := by
  have h := densityAF_multiplicative k s n
  refine ⟨?_,fun {q r} hqr ↦ ?_⟩
  · apply Complex.ofReal_injective
    exact h.map_one
  · apply Complex.ofReal_injective
    push_cast
    exact h.map_mul_of_coprime hqr

/-- The genuine reduced-residue coefficient is real, and equals the
Möbius inversion of the normalized congruence density. -/
theorem waringCoefficient_eq_moebius (k s n q : ℕ) :
    waringCoefficient k s n q =
      (((waringLocalDensity k s n * (μ : ArithmeticFunction ℝ)) q : ℝ) : ℂ) := by
  have h := congrArg (fun f : ArithmeticFunction ℂ ↦ f q) (coefficientAF_eq k s n)
  change waringCoefficient k s n q = (densityAF k s n * (μ : ArithmeticFunction ℂ)) q at h
  rw [h, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  push_cast
  apply sum_congr rfl
  intro a _
  simp [densityAF, ArithmeticFunction.intCoe_apply]

private theorem coefficientAF_multiplicative (k s n : ℕ) : (coefficientAF k s n).IsMultiplicative := by
  rw [coefficientAF_eq]
  exact (densityAF_multiplicative k s n).mul isMultiplicative_moebius.intCast

/-- Euler product of the genuine local densities, using the absolutely
convergent reduced-residue coefficients. -/
theorem waring_singular_series_eulerProduct {k s : ℕ} (hk : 2 ≤ k) (hs : 2^k+1 ≤ s) (n : ℕ) :
    HasProd (fun p : Nat.Primes ↦ ∑' j : ℕ, waringCoefficient k s n ((p : ℕ)^j))
      (waringSingularSeries k s n) := by
  exact (coefficientAF_multiplicative k s n).eulerProduct_hasProd
    (summable_norm_waringCoefficient hk hs n)

/-- At finite depth the partial prime-power factor is the exact density. -/
theorem waring_local_partial_sum (k s n : ℕ) {p : ℕ} (hp : p.Prime) (h : ℕ) :
    ∑ j ∈ range (h+1), waringCoefficient k s n (p^j) =
      (waringLocalDensity k s n (p^h) : ℂ) := by
  rw [← waring_sum_divisors_coefficient k s n (pow_pos hp.pos _),
    Nat.sum_divisors_prime_pow hp]

end TruthMines.Core.NumberTheory.Analytic
