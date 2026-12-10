import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TruthMines.HalperinToralRank.LieAlgebra

/-!
# Discrete Fourier Parseval Bounds and Exponential Multigrading Deficits

Proves the two quantitative obstruction theorems for `HalperinLie s m` across *all* internal
integral multigradings `G` (`r : ℕ`, `G : (Fin r → ℤ) → Submodule ℚ (HalperinLie s m)`):

1. **Finite counterexample `(s, m) = (5, 15)`** (`dim_ℚ Z(𝔤) = 1085`):
   `laurentL1Norm (eulerPoly G hG.1) < 2 ^ Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie 5 15))`,
   answering the question of Ames, Cagliero & Cruz (`arXiv:1208.6588v3`, *J. Algebra Appl.* 2015)
   by exhibiting an indecomposable positively graded nilpotent rational Lie algebra whose Euler
   polynomial `ℓ₁` norm is strictly smaller than `2 ^ dim Z(𝔤)` in *every* integral multigrading.
2. **Infinite-family exponential deficit `(s, m) = (h², 4 h³ - h²)`** (`h ≥ 3`):
   `(laurentL1Norm (eulerPoly G hG.1) : ℝ) ≤ Real.exp (-(1 / 800) * z) * 2 ^ z`
   where `z = Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie (h ^ 2) (4 * h ^ 3 - h ^ 2)))`.
-/

set_option autoImplicit false

open scoped BigOperators DirectSum

namespace TruthMines.HalperinToralRank

/-! ## Section 1: Unit-Circle Roots of Unity and Discrete Fourier Parseval -/

/-- Point `⟨cos θ, sin θ⟩` on the complex unit circle. -/
noncomputable def unitCircle (θ : ℝ) : ℂ :=
  ⟨Real.cos θ, Real.sin θ⟩

@[simp] theorem unitCircle_zero : unitCircle 0 = 1 := by
  apply Complex.ext <;> simp [unitCircle]

theorem unitCircle_add (θ₁ θ₂ : ℝ) :
    unitCircle (θ₁ + θ₂) = unitCircle θ₁ * unitCircle θ₂ := by
  apply Complex.ext
  · simp [unitCircle, Real.cos_add]
  · simp [unitCircle, Real.sin_add]; ring

theorem unitCircle_pow (θ : ℝ) (k : ℕ) :
    (unitCircle θ) ^ k = unitCircle ((k : ℝ) * θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, ← unitCircle_add]
      congr 1
      push_cast
      ring

theorem star_unitCircle (θ : ℝ) :
    (starRingEnd ℂ) (unitCircle θ) = unitCircle (-θ) := by
  apply Complex.ext <;> simp [unitCircle]

theorem unitCircle_int_mul_two_pi (d : ℤ) :
    unitCircle ((d : ℝ) * (2 * Real.pi)) = 1 := by
  have hcos : Real.cos ((d : ℝ) * (2 * Real.pi)) = 1 := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using Real.cos_int_mul_two_pi d
  have hsin : Real.sin ((d : ℝ) * (2 * Real.pi)) = 0 := by
    have h1 : (d : ℝ) * (2 * Real.pi) = ((2 * d : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [h1, Real.sin_int_mul_pi]
  apply Complex.ext <;> simp [unitCircle, hcos, hsin]

theorem normSq_one_sub_unitCircle (θ : ℝ) :
    Complex.normSq (1 - unitCircle θ) = 4 * Real.sin (θ / 2) ^ 2 := by
  have hhalf : θ = 2 * (θ / 2) := by ring
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [hhalf, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq θ]
  have hns : Complex.normSq (1 - unitCircle θ) =
      (1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
    simp [Complex.normSq_apply, unitCircle]
    ring
  rw [hns, hsin2]
  have halg : (1 - Real.cos θ) ^ 2 + (1 - Real.cos θ ^ 2) = 2 - 2 * Real.cos θ := by ring
  rw [halg, hcos]
  ring

theorem sum_unitCircle_roots_eq_zero {N : ℕ} (hN : 0 < N) {d : ℤ}
    (hd0 : d ≠ 0) (hd_lt : d.natAbs < N) :
    ∑ j ∈ Finset.range N, unitCircle (2 * Real.pi * (d : ℝ) * (j : ℝ) / (N : ℝ)) = 0 := by
  let θ : ℝ := 2 * Real.pi * (d : ℝ) / (N : ℝ)
  let ζ : ℂ := unitCircle θ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hrew : (∑ j ∈ Finset.range N, unitCircle (2 * Real.pi * (d : ℝ) * (j : ℝ) / (N : ℝ))) =
      ∑ j ∈ Finset.range N, ζ ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [ζ, θ]
    rw [unitCircle_pow]
    congr 1
    ring
  rw [hrew]
  have hgeom : (∑ j ∈ Finset.range N, ζ ^ j) * (1 - ζ) = 1 - ζ ^ N := by
    have h1 := geom_sum_mul ζ N
    linear_combination -h1
  have hζN : ζ ^ N = 1 := by
    dsimp [ζ, θ]
    rw [unitCircle_pow]
    have harg : (N : ℝ) * (2 * Real.pi * (d : ℝ) / (N : ℝ)) = (d : ℝ) * (2 * Real.pi) := by
      field_simp [hN_ne]
    rw [harg]
    exact unitCircle_int_mul_two_pi d
  have hne1 : 1 - ζ ≠ 0 := by
    intro hsub
    have hns0 : Complex.normSq (1 - ζ) = 0 := by rw [hsub, map_zero]
    rw [normSq_one_sub_unitCircle] at hns0
    have hsin0 : Real.sin (θ / 2) = 0 := by nlinarith
    have hhalf : θ / 2 = Real.pi * (d : ℝ) / (N : ℝ) := by dsimp [θ]; ring
    rw [hhalf] at hsin0
    have habs_pos : (0 : ℝ) < (d.natAbs : ℝ) :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr hd0)
    have habs_lt : (d.natAbs : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hd_lt
    have hu_pos : 0 < Real.pi * (d.natAbs : ℝ) / (N : ℝ) := by positivity
    have hu_lt : Real.pi * (d.natAbs : ℝ) / (N : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hN_pos]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi * (d.natAbs : ℝ) / (N : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt
    by_cases hd_nn : 0 ≤ d
    · have hd_eq : ((d.natAbs : ℤ) : ℝ) = (d : ℝ) := by
        exact_mod_cast Int.natAbs_of_nonneg hd_nn
      have hcast : (d : ℝ) = (d.natAbs : ℝ) := by simpa using hd_eq.symm
      rw [hcast] at hsin0
      linarith
    · have hd_eq : ((d.natAbs : ℤ) : ℝ) = (-d : ℝ) := by
        exact_mod_cast Int.ofNat_natAbs_of_nonpos (le_of_not_ge hd_nn)
      have hcast : (d : ℝ) = -(d.natAbs : ℝ) := by
        have h1 : (d.natAbs : ℝ) = -(d : ℝ) := by simpa using hd_eq
        linarith
      have harg_neg : Real.pi * (d : ℝ) / (N : ℝ) = -(Real.pi * (d.natAbs : ℝ) / (N : ℝ)) := by
        rw [hcast]; ring
      rw [harg_neg, Real.sin_neg] at hsin0
      linarith
  rw [hζN, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right hne1

/-- Complex evaluation of an integer polynomial `p ∈ ℤ[T]`. -/
noncomputable def evalZ (z : ℂ) : Polynomial ℤ →+* ℂ :=
  Polynomial.eval₂RingHom (Int.castRingHom ℂ) z

theorem evalZ_eq_sum_range {N : ℕ} (hN : 0 < N) (p : Polynomial ℤ)
    (hsupp : p.support ⊆ Finset.range N) (z : ℂ) :
    evalZ z p = ∑ k ∈ Finset.range N, (p.coeff k : ℂ) * z ^ k := by
  change Polynomial.eval₂ (Int.castRingHom ℂ) z p = _
  rw [Polynomial.eval₂_eq_sum_range' (hn := ?_)]
  · rfl
  · by_cases hp : p = 0
    · subst hp; simpa using hN
    · have hmem : p.natDegree ∈ Finset.range N :=
        hsupp (Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp))
      exact Finset.mem_range.mp hmem

/-- Discrete Fourier Parseval identity on `N`-th roots of unity (`N > deg p`). -/
theorem sum_normSq_evalZ_rootsOfUnity {N : ℕ} (hN : 0 < N) (p : Polynomial ℤ)
    (hsupp : p.support ⊆ Finset.range N) :
    (∑ j ∈ Finset.range N,
        Complex.normSq (evalZ (unitCircle (2 * Real.pi * (j : ℝ) / (N : ℝ))) p)) =
      (N : ℝ) * ∑ k ∈ Finset.range N, ((p.coeff k : ℝ)) ^ 2 := by
  have hterm : ∀ j ∈ Finset.range N,
      Complex.normSq (evalZ (unitCircle (2 * Real.pi * (j : ℝ) / (N : ℝ))) p) =
        ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
          (p.coeff a : ℝ) * (p.coeff b : ℝ) *
            (unitCircle (2 * Real.pi * ((a : ℤ) - (b : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))).re := by
    intro j _
    let θ : ℝ := 2 * Real.pi * (j : ℝ) / (N : ℝ)
    change Complex.normSq (evalZ (unitCircle θ) p) = _
    have hmc : Complex.normSq (evalZ (unitCircle θ) p) =
        (evalZ (unitCircle θ) p * (starRingEnd ℂ) (evalZ (unitCircle θ) p)).re := by
      rw [Complex.mul_conj]
      simp
    rw [hmc, evalZ_eq_sum_range hN p hsupp, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_intCast, map_pow, unitCircle_pow, star_unitCircle, unitCircle_pow]
    have hprod : ((p.coeff a : ℂ) * unitCircle ((a : ℝ) * θ)) *
        ((p.coeff b : ℂ) * unitCircle ((b : ℝ) * -θ)) =
        (((p.coeff a : ℝ) * (p.coeff b : ℝ) : ℝ) : ℂ) *
          unitCircle (((a : ℝ) - (b : ℝ)) * θ) := by
      calc ((p.coeff a : ℂ) * unitCircle ((a : ℝ) * θ)) *
            ((p.coeff b : ℂ) * unitCircle ((b : ℝ) * -θ))
          = ((p.coeff a : ℂ) * (p.coeff b : ℂ)) *
              (unitCircle ((a : ℝ) * θ) * unitCircle ((b : ℝ) * -θ)) := by ring
        _ = (((p.coeff a : ℝ) * (p.coeff b : ℝ) : ℝ) : ℂ) *
              unitCircle ((a : ℝ) * θ + (b : ℝ) * -θ) := by
              rw [← unitCircle_add]; push_cast; rfl
        _ = (((p.coeff a : ℝ) * (p.coeff b : ℝ) : ℝ) : ℂ) *
              unitCircle (((a : ℝ) - (b : ℝ)) * θ) := by congr 2; ring
    rw [hprod]
    have harg : ((a : ℝ) - (b : ℝ)) * θ =
        2 * Real.pi * ((a : ℤ) - (b : ℤ) : ℝ) * (j : ℝ) / (N : ℝ) := by
      dsimp [θ]; push_cast; ring
    rw [harg]
    simp [Complex.mul_re]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_comm]
  have hswap :
      (∑ a ∈ Finset.range N, ∑ x ∈ Finset.range N, ∑ b ∈ Finset.range N,
          (p.coeff a : ℝ) * (p.coeff b : ℝ) *
            (unitCircle (2 * Real.pi * ((a : ℤ) - (b : ℤ) : ℝ) * (x : ℝ) / (N : ℝ))).re) =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
        (p.coeff a : ℝ) * (p.coeff b : ℝ) *
          (∑ j ∈ Finset.range N,
            unitCircle (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))).re := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, Complex.re_sum]
    push_cast
    rfl
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_eq_single a]
  · simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, unitCircle_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hreN : ((N : ℂ)).re = (N : ℝ) := by simp
    rw [hreN]
    ring
  · intro b hb hba
    have ha' : a < N := Finset.mem_range.mp ha
    have hb' : b < N := Finset.mem_range.mp hb
    let d : ℤ := (a : ℤ) - (b : ℤ)
    have hd0 : d ≠ 0 := by dsimp [d]; omega
    have hd_lt : d.natAbs < N := by dsimp [d]; omega
    have hsum0 := sum_unitCircle_roots_eq_zero hN hd0 hd_lt
    dsimp [d] at hsum0
    rw [hsum0]
    simp
  · intro ha_not; exact absurd ha ha_not

/-- Elementary finite Cauchy–Schwarz inequality `(∑_{k < N} f k)^2 ≤ N * ∑_{k < N} (f k)^2`. -/
theorem sq_sum_range_le_card_mul_sum_sq (N : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range N, f k) ^ 2 ≤ (N : ℝ) * ∑ k ∈ Finset.range N, (f k) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (f i - f j) ^ 2) =
        2 * ((N : ℝ) * ∑ k ∈ Finset.range N, (f k) ^ 2 - (∑ k ∈ Finset.range N, f k) ^ 2) := by
    have hinner : ∀ i : ℕ,
        (∑ j ∈ Finset.range N, (f i - f j) ^ 2) =
          (N : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ Finset.range N, f j) +
            ∑ j ∈ Finset.range N, (f j) ^ 2 := by
      intro i
      have h1 : ∀ j : ℕ, (f i - f j) ^ 2 = (f i) ^ 2 - (2 * f i) * f j + (f j) ^ 2 :=
        fun j => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmid :
        (∑ x ∈ Finset.range N, 2 * f x * ∑ j ∈ Finset.range N, f j) =
          2 * (∑ k ∈ Finset.range N, f k) ^ 2 := by
      have hfactor : ∀ x : ℕ,
          2 * f x * (∑ j ∈ Finset.range N, f j) =
            (2 * ∑ j ∈ Finset.range N, f j) * f x := fun x => by ring
      simp_rw [hfactor, ← Finset.mul_sum]
      ring
    rw [hmid, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  linarith

theorem cast_natAbs_eq_abs_cast (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  by_cases hz : 0 ≤ z
  · have h1 : ((z.natAbs : ℤ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.natAbs_of_nonneg hz
    have h2 : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    rw [abs_of_nonneg h2]
    simpa using h1
  · have hle : z ≤ 0 := le_of_not_ge hz
    have h1 : ((z.natAbs : ℤ) : ℝ) = (-z : ℝ) := by exact_mod_cast Int.ofNat_natAbs_of_nonpos hle
    have h2 : (z : ℝ) ≤ 0 := by exact_mod_cast hle
    rw [abs_of_nonpos h2]
    simpa using h1

/-- Combined Cauchy–Schwarz + Discrete Fourier Parseval bound on `polyL1Norm p`:
`(polyL1Norm p : ℝ)^2 ≤ ∑_{j < N} |p(exp(2π i j / N))|^2`. -/
theorem polyL1Norm_sq_le_sum_normSq_rootsOfUnity {N : ℕ} (hN : 0 < N) (p : Polynomial ℤ)
    (hsupp : p.support ⊆ Finset.range N) :
    (polyL1Norm p : ℝ) ^ 2 ≤
      ∑ j ∈ Finset.range N,
        Complex.normSq (evalZ (unitCircle (2 * Real.pi * (j : ℝ) / (N : ℝ))) p) := by
  have hl1 : (polyL1Norm p : ℝ) = ∑ k ∈ Finset.range N, |(p.coeff k : ℝ)| := by
    unfold polyL1Norm
    push_cast
    rw [Finset.sum_subset hsupp]
    · refine Finset.sum_congr rfl fun k _ => cast_natAbs_eq_abs_cast (p.coeff k)
    · intro k _ hk_not
      have hc0 : p.coeff k = 0 := by
        by_contra hc
        exact hk_not (Polynomial.mem_support_iff.mpr hc)
      simp [hc0]
  rw [hl1, sum_normSq_evalZ_rootsOfUnity hN p hsupp]
  have hcs := sq_sum_range_le_card_mul_sum_sq N (fun k => |(p.coeff k : ℝ)|)
  simpa [sq_abs] using hcs

/-! ## Section 2: Unit-Circle Evaluation of `univariateEulerPoly` and Integer-Weight AM-GM -/

theorem univariateEulerPoly_support_subset (s m : ℕ) :
    (univariateEulerPoly s m).support ⊆
      Finset.range (dimV s m + 2 * dimW s m + 3 * dimU s m + 1) := by
  intro k hk
  rw [Finset.mem_range, Nat.lt_succ_iff]
  have hdeg_le : k ≤ (univariateEulerPoly s m).natDegree := Polynomial.le_natDegree_of_mem_supp k hk
  refine le_trans hdeg_le ?_
  unfold univariateEulerPoly
  have hd1 : (1 - (Polynomial.X : Polynomial ℤ)).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
  have hd2 : (1 - (Polynomial.X : Polynomial ℤ) ^ 2).natDegree ≤ 2 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
  have hd3 : (1 - (Polynomial.X : Polynomial ℤ) ^ 3).natDegree ≤ 3 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
  have hp1 : ((1 - (Polynomial.X : Polynomial ℤ)) ^ dimV s m).natDegree ≤ dimV s m := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    simpa using Nat.mul_le_mul_left (dimV s m) hd1
  have hp2 : ((1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ dimW s m).natDegree ≤ 2 * dimW s m := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    rw [Nat.mul_comm 2 (dimW s m)]
    exact Nat.mul_le_mul_left (dimW s m) hd2
  have hp3 : ((1 - (Polynomial.X : Polynomial ℤ) ^ 3) ^ dimU s m).natDegree ≤ 3 * dimU s m := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    rw [Nat.mul_comm 3 (dimU s m)]
    exact Nat.mul_le_mul_left (dimU s m) hd3
  have hm12 := Polynomial.natDegree_mul_le
    (p := (1 - (Polynomial.X : Polynomial ℤ)) ^ dimV s m)
    (q := (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ dimW s m)
  have hm123 := Polynomial.natDegree_mul_le
    (p := (1 - (Polynomial.X : Polynomial ℤ)) ^ dimV s m *
          (1 - (Polynomial.X : Polynomial ℤ) ^ 2) ^ dimW s m)
    (q := (1 - (Polynomial.X : Polynomial ℤ) ^ 3) ^ dimU s m)
  omega

theorem normSq_evalZ_univariateEulerPoly (s m : ℕ) (θ : ℝ) :
    Complex.normSq (evalZ (unitCircle θ) (univariateEulerPoly s m)) =
      (4 : ℝ) ^ (dimV s m + dimW s m + dimU s m) *
        (Real.sin (θ / 2) ^ 2) ^ (dimV s m) *
        (4 * Real.sin (θ / 2) ^ 2 * (1 - Real.sin (θ / 2) ^ 2)) ^ (dimW s m) *
        (Real.sin (θ / 2) ^ 2 * (3 - 4 * Real.sin (θ / 2) ^ 2) ^ 2) ^ (dimU s m) := by
  let u : ℝ := θ / 2
  let x : ℝ := Real.sin u ^ 2
  have hcs : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq u]
  have hf1 : Complex.normSq (1 - unitCircle θ) = 4 * x := by
    simpa [u, x] using normSq_one_sub_unitCircle θ
  have hf2 : Complex.normSq (1 - unitCircle θ ^ 2) = 4 * (4 * x * (1 - x)) := by
    rw [unitCircle_pow, normSq_one_sub_unitCircle]
    have harg : (2 : ℕ) * θ / 2 = 2 * u := by dsimp [u]; ring
    rw [harg, Real.sin_two_mul]
    have halg : 4 * (2 * Real.sin u * Real.cos u) ^ 2 =
        16 * Real.sin u ^ 2 * Real.cos u ^ 2 := by ring
    rw [halg, hcs]
    dsimp [x]
    ring
  have hf3 : Complex.normSq (1 - unitCircle θ ^ 3) = 4 * (x * (3 - 4 * x) ^ 2) := by
    rw [unitCircle_pow, normSq_one_sub_unitCircle]
    have harg : (3 : ℕ) * θ / 2 = 2 * u + u := by dsimp [u]; ring
    have hsin3 : Real.sin (2 * u + u) = Real.sin u * (3 - 4 * x) := by
      rw [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul']
      have h1 : 2 * Real.sin u * Real.cos u * Real.cos u +
          (Real.cos u ^ 2 - Real.sin u ^ 2) * Real.sin u =
          Real.sin u * (3 * Real.cos u ^ 2 - Real.sin u ^ 2) := by ring
      rw [h1, hcs]
      dsimp [x]
      ring
    rw [harg, hsin3]
    dsimp [x]
    ring
  unfold univariateEulerPoly
  have hevalX : evalZ (unitCircle θ) Polynomial.X = unitCircle θ := by
    simp [evalZ]
  simp only [map_mul, map_pow, map_sub, map_one, hevalX, hf1, hf2, hf3]
  simp only [mul_pow, pow_add]
  dsimp [u, x]
  ring

/-- Three-term natural-exponent weighted AM-GM proved directly via `Real.add_one_le_exp`. -/
theorem nat_weighted_am_gm3 {a₁ a₂ a₃ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    {k₁ k₂ k₃ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) :
    a₁ ^ k₁ * a₂ ^ k₂ * a₃ ^ k₃ ≤
      ((k₁ * a₁ + k₂ * a₂ + k₃ * a₃) / ((k₁ + k₂ + k₃ : ℕ) : ℝ)) ^ (k₁ + k₂ + k₃) := by
  by_cases ha10 : a₁ = 0
  · subst ha10; rw [zero_pow (Nat.ne_of_gt hk₁), zero_mul, zero_mul]; positivity
  · by_cases ha20 : a₂ = 0
    · subst ha20; rw [zero_pow (Nat.ne_of_gt hk₂), mul_zero, zero_mul]; positivity
    · by_cases ha30 : a₃ = 0
      · subst ha30; rw [zero_pow (Nat.ne_of_gt hk₃), mul_zero]; positivity
      · have ha₁' : 0 < a₁ := lt_of_le_of_ne ha₁ (Ne.symm ha10)
        have ha₂' : 0 < a₂ := lt_of_le_of_ne ha₂ (Ne.symm ha20)
        have ha₃' : 0 < a₃ := lt_of_le_of_ne ha₃ (Ne.symm ha30)
        have hK_pos : (0 : ℝ) < ((k₁ + k₂ + k₃ : ℕ) : ℝ) := by positivity
        let M : ℝ := (k₁ * a₁ + k₂ * a₂ + k₃ * a₃) / ((k₁ + k₂ + k₃ : ℕ) : ℝ)
        have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk₁
        have hM_pos : 0 < M := by dsimp [M]; positivity
        have hM_ne : M ≠ 0 := ne_of_gt hM_pos
        have hb1 : (a₁ / M) ^ k₁ ≤ Real.exp ((k₁ : ℝ) * (a₁ / M - 1)) := by
          rw [Real.exp_nat_mul]
          refine pow_le_pow_left₀ (by positivity) ?_ k₁
          linarith [Real.add_one_le_exp (a₁ / M - 1)]
        have hb2 : (a₂ / M) ^ k₂ ≤ Real.exp ((k₂ : ℝ) * (a₂ / M - 1)) := by
          rw [Real.exp_nat_mul]
          refine pow_le_pow_left₀ (by positivity) ?_ k₂
          linarith [Real.add_one_le_exp (a₂ / M - 1)]
        have hb3 : (a₃ / M) ^ k₃ ≤ Real.exp ((k₃ : ℝ) * (a₃ / M - 1)) := by
          rw [Real.exp_nat_mul]
          refine pow_le_pow_left₀ (by positivity) ?_ k₃
          linarith [Real.add_one_le_exp (a₃ / M - 1)]
        have hprod : (a₁ / M) ^ k₁ * (a₂ / M) ^ k₂ * (a₃ / M) ^ k₃ ≤
            Real.exp ((k₁ : ℝ) * (a₁ / M - 1) + (k₂ : ℝ) * (a₂ / M - 1) +
              (k₃ : ℝ) * (a₃ / M - 1)) := by
          rw [Real.exp_add, Real.exp_add]
          have h12 := mul_le_mul hb1 hb2 (by positivity) (by positivity)
          exact mul_le_mul h12 hb3 (by positivity) (by positivity)
        have hexp0 : (k₁ : ℝ) * (a₁ / M - 1) + (k₂ : ℝ) * (a₂ / M - 1) +
            (k₃ : ℝ) * (a₃ / M - 1) = 0 := by
          have hsumM : (k₁ : ℝ) * a₁ + (k₂ : ℝ) * a₂ + (k₃ : ℝ) * a₃ =
              ((k₁ + k₂ + k₃ : ℕ) : ℝ) * M := by
            dsimp [M]; field_simp [ne_of_gt hK_pos]
          have hlin : (k₁ : ℝ) * (a₁ / M - 1) + (k₂ : ℝ) * (a₂ / M - 1) +
              (k₃ : ℝ) * (a₃ / M - 1) =
              ((k₁ : ℝ) * a₁ + (k₂ : ℝ) * a₂ + (k₃ : ℝ) * a₃) / M -
                ((k₁ + k₂ + k₃ : ℕ) : ℝ) := by
            push_cast; ring
          rw [hlin, hsumM, mul_div_cancel_right₀ _ hM_ne, sub_self]
        rw [hexp0, Real.exp_zero] at hprod
        have hdiv : (a₁ / M) ^ k₁ * (a₂ / M) ^ k₂ * (a₃ / M) ^ k₃ =
            (a₁ ^ k₁ * a₂ ^ k₂ * a₃ ^ k₃) / M ^ (k₁ + k₂ + k₃) := by
          simp only [div_pow, pow_add]; ring
        rw [hdiv, div_le_iff₀ (pow_pos hM_pos _), one_mul] at hprod
        exact hprod


/-! ## Section 3: Finite Counterexample `(s, m) = (5, 15)` (`dim_ℚ Z(𝔤) = 1085`) -/

theorem finrank_center_five_fifteen :
    Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie 5 15)) = 1085 := by
  rw [HalperinLie.finrank_center_eq (by decide) (by decide)]
  decide

/-- Auxiliary kernel factor `f₅,₁₅(x) = x^40 (4 x (1 - x))^780 (x (3 - 4 x)^2)^370`. -/
def kernelFiveFifteen (x : ℝ) : ℝ :=
  x ^ 40 * (4 * x * (1 - x)) ^ 780 * (x * (3 - 4 * x) ^ 2) ^ 370

theorem kernelFiveFifteen_factor_abstract (A B C : ℝ) :
    A ^ 40 * (4 * A * B) ^ 780 * (A * C ^ 2) ^ 370 =
      ((4 : ℝ) ^ 39 * A ^ 60 * B ^ 39 * C ^ 37) ^ 10 *
      ((4 : ℝ) ^ 39 * A ^ 59 * B ^ 39 * C ^ 37) ^ 10 := by
  simp only [mul_pow, ← pow_mul]
  have e740 : 2 * 370 = 740 := rfl
  have e390 : 39 * 10 = 390 := rfl
  have e600 : 60 * 10 = 600 := rfl
  have e590 : 59 * 10 = 590 := rfl
  have e370 : 37 * 10 = 370 := rfl
  rw [e740, e390, e600, e590, e370]
  have hA : A ^ 40 * (A ^ 780 * A ^ 370) = A ^ 600 * A ^ 590 := by
    rw [← pow_add, ← pow_add, ← pow_add]
  have h4 : (4 : ℝ) ^ 780 = (4 : ℝ) ^ 390 * (4 : ℝ) ^ 390 := by
    rw [← pow_add]
  have hB : B ^ 780 = B ^ 390 * B ^ 390 := by
    rw [← pow_add]
  have hC : C ^ 740 = C ^ 370 * C ^ 370 := by
    rw [← pow_add]
  generalize (4 : ℝ) ^ 780 = F780, (4 : ℝ) ^ 390 = F390 at h4 ⊢
  generalize A ^ 780 = A780, A ^ 370 = A370, A ^ 40 = A40, A ^ 600 = A600, A ^ 590 = A590 at hA ⊢
  generalize B ^ 780 = B780, B ^ 390 = B390 at hB ⊢
  generalize C ^ 740 = C740, C ^ 370 = C370 at hC ⊢
  rw [h4, hB, hC]
  linear_combination (F390 * F390 * B390 * B390 * C370 * C370) * hA

theorem kernelFiveFifteen_factor (x : ℝ) :
    kernelFiveFifteen x =
      ((4 : ℝ) ^ 39 * x ^ 60 * (1 - x) ^ 39 * (3 - 4 * x) ^ 37) ^ 10 *
      ((4 : ℝ) ^ 39 * x ^ 59 * (1 - x) ^ 39 * (3 - 4 * x) ^ 37) ^ 10 :=
  kernelFiveFifteen_factor_abstract x (1 - x) (3 - 4 * x)

/-- Symbolic AM-GM scaling helper that never expands powers of `A, B, C`. -/
theorem am_gm_bound_step {u₁ u₂ u₃ A B C S cap : ℝ} {k₁ : ℕ}
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hu₃ : 0 < u₃)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hk₁ : 0 < k₁)
    (hlin : ((k₁ : ℝ) * (u₁ * A) + (39 : ℝ) * (u₂ * B) + (37 : ℝ) * (u₃ * C)) /
        ((k₁ + 39 + 37 : ℕ) : ℝ) ≤ S / ((k₁ + 39 + 37 : ℕ) : ℝ))
    (hnum : (4 : ℝ) ^ 39 * (S / ((k₁ + 39 + 37 : ℕ) : ℝ)) ^ (k₁ + 39 + 37) ≤
        cap * (u₁ ^ k₁ * u₂ ^ 39 * u₃ ^ 37)) :
    (4 : ℝ) ^ 39 * A ^ k₁ * B ^ 39 * C ^ 37 ≤ cap := by
  have ham := nat_weighted_am_gm3 (a₁ := u₁ * A) (a₂ := u₂ * B) (a₃ := u₃ * C)
    (by positivity) (by positivity) (by positivity)
    (k₁ := k₁) (k₂ := 39) (k₃ := 37) hk₁ (by decide) (by decide)
  have ham' : (u₁ * A) ^ k₁ * (u₂ * B) ^ 39 * (u₃ * C) ^ 37 ≤
      (S / ((k₁ + 39 + 37 : ℕ) : ℝ)) ^ (k₁ + 39 + 37) :=
    le_trans ham (pow_le_pow_left₀ (by positivity) (by simpa using hlin) _)
  have hmul := mul_le_mul_of_nonneg_left ham' (show (0 : ℝ) ≤ (4 : ℝ) ^ 39 by positivity)
  have hlhs : (4 : ℝ) ^ 39 * ((u₁ * A) ^ k₁ * (u₂ * B) ^ 39 * (u₃ * C) ^ 37) =
      (u₁ ^ k₁ * u₂ ^ 39 * u₃ ^ 37) * ((4 : ℝ) ^ 39 * A ^ k₁ * B ^ 39 * C ^ 37) := by
    simp only [mul_pow]; ring
  rw [hlhs] at hmul
  have hcomb : (u₁ ^ k₁ * u₂ ^ 39 * u₃ ^ 37) * ((4 : ℝ) ^ 39 * A ^ k₁ * B ^ 39 * C ^ 37) ≤
      (u₁ ^ k₁ * u₂ ^ 39 * u₃ ^ 37) * cap := by
    calc (u₁ ^ k₁ * u₂ ^ 39 * u₃ ^ 37) * ((4 : ℝ) ^ 39 * A ^ k₁ * B ^ 39 * C ^ 37)
        ≤ (4 : ℝ) ^ 39 * (S / ((k₁ + 39 + 37 : ℕ) : ℝ)) ^ (k₁ + 39 + 37) := hmul
      _ ≤ cap * (u₁ ^ k₁ * u₂ ^ 39 * u₃ ^ 37) := hnum
      _ = (u₁ ^ k₁ * u₂ ^ 39 * u₃ ^ 37) * cap := mul_comm _ _
  exact le_of_mul_le_mul_left hcomb (by positivity)

theorem kernelFiveFifteen_le_in_arc {x : ℝ} (hlo : 7 / 20 ≤ x) (hhi : x ≤ 2 / 5) :
    kernelFiveFifteen x ≤ ((79 * 212 : ℝ) / (2 : ℝ) ^ 36) ^ 10 := by
  have hx0 : 0 ≤ x := by linarith
  have h1x : 0 ≤ 1 - x := by linarith
  have h34x : 0 ≤ 3 - 4 * x := by linarith
  rw [kernelFiveFifteen_factor x, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 10
  have hg₁ : (4 : ℝ) ^ 39 * x ^ 60 * (1 - x) ^ 39 * (3 - 4 * x) ^ 37 ≤ 79 / (2 : ℝ) ^ 18 :=
    am_gm_bound_step (u₁ := 229) (u₂ := 136) (u₃ := 57) (S := 11631) (k₁ := 60)
      (by norm_num) (by norm_num) (by norm_num) hx0 h1x h34x (by decide)
      (by push_cast; linarith) (by norm_num)
  have hg₂ : (4 : ℝ) ^ 39 * x ^ 59 * (1 - x) ^ 39 * (3 - 4 * x) ^ 37 ≤ 212 / (2 : ℝ) ^ 18 :=
    am_gm_bound_step (u₁ := 135) (u₂ := 79) (u₃ := 33) (S := 6744) (k₁ := 59)
      (by norm_num) (by norm_num) (by norm_num) hx0 h1x h34x (by decide)
      (by push_cast; linarith) (by norm_num)
  have hmul := mul_le_mul hg₁ hg₂ (by positivity) (by positivity)
  exact le_trans hmul (by norm_num)

theorem kernelFiveFifteen_le_out_arc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hout : x < 7 / 20 ∨ 2 / 5 < x) :
    kernelFiveFifteen x ≤ ((64 * 182 : ℝ) / (2 : ℝ) ^ 36) ^ 10 := by
  rcases hout with hlt | hgt
  · have h1x : 0 ≤ 1 - x := by linarith
    have h34x : 0 ≤ 3 - 4 * x := by linarith
    rw [kernelFiveFifteen_factor x, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 10
    have hg₁ : (4 : ℝ) ^ 39 * x ^ 60 * (1 - x) ^ 39 * (3 - 4 * x) ^ 37 ≤ 64 / (2 : ℝ) ^ 18 :=
      am_gm_bound_step (u₁ := 9) (u₂ := 5) (u₃ := 2) (S := 8683 / 20) (k₁ := 60)
        (by norm_num) (by norm_num) (by norm_num) hx0 h1x h34x (by decide)
        (by push_cast; linarith) (by norm_num)
    have hg₂ : (4 : ℝ) ^ 39 * x ^ 59 * (1 - x) ^ 39 * (3 - 4 * x) ^ 37 ≤ 182 / (2 : ℝ) ^ 18 :=
      am_gm_bound_step (u₁ := 9) (u₂ := 5) (u₃ := 2) (S := 431) (k₁ := 59)
        (by norm_num) (by norm_num) (by norm_num) hx0 h1x h34x (by decide)
        (by push_cast; linarith) (by norm_num)
    have hmul := mul_le_mul hg₁ hg₂ (by positivity) (by positivity)
    exact le_trans hmul (by norm_num)
  · by_cases hx34 : x ≤ 3 / 4
    · have h1x : 0 ≤ 1 - x := by linarith
      have h34x : 0 ≤ 3 - 4 * x := by linarith
      rw [kernelFiveFifteen_factor x, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 10
      have hg₁ : (4 : ℝ) ^ 39 * x ^ 60 * (1 - x) ^ 39 * (3 - 4 * x) ^ 37 ≤ 64 / (2 : ℝ) ^ 18 :=
        am_gm_bound_step (u₁ := 11) (u₂ := 7) (u₃ := 3) (S := 2916 / 5) (k₁ := 60)
          (by norm_num) (by norm_num) (by norm_num) hx0 h1x h34x (by decide)
          (by push_cast; linarith) (by norm_num)
      have hg₂ : (4 : ℝ) ^ 39 * x ^ 59 * (1 - x) ^ 39 * (3 - 4 * x) ^ 37 ≤ 182 / (2 : ℝ) ^ 18 :=
        am_gm_bound_step (u₁ := 15) (u₂ := 9) (u₃ := 4) (S := 3859 / 5) (k₁ := 59)
          (by norm_num) (by norm_num) (by norm_num) hx0 h1x h34x (by decide)
          (by push_cast; linarith) (by norm_num)
      have hmul := mul_le_mul hg₁ hg₂ (by positivity) (by positivity)
      exact le_trans hmul (by norm_num)
    · have hx34' : 3 / 4 < x := lt_of_not_ge hx34
      have h10th : kernelFiveFifteen x =
          (x ^ 4 * (4 * x * (1 - x)) ^ 78 * (x * (3 - 4 * x) ^ 2) ^ 37) ^ 10 := by
        unfold kernelFiveFifteen
        simp only [mul_pow, ← pow_mul]
      rw [h10th]
      have h4x_nn : 0 ≤ 4 * x * (1 - x) := by nlinarith only [hx0, hx1]
      have h4x : 4 * x * (1 - x) ≤ 3 / 4 := by
        have hsq : (2 * x - 1) ^ 2 ≥ (1 / 2 : ℝ) ^ 2 := by nlinarith only [hx34']
        nlinarith only [hsq]
      have h3x_nn : 0 ≤ x * (3 - 4 * x) ^ 2 := by positivity
      have h3x : x * (3 - 4 * x) ^ 2 ≤ 1 := by
        have h1 : (3 - 4 * x) ^ 2 ≤ 1 := by nlinarith only [hx34', hx1]
        nlinarith only [hx0, hx1, h1]
      refine pow_le_pow_left₀ (mul_nonneg (mul_nonneg (pow_nonneg hx0 4) (pow_nonneg h4x_nn 78))
        (pow_nonneg h3x_nn 37)) ?_ 10
      have hp1 : x ^ 4 ≤ 1 := pow_le_one₀ hx0 hx1
      have hp2 : (4 * x * (1 - x)) ^ 78 ≤ (3 / 4 : ℝ) ^ 78 := pow_le_pow_left₀ h4x_nn h4x 78
      have hp3 : (x * (3 - 4 * x) ^ 2) ^ 37 ≤ 1 := pow_le_one₀ h3x_nn h3x
      have h12 : x ^ 4 * (4 * x * (1 - x)) ^ 78 ≤ 1 * (3 / 4 : ℝ) ^ 78 :=
        mul_le_mul hp1 hp2 (pow_nonneg h4x_nn 78) zero_le_one
      have h123 : x ^ 4 * (4 * x * (1 - x)) ^ 78 * (x * (3 - 4 * x) ^ 2) ^ 37 ≤
          (1 * (3 / 4 : ℝ) ^ 78) * 1 :=
        mul_le_mul h12 hp3 (pow_nonneg h3x_nn 37) (by positivity)
      exact le_trans h123 (by norm_num)

/-- Elementary arc-index localization for `sin²(π j / 2711) ∈ [7/20, 2/5]` (`j < 2711`). -/
theorem hot_arc_index_mem {j : ℕ} (hj : j < 2711)
    (hlo : (7 / 20 : ℝ) ≤ Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2)
    (hhi : Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2 ≤ 2 / 5) :
    j ∈ Finset.Icc 510 691 ∪ Finset.Icc 2020 2201 := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have half_arc : ∀ {k : ℕ}, 2 * k ≤ 2711 →
      (7 / 20 : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / 2711) ^ 2 →
      Real.sin (Real.pi * (k : ℝ) / 2711) ^ 2 ≤ 2 / 5 →
      510 ≤ k ∧ k ≤ 691 := by
    intro k hk hlo_k hhi_k
    let u : ℝ := Real.pi * (k : ℝ) / 2711
    have hk_le : (k : ℝ) ≤ 2711 / 2 := by
      have h2k : (2 : ℝ) * (k : ℝ) ≤ 2711 := by exact_mod_cast hk
      linarith
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hu_half : u ≤ Real.pi / 2 := by
      dsimp [u]; nlinarith [Real.pi_pos]
    have hsin_nn : 0 ≤ Real.sin u :=
      Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
    have hcos_nn : 0 ≤ Real.cos u :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu_half⟩
    have hsin_gt : (59 / 100 : ℝ) < Real.sin u := by nlinarith
    have hu_ge_sin : Real.sin u ≤ u := Real.sin_le hu0
    have hk_gt : (509 : ℝ) < (k : ℝ) := by
      dsimp [u] at hu_ge_sin; nlinarith
    have hk_ge : 510 ≤ k := by
      have hk_gt' : 509 < k := by exact_mod_cast hk_gt
      omega
    have hcos_sq : (3 / 5 : ℝ) ≤ Real.cos u ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq u]
    have hcos_gt : (77 / 100 : ℝ) < Real.cos u := by nlinarith
    have hcomp_nn : 0 ≤ Real.pi / 2 - u := by linarith
    have hcos_le_comp : Real.cos u ≤ Real.pi / 2 - u := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.sin_le hcomp_nn
    have hk_lt : (k : ℝ) < 692 := by
      dsimp [u] at hcos_le_comp; nlinarith
    have hk_le691 : k ≤ 691 := by
      have hk_lt' : k < 692 := by exact_mod_cast hk_lt
      omega
    exact ⟨hk_ge, hk_le691⟩
  rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
  by_cases h2j : 2 * j ≤ 2711
  · exact Or.inl (half_arc h2j hlo hhi)
  · right
    let k : ℕ := 2711 - j
    have h2k : 2 * k ≤ 2711 := by dsimp [k]; omega
    have hsin_eq : Real.sin (Real.pi * (k : ℝ) / 2711) =
        Real.sin (Real.pi * (j : ℝ) / 2711) := by
      have harg : Real.pi * (k : ℝ) / 2711 = Real.pi - Real.pi * (j : ℝ) / 2711 := by
        have hcast : (k : ℝ) = 2711 - (j : ℝ) := by
          dsimp [k]; exact Nat.cast_sub (le_of_lt hj)
        rw [hcast]; ring
      rw [harg, Real.sin_pi_sub]
    rw [← hsin_eq] at hlo hhi
    rcases half_arc h2k hlo hhi with ⟨hk1, hk2⟩
    dsimp [k] at hk1 hk2
    omega

/-- **Exact strict deficit at `(s, m) = (5, 15)`**:
`polyL1Norm (univariateEulerPoly 5 15) < 2 ^ 1085`. -/
theorem polyL1Norm_five_fifteen_lt :
    polyL1Norm (univariateEulerPoly 5 15) < 2 ^ 1085 := by
  classical
  have hsupp : (univariateEulerPoly 5 15).support ⊆ Finset.range 2711 := by
    have h := univariateEulerPoly_support_subset 5 15
    have hdim : dimV 5 15 + 2 * dimW 5 15 + 3 * dimU 5 15 + 1 = 2711 := by decide
    rwa [hdim] at h
  have hparseval := polyL1Norm_sq_le_sum_normSq_rootsOfUnity (by decide : 0 < 2711)
    (univariateEulerPoly 5 15) hsupp
  have hdv : dimV 5 15 = 40 := by decide
  have hdw : dimW 5 15 = 780 := by decide
  have hdu : dimU 5 15 = 370 := by decide
  have hterm : ∀ j ∈ Finset.range 2711,
      Complex.normSq (evalZ (unitCircle (2 * Real.pi * (j : ℝ) / ((2711 : ℕ) : ℝ)))
        (univariateEulerPoly 5 15)) =
        (4 : ℝ) ^ 1190 * kernelFiveFifteen (Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2) := by
    intro j _
    rw [normSq_evalZ_univariateEulerPoly, hdv, hdw, hdu]
    have hhalf : (2 * Real.pi * (j : ℝ) / ((2711 : ℕ) : ℝ)) / 2 =
        Real.pi * (j : ℝ) / 2711 := by
      push_cast; ring
    rw [hhalf]
    have h4 : 40 + 780 + 370 = 1190 := rfl
    rw [h4]
    unfold kernelFiveFifteen
    simp only [mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hparseval
  let S_hot := (Finset.range 2711).filter (fun j : ℕ =>
    (7 / 20 : ℝ) ≤ Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2 ∧
    Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2 ≤ 2 / 5)
  let S_cold := (Finset.range 2711).filter (fun j : ℕ =>
    ¬((7 / 20 : ℝ) ≤ Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2 ∧
      Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2 ≤ 2 / 5))
  have hsplit :
      (∑ j ∈ Finset.range 2711,
        kernelFiveFifteen (Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2)) =
      (∑ j ∈ S_hot, kernelFiveFifteen (Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2)) +
      (∑ j ∈ S_cold, kernelFiveFifteen (Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range 2711) _ _).symm
  have hcard_hot : S_hot.card ≤ 364 := by
    have hsub : S_hot ⊆ Finset.Icc 510 691 ∪ Finset.Icc 2020 2201 := by
      intro j hj
      simp only [S_hot, Finset.mem_filter, Finset.mem_range] at hj
      exact hot_arc_index_mem hj.1 hj.2.1 hj.2.2
    have hc : (Finset.Icc 510 691 ∪ Finset.Icc 2020 2201).card ≤ 364 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      simp [Nat.card_Icc]
    exact le_trans (Finset.card_le_card hsub) hc
  have hcard_cold : S_cold.card ≤ 2711 :=
    le_trans (Finset.card_filter_le _ _) (by simp)
  have hsum_hot :
      (∑ j ∈ S_hot, kernelFiveFifteen (Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2)) ≤
        364 * ((79 * 212 : ℝ) / (2 : ℝ) ^ 36) ^ 10 := by
    calc (∑ j ∈ S_hot, kernelFiveFifteen (Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2))
        ≤ ∑ _j ∈ S_hot, ((79 * 212 : ℝ) / (2 : ℝ) ^ 36) ^ 10 := by
            refine Finset.sum_le_sum fun j hj => ?_
            simp only [S_hot, Finset.mem_filter] at hj
            exact kernelFiveFifteen_le_in_arc hj.2.1 hj.2.2
      _ = (S_hot.card : ℝ) * ((79 * 212 : ℝ) / (2 : ℝ) ^ 36) ^ 10 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 364 * ((79 * 212 : ℝ) / (2 : ℝ) ^ 36) ^ 10 := by
            have hc' : (S_hot.card : ℝ) ≤ 364 := by exact_mod_cast hcard_hot
            exact mul_le_mul_of_nonneg_right hc' (by positivity)
  have hsum_cold :
      (∑ j ∈ S_cold, kernelFiveFifteen (Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2)) ≤
        2711 * ((64 * 182 : ℝ) / (2 : ℝ) ^ 36) ^ 10 := by
    calc (∑ j ∈ S_cold, kernelFiveFifteen (Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2))
        ≤ ∑ _j ∈ S_cold, ((64 * 182 : ℝ) / (2 : ℝ) ^ 36) ^ 10 := by
            refine Finset.sum_le_sum fun j hj => ?_
            simp only [S_cold, Finset.mem_filter] at hj
            let x := Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2
            have hx0 : 0 ≤ x := sq_nonneg _
            have hx1 : x ≤ 1 := Real.sin_sq_le_one _
            have hout : x < 7 / 20 ∨ 2 / 5 < x := by
              by_cases h1 : (7 / 20 : ℝ) ≤ x
              · right; exact lt_of_not_ge fun h2 => hj.2 ⟨h1, h2⟩
              · left; exact lt_of_not_ge h1
            exact kernelFiveFifteen_le_out_arc hx0 hx1 hout
      _ = (S_cold.card : ℝ) * ((64 * 182 : ℝ) / (2 : ℝ) ^ 36) ^ 10 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2711 * ((64 * 182 : ℝ) / (2 : ℝ) ^ 36) ^ 10 := by
            have hc' : (S_cold.card : ℝ) ≤ 2711 := by exact_mod_cast hcard_cold
            exact mul_le_mul_of_nonneg_right hc' (by positivity)
  have hsum_lt :
      (∑ j ∈ Finset.range 2711,
        kernelFiveFifteen (Real.sin (Real.pi * (j : ℝ) / 2711) ^ 2)) <
        ((1 / (2 : ℝ) ^ 21)) ^ 10 := by
    rw [hsplit]
    have hnum : (364 : ℝ) * ((79 * 212 : ℝ) / (2 : ℝ) ^ 36) ^ 10 +
        (2711 : ℝ) * ((64 * 182 : ℝ) / (2 : ℝ) ^ 36) ^ 10 < ((1 / (2 : ℝ) ^ 21)) ^ 10 := by
      norm_num
    linarith
  have hsq_lt : (polyL1Norm (univariateEulerPoly 5 15) : ℝ) ^ 2 < ((2 : ℝ) ^ 1085) ^ 2 := by
    have h1 : (4 : ℝ) ^ 1190 * ((1 / (2 : ℝ) ^ 21)) ^ 10 = ((2 : ℝ) ^ 1085) ^ 2 := by
      have h4base : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4base, ← pow_mul, one_div_pow, ← pow_mul, ← pow_mul, mul_one_div,
        div_eq_iff (by positivity), ← pow_add]
    have hmul_lt := mul_lt_mul_of_pos_left hsum_lt (show (0 : ℝ) < (4 : ℝ) ^ 1190 by positivity)
    rw [h1] at hmul_lt
    exact lt_of_le_of_lt hparseval hmul_lt
  have hreal_lt : (polyL1Norm (univariateEulerPoly 5 15) : ℝ) < (2 : ℝ) ^ 1085 := by
    by_contra hge
    have hge' : (2 : ℝ) ^ 1085 ≤ (polyL1Norm (univariateEulerPoly 5 15) : ℝ) := le_of_not_gt hge
    have hsq_ge : ((2 : ℝ) ^ 1085) ^ 2 ≤ (polyL1Norm (univariateEulerPoly 5 15) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge' 2
    exact not_lt_of_ge hsq_ge hsq_lt
  exact_mod_cast hreal_lt

/-- **Answer to Ames–Cagliero–Cruz (`arXiv:1208.6588v3`)**:
For *every* `r : ℕ` and *every* internal Lie `ℤ^r`-multigrading `G` of the indecomposable,
positively graded 3-step nilpotent rational Lie algebra `HalperinLie 5 15`, the multivariable
Laurent Euler polynomial `eulerPoly G` has `ℓ₁` norm strictly smaller than `2 ^ dim_ℚ Z(𝔤)`. -/
theorem lieMultigrading_deficit_five_fifteen {r : ℕ}
    (G : (Fin r → ℤ) → Submodule ℚ (HalperinLie 5 15)) (hG : IsLieMultigrading G) :
    laurentL1Norm (eulerPoly G hG.1) <
      2 ^ Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie 5 15)) := by
  have hle := (eulerPoly_norm_of_lieMultigrading (s := 5) (m := 15)
    (by decide) (by decide) G hG).2.2
  rw [finrank_center_five_fifteen]
  exact lt_of_le_of_lt hle polyL1Norm_five_fifteen_lt


/-! ## Section 4: Infinite-Family Exponential Deficit `(s, m) = (h², 4 h³ - h²)` (`h ≥ 3`) -/

/-- Uniform unit-circle separation bound: `(4 x (1 - x))^12 * (x (3 - 4 x)^2) ≤ 2 / 3` on `[0, 1]`. -/
theorem unitCircle_weight_two_three_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (4 * x * (1 - x)) ^ 12 * (x * (3 - 4 * x) ^ 2) ≤ 2 / 3 := by
  by_cases hx34 : x ≤ 3 / 4
  · have h1x : 0 ≤ 1 - x := by linarith
    have h34x : 0 ≤ 3 - 4 * x := by linarith
    have ham := nat_weighted_am_gm3 (a₁ := 4 * x) (a₂ := 3 * (1 - x)) (a₃ := 2 * (3 - 4 * x))
      (by positivity) (by positivity) (by positivity)
      (k₁ := 13) (k₂ := 12) (k₃ := 2) (by decide) (by decide) (by decide)
    have hsum : ((13 : ℕ) : ℝ) * (4 * x) + ((12 : ℕ) : ℝ) * (3 * (1 - x)) +
        ((2 : ℕ) : ℝ) * (2 * (3 - 4 * x)) = 48 := by
      push_cast; ring
    have htot : ((13 + 12 + 2 : ℕ) : ℝ) = 27 := by norm_num
    rw [hsum, htot] at ham
    have hrew : (4 * x) ^ 13 * (3 * (1 - x)) ^ 12 * (2 * (3 - 4 * x)) ^ 2 =
        (16 * (3 : ℝ) ^ 12) * ((4 * x * (1 - x)) ^ 12 * (x * (3 - 4 * x) ^ 2)) := by
      simp only [mul_pow]; ring
    rw [hrew] at ham
    have hnum : (48 / (27 : ℝ)) ^ 27 ≤ (16 * (3 : ℝ) ^ 12) * (2 / 3 : ℝ) := by norm_num
    exact le_of_mul_le_mul_left (le_trans ham hnum) (by positivity)
  · have hx34' : 3 / 4 < x := lt_of_not_ge hx34
    have h4x : 4 * x * (1 - x) ≤ 3 / 4 := by
      have hsq : (2 * x - 1) ^ 2 ≥ (1 / 2 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h3x : x * (3 - 4 * x) ^ 2 ≤ 1 := by
      have h1 : (3 - 4 * x) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hp1 : (4 * x * (1 - x)) ^ 12 ≤ (3 / 4 : ℝ) ^ 12 :=
      pow_le_pow_left₀ (by nlinarith) h4x 12
    have hmul : (4 * x * (1 - x)) ^ 12 * (x * (3 - 4 * x) ^ 2) ≤ (3 / 4 : ℝ) ^ 12 * 1 :=
      mul_le_mul hp1 h3x (by positivity) (by positivity)
    have hnum : (3 / 4 : ℝ) ^ 12 * 1 ≤ 2 / 3 := by norm_num
    exact le_trans hmul hnum

theorem family_hypotheses {h : ℕ} (hh : 2 ≤ h) :
    2 ≤ h ^ 2 ∧ 2 * h ^ 2 + 3 ≤ 4 * h ^ 3 - h ^ 2 := by
  refine ⟨by nlinarith, ?_⟩
  have h1 : 3 * h ^ 2 + 3 ≤ 4 * h ^ 3 := by
    have hcube : 2 * h ^ 2 ≤ h ^ 3 := by nlinarith
    nlinarith
  omega

theorem three_dvd_two_h_sq_mul (h : ℕ) :
    3 ∣ (2 * h ^ 2) * ((2 * h ^ 2) ^ 2 - 1) := by
  have hmod : h % 3 = 0 ∨ h % 3 = 1 ∨ h % 3 = 2 := by omega
  rcases hmod with hm0 | hm1 | hm2
  · refine dvd_mul_of_dvd_left ?_ _
    rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨q, rfl⟩
    exact ⟨6 * q ^ 2, by ring⟩
  · refine dvd_mul_of_dvd_right ?_ _
    obtain ⟨q, rfl⟩ : ∃ q, h = 3 * q + 1 := ⟨h / 3, by omega⟩
    have h1 : 1 ≤ 2 * (3 * q + 1) ^ 2 := by
      have : 1 ≤ 3 * q + 1 := by omega
      nlinarith
    have hpos : 1 ≤ (2 * (3 * q + 1) ^ 2) ^ 2 := by nlinarith
    refine ⟨108 * q ^ 4 + 144 * q ^ 3 + 72 * q ^ 2 + 16 * q + 1, ?_⟩
    zify [hpos]
    ring
  · refine dvd_mul_of_dvd_right ?_ _
    obtain ⟨q, rfl⟩ : ∃ q, h = 3 * q + 2 := ⟨h / 3, by omega⟩
    have h1 : 1 ≤ 2 * (3 * q + 2) ^ 2 := by
      have : 1 ≤ 3 * q + 2 := by omega
      nlinarith
    have hpos : 1 ≤ (2 * (3 * q + 2) ^ 2) ^ 2 := by nlinarith
    refine ⟨108 * q ^ 4 + 288 * q ^ 3 + 288 * q ^ 2 + 128 * q + 21, ?_⟩
    zify [hpos]
    ring

theorem family_dims_formulas {h : ℕ} (hh : 3 ≤ h) :
    let s := h ^ 2
    let m := 4 * h ^ 3 - h ^ 2
    dimV s m = 8 * h ^ 3 ∧
    dimW s m = 32 * h ^ 6 - 4 * h ^ 3 ∧
    dimP s m = 2 * h ^ 4 - h ^ 2 + 4 * h ^ 3 ∧
    3 * dimU s m = 8 * h ^ 6 + 24 * h ^ 3 - 2 * h ^ 2 ∧
    dimP s m ≤ dimW s m ∧
    dimW s m ≤ 12 * dimU s m := by
  intro s m
  have hs_le : h ^ 2 ≤ 4 * h ^ 3 := by
    have : 1 ≤ h := by omega
    nlinarith
  have hsm : s + m = 4 * h ^ 3 := by dsimp [s, m]; omega
  have hms : m + s = 4 * h ^ 3 := by omega
  have hdv : dimV s m = 8 * h ^ 3 := by unfold dimV; omega
  have hh3_ge : 27 ≤ h ^ 3 := by nlinarith
  have hh6_ge : h ^ 3 ≤ h ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hdw : dimW s m = 32 * h ^ 6 - 4 * h ^ 3 := by
    unfold dimW
    rw [hdv, Nat.choose_two_right]
    have hpos1 : 1 ≤ 8 * h ^ 3 := by omega
    have hp6 : 4 * h ^ 3 ≤ 32 * h ^ 6 := by omega
    have hmul : 2 * (32 * h ^ 6 - 4 * h ^ 3) = 8 * h ^ 3 * (8 * h ^ 3 - 1) := by
      zify [hpos1, hp6]; ring
    omega
  have hdp : dimP s m = 2 * h ^ 4 - h ^ 2 + 4 * h ^ 3 := by
    unfold dimP
    rw [Nat.add_assoc, hms, Nat.choose_two_right]
    have h2s : 2 * s = 2 * h ^ 2 := rfl
    rw [h2s]
    have hpos1 : 1 ≤ 2 * h ^ 2 := by nlinarith
    have hp4 : h ^ 2 ≤ 2 * h ^ 4 := by
      have : h ^ 2 ≤ h ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hmul : 2 * (2 * h ^ 4 - h ^ 2) = 2 * h ^ 2 * (2 * h ^ 2 - 1) := by
      zify [hpos1, hp4]; ring
    omega
  have hdu3 : 3 * dimU s m = 8 * h ^ 6 + 24 * h ^ 3 - 2 * h ^ 2 := by
    unfold dimU
    rw [hms]
    have hdvd := three_dvd_two_h_sq_mul h
    have h2s : 2 * s = 2 * h ^ 2 := rfl
    rw [h2s]
    have hdiv3 : 3 * ((2 * h ^ 2) * ((2 * h ^ 2) ^ 2 - 1) / 3) =
        (2 * h ^ 2) * ((2 * h ^ 2) ^ 2 - 1) := Nat.mul_div_cancel' hdvd
    rw [Nat.mul_add, hdiv3]
    have hp1 : 1 ≤ (2 * h ^ 2) ^ 2 := by
      have : 1 ≤ 2 * h ^ 2 := by nlinarith
      nlinarith
    have hp6 : 2 * h ^ 2 ≤ 8 * h ^ 6 + 24 * h ^ 3 := by
      have : h ^ 2 ≤ h ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    zify [hp1, hp6]
    ring
  have hpw : dimP s m ≤ dimW s m := by
    rw [hdp, hdw]
    have hh4_le : h ^ 4 ≤ h ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have h1 : 2 * h ^ 4 + 8 * h ^ 3 ≤ 32 * h ^ 6 := by omega
    omega
  have hwu : dimW s m ≤ 12 * dimU s m := by
    have h12u : 12 * dimU s m = 4 * (3 * dimU s m) := by ring
    rw [h12u, hdu3, hdw]
    have hh2_le : h ^ 2 ≤ h ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  exact ⟨hdv, hdw, hdp, hdu3, hpw, hwu⟩

theorem degree_bound_le_three_halves_pow {h : ℕ} (hh : 3 ≤ h) :
    (88 : ℝ) * (h : ℝ) ^ 6 ≤ (3 / 2 : ℝ) ^ (10 * h) := by
  obtain ⟨t, rfl⟩ : ∃ t, h = t + 3 := ⟨h - 3, by omega⟩
  clear hh
  induction t with
  | zero => norm_num
  | succ t ih =>
      have hstep : ((t + 1 + 3 : ℕ) : ℝ) ^ 6 ≤ (4 / 3 : ℝ) ^ 6 * ((t + 3 : ℕ) : ℝ) ^ 6 := by
        have hlin : ((t + 1 + 3 : ℕ) : ℝ) ≤ (4 / 3 : ℝ) * ((t + 3 : ℕ) : ℝ) := by
          push_cast; linarith
        have hpow := pow_le_pow_left₀ (by positivity) hlin 6
        simpa [mul_pow] using hpow
      have hbase : (4 / 3 : ℝ) ^ 6 ≤ (3 / 2 : ℝ) ^ 10 := by norm_num
      have hexp : 10 * (t + 1 + 3) = 10 * (t + 3) + 10 := by ring
      rw [hexp, pow_add]
      calc (88 : ℝ) * ((t + 1 + 3 : ℕ) : ℝ) ^ 6
          ≤ 88 * ((4 / 3 : ℝ) ^ 6 * ((t + 3 : ℕ) : ℝ) ^ 6) :=
            mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ = ((4 / 3 : ℝ) ^ 6) * (88 * ((t + 3 : ℕ) : ℝ) ^ 6) := by ring
        _ ≤ ((3 / 2 : ℝ) ^ 10) * ((3 / 2 : ℝ) ^ (10 * (t + 3))) :=
            mul_le_mul hbase ih (by positivity) (by positivity)
        _ = (3 / 2 : ℝ) ^ (10 * (t + 3)) * (3 / 2 : ℝ) ^ 10 := by ring

theorem family_exponent_budget_poly (t : ℕ) :
    3 * ((3 * (32 * ((t : ℤ) + 3) ^ 6 - 4 * ((t : ℤ) + 3) ^ 3) -
          3 * (2 * ((t : ℤ) + 3) ^ 4 - ((t : ℤ) + 3) ^ 2 + 4 * ((t : ℤ) + 3) ^ 3) +
          (8 * ((t : ℤ) + 3) ^ 6 + 24 * ((t : ℤ) + 3) ^ 3 - 2 * ((t : ℤ) + 3) ^ 2)) +
        2000 +
        1400 * (8 * ((t : ℤ) + 3) ^ 3 +
          (2 * ((t : ℤ) + 3) ^ 4 - ((t : ℤ) + 3) ^ 2 + 4 * ((t : ℤ) + 3) ^ 3)) +
        4000 * ((t : ℤ) + 3)) ≤
    100 * ((32 * ((t : ℤ) + 3) ^ 6 - 4 * ((t : ℤ) + 3) ^ 3) - 11) := by
  let L : ℤ :=
    3 * ((3 * (32 * ((t : ℤ) + 3) ^ 6 - 4 * ((t : ℤ) + 3) ^ 3) -
          3 * (2 * ((t : ℤ) + 3) ^ 4 - ((t : ℤ) + 3) ^ 2 + 4 * ((t : ℤ) + 3) ^ 3) +
          (8 * ((t : ℤ) + 3) ^ 6 + 24 * ((t : ℤ) + 3) ^ 3 - 2 * ((t : ℤ) + 3) ^ 2)) +
        2000 +
        1400 * (8 * ((t : ℤ) + 3) ^ 3 +
          (2 * ((t : ℤ) + 3) ^ 4 - ((t : ℤ) + 3) ^ 2 + 4 * ((t : ℤ) + 3) ^ 3)) +
        4000 * ((t : ℤ) + 3))
  let R : ℤ := 100 * ((32 * ((t : ℤ) + 3) ^ 6 - 4 * ((t : ℤ) + 3) ^ 3) - 11)
  let P : ℤ :=
    2888 * (t : ℤ) ^ 6 + 51984 * (t : ℤ) ^ 5 + 381498 * (t : ℤ) ^ 4 +
      1408136 * (t : ℤ) ^ 3 + 2603289 * (t : ℤ) ^ 2 + 1947030 * (t : ℤ) + 49483
  change L ≤ R
  have hdiff : R - L = P := by dsimp [L, R, P]; ring
  have hP : 0 ≤ P := by dsimp [P]; positivity
  omega

/-- **Exponential deficit for the infinite family `(s, m) = (h², 4 h³ - h²)` (`h ≥ 3`)**:
`polyL1Norm (univariateEulerPoly (h^2) (4*h^3 - h^2)) ≤ exp (-(1/800) * z) * 2 ^ z`. -/
theorem polyL1Norm_infinite_family_exponential_deficit {h : ℕ} (hh : 3 ≤ h) :
    let s := h ^ 2
    let m := 4 * h ^ 3 - h ^ 2
    let z := Module.finrank ℚ (LieAlgebra.center ℚ (HalperinLie s m))
    (polyL1Norm (univariateEulerPoly s m) : ℝ) ≤
      Real.exp (-(1 / 800 : ℝ) * (z : ℝ)) * (2 : ℝ) ^ z := by
  intro s m z
  have hhyp := family_hypotheses (show 2 ≤ h by omega)
  rcases family_dims_formulas hh with ⟨hdv, hdw, hdp, hdu3, hpw, hwu⟩
  have hz_eq : z = dimW s m - dimP s m + dimU s m :=
    HalperinLie.finrank_center_eq hhyp.1 hhyp.2
  let N : ℕ := dimV s m + 2 * dimW s m + 3 * dimU s m + 1
  have hN_pos : 0 < N := by dsimp [N]; omega
  have hsupp : (univariateEulerPoly s m).support ⊆ Finset.range N :=
    univariateEulerPoly_support_subset s m
  have hparseval := polyL1Norm_sq_le_sum_normSq_rootsOfUnity hN_pos (univariateEulerPoly s m) hsupp
  let q : ℕ := dimW s m / 12
  have h12q_le : 12 * q ≤ dimW s m := Nat.mul_div_le (dimW s m) 12
  have hq_le_u : q ≤ dimU s m := Nat.div_le_of_le_mul hwu
  have hpointwise : ∀ θ : ℝ,
      Complex.normSq (evalZ (unitCircle θ) (univariateEulerPoly s m)) ≤
        (4 : ℝ) ^ (dimV s m + dimW s m + dimU s m) * (2 / 3 : ℝ) ^ q := by
    intro θ
    rw [normSq_evalZ_univariateEulerPoly]
    let x : ℝ := Real.sin (θ / 2) ^ 2
    change (4 : ℝ) ^ (dimV s m + dimW s m + dimU s m) * x ^ dimV s m *
      (4 * x * (1 - x)) ^ dimW s m * (x * (3 - 4 * x) ^ 2) ^ dimU s m ≤ _
    have hx0 : 0 ≤ x := sq_nonneg _
    have hx1 : x ≤ 1 := Real.sin_sq_le_one _
    have hr1 : x ^ dimV s m ≤ 1 := pow_le_one₀ hx0 hx1
    have hr2_1 : 4 * x * (1 - x) ≤ 1 := by
      have hsq : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
      nlinarith only [hsq]
    have hr2_0 : 0 ≤ 4 * x * (1 - x) := by nlinarith only [hx0, hx1]
    have hr3_1 : x * (3 - 4 * x) ^ 2 ≤ 1 := by
      have hfact : 1 - x * (3 - 4 * x) ^ 2 = (1 - x) * (4 * x - 1) ^ 2 := by ring
      have hnn : 0 ≤ (1 - x) * (4 * x - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have hr3_0 : 0 ≤ x * (3 - 4 * x) ^ 2 := by positivity
    have hw_split : dimW s m = 12 * q + (dimW s m - 12 * q) := (Nat.add_sub_of_le h12q_le).symm
    have hu_split : dimU s m = q + (dimU s m - q) := (Nat.add_sub_of_le hq_le_u).symm
    have hcore : (4 * x * (1 - x)) ^ dimW s m * (x * (3 - 4 * x) ^ 2) ^ dimU s m ≤
        (2 / 3 : ℝ) ^ q := by
      conv_lhs => rw [hw_split, hu_split, pow_add, pow_add]
      have hrem1 : (4 * x * (1 - x)) ^ (dimW s m - 12 * q) ≤ 1 := pow_le_one₀ hr2_0 hr2_1
      have hrem2 : (x * (3 - 4 * x) ^ 2) ^ (dimU s m - q) ≤ 1 := pow_le_one₀ hr3_0 hr3_1
      have hmain : (4 * x * (1 - x)) ^ (12 * q) * (x * (3 - 4 * x) ^ 2) ^ q =
          ((4 * x * (1 - x)) ^ 12 * (x * (3 - 4 * x) ^ 2)) ^ q := by
        rw [pow_mul, ← mul_pow]
      have hmain_le : ((4 * x * (1 - x)) ^ 12 * (x * (3 - 4 * x) ^ 2)) ^ q ≤ (2 / 3 : ℝ) ^ q :=
        pow_le_pow_left₀ (by positivity) (unitCircle_weight_two_three_bound hx0 hx1) q
      calc ((4 * x * (1 - x)) ^ (12 * q) * (4 * x * (1 - x)) ^ (dimW s m - 12 * q)) *
            ((x * (3 - 4 * x) ^ 2) ^ q * (x * (3 - 4 * x) ^ 2) ^ (dimU s m - q))
          = ((4 * x * (1 - x)) ^ (12 * q) * (x * (3 - 4 * x) ^ 2) ^ q) *
              ((4 * x * (1 - x)) ^ (dimW s m - 12 * q) *
                (x * (3 - 4 * x) ^ 2) ^ (dimU s m - q)) := by ring
        _ ≤ (2 / 3 : ℝ) ^ q * (1 * 1) := by
              rw [hmain]
              exact mul_le_mul hmain_le
                (mul_le_mul hrem1 hrem2 (by positivity) zero_le_one)
                (by positivity) (by positivity)
        _ = (2 / 3 : ℝ) ^ q := by ring
    calc (4 : ℝ) ^ (dimV s m + dimW s m + dimU s m) * x ^ dimV s m *
          (4 * x * (1 - x)) ^ dimW s m * (x * (3 - 4 * x) ^ 2) ^ dimU s m
        = (4 : ℝ) ^ (dimV s m + dimW s m + dimU s m) *
            (x ^ dimV s m *
              ((4 * x * (1 - x)) ^ dimW s m * (x * (3 - 4 * x) ^ 2) ^ dimU s m)) := by ring
      _ ≤ (4 : ℝ) ^ (dimV s m + dimW s m + dimU s m) * (1 * (2 / 3 : ℝ) ^ q) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hr1 hcore (by positivity) zero_le_one
      _ = (4 : ℝ) ^ (dimV s m + dimW s m + dimU s m) * (2 / 3 : ℝ) ^ q := by ring
  have hsum_le :
      (polyL1Norm (univariateEulerPoly s m) : ℝ) ^ 2 ≤
        (N : ℝ) * (4 : ℝ) ^ (dimV s m + dimW s m + dimU s m) * (2 / 3 : ℝ) ^ q := by
    refine le_trans hparseval ?_
    calc (∑ j ∈ Finset.range N,
            Complex.normSq (evalZ (unitCircle (2 * Real.pi * (j : ℝ) / (N : ℝ)))
              (univariateEulerPoly s m)))
        ≤ ∑ _j ∈ Finset.range N,
            (4 : ℝ) ^ (dimV s m + dimW s m + dimU s m) * (2 / 3 : ℝ) ^ q :=
              Finset.sum_le_sum fun j _ => hpointwise _
      _ = (N : ℝ) * (4 : ℝ) ^ (dimV s m + dimW s m + dimU s m) * (2 / 3 : ℝ) ^ q := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  have hN_le : (N : ℝ) ≤ (3 / 2 : ℝ) ^ (10 * h) := by
    have hN_poly : N ≤ 88 * h ^ 6 := by
      dsimp [N]
      have h1 : dimV s m = 8 * h ^ 3 := hdv
      have h2 : dimW s m ≤ 32 * h ^ 6 := by rw [hdw]; omega
      have h3 : 3 * dimU s m ≤ 8 * h ^ 6 + 24 * h ^ 3 := by rw [hdu3]; omega
      have hh3_ge : 27 ≤ h ^ 3 := Nat.pow_le_pow_left hh 3
      have hh6_ge : 27 * h ^ 3 ≤ h ^ 6 := by
        rw [show h ^ 6 = h ^ 3 * h ^ 3 by ring]
        exact Nat.mul_le_mul_right (h ^ 3) hh3_ge
      omega
    exact le_trans (by exact_mod_cast hN_poly) (degree_bound_le_three_halves_pow hh)
  let r : ℕ := (dimV s m + dimP s m) / 2
  have h4nb_le : (4 : ℝ) ^ (dimV s m + dimP s m) ≤ (3 / 2 : ℝ) ^ (7 * r + 4) := by
    have hnb_le : dimV s m + dimP s m ≤ 2 * r + 1 := by dsimp [r]; omega
    have h4_mono : (4 : ℝ) ^ (dimV s m + dimP s m) ≤ (4 : ℝ) ^ (2 * r + 1) :=
      pow_le_pow_right₀ (by norm_num) hnb_le
    refine le_trans h4_mono ?_
    rw [pow_succ, pow_mul, show (4 : ℝ) ^ 2 = 16 by norm_num, pow_add, mul_comm ((16 : ℝ) ^ r)]
    have h16 : (16 : ℝ) ^ r ≤ ((3 / 2 : ℝ) ^ 7) ^ r :=
      pow_le_pow_left₀ (by positivity) (by norm_num) r
    rw [← pow_mul] at h16
    have h4_base : (4 : ℝ) ≤ (3 / 2 : ℝ) ^ 4 := by norm_num
    simpa [mul_comm] using mul_le_mul h4_base h16 (by positivity) (by positivity)
  let M : ℕ := 3 * z / 400 + 1
  have hexp_le : Real.exp ((z : ℝ) / 400) ≤ (3 / 2 : ℝ) ^ M := by
    have hexp_third : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
      have h1 := Real.add_one_le_exp (-1 / 3 : ℝ)
      have h2 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by linarith
      rw [Real.exp_neg] at h2
      have hexp_pos : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hexp_pos] at h2
      linarith
    have hM_ge : (z : ℝ) / 400 ≤ (M : ℝ) * (1 / 3 : ℝ) := by
      have hnat : 3 * z ≤ 400 * M := by dsimp [M]; omega
      have hreal : (3 : ℝ) * (z : ℝ) ≤ 400 * (M : ℝ) := by exact_mod_cast hnat
      linarith
    calc Real.exp ((z : ℝ) / 400)
        ≤ Real.exp ((M : ℝ) * (1 / 3 : ℝ)) := Real.exp_le_exp.mpr hM_ge
      _ = (Real.exp (1 / 3 : ℝ)) ^ M := Real.exp_nat_mul _ M
      _ ≤ (3 / 2 : ℝ) ^ M := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_third M
  have hexp_sum_le_q : 10 * h + (7 * r + 4) + M ≤ q := by
    obtain ⟨t, rfl⟩ : ∃ t, h = t + 3 := ⟨h - 3, by omega⟩
    have h3z : 3 * z = 3 * dimW s m - 3 * dimP s m + 3 * dimU s m := by
      rw [hz_eq]; omega
    have h400M : 400 * (M - 1) ≤ 3 * z := Nat.mul_div_le (3 * z) 400
    have h2r : 2 * r ≤ dimV s m + dimP s m := Nat.mul_div_le _ 2
    have h12q_gt : dimW s m - 11 ≤ 12 * q := by dsimp [q]; omega
    have ht3 : 27 ≤ (t + 3) ^ 3 := Nat.pow_le_pow_left (by omega : 3 ≤ t + 3) 3
    have ht6 : (t + 3) ^ 3 ≤ (t + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have ht4 : (t + 3) ^ 2 ≤ (t + 3) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have ht2 : (t + 3) ^ 2 ≤ (t + 3) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have hp6 : 4 * (t + 3) ^ 3 ≤ 32 * (t + 3) ^ 6 := by omega
    have hp4 : (t + 3) ^ 2 ≤ 2 * (t + 3) ^ 4 := by omega
    have hp6u : 2 * (t + 3) ^ 2 ≤ 8 * (t + 3) ^ 6 + 24 * (t + 3) ^ 3 := by omega
    have hw11 : 11 ≤ 32 * (t + 3) ^ 6 - 4 * (t + 3) ^ 3 := by omega
    have hp_sub : 3 * (2 * (t + 3) ^ 4 - (t + 3) ^ 2 + 4 * (t + 3) ^ 3) ≤
        3 * (32 * (t + 3) ^ 6 - 4 * (t + 3) ^ 3) := by
      have := hpw; rw [hdp, hdw] at this; omega
    suffices hpoly : 1200 * (10 * (t + 3) + (7 * r + 4) + M) ≤ 1200 * q by omega
    have h1200_lhs :
        1200 * (10 * (t + 3) + (7 * r + 4) + M) ≤
          3 * (3 * z + 2000 + 1400 * (dimV s m + dimP s m) + 4000 * (t + 3)) := by
      have hM_pos : 1 ≤ M := by dsimp [M]; omega
      omega
    have h1200_rhs : 100 * (dimW s m - 11) ≤ 1200 * q := by omega
    refine le_trans h1200_lhs (le_trans ?_ h1200_rhs)
    rw [h3z, hdv, hdw, hdp, hdu3]
    zify [hp_sub, hw11, hp6, hp4, hp6u]
    exact family_exponent_budget_poly t
  have hprod_le :
      (N : ℝ) * (4 : ℝ) ^ (dimV s m + dimP s m) * Real.exp ((z : ℝ) / 400) ≤ (3 / 2 : ℝ) ^ q := by
    have h12 : (N : ℝ) * (4 : ℝ) ^ (dimV s m + dimP s m) ≤
        (3 / 2 : ℝ) ^ (10 * h) * (3 / 2 : ℝ) ^ (7 * r + 4) :=
      mul_le_mul hN_le h4nb_le (by positivity) (by positivity)
    have h123 : (N : ℝ) * (4 : ℝ) ^ (dimV s m + dimP s m) * Real.exp ((z : ℝ) / 400) ≤
        (3 / 2 : ℝ) ^ (10 * h) * (3 / 2 : ℝ) ^ (7 * r + 4) * (3 / 2 : ℝ) ^ M :=
      mul_le_mul h12 hexp_le (Real.exp_nonneg _) (by positivity)
    rw [← pow_add, ← pow_add] at h123
    exact le_trans h123 (pow_le_pow_right₀ (by norm_num) hexp_sum_le_q)
  have hdim_sum : dimV s m + dimW s m + dimU s m = z + (dimV s m + dimP s m) := by
    rw [hz_eq]; omega
  have hsq_target :
      (polyL1Norm (univariateEulerPoly s m) : ℝ) ^ 2 ≤
        (Real.exp (-(1 / 800 : ℝ) * (z : ℝ)) * (2 : ℝ) ^ z) ^ 2 := by
    have hrhs_sq :
        (Real.exp (-(1 / 800 : ℝ) * (z : ℝ)) * (2 : ℝ) ^ z) ^ 2 =
          (4 : ℝ) ^ z / Real.exp ((z : ℝ) / 400) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have hexp_arg : ((2 : ℕ) : ℝ) * (-(1 / 800 : ℝ) * (z : ℝ)) = -((z : ℝ) / 400) := by
        push_cast; ring
      have h2z : ((2 : ℝ) ^ z) ^ 2 = (4 : ℝ) ^ z := by
        rw [← pow_mul, mul_comm z 2, pow_mul]; norm_num
      rw [hexp_arg, Real.exp_neg, h2z]
      ring
    rw [hrhs_sq, le_div_iff₀ (Real.exp_pos _)]
    have hstep1 :
        (polyL1Norm (univariateEulerPoly s m) : ℝ) ^ 2 * Real.exp ((z : ℝ) / 400) ≤
          (4 : ℝ) ^ z * ((N : ℝ) * (4 : ℝ) ^ (dimV s m + dimP s m) *
            Real.exp ((z : ℝ) / 400) * (2 / 3 : ℝ) ^ q) := by
      have hm := mul_le_mul_of_nonneg_right hsum_le (Real.exp_nonneg ((z : ℝ) / 400))
      refine le_trans hm ?_
      rw [hdim_sum, pow_add]
      linarith
    refine le_trans hstep1 ?_
    have hcancel : (3 / 2 : ℝ) ^ q * (2 / 3 : ℝ) ^ q = 1 := by
      rw [← mul_pow]; norm_num
    have hm2 : (N : ℝ) * (4 : ℝ) ^ (dimV s m + dimP s m) *
        Real.exp ((z : ℝ) / 400) * (2 / 3 : ℝ) ^ q ≤ 1 := by
      calc (N : ℝ) * (4 : ℝ) ^ (dimV s m + dimP s m) *
            Real.exp ((z : ℝ) / 400) * (2 / 3 : ℝ) ^ q
          ≤ (3 / 2 : ℝ) ^ q * (2 / 3 : ℝ) ^ q :=
              mul_le_mul_of_nonneg_right hprod_le (by positivity)
        _ = 1 := hcancel
    simpa [mul_one] using mul_le_mul_of_nonneg_left hm2 (show (0 : ℝ) ≤ (4 : ℝ) ^ z by positivity)
  by_contra hgt
  have hgt' : Real.exp (-(1 / 800 : ℝ) * (z : ℝ)) * (2 : ℝ) ^ z <
      (polyL1Norm (univariateEulerPoly s m) : ℝ) := lt_of_not_ge hgt
  have hnn : 0 ≤ Real.exp (-(1 / 800 : ℝ) * (z : ℝ)) * (2 : ℝ) ^ z := by positivity
  have hsq_gt :
      (Real.exp (-(1 / 800 : ℝ) * (z : ℝ)) * (2 : ℝ) ^ z) ^ 2 <
        (polyL1Norm (univariateEulerPoly s m) : ℝ) ^ 2 := by
    nlinarith only [hgt', hnn]
  linarith only [hsq_target, hsq_gt]

/-- **Uniform all-multigrading exponential deficit for `(s, m) = (h², 4 h³ - h²)` (`h ≥ 3`)**:
For every `h ≥ 3`, every `r : ℕ`, and every internal Lie `ℤ^r`-multigrading `G` of
`HalperinLie (h ^ 2) (4 * h ^ 3 - h ^ 2)`,
`(laurentL1Norm (eulerPoly G hG.1) : ℝ) ≤ exp (-(1 / 800) * z) * 2 ^ z`. -/
theorem infinite_family_lieMultigrading_exponential_deficit {h r : ℕ} (hh : 3 ≤ h)
    (G : (Fin r → ℤ) → Submodule ℚ (HalperinLie (h ^ 2) (4 * h ^ 3 - h ^ 2)))
    (hG : IsLieMultigrading G) :
    let z := Module.finrank ℚ
      (LieAlgebra.center ℚ (HalperinLie (h ^ 2) (4 * h ^ 3 - h ^ 2)))
    (laurentL1Norm (eulerPoly G hG.1) : ℝ) ≤
      Real.exp (-(1 / 800 : ℝ) * (z : ℝ)) * (2 : ℝ) ^ z := by
  intro z
  have hhyp := family_hypotheses (show 2 ≤ h by omega)
  have hle : (laurentL1Norm (eulerPoly G hG.1) : ℝ) ≤
      (polyL1Norm (univariateEulerPoly (h ^ 2) (4 * h ^ 3 - h ^ 2)) : ℝ) := by
    exact_mod_cast (eulerPoly_norm_of_lieMultigrading hhyp.1 hhyp.2 G hG).2.2
  exact le_trans hle (polyL1Norm_infinite_family_exponential_deficit hh)

end TruthMines.HalperinToralRank
