/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import TruthMines.Core.NumberTheory.Automorphic.BaseChange
public import TruthMines.NonNormalPrimeAutomorphicInduction.AntipodalTraceDominance
public import TruthMines.NonNormalPrimeAutomorphicInduction.BoundaryPhaseComparison

/-!
# Dirichlet Log-Coefficient Extraction, Fejér Dyadic `L²` Bounds, and Cyclic Descent Pinning

This module completes the local-to-global analytic and representation-theoretic links between
`AntipodalTraceDominance.lean`, `MackeyEndomorphism.lean`, `BoundaryPhaseComparison.lean`, and
`TruthMines.Core.NumberTheory.Automorphic.BaseChange` / `RankinSelberg`:

1. **Part I (`BaseChange` & `RankinSelberg` Descent Pinning)**:
   - `rankinSelberg_tensor_conj_powerTrace` and `rankinSelberg_self_powerTrace_eq_normSq`:
     identifies the `j`-th power trace of `(A.tensor A.conj).complexEigenvalues` (`RankinSelberg`)
     with `((‖satakePowerTrace A j‖ ^ 2 : ℝ) : ℂ)`.
   - `satake_eq_of_baseChange_relF_one`: split places (`w.relF i = 1`) have zero descent ambiguity
     (`B.baseChange i w = A.baseChange i w → B = A`).
   - `satakeDet_twist_eq_mul_of_dvd_sub_one` and `existsUnique_heckeBaseChangeKer_centralChar_pin`:
     whenever `ℓ ∣ (p - 1)` (`1 ≤ p`), every `ℓ`-th root character `η` satisfies `η ^ p = η`, so
     twisting a rank-`p` `SatakeParameter` multiplies `satakeDet` by `η` identically and pins down
     a **unique** twist `η ∈ heckeBaseChangeKer e` matching any target central character `ω_A` with
     the same base change on `M'`.
2. **Part II (Rational-Prime Dirichlet Log-Coefficient Positivity & Extraction)**:
   - `rationalPrimeLogCoeff_nonneg`, `rationalPrimeLogCoeff_le_inv_k`, and
     `rationalPrimeLogCoeff_eq_zero_iff`: proves `0 ≤ a_{p, k} ≤ C / k` from local power-trace
     dominance and proves that `(∀ k ≥ 1, a_{p, k} = 0)` is equivalent to
     `∀ v ∈ V_p, ∀ j ≥ 1, ‖satakePowerTrace (B v) j‖ ^ 2 = ‖satakePowerTrace (A v) j‖ ^ 2`.
3. **Part III (Critical-Line Pole Poisson Bound & Fejér-Weighted Dyadic `L²([T, 2T])` Tail Bound)**:
   - `criticalLine_pole_bandLimited_integral_bound`: uniform `|c_0| M π` bound as `σ ↓ 0⁺` for the
     band-limited integral of `Re(-c_0 / (σ + i t)) = -c_0 σ / (σ² + t²)` for **arbitrary** integer
     meromorphic order `c_0 ∈ ℤ` (including `c_0 < 0` critical-line poles).
   - `fejerTriangle_fourier_norm_le` and `dyadic_dirichlet_tail_L2_bound`: proves
     `‖∫_{-1}^1 (1 - |u|) e^{i ω u} du‖ ≤ 5 / (1 + ω²)` for all `ω ∈ ℝ` and deduces the uniform
     mean-square tail inequality `(1 / T) ∫_T^{2T} ‖∑_{m ∈ I} z_m e^{-i λ_m t}‖² dt ≤ 120 ∑ b_j²`
     for all `T ≥ 1`.
4. **Part IV (`C²` Single-Prime Sine Series Chained into `boundary_phase_good_prime_elimination`)**:
   - Constructs `primePhaseSeries a r x = ∑' k, if k = 0 then 0 else -2 * a k * r ^ k * sin(2π k x)`
     for `0 < r < 1` and bounded `|a k| ≤ A`, proves `1`-periodicity, `C²` smoothness, and Fourier
     sine extraction `∫_0^1 Θ(x) sin(2π k x) dx = -a_k r^k`, and chains directly into
     `boundary_phase_good_prime_elimination` to prove `∀ k ≥ 1, a k = 0`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.NonNormalPrimeAutomorphicInduction

open Complex Filter MeasureTheory Topology
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open scoped BigOperators Classical

/-! ## Part I: `BaseChange` & `RankinSelberg` Cyclic Descent Pinning -/

private lemma powerTrace_add_multiset (u v : Multiset ℂ) (j : ℕ) :
    powerTrace (u + v) j = powerTrace u j + powerTrace v j := by
  simp [powerTrace]

private lemma powerTrace_map_mul_star (x : ℂ) (b : Multiset ℂ) (j : ℕ) :
    powerTrace (b.map fun y => x * star y) j = x ^ j * star (powerTrace b j) := by
  induction b using Multiset.induction_on with
  | empty => simp [powerTrace]
  | cons y b ih =>
    simp only [Multiset.map_cons, powerTrace, Multiset.sum_cons, star_add, mul_add,
      mul_pow, star_pow] at ih ⊢
    rw [ih]

/-- The `j`-th power trace of the Rankin–Selberg tensor product `A.tensor B.conj` equals
`satakePowerTrace A j * star (satakePowerTrace B j)`. -/
theorem rankinSelberg_tensor_conj_powerTrace {m n : ℕ}
    (A : SatakeParameter m) (B : SatakeParameter n) (j : ℕ) :
    powerTrace (A.tensor B.conj).complexEigenvalues j =
      satakePowerTrace A j * star (satakePowerTrace B j) := by
  rw [SatakeParameter.complexEigenvalues_tensor_conj]
  unfold satakePowerTrace
  generalize A.complexEigenvalues = a, B.complexEigenvalues = b
  induction a using Multiset.induction_on with
  | empty => simp [eigenProducts, powerTrace]
  | cons x a ih =>
    have hs : eigenProducts (x ::ₘ a) b =
        (b.map fun y => x * star y) + eigenProducts a b := by
      simp only [eigenProducts, Multiset.cons_product, Multiset.map_add,
        Multiset.map_map, Function.comp_def]
    rw [hs, powerTrace_add_multiset, powerTrace_map_mul_star, ih]
    simp only [powerTrace, Multiset.map_cons, Multiset.sum_cons, add_mul]

/-- Self-Rankin–Selberg `j`-th power trace identity:
`powerTrace (A.tensor A.conj).complexEigenvalues j = ↑(‖satakePowerTrace A j‖ ^ 2)`. -/
theorem rankinSelberg_self_powerTrace_eq_normSq {n : ℕ}
    (A : SatakeParameter n) (j : ℕ) :
    powerTrace (A.tensor A.conj).complexEigenvalues j =
      ((‖satakePowerTrace A j‖ ^ 2 : ℝ) : ℂ) := by
  rw [rankinSelberg_tensor_conj_powerTrace, Complex.star_def, Complex.mul_conj',
    Complex.ofReal_pow]

/-- At any split finite place (`w.relF i = 1`), unramified local base change is injective
(in fact the identity), so `B.baseChange i w = A.baseChange i w` forces `B = A`. -/
theorem satake_eq_of_baseChange_relF_one {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (i : K →+* L) {w : FinPlace L} (hw : w.relF i = 1)
    {n : ℕ} {A B : SatakeParameter n}
    (hbc : B.baseChange i w = A.baseChange i w) : B = A := by
  have hid : ∀ C : SatakeParameter n, C.baseChange i w = C := by
    intro C
    apply Subtype.ext
    unfold SatakeParameter.baseChange SatakeParameter.pow SatakeParameter.eigenvalues
    dsimp only
    rw [hw]
    simp [pow_one]
  calc B = B.baseChange i w := (hid B).symm
    _ = A.baseChange i w := hbc
    _ = A := hid A

/-- Determinant of a twisted rank-`n` `SatakeParameter`: `satakeDet (B.twist u) = u ^ n * satakeDet B`. -/
theorem satakeDet_twist {n : ℕ} (u : ℂˣ) (B : SatakeParameter n) :
    satakeDet (B.twist u) = u ^ n * satakeDet B := by
  unfold satakeDet SatakeParameter.twist SatakeParameter.eigenvalues
  dsimp only
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', B.2]

/-- Whenever `1 ≤ p`, `ℓ ∣ (p - 1)`, and `u ^ ℓ = 1`, twisting any rank-`p` `SatakeParameter` by
`u` multiplies `satakeDet B` by `u` itself (`u ^ p = u`). -/
theorem satakeDet_twist_eq_mul_of_dvd_sub_one {p ℓ : ℕ} (hp : 1 ≤ p)
    (hdvd : ℓ ∣ (p - 1)) {u : ℂˣ} (hu : u ^ ℓ = 1) (B : SatakeParameter p) :
    satakeDet (B.twist u) = u * satakeDet B := by
  rw [satakeDet_twist]
  rcases hdvd with ⟨q, hq⟩
  have hp_eq : p = ℓ * q + 1 := by omega
  have hup : u ^ p = u := by
    rw [hp_eq, pow_add, pow_mul, hu, one_pow, pow_one, one_mul]
  rw [hup]

/-- **Unique Central-Character Twist Pinning in `heckeBaseChangeKer`**:
For any finite Galois extension `e : M ≤ M'` and rank `p ≥ 1` such that
`Nat.card (Abelianization Gal(M'/M)) ∣ (p - 1)`, every `η : heckeBaseChangeKer e` satisfies
`η.1 ^ p = η.1`. Consequently, for any two finite-order Hecke characters `ω₀, ωA : CFT.Hecke M`
whose base changes to `M'` agree (`ω₀.baseChange (inc e) = ωA.baseChange (inc e)`), there exists a
**unique** `η : heckeBaseChangeKer e` such that `ω₀ * η.1 ^ p = ωA`. -/
theorem existsUnique_heckeBaseChangeKer_centralChar_pin
    {M M' : IntermediateField ℚ ℂ} [NumberField M] [NumberField M']
    (e : M ≤ M') [let _ := incAlg e; IsGalois M M']
    {p : ℕ} (hp : 1 ≤ p)
    (hdvd : (let _ := incAlg e; Nat.card (Abelianization Gal(M'/M)) ∣ (p - 1)))
    (ω₀ ωA : CFT.Hecke M)
    (hbc : ω₀.baseChange (inc e) = ωA.baseChange (inc e)) :
    ∃! η : heckeBaseChangeKer e, ω₀ * η.1 ^ p = ωA := by
  let _ := incAlg e
  have hpow_p : ∀ η : heckeBaseChangeKer e, η.1 ^ p = η.1 := by
    intro η
    let _ : Fintype (heckeBaseChangeKer e) := fintypeHeckeBaseChangeKer e
    have hcard : Fintype.card (heckeBaseChangeKer e) = Nat.card (Abelianization Gal(M'/M)) := by
      rw [← Nat.card_eq_fintype_card, card_heckeBaseChangeKer e]
    have hord : η ^ Fintype.card (heckeBaseChangeKer e) = 1 := pow_card_eq_one
    have hord1 : η.1 ^ Nat.card (Abelianization Gal(M'/M)) = 1 := by
      rw [← hcard]
      exact congrArg Subtype.val hord
    rcases hdvd with ⟨q, hq⟩
    have hp_eq : p = Nat.card (Abelianization Gal(M'/M)) * q + 1 := by omega
    rw [hp_eq, pow_add, pow_mul, hord1, one_pow, pow_one, one_mul]
  have hmem : ωA * ω₀⁻¹ ∈ heckeBaseChangeKer e := by
    rw [mem_heckeBaseChangeKer]
    change (CFT.Hecke.baseChangeHom (inc e)) (ωA * ω₀⁻¹) = 1
    rw [map_mul, map_inv]
    change ωA.baseChange (inc e) * (ω₀.baseChange (inc e))⁻¹ = 1
    rw [hbc, mul_inv_cancel]
  refine ⟨⟨ωA * ω₀⁻¹, hmem⟩, ?_, ?_⟩
  · dsimp only
    rw [hpow_p ⟨ωA * ω₀⁻¹, hmem⟩]
    dsimp only
    rw [mul_comm ωA ω₀⁻¹, mul_inv_cancel_left]
  · intro η hη
    rw [hpow_p η] at hη
    apply Subtype.ext
    dsimp only
    calc η.1 = ω₀⁻¹ * (ω₀ * η.1) := by group
      _ = ω₀⁻¹ * ωA := by rw [hη]
      _ = ωA * ω₀⁻¹ := mul_comm _ _

/-! ## Part II: Rational-Prime Dirichlet Log-Coefficient Positivity & Extraction -/

/-- Rational-prime Dirichlet log-coefficient of the partial Rankin–Selberg quotient
`U^S(s) = L^S(s, Π × Π̃) / L^S(s, A ⊗ A^∨)` above a rational prime `p ∉ S_ℚ`:
`a_{p, k} = (1 / k) ∑_{v ∈ V_p, f(v) ∣ k} f(v) (‖tr(B_v^{k / f(v)})‖² - ‖tr(A_v^{k / f(v)})‖²)`. -/
def rationalPrimeLogCoeff {ν : Type*} (V : Finset ν) (f : ν → ℕ)
    {N : ℕ} (A B : ν → SatakeParameter N) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else (1 / (k : ℝ)) *
    ∑ v ∈ V with f v ∣ k,
      (f v : ℝ) * (‖satakePowerTrace (B v) (k / f v)‖ ^ 2 -
        ‖satakePowerTrace (A v) (k / f v)‖ ^ 2)

/-- Under local power-trace dominance `‖tr(A_v^j)‖² ≤ ‖tr(B_v^j)‖²` (`∀ j ≥ 1`), every
rational-prime Dirichlet log-coefficient `rationalPrimeLogCoeff V f A B k` is nonnegative. -/
theorem rationalPrimeLogCoeff_nonneg {ν : Type*} (V : Finset ν) (f : ν → ℕ)
    (hf : ∀ v ∈ V, 1 ≤ f v) {N : ℕ} (A B : ν → SatakeParameter N)
    (hdom : ∀ v ∈ V, ∀ j : ℕ, 1 ≤ j →
      ‖satakePowerTrace (A v) j‖ ^ 2 ≤ ‖satakePowerTrace (B v) j‖ ^ 2)
    (k : ℕ) : 0 ≤ rationalPrimeLogCoeff V f A B k := by
  unfold rationalPrimeLogCoeff
  split_ifs with hk0
  · exact le_rfl
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun v hv => ?_)
    have hvV : v ∈ V := (Finset.mem_filter.mp hv).1
    have hdvd : f v ∣ k := (Finset.mem_filter.mp hv).2
    have hfv_pos : 0 < f v := Nat.lt_of_lt_of_le Nat.zero_lt_one (hf v hvV)
    have hj_pos : 1 ≤ k / f v := by
      rcases hdvd with ⟨j, rfl⟩
      rw [Nat.mul_div_cancel_left j hfv_pos]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact absurd (mul_zero (f v)) hk0
      · exact hj
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hdom v hvV (k / f v) hj_pos))

private lemma norm_satakePowerTrace_le_rank {N : ℕ} (B : SatakeParameter N)
    (hunit : ∀ α ∈ B.eigenvalues, ‖(α : ℂ)‖ ≤ 1) (j : ℕ) :
    ‖satakePowerTrace B j‖ ≤ (N : ℝ) := by
  unfold satakePowerTrace powerTrace SatakeParameter.complexEigenvalues
  have haux : ∀ (M : Multiset ℂˣ), (∀ α ∈ M, ‖(α : ℂ)‖ ≤ 1) →
      ‖((M.map Units.val).map fun z : ℂ => z ^ j).sum‖ ≤ (M.card : ℝ) := by
    intro M
    induction M using Multiset.induction_on with
    | empty => intro _; simp
    | cons α M ih =>
      intro hM
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      have hα : ‖(α : ℂ) ^ j‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hM α (Multiset.mem_cons_self α M))
      have hrest : ‖((M.map Units.val).map fun z : ℂ => z ^ j).sum‖ ≤ (M.card : ℝ) :=
        ih fun β hβ => hM β (Multiset.mem_cons_of_mem hβ)
      calc ‖(α : ℂ) ^ j + ((M.map Units.val).map fun z : ℂ => z ^ j).sum‖
          ≤ ‖(α : ℂ) ^ j‖ + ‖((M.map Units.val).map fun z : ℂ => z ^ j).sum‖ := norm_add_le _ _
        _ ≤ 1 + (M.card : ℝ) := add_le_add hα hrest
        _ = (M.card : ℝ) + 1 := add_comm _ _
  have hres := haux B.eigenvalues hunit
  unfold SatakeParameter.eigenvalues at hres ⊢
  rwa [B.2] at hres

/-- `O(1 / k)` growth bound on `rationalPrimeLogCoeff`: when every Satake eigenvalue of `B v` has
modulus `≤ 1` (which follows automatically from `B_v^ℓ = A_v^ℓ` with unitary `A_v`),
`rationalPrimeLogCoeff V f A B k ≤ ((∑ v ∈ V, f v) * N ^ 2 : ℝ) / k` for all `k ≥ 1`. -/
theorem rationalPrimeLogCoeff_le_inv_k {ν : Type*} (V : Finset ν) (f : ν → ℕ)
    {N : ℕ} (A B : ν → SatakeParameter N)
    (hunit : ∀ v ∈ V, ∀ α ∈ (B v).eigenvalues, ‖(α : ℂ)‖ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    rationalPrimeLogCoeff V f A B k ≤
      (((∑ v ∈ V, f v) * N ^ 2 : ℕ) : ℝ) / (k : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  unfold rationalPrimeLogCoeff
  simp only [hk0, ↓reduceIte]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  rw [one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hk_pos.le
  calc ∑ v ∈ V with f v ∣ k,
          (f v : ℝ) * (‖satakePowerTrace (B v) (k / f v)‖ ^ 2 -
            ‖satakePowerTrace (A v) (k / f v)‖ ^ 2)
      ≤ ∑ v ∈ V with f v ∣ k, (f v : ℝ) * (N : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hvV : v ∈ V := (Finset.mem_filter.mp hv).1
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hB : ‖satakePowerTrace (B v) (k / f v)‖ ^ 2 ≤ (N : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_satakePowerTrace_le_rank (B v) (hunit v hvV) _) 2
        have hA : 0 ≤ ‖satakePowerTrace (A v) (k / f v)‖ ^ 2 := sq_nonneg _
        linarith
    _ ≤ ∑ v ∈ V, (f v : ℝ) * (N : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ V)
          (fun _ _ _ => by positivity)
    _ = (((∑ v ∈ V, f v) * N ^ 2 : ℕ) : ℝ) := by
        rw [← Finset.sum_mul]
        push_cast
        rfl

/-- **Rational-Prime Log-Coefficient Vanishing Equivalence**:
Under local power-trace dominance `‖tr(A_v^j)‖² ≤ ‖tr(B_v^j)‖²`, vanishing of
`rationalPrimeLogCoeff V f A B k` for all `k ≥ 1` is equivalent to exact power-trace norm equality
`‖satakePowerTrace (B v) j‖ ^ 2 = ‖satakePowerTrace (A v) j‖ ^ 2` for **every** `v ∈ V` and
**every** `j ≥ 1`. -/
theorem rationalPrimeLogCoeff_eq_zero_iff {ν : Type*} (V : Finset ν) (f : ν → ℕ)
    (hf : ∀ v ∈ V, 1 ≤ f v) {N : ℕ} (A B : ν → SatakeParameter N)
    (hdom : ∀ v ∈ V, ∀ j : ℕ, 1 ≤ j →
      ‖satakePowerTrace (A v) j‖ ^ 2 ≤ ‖satakePowerTrace (B v) j‖ ^ 2) :
    (∀ k : ℕ, 1 ≤ k → rationalPrimeLogCoeff V f A B k = 0) ↔
      (∀ v ∈ V, ∀ j : ℕ, 1 ≤ j →
        ‖satakePowerTrace (B v) j‖ ^ 2 = ‖satakePowerTrace (A v) j‖ ^ 2) := by
  constructor
  · intro hall v₀ hv₀ j hj
    have hfv₀ : 1 ≤ f v₀ := hf v₀ hv₀
    let k := f v₀ * j
    have hk1 : 1 ≤ k := Nat.mul_le_mul hfv₀ hj
    have hk0 : k ≠ 0 := by omega
    have hzero := hall k hk1
    unfold rationalPrimeLogCoeff at hzero
    simp only [hk0, ↓reduceIte] at hzero
    have hinv_ne : (1 / (k : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hk0)
    have hsum_zero :
        ∑ v ∈ V with f v ∣ k,
          (f v : ℝ) * (‖satakePowerTrace (B v) (k / f v)‖ ^ 2 -
            ‖satakePowerTrace (A v) (k / f v)‖ ^ 2) = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hinv_ne
    have hterm_nonneg : ∀ v ∈ V.filter (fun v => f v ∣ k),
        0 ≤ (f v : ℝ) * (‖satakePowerTrace (B v) (k / f v)‖ ^ 2 -
          ‖satakePowerTrace (A v) (k / f v)‖ ^ 2) := by
      intro v hv
      have hvV : v ∈ V := (Finset.mem_filter.mp hv).1
      have hdvd : f v ∣ k := (Finset.mem_filter.mp hv).2
      have hfv_pos : 0 < f v := Nat.lt_of_lt_of_le Nat.zero_lt_one (hf v hvV)
      have hj_v : 1 ≤ k / f v := by
        rcases hdvd with ⟨q, hq⟩
        rw [hq, Nat.mul_div_cancel_left q hfv_pos]
        rcases Nat.eq_zero_or_pos q with rfl | hq_pos
        · rw [mul_zero] at hq; exact absurd hq hk0
        · exact hq_pos
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hdom v hvV (k / f v) hj_v))
    have hv₀_mem : v₀ ∈ V.filter (fun v => f v ∣ k) :=
      Finset.mem_filter.mpr ⟨hv₀, dvd_mul_right (f v₀) j⟩
    have hv₀_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero v₀ hv₀_mem
    have hfv₀_ne : (f v₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_zero :
        ‖satakePowerTrace (B v₀) (k / f v₀)‖ ^ 2 -
          ‖satakePowerTrace (A v₀) (k / f v₀)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hv₀_zero).resolve_left hfv₀_ne
    have hdiv : k / f v₀ = j := Nat.mul_div_cancel_left j (by omega)
    rw [hdiv] at hsub_zero
    linarith
  · intro heq k hk
    have hk0 : k ≠ 0 := by omega
    unfold rationalPrimeLogCoeff
    simp only [hk0, ↓reduceIte]
    suffices hsum :
        ∑ v ∈ V with f v ∣ k,
          (f v : ℝ) * (‖satakePowerTrace (B v) (k / f v)‖ ^ 2 -
            ‖satakePowerTrace (A v) (k / f v)‖ ^ 2) = 0 by
      rw [hsum, mul_zero]
    refine Finset.sum_eq_zero fun v hv => ?_
    have hvV : v ∈ V := (Finset.mem_filter.mp hv).1
    have hdvd : f v ∣ k := (Finset.mem_filter.mp hv).2
    have hfv_pos : 0 < f v := Nat.lt_of_lt_of_le Nat.zero_lt_one (hf v hvV)
    have hj_pos : 1 ≤ k / f v := by
      rcases hdvd with ⟨j, hkj⟩
      rw [hkj, Nat.mul_div_cancel_left j hfv_pos]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [mul_zero] at hkj; exact absurd hkj hk0
      · exact hj
    rw [heq v hvV (k / f v) hj_pos, sub_self, mul_zero]

/-! ## Part III: Critical-Line Pole Poisson Bound & Fejér Dyadic `L²([T, 2T])` Tail Bound -/

/-- Real part of the logarithmic-derivative singular term `-c₀ / (σ + i t)` at a critical-line
zero or pole of arbitrary integer order `c₀ ∈ ℤ`. -/
theorem re_neg_int_div_add_mul_I (c₀ : ℤ) (σ t : ℝ) :
    (-(c₀ : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I)).re =
      -(c₀ : ℝ) * σ / (σ ^ 2 + t ^ 2) := by
  rw [Complex.div_re]
  simp only [Complex.neg_re, Complex.intCast_re, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
    add_zero, Complex.neg_im, Complex.intCast_im, neg_zero, zero_mul, zero_div,
    Complex.normSq_apply, Complex.add_im, Complex.mul_im, zero_add]
  ring

/-- **Uniform Critical-Line Pole Poisson Integral Bound (`σ ↓ 0⁺`)**:
For **every** integer meromorphic order `c₀ ∈ ℤ` at `s = 1/2` (including `c₀ < 0`, i.e., a
critical-line pole of `U^S(s)` arising from a zero of `L(s, A ⊗ A^∨)`), every `δ ≥ 0`, every
continuous weight `W : ℝ → ℝ` bounded by `|W t| ≤ M` (`M ≥ 0`) on `[-δ, δ]`, and **every** `σ > 0`,
`|∫_{-δ}^δ (-(c₀ : ℝ) * σ / (σ² + t²)) * W(t) dt| ≤ |(c₀ : ℝ)| * M * π`. -/
theorem criticalLine_pole_bandLimited_integral_bound
    (c₀ : ℤ) {σ δ M : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (W : ℝ → ℝ) (_hW_cont : ContinuousOn W (Set.Icc (-δ) δ))
    (hW_bound : ∀ t ∈ Set.Icc (-δ) δ, |W t| ≤ M) :
    |∫ t in (-δ)..δ, (-(c₀ : ℝ) * σ / (σ ^ 2 + t ^ 2)) * W t| ≤
      |(c₀ : ℝ)| * M * Real.pi := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ => Real.arctan (x / σ)) (σ / (σ ^ 2 + t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x / σ) (1 / σ) t := by
      simpa using (hasDerivAt_id t).div_const σ
    have h2 := (Real.hasDerivAt_arctan (t / σ)).comp t h1
    change HasDerivAt (fun x : ℝ => Real.arctan (x / σ))
      ((1 / (1 + (t / σ) ^ 2)) * (1 / σ)) t at h2
    refine h2.congr_deriv ?_
    have hσ0 : σ ≠ 0 := hσ.ne'
    have hden : σ ^ 2 + t ^ 2 ≠ 0 := by positivity
    field_simp
  have hcont_p : Continuous (fun t : ℝ => σ / (σ ^ 2 + t ^ 2)) :=
    continuous_const.div (by continuity) (fun t => by positivity)
  have hint_p : ∫ t in (-δ)..δ, σ / (σ ^ 2 + t ^ 2) =
      Real.arctan (δ / σ) - Real.arctan ((-δ) / σ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont_p.intervalIntegrable _ _)
  have hp_le : ∫ t in (-δ)..δ, σ / (σ ^ 2 + t ^ 2) ≤ Real.pi := by
    rw [hint_p]
    have hup := Real.arctan_lt_pi_div_two (δ / σ)
    have hlo := Real.neg_pi_div_two_lt_arctan ((-δ) / σ)
    linarith
  have hdom_int : IntervalIntegrable
      (fun t : ℝ => |(c₀ : ℝ)| * M * (σ / (σ ^ 2 + t ^ 2))) volume (-δ) δ :=
    (continuous_const.mul hcont_p).intervalIntegrable _ _
  have hab : -δ ≤ δ := by linarith
  have hpw : ∀ t ∈ Set.Ioc (-δ) δ,
      ‖(-(c₀ : ℝ) * σ / (σ ^ 2 + t ^ 2)) * W t‖ ≤
        |(c₀ : ℝ)| * M * (σ / (σ ^ 2 + t ^ 2)) := by
    intro t ht
    have ht_cc : t ∈ Set.Icc (-δ) δ := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_neg,
      abs_of_pos hσ, abs_of_pos (by positivity : 0 < σ ^ 2 + t ^ 2)]
    have hWt : |W t| ≤ M := hW_bound t ht_cc
    have hpos_k : 0 ≤ σ / (σ ^ 2 + t ^ 2) := by positivity
    calc |(c₀ : ℝ)| * σ / (σ ^ 2 + t ^ 2) * |W t|
        = |(c₀ : ℝ)| * |W t| * (σ / (σ ^ 2 + t ^ 2)) := by ring
      _ ≤ |(c₀ : ℝ)| * M * (σ / (σ ^ 2 + t ^ 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hWt (abs_nonneg _)) hpos_k
  have hstep := intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall hpw) hdom_int
  rw [Real.norm_eq_abs] at hstep
  rw [intervalIntegral.integral_const_mul] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_left hp_le (mul_nonneg (abs_nonneg _) hM))

/-- **Elementary Fejér Triangle Fourier Bound (`[-1, 1]`)**:
For **every** real frequency `ω ∈ ℝ` (with zero division-by-zero singularity at `ω = 0`),
`‖∫ u in (-1 : ℝ)..1, ((1 - |u| : ℝ) : ℂ) * exp(i ω u)‖ ≤ 10 / (1 + ω²)`. -/
theorem fejerTriangle_fourier_norm_le (ω : ℝ) :
    ‖∫ u in (-1 : ℝ)..1,
      ((1 - |u| : ℝ) : ℂ) * Complex.exp (↑(ω * u) * Complex.I)‖ ≤
      10 / (1 + ω ^ 2) := by
  by_cases hω4 : ω ^ 2 ≤ 4
  · have h1 : ‖∫ u in (-1 : ℝ)..1,
        ((1 - |u| : ℝ) : ℂ) * Complex.exp (↑(ω * u) * Complex.I)‖ ≤ 1 * |1 - (-1 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      have habs : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
      have hnonneg : 0 ≤ 1 - |u| := by linarith
      have hle1 : 1 - |u| ≤ 1 := by linarith [abs_nonneg u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnonneg,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hle1
    have h2 : (1 : ℝ) * |1 - (-1 : ℝ)| = 2 := by norm_num
    rw [h2] at h1
    have h3 : (2 : ℝ) ≤ 10 / (1 + ω ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact h1.trans h3
  · have hω4' : 4 < ω ^ 2 := lt_of_not_ge hω4
    have hω_ne : ω ≠ 0 := by
      intro h0
      rw [h0] at hω4'
      norm_num at hω4'
    let z : ℂ := (ω : ℂ) * Complex.I
    have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω_ne) Complex.I_ne_zero
    have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
    let f : ℝ → ℂ := fun u => ((1 - |u| : ℝ) : ℂ) * Complex.exp (↑(ω * u) * Complex.I)
    have hf_cont : Continuous f := by
      refine Continuous.mul ?_ ?_
      · exact Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)
      · exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const)
    have hsplit : (∫ u in (-1 : ℝ)..1, f u) =
        (∫ u in (-1 : ℝ)..0, f u) + (∫ u in (0 : ℝ)..1, f u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (-1) 0) (hf_cont.intervalIntegrable 0 1)).symm
    have hexp_eq : ∀ u : ℝ, Complex.exp (↑(ω * u) * Complex.I) = Complex.exp ((u : ℂ) * z) := by
      intro u
      congr 1
      dsimp [z]
      push_cast
      ring
    have hneg_congr : (∫ u in (-1 : ℝ)..0, f u) =
        ∫ u in (-1 : ℝ)..0, ((1 + u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hu
      dsimp [f]
      rw [abs_of_nonpos hu.2, sub_neg_eq_add, hexp_eq u]
    have hpos_congr : (∫ u in (0 : ℝ)..1, f u) =
        ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      dsimp [f]
      rw [abs_of_nonneg hu.1, hexp_eq u]
    let Gneg : ℝ → ℂ := fun u =>
      ((1 + u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z) / z -
        Complex.exp ((u : ℂ) * z) / (z ^ 2)
    let Gpos : ℝ → ℂ := fun u =>
      ((1 - u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z) / z +
        Complex.exp ((u : ℂ) * z) / (z ^ 2)
    have hderiv_exp : ∀ u : ℝ,
        HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * z))
          (Complex.exp ((u : ℂ) * z) * z) u := by
      intro u
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * z) ((1 : ℂ) * z) u :=
        Complex.ofRealCLM.hasDerivAt.mul_const z
      rw [one_mul] at hlin
      exact hlin.cexp
    have hderiv_neg : ∀ u : ℝ,
        HasDerivAt Gneg (((1 + u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z)) u := by
      intro u
      have hp : HasDerivAt (fun x : ℝ => ((1 + x : ℝ) : ℂ)) (1 : ℂ) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u) |>.ofReal_comp
      have hmul := (hp.mul (hderiv_exp u)).div_const z
      have hsub := hmul.sub ((hderiv_exp u).div_const (z ^ 2))
      convert hsub using 1
      field_simp [hz_ne, hz2_ne]
      ring
    have hderiv_pos : ∀ u : ℝ,
        HasDerivAt Gpos (((1 - u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z)) u := by
      intro u
      have hp : HasDerivAt (fun x : ℝ => ((1 - x : ℝ) : ℂ)) (-1 : ℂ) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u) |>.ofReal_comp
      have hmul := (hp.mul (hderiv_exp u)).div_const z
      have hadd := hmul.add ((hderiv_exp u).div_const (z ^ 2))
      convert hadd using 1
      field_simp [hz_ne, hz2_ne]
      ring
    have hint_neg : (∫ u in (-1 : ℝ)..0, ((1 + u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z)) =
        Gneg 0 - Gneg (-1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv_neg u)
        (( Continuous.mul (Complex.continuous_ofReal.comp (continuous_const.add continuous_id))
            (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
          ).intervalIntegrable _ _)
    have hint_pos : (∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z)) =
        Gpos 1 - Gpos 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv_pos u)
        (( Continuous.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))
            (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
          ).intervalIntegrable _ _)
    have hval : (Gneg 0 - Gneg (-1)) + (Gpos 1 - Gpos 0) =
        (Complex.exp z + Complex.exp (-z) - 2) / (z ^ 2) := by
      dsimp [Gneg, Gpos]
      push_cast
      simp only [zero_mul, Complex.exp_zero, one_mul, neg_one_mul, add_neg_cancel, sub_self]
      field_simp [hz_ne, hz2_ne]
      ring
    rw [hsplit, hneg_congr, hpos_congr, hint_neg, hint_pos, hval, norm_div]
    have hnorm_z2 : ‖z ^ 2‖ = ω ^ 2 := by
      rw [norm_pow, show z = (ω : ℂ) * Complex.I from rfl, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, sq_abs]
    have hnum_le : ‖Complex.exp z + Complex.exp (-z) - 2‖ ≤ 4 := by
      have he1 : ‖Complex.exp z‖ = 1 := by
        dsimp [z]; exact Complex.norm_exp_ofReal_mul_I ω
      have he2 : ‖Complex.exp (-z)‖ = 1 := by
        have hnz : -z = ((-ω : ℝ) : ℂ) * Complex.I := by dsimp [z]; push_cast; ring
        rw [hnz]; exact Complex.norm_exp_ofReal_mul_I (-ω)
      calc ‖Complex.exp z + Complex.exp (-z) - 2‖
          ≤ ‖Complex.exp z + Complex.exp (-z)‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖Complex.exp z‖ + ‖Complex.exp (-z)‖ + ‖(2 : ℂ)‖ := by
            linarith [norm_add_le (Complex.exp z) (Complex.exp (-z))]
        _ = 1 + 1 + 2 := by rw [he1, he2]; norm_num
        _ = 4 := by norm_num
    rw [hnorm_z2]
    calc ‖Complex.exp z + Complex.exp (-z) - 2‖ / ω ^ 2
        ≤ 4 / ω ^ 2 := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ 10 / (1 + ω ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [hω4']

private lemma nat_sum_inv_one_add_sq_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (n : ℝ) ^ 2) ≤ 3 / 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; norm_num
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with hN1 | hN2
    · subst hN1; simp; norm_num
    · have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
      rw [hsplit, Finset.sum_insert h1_not_mem]
      have hfirst : (1 : ℝ) / (1 + ((1 : ℕ) : ℝ) ^ 2) = 1 / 2 := by norm_num
      rw [hfirst]
      have htele : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (1 + (n : ℝ) ^ 2) ≤ 1 := by
        have hbij : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (1 + (n : ℝ) ^ 2) =
            ∑ m ∈ Finset.range (N - 1), (1 : ℝ) / (1 + ((m + 2 : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_bij (fun n _ => n - 2) ?_ ?_ ?_ ?_
          · intro n hn
            rw [Finset.mem_Icc] at hn
            rw [Finset.mem_range]
            omega
          · intro a ha b hb hab
            rw [Finset.mem_Icc] at ha hb
            omega
          · intro m hm
            rw [Finset.mem_range] at hm
            exact ⟨m + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n hn
            rw [Finset.mem_Icc] at hn
            have hn2 : n - 2 + 2 = n := by omega
            rw [hn2]
        rw [hbij]
        calc ∑ m ∈ Finset.range (N - 1), (1 : ℝ) / (1 + ((m + 2 : ℕ) : ℝ) ^ 2)
            ≤ ∑ m ∈ Finset.range (N - 1),
                ((1 : ℝ) / ((m : ℝ) + 1) - (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun m _ => ?_
              have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
              have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
              have hdiff : (1 : ℝ) / ((m : ℝ) + 1) - (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) =
                  1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
                push_cast
                field_simp
                ring
              rw [hdiff]
              push_cast
              refine one_div_le_one_div_of_le (mul_pos hm1 hm2) ?_
              nlinarith
          _ = 1 / (((0 : ℕ) : ℝ) + 1) - 1 / (((N - 1 : ℕ) : ℝ) + 1) :=
              (Finset.sum_range_sub' (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) (N - 1))
          _ ≤ 1 := by
              have hpos : 0 ≤ (1 : ℝ) / (((N - 1 : ℕ) : ℝ) + 1) := by positivity
              norm_num at *
              linarith
      linarith

private lemma finset_int_sum_inv_one_add_sq_le_four (K : Finset ℤ) :
    ∑ k ∈ K, (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤ 4 := by
  let N : ℕ := K.sup Int.natAbs
  have hsub : K ⊆ insert (0 : ℤ)
      ((Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ)) ∪
        (Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ))) := by
    intro k hk
    have hle : k.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hk
    rcases Int.natAbs_eq k with hpos | hneg
    · by_cases hk0 : k = 0
      · exact Finset.mem_insert.mpr (Or.inl hk0)
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl ?_)))
        refine Finset.mem_image.mpr ⟨k.natAbs, Finset.mem_Icc.mpr ⟨?_, hle⟩, hpos.symm⟩
        exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
    · by_cases hk0 : k = 0
      · exact Finset.mem_insert.mpr (Or.inl hk0)
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))
        refine Finset.mem_image.mpr ⟨k.natAbs, Finset.mem_Icc.mpr ⟨?_, hle⟩, hneg.symm⟩
        exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hk0)
  calc ∑ k ∈ K, (1 : ℝ) / (1 + (k : ℝ) ^ 2)
      ≤ ∑ k ∈ insert (0 : ℤ)
          ((Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ)) ∪
            (Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ))),
          (1 : ℝ) / (1 + (k : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (1 : ℝ) / (1 + ((0 : ℤ) : ℝ) ^ 2) +
          (∑ k ∈ (Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ)),
              (1 : ℝ) / (1 + (k : ℝ) ^ 2) +
            ∑ k ∈ (Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ)),
              (1 : ℝ) / (1 + (k : ℝ) ^ 2)) := by
        let S_pos := (Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ))
        let S_neg := (Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ))
        have h1 : ∑ k ∈ insert (0 : ℤ) (S_pos ∪ S_neg), (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤
            (1 : ℝ) / (1 + ((0 : ℤ) : ℝ) ^ 2) +
              ∑ k ∈ S_pos ∪ S_neg, (1 : ℝ) / (1 + (k : ℝ) ^ 2) := by
          by_cases h0 : (0 : ℤ) ∈ S_pos ∪ S_neg
          · rw [Finset.insert_eq_of_mem h0]
            have hnn : 0 ≤ (1 : ℝ) / (1 + ((0 : ℤ) : ℝ) ^ 2) := by positivity
            linarith
          · rw [Finset.sum_insert h0]
        have h2 : ∑ k ∈ S_pos ∪ S_neg, (1 : ℝ) / (1 + (k : ℝ) ^ 2) ≤
            (∑ k ∈ S_pos, (1 : ℝ) / (1 + (k : ℝ) ^ 2)) +
              ∑ k ∈ S_neg, (1 : ℝ) / (1 + (k : ℝ) ^ 2) := by
          have hu := Finset.sum_union_inter (s₁ := S_pos) (s₂ := S_neg)
            (f := fun k : ℤ => (1 : ℝ) / (1 + (k : ℝ) ^ 2))
          have hint : 0 ≤ ∑ k ∈ S_pos ∩ S_neg, (1 : ℝ) / (1 + (k : ℝ) ^ 2) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
        linarith
    _ = 1 + (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (n : ℝ) ^ 2) +
          ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
        have himg_pos :
            ∑ k ∈ (Finset.Icc 1 N).image (fun n : ℕ => (n : ℤ)),
                (1 : ℝ) / (1 + (k : ℝ) ^ 2) =
              ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (n : ℝ) ^ 2) := by
          refine Finset.sum_bij (fun k _ => k.natAbs) ?_ ?_ ?_ ?_
          · intro k hk
            rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
            simpa using hn
          · intro a ha b hb hab
            rcases Finset.mem_image.mp ha with ⟨na, _, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨nb, _, rfl⟩
            simpa using congrArg (fun m : ℕ => (m : ℤ)) hab
          · intro n hn
            exact ⟨(n : ℤ), Finset.mem_image_of_mem _ hn, Int.natAbs_natCast n⟩
          · intro k hk
            rcases Finset.mem_image.mp hk with ⟨n, _, rfl⟩
            simp
        have himg_neg :
            ∑ k ∈ (Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ)),
                (1 : ℝ) / (1 + (k : ℝ) ^ 2) =
              ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (1 + (n : ℝ) ^ 2) := by
          refine Finset.sum_bij (fun k _ => k.natAbs) ?_ ?_ ?_ ?_
          · intro k hk
            rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
            simpa using hn
          · intro a ha b hb hab
            rcases Finset.mem_image.mp ha with ⟨na, _, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨nb, _, rfl⟩
            simp only [Int.natAbs_neg, Int.natAbs_natCast] at hab
            rw [hab]
          · intro n hn
            exact ⟨-(n : ℤ), Finset.mem_image_of_mem _ hn, by simp⟩
          · intro k hk
            rcases Finset.mem_image.mp hk with ⟨n, _, rfl⟩
            simp
        rw [himg_pos, himg_neg]
        norm_num
    _ ≤ 1 + (3 / 2 + 3 / 2) := by
        have hb := nat_sum_inv_one_add_sq_le N
        linarith
    _ = 4 := by norm_num

/-- Unit-bin `ℓ¹` coefficient norm `b_j = ∑_{m ∈ I, ⌊λ_m⌋ = j} ‖z_m‖` for a Dirichlet sum. -/
def dirichletBinNorm {α : Type*} (I : Finset α) (z : α → ℂ) (lam : α → ℝ) (j : ℤ) : ℝ :=
  ∑ m ∈ I with Int.floor (lam m) = j, ‖z m‖

private lemma floor_diff_one_add_sq_le (x y : ℝ) :
    1 + (((Int.floor y - Int.floor x : ℤ) : ℝ)) ^ 2 ≤ 3 * (1 + (y - x) ^ 2) := by
  have hx1 : ((Int.floor x : ℤ) : ℝ) ≤ x := Int.floor_le x
  have hx2 : x < ((Int.floor x : ℤ) : ℝ) + 1 := Int.lt_floor_add_one x
  have hy1 : ((Int.floor y : ℤ) : ℝ) ≤ y := Int.floor_le y
  have hy2 : y < ((Int.floor y : ℤ) : ℝ) + 1 := Int.lt_floor_add_one y
  push_cast
  have hd1 : ((Int.floor y : ℝ) - (Int.floor x : ℝ)) - (y - x) ≤ 1 := by linarith
  have hd2 : -1 ≤ ((Int.floor y : ℝ) - (Int.floor x : ℝ)) - (y - x) := by linarith
  nlinarith [sq_nonneg (((Int.floor y : ℝ) - (Int.floor x : ℝ)) - 2 * (y - x))]

/-- **Uniform Dyadic Mean-Square `L²([T, 2T])` Tail Bound via Fejér Triangle Kernel**:
For every finite index set `I`, complex coefficients `z : α → ℂ`, real frequencies `lam : α → ℝ`,
finite bin cover `J : Finset ℤ` (`∀ m ∈ I, ⌊lam m⌋ ∈ J`), and every `T ≥ 1`,
`(1 / T) * ∫ t in T..(2 * T), ‖∑ m ∈ I, z m * exp(-i lam m * t)‖² ≤ 240 * ∑ j ∈ J, b_j²`.
In particular, replacing `z m` by `c m * exp(-lam m * σ)` (`σ ≥ 0`, `lam m ≥ 0`) bounds every
vertical line `Re(s) = 1/2 + σ` uniformly in `σ ≥ 0` and `T ≥ 1`. -/
theorem dyadic_dirichlet_tail_L2_bound {α : Type*} (I : Finset α)
    (z : α → ℂ) (lam : α → ℝ) (J : Finset ℤ)
    (hJ : ∀ m ∈ I, Int.floor (lam m) ∈ J) {T : ℝ} (hT : 1 ≤ T) :
    (1 / T) * (∫ t in T..(2 * T),
      ‖∑ m ∈ I, z m * Complex.exp (↑(-lam m * t) * Complex.I)‖ ^ 2) ≤
      240 * ∑ j ∈ J, (dirichletBinNorm I z lam j) ^ 2 := by
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  let S : ℝ → ℂ := fun t => ∑ m ∈ I, z m * Complex.exp (↑(-lam m * t) * Complex.I)
  have hS_cont : Continuous S := by
    refine continuous_finsetSum I fun m _ => continuous_const.mul ?_
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  let W : ℝ → ℝ := fun t => (1 - |(t - 3 * T / 2) / T|) * ‖S t‖ ^ 2
  have hW_cont : Continuous W :=
    (continuous_const.sub (continuous_abs.comp
      ((continuous_id.sub continuous_const).div_const T))).mul ((hS_cont.norm).pow 2)
  have hstep1 : (∫ t in T..(2 * T), ‖S t‖ ^ 2) ≤
      2 * ∫ t in T..(2 * T), W t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      (((hS_cont.norm).pow 2).intervalIntegrable _ _)
      ((continuous_const.mul hW_cont).intervalIntegrable _ _) fun t ht => ?_
    dsimp [W]
    have habs : |(t - 3 * T / 2) / T| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hT_pos, div_le_iff₀ hT_pos]
      rw [abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlo : (1 : ℝ) / 2 ≤ 1 - |(t - 3 * T / 2) / T| := by linarith
    have hnn : 0 ≤ ‖S t‖ ^ 2 := sq_nonneg _
    nlinarith
  have hW_nonneg : ∀ t ∈ Set.Icc (T / 2) (5 * T / 2), 0 ≤ W t := by
    intro t ht
    dsimp [W]
    have habs : |(t - 3 * T / 2) / T| ≤ 1 := by
      rw [abs_div, abs_of_pos hT_pos, div_le_iff₀ hT_pos, abs_le]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hstep2 : (∫ t in T..(2 * T), W t) ≤ ∫ t in (T / 2)..(5 * T / 2), W t := by
    have h12 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hW_cont.intervalIntegrable (T / 2) T) (hW_cont.intervalIntegrable T (2 * T))
    have h13 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hW_cont.intervalIntegrable (T / 2) (2 * T)) (hW_cont.intervalIntegrable (2 * T) (5 * T / 2))
    have hleft_nn : 0 ≤ ∫ t in (T / 2)..T, W t :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht =>
        hW_nonneg t ⟨ht.1, by linarith [ht.2]⟩
    have hright_nn : 0 ≤ ∫ t in (2 * T)..(5 * T / 2), W t :=
      intervalIntegral.integral_nonneg (by linarith) fun t ht =>
        hW_nonneg t ⟨by linarith [ht.1], ht.2⟩
    linarith
  have hcomp : (∫ u in (-1 : ℝ)..1, W (T * u + 3 * T / 2)) =
      (1 / T) * ∫ t in (T / 2)..(5 * T / 2), W t := by
    have hc := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
      W hT_pos.ne' (3 * T / 2)
    have ha : T * (-1 : ℝ) + 3 * T / 2 = T / 2 := by ring
    have hb : T * (1 : ℝ) + 3 * T / 2 = 5 * T / 2 := by ring
    rw [ha, hb, smul_eq_mul, inv_eq_one_div] at hc
    exact hc
  have hrew_u : ∀ u : ℝ, W (T * u + 3 * T / 2) =
      (1 - |u|) * ‖S (T * u + 3 * T / 2)‖ ^ 2 := by
    intro u
    dsimp [W]
    have hu : (T * u + 3 * T / 2 - 3 * T / 2) / T = u := by
      field_simp [hT_pos.ne']
      ring
    rw [hu]
  let w : α → ℂ := fun m => z m * Complex.exp (↑(-lam m * (3 * T / 2)) * Complex.I)
  have hw_norm : ∀ m : α, ‖w m‖ = ‖z m‖ := fun m => by
    dsimp [w]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hSu : ∀ u : ℝ, S (T * u + 3 * T / 2) =
      ∑ m ∈ I, w m * Complex.exp (↑(-lam m * T * u) * Complex.I) := by
    intro u
    dsimp [S, w]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hexpand_c : ∀ u : ℝ,
      (((1 - |u|) * ‖S (T * u + 3 * T / 2)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ I, ∑ m' ∈ I, (w m * star (w m')) *
          (((1 - |u| : ℝ) : ℂ) * Complex.exp (↑(((lam m' - lam m) * T) * u) * Complex.I)) := by
    intro u
    push_cast
    rw [← Complex.mul_conj' (S (T * u + 3 * T / 2)), ← Complex.star_def, hSu u, star_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    have hconj_exp : star (Complex.exp (↑(-lam m' * T * u) * Complex.I)) =
        Complex.exp (↑(lam m' * T * u) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp
    rw [star_mul', hconj_exp]
    have hexp_mul :
        Complex.exp (↑(-lam m * T * u) * Complex.I) *
            Complex.exp (↑(lam m' * T * u) * Complex.I) =
          Complex.exp (↑(((lam m' - lam m) * T) * u) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc ((1 : ℂ) - ↑|u|) *
            (w m * Complex.exp (↑(-lam m * T * u) * Complex.I) *
              (star (w m') * Complex.exp (↑(lam m' * T * u) * Complex.I)))
        = (w m * star (w m')) * (((1 : ℂ) - ↑|u|) *
            (Complex.exp (↑(-lam m * T * u) * Complex.I) *
              Complex.exp (↑(lam m' * T * u) * Complex.I))) := by ring
      _ = (w m * star (w m')) * (((1 : ℂ) - ↑|u|) *
            Complex.exp (↑(((lam m' - lam m) * T) * u) * Complex.I)) := by rw [hexp_mul]
      _ = (w m * star (w m')) * (((1 : ℂ) - ↑|u|) *
            Complex.exp (((lam m' : ℂ) - (lam m : ℂ)) * (T : ℂ) * (u : ℂ) * Complex.I)) := by
            push_cast; rfl
  have hint_c :
      (((∫ u in (-1 : ℝ)..1, W (T * u + 3 * T / 2)) : ℝ) : ℂ) =
        ∑ m ∈ I, ∑ m' ∈ I, (w m * star (w m')) *
          (∫ u in (-1 : ℝ)..1,
            ((1 - |u| : ℝ) : ℂ) * Complex.exp (↑(((lam m' - lam m) * T) * u) * Complex.I)) := by
    have hofReal : (((∫ u in (-1 : ℝ)..1, W (T * u + 3 * T / 2)) : ℝ) : ℂ) =
        ∫ u in (-1 : ℝ)..1, ((W (T * u + 3 * T / 2) : ℝ) : ℂ) :=
      (intervalIntegral.integral_ofReal).symm
    rw [hofReal]
    have hcongr : (∫ u in (-1 : ℝ)..1, ((W (T * u + 3 * T / 2) : ℝ) : ℂ)) =
        ∫ u in (-1 : ℝ)..1,
          ∑ m ∈ I, ∑ m' ∈ I, (w m * star (w m')) *
            (((1 - |u| : ℝ) : ℂ) * Complex.exp (↑(((lam m' - lam m) * T) * u) * Complex.I)) :=
      intervalIntegral.integral_congr fun u _ => by rw [hrew_u u, hexpand_c u]
    rw [hcongr]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun m' _ => ?_
        exact intervalIntegral.integral_const_mul _ _
      · intro m' _
        refine (continuous_const.mul ?_).intervalIntegrable _ _
        refine Continuous.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)) ?_
        exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    · intro m _
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_finsetSum I fun m' _ => continuous_const.mul ?_
      refine Continuous.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)) ?_
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hint_nn : 0 ≤ ∫ u in (-1 : ℝ)..1, W (T * u + 3 * T / 2) := by
    rw [hcomp]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) fun t ht => hW_nonneg t ht)
  have hnorm_int : ∫ u in (-1 : ℝ)..1, W (T * u + 3 * T / 2) ≤
      ∑ m ∈ I, ∑ m' ∈ I, ‖z m‖ * ‖z m'‖ *
        (30 / (1 + (((Int.floor (lam m') - Int.floor (lam m) : ℤ) : ℝ)) ^ 2)) := by
    have h1 : ∫ u in (-1 : ℝ)..1, W (T * u + 3 * T / 2) =
        ‖(((∫ u in (-1 : ℝ)..1, W (T * u + 3 * T / 2)) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hint_nn]
    rw [h1, hint_c]
    refine (norm_sum_le I _).trans ?_
    refine Finset.sum_le_sum fun m _ => ?_
    refine (norm_sum_le I _).trans ?_
    refine Finset.sum_le_sum fun m' _ => ?_
    rw [norm_mul, norm_mul, norm_star, hw_norm m, hw_norm m']
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hfej := fejerTriangle_fourier_norm_le ((lam m' - lam m) * T)
    refine hfej.trans ?_
    have hT_sq : (lam m' - lam m) ^ 2 ≤ ((lam m' - lam m) * T) ^ 2 := by
      rw [mul_pow]
      have h1T : 1 ≤ T ^ 2 := by nlinarith
      nlinarith [sq_nonneg (lam m' - lam m)]
    have hfl := floor_diff_one_add_sq_le (lam m) (lam m')
    calc 10 / (1 + ((lam m' - lam m) * T) ^ 2)
        ≤ 10 / (1 + (lam m' - lam m) ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = 30 / (3 * (1 + (lam m' - lam m) ^ 2)) := by
          have hd : 1 + (lam m' - lam m) ^ 2 ≠ 0 := by positivity
          field_simp
          ring
      _ ≤ 30 / (1 + (((Int.floor (lam m') - Int.floor (lam m) : ℤ) : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hfl
  have hbin_group :
      ∑ m ∈ I, ∑ m' ∈ I, ‖z m‖ * ‖z m'‖ *
          (30 / (1 + (((Int.floor (lam m') - Int.floor (lam m) : ℤ) : ℝ)) ^ 2)) =
        ∑ j ∈ J, ∑ j' ∈ J, (dirichletBinNorm I z lam j) * (dirichletBinNorm I z lam j') *
          (30 / (1 + (((j' - j : ℤ) : ℝ)) ^ 2)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hJ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : ∀ m ∈ I.filter (fun m => Int.floor (lam m) = j),
        (∑ m' ∈ I, ‖z m‖ * ‖z m'‖ *
          (30 / (1 + (((Int.floor (lam m') - Int.floor (lam m) : ℤ) : ℝ)) ^ 2))) =
          ∑ j' ∈ J, ‖z m‖ * ((dirichletBinNorm I z lam j') *
            (30 / (1 + (((j' - j : ℤ) : ℝ)) ^ 2))) := by
      intro m hm
      have hmj : Int.floor (lam m) = j := (Finset.mem_filter.mp hm).2
      rw [← Finset.sum_fiberwise_of_maps_to hJ]
      refine Finset.sum_congr rfl fun j' _ => ?_
      unfold dirichletBinNorm
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m' hm' => ?_
      have hm'j' : Int.floor (lam m') = j' := (Finset.mem_filter.mp hm').2
      rw [hmj, hm'j']
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => ?_
    unfold dirichletBinNorm
    rw [← Finset.sum_mul]
    ring
  have hschur :
      ∑ j ∈ J, ∑ j' ∈ J, (dirichletBinNorm I z lam j) * (dirichletBinNorm I z lam j') *
          (30 / (1 + (((j' - j : ℤ) : ℝ)) ^ 2)) ≤
        120 * ∑ j ∈ J, (dirichletBinNorm I z lam j) ^ 2 := by
    let b := dirichletBinNorm I z lam
    let K : ℤ → ℤ → ℝ := fun j j' => 30 / (1 + (((j' - j : ℤ) : ℝ)) ^ 2)
    have hK_symm : ∀ j j' : ℤ, K j j' = K j' j := fun j j' => by
      dsimp [K]
      congr 2
      push_cast
      ring
    have hK_nn : ∀ j j' : ℤ, 0 ≤ K j j' := fun j j' => by dsimp [K]; positivity
    have h2 : ∑ j ∈ J, ∑ j' ∈ J, b j * b j' * K j j' ≤
        ∑ j ∈ J, ∑ j' ∈ J, ((b j ^ 2 + b j' ^ 2) / 2) * K j j' := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hK_nn j j')
      nlinarith [sq_nonneg (b j - b j')]
    have hsplit_symm :
        ∑ j ∈ J, ∑ j' ∈ J, ((b j ^ 2 + b j' ^ 2) / 2) * K j j' =
          ∑ j ∈ J, b j ^ 2 * (∑ j' ∈ J, K j j') := by
      have hA : ∑ j ∈ J, ∑ j' ∈ J, ((b j ^ 2 + b j' ^ 2) / 2) * K j j' =
          (1 / 2) * (∑ j ∈ J, ∑ j' ∈ J, b j ^ 2 * K j j') +
            (1 / 2) * (∑ j ∈ J, ∑ j' ∈ J, b j' ^ 2 * K j j') := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j' _ => by ring
      have hB : (∑ j ∈ J, ∑ j' ∈ J, b j' ^ 2 * K j j') =
          ∑ j ∈ J, ∑ j' ∈ J, b j ^ 2 * K j j' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hK_symm j j']
      rw [hA, hB]
      have hhalf : (1 / 2 : ℝ) * (∑ j ∈ J, ∑ j' ∈ J, b j ^ 2 * K j j') +
          (1 / 2) * (∑ j ∈ J, ∑ j' ∈ J, b j ^ 2 * K j j') =
          ∑ j ∈ J, ∑ j' ∈ J, b j ^ 2 * K j j' := by ring
      rw [hhalf]
      refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum J (fun j' => K j j') (b j ^ 2)).symm
    have hrow_le : ∀ j : ℤ, ∑ j' ∈ J, K j j' ≤ 120 := by
      intro j
      dsimp [K]
      have h30 : (∑ j' ∈ J, (30 : ℝ) / (1 + (((j' - j : ℤ) : ℝ)) ^ 2)) =
          30 * ∑ j' ∈ J, (1 : ℝ) / (1 + (((j' - j : ℤ) : ℝ)) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => by ring
      rw [h30]
      have himg : ∑ j' ∈ J, (1 : ℝ) / (1 + (((j' - j : ℤ) : ℝ)) ^ 2) =
          ∑ k ∈ J.image (fun j' => j' - j), (1 : ℝ) / (1 + (k : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun a _ b _ h => sub_left_inj.mp h)]
      rw [himg]
      have h4 := finset_int_sum_inv_one_add_sq_le_four (J.image (fun j' => j' - j))
      linarith
    calc ∑ j ∈ J, ∑ j' ∈ J, b j * b j' * K j j'
        ≤ ∑ j ∈ J, ∑ j' ∈ J, ((b j ^ 2 + b j' ^ 2) / 2) * K j j' := h2
      _ = ∑ j ∈ J, b j ^ 2 * (∑ j' ∈ J, K j j') := hsplit_symm
      _ ≤ ∑ j ∈ J, b j ^ 2 * 120 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow_le j) (sq_nonneg _)
      _ = 120 * ∑ j ∈ J, b j ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  calc (1 / T) * (∫ t in T..(2 * T), ‖S t‖ ^ 2)
      ≤ (1 / T) * (2 * ∫ t in T..(2 * T), W t) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ ≤ (1 / T) * (2 * ∫ t in (T / 2)..(5 * T / 2), W t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 (by norm_num)) (by positivity)
    _ = 2 * ((1 / T) * ∫ t in (T / 2)..(5 * T / 2), W t) := by ring
    _ = 2 * (∫ u in (-1 : ℝ)..1, W (T * u + 3 * T / 2)) := by rw [← hcomp]
    _ ≤ 2 * (120 * ∑ j ∈ J, (dirichletBinNorm I z lam j) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← hbin_group] at hschur
        exact hnorm_int.trans hschur
    _ = 240 * ∑ j ∈ J, (dirichletBinNorm I z lam j) ^ 2 := by ring

/-! ## Part IV: `C²` Single-Prime Sine Series Chained into `boundary_phase_good_prime_elimination` -/

/-- `k`-th summand `-2 a_k r^k sin(2π k x)` of the single-prime boundary phase `Θ_{p_0}(x)`. -/
def primePhaseTerm (a : ℕ → ℝ) (r : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 0 else -2 * a k * r ^ k * Real.sin (2 * Real.pi * (k : ℝ) * x)

/-- `k`-th formal first-derivative summand `-4π k a_k r^k cos(2π k x)`. -/
def primePhaseDeriv1Term (a : ℕ → ℝ) (r : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 0
  else -4 * Real.pi * (k : ℝ) * a k * r ^ k * Real.cos (2 * Real.pi * (k : ℝ) * x)

/-- `k`-th formal second-derivative summand `8π² k² a_k r^k sin(2π k x)`. -/
def primePhaseDeriv2Term (a : ℕ → ℝ) (r : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 0
  else 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * a k * r ^ k * Real.sin (2 * Real.pi * (k : ℝ) * x)

/-- Single-prime boundary phase series `Θ(x) = ∑_{k ≥ 1} (-2 a_k r^k sin(2π k x))`
(specialized at `r = p_0^{-1/2} ∈ (0, 1)` in Step 5). -/
def primePhaseSeries (a : ℕ → ℝ) (r : ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, primePhaseTerm a r k x

/-- First derivative series of `primePhaseSeries`. -/
def primePhaseDeriv1 (a : ℕ → ℝ) (r : ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, primePhaseDeriv1Term a r k x

/-- Second derivative series of `primePhaseSeries`. -/
def primePhaseDeriv2 (a : ℕ → ℝ) (r : ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, primePhaseDeriv2Term a r k x

/-- `1`-periodicity of `primePhaseSeries a r` for every `a` and `r`. -/
theorem primePhaseSeries_periodic (a : ℕ → ℝ) (r : ℝ) :
    Function.Periodic (primePhaseSeries a r) 1 := by
  intro x
  unfold primePhaseSeries primePhaseTerm
  congr 1
  ext k
  split_ifs with hk0
  · rfl
  · congr 1
    have harg : 2 * Real.pi * (k : ℝ) * (x + 1) =
        2 * Real.pi * (k : ℝ) * x + (k : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.sin_add_nat_mul_two_pi]

private lemma summable_const_mul_pow_mul_geometric (C : ℝ) (m : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => C * (k : ℝ) ^ m * r ^ k) := by
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]
    exact hr1
  have hbase : Summable (fun k : ℕ => (k : ℝ) ^ m * r ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one m hr_norm
  simpa only [mul_assoc] using hbase.mul_left C

private lemma hasDerivAt_primePhaseTerm (a : ℕ → ℝ) (r : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (primePhaseTerm a r k) (primePhaseDeriv1Term a r k x) x := by
  unfold primePhaseTerm primePhaseDeriv1Term
  by_cases hk0 : k = 0
  · simp [hk0]
    exact hasDerivAt_const x (0 : ℝ)
  · simp only [hk0, ↓reduceIte]
    have hlin : HasDerivAt (fun y : ℝ => (2 * Real.pi * (k : ℝ)) * y)
        ((2 * Real.pi * (k : ℝ)) * 1) x :=
      (hasDerivAt_id x).const_mul (2 * Real.pi * (k : ℝ))
    have hsin : HasDerivAt (fun y : ℝ => Real.sin (2 * Real.pi * (k : ℝ) * y))
        (Real.cos (2 * Real.pi * (k : ℝ) * x) * ((2 * Real.pi * (k : ℝ)) * 1)) x :=
      (Real.hasDerivAt_sin (2 * Real.pi * (k : ℝ) * x)).comp x hlin
    have hcm := hsin.const_mul (-2 * a k * r ^ k)
    exact hcm.congr_deriv (by ring)

private lemma hasDerivAt_primePhaseDeriv1Term (a : ℕ → ℝ) (r : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (primePhaseDeriv1Term a r k) (primePhaseDeriv2Term a r k x) x := by
  unfold primePhaseDeriv1Term primePhaseDeriv2Term
  by_cases hk0 : k = 0
  · simp [hk0]
    exact hasDerivAt_const x (0 : ℝ)
  · simp only [hk0, ↓reduceIte]
    have hlin : HasDerivAt (fun y : ℝ => (2 * Real.pi * (k : ℝ)) * y)
        ((2 * Real.pi * (k : ℝ)) * 1) x :=
      (hasDerivAt_id x).const_mul (2 * Real.pi * (k : ℝ))
    have hcos : HasDerivAt (fun y : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * y))
        (-Real.sin (2 * Real.pi * (k : ℝ) * x) * ((2 * Real.pi * (k : ℝ)) * 1)) x :=
      (Real.hasDerivAt_cos (2 * Real.pi * (k : ℝ) * x)).comp x hlin
    have hcm := hcos.const_mul (-4 * Real.pi * (k : ℝ) * a k * r ^ k)
    exact hcm.congr_deriv (by ring)

/-- First derivative of `primePhaseSeries` for `0 ≤ r < 1` and bounded coefficients `|a k| ≤ A`. -/
theorem primePhaseSeries_hasDerivAt_first (a : ℕ → ℝ) {r A : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hA : 0 ≤ A) (ha : ∀ k : ℕ, 1 ≤ k → |a k| ≤ A) (x : ℝ) :
    HasDerivAt (primePhaseSeries a r) (primePhaseDeriv1 a r x) x := by
  have hu : Summable (fun k : ℕ => (4 * Real.pi * A) * (k : ℝ) ^ 1 * r ^ k) :=
    summable_const_mul_pow_mul_geometric (4 * Real.pi * A) 1 hr0 hr1
  have hbound : ∀ k y, ‖primePhaseDeriv1Term a r k y‖ ≤
      (4 * Real.pi * A) * (k : ℝ) ^ 1 * r ^ k := by
    intro k y
    unfold primePhaseDeriv1Term
    split_ifs with hk0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [Real.norm_eq_abs]
      have hcos : |Real.cos (2 * Real.pi * (k : ℝ) * y)| ≤ 1 := Real.abs_cos_le_one _
      have hak : |a k| ≤ A := ha k hk1
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
      calc |-4 * Real.pi * (k : ℝ) * a k * r ^ k * Real.cos (2 * Real.pi * (k : ℝ) * y)|
          = 4 * Real.pi * (k : ℝ) * |a k| * r ^ k *
              |Real.cos (2 * Real.pi * (k : ℝ) * y)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
              show |(-4 : ℝ)| = 4 by norm_num, abs_of_nonneg hpi,
              abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg hrk]
        _ ≤ 4 * Real.pi * (k : ℝ) * A * r ^ k * 1 := by
            have h1 : 4 * Real.pi * (k : ℝ) * |a k| * r ^ k ≤
                4 * Real.pi * (k : ℝ) * A * r ^ k :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hak (by positivity)) hrk
            exact mul_le_mul h1 hcos (abs_nonneg _) (by positivity)
        _ = (4 * Real.pi * A) * (k : ℝ) ^ 1 * r ^ k := by ring
  have hg0 : Summable (fun k : ℕ => primePhaseTerm a r k 0) := by
    have hzero : (fun k : ℕ => primePhaseTerm a r k 0) = fun _ => 0 := by
      ext k; unfold primePhaseTerm; split_ifs <;> simp
    rw [hzero]
    exact summable_zero
  exact hasDerivAt_tsum hu (hasDerivAt_primePhaseTerm a r) hbound hg0 x

/-- Second derivative of `primePhaseSeries` for `0 ≤ r < 1` and bounded coefficients `|a k| ≤ A`. -/
theorem primePhaseSeries_hasDerivAt_second (a : ℕ → ℝ) {r A : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hA : 0 ≤ A) (ha : ∀ k : ℕ, 1 ≤ k → |a k| ≤ A) (x : ℝ) :
    HasDerivAt (primePhaseDeriv1 a r) (primePhaseDeriv2 a r x) x := by
  have hu : Summable (fun k : ℕ => (8 * Real.pi ^ 2 * A) * (k : ℝ) ^ 2 * r ^ k) :=
    summable_const_mul_pow_mul_geometric (8 * Real.pi ^ 2 * A) 2 hr0 hr1
  have hbound : ∀ k y, ‖primePhaseDeriv2Term a r k y‖ ≤
      (8 * Real.pi ^ 2 * A) * (k : ℝ) ^ 2 * r ^ k := by
    intro k y
    unfold primePhaseDeriv2Term
    split_ifs with hk0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [Real.norm_eq_abs]
      have hsin : |Real.sin (2 * Real.pi * (k : ℝ) * y)| ≤ 1 := Real.abs_sin_le_one _
      have hak : |a k| ≤ A := ha k hk1
      have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
      calc |8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * a k * r ^ k *
              Real.sin (2 * Real.pi * (k : ℝ) * y)|
          = 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * |a k| * r ^ k *
              |Real.sin (2 * Real.pi * (k : ℝ) * y)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
              show |(8 : ℝ)| = 8 by norm_num, abs_of_nonneg (sq_nonneg Real.pi),
              abs_of_nonneg (sq_nonneg (k : ℝ)), abs_of_nonneg hrk]
        _ ≤ 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * A * r ^ k * 1 := by
            have h1 : 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * |a k| * r ^ k ≤
                8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * A * r ^ k :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hak (by positivity)) hrk
            exact mul_le_mul h1 hsin (abs_nonneg _) (by positivity)
        _ = (8 * Real.pi ^ 2 * A) * (k : ℝ) ^ 2 * r ^ k := by ring
  have hg0 : Summable (fun k : ℕ => primePhaseDeriv1Term a r k 0) := by
    have hu1 : Summable (fun k : ℕ => (4 * Real.pi * A) * (k : ℝ) ^ 1 * r ^ k) :=
      summable_const_mul_pow_mul_geometric (4 * Real.pi * A) 1 hr0 hr1
    refine Summable.of_norm_bounded hu1 fun k => ?_
    unfold primePhaseDeriv1Term
    split_ifs with hk0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      simp only [mul_zero, Real.cos_zero, mul_one, Real.norm_eq_abs]
      have hak : |a k| ≤ A := ha k hk1
      have hpi : 0 ≤ Real.pi := Real.pi_pos.le
      have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
      calc |-4 * Real.pi * (k : ℝ) * a k * r ^ k|
          = 4 * Real.pi * (k : ℝ) * |a k| * r ^ k := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul,
              show |(-4 : ℝ)| = 4 by norm_num, abs_of_nonneg hpi,
              abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg hrk]
        _ ≤ 4 * Real.pi * (k : ℝ) * A * r ^ k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hak (by positivity)) hrk
        _ = (4 * Real.pi * A) * (k : ℝ) ^ 1 * r ^ k := by ring
  exact hasDerivAt_tsum hu (hasDerivAt_primePhaseDeriv1Term a r) hbound hg0 x

/-- Continuity of `primePhaseDeriv2 a r` for `0 ≤ r < 1` and bounded coefficients `|a k| ≤ A`. -/
theorem primePhaseSeries_continuous_second (a : ℕ → ℝ) {r A : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hA : 0 ≤ A) (ha : ∀ k : ℕ, 1 ≤ k → |a k| ≤ A) :
    Continuous (primePhaseDeriv2 a r) := by
  have hu : Summable (fun k : ℕ => (8 * Real.pi ^ 2 * A) * (k : ℝ) ^ 2 * r ^ k) :=
    summable_const_mul_pow_mul_geometric (8 * Real.pi ^ 2 * A) 2 hr0 hr1
  refine continuous_tsum (fun k => ?_) hu (fun k y => ?_)
  · unfold primePhaseDeriv2Term
    split_ifs
    · exact continuous_const
    · continuity
  · unfold primePhaseDeriv2Term
    split_ifs with hk0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [Real.norm_eq_abs]
      have hsin : |Real.sin (2 * Real.pi * (k : ℝ) * y)| ≤ 1 := Real.abs_sin_le_one _
      have hak : |a k| ≤ A := ha k hk1
      have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
      calc |8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * a k * r ^ k *
              Real.sin (2 * Real.pi * (k : ℝ) * y)|
          = 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * |a k| * r ^ k *
              |Real.sin (2 * Real.pi * (k : ℝ) * y)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
              show |(8 : ℝ)| = 8 by norm_num, abs_of_nonneg (sq_nonneg Real.pi),
              abs_of_nonneg (sq_nonneg (k : ℝ)), abs_of_nonneg hrk]
        _ ≤ 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * A * r ^ k * 1 := by
            have h1 : 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * |a k| * r ^ k ≤
                8 * Real.pi ^ 2 * (k : ℝ) ^ 2 * A * r ^ k :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hak (by positivity)) hrk
            exact mul_le_mul h1 hsin (abs_nonneg _) (by positivity)
        _ = (8 * Real.pi ^ 2 * A) * (k : ℝ) ^ 2 * r ^ k := by ring

private lemma integral_cos_two_pi_int_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (n : ℝ) * x) = 0 := by
  have hω_ne : 2 * Real.pi * (n : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => Real.sin (2 * Real.pi * (n : ℝ) * y) / (2 * Real.pi * (n : ℝ)))
        (Real.cos (2 * Real.pi * (n : ℝ) * x)) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ => (2 * Real.pi * (n : ℝ)) * y)
        ((2 * Real.pi * (n : ℝ)) * 1) x :=
      (hasDerivAt_id x).const_mul (2 * Real.pi * (n : ℝ))
    have hsin : HasDerivAt (fun y : ℝ => Real.sin (2 * Real.pi * (n : ℝ) * y))
        (Real.cos (2 * Real.pi * (n : ℝ) * x) * ((2 * Real.pi * (n : ℝ)) * 1)) x :=
      (Real.hasDerivAt_sin (2 * Real.pi * (n : ℝ) * x)).comp x hlin
    have hdiv := hsin.div_const (2 * Real.pi * (n : ℝ))
    exact hdiv.congr_deriv (by field_simp [hω_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    ((by continuity : Continuous fun x : ℝ => Real.cos (2 * Real.pi * (n : ℝ) * x)).intervalIntegrable _ _)]
  have h1 : 2 * Real.pi * (n : ℝ) * 1 = ((2 * n : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [h1, Real.sin_int_mul_pi, mul_zero, Real.sin_zero, zero_div, sub_self]

private lemma integral_sin_mul_sin {k m : ℕ} (_hk : k ≠ 0) (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..1,
      Real.sin (2 * Real.pi * (k : ℝ) * x) * Real.sin (2 * Real.pi * (m : ℝ) * x) =
      if k = m then (1 / 2 : ℝ) else 0 := by
  have hid : ∀ x : ℝ,
      Real.sin (2 * Real.pi * (k : ℝ) * x) * Real.sin (2 * Real.pi * (m : ℝ) * x) =
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * x) -
          (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * x) := by
    intro x
    have hsub : 2 * Real.pi * (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * x =
        2 * Real.pi * (k : ℝ) * x - 2 * Real.pi * (m : ℝ) * x := by push_cast; ring
    have hadd : 2 * Real.pi * (((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * x =
        2 * Real.pi * (k : ℝ) * x + 2 * Real.pi * (m : ℝ) * x := by push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hid]
  rw [intervalIntegral.integral_sub
      ((by continuity : Continuous _).intervalIntegrable _ _)
      ((by continuity : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hplus_ne : ((k : ℤ) + (m : ℤ)) ≠ 0 := by omega
  rw [integral_cos_two_pi_int_eq_zero hplus_ne, mul_zero, sub_zero]
  split_ifs with hkm
  · subst hkm
    simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  · have hminus_ne : ((k : ℤ) - (m : ℤ)) ≠ 0 := by omega
    rw [integral_cos_two_pi_int_eq_zero hminus_ne, mul_zero]

/-- Exact Fourier sine integral extraction for `primePhaseSeries`:
`∫_0^1 Θ(x) sin(2π m x) dx = -a_m r^m` for every `m ≥ 1`. -/
theorem primePhaseSeries_sine_integral (a : ℕ → ℝ) {r A : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hA : 0 ≤ A) (ha : ∀ k : ℕ, 1 ≤ k → |a k| ≤ A)
    {m : ℕ} (hm : m ≠ 0) :
    (∫ x in (0 : ℝ)..1, primePhaseSeries a r x * Real.sin (2 * Real.pi * (m : ℝ) * x)) =
      -a m * r ^ m := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : ℕ → ℝ → ℝ := fun k x =>
    primePhaseTerm a r k x * Real.sin (2 * Real.pi * (m : ℝ) * x)
  have hu : Summable (fun k : ℕ => (2 * A) * (k : ℝ) ^ 0 * r ^ k) :=
    summable_const_mul_pow_mul_geometric (2 * A) 0 hr0 hr1
  have hF_bound : ∀ k x, ‖F k x‖ ≤ (2 * A) * (k : ℝ) ^ 0 * r ^ k := by
    intro k x
    rw [Real.norm_eq_abs]
    dsimp [F]
    unfold primePhaseTerm
    split_ifs with hk0
    · subst hk0; simp; positivity
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hs1 : |Real.sin (2 * Real.pi * (k : ℝ) * x)| ≤ 1 := Real.abs_sin_le_one _
      have hs2 : |Real.sin (2 * Real.pi * (m : ℝ) * x)| ≤ 1 := Real.abs_sin_le_one _
      have hak : |a k| ≤ A := ha k hk1
      have hrk : 0 ≤ r ^ k := pow_nonneg hr0 k
      calc |-2 * a k * r ^ k * Real.sin (2 * Real.pi * (k : ℝ) * x) *
              Real.sin (2 * Real.pi * (m : ℝ) * x)|
          = 2 * |a k| * r ^ k *
              (|Real.sin (2 * Real.pi * (k : ℝ) * x)| *
                |Real.sin (2 * Real.pi * (m : ℝ) * x)|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul,
              show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg hrk, mul_assoc]
        _ ≤ 2 * A * r ^ k * 1 := by
            have h1 : 2 * |a k| * r ^ k ≤ 2 * A * r ^ k :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hak (by norm_num)) hrk
            have h2 : |Real.sin (2 * Real.pi * (k : ℝ) * x)| *
                |Real.sin (2 * Real.pi * (m : ℝ) * x)| ≤ 1 * 1 :=
              mul_le_mul hs1 hs2 (abs_nonneg _) (by norm_num)
            rw [one_mul] at h2
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (2 * A) * (k : ℝ) ^ 0 * r ^ k := by ring
  have hF_cont : ∀ k : ℕ, Continuous (F k) := by
    intro k
    dsimp [F]
    unfold primePhaseTerm
    split_ifs
    · exact continuous_const.mul (by continuity)
    · continuity
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k =>
    (hF_cont k).integrableOn_Ioc
  have hμ_one : μ.real Set.univ = 1 := by
    simp [μ, Measure.real]
  have hF_sum : Summable (fun k : ℕ => ∫ x, ‖F k x‖ ∂μ) := by
    refine Summable.of_norm_bounded hu fun k => ?_
    have hnn : 0 ≤ ∫ x, ‖F k x‖ ∂μ := integral_nonneg fun x => norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hconst_int : Integrable (fun _ : ℝ => (2 * A) * (k : ℝ) ^ 0 * r ^ k) μ :=
      integrable_const _
    calc ∫ x, ‖F k x‖ ∂μ
        ≤ ∫ _x, ((2 * A) * (k : ℝ) ^ 0 * r ^ k) ∂μ :=
          integral_mono (hF_int k).norm hconst_int (fun x => hF_bound k x)
      _ = (2 * A) * (k : ℝ) ^ 0 * r ^ k := by
          rw [integral_const, hμ_one, one_smul]
  have hpt : ∀ x : ℝ, primePhaseSeries a r x * Real.sin (2 * Real.pi * (m : ℝ) * x) =
      ∑' k : ℕ, F k x := by
    intro x
    unfold primePhaseSeries
    rw [← tsum_mul_right]
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ x, primePhaseSeries a r x * Real.sin (2 * Real.pi * (m : ℝ) * x) ∂μ) = -a m * r ^ m
  simp_rw [hpt]
  have hhasSum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hterm_eval : ∀ k : ℕ, (∫ x, F k x ∂μ) = if k = m then -a m * r ^ m else 0 := by
    intro k
    rw [← intervalIntegral.integral_of_le zero_le_one]
    dsimp [F]
    unfold primePhaseTerm
    split_ifs with hk0 hkm hkm
    · subst hk0; exact absurd hkm.symm hm
    · simp
    · subst hkm
      have hpull : (∫ x in (0 : ℝ)..1,
          -2 * a k * r ^ k * Real.sin (2 * Real.pi * (k : ℝ) * x) *
            Real.sin (2 * Real.pi * (k : ℝ) * x)) =
          (-2 * a k * r ^ k) * ∫ x in (0 : ℝ)..1,
            Real.sin (2 * Real.pi * (k : ℝ) * x) * Real.sin (2 * Real.pi * (k : ℝ) * x) := by
        simp_rw [mul_assoc (-2 * a k * r ^ k)]
        exact intervalIntegral.integral_const_mul _ _
      rw [hpull, integral_sin_mul_sin hk0 hk0]
      simp only [↓reduceIte]
      ring
    · have hpull : (∫ x in (0 : ℝ)..1,
          -2 * a k * r ^ k * Real.sin (2 * Real.pi * (k : ℝ) * x) *
            Real.sin (2 * Real.pi * (m : ℝ) * x)) =
          (-2 * a k * r ^ k) * ∫ x in (0 : ℝ)..1,
            Real.sin (2 * Real.pi * (k : ℝ) * x) * Real.sin (2 * Real.pi * (m : ℝ) * x) := by
        simp_rw [mul_assoc (-2 * a k * r ^ k)]
        exact intervalIntegral.integral_const_mul _ _
      rw [hpull, integral_sin_mul_sin hk0 hm]
      simp only [hkm, ↓reduceIte, mul_zero]
  simp_rw [hterm_eval] at hhasSum
  exact hhasSum.unique (hasSum_ite_eq m (-a m * r ^ m))

/-- **Complete Single-Prime Dirichlet Log-Coefficient Elimination**:
For any good prime `p0 : Nat.Primes`, radius `0 < r < 1` (e.g. `r = (p0 : ℝ)^{-1/2}`), and bounded
sequence `a : ℕ → ℝ` (`|a k| ≤ A` for `k ≥ 1`), if `primePhaseSeries a r` satisfies the dyadic
boundary-phase approximation hypothesis of `boundary_phase_good_prime_elimination`, then
**`a k = 0` for every `k ≥ 1`**. -/
theorem primePhaseSeries_all_coeffs_eq_zero
    (p0 : Nat.Primes) (a : ℕ → ℝ) {r A : ℝ}
    (hr_pos : 0 < r) (hr1 : r < 1) (hA : 0 ≤ A) (ha : ∀ k : ℕ, 1 ≤ k → |a k| ≤ A)
    (c : ℂ) (hc : ‖c‖ = 1) (b : ℝ)
    (happrox :
      let hper := primePhaseSeries_periodic a r
      let hd1 := primePhaseSeries_hasDerivAt_first a hr_pos.le hr1 hA ha
      let hcont : Continuous (primePhaseSeries a r) :=
        continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
      let f := expPhaseMap (primePhaseSeries a r) hper hcont
      ∀ ε : ℝ, 0 < ε →
        ∃ (S' : Finset Nat.Primes) (_ : p0 ∉ S')
          (R : Finset ℕ) (m : ℕ → Nat.Primes → ℤ)
          (_ : ∀ r1 ∈ R, ∀ r2 ∈ R, (∀ q ∈ S', m r1 q = m r2 q) → r1 = r2)
          (d : ℕ → ℂ) (_ : ∀ r_idx ∈ R, ‖d r_idx‖ ≤ 1)
          (BF : Finset ℤ) (T0 : ℝ) (_ : 0 < T0),
          ∀ T : ℝ, T0 ≤ T →
            (1 / T) * (∫ t in T..(2 * T),
              ‖c * Complex.exp (↑(b * t) * Complex.I) -
                ∑ p ∈ BF ×ˢ R,
                  (fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) p.1 * d p.2) *
                    Complex.exp (↑(((p.1 : ℝ) * Real.log (p0 : ℝ) +
                      ∑ q ∈ S', (m p.2 q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)‖) ≤ ε) :
    ∀ k : ℕ, 1 ≤ k → a k = 0 := by
  have hper := primePhaseSeries_periodic a r
  have hd1 := primePhaseSeries_hasDerivAt_first a hr_pos.le hr1 hA ha
  have hd2 := primePhaseSeries_hasDerivAt_second a hr_pos.le hr1 hA ha
  have hcont2 := primePhaseSeries_continuous_second a hr_pos.le hr1 hA ha
  have helim := boundary_phase_good_prime_elimination p0
    (primePhaseSeries a r) (primePhaseDeriv1 a r) (primePhaseDeriv2 a r)
    hper hd1 hd2 hcont2 c hc b happrox
  intro k hk
  have hk_ne : k ≠ 0 := by omega
  have hzero := helim.2 k hk_ne
  rw [primePhaseSeries_sine_integral a hr_pos.le hr1 hA ha hk_ne] at hzero
  have hrk_ne : r ^ k ≠ 0 := pow_ne_zero k hr_pos.ne'
  have hneg_ak : -a k = 0 := (mul_eq_zero.mp hzero).resolve_right hrk_ne
  linarith

end TruthMines.NonNormalPrimeAutomorphicInduction

end
