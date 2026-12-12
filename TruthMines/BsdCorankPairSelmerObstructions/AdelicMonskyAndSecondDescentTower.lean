import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import TruthMines.BsdCorankPairSelmerObstructions.WeierstrassTwoDescentAndHeight

/-!
# True Adelic First-Descent and Cassels Tangent-Plane Second-Descent (`4`-Selmer) Annihilation

This module constructs the true adelic `ℝ × ∏_{ℓ prime} ℚ_[ℓ]` first-descent (`2`-Selmer) and
Cassels tangent-plane second-descent (`4`-Selmer) tower directly on the Heath-Brown–Monsky
biquadratic coverings of `congruentCurve n : WeierstrassCurve ℚ`:

1. **True Adelic Two-Covering Solubility (`AdelicTwoCoveringSoluble`)**:
   Defined genuinely over `ℝ` and `∀ (ℓ : ℕ) [Fact ℓ.Prime], ℚ_[ℓ]` (`Padic ℓ`). Using
   `hensels_lemma`, conic reduction to the diagonal Fermat quartic `P x² = 4 q² u⁴ + v⁴`, and
   Mathlib's `jacobiSum_mul_jacobiSum_inv` (`|J(χ, χ²)| = √ℓ`), we prove unconditionally that for
   every pair `(P, q)` with `P > 0`, `q > 0`, `P ≡ 1 (mod 8)`, `(q / p) = +1` for all primes
   `p ∣ P` (with `p ≡ 1 (mod 4)`), and `(P / r) = +1` for all odd primes `r ∣ q`, the diagonal
   two-covering `(P, P)` is everywhere locally soluble over `ℝ` and `ℚ_[ℓ]` for **all** primes `ℓ`
   (`adelicTwoCoveringSoluble_diagonal_family`).

2. **Cassels Tangent-Plane Second-Descent (`4`-Selmer) Framework**:
   On the diagonal two-covering `C_{P, P} : P X² + q Y² = Z², P X² - q Y² = W²` with Gaussian sum
   decomposition `P = U_P² + V_P²` and conic witness `P x₁² + q y₁² = z₁²`, we introduce the
   rational tangent linear forms `tangentFirst`, `tangentGaussian`, `tangentDiag` and their duals,
   prove their universal even-divisor square-product identities over any commutative ring, prove
   strict positivity on `C_{P, P}(ℝ)`, and prove our three-regime valuation theorem
   (`cassels_tangent_even_val_outside_bad_primes`) showing that **no odd prime outside `2 P q`**
   (even primes dividing `z₁`!) can appear with odd valuation on any primitive integral solution.

3. **Adelic Tangent-Plane Lift Separation on `E_{2035}` vs. `E_{25715}`**:
   Whereas `congruentCurve (185 * 11)` (`n = 2035`, proved in
   `UnconditionalCorankPairShaAndClassRank.lean` to have Mordell–Weil rank `≥ 2`) admits the
   surviving bad-supported adelic tangent-plane lift `(d₁, d₃) = (10, 22)` witnessed by
   `(1, 4, 19, 3)`, its companion diagonal-soluble curve `congruentCurve (185 * 139)` (`n = 25715`,
   sharing `AdelicTwoCoveringSoluble 25715 185 185`) admits **zero** bad-supported adelic
   tangent-plane lifts (`FirstTangentLiftAt` at `(1, 1, 18)` and `GaussianTangentLiftAt` at
   `(-11, 8)` with `d₁, d₃` supported on `{±1, 2, 5, 37, 139}`) over `{ℝ, ℚ_[2], ℚ_[5], ℚ_[37]}`
   (`no_adelicFourCoveringLift_corankPair_obstructed`): local square classes at `ℚ_[5]` and
   `ℚ_[37]` translate the biquadratic characters `(139 / 5)₄ = -1` and `(139 / 37)₄ = -1` into
   contradictory mod-two parity equations `1 ≡ 0 (mod 2)` on `C_{185, 185}`.
-/

namespace TruthMines.BsdCorankPairSelmerObstructions

open Polynomial Finset

/-! ## Section A: True Adelic `ℝ × ∏ ℚ_[ℓ]` Two-Covering Solubility via Hensel and Jacobi Sums -/

/-- Real local solubility of the biquadratic two-covering `(u, u')` of `congruentCurve n`. -/
def RealTorsorSoluble (n u u' : ℤ) : Prop :=
  ∃ x y z w : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
    (u : ℝ) * (u' : ℝ) * x ^ 2 + (n : ℝ) * y ^ 2 = (u : ℝ) * z ^ 2 ∧
    (u : ℝ) * (u' : ℝ) * x ^ 2 - (n : ℝ) * y ^ 2 = (u' : ℝ) * w ^ 2

/-- `ℓ`-adic local solubility of the biquadratic two-covering `(u, u')` of `congruentCurve n`
directly in Mathlib's `p`-adic field `ℚ_[ℓ]`. -/
def PadicTorsorSoluble (n u u' : ℤ) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ x y z w : ℚ_[ℓ], (x ≠ 0 ∨ y ≠ 0) ∧
    (u : ℚ_[ℓ]) * (u' : ℚ_[ℓ]) * x ^ 2 + (n : ℚ_[ℓ]) * y ^ 2 = (u : ℚ_[ℓ]) * z ^ 2 ∧
    (u : ℚ_[ℓ]) * (u' : ℚ_[ℓ]) * x ^ 2 - (n : ℚ_[ℓ]) * y ^ 2 = (u' : ℚ_[ℓ]) * w ^ 2

/-- Everywhere adelic (`ℝ` and `ℚ_[ℓ]` for every prime `ℓ`) solubility of the positive divisor
biquadratic two-covering `(u, u')` of `congruentCurve n`. -/
def AdelicTwoCoveringSoluble (n u u' : ℤ) : Prop :=
  0 < u ∧ 0 < u' ∧ u ∣ n ∧ u' ∣ n ∧
    RealTorsorSoluble n u u' ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], PadicTorsorSoluble n u u' ℓ

/-- A positive divisor pair `(u, u') ≠ (1, 1)` forms an explicit nontrivial two-covering class in
the `2`-Selmer group violating the Hasse principle when it is soluble over `ℝ` and `ℚ_[ℓ]` for
every prime `ℓ`, yet has no global solution over `ℚ`. -/
def NontrivialAdelicShaTwoTorsor (n u u' : ℤ) : Prop :=
  (u, u') ≠ (1, 1) ∧ AdelicTwoCoveringSoluble n u u' ∧ ¬ BiquadraticTorsorSoluble n u u'

/-- Every globally soluble positive divisor torsor `(u, u')` is everywhere adelically soluble. -/
theorem biquadraticTorsorSoluble_implies_adelic {n u u' : ℤ}
    (hu : 0 < u) (hu' : 0 < u') (hu_d : u ∣ n) (hu'_d : u' ∣ n)
    (hsol : BiquadraticTorsorSoluble n u u') :
    AdelicTwoCoveringSoluble n u u' := by
  rcases hsol with ⟨X, Y, Z, W, hY, _, hEq⟩
  refine ⟨hu, hu', hu_d, hu'_d, ?_, ?_⟩
  · refine ⟨(X : ℝ), (Y : ℝ), (Z : ℝ), (W : ℝ), Or.inr (Int.cast_ne_zero.mpr hY), ?_, ?_⟩
    · exact_mod_cast hEq.1
    · exact_mod_cast hEq.2
  · intro ℓ _
    refine ⟨(X : ℚ_[ℓ]), (Y : ℚ_[ℓ]), (Z : ℚ_[ℓ]), (W : ℚ_[ℓ]),
      Or.inr (Int.cast_ne_zero.mpr hY), ?_, ?_⟩
    · exact_mod_cast hEq.1
    · exact_mod_cast hEq.2

/-- Real local solubility holds unconditionally for every positive divisor pair `(u, u')` of any
`n > 0`. -/
theorem realTorsorSoluble_of_pos {n u u' : ℤ} (hn : 0 < n) (hu : 0 < u) (hu' : 0 < u') :
    RealTorsorSoluble n u u' := by
  have hu_r : (0 : ℝ) < (u : ℝ) := Int.cast_pos.mpr hu
  have hu'_r : (0 : ℝ) < (u' : ℝ) := Int.cast_pos.mpr hu'
  have hn_r : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn
  let x : ℝ := (n : ℝ)
  let y : ℝ := 1
  have hplus : 0 ≤ ((u : ℝ) * (u' : ℝ) * x ^ 2 + (n : ℝ) * y ^ 2) / (u : ℝ) := by
    dsimp only [x, y]
    positivity
  have hminus : 0 ≤ ((u : ℝ) * (u' : ℝ) * x ^ 2 - (n : ℝ) * y ^ 2) / (u' : ℝ) := by
    have hge1 : (1 : ℝ) ≤ (u : ℝ) * (u' : ℝ) := by
      have : (1 : ℤ) ≤ u * u' := by nlinarith
      exact_mod_cast this
    have hge_n : (1 : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℤ) ≤ n := by omega
      exact_mod_cast this
    have hnum_nonneg : 0 ≤ (u : ℝ) * (u' : ℝ) * (n : ℝ) ^ 2 - (n : ℝ) * 1 ^ 2 := by
      nlinarith
    exact div_nonneg hnum_nonneg (le_of_lt hu'_r)
  refine ⟨x, y,
    Real.sqrt (((u : ℝ) * (u' : ℝ) * x ^ 2 + (n : ℝ) * y ^ 2) / (u : ℝ)),
    Real.sqrt (((u : ℝ) * (u' : ℝ) * x ^ 2 - (n : ℝ) * y ^ 2) / (u' : ℝ)),
    Or.inr one_ne_zero, ?_, ?_⟩
  · rw [Real.sq_sqrt hplus, mul_div_cancel₀ _ (ne_of_gt hu_r)]
  · rw [Real.sq_sqrt hminus, mul_div_cancel₀ _ (ne_of_gt hu'_r)]

/-- Hensel's lemma for odd primes `ℓ ≠ 2`: if `r² ≡ m (mod ℓ)` with `ℓ ∤ r`, then `m` is a square
in `ℤ_[ℓ]` (and hence in `ℚ_[ℓ]`). -/
theorem padicInt_sq_of_odd_prime_congr {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {m r : ℤ} (hr_ndvd : ¬ (ℓ : ℤ) ∣ r) (hcongr : (ℓ : ℤ) ∣ (r ^ 2 - m)) :
    ∃ z : ℤ_[ℓ], z ^ 2 = (m : ℤ_[ℓ]) := by
  let F : Polynomial ℤ := X ^ 2 - C m
  let a : ℤ_[ℓ] := (r : ℤ_[ℓ])
  have heval : F.aeval a = ((r ^ 2 - m : ℤ) : ℤ_[ℓ]) := by
    simp [F, a]
  have hderiv : F.derivative.aeval a = ((2 * r : ℤ) : ℤ_[ℓ]) := by
    have hd : F.derivative = C 2 * X := by
      dsimp only [F]
      rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow]
      simp
    rw [hd]
    simp [a, map_ofNat]
  have hnorm_eval : ‖F.aeval a‖ < 1 := by
    rw [heval]
    exact (PadicInt.norm_int_lt_one_iff_dvd (r ^ 2 - m)).mpr hcongr
  have hndvd_2r : ¬ (ℓ : ℤ) ∣ 2 * r := by
    intro hd
    have hprime_z : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ.out
    rcases hprime_z.dvd_or_dvd hd with h2 | hr
    · have h2_nat : ℓ ∣ 2 := Int.ofNat_dvd.mp h2
      rcases (Nat.dvd_prime Nat.prime_two).mp h2_nat with h1 | h2eq
      · exact hℓ.out.ne_one h1
      · exact hodd h2eq
    · exact hr_ndvd hr
  have hnorm_deriv : ‖F.derivative.aeval a‖ = 1 := by
    rw [hderiv]
    have hnot_lt : ¬ ‖((2 * r : ℤ) : ℤ_[ℓ])‖ < 1 :=
      fun hlt ↦ hndvd_2r ((PadicInt.norm_int_lt_one_iff_dvd (2 * r)).mp hlt)
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnot_lt)
  have hhensel : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hnorm_deriv, one_pow]
    exact hnorm_eval
  rcases hensels_lemma hhensel with ⟨z, hz, _, _, _⟩
  refine ⟨z, ?_⟩
  have hsub : z ^ 2 - (m : ℤ_[ℓ]) = 0 := by simpa [F] using hz
  exact sub_eq_zero.mp hsub

/-- Hensel's lemma at `ℓ = 2`: every integer `m ≡ 1 (mod 8)` is a square in `ℤ_[2]`. -/
theorem padicInt_two_sq_of_mod_eight_eq_one {m : ℤ} (hm : m % 8 = 1) :
    ∃ z : ℤ_[2], z ^ 2 = (m : ℤ_[2]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k : ℤ := (m - 1) / 8
  have hm_eq : m = 1 + 8 * k := by
    dsimp only [k]
    omega
  let F : Polynomial ℤ := X ^ 2 + X - C (2 * k)
  let a : ℤ_[2] := 0
  have heval : F.aeval a = ((-2 * k : ℤ) : ℤ_[2]) := by
    simp [F, a, map_ofNat]
  have hderiv : F.derivative.aeval a = (1 : ℤ_[2]) := by
    have hd : F.derivative = C 2 * X + 1 := by
      dsimp only [F]
      rw [derivative_sub, derivative_add, derivative_X_pow, derivative_X, derivative_C, sub_zero]
      simp
    rw [hd]
    simp [a, map_ofNat]
  have hnorm_eval : ‖F.aeval a‖ < 1 := by
    rw [heval]
    exact (PadicInt.norm_int_lt_one_iff_dvd (-2 * k)).mpr ⟨-k, by ring⟩
  have hhensel : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hderiv, norm_one, one_pow]
    exact hnorm_eval
  rcases hensels_lemma hhensel with ⟨t, ht, _, _, _⟩
  have ht_eq : t ^ 2 + t = ((2 * k : ℤ) : ℤ_[2]) := by
    have hsub : t ^ 2 + t - ((2 * k : ℤ) : ℤ_[2]) = 0 := by simpa [F, map_ofNat] using ht
    exact sub_eq_zero.mp hsub
  refine ⟨1 + 2 * t, ?_⟩
  have hcalc : (1 + 2 * t) ^ 2 = 1 + 4 * (t ^ 2 + t) := by ring
  rw [hcalc, ht_eq, hm_eq]
  push_cast
  ring

/-- Lift any nonzero square in `ZMod ℓ` (`ℓ ≠ 2` prime) to a square in `ℚ_[ℓ]`. -/
theorem padic_sq_of_zmod_isSquare {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {m : ℤ} (hm_nz : (m : ZMod ℓ) ≠ 0) (hm_sq : IsSquare (m : ZMod ℓ)) :
    ∃ z : ℚ_[ℓ], z ≠ 0 ∧ z ^ 2 = (m : ℚ_[ℓ]) := by
  rcases hm_sq with ⟨r₀, hr₀⟩
  have hr₀_nz : r₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hr₀
    exact hm_nz hr₀
  let r : ℤ := (r₀.val : ℤ)
  have hr_cast : (r : ZMod ℓ) = r₀ := by
    dsimp only [r]
    simp
  have hr_ndvd : ¬ (ℓ : ℤ) ∣ r := by
    intro hd
    have hzero : (r : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd r ℓ).mpr hd
    rw [hr_cast] at hzero
    exact hr₀_nz hzero
  have hcongr : (ℓ : ℤ) ∣ (r ^ 2 - m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hr_cast, sq, ← hr₀, sub_self]
  rcases padicInt_sq_of_odd_prime_congr hodd hr_ndvd hcongr with ⟨z, hz⟩
  have hmq_nz : (m : ℚ_[ℓ]) ≠ 0 := by
    intro h0
    have hm_zero : m = 0 := Int.cast_eq_zero.mp h0
    rw [hm_zero, Int.cast_zero] at hm_nz
    exact hm_nz rfl
  refine ⟨(z : ℚ_[ℓ]), ?_, ?_⟩
  · intro hz0
    have : (z : ℚ_[ℓ]) ^ 2 = 0 := by rw [hz0]; ring
    have hcast : ((z ^ 2 : ℤ_[ℓ]) : ℚ_[ℓ]) = (m : ℚ_[ℓ]) := by
      rw [hz]
      simp
    rw [PadicInt.coe_pow] at hcast
    exact hmq_nz (hcast.symm.trans this)
  · have hcast : ((z ^ 2 : ℤ_[ℓ]) : ℚ_[ℓ]) = (m : ℚ_[ℓ]) := by
      rw [hz]
      simp
    rwa [PadicInt.coe_pow] at hcast

/-- Conic parametrization reducing diagonal `P x² ± q y² = z², w²` in `ℚ_[ℓ]` to the diagonal
Fermat quartic `P x² = 4 q² u⁴ + v⁴` with `x ≠ 0`. -/
private theorem padicTorsorSoluble_diag_of_fermat_quartic {P q : ℤ}
    {ℓ : ℕ} [Fact ℓ.Prime] {x u v : ℚ_[ℓ]} (hx : x ≠ 0)
    (hfq : (P : ℚ_[ℓ]) * x ^ 2 = 4 * (q : ℚ_[ℓ]) ^ 2 * u ^ 4 + v ^ 4) :
    PadicTorsorSoluble (P * q) P P ℓ := by
  let y : ℚ_[ℓ] := 2 * u * v
  let z : ℚ_[ℓ] := 2 * (q : ℚ_[ℓ]) * u ^ 2 + v ^ 2
  let w : ℚ_[ℓ] := 2 * (q : ℚ_[ℓ]) * u ^ 2 - v ^ 2
  refine ⟨x, y, z, w, Or.inl hx, ?_, ?_⟩
  · dsimp only [y, z]
    push_cast
    linear_combination (P : ℚ_[ℓ]) * hfq
  · dsimp only [y, w]
    push_cast
    linear_combination (P : ℚ_[ℓ]) * hfq

private theorem isPrimitiveRoot_I_four : IsPrimitiveRoot Complex.I 4 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num [pow_succ, Complex.I_sq], fun l hl ↦ ?_⟩
  by_contra hndvd
  have hmod : l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
  have hpow : Complex.I ^ l = Complex.I ^ (l % 4) := by
    have hdiv : l = 4 * (l / 4) + l % 4 := (Nat.div_add_mod l 4).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul]
    have hI4 : Complex.I ^ 4 = 1 := by norm_num [pow_succ, Complex.I_sq]
    rw [hI4, one_pow, one_mul]
  rw [hpow] at hl
  rcases hmod with h1 | h2 | h3
  · rw [h1, pow_one] at hl
    have := congrArg Complex.im hl
    norm_num at this
  · rw [h2, Complex.I_sq] at hl
    have := congrArg Complex.re hl
    norm_num at this
  · rw [h3] at hl
    have hI3 : Complex.I ^ 3 = -Complex.I := by norm_num [pow_succ, Complex.I_sq]
    rw [hI3] at hl
    have := congrArg Complex.im hl
    norm_num at this

/-- Jacobi-sum character-sum existence theorem on `ZMod ℓ` for `ℓ ≡ 1 (mod 4)`, `ℓ ≥ 13`:
if `P` is a non-square in `(ZMod ℓ)ˣ` and `q ≠ 0` in `ZMod ℓ`, there exists `u : ZMod ℓ` such that
`P * (4 * q² * u⁴ + 1)` is a nonzero square in `ZMod ℓ`. -/
private theorem exists_fermat_quartic_zmod_of_mod_four_eq_one {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hmod4 : ℓ % 4 = 1) (hge13 : 13 ≤ ℓ) {P q : ZMod ℓ}
    (hP_nz : P ≠ 0) (hq_nz : q ≠ 0) (hP_nsq : ¬ IsSquare P) :
    ∃ u : ZMod ℓ, 4 * q ^ 2 * u ^ 4 + 1 ≠ 0 ∧ IsSquare (P * (4 * q ^ 2 * u ^ 4 + 1)) := by
  classical
  have hcard : Fintype.card (ZMod ℓ) = ℓ := ZMod.card ℓ
  have hdiv4 : 4 ∣ Fintype.card (ZMod ℓ) - 1 := by
    rw [hcard]
    omega
  rcases MulChar.exists_mulChar_orderOf (F := ZMod ℓ) (R := ℂ) hdiv4 isPrimitiveRoot_I_four with
    ⟨χ, hord⟩
  let φ : MulChar (ZMod ℓ) ℂ := χ ^ 2
  have hχ4 : χ ^ 4 = 1 := hord ▸ pow_orderOf_eq_one χ
  have hχ_ne : χ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    omega
  have hφ_ne : φ ≠ 1 := by
    dsimp only [φ]
    exact pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
  have hχ3_ne : χ ^ 3 ≠ 1 :=
    pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
  have hχφ_ne : χ * φ ≠ 1 := by
    have : χ * φ = χ ^ 3 := by dsimp only [φ]; ring_nf; exact (pow_succ' χ 2).symm
    -- careful: MulChar is a CommGroup, use pow_add!
    have hmul : χ * (χ ^ 2) = χ ^ 3 := by rw [← pow_succ' χ 2]
    rwa [hmul]
  have hχ3_eq_inv : χ ^ 3 = χ⁻¹ := by
    apply mul_left_cancel (a := χ)
    rw [← pow_succ', hχ4, mul_inv_cancel]
  have hφ_inv : φ⁻¹ = φ := by
    apply mul_left_cancel (a := φ)
    have hφ2 : φ * φ = 1 := by
      dsimp only [φ]
      rw [← pow_add]
      exact hχ4
    rw [mul_inv_cancel, hφ2]
  -- Generator of cyclic group (ZMod ℓ)ˣ characterizes squares and fourth powers!
  rcases IsCyclic.exists_monoid_generator (α := (ZMod ℓ)ˣ) with ⟨g, hg_gen⟩
  have hφ_g : φ (g : ZMod ℓ) = -1 := by
    have hsq1 : (φ (g : ZMod ℓ)) ^ 2 = 1 := by
      rw [← MulChar.pow_apply' φ (by norm_num), show φ ^ 2 = χ ^ 4 by dsimp [φ]; rw [← pow_mul]]
      rw [hχ4, MulChar.one_apply g.isUnit]
    rcases sq_eq_one_iff.mp hsq1 with hpos | hneg
    · exfalso
      apply hφ_ne
      rw [MulChar.eq_one_iff]
      intro u
      rcases hg_gen u with ⟨k, rfl⟩
      rw [Units.val_pow_eq_pow_val, map_pow, hpos, one_pow]
    · exact hneg
  have hφ_unit_iff : ∀ u : (ZMod ℓ)ˣ,
      (IsSquare (u : ZMod ℓ) ↔ φ (u : ZMod ℓ) = 1) ∧
      (¬ IsSquare (u : ZMod ℓ) ↔ φ (u : ZMod ℓ) = -1) := by
    intro u
    rcases hg_gen u with ⟨k, hk⟩
    have hval : φ (u : ZMod ℓ) = (-1 : ℂ) ^ k := by
      rw [← hk, Units.val_pow_eq_pow_val, map_pow, hφ_g]
    have hsq_even : IsSquare (u : ZMod ℓ) ↔ Even k := by
      constructor
      · rintro ⟨y, hy⟩
        have hy_nz : y ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hy; exact Units.ne_zero u hy
        rcases hg_gen (Units.mk0 y hy_nz) with ⟨m, hm⟩
        have hpow_eq : φ (u : ZMod ℓ) = 1 := by
          rw [hy, map_mul, ← Units.val_mk0 hy_nz, ← hm, Units.val_pow_eq_pow_val,
            map_pow, hφ_g, ← pow_add, Even.neg_one_pow ⟨m, rfl⟩]
        rw [hval] at hpow_eq
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        rw [Odd.neg_one_pow hodd] at hpow_eq
        norm_num at hpow_eq
      · rintro ⟨m, rfl⟩
        dsimp only at hk
        refine ⟨((g ^ m : (ZMod ℓ)ˣ) : ZMod ℓ), ?_⟩
        rw [← hk, pow_add, Units.val_mul]
    constructor
    · rw [hsq_even, hval]
      constructor
      · intro hev; exact Even.neg_one_pow hev
      · intro h1
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        rw [Odd.neg_one_pow hodd] at h1
        norm_num at h1
    · rw [hsq_even, hval]
      constructor
      · intro hnev
        rw [Nat.not_even_iff_odd] at hnev
        exact Odd.neg_one_pow hnev
      · intro hm1 hev
        rw [Even.neg_one_pow hev] at hm1
        norm_num at hm1
  have hφ_P : φ P = -1 := ((hφ_unit_iff (Units.mk0 P hP_nz)).2).mp hP_nsq
  -- Suppose for contradiction no u gives IsSquare (P * (4 * q^2 * u^4 + 1)) with 4*q^2*u^4 + 1 ≠ 0!
  by_contra hno
  push Not at hno
  -- Then for every u : ZMod ℓ, either 4*q^2*u^4 + 1 = 0 or φ (4*q^2*u^4 + 1) = 1!
  have hφ_quartic_nonneg : ∀ u : ZMod ℓ,
      4 * q ^ 2 * u ^ 4 + 1 = 0 ∨ φ (4 * q ^ 2 * u ^ 4 + 1) = 1 := by
    intro u
    by_cases h0 : 4 * q ^ 2 * u ^ 4 + 1 = 0
    · exact Or.inl h0
    · right
      by_contra hne1
      have hnsq_val : ¬ IsSquare (4 * q ^ 2 * u ^ 4 + 1) :=
        fun hsq ↦ hne1 (((hφ_unit_iff (Units.mk0 _ h0)).1).mp hsq)
      have hφ_val : φ (4 * q ^ 2 * u ^ 4 + 1) = -1 :=
        (((hφ_unit_iff (Units.mk0 _ h0)).2).mp hnsq_val)
      have hφ_prod : φ (P * (4 * q ^ 2 * u ^ 4 + 1)) = 1 := by
        rw [map_mul, hφ_P, hφ_val]
        ring
      have hprod_nz : P * (4 * q ^ 2 * u ^ 4 + 1) ≠ 0 := mul_ne_zero hP_nz h0
      have hsq_prod : IsSquare (P * (4 * q ^ 2 * u ^ 4 + 1)) :=
        (((hφ_unit_iff (Units.mk0 _ hprod_nz)).1).mpr hφ_prod)
      exact hno u h0 hsq_prod
  -- Set a = -4 * q^2 ≠ 0 and c₀ = a⁻¹!
  have hfour_nz : (4 : ZMod ℓ) ≠ 0 := by
    intro h4
    have hd : ℓ ∣ 4 := (ZMod.natCast_eq_zero_iff 4 ℓ).mp (by simpa using h4)
    have hle : ℓ ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    omega
  let a : ZMod ℓ := -(4 * q ^ 2)
  have ha_nz : a ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hfour_nz (pow_ne_zero 2 hq_nz))
  let c₀ : ZMod ℓ := a⁻¹
  have hc₀_nz : c₀ ≠ 0 := inv_ne_zero ha_nz
  -- Evaluate the indicator sum S = ∑ x : ZMod ℓ, (1 + χ(c₀ x) + φ(c₀ x) + χ³(c₀ x)) * φ(1 - x)
  let term : ZMod ℓ → ℂ := fun x ↦
    (1 + χ (c₀ * x) + φ (c₀ * x) + (χ ^ 3) (c₀ * x)) * φ (1 - x)
  have hS_jacobi : ∑ x : ZMod ℓ, term x =
      χ c₀ * jacobiSum χ φ + φ c₀ * jacobiSum φ φ + (χ ^ 3) c₀ * jacobiSum (χ ^ 3) φ := by
    have hsplit : ∀ x : ZMod ℓ, term x =
        φ (1 - x) + χ c₀ * (χ x * φ (1 - x)) +
          φ c₀ * (φ x * φ (1 - x)) + (χ ^ 3) c₀ * ((χ ^ 3) x * φ (1 - x)) := by
      intro x
      dsimp only [term]
      rw [map_mul, map_mul, map_mul]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_φ : ∑ x : ZMod ℓ, φ (1 - x) = 0 := by
      have hcomp := Equiv.sum_comp (Equiv.subLeft (1 : ZMod ℓ)) φ
      simpa only [Equiv.subLeft_apply] using hcomp.trans (MulChar.sum_eq_zero_of_ne_one hφ_ne)
    rw [hsum_φ, zero_add]
    rfl
  -- Norm upper bound: ‖∑ x, term x‖ ≤ 2 * √ℓ + 1!
  have hchar_ne : ringChar ℂ ≠ ringChar (ZMod ℓ) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact ne_of_lt hℓ.out.pos
  have hJ1_norm : ‖jacobiSum χ φ‖ = Real.sqrt (ℓ : ℝ) := by
    have hprod := jacobiSum_mul_jacobiSum_inv hchar_ne hχ_ne hφ_ne hχφ_ne
    rw [hcard, ← MulChar.star_eq_inv χ, ← MulChar.star_eq_inv φ] at hprod
    have hstar_J : jacobiSum (star χ) (star φ) = star (jacobiSum χ φ) := by
      rw [jacobiSum, jacobiSum, star_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [MulChar.star_apply, MulChar.star_apply, star_mul']
    rw [hstar_J] at hprod
    have hnorm_sq : (‖jacobiSum χ φ‖ : ℂ) ^ 2 = (ℓ : ℂ) := by
      rw [← Complex.mul_conj', ← Complex.star_def]
      exact hprod
    have hreal_sq : ‖jacobiSum χ φ‖ ^ 2 = (ℓ : ℝ) := by exact_mod_cast hnorm_sq
    rw [← Real.sqrt_sq (norm_nonneg _), hreal_sq]
  have hJ2_val : jacobiSum φ φ = -1 := by
    have hinv := jacobiSum_nontrivial_inv hφ_ne
    rw [hφ_inv] at hinv
    have hneg1_sq : IsSquare (-1 : ZMod ℓ) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have hneg1_nz : (-1 : ZMod ℓ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hφ_neg1 : φ (-1 : ZMod ℓ) = 1 :=
      ((hφ_unit_iff (Units.mk0 (-1) hneg1_nz)).1).mp hneg1_sq
    rw [hφ_neg1] at hinv
    exact hinv
  have hJ3_norm : ‖jacobiSum (χ ^ 3) φ‖ = Real.sqrt (ℓ : ℝ) := by
    have hχ3_star : χ ^ 3 = star χ := by rw [hχ3_eq_inv, MulChar.star_eq_inv]
    have hφ_star : φ = star φ := by rw [MulChar.star_eq_inv, hφ_inv]
    have hJ3_conj : jacobiSum (χ ^ 3) φ = star (jacobiSum χ φ) := by
      conv_lhs => rw [hχ3_star, hφ_star]
      rw [jacobiSum, jacobiSum, star_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [MulChar.star_apply, MulChar.star_apply, star_mul']
    rw [hJ3_conj, norm_star, hJ1_norm]
  have hχ_c0_norm : ‖χ c₀‖ = 1 := by
    have hpow4 : (χ c₀) ^ 4 = 1 := by
      rw [← MulChar.pow_apply' χ (by norm_num), hχ4, MulChar.one_apply (IsUnit.mk0 c₀ hc₀_nz)]
    have hnorm4 : ‖χ c₀‖ ^ 4 = 1 := by rw [← norm_pow, hpow4, norm_one]
    nlinarith [norm_nonneg (χ c₀), sq_nonneg (‖χ c₀‖ ^ 2 - 1)]
  have hφ_c0_norm : ‖φ c₀‖ = 1 := by
    dsimp only [φ]
    rw [MulChar.pow_apply' χ (by norm_num), norm_pow, hχ_c0_norm, one_pow]
  have hχ3_c0_norm : ‖(χ ^ 3) c₀‖ = 1 := by
    rw [MulChar.pow_apply' χ (by norm_num), norm_pow, hχ_c0_norm, one_pow]
  have hupper : ‖∑ x : ZMod ℓ, term x‖ ≤ 2 * Real.sqrt (ℓ : ℝ) + 1 := by
    rw [hS_jacobi]
    calc
      ‖χ c₀ * jacobiSum χ φ + φ c₀ * jacobiSum φ φ + (χ ^ 3) c₀ * jacobiSum (χ ^ 3) φ‖
        ≤ ‖χ c₀ * jacobiSum χ φ + φ c₀ * jacobiSum φ φ‖ +
            ‖(χ ^ 3) c₀ * jacobiSum (χ ^ 3) φ‖ := norm_add_le _ _
      _ ≤ ‖χ c₀ * jacobiSum χ φ‖ + ‖φ c₀ * jacobiSum φ φ‖ +
            ‖(χ ^ 3) c₀ * jacobiSum (χ ^ 3) φ‖ := by
          linarith [norm_add_le (χ c₀ * jacobiSum χ φ) (φ c₀ * jacobiSum φ φ)]
      _ = 2 * Real.sqrt (ℓ : ℝ) + 1 := by
          rw [norm_mul, norm_mul, norm_mul, hχ_c0_norm, hφ_c0_norm, hχ3_c0_norm,
            hJ1_norm, hJ3_norm, hJ2_val, norm_neg, norm_one]
          ring
  -- Now prove real lower bound: every term x is a nonnegative real integer (0, 1, or 4),
  -- and at least (ℓ - 5) / 4 distinct elements x ≠ 0, 1 contribute 4!
  have hχ_g_ne1 : χ (g : ZMod ℓ) ≠ 1 := by
    intro h1
    have : φ (g : ZMod ℓ) = 1 := by
      dsimp only [φ]
      rw [MulChar.pow_apply' χ (by norm_num), h1, one_pow]
    rw [hφ_g] at this
    norm_num at this
  have hterm_nonneg : ∀ x : ZMod ℓ, 0 ≤ (term x).re ∧ (term x).im = 0 := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : χ (0 : ZMod ℓ) = 0 := χ.map_zero
      have hφ0 : φ (0 : ZMod ℓ) = 0 := φ.map_zero
      have hχ30 : (χ ^ 3) (0 : ZMod ℓ) = 0 := (χ ^ 3).map_zero
      have hφ1 : φ (1 : ZMod ℓ) = 1 := φ.map_one
      dsimp only [term]
      rw [mul_zero, sub_zero, h0, hφ0, hχ30, hφ1]
      norm_num
    · have hcx_nz : c₀ * x ≠ 0 := mul_ne_zero hc₀_nz hx0
      rcases hg_gen (Units.mk0 (c₀ * x) hcx_nz) with ⟨k, hk⟩
      by_cases h4k : 4 ∣ k
      · rcases h4k with ⟨m, rfl⟩
        dsimp only at hk
        let u_unit : (ZMod ℓ)ˣ := g ^ m
        have hcx_u4 : c₀ * x = (u_unit : ZMod ℓ) ^ 4 := by
          have := congrArg Units.val hk
          dsimp only [u_unit]
          rw [mul_comm 4 m, pow_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at this
          exact this.symm
        have hx_eq : x = -(4 * q ^ 2 * (u_unit : ZMod ℓ) ^ 4) := by
          have : a * (c₀ * x) = a * (u_unit : ZMod ℓ) ^ 4 := congrArg (a * ·) hcx_u4
          have hac : a * c₀ = 1 := mul_inv_cancel₀ ha_nz
          rw [← mul_assoc, hac, one_mul] at this
          dsimp only [a] at this
          linear_combination this
        have h1mx : 1 - x = 4 * q ^ 2 * (u_unit : ZMod ℓ) ^ 4 + 1 := by
          rw [hx_eq]; ring
        have hsum4 : 1 + χ (c₀ * x) + φ (c₀ * x) + (χ ^ 3) (c₀ * x) = 4 := by
          have hχ_u4 : χ ((u_unit : ZMod ℓ) ^ 4) = 1 := by
            rw [map_pow, ← MulChar.pow_apply' χ (by norm_num), hχ4,
              MulChar.one_apply u_unit.isUnit]
          have hφ_u4 : φ ((u_unit : ZMod ℓ) ^ 4) = 1 := by
            dsimp only [φ]
            rw [MulChar.pow_apply' χ (by norm_num), hχ_u4, one_pow]
          have hχ3_u4 : (χ ^ 3) ((u_unit : ZMod ℓ) ^ 4) = 1 := by
            rw [MulChar.pow_apply' χ (by norm_num), hχ_u4, one_pow]
          rw [hcx_u4, hχ_u4, hφ_u4, hχ3_u4]
          norm_num
        dsimp only [term]
        rw [hsum4, h1mx]
        rcases hφ_quartic_nonneg (u_unit : ZMod ℓ) with hzero | hone
        · rw [hzero, φ.map_zero, mul_zero]
          norm_num
        · rw [hone, mul_one]
          norm_num
      · -- 4 ∤ k: 1 + z + z^2 + z^3 = 0 where z = χ(c₀ x)!
        have hz_ne1 : χ (c₀ * x) ≠ 1 := by
          have hval : χ (c₀ * x) = (χ (g : ZMod ℓ)) ^ k := by
            have := congrArg Units.val hk
            simp only [Units.val_mk0] at this
            rw [← this, Units.val_pow_eq_pow_val, map_pow]
          rw [hval]
          intro h1
          have hχg2 : (χ (g : ZMod ℓ)) ^ 2 = -1 := by
            rw [← MulChar.pow_apply' χ (by norm_num)]
            exact hφ_g
          have hχg4 : (χ (g : ZMod ℓ)) ^ 4 = 1 := by
            have : (χ (g : ZMod ℓ)) ^ 4 = ((χ (g : ZMod ℓ)) ^ 2) ^ 2 := by ring
            rw [this, hχg2]; ring
          have hmod_k : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
          have hpow_k : (χ (g : ZMod ℓ)) ^ k = (χ (g : ZMod ℓ)) ^ (k % 4) := by
            conv_lhs => rw [(Nat.div_add_mod k 4).symm]
            rw [pow_add, pow_mul, hχg4, one_pow, one_mul]
          rw [hpow_k] at h1
          rcases hmod_k with hk1 | hk2 | hk3
          · rw [hk1, pow_one] at h1; exact hχ_g_ne1 h1
          · rw [hk2, hχg2] at h1; norm_num at h1
          · rw [hk3, pow_succ, hχg2] at h1
            have : χ (g : ZMod ℓ) = -1 := by linear_combination -h1
            have hsq_pos : (χ (g : ZMod ℓ)) ^ 2 = 1 := by rw [this]; ring
            rw [hχg2] at hsq_pos; norm_num at hsq_pos
        have hgeom : 1 + χ (c₀ * x) + φ (c₀ * x) + (χ ^ 3) (c₀ * x) = 0 := by
          dsimp only [φ]
          rw [MulChar.pow_apply' χ (by norm_num), MulChar.pow_apply' χ (by norm_num)]
          have h4 : (χ (c₀ * x)) ^ 4 = 1 := by
            rw [← MulChar.pow_apply' χ (by norm_num), hχ4,
              MulChar.one_apply (IsUnit.mk0 _ hcx_nz)]
          have hfac : (1 - χ (c₀ * x)) *
              (1 + χ (c₀ * x) + (χ (c₀ * x)) ^ 2 + (χ (c₀ * x)) ^ 3) = 0 := by
            calc
              (1 - χ (c₀ * x)) * (1 + χ (c₀ * x) + (χ (c₀ * x)) ^ 2 + (χ (c₀ * x)) ^ 3)
                = 1 - (χ (c₀ * x)) ^ 4 := by ring
              _ = 0 := by rw [h4, sub_self]
          exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hz_ne1.symm)
        dsimp only [term]
        rw [hgeom, zero_mul]
        norm_num
  -- Exhibit the set Q4 of (ℓ - 1) / 4 fourth-power points x_m = a * (g^(4*m))!
  let m_cnt : ℕ := (ℓ - 1) / 4
  have hm_cnt : 4 * m_cnt = ℓ - 1 := by dsimp only [m_cnt]; omega
  have hord_g : orderOf g = ℓ - 1 := by
    have hcard_u : Nat.card (ZMod ℓ)ˣ = ℓ - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hℓ.out]
    rw [← hcard_u]
    exact orderOf_eq_card_of_forall_mem_zpowers fun u ↦ by
      rcases hg_gen u with ⟨k, hk⟩
      dsimp only at hk
      exact ⟨(k : ℤ), hk ▸ zpow_natCast g k⟩
  let f_pt : Fin m_cnt → ZMod ℓ := fun m ↦ a * ((g ^ (4 * m.1) : (ZMod ℓ)ˣ) : ZMod ℓ)
  have hf_inj : Function.Injective f_pt := by
    intro m₁ m₂ hfeq
    have hval_eq : ((g ^ (4 * m₁.1) : (ZMod ℓ)ˣ) : ZMod ℓ) =
        ((g ^ (4 * m₂.1) : (ZMod ℓ)ˣ) : ZMod ℓ) := mul_left_cancel₀ ha_nz hfeq
    have hu_eq : g ^ (4 * m₁.1) = g ^ (4 * m₂.1) := Units.ext hval_eq
    have hlt1 : 4 * m₁.1 < orderOf g := by rw [hord_g]; omega
    have hlt2 : 4 * m₂.1 < orderOf g := by rw [hord_g]; omega
    have h4eq : 4 * m₁.1 = 4 * m₂.1 :=
      pow_injOn_Iio_orderOf hlt1 hlt2 hu_eq
    exact Fin.ext (by omega)
  let S4 : Finset (ZMod ℓ) := Finset.univ.image f_pt
  have hS4_card : S4.card = m_cnt := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have h0_not_mem_S4 : (0 : ZMod ℓ) ∉ S4 := by
    simp only [S4, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨m, hm0⟩
    exact mul_ne_zero ha_nz (Units.ne_zero _) hm0
  let S4' : Finset (ZMod ℓ) := S4.erase 1
  have hS4'_card : m_cnt - 1 ≤ S4'.card := by
    dsimp only [S4']
    by_cases h1mem : (1 : ZMod ℓ) ∈ S4
    · rw [Finset.card_erase_of_mem h1mem, hS4_card]
    · rw [Finset.erase_eq_of_notMem h1mem, hS4_card]
      omega
  have hterm_on_S4' : ∀ x ∈ S4', (term x).re = 4 := by
    intro x hx
    have hx_ne1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
    have hx_S4 : x ∈ S4 := (Finset.mem_erase.mp hx).2
    simp only [S4, Finset.mem_image, Finset.mem_univ, true_and] at hx_S4
    rcases hx_S4 with ⟨m, rfl⟩
    let u_m : (ZMod ℓ)ˣ := g ^ m.1
    have hcx_eq : c₀ * f_pt m = (u_m : ZMod ℓ) ^ 4 := by
      dsimp only [f_pt, u_m]
      have hac : c₀ * a = 1 := inv_mul_cancel₀ ha_nz
      rw [← mul_assoc, hac, one_mul, mul_comm 4 m.1, pow_mul,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    have hsum4 : 1 + χ (c₀ * f_pt m) + φ (c₀ * f_pt m) + (χ ^ 3) (c₀ * f_pt m) = 4 := by
      have hχ_u4 : χ ((u_m : ZMod ℓ) ^ 4) = 1 := by
        rw [map_pow, ← MulChar.pow_apply' χ (by norm_num), hχ4, MulChar.one_apply u_m.isUnit]
      have hφ_u4 : φ ((u_m : ZMod ℓ) ^ 4) = 1 := by
        dsimp only [φ]; rw [MulChar.pow_apply' χ (by norm_num), hχ_u4, one_pow]
      have hχ3_u4 : (χ ^ 3) ((u_m : ZMod ℓ) ^ 4) = 1 := by
        rw [MulChar.pow_apply' χ (by norm_num), hχ_u4, one_pow]
      rw [hcx_eq, hχ_u4, hφ_u4, hχ3_u4]
      norm_num
    have h1mx : 1 - f_pt m = 4 * q ^ 2 * (u_m : ZMod ℓ) ^ 4 + 1 := by
      dsimp only [f_pt, a, u_m]
      rw [mul_comm 4 m.1, pow_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      ring
    have h1mx_nz : 4 * q ^ 2 * (u_m : ZMod ℓ) ^ 4 + 1 ≠ 0 := by
      rw [← h1mx]
      exact sub_ne_zero.mpr hx_ne1.symm
    have hφ1 : φ (1 - f_pt m) = 1 := by
      rw [h1mx]
      exact (hφ_quartic_nonneg (u_m : ZMod ℓ)).resolve_left h1mx_nz
    dsimp only [term]
    rw [hsum4, hφ1, mul_one]
    norm_num
  have hterm_zero : (term 0).re = 1 := by
    dsimp only [term]
    rw [mul_zero, sub_zero, χ.map_zero, φ.map_zero, (χ ^ 3).map_zero, φ.map_one]
    norm_num
  have h0_not_mem_S4' : (0 : ZMod ℓ) ∉ S4' :=
    fun h ↦ h0_not_mem_S4 (Finset.mem_of_mem_erase h)
  have hlower_re : ((ℓ - 4 : ℕ) : ℝ) ≤ (∑ x : ZMod ℓ, term x).re := by
    rw [Complex.re_sum]
    have hsub : insert (0 : ZMod ℓ) S4' ⊆ Finset.univ := Finset.subset_univ _
    have hle_sum : ∑ x ∈ insert (0 : ZMod ℓ) S4', (term x).re ≤
        ∑ x : ZMod ℓ, (term x).re :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ (hterm_nonneg x).1
    rw [Finset.sum_insert h0_not_mem_S4', hterm_zero,
      Finset.sum_congr rfl (fun x hx ↦ hterm_on_S4' x hx),
      Finset.sum_const, nsmul_eq_mul] at hle_sum
    have hcard_ineq : ((ℓ - 4 : ℕ) : ℝ) ≤ 1 + (S4'.card : ℝ) * 4 := by
      have hnat : ℓ - 4 ≤ 1 + S4'.card * 4 := by omega
      exact_mod_cast hnat
    linarith
  have hre_le_norm : (∑ x : ZMod ℓ, term x).re ≤ ‖∑ x : ZMod ℓ, term x‖ :=
    Complex.re_le_norm _
  have hineq : ((ℓ - 4 : ℕ) : ℝ) ≤ 2 * Real.sqrt (ℓ : ℝ) + 1 :=
    le_trans hlower_re (le_trans hre_le_norm hupper)
  have hsub5 : (ℓ : ℝ) - 5 ≤ 2 * Real.sqrt (ℓ : ℝ) := by
    have hcast4 : ((ℓ - 4 : ℕ) : ℝ) = (ℓ : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    linarith
  have hsq_ineq : ((ℓ : ℝ) - 5) ^ 2 ≤ (2 * Real.sqrt (ℓ : ℝ)) ^ 2 := by
    have hpos5 : 0 ≤ (ℓ : ℝ) - 5 := by
      have : (13 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hge13
      linarith
    nlinarith [Real.sqrt_nonneg (ℓ : ℝ)]
  have hrhs_sq : (2 * Real.sqrt (ℓ : ℝ)) ^ 2 = 4 * (ℓ : ℝ) := by
    calc
      (2 * Real.sqrt (ℓ : ℝ)) ^ 2 = 4 * (Real.sqrt (ℓ : ℝ)) ^ 2 := by ring
      _ = 4 * (ℓ : ℝ) := by rw [Real.sq_sqrt (by positivity)]
  rw [hrhs_sq] at hsq_ineq
  have hge13_r : (13 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hge13
  nlinarith [sq_nonneg ((ℓ : ℝ) - 13)]

/-- Pigeonhole sum-of-two-squares lemma over `ZMod ℓ` (`ℓ ≠ 2` prime): every element `P : ZMod ℓ`
is a sum `a² + b²` in `ZMod ℓ`. -/
private theorem exists_sum_two_squares_zmod {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    (P : ZMod ℓ) : ∃ a b : ZMod ℓ, a ^ 2 + b ^ 2 = P := by
  classical
  have h2_nz : (2 : ZMod ℓ) ≠ 0 := by
    intro h2
    have hd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h2)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2eq
    · exact hℓ.out.ne_one h1
    · exact hodd h2eq
  let S₁ : Finset (ZMod ℓ) := Finset.univ.image (fun a : ZMod ℓ ↦ a ^ 2)
  let S₂ : Finset (ZMod ℓ) := Finset.univ.image (fun b : ZMod ℓ ↦ P - b ^ 2)
  -- Show ℓ + 1 ≤ 2 * S₁.card because each value in S₁ has at most 2 preimages
  have hcard_S₁ : ℓ + 1 ≤ 2 * S₁.card := by
    have hsum : (Finset.univ : Finset (ZMod ℓ)).card =
        ∑ y ∈ S₁, ((Finset.univ : Finset (ZMod ℓ)).filter (fun a ↦ a ^ 2 = y)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext a
        simp [S₁]
      · intro y₁ _ y₂ _ hne s hs₁ hs₂ x hx
        have h1 := (Finset.mem_filter.mp (hs₁ hx)).2
        have h2 := (Finset.mem_filter.mp (hs₂ hx)).2
        exact (hne (h1.symm.trans h2)).elim
    have h0_mem : (0 : ZMod ℓ) ∈ S₁ := by
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨0, by ring⟩
    have h0_card : ((Finset.univ : Finset (ZMod ℓ)).filter
        (fun a : ZMod ℓ ↦ a ^ 2 = 0)).card = 1 := by
      have hset : (Finset.univ : Finset (ZMod ℓ)).filter (fun a : ZMod ℓ ↦ a ^ 2 = 0) = {0} := by
        ext a
        simp
      rw [hset, Finset.card_singleton]
    have hle_two : ∀ y ∈ S₁.erase 0,
        ((Finset.univ : Finset (ZMod ℓ)).filter (fun a : ZMod ℓ ↦ a ^ 2 = y)).card ≤ 2 := by
      intro y hy
      have hy_S₁ : y ∈ S₁ := Finset.mem_of_mem_erase hy
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hy_S₁
      rcases hy_S₁ with ⟨r, rfl⟩
      have hsub : (Finset.univ : Finset (ZMod ℓ)).filter (fun a : ZMod ℓ ↦ a ^ 2 = r ^ 2) ⊆
          {r, -r} := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp ha
      exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le r {-r})
    rw [Finset.card_univ, ZMod.card ℓ, ← Finset.sum_erase_add _ _ h0_mem, h0_card] at hsum
    have hbound : ∑ y ∈ S₁.erase 0,
        ((Finset.univ : Finset (ZMod ℓ)).filter (fun a : ZMod ℓ ↦ a ^ 2 = y)).card ≤
        (S₁.erase 0).card * 2 := by
      calc
        ∑ y ∈ S₁.erase 0,
            ((Finset.univ : Finset (ZMod ℓ)).filter (fun a : ZMod ℓ ↦ a ^ 2 = y)).card
          ≤ ∑ _ ∈ S₁.erase 0, 2 := Finset.sum_le_sum hle_two
        _ = (S₁.erase 0).card * 2 := by simp
    have herase : (S₁.erase 0).card = S₁.card - 1 := Finset.card_erase_of_mem h0_mem
    have hS₁_pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
    omega
  have hcard_S₂ : S₂.card = S₁.card := by
    have hbij : S₂ = S₁.image (fun y ↦ P - y) := by
      ext z
      simp [S₁, S₂]
    rw [hbij, Finset.card_image_of_injective]
    intro y₁ y₂ h
    linear_combination -h
  have hnot_disj : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hunion := Finset.card_union_of_disjoint hdisj
    have hle_univ : (S₁ ∪ S₂).card ≤ Fintype.card (ZMod ℓ) := Finset.card_le_univ _
    rw [ZMod.card ℓ, hunion, hcard_S₂] at hle_univ
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨z, hz₁, hz₂⟩
  simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hz₁ hz₂
  rcases hz₁ with ⟨a, rfl⟩
  rcases hz₂ with ⟨b, hb⟩
  exact ⟨a, b, by linear_combination -hb⟩

/-- Diagonal Fermat-quartic solution over `ZMod ℓ` when `ℓ ≡ 3 (mod 4)` (`ℓ ∤ 2 P q`), using the
fourth-root map `r ↦ r^((ℓ + 1) / 4)` on squares in `ZMod ℓ`. -/
private theorem exists_fermat_quartic_zmod_of_mod_four_eq_three {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hmod4 : ℓ % 4 = 3) {P q : ZMod ℓ} (_hP_nz : P ≠ 0) (hq_nz : q ≠ 0) :
    ∃ u v : ZMod ℓ, 4 * q ^ 2 * u ^ 4 + v ^ 4 = P := by
  have hodd : ℓ ≠ 2 := by omega
  have h2_nz : (2 : ZMod ℓ) ≠ 0 := by
    intro h2
    have hd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h2)
    have : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega
  rcases exists_sum_two_squares_zmod hodd P with ⟨a, b, hab⟩
  let r : ZMod ℓ := (2 * q)⁻¹ * a
  let s : ZMod ℓ := b
  let e : ℕ := (ℓ + 1) / 4
  have he : 4 * e = ℓ + 1 := by dsimp only [e]; omega
  refine ⟨r ^ e, s ^ e, ?_⟩
  have hr4 : (r ^ e) ^ 4 = r ^ 2 := by
    rw [← pow_mul, mul_comm e 4, he, pow_succ, ZMod.pow_card, sq]
  have hs4 : (s ^ e) ^ 4 = s ^ 2 := by
    rw [← pow_mul, mul_comm e 4, he, pow_succ, ZMod.pow_card, sq]
  rw [hr4, hs4]
  dsimp only [r, s]
  have h2q_nz : (2 * q : ZMod ℓ) ≠ 0 := mul_ne_zero h2_nz hq_nz
  have h4q : 4 * q ^ 2 * ((2 * q)⁻¹ * a) ^ 2 = a ^ 2 := by
    have : 4 * q ^ 2 * ((2 * q)⁻¹ * a) ^ 2 = ((2 * q) * (2 * q)⁻¹) ^ 2 * a ^ 2 := by ring
    rw [this, mul_inv_cancel₀ h2q_nz, one_pow, one_mul]
  rw [h4q, hab]

private theorem zmod_five_nsq_mul_sq :
    ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → ¬ IsSquare a → ¬ IsSquare b → IsSquare (a * b) := by
  decide

private theorem zmod_five_two_mul_nsq_sq :
    ∀ b : ZMod 5, b ≠ 0 → ¬ IsSquare b → IsSquare ((2 : ZMod 5) * b) := by
  decide

private theorem zmod_five_neg_one_sq : IsSquare (-1 : ZMod 5) := ⟨2, by decide⟩

private theorem zmod_five_two_nz : ((2 : ℤ) : ZMod 5) ≠ 0 := by decide

/-- Direct `ℚ_[5]` solubility of the diagonal two-covering `(P, P)` for `5 ∤ P q`. -/
private theorem padicTorsorSoluble_diag_five {P q : ℤ}
    (hP_nz : (P : ZMod 5) ≠ 0) (hq_nz : (q : ZMod 5) ≠ 0) :
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    PadicTorsorSoluble (P * q) P P 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases hP_sq : IsSquare (P : ZMod 5)
  · rcases padic_sq_of_zmod_isSquare (ℓ := 5) (by norm_num) hP_nz hP_sq with ⟨z, _, hz⟩
    refine ⟨1, 0, z, z, Or.inl one_ne_zero, ?_, ?_⟩
    · push_cast; rw [hz]; ring
    · push_cast; rw [hz]; ring
  · by_cases hq_sq : IsSquare (q : ZMod 5)
    · have hnegq_sq : IsSquare ((-q : ℤ) : ZMod 5) := by
        rw [Int.cast_neg, neg_eq_neg_one_mul]
        exact zmod_five_neg_one_sq.mul hq_sq
      have hnegq_nz : ((-q : ℤ) : ZMod 5) ≠ 0 := by
        rw [Int.cast_neg]; exact neg_ne_zero.mpr hq_nz
      rcases padic_sq_of_zmod_isSquare (ℓ := 5) (by norm_num) hq_nz hq_sq with ⟨z, _, hz⟩
      rcases padic_sq_of_zmod_isSquare (ℓ := 5) (by norm_num) hnegq_nz hnegq_sq with ⟨w, _, hw⟩
      refine ⟨0, 1, z, w, Or.inr one_ne_zero, ?_, ?_⟩
      · push_cast; rw [hz]; ring
      · push_cast at hw ⊢; rw [hw]; ring
    · have hPq_nz : ((P * q : ℤ) : ZMod 5) ≠ 0 := by
        rw [Int.cast_mul]; exact mul_ne_zero hP_nz hq_nz
      have h2q_nz : ((2 * q : ℤ) : ZMod 5) ≠ 0 := by
        rw [Int.cast_mul]; exact mul_ne_zero zmod_five_two_nz hq_nz
      have hPq_sq : IsSquare ((P * q : ℤ) : ZMod 5) := by
        rw [Int.cast_mul]
        exact zmod_five_nsq_mul_sq _ _ hP_nz hq_nz hP_sq hq_sq
      have h2q_sq : IsSquare ((2 * q : ℤ) : ZMod 5) := by
        rw [Int.cast_mul]
        exact zmod_five_two_mul_nsq_sq _ hq_nz hq_sq
      rcases padic_sq_of_zmod_isSquare (ℓ := 5) (by norm_num) hPq_nz hPq_sq with ⟨x₀, _, hx₀⟩
      rcases padic_sq_of_zmod_isSquare (ℓ := 5) (by norm_num) h2q_nz h2q_sq with ⟨z, _, hz⟩
      have hP_padic_nz : (P : ℚ_[5]) ≠ 0 := by
        intro h0
        have : P = 0 := Int.cast_eq_zero.mp h0
        rw [this, Int.cast_zero] at hP_nz
        exact hP_nz rfl
      refine ⟨x₀ / (P : ℚ_[5]), 1, z, 0, Or.inr one_ne_zero, ?_, ?_⟩
      · push_cast at hx₀ hz ⊢
        field_simp [hP_padic_nz]
        rw [hx₀, hz]
        ring
      · push_cast at hx₀ ⊢
        field_simp [hP_padic_nz]
        rw [hx₀]
        ring

/-- **Universal Everywhere Adelic (`ℝ × ∏_{ℓ prime} ℚ_[ℓ]`) Solubility of the Diagonal
Two-Covering `(P, P)`**:
For any positive integers `P, q` satisfying `P ≡ 1 (mod 8)`, such that every prime `p ∣ P` has
`p ≡ 1 (mod 4)` and `q` a nonzero quadratic residue mod `p`, and every prime `r ∣ q` is odd with
`P` a nonzero quadratic residue mod `r`, the diagonal two-covering `(P, P)` of
`congruentCurve (P * q)` is soluble over `ℝ` and in `ℚ_[ℓ]` for **every** prime `ℓ`. -/
theorem adelicTwoCoveringSoluble_diagonal_family {P q : ℤ}
    (hP_pos : 0 < P) (hq_pos : 0 < q) (hP_mod8 : P % 8 = 1)
    (hP_primes : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P →
      p % 4 = 1 ∧ (q : ZMod p) ≠ 0 ∧ IsSquare (q : ZMod p))
    (hq_primes : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ q →
      r ≠ 2 ∧ (P : ZMod r) ≠ 0 ∧ IsSquare (P : ZMod r)) :
    AdelicTwoCoveringSoluble (P * q) P P := by
  have hPq_pos : 0 < P * q := mul_pos hP_pos hq_pos
  have hP_dvd : P ∣ P * q := dvd_mul_right P q
  refine ⟨hP_pos, hP_pos, hP_dvd, hP_dvd,
    realTorsorSoluble_of_pos hPq_pos hP_pos hP_pos, ?_⟩
  intro ℓ hℓ
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    rcases padicInt_two_sq_of_mod_eight_eq_one hP_mod8 with ⟨z₀, hz₀⟩
    refine ⟨1, 0, (z₀ : ℚ_[2]), (z₀ : ℚ_[2]), Or.inl one_ne_zero, ?_, ?_⟩
    · have hz : ((z₀ : ℚ_[2])) ^ 2 = (P : ℚ_[2]) := by
        have : ((z₀ ^ 2 : ℤ_[2]) : ℚ_[2]) = (P : ℚ_[2]) := by rw [hz₀]; simp
        rwa [PadicInt.coe_pow] at this
      push_cast; rw [hz]; ring
    · have hz : ((z₀ : ℚ_[2])) ^ 2 = (P : ℚ_[2]) := by
        have : ((z₀ ^ 2 : ℤ_[2]) : ℚ_[2]) = (P : ℚ_[2]) := by rw [hz₀]; simp
        rwa [PadicInt.coe_pow] at this
      push_cast; rw [hz]; ring
  · by_cases hdP : (ℓ : ℤ) ∣ P
    · rcases hP_primes ℓ hℓ.out hdP with ⟨hmod4, hq_nz, hq_sq⟩
      have hneg1_sq : IsSquare (-1 : ZMod ℓ) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
      have hnegq_sq : IsSquare ((-q : ℤ) : ZMod ℓ) := by
        rw [Int.cast_neg, neg_eq_neg_one_mul]
        exact hneg1_sq.mul hq_sq
      have hnegq_nz : ((-q : ℤ) : ZMod ℓ) ≠ 0 := by
        rw [Int.cast_neg]; exact neg_ne_zero.mpr hq_nz
      rcases padic_sq_of_zmod_isSquare hℓ2 hq_nz hq_sq with ⟨z, _, hz⟩
      rcases padic_sq_of_zmod_isSquare hℓ2 hnegq_nz hnegq_sq with ⟨w, _, hw⟩
      refine ⟨0, 1, z, w, Or.inr one_ne_zero, ?_, ?_⟩
      · push_cast; rw [hz]; ring
      · push_cast at hw ⊢; rw [hw]; ring
    · by_cases hdq : (ℓ : ℤ) ∣ q
      · rcases hq_primes ℓ hℓ.out hdq with ⟨_, hP_nz, hP_sq⟩
        rcases padic_sq_of_zmod_isSquare hℓ2 hP_nz hP_sq with ⟨z, _, hz⟩
        refine ⟨1, 0, z, z, Or.inl one_ne_zero, ?_, ?_⟩
        · push_cast; rw [hz]; ring
        · push_cast; rw [hz]; ring
      · -- Good odd prime ℓ ∤ 2 P q!
        have hP_nz : (P : ZMod ℓ) ≠ 0 :=
          fun h0 ↦ hdP ((ZMod.intCast_zmod_eq_zero_iff_dvd P ℓ).mp h0)
        have hq_nz : (q : ZMod ℓ) ≠ 0 :=
          fun h0 ↦ hdq ((ZMod.intCast_zmod_eq_zero_iff_dvd q ℓ).mp h0)
        have hP_padic_nz : (P : ℚ_[ℓ]) ≠ 0 :=
          Int.cast_ne_zero.mpr (ne_of_gt hP_pos)
        by_cases hP_sq : IsSquare (P : ZMod ℓ)
        · rcases padic_sq_of_zmod_isSquare hℓ2 hP_nz hP_sq with ⟨z, _, hz⟩
          refine ⟨1, 0, z, z, Or.inl one_ne_zero, ?_, ?_⟩
          · push_cast; rw [hz]; ring
          · push_cast; rw [hz]; ring
        · have hmod4_cases : ℓ % 4 = 1 ∨ ℓ % 4 = 3 := by
            have hodd_mod2 : ℓ % 2 = 1 :=
              (Nat.Prime.mod_two_eq_one_iff_ne_two hℓ.out).mpr hℓ2
            omega
          rcases hmod4_cases with hmod1 | hmod3
          · by_cases hlt13 : ℓ < 13
            · -- The only prime < 13 with ℓ % 4 = 1 is ℓ = 5!
              have hℓ5 : ℓ = 5 := by
                have hge2 : 2 ≤ ℓ := hℓ.out.two_le
                have hcand : ℓ = 5 ∨ ℓ = 9 := by omega
                rcases hcand with h5 | h9
                · exact h5
                · exfalso
                  have hnp9 : ¬ Nat.Prime 9 := by decide
                  exact hnp9 (h9 ▸ hℓ.out)
              subst hℓ5
              exact padicTorsorSoluble_diag_five hP_nz hq_nz
            · have hge13 : 13 ≤ ℓ := by omega
              rcases exists_fermat_quartic_zmod_of_mod_four_eq_one hmod1 hge13
                  hP_nz hq_nz hP_sq with ⟨u₀, hu₀_nz, hu₀_sq⟩
              let U : ℤ := (u₀.val : ℤ)
              let M : ℤ := P * (4 * q ^ 2 * U ^ 4 + 1)
              have hU_cast : (U : ZMod ℓ) = u₀ := by dsimp only [U]; simp
              have hM_cast : (M : ZMod ℓ) = (P : ZMod ℓ) * (4 * (q : ZMod ℓ) ^ 2 * u₀ ^ 4 + 1) := by
                dsimp only [M]
                push_cast
                rw [hU_cast]
              have hM_nz : (M : ZMod ℓ) ≠ 0 := by
                rw [hM_cast]; exact mul_ne_zero hP_nz hu₀_nz
              have hM_sq : IsSquare (M : ZMod ℓ) := by rwa [hM_cast]
              rcases padic_sq_of_zmod_isSquare hℓ2 hM_nz hM_sq with ⟨X₁, hX₁_nz, hX₁_sq⟩
              refine padicTorsorSoluble_diag_of_fermat_quartic
                (x := X₁ / (P : ℚ_[ℓ])) (u := (U : ℚ_[ℓ])) (v := 1)
                (div_ne_zero hX₁_nz hP_padic_nz) ?_
              dsimp only [M] at hX₁_sq
              push_cast at hX₁_sq ⊢
              field_simp [hP_padic_nz]
              linear_combination hX₁_sq
          · -- ℓ % 4 = 3!
            rcases exists_fermat_quartic_zmod_of_mod_four_eq_three hmod3 hP_nz hq_nz with
              ⟨u₀, v₀, huv₀⟩
            let U : ℤ := (u₀.val : ℤ)
            let V : ℤ := (v₀.val : ℤ)
            let M : ℤ := P * (4 * q ^ 2 * U ^ 4 + V ^ 4)
            have hU_cast : (U : ZMod ℓ) = u₀ := by dsimp only [U]; simp
            have hV_cast : (V : ZMod ℓ) = v₀ := by dsimp only [V]; simp
            have hM_cast : (M : ZMod ℓ) = (P : ZMod ℓ) ^ 2 := by
              dsimp only [M]
              push_cast
              rw [hU_cast, hV_cast, huv₀, sq]
            have hM_nz : (M : ZMod ℓ) ≠ 0 := by
              rw [hM_cast]; exact pow_ne_zero 2 hP_nz
            have hM_sq : IsSquare (M : ZMod ℓ) := by
              rw [hM_cast]; exact ⟨(P : ZMod ℓ), sq _⟩
            rcases padic_sq_of_zmod_isSquare hℓ2 hM_nz hM_sq with ⟨X₁, hX₁_nz, hX₁_sq⟩
            refine padicTorsorSoluble_diag_of_fermat_quartic
              (x := X₁ / (P : ℚ_[ℓ])) (u := (U : ℚ_[ℓ])) (v := (V : ℚ_[ℓ]))
              (div_ne_zero hX₁_nz hP_padic_nz) ?_
            dsimp only [M] at hX₁_sq
            push_cast at hX₁_sq ⊢
            field_simp [hP_padic_nz]
            linear_combination hX₁_sq


/-! ## Section B: Cassels Tangent-Plane Second-Descent (`4`-Selmer) System and Valuation Theorem -/

/-- First conic tangent linear form `L₁(X, Y, Z) = z₁ Z + P x₁ X + q y₁ Y` attached to a conic
point `P x₁² + q y₁² = z₁²`. -/
def tangentFirst {R : Type*} [CommRing R] (P q x₁ y₁ z₁ : ℤ) (X Y Z : R) : R :=
  (z₁ : R) * Z + (P : R) * (x₁ : R) * X + (q : R) * (y₁ : R) * Y

/-- Dual conic tangent linear form `L₁'(X, Y, Z) = z₁ Z - P x₁ X - q y₁ Y`. -/
def tangentFirstDual {R : Type*} [CommRing R] (P q x₁ y₁ z₁ : ℤ) (X Y Z : R) : R :=
  (z₁ : R) * Z - (P : R) * (x₁ : R) * X - (q : R) * (y₁ : R) * Y

/-- Gaussian biquadratic tangent linear form
`L₃(X, Z, W) = 2 P X + (u_P + v_P) Z + (u_P - v_P) W` attached to `P = u_P² + v_P²`. -/
def tangentGaussian {R : Type*} [CommRing R] (P uP vP : ℤ) (X Z W : R) : R :=
  2 * (P : R) * X + ((uP + vP : ℤ) : R) * Z + ((uP - vP : ℤ) : R) * W

/-- Dual Gaussian biquadratic tangent linear form
`L₃'(X, Z, W) = 2 P X - (u_P + v_P) Z - (u_P - v_P) W`. -/
def tangentGaussianDual {R : Type*} [CommRing R] (P uP vP : ℤ) (X Z W : R) : R :=
  2 * (P : R) * X - ((uP + vP : ℤ) : R) * Z - ((uP - vP : ℤ) : R) * W

/-- Diagonal reference tangent form `L₄(Z, W) = Z + W`. -/
def tangentDiag {R : Type*} [CommRing R] (Z W : R) : R :=
  Z + W

/-- Dual diagonal reference tangent form `L₄'(Z, W) = Z - W`. -/
def tangentDiagDual {R : Type*} [CommRing R] (Z W : R) : R :=
  Z - W

/-- Universal even-divisor polynomial factorization for `tangentFirst`:
whenever `P x₁² + q y₁² = z₁²` and `P X² + q Y² = Z²`,
`L₁(X, Y, Z) * L₁'(X, Y, Z) = P * q * (X y₁ - Y x₁)²`. -/
theorem tangentFirst_mul_dual {R : Type*} [CommRing R] {P q x₁ y₁ z₁ : ℤ}
    (hcone : P * x₁ ^ 2 + q * y₁ ^ 2 = z₁ ^ 2) {X Y Z : R}
    (hZ : (P : R) * X ^ 2 + (q : R) * Y ^ 2 = Z ^ 2) :
    tangentFirst P q x₁ y₁ z₁ X Y Z * tangentFirstDual P q x₁ y₁ z₁ X Y Z =
      (P : R) * (q : R) * (X * (y₁ : R) - Y * (x₁ : R)) ^ 2 := by
  have hcone_R := congrArg (Int.cast : ℤ → R) hcone
  push_cast at hcone_R
  unfold tangentFirst tangentFirstDual
  calc
    ((z₁ : R) * Z + (P : R) * (x₁ : R) * X + (q : R) * (y₁ : R) * Y) *
        ((z₁ : R) * Z - (P : R) * (x₁ : R) * X - (q : R) * (y₁ : R) * Y)
      = (z₁ : R) ^ 2 * Z ^ 2 - ((P : R) * (x₁ : R) * X + (q : R) * (y₁ : R) * Y) ^ 2 := by ring
    _ = ((P : R) * (x₁ : R) ^ 2 + (q : R) * (y₁ : R) ^ 2) * ((P : R) * X ^ 2 + (q : R) * Y ^ 2) -
        ((P : R) * (x₁ : R) * X + (q : R) * (y₁ : R) * Y) ^ 2 := by rw [← hcone_R, ← hZ]
    _ = (P : R) * (q : R) * (X * (y₁ : R) - Y * (x₁ : R)) ^ 2 := by ring

/-- Universal even-divisor polynomial factorization for `tangentGaussian`:
whenever `P = u_P² + v_P²`, `P X² + q Y² = Z²`, and `P X² - q Y² = W²`,
`L₃(X, Z, W) * L₃'(X, Z, W) = ((u_P - v_P) Z - (u_P + v_P) W)²`. -/
theorem tangentGaussian_mul_dual {R : Type*} [CommRing R] {P uP vP q : ℤ}
    (hgauss : P = uP ^ 2 + vP ^ 2) {X Y Z W : R}
    (hZ : (P : R) * X ^ 2 + (q : R) * Y ^ 2 = Z ^ 2)
    (hW : (P : R) * X ^ 2 - (q : R) * Y ^ 2 = W ^ 2) :
    tangentGaussian P uP vP X Z W * tangentGaussianDual P uP vP X Z W =
      (((uP - vP : ℤ) : R) * Z - ((uP + vP : ℤ) : R) * W) ^ 2 := by
  have hP_R := congrArg (Int.cast : ℤ → R) hgauss
  push_cast at hP_R
  have hsum : Z ^ 2 + W ^ 2 = 2 * (P : R) * X ^ 2 := by
    calc Z ^ 2 + W ^ 2
      _ = ((P : R) * X ^ 2 + (q : R) * Y ^ 2) + ((P : R) * X ^ 2 - (q : R) * Y ^ 2) := by
          rw [← hZ, ← hW]
      _ = 2 * (P : R) * X ^ 2 := by ring
  unfold tangentGaussian tangentGaussianDual
  push_cast
  calc
    (2 * (P : R) * X + ((uP : R) + (vP : R)) * Z + ((uP : R) - (vP : R)) * W) *
        (2 * (P : R) * X - ((uP : R) + (vP : R)) * Z - ((uP : R) - (vP : R)) * W)
      = 2 * (P : R) * (2 * (P : R) * X ^ 2) -
        (((uP : R) + (vP : R)) * Z + ((uP : R) - (vP : R)) * W) ^ 2 := by ring
    _ = 2 * ((uP : R) ^ 2 + (vP : R) ^ 2) * (Z ^ 2 + W ^ 2) -
        (((uP : R) + (vP : R)) * Z + ((uP : R) - (vP : R)) * W) ^ 2 := by
        rw [← hsum, hP_R]
    _ = (((uP : R) - (vP : R)) * Z - ((uP : R) + (vP : R)) * W) ^ 2 := by ring

/-- Universal even-divisor polynomial factorization for `tangentDiag`:
whenever `P X² + q Y² = Z²` and `P X² - q Y² = W²`,
`(Z + W) * (Z - W) = 2 * q * Y²`. -/
theorem tangentDiag_mul_dual {R : Type*} [CommRing R] {P q : ℤ} {X Y Z W : R}
    (hZ : (P : R) * X ^ 2 + (q : R) * Y ^ 2 = Z ^ 2)
    (hW : (P : R) * X ^ 2 - (q : R) * Y ^ 2 = W ^ 2) :
    tangentDiag Z W * tangentDiagDual Z W = 2 * (q : R) * Y ^ 2 := by
  unfold tangentDiag tangentDiagDual
  linear_combination -hZ + hW

/-- Universal real sign positivity on `C_{P, P}(ℝ)`:
whenever `0 < P`, `0 < q`, `0 < z₁`, `P x₁² + q y₁² = z₁²`, and `(x, y, z, w) ∈ C_{P, P}(ℝ)` is
nonzero, every nonvanishing branch among `L₁ L₄`, `P q L₁' L₄`, `2 q L₁ L₄'`, `2 P q² L₁' L₄'`
is strictly positive (`> 0`). -/
theorem tangentFirst_real_branches_pos {P q x₁ y₁ z₁ : ℤ}
    (hP : 0 < P) (hq : 0 < q) (hz₁ : 0 < z₁)
    (hcone : P * x₁ ^ 2 + q * y₁ ^ 2 = z₁ ^ 2)
    {x y z w : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hZ : (P : ℝ) * x ^ 2 + (q : ℝ) * y ^ 2 = z ^ 2)
    (hW : (P : ℝ) * x ^ 2 - (q : ℝ) * y ^ 2 = w ^ 2) :
    let L₁ := tangentFirst P q x₁ y₁ z₁ x y z
    let L₁' := tangentFirstDual P q x₁ y₁ z₁ x y z
    let L₄ := tangentDiag z w
    let L₄' := tangentDiagDual z w
    (L₁ * L₄ ≠ 0 → 0 < L₁ * L₄) ∧
    ((P : ℝ) * (q : ℝ) * L₁' * L₄ ≠ 0 → 0 < (P : ℝ) * (q : ℝ) * L₁' * L₄) ∧
    (2 * (q : ℝ) * L₁ * L₄' ≠ 0 → 0 < 2 * (q : ℝ) * L₁ * L₄') ∧
    (2 * (P : ℝ) * (q : ℝ) ^ 2 * L₁' * L₄' ≠ 0 →
      0 < 2 * (P : ℝ) * (q : ℝ) ^ 2 * L₁' * L₄') := by
  have hPr : (0 : ℝ) < (P : ℝ) := Int.cast_pos.mpr hP
  have hqr : (0 : ℝ) < (q : ℝ) := Int.cast_pos.mpr hq
  have hz₁r : (0 : ℝ) < (z₁ : ℝ) := Int.cast_pos.mpr hz₁
  have hz2_pos : 0 < z ^ 2 := by
    rw [← hZ]
    rcases hxy with hx | hy
    · have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      nlinarith [sq_nonneg y]
    · have : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      nlinarith [sq_nonneg x]
  have hz_ne : z ≠ 0 := fun h0 ↦ ne_of_gt hz2_pos (by rw [h0]; ring)
  set L₁ := tangentFirst P q x₁ y₁ z₁ x y z
  set L₁' := tangentFirstDual P q x₁ y₁ z₁ x y z
  set L₄ := tangentDiag z w
  set L₄' := tangentDiagDual z w
  have hL₁_prod : 0 ≤ L₁ * L₁' := by
    rw [tangentFirst_mul_dual hcone hZ]
    positivity
  have hL₁_sum : L₁ + L₁' = 2 * (z₁ : ℝ) * z := by
    dsimp only [L₁, L₁', tangentFirst, tangentFirstDual]
    ring
  have hL₄_prod : 0 ≤ L₄ * L₄' := by
    rw [tangentDiag_mul_dual hZ hW]
    positivity
  have hL₄_sum : L₄ + L₄' = 2 * z := by
    dsimp only [L₄, L₄', tangentDiag, tangentDiagDual]
    ring
  -- Helper: if a * b ≥ 0 and a + b = c * z with c > 0, then a ≠ 0 → a * z > 0, and b ≠ 0 → b * z > 0!
  have hsign_of_pair : ∀ a b c : ℝ, 0 < c → 0 ≤ a * b → a + b = c * z →
      (a ≠ 0 → 0 < a * z) ∧ (b ≠ 0 → 0 < b * z) := by
    intro a b c hc hab hsum
    have ha_sign : a ≠ 0 → 0 < a * z := by
      intro ha
      have hmul : a * (a + b) = c * (a * z) := by rw [hsum]; ring
      have hlhs : 0 < a * (a + b) := by
        have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
        linarith [show a * (a + b) = a ^ 2 + a * b by ring]
      rw [hmul] at hlhs
      nlinarith
    have hb_sign : b ≠ 0 → 0 < b * z := by
      intro hb
      have hmul : b * (a + b) = c * (b * z) := by rw [hsum]; ring
      have hlhs : 0 < b * (a + b) := by
        have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
        linarith [show b * (a + b) = b ^ 2 + a * b by ring]
      rw [hmul] at hlhs
      nlinarith
    exact ⟨ha_sign, hb_sign⟩
  rcases hsign_of_pair L₁ L₁' (2 * (z₁ : ℝ)) (by positivity) hL₁_prod
      (by linarith [hL₁_sum]) with ⟨hL₁_z, hL₁'_z⟩
  rcases hsign_of_pair L₄ L₄' 2 (by norm_num) hL₄_prod hL₄_sum with ⟨hL₄_z, hL₄'_z⟩
  have hsame : ∀ u v : ℝ, 0 < u * z → 0 < v * z → 0 < u * v := by
    intro u v huz hvz
    have hprod : 0 < (u * z) * (v * z) := mul_pos huz hvz
    have hrew : (u * z) * (v * z) = (u * v) * z ^ 2 := by ring
    rw [hrew] at hprod
    nlinarith [hz2_pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne
    have h1 : L₁ ≠ 0 := left_ne_zero_of_mul hne
    have h4 : L₄ ≠ 0 := right_ne_zero_of_mul hne
    exact hsame L₁ L₄ (hL₁_z h1) (hL₄_z h4)
  · intro hne
    have h4 : L₄ ≠ 0 := right_ne_zero_of_mul hne
    have h1' : L₁' ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hp : 0 < L₁' * L₄ := hsame L₁' L₄ (hL₁'_z h1') (hL₄_z h4)
    have hcoeff : 0 < (P : ℝ) * (q : ℝ) := mul_pos hPr hqr
    nlinarith
  · intro hne
    have h4' : L₄' ≠ 0 := right_ne_zero_of_mul hne
    have h1 : L₁ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hp : 0 < L₁ * L₄' := hsame L₁ L₄' (hL₁_z h1) (hL₄'_z h4')
    nlinarith [hqr]
  · intro hne
    have h4' : L₄' ≠ 0 := right_ne_zero_of_mul hne
    have h1' : L₁' ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hp : 0 < L₁' * L₄' := hsame L₁' L₄' (hL₁'_z h1') (hL₄'_z h4')
    have hcoeff : 0 < 2 * (P : ℝ) * (q : ℝ) ^ 2 := by positivity
    nlinarith

private theorem padicValInt_add_eq_left_of_lt {ℓ : ℕ} [Fact ℓ.Prime] {a b : ℤ}
    (ha : a ≠ 0) (_hb : b ≠ 0) (hab : a + b ≠ 0)
    (hlt : padicValInt ℓ a < padicValInt ℓ b) :
    padicValInt ℓ (a + b) = padicValInt ℓ a := by
  let k := padicValInt ℓ a
  have hda : (ℓ : ℤ) ^ k ∣ a := (padicValInt_dvd_iff k a).mpr (Or.inr (le_refl k))
  have hdb1 : (ℓ : ℤ) ^ (k + 1) ∣ b := (padicValInt_dvd_iff (k + 1) b).mpr (Or.inr hlt)
  have hdb : (ℓ : ℤ) ^ k ∣ b :=
    dvd_trans ⟨(ℓ : ℤ), by ring⟩ hdb1
  have hle : k ≤ padicValInt ℓ (a + b) := by
    rcases (padicValInt_dvd_iff k (a + b)).mp (dvd_add hda hdb) with h0 | hle'
    · exact (hab h0).elim
    · exact hle'
  by_contra hne
  have hgt : k + 1 ≤ padicValInt ℓ (a + b) := by omega
  have hdab1 : (ℓ : ℤ) ^ (k + 1) ∣ a + b :=
    (padicValInt_dvd_iff (k + 1) (a + b)).mpr (Or.inr hgt)
  have hda1 : (ℓ : ℤ) ^ (k + 1) ∣ a := by
    have : a = (a + b) - b := by ring
    rw [this]
    exact dvd_sub hdab1 hdb1
  rcases (padicValInt_dvd_iff (k + 1) a).mp hda1 with h0 | hle_a
  · exact ha h0
  · dsimp only [k] at hle_a
    omega

/-- **Three-Regime Unramified Good-Prime Valuation Theorem for Cassels Second Descent**:
Let `ℓ ≠ 2` be an odd prime with `ℓ ∤ P` and `ℓ ∤ q` (note `ℓ` **is allowed** to divide `z₁`!).
For any primitive integral point `(X, Y, Z, W)` of `C_{P, P}` (`gcd(X, Y) = 1`), any primitive conic
point `P x₁² + q y₁² = z₁²` (`gcd(x₁, y₁) = 1`, `z₁ ≠ 0`), and any Gaussian decomposition
`P = u_P² + v_P²`, every nonvanishing tangent evaluation among `tangentDiag`, `tangentDiagDual`,
`tangentGaussian`, `tangentGaussianDual`, `tangentFirst`, and `tangentFirstDual` has **strictly
even** `ℓ`-adic valuation `padicValInt ℓ`. -/
theorem cassels_tangent_even_val_outside_bad_primes {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hodd : ℓ ≠ 2) {P uP vP q x₁ y₁ z₁ X Y Z W : ℤ}
    (hP_pos : 0 < P) (hq_pos : 0 < q)
    (hP_ndvd : ¬ (ℓ : ℤ) ∣ P) (hq_ndvd : ¬ (ℓ : ℤ) ∣ q)
    (hgauss : P = uP ^ 2 + vP ^ 2)
    (hcone : P * x₁ ^ 2 + q * y₁ ^ 2 = z₁ ^ 2) (hz₁_nz : z₁ ≠ 0) (hcop₁ : Int.gcd x₁ y₁ = 1)
    (hZ : P * X ^ 2 + q * Y ^ 2 = Z ^ 2) (hW : P * X ^ 2 - q * Y ^ 2 = W ^ 2)
    (hcopXY : Int.gcd X Y = 1) :
    (tangentDiag Z W ≠ 0 → Even (padicValInt ℓ (tangentDiag Z W))) ∧
    (tangentDiagDual Z W ≠ 0 → Even (padicValInt ℓ (tangentDiagDual Z W))) ∧
    (tangentGaussian P uP vP X Z W ≠ 0 → Even (padicValInt ℓ (tangentGaussian P uP vP X Z W))) ∧
    (tangentGaussianDual P uP vP X Z W ≠ 0 →
      Even (padicValInt ℓ (tangentGaussianDual P uP vP X Z W))) ∧
    (tangentFirst P q x₁ y₁ z₁ X Y Z ≠ 0 →
      Even (padicValInt ℓ (tangentFirst P q x₁ y₁ z₁ X Y Z))) ∧
    (tangentFirstDual P q x₁ y₁ z₁ X Y Z ≠ 0 →
      Even (padicValInt ℓ (tangentFirstDual P q x₁ y₁ z₁ X Y Z))) := by
  have hprime_z : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ.out
  have h2_ndvd : ¬ (ℓ : ℤ) ∣ 2 := by
    intro hd
    rcases (Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hd) with h1 | h2
    · exact hℓ.out.ne_one h1
    · exact hodd h2
  have hnot_both_XY : ¬ ((ℓ : ℤ) ∣ X ∧ (ℓ : ℤ) ∣ Y) := by
    rintro ⟨hdX, hdY⟩
    have hd_nat : ℓ ∣ Int.gcd X Y :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hdX) (Int.natCast_dvd.mp hdY)
    rw [hcopXY] at hd_nat
    exact hℓ.out.ne_one (Nat.eq_one_of_dvd_one hd_nat)
  have hnot_both_xy1 : ¬ ((ℓ : ℤ) ∣ x₁ ∧ (ℓ : ℤ) ∣ y₁) := by
    rintro ⟨hdx, hdy⟩
    have hd_nat : ℓ ∣ Int.gcd x₁ y₁ :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hdx) (Int.natCast_dvd.mp hdy)
    rw [hcop₁] at hd_nat
    exact hℓ.out.ne_one (Nat.eq_one_of_dvd_one hd_nat)
  have hXY_nz : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra hboth0
    push Not at hboth0
    rw [hboth0.1, hboth0.2] at hcopXY
    norm_num at hcopXY
  have hX_nz : X ≠ 0 := by
    intro h0
    rw [h0] at hW
    have : q * Y ^ 2 + W ^ 2 = 0 := by linarith
    have hY0 : Y = 0 := by nlinarith [sq_nonneg Y, sq_nonneg W]
    exact hXY_nz.elim (fun hx ↦ hx h0) (fun hy ↦ hy hY0)
  have hZ_nz : Z ≠ 0 := by
    intro h0
    rw [h0] at hZ
    have hX2 : 0 < X ^ 2 := sq_pos_of_ne_zero hX_nz
    nlinarith [sq_nonneg Y]
  have hval_zero_of_ndvd : ∀ a : ℤ, ¬ (ℓ : ℤ) ∣ a → padicValInt ℓ a = 0 := by
    intro a hnd
    by_contra hv
    have h1 : 1 ≤ padicValInt ℓ a := by omega
    have hd1 : (ℓ : ℤ) ^ 1 ∣ a := (padicValInt_dvd_iff 1 a).mpr (Or.inr h1)
    exact hnd (by simpa using hd1)
  have hdvd_of_val_pos : ∀ a : ℤ, a ≠ 0 → 1 ≤ padicValInt ℓ a → (ℓ : ℤ) ∣ a := by
    intro a _ h1
    have hd1 : (ℓ : ℤ) ^ 1 ∣ a := (padicValInt_dvd_iff 1 a).mpr (Or.inr h1)
    simpa using hd1
  -- 1. Pair (tangentDiag, tangentDiagDual)
  have hnot_both_L4 : ¬ ((ℓ : ℤ) ∣ tangentDiag Z W ∧ (ℓ : ℤ) ∣ tangentDiagDual Z W) := by
    rintro ⟨hd1, hd2⟩
    have hd2Z : (ℓ : ℤ) ∣ 2 * Z := by
      have : 2 * Z = tangentDiag Z W + tangentDiagDual Z W := by
        unfold tangentDiag tangentDiagDual; ring
      rw [this]; exact dvd_add hd1 hd2
    have hd2W : (ℓ : ℤ) ∣ 2 * W := by
      have : 2 * W = tangentDiag Z W - tangentDiagDual Z W := by
        unfold tangentDiag tangentDiagDual; ring
      rw [this]; exact dvd_sub hd1 hd2
    have hdZ : (ℓ : ℤ) ∣ Z := (hprime_z.dvd_or_dvd hd2Z).resolve_left h2_ndvd
    have hdW : (ℓ : ℤ) ∣ W := (hprime_z.dvd_or_dvd hd2W).resolve_left h2_ndvd
    have hd2PX2 : (ℓ : ℤ) ∣ 2 * P * X ^ 2 := by
      have : 2 * P * X ^ 2 = Z ^ 2 + W ^ 2 := by linarith [hZ, hW]
      rw [this]
      exact dvd_add (dvd_trans hdZ ⟨Z, sq Z⟩) (dvd_trans hdW ⟨W, sq W⟩)
    have hd2qY2 : (ℓ : ℤ) ∣ 2 * q * Y ^ 2 := by
      have : 2 * q * Y ^ 2 = Z ^ 2 - W ^ 2 := by linarith [hZ, hW]
      rw [this]
      exact dvd_sub (dvd_trans hdZ ⟨Z, sq Z⟩) (dvd_trans hdW ⟨W, sq W⟩)
    have hdX2 : (ℓ : ℤ) ∣ X ^ 2 :=
      ((hprime_z.dvd_or_dvd hd2PX2).resolve_left
        (fun h ↦ ((hprime_z.dvd_or_dvd h).resolve_left h2_ndvd |> hP_ndvd).elim))
    have hdY2 : (ℓ : ℤ) ∣ Y ^ 2 :=
      ((hprime_z.dvd_or_dvd hd2qY2).resolve_left
        (fun h ↦ ((hprime_z.dvd_or_dvd h).resolve_left h2_ndvd |> hq_ndvd).elim))
    exact hnot_both_XY ⟨hprime_z.dvd_of_dvd_pow hdX2, hprime_z.dvd_of_dvd_pow hdY2⟩
  have hL4_even : (tangentDiag Z W ≠ 0 → Even (padicValInt ℓ (tangentDiag Z W))) ∧
      (tangentDiagDual Z W ≠ 0 → Even (padicValInt ℓ (tangentDiagDual Z W))) := by
    have hprod_id := tangentDiag_mul_dual hZ hW
    have hsingle : ∀ a b : ℤ, a * b = 2 * q * Y ^ 2 → a + b = 2 * Z →
        ¬ ((ℓ : ℤ) ∣ a ∧ (ℓ : ℤ) ∣ b) → a ≠ 0 → Even (padicValInt ℓ a) := by
      intro a b hmul hsum hnb ha
      by_cases hda : (ℓ : ℤ) ∣ a
      · have hndb : ¬ (ℓ : ℤ) ∣ b := fun hdb ↦ hnb ⟨hda, hdb⟩
        have hb_nz : b ≠ 0 := fun hb0 ↦ hndb (hb0 ▸ dvd_zero _)
        have hY_nz : Y ≠ 0 := by
          intro hY0
          rw [hY0, zero_pow (by norm_num), mul_zero] at hmul
          exact (mul_ne_zero ha hb_nz) hmul
        have h2q_nz : 2 * q ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hq_pos)
        have hv_rhs : padicValInt ℓ (2 * q * Y ^ 2) = 2 * padicValInt ℓ Y := by
          rw [padicValInt.mul h2q_nz (pow_ne_zero 2 hY_nz)]
          have hv2q : padicValInt ℓ (2 * q) = 0 :=
            hval_zero_of_ndvd _ (fun hd ↦ (hprime_z.dvd_or_dvd hd).elim h2_ndvd hq_ndvd)
          rw [hv2q, zero_add, sq, padicValInt.mul hY_nz hY_nz, two_mul]
        have hv_lhs : padicValInt ℓ (a * b) = padicValInt ℓ a := by
          rw [padicValInt.mul ha hb_nz, hval_zero_of_ndvd b hndb, add_zero]
        rw [← hv_lhs, hmul, hv_rhs]
        exact ⟨padicValInt ℓ Y, two_mul _⟩
      · rw [hval_zero_of_ndvd a hda]
        exact Even.zero
    refine ⟨hsingle _ _ hprod_id (by unfold tangentDiag tangentDiagDual; ring) hnot_both_L4,
      hsingle _ _ (by rw [mul_comm]; exact hprod_id)
        (by unfold tangentDiag tangentDiagDual; ring)
        (fun ⟨h1, h2⟩ ↦ hnot_both_L4 ⟨h2, h1⟩)⟩
  -- 2. Pair (tangentGaussian, tangentGaussianDual)
  set L₃ := tangentGaussian P uP vP X Z W
  set L₃' := tangentGaussianDual P uP vP X Z W
  have hnot_both_L3 : ¬ ((ℓ : ℤ) ∣ L₃ ∧ (ℓ : ℤ) ∣ L₃') := by
    rintro ⟨hd1, hd2⟩
    have hd4PX : (ℓ : ℤ) ∣ 4 * P * X := by
      have : 4 * P * X = L₃ + L₃' := by
        dsimp only [L₃, L₃', tangentGaussian, tangentGaussianDual]; push_cast; ring
      rw [this]; exact dvd_add hd1 hd2
    have h4P_ndvd : ¬ (ℓ : ℤ) ∣ 4 * P := by
      intro hd
      rcases hprime_z.dvd_or_dvd hd with h4 | hP
      · have h2 : (ℓ : ℤ) ∣ (2 : ℤ) ^ 2 := by simpa using h4
        exact h2_ndvd (hprime_z.dvd_of_dvd_pow h2)
      · exact hP_ndvd hP
    have hdX : (ℓ : ℤ) ∣ X := (hprime_z.dvd_or_dvd hd4PX).resolve_left h4P_ndvd
    have hd_diff : (ℓ : ℤ) ∣ 2 * ((uP + vP) * Z + (uP - vP) * W) := by
      have : 2 * ((uP + vP) * Z + (uP - vP) * W) = L₃ - L₃' := by
        dsimp only [L₃, L₃', tangentGaussian, tangentGaussianDual]; push_cast; ring
      rw [this]; exact dvd_sub hd1 hd2
    have hd_lin1 : (ℓ : ℤ) ∣ (uP + vP) * Z + (uP - vP) * W :=
      (hprime_z.dvd_or_dvd hd_diff).resolve_left h2_ndvd
    have hprod3 : L₃ * L₃' = ((uP - vP) * Z - (uP + vP) * W) ^ 2 := by
      have htmp := tangentGaussian_mul_dual (R := ℤ) hgauss (by simpa using hZ) (by simpa using hW)
      simpa [L₃, L₃'] using htmp
    have hd_sq : (ℓ : ℤ) ∣ ((uP - vP) * Z - (uP + vP) * W) ^ 2 := by
      rw [← hprod3]; exact dvd_mul_of_dvd_left hd1 L₃'
    have hd_lin2 : (ℓ : ℤ) ∣ (uP - vP) * Z - (uP + vP) * W :=
      hprime_z.dvd_of_dvd_pow hd_sq
    have hd_2PZ : (ℓ : ℤ) ∣ 2 * P * Z := by
      have : 2 * P * Z = (uP + vP) * ((uP + vP) * Z + (uP - vP) * W) +
          (uP - vP) * ((uP - vP) * Z - (uP + vP) * W) := by
        rw [hgauss]; ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hd_lin1 _) (dvd_mul_of_dvd_right hd_lin2 _)
    have hdZ : (ℓ : ℤ) ∣ Z :=
      (hprime_z.dvd_or_dvd hd_2PZ).resolve_left
        (fun h ↦ (hprime_z.dvd_or_dvd h).elim h2_ndvd hP_ndvd)
    have hdqY2 : (ℓ : ℤ) ∣ q * Y ^ 2 := by
      have : q * Y ^ 2 = Z ^ 2 - P * X ^ 2 := by linarith [hZ]
      rw [this]
      exact dvd_sub (dvd_trans hdZ ⟨Z, sq Z⟩) (dvd_mul_of_dvd_right (dvd_trans hdX ⟨X, sq X⟩) P)
    have hdY : (ℓ : ℤ) ∣ Y :=
      hprime_z.dvd_of_dvd_pow ((hprime_z.dvd_or_dvd hdqY2).resolve_left hq_ndvd)
    exact hnot_both_XY ⟨hdX, hdY⟩
  have hL3_even : (L₃ ≠ 0 → Even (padicValInt ℓ L₃)) ∧
      (L₃' ≠ 0 → Even (padicValInt ℓ L₃')) := by
    set S₃ : ℤ := (uP - vP) * Z - (uP + vP) * W
    have hprod3 : L₃ * L₃' = S₃ ^ 2 := by
      have htmp := tangentGaussian_mul_dual (R := ℤ) hgauss (by simpa using hZ) (by simpa using hW)
      simpa [L₃, L₃', S₃] using htmp
    have hsingle3 : ∀ a b : ℤ, a * b = S₃ ^ 2 →
        ¬ ((ℓ : ℤ) ∣ a ∧ (ℓ : ℤ) ∣ b) → a ≠ 0 → Even (padicValInt ℓ a) := by
      intro a b hmul hnb ha
      by_cases hda : (ℓ : ℤ) ∣ a
      · have hndb : ¬ (ℓ : ℤ) ∣ b := fun hdb ↦ hnb ⟨hda, hdb⟩
        have hb_nz : b ≠ 0 := fun hb0 ↦ hndb (hb0 ▸ dvd_zero _)
        have hS3_nz : S₃ ≠ 0 := by
          intro h0; rw [h0, zero_pow (by norm_num)] at hmul; exact mul_ne_zero ha hb_nz hmul
        rw [← add_zero (padicValInt ℓ a), ← hval_zero_of_ndvd b hndb,
          ← padicValInt.mul ha hb_nz, hmul, sq, padicValInt.mul hS3_nz hS3_nz]
        exact ⟨padicValInt ℓ S₃, rfl⟩
      · rw [hval_zero_of_ndvd a hda]
        exact Even.zero
    exact ⟨hsingle3 L₃ L₃' hprod3 hnot_both_L3,
      hsingle3 L₃' L₃ (by rw [mul_comm]; exact hprod3) (fun ⟨h1, h2⟩ ↦ hnot_both_L3 ⟨h2, h1⟩)⟩
  -- 3. Pair (tangentFirst, tangentFirstDual) — three-regime / unified valuation proof!
  set L₁ := tangentFirst P q x₁ y₁ z₁ X Y Z
  set L₁' := tangentFirstDual P q x₁ y₁ z₁ X Y Z
  have hL1_even : (L₁ ≠ 0 → Even (padicValInt ℓ L₁)) ∧
      (L₁' ≠ 0 → Even (padicValInt ℓ L₁')) := by
    set D : ℤ := X * y₁ - Y * x₁
    have hprod1 : L₁ * L₁' = P * q * D ^ 2 := by
      have htmp := tangentFirst_mul_dual (R := ℤ) hcone (by simpa using hZ)
      simpa [L₁, L₁', D] using htmp
    have hsum1 : L₁ + L₁' = 2 * z₁ * Z := by
      dsimp only [L₁, L₁', tangentFirst, tangentFirstDual]; push_cast; ring
    by_cases hD0 : D = 0
    · -- When X * y₁ = Y * x₁ and gcd(X, Y) = gcd(x₁, y₁) = 1, X^2 = x₁^2 and Y^2 = y₁^2, so Z^2 = z₁^2!
      have hX_abs_eq : X.natAbs = x₁.natAbs ∧ Y.natAbs = y₁.natAbs := by
        have hmul_nat : X.natAbs * y₁.natAbs = Y.natAbs * x₁.natAbs := by
          have hz : X * y₁ = Y * x₁ := sub_eq_zero.mp hD0
          have habs := congrArg Int.natAbs hz
          simpa only [Int.natAbs_mul] using habs
        have hcop_XY_nat : X.natAbs.Coprime Y.natAbs := hcopXY
        have hcop_xy1_nat : x₁.natAbs.Coprime y₁.natAbs := hcop₁
        have hX_dvd : X.natAbs ∣ x₁.natAbs :=
          hcop_XY_nat.dvd_of_dvd_mul_left ⟨y₁.natAbs, hmul_nat.symm⟩
        have hx1_dvd : x₁.natAbs ∣ X.natAbs :=
          hcop_xy1_nat.dvd_of_dvd_mul_left ⟨Y.natAbs, by linarith⟩
        have hX_eq : X.natAbs = x₁.natAbs := Nat.dvd_antisymm hX_dvd hx1_dvd
        have hx1_pos : 0 < x₁.natAbs := by
          rw [← hX_eq]; exact Int.natAbs_pos.mpr hX_nz
        have hY_eq : Y.natAbs = y₁.natAbs := by
          apply Nat.mul_right_cancel hx1_pos
          rw [← hmul_nat, hX_eq, mul_comm]
        exact ⟨hX_eq, hY_eq⟩
      have hZ_sq_eq : Z ^ 2 = z₁ ^ 2 := by
        have hX2 : X ^ 2 = x₁ ^ 2 := by
          rw [← Int.natAbs_sq X, ← Int.natAbs_sq x₁, hX_abs_eq.1]
        have hY2 : Y ^ 2 = y₁ ^ 2 := by
          rw [← Int.natAbs_sq Y, ← Int.natAbs_sq y₁, hX_abs_eq.2]
        rw [← hZ, hX2, hY2, hcone]
      have hmul0 : L₁ * L₁' = 0 := by rw [hprod1, hD0]; ring
      have h2zZ_even : Even (padicValInt ℓ (2 * z₁ * Z)) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hZ_sq_eq with hZeq | hZeq
        · rw [hZeq]
          have hrew : 2 * z₁ * z₁ = 2 * z₁ ^ 2 := by ring
          rw [hrew, padicValInt.mul (by norm_num) (pow_ne_zero 2 hz₁_nz),
            hval_zero_of_ndvd 2 h2_ndvd, zero_add, sq, padicValInt.mul hz₁_nz hz₁_nz]
          exact ⟨padicValInt ℓ z₁, rfl⟩
        · rw [hZeq]
          have hrew : 2 * z₁ * (-z₁) = (-2) * z₁ ^ 2 := by ring
          have hneg2_ndvd : ¬ (ℓ : ℤ) ∣ -2 := fun h ↦ h2_ndvd (dvd_neg.mp h)
          rw [hrew, padicValInt.mul (by norm_num) (pow_ne_zero 2 hz₁_nz),
            hval_zero_of_ndvd (-2) hneg2_ndvd, zero_add, sq, padicValInt.mul hz₁_nz hz₁_nz]
          exact ⟨padicValInt ℓ z₁, rfl⟩
      rcases mul_eq_zero.mp hmul0 with hL1_0 | hL1'_0
      · constructor
        · intro hne; exact (hne hL1_0).elim
        · intro _
          have : L₁' = 2 * z₁ * Z := by linarith [hsum1, hL1_0]
          rwa [this]
      · constructor
        · intro _
          have : L₁ = 2 * z₁ * Z := by linarith [hsum1, hL1'_0]
          rwa [this]
        · intro hne; exact (hne hL1'_0).elim
    · -- D ≠ 0: both L₁ ≠ 0 and L₁' ≠ 0!
      have hPq_nz : P * q ≠ 0 := mul_ne_zero (ne_of_gt hP_pos) (ne_of_gt hq_pos)
      have hPq_ndvd : ¬ (ℓ : ℤ) ∣ P * q :=
        fun hd ↦ (hprime_z.dvd_or_dvd hd).elim hP_ndvd hq_ndvd
      have hprod_nz : L₁ * L₁' ≠ 0 := by
        rw [hprod1]; exact mul_ne_zero hPq_nz (pow_ne_zero 2 hD0)
      have hL1_nz : L₁ ≠ 0 := left_ne_zero_of_mul hprod_nz
      have hL1'_nz : L₁' ≠ 0 := right_ne_zero_of_mul hprod_nz
      let m := padicValInt ℓ D
      let e := padicValInt ℓ z₁
      let k := padicValInt ℓ Z
      have hv_sum_prod : padicValInt ℓ L₁ + padicValInt ℓ L₁' = 2 * m := by
        rw [← padicValInt.mul hL1_nz hL1'_nz, hprod1,
          padicValInt.mul hPq_nz (pow_ne_zero 2 hD0),
          hval_zero_of_ndvd _ hPq_ndvd, zero_add, sq, padicValInt.mul hD0 hD0, two_mul]
      have hv_2zZ : padicValInt ℓ (2 * z₁ * Z) = e + k := by
        rw [padicValInt.mul (mul_ne_zero (by norm_num) hz₁_nz) hZ_nz,
          padicValInt.mul (by norm_num) hz₁_nz,
          hval_zero_of_ndvd 2 h2_ndvd, zero_add]
      have hdiff_id : (y₁ * Z) ^ 2 - (Y * z₁) ^ 2 = P * D * (X * y₁ + Y * x₁) := by
        dsimp only [D]
        calc (y₁ * Z) ^ 2 - (Y * z₁) ^ 2
          _ = y₁ ^ 2 * Z ^ 2 - Y ^ 2 * z₁ ^ 2 := by ring
          _ = y₁ ^ 2 * (P * X ^ 2 + q * Y ^ 2) - Y ^ 2 * (P * x₁ ^ 2 + q * y₁ ^ 2) := by
              rw [← hZ, ← hcone]
          _ = P * (X * y₁ - Y * x₁) * (X * y₁ + Y * x₁) := by ring
      -- Helper ruling out m ≥ 1 when e = 0 and k ≥ 1
      have hnot_e0_m1_k1 : ¬ (e = 0 ∧ 1 ≤ m ∧ 1 ≤ k) := by
        rintro ⟨he0, hm1, hk1⟩
        have hdZ : (ℓ : ℤ) ∣ Z := hdvd_of_val_pos Z hZ_nz hk1
        have hdD : (ℓ : ℤ) ∣ D := hdvd_of_val_pos D hD0 hm1
        have hdYz1 : (ℓ : ℤ) ∣ (Y * z₁) ^ 2 := by
          have : (Y * z₁) ^ 2 = (y₁ * Z) ^ 2 - P * D * (X * y₁ + Y * x₁) := by
            linarith [hdiff_id]
          rw [this]
          refine dvd_sub ?_ ?_
          · exact dvd_trans hdZ ⟨y₁ ^ 2 * Z, by ring⟩
          · exact dvd_trans hdD ⟨P * (X * y₁ + Y * x₁), by ring⟩
        have hdYz : (ℓ : ℤ) ∣ Y * z₁ := hprime_z.dvd_of_dvd_pow hdYz1
        have hz1_ndvd : ¬ (ℓ : ℤ) ∣ z₁ := by
          intro hdz
          have : 1 ≤ padicValInt ℓ z₁ := by
            rcases (padicValInt_dvd_iff 1 z₁).mp (by simpa using hdz) with h0 | h1
            · exact (hz₁_nz h0).elim
            · exact h1
          dsimp only [e] at he0; omega
        have hdY : (ℓ : ℤ) ∣ Y := (hprime_z.dvd_or_dvd hdYz).resolve_right hz1_ndvd
        have hdPX2 : (ℓ : ℤ) ∣ P * X ^ 2 := by
          have : P * X ^ 2 = Z ^ 2 - q * Y ^ 2 := by linarith [hZ]
          rw [this]
          exact dvd_sub (dvd_trans hdZ ⟨Z, sq Z⟩) (dvd_trans hdY ⟨q * Y, by ring⟩)
        have hdX : (ℓ : ℤ) ∣ X :=
          hprime_z.dvd_of_dvd_pow ((hprime_z.dvd_or_dvd hdPX2).resolve_left hP_ndvd)
        exact hnot_both_XY ⟨hdX, hdY⟩
      -- Helper when e ≥ 1 and m ≥ 1: exact valuations of y₁*Z, Y*z₁, and P*D*(X*y₁ + Y*x₁)!
      have he_pos_facts : 1 ≤ e → 1 ≤ m →
          y₁ * Z ≠ 0 ∧ Y * z₁ ≠ 0 ∧ P * D * (X * y₁ + Y * x₁) ≠ 0 ∧
          padicValInt ℓ ((y₁ * Z) ^ 2) = 2 * k ∧
          padicValInt ℓ ((Y * z₁) ^ 2) = 2 * e ∧
          padicValInt ℓ (P * D * (X * y₁ + Y * x₁)) = m := by
        intro he1 hm1
        have hdz1 : (ℓ : ℤ) ∣ z₁ := hdvd_of_val_pos z₁ hz₁_nz he1
        have hx1_ndvd : ¬ (ℓ : ℤ) ∣ x₁ := by
          intro hdx
          have hqy1 : (ℓ : ℤ) ∣ q * y₁ ^ 2 := by
            have : q * y₁ ^ 2 = z₁ ^ 2 - P * x₁ ^ 2 := by linarith [hcone]
            rw [this]
            exact dvd_sub (dvd_trans hdz1 ⟨z₁, sq z₁⟩) (dvd_trans hdx ⟨P * x₁, by ring⟩)
          have hdy : (ℓ : ℤ) ∣ y₁ :=
            hprime_z.dvd_of_dvd_pow ((hprime_z.dvd_or_dvd hqy1).resolve_left hq_ndvd)
          exact hnot_both_xy1 ⟨hdx, hdy⟩
        have hy1_ndvd : ¬ (ℓ : ℤ) ∣ y₁ := by
          intro hdy
          have hPx1 : (ℓ : ℤ) ∣ P * x₁ ^ 2 := by
            have : P * x₁ ^ 2 = z₁ ^ 2 - q * y₁ ^ 2 := by linarith [hcone]
            rw [this]
            exact dvd_sub (dvd_trans hdz1 ⟨z₁, sq z₁⟩) (dvd_trans hdy ⟨q * y₁, by ring⟩)
          have hdx : (ℓ : ℤ) ∣ x₁ :=
            hprime_z.dvd_of_dvd_pow ((hprime_z.dvd_or_dvd hPx1).resolve_left hP_ndvd)
          exact hnot_both_xy1 ⟨hdx, hdy⟩
        have hdD : (ℓ : ℤ) ∣ D := hdvd_of_val_pos D hD0 hm1
        have hY_ndvd : ¬ (ℓ : ℤ) ∣ Y := by
          intro hdY
          have hdXy1 : (ℓ : ℤ) ∣ X * y₁ := by
            have : X * y₁ = D + Y * x₁ := by dsimp only [D]; ring
            rw [this]; exact dvd_add hdD (dvd_mul_of_dvd_left hdY x₁)
          have hdX : (ℓ : ℤ) ∣ X := (hprime_z.dvd_or_dvd hdXy1).resolve_right hy1_ndvd
          exact hnot_both_XY ⟨hdX, hdY⟩
        have hsum_ndvd : ¬ (ℓ : ℤ) ∣ (X * y₁ + Y * x₁) := by
          intro hdsum
          have hd2Yx1 : (ℓ : ℤ) ∣ 2 * Y * x₁ := by
            have : 2 * Y * x₁ = (X * y₁ + Y * x₁) - D := by dsimp only [D]; ring
            rw [this]; exact dvd_sub hdsum hdD
          rcases hprime_z.dvd_or_dvd hd2Yx1 with h2Y | hx1
          · exact (hprime_z.dvd_or_dvd h2Y).elim h2_ndvd hY_ndvd
          · exact hx1_ndvd hx1
        have hy1_nz : y₁ ≠ 0 := fun h0 ↦ hy1_ndvd (h0 ▸ dvd_zero _)
        have hY_nz : Y ≠ 0 := fun h0 ↦ hY_ndvd (h0 ▸ dvd_zero _)
        have hsum_nz : X * y₁ + Y * x₁ ≠ 0 := fun h0 ↦ hsum_ndvd (h0 ▸ dvd_zero _)
        have hy1Z_nz : y₁ * Z ≠ 0 := mul_ne_zero hy1_nz hZ_nz
        have hYz1_nz : Y * z₁ ≠ 0 := mul_ne_zero hY_nz hz₁_nz
        have hrhs_nz : P * D * (X * y₁ + Y * x₁) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (ne_of_gt hP_pos) hD0) hsum_nz
        refine ⟨hy1Z_nz, hYz1_nz, hrhs_nz, ?_, ?_, ?_⟩
        · rw [sq, padicValInt.mul hy1Z_nz hy1Z_nz, padicValInt.mul hy1_nz hZ_nz,
            hval_zero_of_ndvd y₁ hy1_ndvd, zero_add, two_mul]
        · rw [sq, padicValInt.mul hYz1_nz hYz1_nz, padicValInt.mul hY_nz hz₁_nz,
            hval_zero_of_ndvd Y hY_ndvd, zero_add, two_mul]
        · rw [padicValInt.mul (mul_ne_zero (ne_of_gt hP_pos) hD0) hsum_nz,
            padicValInt.mul (ne_of_gt hP_pos) hD0,
            hval_zero_of_ndvd P hP_ndvd, hval_zero_of_ndvd _ hsum_ndvd, zero_add, add_zero]
      -- Now split on padicValInt ℓ L₁ < padicValInt ℓ L₁', >, or =!
      have h2zZ_nz : 2 * z₁ * Z ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hz₁_nz) hZ_nz
      rcases lt_trichotomy (padicValInt ℓ L₁) (padicValInt ℓ L₁') with hlt | heq | hgt
      · have hv1 : padicValInt ℓ L₁ = e + k := by
          have htmp := padicValInt_add_eq_left_of_lt hL1_nz hL1'_nz (hsum1 ▸ h2zZ_nz) hlt
          rw [hsum1, hv_2zZ] at htmp
          exact htmp.symm
        have hm_gt : e + k < m := by omega
        by_cases he0 : e = 0
        · by_cases hk0 : k = 0
          · have hv1_0 : padicValInt ℓ L₁ = 0 := by omega
            have hv1'_2m : padicValInt ℓ L₁' = 2 * m := by omega
            exact ⟨fun _ ↦ hv1_0 ▸ Even.zero, fun _ ↦ ⟨m, by linarith⟩⟩
          · exact (hnot_e0_m1_k1 ⟨he0, by omega, by omega⟩).elim
        · rcases he_pos_facts (by omega) (by omega) with
            ⟨hy1Z_nz, hYz1_nz, hrhs_nz, hvyZ, hvYz, hvrhs⟩
          have hk_eq_e : k = e := by
            by_contra hkne
            rcases lt_or_gt_of_ne hkne with hke | hek
            · -- 2*k < 2*e and 2*k < m, contradicting (y₁*Z)^2 = (Y*z₁)^2 + rhs!
              have hid' : (Y * z₁) ^ 2 + P * D * (X * y₁ + Y * x₁) = (y₁ * Z) ^ 2 := by
                linarith [hdiff_id]
              have hd1 : (ℓ : ℤ) ^ (2 * k + 1) ∣ (Y * z₁) ^ 2 :=
                (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
              have hd2 : (ℓ : ℤ) ^ (2 * k + 1) ∣ P * D * (X * y₁ + Y * x₁) :=
                (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
              have hd3 : (ℓ : ℤ) ^ (2 * k + 1) ∣ (y₁ * Z) ^ 2 := hid' ▸ dvd_add hd1 hd2
              rcases (padicValInt_dvd_iff _ _).mp hd3 with h0 | hle
              · exact pow_ne_zero 2 hy1Z_nz h0
              · omega
            · -- 2*e < 2*k and 2*e < m, contradicting (y₁*Z)^2 - rhs = (Y*z₁)^2!
              have hid' : (y₁ * Z) ^ 2 - P * D * (X * y₁ + Y * x₁) = (Y * z₁) ^ 2 := by
                linarith [hdiff_id]
              have hd1 : (ℓ : ℤ) ^ (2 * e + 1) ∣ (y₁ * Z) ^ 2 :=
                (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
              have hd2 : (ℓ : ℤ) ^ (2 * e + 1) ∣ P * D * (X * y₁ + Y * x₁) :=
                (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
              have hd3 : (ℓ : ℤ) ^ (2 * e + 1) ∣ (Y * z₁) ^ 2 := hid' ▸ dvd_sub hd1 hd2
              rcases (padicValInt_dvd_iff _ _).mp hd3 with h0 | hle
              · exact pow_ne_zero 2 hYz1_nz h0
              · omega
          have hv1_even : padicValInt ℓ L₁ = 2 * e := by omega
          have hv1'_even : padicValInt ℓ L₁' = 2 * (m - e) := by omega
          exact ⟨fun _ ↦ ⟨e, by omega⟩, fun _ ↦ ⟨m - e, by omega⟩⟩
      · -- padicValInt ℓ L₁ = padicValInt ℓ L₁' = m!
        have hv1_m : padicValInt ℓ L₁ = m := by omega
        have hm_le_ek : m ≤ e + k := by
          have hd1 : (ℓ : ℤ) ^ m ∣ L₁ := (padicValInt_dvd_iff m L₁).mpr (Or.inr (by omega))
          have hd2 : (ℓ : ℤ) ^ m ∣ L₁' := (padicValInt_dvd_iff m L₁').mpr (Or.inr (by omega))
          have hdsum : (ℓ : ℤ) ^ m ∣ 2 * z₁ * Z := hsum1 ▸ dvd_add hd1 hd2
          rcases (padicValInt_dvd_iff m (2 * z₁ * Z)).mp hdsum with h0 | hle
          · exact (h2zZ_nz h0).elim
          · omega
        have hm_even : Even m := by
          by_cases hm0 : m = 0
          · exact hm0 ▸ Even.zero
          · by_cases he0 : e = 0
            · exact (hnot_e0_m1_k1 ⟨he0, by omega, by omega⟩).elim
            · rcases he_pos_facts (by omega) (by omega) with
                ⟨hy1Z_nz, hYz1_nz, hrhs_nz, hvyZ, hvYz, hvrhs⟩
              by_cases hke : k = e
              · have hd1 : (ℓ : ℤ) ^ (2 * e) ∣ (y₁ * Z) ^ 2 :=
                  (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
                have hd2 : (ℓ : ℤ) ^ (2 * e) ∣ (Y * z₁) ^ 2 :=
                  (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
                have hd3 : (ℓ : ℤ) ^ (2 * e) ∣ P * D * (X * y₁ + Y * x₁) :=
                  hdiff_id ▸ dvd_sub hd1 hd2
                rcases (padicValInt_dvd_iff _ _).mp hd3 with h0 | hle
                · exact (hrhs_nz h0).elim
                · have : m = 2 * e := by omega
                  exact ⟨e, by omega⟩
              · rcases lt_or_gt_of_ne hke with hlt_ke | hgt_ke
                · have hv_diff : padicValInt ℓ ((y₁ * Z) ^ 2 + (-(Y * z₁) ^ 2)) = 2 * k := by
                    have hneg_nz : -((Y * z₁) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hYz1_nz)
                    have hv_neg : padicValInt ℓ (-((Y * z₁) ^ 2)) = 2 * e := by
                      simpa [padicValInt] using hvYz
                    rw [padicValInt_add_eq_left_of_lt (pow_ne_zero 2 hy1Z_nz) hneg_nz
                      (by rw [← sub_eq_add_neg, hdiff_id]; exact hrhs_nz) (by omega), hvyZ]
                  rw [← sub_eq_add_neg, hdiff_id, hvrhs] at hv_diff
                  exact ⟨k, by omega⟩
                · have hv_diff : padicValInt ℓ (-((Y * z₁) ^ 2) + (y₁ * Z) ^ 2) = 2 * e := by
                    have hneg_nz : -((Y * z₁) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hYz1_nz)
                    have hv_neg : padicValInt ℓ (-((Y * z₁) ^ 2)) = 2 * e := by
                      simpa [padicValInt] using hvYz
                    rw [padicValInt_add_eq_left_of_lt hneg_nz (pow_ne_zero 2 hy1Z_nz)
                      (by rw [add_comm, ← sub_eq_add_neg, hdiff_id]; exact hrhs_nz) (by omega),
                      hv_neg]
                  rw [add_comm, ← sub_eq_add_neg, hdiff_id, hvrhs] at hv_diff
                  exact ⟨e, by omega⟩
        exact ⟨fun _ ↦ hv1_m ▸ hm_even, fun _ ↦ heq ▸ hv1_m ▸ hm_even⟩
      · -- Symmetric case padicValInt ℓ L₁' < padicValInt ℓ L₁!
        have hv1' : padicValInt ℓ L₁' = e + k := by
          have htmp := padicValInt_add_eq_left_of_lt hL1'_nz hL1_nz
            (by rw [add_comm, hsum1]; exact h2zZ_nz) hgt
          rw [add_comm, hsum1, hv_2zZ] at htmp
          exact htmp.symm
        have hm_gt : e + k < m := by omega
        by_cases he0 : e = 0
        · by_cases hk0 : k = 0
          · exact ⟨fun _ ↦ ⟨m, by omega⟩, fun _ ↦ (show padicValInt ℓ L₁' = 0 by omega) ▸ Even.zero⟩
          · exact (hnot_e0_m1_k1 ⟨he0, by omega, by omega⟩).elim
        · rcases he_pos_facts (by omega) (by omega) with
            ⟨hy1Z_nz, hYz1_nz, _, hvyZ, hvYz, hvrhs⟩
          have hk_eq_e : k = e := by
            by_contra hkne
            rcases lt_or_gt_of_ne hkne with hke | hek
            · have hid' : (Y * z₁) ^ 2 + P * D * (X * y₁ + Y * x₁) = (y₁ * Z) ^ 2 := by
                linarith [hdiff_id]
              have hd1 : (ℓ : ℤ) ^ (2 * k + 1) ∣ (Y * z₁) ^ 2 :=
                (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
              have hd2 : (ℓ : ℤ) ^ (2 * k + 1) ∣ P * D * (X * y₁ + Y * x₁) :=
                (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
              have hd3 : (ℓ : ℤ) ^ (2 * k + 1) ∣ (y₁ * Z) ^ 2 := hid' ▸ dvd_add hd1 hd2
              rcases (padicValInt_dvd_iff _ _).mp hd3 with h0 | hle
              · exact pow_ne_zero 2 hy1Z_nz h0
              · omega
            · have hid' : (y₁ * Z) ^ 2 - P * D * (X * y₁ + Y * x₁) = (Y * z₁) ^ 2 := by
                linarith [hdiff_id]
              have hd1 : (ℓ : ℤ) ^ (2 * e + 1) ∣ (y₁ * Z) ^ 2 :=
                (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
              have hd2 : (ℓ : ℤ) ^ (2 * e + 1) ∣ P * D * (X * y₁ + Y * x₁) :=
                (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))
              have hd3 : (ℓ : ℤ) ^ (2 * e + 1) ∣ (Y * z₁) ^ 2 := hid' ▸ dvd_sub hd1 hd2
              rcases (padicValInt_dvd_iff _ _).mp hd3 with h0 | hle
              · exact pow_ne_zero 2 hYz1_nz h0
              · omega
          exact ⟨fun _ ↦ ⟨m - e, by omega⟩, fun _ ↦ ⟨e, by omega⟩⟩
  exact ⟨hL4_even.1, hL4_even.2, hL3_even.1, hL3_even.2, hL1_even.1, hL1_even.2⟩

/-! ## Section C: True Adelic `4`-Selmer Lift Obstruction on Twin Corank-Two Curves -/

/-- A nonzero squarefree integer `d` whose odd prime factors all divide `P` or `q`. -/
def IsBadSupportedSquarefree (P q d : ℤ) : Prop :=
  d ≠ 0 ∧ Squarefree d.natAbs ∧
    ∀ p : ℕ, p.Prime → p ∣ d.natAbs → p = 2 ∨ (p : ℤ) ∣ P ∨ (p : ℤ) ∣ q

/-- Cassels first-conic tangent `4`-covering lift condition at a field `K` (`ℝ` or `ℚ_[ℓ]`). -/
def FirstTangentLiftAt (K : Type*) [Field K] (P q x₁ y₁ z₁ d₁ : ℤ) (x y z w : K) : Prop :=
  let L₁ := tangentFirst P q x₁ y₁ z₁ x y z
  let L₁' := tangentFirstDual P q x₁ y₁ z₁ x y z
  let L₄ := tangentDiag z w
  let L₄' := tangentDiagDual z w
  ∃ u : K, u ≠ 0 ∧ (
    L₁ * L₄ = (d₁ : K) * u ^ 2 ∨
    (P : K) * (q : K) * L₁' * L₄ = (d₁ : K) * u ^ 2 ∨
    2 * (q : K) * L₁ * L₄' = (d₁ : K) * u ^ 2 ∨
    2 * (P : K) * (q : K) ^ 2 * L₁' * L₄' = (d₁ : K) * u ^ 2)

/-- Cassels Gaussian-biquadratic tangent `4`-covering lift condition at a field `K`
(`ℝ` or `ℚ_[ℓ]`). -/
def GaussianTangentLiftAt (K : Type*) [Field K] (P q uP vP d₃ : ℤ) (x _y z w : K) : Prop :=
  let L₃ := tangentGaussian P uP vP x z w
  let L₃' := tangentGaussianDual P uP vP x z w
  let L₄ := tangentDiag z w
  let L₄' := tangentDiagDual z w
  ∃ u : K, u ≠ 0 ∧ (
    L₃ * L₄ = (d₃ : K) * u ^ 2 ∨
    L₃' * L₄ = (d₃ : K) * u ^ 2 ∨
    2 * (q : K) * L₃ * L₄' = (d₃ : K) * u ^ 2 ∨
    2 * (q : K) * L₃' * L₄' = (d₃ : K) * u ^ 2)

/-- True adelic `4`-Selmer lift `(d₁, d₃)` on the diagonal `2`-covering `C_{P, P}` over
`ℝ × ∏_{ℓ prime} ℚ_[ℓ]`. -/
def AdelicFourCoveringLift (P q uP vP x₁ y₁ z₁ d₁ d₃ : ℤ) : Prop :=
  IsBadSupportedSquarefree P q d₁ ∧
  IsBadSupportedSquarefree P q d₃ ∧
  (∃ x y z w : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
    (P : ℝ) * x ^ 2 + (q : ℝ) * y ^ 2 = z ^ 2 ∧
    (P : ℝ) * x ^ 2 - (q : ℝ) * y ^ 2 = w ^ 2 ∧
    FirstTangentLiftAt ℝ P q x₁ y₁ z₁ d₁ x y z w ∧
    GaussianTangentLiftAt ℝ P q uP vP d₃ x y z w) ∧
  (∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ x y z w : ℚ_[ℓ], (x ≠ 0 ∨ y ≠ 0) ∧
    (P : ℚ_[ℓ]) * x ^ 2 + (q : ℚ_[ℓ]) * y ^ 2 = z ^ 2 ∧
    (P : ℚ_[ℓ]) * x ^ 2 - (q : ℚ_[ℓ]) * y ^ 2 = w ^ 2 ∧
    FirstTangentLiftAt ℚ_[ℓ] P q x₁ y₁ z₁ d₁ x y z w ∧
    GaussianTangentLiftAt ℚ_[ℓ] P q uP vP d₃ x y z w)

private theorem badSupported_of_even_primes {P q B : ℤ}
    (hB_nz : B ≠ 0)
    (heven : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ P → ¬ (ℓ : ℤ) ∣ q →
      Even (padicValInt ℓ B)) :
    ∃ d s : ℤ, d ≠ 0 ∧ s ≠ 0 ∧ B = d * s ^ 2 ∧ IsBadSupportedSquarefree P q d := by
  obtain ⟨a, b, ha_pos, hb_pos, hab, ha_sf⟩ := Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr hB_nz)
  let sgn : ℤ := if 0 < B then 1 else -1
  let d : ℤ := sgn * (a : ℤ)
  let s : ℤ := (b : ℤ)
  have hsgn_nz : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  have hd_nz : d ≠ 0 := mul_ne_zero hsgn_nz (Int.natCast_ne_zero.mpr ha_pos.ne')
  have hs_nz : s ≠ 0 := Int.natCast_ne_zero.mpr hb_pos.ne'
  have hB_eq : B = d * s ^ 2 := by
    have hnat : (B.natAbs : ℤ) = (a : ℤ) * (b : ℤ) ^ 2 := by
      exact_mod_cast (by linarith [hab] : B.natAbs = a * b ^ 2)
    rcases lt_trichotomy B 0 with hneg | h0 | hpos
    · have hsgn_eq : sgn = -1 := by dsimp [sgn]; split_ifs with h <;> [linarith; rfl]
      have hB_abs : (B.natAbs : ℤ) = -B := Int.ofNat_natAbs_of_nonpos hneg.le
      dsimp only [d, s]; rw [hsgn_eq]; linarith [hnat, hB_abs]
    · exact (hB_nz h0).elim
    · have hsgn_eq : sgn = 1 := by dsimp [sgn]; split_ifs with h <;> [rfl; linarith]
      have hB_abs : (B.natAbs : ℤ) = B := Int.natAbs_of_nonneg hpos.le
      dsimp only [d, s]; rw [hsgn_eq]; linarith [hnat, hB_abs]
  have hd_abs : d.natAbs = a := by
    dsimp only [d, sgn]
    split_ifs <;> simp
  refine ⟨d, s, hd_nz, hs_nz, hB_eq, hd_nz, hd_abs ▸ ha_sf, ?_⟩
  intro p hp hp_dvd
  rw [hd_abs] at hp_dvd
  by_contra hbad
  push Not at hbad
  rcases hbad with ⟨hp2, hpP, hpq⟩
  have : Fact p.Prime := ⟨hp⟩
  have hev := heven p hp2 hpP hpq
  have hpa_val : padicValInt p (a : ℤ) = 1 := by
    have hnd2 : ¬ p ^ 2 ∣ a := fun hd2 ↦
      hp.ne_one (Nat.isUnit_iff.mp (ha_sf p (by simpa [sq] using hd2)))
    have hv_nat : padicValNat p a = 1 := by
      have hv_ge : 1 ≤ padicValNat p a :=
        (padicValNat_dvd_iff_le ha_pos.ne').mp (by simpa using hp_dvd)
      have hv_lt : padicValNat p a < 2 := by
        by_contra hge
        exact hnd2 ((padicValNat_dvd_iff_le ha_pos.ne').mpr (by omega))
      omega
    simpa [padicValInt, Int.natAbs_natCast] using hv_nat
  have hval_B : padicValInt p B = padicValInt p d + 2 * padicValInt p s := by
    rw [hB_eq, padicValInt.mul hd_nz (pow_ne_zero 2 hs_nz), sq, padicValInt.mul hs_nz hs_nz, two_mul]
  have hval_d : padicValInt p d = 1 := by
    have hd_sgn : padicValInt p sgn = 0 := by
      dsimp [sgn]; split_ifs <;> simp [padicValInt]
    rw [show d = sgn * (a : ℤ) from rfl, padicValInt.mul hsgn_nz (Int.natCast_ne_zero.mpr ha_pos.ne'),
      hd_sgn, zero_add, hpa_val]
  rw [hval_d] at hval_B
  rcases hev with ⟨k, hk⟩
  omega

/-- Every primitive integral global point `(X, Y, Z, W)` on `C_{P, P}` induces a true
adelic `4`-covering lift `(d₁, d₃)` supported only on primes dividing `2 P q`. -/
theorem global_diagonal_implies_adelicFourCoveringLift {P uP vP q x₁ y₁ z₁ X Y Z W : ℤ}
    (hP_pos : 0 < P) (hq_pos : 0 < q)
    (hgauss : P = uP ^ 2 + vP ^ 2)
    (hcone : P * x₁ ^ 2 + q * y₁ ^ 2 = z₁ ^ 2) (hz₁_nz : z₁ ≠ 0) (hcop₁ : Int.gcd x₁ y₁ = 1)
    (hZ : P * X ^ 2 + q * Y ^ 2 = Z ^ 2) (hW : P * X ^ 2 - q * Y ^ 2 = W ^ 2)
    (hcopXY : Int.gcd X Y = 1) :
    ∃ d₁ d₃ : ℤ, AdelicFourCoveringLift P q uP vP x₁ y₁ z₁ d₁ d₃ := by
  have hXY_nz : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra h0; push Not at h0; rw [h0.1, h0.2] at hcopXY; norm_num at hcopXY
  have hX_nz : X ≠ 0 := by
    intro h0; rw [h0] at hW
    have : q * Y ^ 2 + W ^ 2 = 0 := by linarith
    have hY0 : Y = 0 := by nlinarith [sq_nonneg Y, sq_nonneg W]
    exact hXY_nz.elim (fun hx ↦ hx h0) (fun hy ↦ hy hY0)
  have hZ_nz : Z ≠ 0 := by
    intro h0; rw [h0] at hZ; have : 0 < X ^ 2 := sq_pos_of_ne_zero hX_nz
    nlinarith [sq_nonneg Y]
  set L₁ := tangentFirst P q x₁ y₁ z₁ X Y Z
  set L₁' := tangentFirstDual P q x₁ y₁ z₁ X Y Z
  set L₃ := tangentGaussian P uP vP X Z W
  set L₃' := tangentGaussianDual P uP vP X Z W
  set L₄ := tangentDiag Z W
  set L₄' := tangentDiagDual Z W
  have hL1_or : L₁ ≠ 0 ∨ L₁' ≠ 0 := by
    by_contra h0; push Not at h0
    have hsum : L₁ + L₁' = 2 * z₁ * Z := by
      dsimp [L₁, L₁', tangentFirst, tangentFirstDual]; push_cast; ring
    rw [h0.1, h0.2] at hsum
    exact mul_ne_zero (mul_ne_zero (by norm_num) hz₁_nz) hZ_nz hsum.symm
  have hL3_or : L₃ ≠ 0 ∨ L₃' ≠ 0 := by
    by_contra h0; push Not at h0
    have hsum : L₃ + L₃' = 4 * P * X := by
      dsimp [L₃, L₃', tangentGaussian, tangentGaussianDual]; push_cast; ring
    rw [h0.1, h0.2] at hsum
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hP_pos)) hX_nz hsum.symm
  have hL4_or : L₄ ≠ 0 ∨ L₄' ≠ 0 := by
    by_contra h0; push Not at h0
    have hsum : L₄ + L₄' = 2 * Z := by dsimp [L₄, L₄', tangentDiag, tangentDiagDual]; ring
    rw [h0.1, h0.2] at hsum
    exact mul_ne_zero (by norm_num) hZ_nz hsum.symm
  have hPq_nz : P * q ≠ 0 := mul_ne_zero (ne_of_gt hP_pos) (ne_of_gt hq_pos)
  have h2q_nz : 2 * q ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt hq_pos)
  -- Pick nonzero branches B₁, B₃ and factor out squares!
  have hB1_exists : ∃ B₁ : ℤ, B₁ ≠ 0 ∧
      (B₁ = L₁ * L₄ ∨ B₁ = P * q * L₁' * L₄ ∨ B₁ = 2 * q * L₁ * L₄' ∨
        B₁ = 2 * P * q ^ 2 * L₁' * L₄') ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ P → ¬ (ℓ : ℤ) ∣ q →
        Even (padicValInt ℓ B₁)) := by
    have hev := fun (ℓ : ℕ) [Fact ℓ.Prime] hodd hPnd hqnd ↦
      cassels_tangent_even_val_outside_bad_primes (ℓ := ℓ) hodd hP_pos hq_pos hPnd hqnd
        hgauss hcone hz₁_nz hcop₁ hZ hW hcopXY
    have h2nd : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ 2 := fun ℓ _ hodd hd ↦ by
      rcases (Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hd) with h1 | h2
      · exact ‹Fact ℓ.Prime›.out.ne_one h1
      · exact hodd h2
    rcases hL1_or with h1 | h1' <;> rcases hL4_or with h4 | h4'
    · refine ⟨L₁ * L₄, mul_ne_zero h1 h4, Or.inl rfl, fun ℓ _ hodd hPnd hqnd ↦ ?_⟩
      have h := hev ℓ hodd hPnd hqnd
      rw [padicValInt.mul h1 h4]
      exact (h.2.2.2.2.1 h1).add (h.1 h4)
    · refine ⟨2 * q * L₁ * L₄', mul_ne_zero (mul_ne_zero h2q_nz h1) h4',
        Or.inr (Or.inr (Or.inl rfl)), fun ℓ _ hodd hPnd hqnd ↦ ?_⟩
      have h := hev ℓ hodd hPnd hqnd
      have hv2q : padicValInt ℓ (2 * q) = 0 := by
        rw [padicValInt.mul (by norm_num) (ne_of_gt hq_pos)]
        have hnd2 := h2nd ℓ hodd
        have hval0 : ∀ a : ℤ, ¬ (ℓ : ℤ) ∣ a → padicValInt ℓ a = 0 := fun a ha ↦ by
          by_contra hv
          have hd1 : (ℓ : ℤ) ^ 1 ∣ a := (padicValInt_dvd_iff 1 a).mpr (Or.inr (by omega))
          exact ha (by simpa using hd1)
        rw [hval0 2 hnd2, hval0 q hqnd]
      rw [mul_assoc (2 * q), padicValInt.mul h2q_nz (mul_ne_zero h1 h4'), hv2q, zero_add,
        padicValInt.mul h1 h4']
      exact (h.2.2.2.2.1 h1).add (h.2.1 h4')
    · refine ⟨P * q * L₁' * L₄, mul_ne_zero (mul_ne_zero hPq_nz h1') h4,
        Or.inr (Or.inl rfl), fun ℓ _ hodd hPnd hqnd ↦ ?_⟩
      have h := hev ℓ hodd hPnd hqnd
      have hvPq : padicValInt ℓ (P * q) = 0 := by
        have hval0 : ∀ a : ℤ, ¬ (ℓ : ℤ) ∣ a → padicValInt ℓ a = 0 := fun a ha ↦ by
          by_contra hv
          have hd1 : (ℓ : ℤ) ^ 1 ∣ a := (padicValInt_dvd_iff 1 a).mpr (Or.inr (by omega))
          exact ha (by simpa using hd1)
        rw [padicValInt.mul (ne_of_gt hP_pos) (ne_of_gt hq_pos), hval0 P hPnd, hval0 q hqnd]
      rw [mul_assoc (P * q), padicValInt.mul hPq_nz (mul_ne_zero h1' h4), hvPq, zero_add,
        padicValInt.mul h1' h4]
      exact (h.2.2.2.2.2 h1').add (h.1 h4)
    · refine ⟨2 * P * q ^ 2 * L₁' * L₄',
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hP_pos))
          (pow_ne_zero 2 (ne_of_gt hq_pos))) h1') h4',
        Or.inr (Or.inr (Or.inr rfl)), fun ℓ _ hodd hPnd hqnd ↦ ?_⟩
      have h := hev ℓ hodd hPnd hqnd
      have hval0 : ∀ a : ℤ, ¬ (ℓ : ℤ) ∣ a → padicValInt ℓ a = 0 := fun a ha ↦ by
        by_contra hv
        have hd1 : (ℓ : ℤ) ^ 1 ∣ a := (padicValInt_dvd_iff 1 a).mpr (Or.inr (by omega))
        exact ha (by simpa using hd1)
      have hcoeff_nz : 2 * P * q ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hP_pos)) (pow_ne_zero 2 (ne_of_gt hq_pos))
      have hv_coeff : padicValInt ℓ (2 * P * q ^ 2) = 0 := by
        rw [padicValInt.mul (mul_ne_zero (by norm_num) (ne_of_gt hP_pos))
            (pow_ne_zero 2 (ne_of_gt hq_pos)),
          padicValInt.mul (by norm_num) (ne_of_gt hP_pos),
          sq, padicValInt.mul (ne_of_gt hq_pos) (ne_of_gt hq_pos),
          hval0 2 (h2nd ℓ hodd), hval0 P hPnd, hval0 q hqnd]
      rw [mul_assoc (2 * P * q ^ 2), padicValInt.mul hcoeff_nz (mul_ne_zero h1' h4'),
        hv_coeff, zero_add, padicValInt.mul h1' h4']
      exact (h.2.2.2.2.2 h1').add (h.2.1 h4')
  have hB3_exists : ∃ B₃ : ℤ, B₃ ≠ 0 ∧
      (B₃ = L₃ * L₄ ∨ B₃ = L₃' * L₄ ∨ B₃ = 2 * q * L₃ * L₄' ∨ B₃ = 2 * q * L₃' * L₄') ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ P → ¬ (ℓ : ℤ) ∣ q →
        Even (padicValInt ℓ B₃)) := by
    have hev := fun (ℓ : ℕ) [Fact ℓ.Prime] hodd hPnd hqnd ↦
      cassels_tangent_even_val_outside_bad_primes (ℓ := ℓ) hodd hP_pos hq_pos hPnd hqnd
        hgauss hcone hz₁_nz hcop₁ hZ hW hcopXY
    have h2nd : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 → ¬ (ℓ : ℤ) ∣ 2 := fun ℓ _ hodd hd ↦ by
      rcases (Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hd) with h1 | h2
      · exact ‹Fact ℓ.Prime›.out.ne_one h1
      · exact hodd h2
    have hval0 : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (a : ℤ), ¬ (ℓ : ℤ) ∣ a → padicValInt ℓ a = 0 :=
      fun ℓ _ a ha ↦ by
        by_contra hv
        have hd1 : (ℓ : ℤ) ^ 1 ∣ a := (padicValInt_dvd_iff 1 a).mpr (Or.inr (by omega))
        exact ha (by simpa using hd1)
    rcases hL3_or with h3 | h3' <;> rcases hL4_or with h4 | h4'
    · refine ⟨L₃ * L₄, mul_ne_zero h3 h4, Or.inl rfl, fun ℓ _ hodd hPnd hqnd ↦ ?_⟩
      have h := hev ℓ hodd hPnd hqnd
      rw [padicValInt.mul h3 h4]
      exact (h.2.2.1 h3).add (h.1 h4)
    · refine ⟨2 * q * L₃ * L₄', mul_ne_zero (mul_ne_zero h2q_nz h3) h4',
        Or.inr (Or.inr (Or.inl rfl)), fun ℓ _ hodd hPnd hqnd ↦ ?_⟩
      have h := hev ℓ hodd hPnd hqnd
      have hv2q : padicValInt ℓ (2 * q) = 0 := by
        rw [padicValInt.mul (by norm_num) (ne_of_gt hq_pos),
          hval0 ℓ 2 (h2nd ℓ hodd), hval0 ℓ q hqnd]
      rw [mul_assoc (2 * q), padicValInt.mul h2q_nz (mul_ne_zero h3 h4'), hv2q, zero_add,
        padicValInt.mul h3 h4']
      exact (h.2.2.1 h3).add (h.2.1 h4')
    · refine ⟨L₃' * L₄, mul_ne_zero h3' h4, Or.inr (Or.inl rfl), fun ℓ _ hodd hPnd hqnd ↦ ?_⟩
      have h := hev ℓ hodd hPnd hqnd
      rw [padicValInt.mul h3' h4]
      exact (h.2.2.2.1 h3').add (h.1 h4)
    · refine ⟨2 * q * L₃' * L₄', mul_ne_zero (mul_ne_zero h2q_nz h3') h4',
        Or.inr (Or.inr (Or.inr rfl)), fun ℓ _ hodd hPnd hqnd ↦ ?_⟩
      have h := hev ℓ hodd hPnd hqnd
      have hv2q : padicValInt ℓ (2 * q) = 0 := by
        rw [padicValInt.mul (by norm_num) (ne_of_gt hq_pos),
          hval0 ℓ 2 (h2nd ℓ hodd), hval0 ℓ q hqnd]
      rw [mul_assoc (2 * q), padicValInt.mul h2q_nz (mul_ne_zero h3' h4'), hv2q, zero_add,
        padicValInt.mul h3' h4']
      exact (h.2.2.2.1 h3').add (h.2.1 h4')
  rcases hB1_exists with ⟨B₁, hB1_nz, hB1_branch, hB1_even⟩
  rcases hB3_exists with ⟨B₃, hB3_nz, hB3_branch, hB3_even⟩
  obtain ⟨d₁, s₁, _hd1_nz, hs1_nz, hB1_eq, hd1_sup⟩ := badSupported_of_even_primes hB1_nz hB1_even
  obtain ⟨d₃, s₃, _hd3_nz, hs3_nz, hB3_eq, hd3_sup⟩ := badSupported_of_even_primes hB3_nz hB3_even
  refine ⟨d₁, d₃, hd1_sup, hd3_sup, ?_, ?_⟩
  · refine ⟨(X : ℝ), (Y : ℝ), (Z : ℝ), (W : ℝ), ?_, ?_, ?_, ?_, ?_⟩
    · rcases hXY_nz with hx | hy
      · exact Or.inl (Int.cast_ne_zero.mpr hx)
      · exact Or.inr (Int.cast_ne_zero.mpr hy)
    · exact_mod_cast hZ
    · exact_mod_cast hW
    · refine ⟨(s₁ : ℝ), Int.cast_ne_zero.mpr hs1_nz, ?_⟩
      have hcast := congrArg (Int.cast : ℤ → ℝ) hB1_eq
      rcases hB1_branch with h | h | h | h <;> rw [h] at hcast
      · exact Or.inl (by simpa [L₁, L₄, tangentFirst, tangentDiag] using hcast)
      · exact Or.inr (Or.inl (by simpa [L₁', L₄, tangentFirstDual, tangentDiag] using hcast))
      · exact Or.inr (Or.inr (Or.inl (by simpa [L₁, L₄', tangentFirst, tangentDiagDual] using hcast)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [L₁', L₄', tangentFirstDual, tangentDiagDual] using hcast)))
    · refine ⟨(s₃ : ℝ), Int.cast_ne_zero.mpr hs3_nz, ?_⟩
      have hcast := congrArg (Int.cast : ℤ → ℝ) hB3_eq
      rcases hB3_branch with h | h | h | h <;> rw [h] at hcast
      · exact Or.inl (by simpa [L₃, L₄, tangentGaussian, tangentDiag] using hcast)
      · exact Or.inr (Or.inl (by simpa [L₃', L₄, tangentGaussianDual, tangentDiag] using hcast))
      · exact Or.inr (Or.inr (Or.inl (by simpa [L₃, L₄', tangentGaussian, tangentDiagDual] using hcast)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [L₃', L₄', tangentGaussianDual, tangentDiagDual] using hcast)))
  · intro ℓ _
    refine ⟨(X : ℚ_[ℓ]), (Y : ℚ_[ℓ]), (Z : ℚ_[ℓ]), (W : ℚ_[ℓ]), ?_, ?_, ?_, ?_, ?_⟩
    · rcases hXY_nz with hx | hy
      · exact Or.inl (Int.cast_ne_zero.mpr hx)
      · exact Or.inr (Int.cast_ne_zero.mpr hy)
    · exact_mod_cast hZ
    · exact_mod_cast hW
    · refine ⟨(s₁ : ℚ_[ℓ]), Int.cast_ne_zero.mpr hs1_nz, ?_⟩
      have hcast := congrArg (Int.cast : ℤ → ℚ_[ℓ]) hB1_eq
      rcases hB1_branch with h | h | h | h <;> rw [h] at hcast
      · exact Or.inl (by simpa [L₁, L₄, tangentFirst, tangentDiag] using hcast)
      · exact Or.inr (Or.inl (by simpa [L₁', L₄, tangentFirstDual, tangentDiag] using hcast))
      · exact Or.inr (Or.inr (Or.inl (by simpa [L₁, L₄', tangentFirst, tangentDiagDual] using hcast)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [L₁', L₄', tangentFirstDual, tangentDiagDual] using hcast)))
    · refine ⟨(s₃ : ℚ_[ℓ]), Int.cast_ne_zero.mpr hs3_nz, ?_⟩
      have hcast := congrArg (Int.cast : ℤ → ℚ_[ℓ]) hB3_eq
      rcases hB3_branch with h | h | h | h <;> rw [h] at hcast
      · exact Or.inl (by simpa [L₃, L₄, tangentGaussian, tangentDiag] using hcast)
      · exact Or.inr (Or.inl (by simpa [L₃', L₄, tangentGaussianDual, tangentDiag] using hcast))
      · exact Or.inr (Or.inr (Or.inl (by simpa [L₃, L₄', tangentGaussian, tangentDiagDual] using hcast)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [L₃', L₄', tangentGaussianDual, tangentDiagDual] using hcast)))

/-- On the rank-two twin `congruentCurve (185 * 11)` (`n = 2035`), the adelic `4`-covering
lift `(d₁, d₃) = (10, 22)` survives everywhere over `ℝ × ∏ ℚ_[ℓ]`. -/
theorem adelicFourCoveringLift_survives_rankPair_twin :
    AdelicFourCoveringLift 185 11 (-11) 8 1 1 14 10 22 := by
  refine ⟨⟨by norm_num, ?_, ?_⟩, ⟨by norm_num, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    have hx' : x * x ∣ 10 := by simpa using hx
    have hle : x ≤ 10 := Nat.le_of_dvd (by norm_num) (dvd_trans ⟨x, rfl⟩ hx')
    interval_cases x <;> first | exact absurd hx' (by decide) | exact isUnit_one
  · intro p hp hd
    have hle : p ≤ 10 := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> first | exact absurd hp (by decide) | exact absurd hd (by decide) | decide
  · intro x hx
    have hx' : x * x ∣ 22 := by simpa using hx
    have hle : x ≤ 22 := Nat.le_of_dvd (by norm_num) (dvd_trans ⟨x, rfl⟩ hx')
    interval_cases x <;> first | exact absurd hx' (by decide) | exact isUnit_one
  · intro p hp hd
    have hle : p ≤ 22 := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> first | exact absurd hp (by decide) | exact absurd hd (by decide) | decide
  · refine ⟨1, 4, 19, 3, Or.inl one_ne_zero, by norm_num, by norm_num, ?_, ?_⟩
    · refine ⟨33, by norm_num, Or.inl ?_⟩
      unfold tangentFirst tangentDiag; norm_num
    · refine ⟨16, by norm_num, Or.inl ?_⟩
      unfold tangentGaussian tangentDiag; norm_num
  · intro ℓ _
    refine ⟨1, 4, 19, 3, Or.inl one_ne_zero, by norm_num, by norm_num, ?_, ?_⟩
    · refine ⟨33, by norm_num, Or.inl ?_⟩
      unfold tangentFirst tangentDiag; norm_num
    · refine ⟨16, by norm_num, Or.inl ?_⟩
      unfold tangentGaussian tangentDiag; norm_num

def boolFactor (b : Bool) (p : ℤ) : ℤ :=
  if b then p else 1

private theorem dvd_two_five_thirtySeven_oneThreeNine_of_badSupported {d : ℤ}
    (hd : IsBadSupportedSquarefree 185 139 d) :
    d.natAbs ∣ 2 * 5 * 37 * 139 := by
  rcases hd with ⟨hd_nz, hd_sf, hd_pr⟩
  have hS : ∀ m : ℕ, m ≠ 0 → Squarefree m →
      (∀ p : ℕ, p.Prime → p ∣ m → p ∣ 2 * 5 * 37 * 139) → m ∣ 2 * 5 * 37 * 139 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm_nz hm_sf hm_pr
      by_cases hm1 : m = 1
      · rw [hm1]; exact one_dvd _
      · have hm_gt : 1 < m := by omega
        let p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm_gt.ne'
        have hp_dvd : p ∣ m := Nat.minFac_dvd m
        have hp_dvd_S : p ∣ 2 * 5 * 37 * 139 := hm_pr p hp hp_dvd
        let m' := m / p
        have hm_eq : p * m' = m := Nat.mul_div_cancel' hp_dvd
        have hm'_lt : m' < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm_nz) hp.one_lt
        have hm'_nz : m' ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hm_eq; exact hm_nz hm_eq.symm
        have hm'_sf : Squarefree m' := hm_sf.squarefree_of_dvd ⟨p, by rw [← hm_eq, mul_comm]⟩
        have hm'_dvd_S : m' ∣ 2 * 5 * 37 * 139 :=
          ih m' hm'_lt hm'_nz hm'_sf (fun q hq hqm ↦ hm_pr q hq (dvd_trans hqm ⟨p, by rw [← hm_eq, mul_comm]⟩))
        have hp_ndvd_m' : ¬ p ∣ m' := fun hpm' ↦
          hp.ne_one (Nat.isUnit_iff.mp (hm_sf p (by
            have : p * p ∣ p * m' := Nat.mul_dvd_mul_left p hpm'
            rwa [hm_eq] at this)))
        have hcop : p.Coprime m' := hp.coprime_iff_not_dvd.mpr hp_ndvd_m'
        rw [← hm_eq]
        exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd_S hm'_dvd_S
  refine hS d.natAbs (Int.natAbs_ne_zero.mpr hd_nz) hd_sf ?_
  intro p hp hpd
  rcases hd_pr p hp hpd with rfl | hP | hq
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl 5) 37) 139
  · have hPnat : p ∣ 185 := Int.natCast_dvd.mp (by simpa using hP)
    have : p ∣ 5 * 37 := by simpa using hPnat
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this 2) 139
  · have hqnat : p ∣ 139 := Int.natCast_dvd.mp (by simpa using hq)
    exact dvd_mul_of_dvd_right hqnat _

private theorem badSupported_one_eight_five_cases {d : ℤ}
    (hd : IsBadSupportedSquarefree 185 139 d) :
    ∃ s a₂ a₅ a₃₇ a₁₃₉ : Bool,
      d = (if s then 1 else -1) *
        boolFactor a₂ 2 * boolFactor a₅ 5 * boolFactor a₃₇ 37 * boolFactor a₁₃₉ 139 := by
  have hdvd := dvd_two_five_thirtySeven_oneThreeNine_of_badSupported hd
  have hpeel : ∀ (p q m : ℕ), p.Prime → p.Coprime q → m ∣ p * q →
      ∃ b : Bool, ∃ m' : ℕ, m' ∣ q ∧ (m : ℤ) = boolFactor b p * (m' : ℤ) := by
    intro p q m hp hcop hm
    by_cases hpm : p ∣ m
    · refine ⟨true, m / p, ?_, ?_⟩
      · exact (Nat.mul_dvd_mul_iff_left hp.pos).mp (by rwa [Nat.mul_div_cancel' hpm])
      · simp only [boolFactor, ↓reduceIte]
        exact_mod_cast (Nat.mul_div_cancel' hpm).symm
    · refine ⟨false, m, ?_, ?_⟩
      · exact (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hpm)).dvd_of_dvd_mul_left hm
      · simp [boolFactor]
  rcases hpeel 2 (5 * 37 * 139) d.natAbs Nat.prime_two (by decide) (by simpa [mul_assoc] using hdvd) with
    ⟨a₂, m₂, hm₂, h₂⟩
  rcases hpeel 5 (37 * 139) m₂ (by decide) (by decide) hm₂ with ⟨a₅, m₅, hm₅, h₅⟩
  rcases hpeel 37 139 m₅ (by decide) (by decide) hm₅ with ⟨a₃₇, m₃₇, hm₃₇, h₃₇⟩
  rcases hpeel 139 1 m₃₇ (by decide) (by decide) (by simpa using hm₃₇) with ⟨a₁₃₉, m₁₃₉, hm₁₃₉, h₁₃₉⟩
  have hm₁₃₉_eq : m₁₃₉ = 1 := Nat.dvd_one.mp hm₁₃₉
  have hm : (d.natAbs : ℤ) =
      boolFactor a₂ 2 * boolFactor a₅ 5 * boolFactor a₃₇ 37 * boolFactor a₁₃₉ 139 := by
    rw [h₂, h₅, h₃₇, h₁₃₉, hm₁₃₉_eq]
    simp only [Nat.cast_one, mul_one]
    ring
  rcases Int.natAbs_eq d with hpos | hneg
  · refine ⟨true, a₂, a₅, a₃₇, a₁₃₉, ?_⟩
    rw [hpos, hm]; simp [boolFactor]
  · refine ⟨false, a₂, a₅, a₃₇, a₁₃₉, ?_⟩
    rw [hneg, hm]; cases a₂ <;> cases a₅ <;> cases a₃₇ <;> cases a₁₃₉ <;> norm_num [boolFactor]

private theorem exists_primitive_padicInt_of_padic_diagonal {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    {P q uP vP x₁ y₁ z₁ d₁ d₃ : ℤ}
    {x y z w : ℚ_[ℓ]} (hxy : x ≠ 0 ∨ y ≠ 0)
    (hZ : (P : ℚ_[ℓ]) * x ^ 2 + (q : ℚ_[ℓ]) * y ^ 2 = z ^ 2)
    (hW : (P : ℚ_[ℓ]) * x ^ 2 - (q : ℚ_[ℓ]) * y ^ 2 = w ^ 2)
    (hL1 : FirstTangentLiftAt ℚ_[ℓ] P q x₁ y₁ z₁ d₁ x y z w)
    (hL3 : GaussianTangentLiftAt ℚ_[ℓ] P q uP vP d₃ x y z w) :
    ∃ X Y Z W : ℤ_[ℓ],
      (¬ (ℓ : ℤ_[ℓ]) ∣ X ∨ ¬ (ℓ : ℤ_[ℓ]) ∣ Y) ∧
      (P : ℤ_[ℓ]) * X ^ 2 + (q : ℤ_[ℓ]) * Y ^ 2 = Z ^ 2 ∧
      (P : ℤ_[ℓ]) * X ^ 2 - (q : ℤ_[ℓ]) * Y ^ 2 = W ^ 2 ∧
      FirstTangentLiftAt ℚ_[ℓ] P q x₁ y₁ z₁ d₁ (X : ℚ_[ℓ]) (Y : ℚ_[ℓ]) (Z : ℚ_[ℓ]) (W : ℚ_[ℓ]) ∧
      GaussianTangentLiftAt ℚ_[ℓ] P q uP vP d₃ (X : ℚ_[ℓ]) (Y : ℚ_[ℓ]) (Z : ℚ_[ℓ]) (W : ℚ_[ℓ]) := by
  classical
  let m : ℤ :=
    if x = 0 then y.valuation
    else if y = 0 then x.valuation
    else min x.valuation y.valuation
  let t : ℚ_[ℓ] := (ℓ : ℚ_[ℓ]) ^ (-m)
  have ht_nz : t ≠ 0 := zpow_ne_zero (-m) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  have ht_val : t.valuation = -m := by
    dsimp [t]
    rw [Padic.valuation_zpow, Padic.valuation_p]
    ring
  let x' := t * x
  let y' := t * y
  let z' := t * z
  let w' := t * w
  have hm_le_x : x ≠ 0 → m ≤ x.valuation := by
    intro hx0
    dsimp [m]
    split_ifs with h1 h2
    · exact absurd h1 hx0
    · rfl
    · exact min_le_left _ _
  have hm_le_y : y ≠ 0 → m ≤ y.valuation := by
    intro hy0
    dsimp [m]
    split_ifs <;> first | rfl | contradiction | exact min_le_right _ _
  have hx'_le : ‖x'‖ ≤ 1 := by
    by_cases hx0 : x = 0
    · simp [x', hx0]
    · rw [Padic.norm_le_one_iff_val_nonneg]
      dsimp [x']
      rw [Padic.valuation_mul ht_nz hx0, ht_val]
      linarith [hm_le_x hx0]
  have hy'_le : ‖y'‖ ≤ 1 := by
    by_cases hy0 : y = 0
    · simp [y', hy0]
    · rw [Padic.norm_le_one_iff_val_nonneg]
      dsimp [y']
      rw [Padic.valuation_mul ht_nz hy0, ht_val]
      linarith [hm_le_y hy0]
  have hZ' : (P : ℚ_[ℓ]) * x' ^ 2 + (q : ℚ_[ℓ]) * y' ^ 2 = z' ^ 2 := by
    dsimp [x', y', z']
    calc (P : ℚ_[ℓ]) * (t * x) ^ 2 + (q : ℚ_[ℓ]) * (t * y) ^ 2
      _ = t ^ 2 * ((P : ℚ_[ℓ]) * x ^ 2 + (q : ℚ_[ℓ]) * y ^ 2) := by ring
      _ = t ^ 2 * z ^ 2 := by rw [hZ]
      _ = (t * z) ^ 2 := by ring
  have hW' : (P : ℚ_[ℓ]) * x' ^ 2 - (q : ℚ_[ℓ]) * y' ^ 2 = w' ^ 2 := by
    dsimp [x', y', w']
    calc (P : ℚ_[ℓ]) * (t * x) ^ 2 - (q : ℚ_[ℓ]) * (t * y) ^ 2
      _ = t ^ 2 * ((P : ℚ_[ℓ]) * x ^ 2 - (q : ℚ_[ℓ]) * y ^ 2) := by ring
      _ = t ^ 2 * w ^ 2 := by rw [hW]
      _ = (t * w) ^ 2 := by ring
  have hPx'_le : ‖(P : ℚ_[ℓ]) * x' ^ 2‖ ≤ 1 := by
    rw [norm_mul, sq, norm_mul]
    exact mul_le_one₀ (Padic.norm_int_le_one P)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_one₀ hx'_le (norm_nonneg _) hx'_le)
  have hqy'_le : ‖(q : ℚ_[ℓ]) * y' ^ 2‖ ≤ 1 := by
    rw [norm_mul, sq, norm_mul]
    exact mul_le_one₀ (Padic.norm_int_le_one q)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_one₀ hy'_le (norm_nonneg _) hy'_le)
  have hz'_le : ‖z'‖ ≤ 1 := by
    have hsq : ‖z'‖ ^ 2 ≤ 1 := by
      have h1 : ‖z' ^ 2‖ = ‖z'‖ ^ 2 := by rw [sq, norm_mul, sq]
      rw [← h1, ← hZ']
      exact (Padic.nonarchimedean _ _).trans (max_le hPx'_le hqy'_le)
    nlinarith [norm_nonneg z']
  have hw'_le : ‖w'‖ ≤ 1 := by
    have hsq : ‖w'‖ ^ 2 ≤ 1 := by
      have h1 : ‖w' ^ 2‖ = ‖w'‖ ^ 2 := by rw [sq, norm_mul, sq]
      rw [← h1, ← hW', sub_eq_add_neg]
      exact (Padic.nonarchimedean _ _).trans (max_le hPx'_le (by rw [norm_neg]; exact hqy'_le))
    nlinarith [norm_nonneg w']
  let X : ℤ_[ℓ] := Padic.lift x' hx'_le
  let Y : ℤ_[ℓ] := Padic.lift y' hy'_le
  let Z : ℤ_[ℓ] := Padic.lift z' hz'_le
  let W : ℤ_[ℓ] := Padic.lift w' hw'_le
  have hX_coe : (X : ℚ_[ℓ]) = x' := rfl
  have hY_coe : (Y : ℚ_[ℓ]) = y' := rfl
  have hZ_coe : (Z : ℚ_[ℓ]) = z' := rfl
  have hW_coe : (W : ℚ_[ℓ]) = w' := rfl
  refine ⟨X, Y, Z, W, ?_, ?_, ?_, ?_, ?_⟩
  · have hprim : ‖X‖ = 1 ∨ ‖Y‖ = 1 := by
      by_cases hx0 : x = 0
      · have hy0 : y ≠ 0 := hxy.elim (fun h ↦ (h hx0).elim) id
        right
        have hy'_nz : y' ≠ 0 := mul_ne_zero ht_nz hy0
        have hm_eq : m = y.valuation := by dsimp [m]; split_ifs <;> first | contradiction | rfl
        have hy'_val : y'.valuation = 0 := by
          dsimp [y']; rw [Padic.valuation_mul ht_nz hy0, ht_val, hm_eq]; ring
        rw [PadicInt.norm_def, hY_coe, Padic.norm_eq_zpow_neg_valuation hy'_nz, hy'_val]
        simp
      · by_cases hy0 : y = 0
        · left
          have hx'_nz : x' ≠ 0 := mul_ne_zero ht_nz hx0
          have hm_eq : m = x.valuation := by dsimp [m]; split_ifs <;> first | contradiction | rfl
          have hx'_val : x'.valuation = 0 := by
            dsimp [x']; rw [Padic.valuation_mul ht_nz hx0, ht_val, hm_eq]; ring
          rw [PadicInt.norm_def, hX_coe, Padic.norm_eq_zpow_neg_valuation hx'_nz, hx'_val]
          simp
        · rcases le_total x.valuation y.valuation with hle | hle
          · left
            have hx'_nz : x' ≠ 0 := mul_ne_zero ht_nz hx0
            have hm_eq : m = x.valuation := by
              dsimp [m]; split_ifs <;> first | contradiction | exact min_eq_left hle
            have hx'_val : x'.valuation = 0 := by
              dsimp [x']; rw [Padic.valuation_mul ht_nz hx0, ht_val, hm_eq]; ring
            rw [PadicInt.norm_def, hX_coe, Padic.norm_eq_zpow_neg_valuation hx'_nz, hx'_val]
            simp
          · right
            have hy'_nz : y' ≠ 0 := mul_ne_zero ht_nz hy0
            have hm_eq : m = y.valuation := by
              dsimp [m]; split_ifs <;> first | contradiction | exact min_eq_right hle
            have hy'_val : y'.valuation = 0 := by
              dsimp [y']; rw [Padic.valuation_mul ht_nz hy0, ht_val, hm_eq]; ring
            rw [PadicInt.norm_def, hY_coe, Padic.norm_eq_zpow_neg_valuation hy'_nz, hy'_val]
            simp
    rcases hprim with hX1 | hY1
    · left; rw [← PadicInt.norm_lt_one_iff_dvd]; linarith
    · right; rw [← PadicInt.norm_lt_one_iff_dvd]; linarith
  · apply PadicInt.ext; push_cast; exact hZ'
  · apply PadicInt.ext; push_cast; exact hW'
  · rcases hL1 with ⟨u, hu_nz, hbr⟩
    refine ⟨t * u, mul_ne_zero ht_nz hu_nz, ?_⟩
    have hL1_scale : tangentFirst P q x₁ y₁ z₁ x' y' z' = t * tangentFirst P q x₁ y₁ z₁ x y z := by
      dsimp [x', y', z', tangentFirst]; ring
    have hL1p_scale : tangentFirstDual P q x₁ y₁ z₁ x' y' z' = t * tangentFirstDual P q x₁ y₁ z₁ x y z := by
      dsimp [x', y', z', tangentFirstDual]; ring
    have hL4_scale : tangentDiag z' w' = t * tangentDiag z w := by
      dsimp [z', w', tangentDiag]; ring
    have hL4p_scale : tangentDiagDual z' w' = t * tangentDiagDual z w := by
      dsimp [z', w', tangentDiagDual]; ring
    rw [hX_coe, hY_coe, hZ_coe, hW_coe]
    rcases hbr with h | h | h | h
    · left; rw [hL1_scale, hL4_scale]; linear_combination t ^ 2 * h
    · right; left; rw [hL1p_scale, hL4_scale]; linear_combination t ^ 2 * h
    · right; right; left; rw [hL1_scale, hL4p_scale]; linear_combination t ^ 2 * h
    · right; right; right; rw [hL1p_scale, hL4p_scale]; linear_combination t ^ 2 * h
  · rcases hL3 with ⟨u, hu_nz, hbr⟩
    refine ⟨t * u, mul_ne_zero ht_nz hu_nz, ?_⟩
    have hL3_scale : tangentGaussian P uP vP x' z' w' = t * tangentGaussian P uP vP x z w := by
      dsimp [x', z', w', tangentGaussian]; ring
    have hL3p_scale : tangentGaussianDual P uP vP x' z' w' = t * tangentGaussianDual P uP vP x z w := by
      dsimp [x', z', w', tangentGaussianDual]; ring
    have hL4_scale : tangentDiag z' w' = t * tangentDiag z w := by
      dsimp [z', w', tangentDiag]; ring
    have hL4p_scale : tangentDiagDual z' w' = t * tangentDiagDual z w := by
      dsimp [z', w', tangentDiagDual]; ring
    rw [hX_coe, hZ_coe, hW_coe]
    rcases hbr with h | h | h | h
    · left; rw [hL3_scale, hL4_scale]; linear_combination t ^ 2 * h
    · right; left; rw [hL3p_scale, hL4_scale]; linear_combination t ^ 2 * h
    · right; right; left; rw [hL3_scale, hL4p_scale]; linear_combination t ^ 2 * h
    · right; right; right; rw [hL3p_scale, hL4p_scale]; linear_combination t ^ 2 * h

private theorem padicInt_dvd_iff_toZModPow_eq_zero {ℓ : ℕ} [Fact ℓ.Prime] (k : ℕ) (x : ℤ_[ℓ]) :
    (ℓ : ℤ_[ℓ]) ^ k ∣ x ↔ PadicInt.toZModPow k x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

private theorem padicInt_valuation_eq_one_of_dvd_not_dvd {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {x : ℤ_[ℓ]}
    (h1 : (ℓ : ℤ_[ℓ]) ∣ x) (h2 : ¬ (ℓ : ℤ_[ℓ]) ^ 2 ∣ x) : x.valuation = 1 := by
  have hx_nz : x ≠ 0 := fun h0 ↦ h2 (h0 ▸ dvd_zero _)
  have hge1 : 1 ≤ x.valuation :=
    (PadicInt.mem_span_pow_iff_le_valuation x hx_nz 1).mp (Ideal.mem_span_singleton.mpr (by simpa using h1))
  have hlt2 : x.valuation < 2 := by
    by_contra hge2
    exact h2 (Ideal.mem_span_singleton.mp ((PadicInt.mem_span_pow_iff_le_valuation x hx_nz 2).mpr (by omega)))
  omega

private theorem padicInt_valuation_eq_two_of_dvd_not_dvd {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {x : ℤ_[ℓ]}
    (h2 : (ℓ : ℤ_[ℓ]) ^ 2 ∣ x) (h3 : ¬ (ℓ : ℤ_[ℓ]) ^ 3 ∣ x) : x.valuation = 2 := by
  have hx_nz : x ≠ 0 := fun h0 ↦ h3 (h0 ▸ dvd_zero _)
  have hge2 : 2 ≤ x.valuation :=
    (PadicInt.mem_span_pow_iff_le_valuation x hx_nz 2).mp (Ideal.mem_span_singleton.mpr h2)
  have hlt3 : x.valuation < 3 := by
    by_contra hge3
    exact h3 (Ideal.mem_span_singleton.mp ((PadicInt.mem_span_pow_iff_le_valuation x hx_nz 3).mpr (by omega)))
  omega

private theorem padicTwo_odd_val_of_gaussianLift {d₃ : ℤ} (hd₃ : d₃ ≠ 0)
    {X Y Z W : ℤ_[2]} (hprim : ¬ (2 : ℤ_[2]) ∣ X ∨ ¬ (2 : ℤ_[2]) ∣ Y)
    (hZ : (185 : ℤ_[2]) * X ^ 2 + 139 * Y ^ 2 = Z ^ 2)
    (hW : (185 : ℤ_[2]) * X ^ 2 - 139 * Y ^ 2 = W ^ 2)
    (hL3 : GaussianTangentLiftAt ℚ_[2] 185 139 (-11) 8 d₃ (X : ℚ_[2]) (Y : ℚ_[2]) (Z : ℚ_[2]) (W : ℚ_[2])) :
    Odd (padicValInt 2 d₃) := by
  let x₈ := PadicInt.toZModPow 3 X
  let y₈ := PadicInt.toZModPow 3 Y
  let z₈ := PadicInt.toZModPow 3 Z
  let w₈ := PadicInt.toZModPow 3 W
  have hZ₈ : (185 : ZMod (2 ^ 3)) * x₈ ^ 2 + 139 * y₈ ^ 2 = z₈ ^ 2 := by
    have h := congrArg (PadicInt.toZModPow 3) hZ
    simpa only [map_add, map_mul, map_pow, map_ofNat, x₈, y₈, z₈] using h
  have hW₈ : (185 : ZMod (2 ^ 3)) * x₈ ^ 2 - 139 * y₈ ^ 2 = w₈ ^ 2 := by
    have h := congrArg (PadicInt.toZModPow 3) hW
    simpa only [map_sub, map_mul, map_pow, map_ofNat, x₈, y₈, w₈] using h
  have hcast_val : ∀ T : ℤ_[2], (PadicInt.toZModPow 1 T).val = (PadicInt.toZModPow 3 T).val % 2 := by
    intro T
    rw [← PadicInt.cast_toZModPow 1 3 (by norm_num) T]
    change (ZMod.cast (PadicInt.toZModPow 3 T) : ZMod 2).val = _
    rw [ZMod.cast_eq_val, ZMod.val_natCast]
  have hprim₈ : x₈.val % 2 = 1 ∨ y₈.val % 2 = 1 := by
    have hproj : ∀ T : ℤ_[2], ¬ (2 : ℤ_[2]) ∣ T → (PadicInt.toZModPow 3 T).val % 2 = 1 := by
      intro T hnd
      have h1 : PadicInt.toZModPow 1 T ≠ 0 := by
        intro h0
        exact hnd (by simpa using (padicInt_dvd_iff_toZModPow_eq_zero 1 T).mpr h0)
      have hval1 := hcast_val T
      have hlt2 : (PadicInt.toZModPow 1 T).val < 2 := (PadicInt.toZModPow 1 T).val_lt
      have hne0 : (PadicInt.toZModPow 1 T).val ≠ 0 := fun h0 ↦
        h1 (ZMod.val_injective (2 ^ 1) (by simpa using h0))
      omega
    rcases hprim with hX | hY
    · exact Or.inl (hproj X hX)
    · exact Or.inr (hproj Y hY)
  have hmod8_step : ∀ a b c d : ZMod (2 ^ 3),
      (a.val % 2 = 1 ∨ b.val % 2 = 1) →
      (185 : ZMod (2 ^ 3)) * a ^ 2 + 139 * b ^ 2 = c ^ 2 →
      (185 : ZMod (2 ^ 3)) * a ^ 2 - 139 * b ^ 2 = d ^ 2 →
      a.val % 2 = 1 ∧ b.val % 4 = 0 ∧ c.val % 2 = 1 ∧ d.val % 2 = 1 := by
    decide
  rcases hmod8_step x₈ y₈ z₈ w₈ hprim₈ hZ₈ hW₈ with ⟨hx_odd, hy_m4, hz_odd, hw_odd⟩
  have hndvd_of_odd : ∀ T : ℤ_[2], (PadicInt.toZModPow 3 T).val % 2 = 1 → ¬ (2 : ℤ_[2]) ∣ T := by
    intro T hodd hd
    have h1 : PadicInt.toZModPow 1 T = 0 :=
      (padicInt_dvd_iff_toZModPow_eq_zero 1 T).mp (by simpa using hd)
    have hval1 := hcast_val T
    rw [h1] at hval1
    simp at hval1
    omega
  have hX_ndvd : ¬ (2 : ℤ_[2]) ∣ X := hndvd_of_odd X hx_odd
  have hZ_ndvd : ¬ (2 : ℤ_[2]) ∣ Z := hndvd_of_odd Z hz_odd
  have hW_ndvd : ¬ (2 : ℤ_[2]) ∣ W := hndvd_of_odd W hw_odd
  have h4Y : (2 : ℤ_[2]) ^ 2 ∣ Y := by
    rw [show (2 : ℤ_[2]) ^ 2 = ((2 : ℕ) : ℤ_[2]) ^ 2 by norm_num, padicInt_dvd_iff_toZModPow_eq_zero]
    rw [← PadicInt.cast_toZModPow 2 3 (by norm_num) Y]
    change ((y₈.val : ZMod (2 ^ 2)) = 0)
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero hy_m4
  -- Now exhibit a nonzero branch in ℤ_[2] with valuation = 3 (odd)!
  let L₃ : ℤ_[2] := tangentGaussian 185 (-11) 8 X Z W
  let L₃' : ℤ_[2] := tangentGaussianDual 185 (-11) 8 X Z W
  let L₄ : ℤ_[2] := tangentDiag Z W
  let L₄' : ℤ_[2] := tangentDiagDual Z W
  have hprod4 : L₄ * L₄' = 2 * 139 * Y ^ 2 := by
    simpa [L₄, L₄'] using tangentDiag_mul_dual (R := ℤ_[2]) (P := 185) (q := 139) hZ hW
  have hsum4 : L₄ + L₄' = 2 * Z := by dsimp [L₄, L₄', tangentDiag, tangentDiagDual]; ring
  have hprod3 : L₃ * L₃' = ((-19 : ℤ_[2]) * Z + 3 * W) ^ 2 := by
    have htmp := tangentGaussian_mul_dual (R := ℤ_[2]) (P := 185) (uP := -11) (vP := 8) (q := 139)
      (by norm_num) hZ hW
    dsimp [L₃, L₃']
    convert htmp using 2
    push_cast; ring
  have hsum3 : L₃ + L₃' = 4 * 185 * X := by
    dsimp [L₃, L₃', tangentGaussian, tangentGaussianDual]; push_cast; ring
  have hnot4_2Z : ¬ (2 : ℤ_[2]) ^ 2 ∣ 2 * Z := by
    rintro ⟨k, hk⟩
    have hZ_eq : (2 : ℤ_[2]) * Z = 2 * (2 * k) := by rw [hk]; ring
    have hZ_dvd : Z = 2 * k := mul_left_cancel₀ (by norm_num) hZ_eq
    exact hZ_ndvd ⟨k, hZ_dvd⟩
  have h2_sum4 : (2 : ℤ_[2]) ∣ L₄ + L₄' := by rw [hsum4]; exact dvd_mul_right 2 Z
  have h16_prod4 : (2 : ℤ_[2]) ^ 4 ∣ L₄ * L₄' := by
    rw [hprod4]
    rcases h4Y with ⟨Y₁, rfl⟩
    refine ⟨139 * 2 * Y₁ ^ 2, by ring⟩
  have hex_odd_branch : ∃ B : ℤ_[2], B ≠ 0 ∧ Odd (B : ℚ_[2]).valuation ∧
      (B = L₃ * L₄ ∨ B = L₃' * L₄ ∨ B = 2 * 139 * L₃ * L₄' ∨ B = 2 * 139 * L₃' * L₄') := by
    by_cases h4L4 : (2 : ℤ_[2]) ^ 2 ∣ L₄
    · have hnd4_L4p : ¬ (2 : ℤ_[2]) ^ 2 ∣ L₄' := by
        intro h4L4p; exact hnot4_2Z (hsum4 ▸ dvd_add h4L4 h4L4p)
      have h2_L4p : (2 : ℤ_[2]) ∣ L₄' := by
        have : L₄' = (L₄ + L₄') - L₄ := by ring
        rw [this]; exact dvd_sub h2_sum4 (dvd_trans ⟨2, by ring⟩ h4L4)
      have hv_L4p : L₄'.valuation = 1 := padicInt_valuation_eq_one_of_dvd_not_dvd h2_L4p hnd4_L4p
      have h4_lin3 : (2 : ℤ_[2]) ^ 2 ∣ (-3 : ℤ_[2]) * Z - 19 * W := by
        have : (-3 : ℤ_[2]) * Z - 19 * W = (-3) * L₄ - 16 * W := by
          dsimp [L₄, tangentDiag]; ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_right h4L4 _) ⟨4 * W, by ring⟩
      have h2_L3 : (2 : ℤ_[2]) ∣ L₃ := by
        have : L₃ = 2 * (185 * X) + ((-3 : ℤ_[2]) * Z - 19 * W) := by
          dsimp [L₃, tangentGaussian]; push_cast; ring
        rw [this]; exact dvd_add ⟨185 * X, rfl⟩ (dvd_trans ⟨2, by ring⟩ h4_lin3)
      have hnd4_L3 : ¬ (2 : ℤ_[2]) ^ 2 ∣ L₃ := by
        intro h4L3
        have h4_370X : (2 : ℤ_[2]) ^ 2 ∣ 2 * (185 * X) := by
          have : 2 * (185 * X) = L₃ - ((-3 : ℤ_[2]) * Z - 19 * W) := by
            dsimp [L₃, tangentGaussian]; push_cast; ring
          rw [this]; exact dvd_sub h4L3 h4_lin3
        rcases h4_370X with ⟨k, hk⟩
        have h185X : (185 : ℤ_[2]) * X = 2 * k :=
          mul_left_cancel₀ (by norm_num : (2 : ℤ_[2]) ≠ 0) (by linear_combination hk)
        have h185_nd : ¬ (2 : ℤ_[2]) ∣ 185 := by
          intro h
          have h0 : PadicInt.toZModPow 1 (185 : ℤ_[2]) = 0 :=
            (padicInt_dvd_iff_toZModPow_eq_zero 1 185).mp (by simpa using h)
          rw [map_ofNat] at h0
          revert h0; decide
        have h2_185X : (2 : ℤ_[2]) ∣ (185 : ℤ_[2]) * X := ⟨k, h185X⟩
        have h185_dvd_X : (2 : ℤ_[2]) ∣ X :=
          (PadicInt.prime_p (p := 2) |>.dvd_or_dvd (by simpa using h2_185X)).resolve_left h185_nd
        exact hX_ndvd h185_dvd_X
      have hv_L3 : L₃.valuation = 1 := padicInt_valuation_eq_one_of_dvd_not_dvd h2_L3 hnd4_L3
      have h139_val : (139 : ℤ_[2]).valuation = 0 := by
        have h139_nd : ¬ (2 : ℤ_[2]) ∣ 139 := by
          intro h
          have h0 : PadicInt.toZModPow 1 (139 : ℤ_[2]) = 0 :=
            (padicInt_dvd_iff_toZModPow_eq_zero 1 139).mp (by simpa using h)
          rw [map_ofNat] at h0
          revert h0; decide
        have hnz : (139 : ℤ_[2]) ≠ 0 := by norm_num
        by_contra hv
        exact h139_nd (Ideal.mem_span_singleton.mp ((PadicInt.mem_span_pow_iff_le_valuation 139 hnz 1).mpr (by omega)))
      have hL3_nz : L₃ ≠ 0 := fun h0 ↦ by rw [h0] at hv_L3; simp at hv_L3
      have hL4p_nz : L₄' ≠ 0 := fun h0 ↦ by rw [h0] at hv_L4p; simp at hv_L4p
      have hB_nz : (2 * 139 * L₃ * L₄' : ℤ_[2]) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hL3_nz) hL4p_nz
      refine ⟨2 * 139 * L₃ * L₄', hB_nz, ?_, Or.inr (Or.inr (Or.inl rfl))⟩
      rw [PadicInt.valuation_coe]
      have hv2 : (2 : ℤ_[2]).valuation = 1 := PadicInt.valuation_p
      rw [PadicInt.valuation_mul (mul_ne_zero (by norm_num) hL3_nz) hL4p_nz,
        PadicInt.valuation_mul (by norm_num) hL3_nz,
        PadicInt.valuation_mul (by norm_num) (by norm_num),
        hv2, h139_val, hv_L3, hv_L4p]
      exact ⟨1, by norm_num⟩
    · -- Case ¬ 4 ∣ L₄: then v₂(L₄) = 1 and 4 ∣ L₄', so 16 ∣ L₃ * L₃' while v₂(L₃ + L₃') = 2!
      have h2_L4 : (2 : ℤ_[2]) ∣ L₄ := by
        have hZ1 : PadicInt.toZModPow 1 Z = 1 := by
          have h0 : PadicInt.toZModPow 1 Z ≠ 0 := fun hz ↦
            hZ_ndvd (by simpa using (padicInt_dvd_iff_toZModPow_eq_zero 1 Z).mpr hz)
          have : ∀ a : ZMod (2 ^ 1), a ≠ 0 → a = 1 := by decide
          exact this _ h0
        have hW1 : PadicInt.toZModPow 1 W = 1 := by
          have h0 : PadicInt.toZModPow 1 W ≠ 0 := fun hw ↦
            hW_ndvd (by simpa using (padicInt_dvd_iff_toZModPow_eq_zero 1 W).mpr hw)
          have : ∀ a : ZMod (2 ^ 1), a ≠ 0 → a = 1 := by decide
          exact this _ h0
        have hm : PadicInt.toZModPow 1 L₄ = 0 := by
          dsimp [L₄, tangentDiag]; rw [map_add, hZ1, hW1]; decide
        simpa using (padicInt_dvd_iff_toZModPow_eq_zero 1 L₄).mpr hm
      have hv_L4 : L₄.valuation = 1 := padicInt_valuation_eq_one_of_dvd_not_dvd h2_L4 h4L4
      have hL4_nz : L₄ ≠ 0 := fun h0 ↦ by rw [h0] at hv_L4; simp at hv_L4
      have h4_L4p : (2 : ℤ_[2]) ^ 2 ∣ L₄' := by
        by_cases hL4p_nz : L₄' = 0
        · rw [hL4p_nz]; exact dvd_zero _
        · have hsum_val : (L₄ * L₄').valuation ≥ 4 := by
            have hnz : L₄ * L₄' ≠ 0 := mul_ne_zero hL4_nz hL4p_nz
            exact (PadicInt.mem_span_pow_iff_le_valuation _ hnz 4).mp (Ideal.mem_span_singleton.mpr h16_prod4)
          rw [PadicInt.valuation_mul hL4_nz hL4p_nz, hv_L4] at hsum_val
          exact Ideal.mem_span_singleton.mp ((PadicInt.mem_span_pow_iff_le_valuation L₄' hL4p_nz 2).mpr (by omega))
      have h16_prod3 : (2 : ℤ_[2]) ^ 4 ∣ L₃ * L₃' := by
        rw [hprod3]
        have h4_S3 : (2 : ℤ_[2]) ^ 2 ∣ (-19 : ℤ_[2]) * Z + 3 * W := by
          have : (-19 : ℤ_[2]) * Z + 3 * W = (-16 : ℤ_[2]) * Z - 3 * L₄' := by
            dsimp [L₄', tangentDiagDual]; ring
          rw [this]; exact dvd_sub ⟨-4 * Z, by ring⟩ (dvd_mul_of_dvd_right h4_L4p 3)
        rcases h4_S3 with ⟨S, hS⟩
        rw [hS]; refine ⟨S ^ 2, by ring⟩
      have hnot8_sum3 : ¬ (2 : ℤ_[2]) ^ 3 ∣ L₃ + L₃' := by
        rw [hsum3]
        rintro ⟨k, hk⟩
        have h185X : (185 : ℤ_[2]) * X = 2 * k :=
          mul_left_cancel₀ (by norm_num : (4 : ℤ_[2]) ≠ 0) (by linear_combination hk)
        have h185_nd : ¬ (2 : ℤ_[2]) ∣ 185 := by
          intro h
          have h0 : PadicInt.toZModPow 1 (185 : ℤ_[2]) = 0 :=
            (padicInt_dvd_iff_toZModPow_eq_zero 1 185).mp (by simpa using h)
          rw [map_ofNat] at h0
          revert h0; decide
        exact hX_ndvd ((PadicInt.prime_p (p := 2) |>.dvd_or_dvd ⟨k, h185X⟩).resolve_left h185_nd)
      have h4_sum3 : (2 : ℤ_[2]) ^ 2 ∣ L₃ + L₃' := by rw [hsum3]; exact ⟨185 * X, by ring⟩
      by_cases h8_L3 : (2 : ℤ_[2]) ^ 3 ∣ L₃
      · have hnd8_L3p : ¬ (2 : ℤ_[2]) ^ 3 ∣ L₃' := fun h8 ↦ hnot8_sum3 (dvd_add h8_L3 h8)
        have h4_L3p : (2 : ℤ_[2]) ^ 2 ∣ L₃' := by
          have : L₃' = (L₃ + L₃') - L₃ := by ring
          rw [this]; exact dvd_sub h4_sum3 (dvd_trans ⟨2, by ring⟩ h8_L3)
        have hv_L3p : L₃'.valuation = 2 := padicInt_valuation_eq_two_of_dvd_not_dvd h4_L3p hnd8_L3p
        have hL3p_nz : L₃' ≠ 0 := fun h0 ↦ by rw [h0] at hv_L3p; simp at hv_L3p
        refine ⟨L₃' * L₄, mul_ne_zero hL3p_nz hL4_nz, ?_, Or.inr (Or.inl rfl)⟩
        rw [PadicInt.valuation_coe, PadicInt.valuation_mul hL3p_nz hL4_nz, hv_L3p, hv_L4]
        exact ⟨1, by norm_num⟩
      · have h4_L3 : (2 : ℤ_[2]) ^ 2 ∣ L₃ := by
          by_contra hnd4_L3
          have hL3_nz : L₃ ≠ 0 := fun h0 ↦ hnd4_L3 (h0 ▸ dvd_zero _)
          have hv_L3_lt : L₃.valuation < 2 := by
            by_contra hge2
            exact hnd4_L3 (Ideal.mem_span_singleton.mp ((PadicInt.mem_span_pow_iff_le_valuation L₃ hL3_nz 2).mpr (by omega)))
          have hnd4_L3p : ¬ (2 : ℤ_[2]) ^ 2 ∣ L₃' := by
            intro h4_L3p
            have : (2 : ℤ_[2]) ^ 2 ∣ L₃ := by
              have : L₃ = (L₃ + L₃') - L₃' := by ring
              rw [this]; exact dvd_sub h4_sum3 h4_L3p
            exact hnd4_L3 this
          have hL3p_nz : L₃' ≠ 0 := fun h0 ↦ hnd4_L3p (h0 ▸ dvd_zero _)
          have hv_L3p_lt : L₃'.valuation < 2 := by
            by_contra hge2
            exact hnd4_L3p (Ideal.mem_span_singleton.mp ((PadicInt.mem_span_pow_iff_le_valuation L₃' hL3p_nz 2).mpr (by omega)))
          have hval_prod : (L₃ * L₃').valuation ≥ 4 :=
            (PadicInt.mem_span_pow_iff_le_valuation _ (mul_ne_zero hL3_nz hL3p_nz) 4).mp
              (Ideal.mem_span_singleton.mpr h16_prod3)
          rw [PadicInt.valuation_mul hL3_nz hL3p_nz] at hval_prod
          omega
        have hv_L3 : L₃.valuation = 2 := padicInt_valuation_eq_two_of_dvd_not_dvd h4_L3 h8_L3
        have hL3_nz : L₃ ≠ 0 := fun h0 ↦ by rw [h0] at hv_L3; simp at hv_L3
        refine ⟨L₃ * L₄, mul_ne_zero hL3_nz hL4_nz, ?_, Or.inl rfl⟩
        rw [PadicInt.valuation_coe, PadicInt.valuation_mul hL3_nz hL4_nz, hv_L3, hv_L4]
        exact ⟨1, by norm_num⟩
  -- Transfer oddness of valuation from B* to the branch B witnessing d₃ * u²!
  rcases hex_odd_branch with ⟨Bstar, hBstar_nz, hBstar_odd, hBstar_br⟩
  rcases hL3 with ⟨u, hu_nz, hbr⟩
  have hd3_nz_q : (d₃ : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr hd₃
  have hBstar_nz_q : (Bstar : ℚ_[2]) ≠ 0 := PadicInt.coe_ne_zero.mpr hBstar_nz
  have hval_d3 : (d₃ : ℚ_[2]).valuation = padicValInt 2 d₃ := Padic.valuation_intCast d₃
  have hsame_parity : ∀ B : ℚ_[2], B ≠ 0 →
      (B = (L₃ : ℚ_[2]) * (L₄ : ℚ_[2]) ∨ B = (L₃' : ℚ_[2]) * (L₄ : ℚ_[2]) ∨
       B = 2 * 139 * (L₃ : ℚ_[2]) * (L₄' : ℚ_[2]) ∨
       B = 2 * 139 * (L₃' : ℚ_[2]) * (L₄' : ℚ_[2])) →
      (B.valuation - (Bstar : ℚ_[2]).valuation) % 2 = 0 := by
    intro B hB_nz hB_br
    -- Product B * Bstar is a square in ℚ_[2] up to nonzero factors!
    have hcoe2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl
    have hcoe139 : ((139 : ℤ_[2]) : ℚ_[2]) = 139 := rfl
    have hcoe19 : ((19 : ℤ_[2]) : ℚ_[2]) = 19 := rfl
    have hcoe3 : ((3 : ℤ_[2]) : ℚ_[2]) = 3 := rfl
    have hprod3_q : (L₃ : ℚ_[2]) * (L₃' : ℚ_[2]) =
        ((-19 : ℚ_[2]) * (Z : ℚ_[2]) + 3 * (W : ℚ_[2])) ^ 2 := by
      have h := congrArg ((↑) : ℤ_[2] → ℚ_[2]) hprod3
      simpa [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_pow,
        PadicInt.coe_neg, hcoe19, hcoe3] using h
    have hprod4_q : (L₄ : ℚ_[2]) * (L₄' : ℚ_[2]) = 2 * 139 * (Y : ℚ_[2]) ^ 2 := by
      have h := congrArg ((↑) : ℤ_[2] → ℚ_[2]) hprod4
      simpa [PadicInt.coe_mul, PadicInt.coe_pow, hcoe2, hcoe139] using h
    have hsq_rel : ∃ C : ℚ_[2], B * (Bstar : ℚ_[2]) = C ^ 2 := by
      rcases hB_br with rfl | rfl | rfl | rfl <;> rcases hBstar_br with h | h | h | h <;> rw [h] <;>
        simp only [PadicInt.coe_mul, hcoe2, hcoe139]
      · exact ⟨L₃ * L₄, by ring⟩
      · exact ⟨((-19 : ℚ_[2]) * Z + 3 * W) * L₄, by
          calc (L₃ : ℚ_[2]) * L₄ * (L₃' * L₄) = (L₃ * L₃') * L₄ ^ 2 := by ring
            _ = _ := by rw [hprod3_q]; ring⟩
      · exact ⟨2 * 139 * Y * L₃, by
          calc (L₃ : ℚ_[2]) * L₄ * (2 * 139 * L₃ * L₄') = 2 * 139 * L₃ ^ 2 * (L₄ * L₄') := by ring
            _ = _ := by rw [hprod4_q]; ring⟩
      · exact ⟨2 * 139 * Y * ((-19 : ℚ_[2]) * Z + 3 * W), by
          calc (L₃ : ℚ_[2]) * L₄ * (2 * 139 * L₃' * L₄') = 2 * 139 * (L₃ * L₃') * (L₄ * L₄') := by ring
            _ = _ := by rw [hprod3_q, hprod4_q]; ring⟩
      · exact ⟨((-19 : ℚ_[2]) * Z + 3 * W) * L₄, by
          calc (L₃' : ℚ_[2]) * L₄ * (L₃ * L₄) = (L₃ * L₃') * L₄ ^ 2 := by ring
            _ = _ := by rw [hprod3_q]; ring⟩
      · exact ⟨L₃' * L₄, by ring⟩
      · exact ⟨2 * 139 * Y * ((-19 : ℚ_[2]) * Z + 3 * W), by
          calc (L₃' : ℚ_[2]) * L₄ * (2 * 139 * L₃ * L₄') = 2 * 139 * (L₃ * L₃') * (L₄ * L₄') := by ring
            _ = _ := by rw [hprod3_q, hprod4_q]; ring⟩
      · exact ⟨2 * 139 * Y * L₃', by
          calc (L₃' : ℚ_[2]) * L₄ * (2 * 139 * L₃' * L₄') = 2 * 139 * L₃' ^ 2 * (L₄ * L₄') := by ring
            _ = _ := by rw [hprod4_q]; ring⟩
      · exact ⟨2 * 139 * Y * L₃, by
          calc 2 * 139 * (L₃ : ℚ_[2]) * L₄' * (L₃ * L₄) = 2 * 139 * L₃ ^ 2 * (L₄ * L₄') := by ring
            _ = _ := by rw [hprod4_q]; ring⟩
      · exact ⟨2 * 139 * Y * ((-19 : ℚ_[2]) * Z + 3 * W), by
          calc 2 * 139 * (L₃ : ℚ_[2]) * L₄' * (L₃' * L₄) = 2 * 139 * (L₃ * L₃') * (L₄ * L₄') := by ring
            _ = _ := by rw [hprod3_q, hprod4_q]; ring⟩
      · exact ⟨2 * 139 * L₃ * L₄', by ring⟩
      · exact ⟨2 * 139 * ((-19 : ℚ_[2]) * Z + 3 * W) * L₄', by
          calc 2 * 139 * (L₃ : ℚ_[2]) * L₄' * (2 * 139 * L₃' * L₄') =
              (2 * 139) ^ 2 * (L₃ * L₃') * L₄' ^ 2 := by ring
            _ = _ := by rw [hprod3_q]; ring⟩
      · exact ⟨2 * 139 * Y * ((-19 : ℚ_[2]) * Z + 3 * W), by
          calc 2 * 139 * (L₃' : ℚ_[2]) * L₄' * (L₃ * L₄) = 2 * 139 * (L₃ * L₃') * (L₄ * L₄') := by ring
            _ = _ := by rw [hprod3_q, hprod4_q]; ring⟩
      · exact ⟨2 * 139 * Y * L₃', by
          calc 2 * 139 * (L₃' : ℚ_[2]) * L₄' * (L₃' * L₄) = 2 * 139 * L₃' ^ 2 * (L₄ * L₄') := by ring
            _ = _ := by rw [hprod4_q]; ring⟩
      · exact ⟨2 * 139 * ((-19 : ℚ_[2]) * Z + 3 * W) * L₄', by
          calc 2 * 139 * (L₃' : ℚ_[2]) * L₄' * (2 * 139 * L₃ * L₄') =
              (2 * 139) ^ 2 * (L₃ * L₃') * L₄' ^ 2 := by ring
            _ = _ := by rw [hprod3_q]; ring⟩
      · exact ⟨2 * 139 * L₃' * L₄', by ring⟩
    rcases hsq_rel with ⟨C, hC⟩
    have hC_nz : C ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by norm_num)] at hC
      exact mul_ne_zero hB_nz hBstar_nz_q hC
    have hv := congrArg Padic.valuation hC
    rw [Padic.valuation_mul hB_nz hBstar_nz_q, sq, Padic.valuation_mul hC_nz hC_nz] at hv
    omega
  have hB_eq : ∀ B : ℚ_[2], B = (d₃ : ℚ_[2]) * u ^ 2 →
      (B = (L₃ : ℚ_[2]) * (L₄ : ℚ_[2]) ∨ B = (L₃' : ℚ_[2]) * (L₄ : ℚ_[2]) ∨
       B = 2 * 139 * (L₃ : ℚ_[2]) * (L₄' : ℚ_[2]) ∨
       B = 2 * 139 * (L₃' : ℚ_[2]) * (L₄' : ℚ_[2])) →
      Odd (padicValInt 2 d₃) := by
    intro B hBu hBbr
    have hB_nz : B ≠ 0 := by rw [hBu]; exact mul_ne_zero hd3_nz_q (pow_ne_zero 2 hu_nz)
    have hpar := hsame_parity B hB_nz hBbr
    have hvB : B.valuation = (d₃ : ℚ_[2]).valuation + 2 * u.valuation := by
      rw [hBu, Padic.valuation_mul hd3_nz_q (pow_ne_zero 2 hu_nz), sq, Padic.valuation_mul hu_nz hu_nz, two_mul]
    rw [hvB, hval_d3] at hpar
    rcases hBstar_odd with ⟨k, hk⟩
    have hodd_val : padicValInt 2 d₃ % 2 = 1 := by omega
    exact Nat.odd_iff.mpr hodd_val
  have hcoe2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl
  rcases hbr with h | h | h | h
  · exact hB_eq _ (by simpa [tangentGaussian, tangentDiag] using h)
      (Or.inl (by dsimp [L₃, L₄, tangentGaussian, tangentDiag]; simp only [hcoe2]; ring))
  · exact hB_eq _ (by simpa [tangentGaussianDual, tangentDiag] using h)
      (Or.inr (Or.inl (by dsimp [L₃', L₄, tangentGaussianDual, tangentDiag]; simp only [hcoe2]; ring)))
  · exact hB_eq _ (by simpa [tangentGaussian, tangentDiagDual] using h)
      (Or.inr (Or.inr (Or.inl (by dsimp [L₃, L₄', tangentGaussian, tangentDiagDual]; simp only [hcoe2]; ring))))
  · exact hB_eq _ (by simpa [tangentGaussianDual, tangentDiagDual] using h)
      (Or.inr (Or.inr (Or.inr (by dsimp [L₃', L₄', tangentGaussianDual, tangentDiagDual]; simp only [hcoe2]; ring))))

private def unitPartModP (p : ℕ) (x : ZMod (p ^ 2)) : ZMod p :=
  if x.val % p = 0 then ((x.val / p : ℕ) : ZMod p) else (x.val : ZMod p)

private theorem padic_branch_unitPartModP {p : ℕ} [hp : Fact p.Prime]
    {B : ℤ_[p]} {d s : ℤ} {e : Bool}
    (hs_nz : s ≠ 0) (hs_ndvd : ¬ (p : ℤ) ∣ s)
    (hd_eq : d = s * if e then (p : ℤ) else 1)
    {v : ℚ_[p]} (hv_nz : v ≠ 0) (hB : (B : ℚ_[p]) = (d : ℚ_[p]) * v ^ 2)
    (hB_mod : PadicInt.toZModPow 2 B ≠ 0) :
    e = decide ((PadicInt.toZModPow 2 B).val % p = 0) ∧
    ∃ w : ZMod p, w ≠ 0 ∧
      unitPartModP p (PadicInt.toZModPow 2 B) = (s : ZMod p) * w ^ 2 := by
  have hB_nz : B ≠ 0 := fun h0 ↦ hB_mod (by simp [h0])
  have hB_ndvd2 : ¬ (p : ℤ_[p]) ^ 2 ∣ B := by
    intro hd2
    exact hB_mod ((padicInt_dvd_iff_toZModPow_eq_zero 2 B).mp hd2)
  have hB_val_lt : B.valuation < 2 := by
    by_contra hge2
    exact hB_ndvd2 (Ideal.mem_span_singleton.mp
      ((PadicInt.mem_span_pow_iff_le_valuation B hB_nz 2).mpr (by omega)))
  have hp_pos : 0 < p := hp.out.pos
  have hs_val : (s : ℚ_[p]).valuation = 0 := by
    rw [Padic.valuation_intCast]
    have h0 : padicValInt p s = 0 := by
      by_contra hne
      have hd1 : (p : ℤ) ^ 1 ∣ s := (padicValInt_dvd_iff 1 s).mpr (Or.inr (by omega))
      exact hs_ndvd (by simpa using hd1)
    simp [h0]
  have hp_val_q : ((p : ℤ) : ℚ_[p]).valuation = 1 := by
    simpa using (Padic.valuation_p (p := p))
  have hd_nz : d ≠ 0 := by
    rw [hd_eq]; refine mul_ne_zero hs_nz ?_; split_ifs <;> [exact Int.natCast_ne_zero.mpr hp.out.ne_zero; norm_num]
  have hd_val : (d : ℚ_[p]).valuation = if e then 1 else 0 := by
    rw [hd_eq]; push_cast
    rw [Padic.valuation_mul (Int.cast_ne_zero.mpr hs_nz) (by split_ifs <;> [exact Nat.cast_ne_zero.mpr hp.out.ne_zero; norm_num])]
    rw [hs_val, zero_add]
    split_ifs
    · exact_mod_cast hp_val_q
    · simp
  have hv_val : v.valuation = 0 := by
    have hq := congrArg Padic.valuation hB
    rw [PadicInt.valuation_coe, Padic.valuation_mul (Int.cast_ne_zero.mpr hd_nz) (pow_ne_zero 2 hv_nz),
      sq, Padic.valuation_mul hv_nz hv_nz, hd_val] at hq
    cases e <;> simp at hq <;> omega
  have hv_le : ‖v‖ ≤ 1 := by rw [Padic.norm_le_one_iff_val_nonneg]; omega
  let V : ℤ_[p] := Padic.lift v hv_le
  have hV_coe : (V : ℚ_[p]) = v := rfl
  have hV_ndvd : ¬ (p : ℤ_[p]) ∣ V := by
    intro hd
    have h1 : 1 ≤ V.valuation :=
      (PadicInt.mem_span_pow_iff_le_valuation V (fun h0 ↦ hv_nz (by simpa [hV_coe] using congrArg ((↑) : ℤ_[p] → ℚ_[p]) h0)) 1).mp
        (Ideal.mem_span_singleton.mpr (by simpa using hd))
    have hv1 : v.valuation = V.valuation := by rw [← hV_coe, PadicInt.valuation_coe]
    omega
  have toZMod_eq_zero_iff : ∀ z : ℤ_[p], PadicInt.toZMod z = 0 ↔ (p : ℤ_[p]) ∣ z := by
    intro z
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have hw_nz : PadicInt.toZMod V ≠ 0 := fun h0 ↦
    hV_ndvd ((toZMod_eq_zero_iff V).mp h0)
  let x := PadicInt.toZModPow 2 B
  have hcast_eq : ∀ y : ℤ_[p], ((PadicInt.toZModPow 2 y).val : ZMod p) = PadicInt.toZMod y := by
    intro y
    have h0 : PadicInt.toZModPow 2 (y - ((PadicInt.toZModPow 2 y).val : ℤ_[p])) = 0 := by
      simp [map_sub]
    have hd2 : (p : ℤ_[p]) ^ 2 ∣ y - ((PadicInt.toZModPow 2 y).val : ℤ_[p]) :=
      (padicInt_dvd_iff_toZModPow_eq_zero 2 _).mpr h0
    have hd1 : (p : ℤ_[p]) ∣ y - ((PadicInt.toZModPow 2 y).val : ℤ_[p]) :=
      dvd_trans ⟨(p : ℤ_[p]), by ring⟩ hd2
    have htz : PadicInt.toZMod (y - ((PadicInt.toZModPow 2 y).val : ℤ_[p])) = 0 :=
      (toZMod_eq_zero_iff _).mpr hd1
    rw [map_sub, map_natCast, sub_eq_zero] at htz
    exact htz.symm
  cases he : e
  · have hB_int : B = (s : ℤ_[p]) * V ^ 2 := by
      apply PadicInt.ext
      rw [hB, hd_eq, he]
      simp [hV_coe]
    have hx_eq : x = (s : ZMod (p ^ 2)) * (PadicInt.toZModPow 2 V) ^ 2 := by
      dsimp [x]; rw [hB_int]; simp [map_mul, map_pow, map_intCast]
    have hx_mod_nz : x.val % p ≠ 0 := by
      intro hm0
      have h0 : PadicInt.toZMod B = 0 := by
        rw [← hcast_eq B]
        change (x.val : ZMod p) = 0
        rw [ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero hm0
      have hdvd : (p : ℤ_[p]) ∣ B := (toZMod_eq_zero_iff B).mp h0
      have h1 : 1 ≤ B.valuation :=
        (PadicInt.mem_span_pow_iff_le_valuation B hB_nz 1).mp (Ideal.mem_span_singleton.mpr (by simpa using hdvd))
      have hB_v0 : B.valuation = 0 := by
        have hq := congrArg Padic.valuation hB
        rw [PadicInt.valuation_coe, Padic.valuation_mul (Int.cast_ne_zero.mpr hd_nz) (pow_ne_zero 2 hv_nz),
          sq, Padic.valuation_mul hv_nz hv_nz, hd_val, he, hv_val] at hq
        simpa using hq
      omega
    refine ⟨by simpa [x] using hx_mod_nz, PadicInt.toZMod V, hw_nz, ?_⟩
    dsimp [unitPartModP]
    split_ifs with hm
    · exact absurd hm hx_mod_nz
    · rw [hcast_eq B, hB_int]; simp [map_mul, map_pow, map_intCast]
  · have hB_int : B = (p : ℤ_[p]) * ((s : ℤ_[p]) * V ^ 2) := by
      apply PadicInt.ext
      rw [hB, hd_eq, he]
      simp [hV_coe]; ring
    let U : ℤ_[p] := (s : ℤ_[p]) * V ^ 2
    let y : ZMod (p ^ 2) := PadicInt.toZModPow 2 U
    have hx_eq : x = ((p * y.val : ℕ) : ZMod (p ^ 2)) := by
      dsimp [x, y]; rw [hB_int, map_mul, map_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
    have hx_val : x.val = p * (y.val % p) := by
      rw [hx_eq, ZMod.val_natCast]
      simpa [sq] using Nat.mul_mod_mul_left p y.val p
    have hx_mod0 : x.val % p = 0 := by rw [hx_val]; simp
    refine ⟨by simpa [x] using hx_mod0, PadicInt.toZMod V, hw_nz, ?_⟩
    dsimp [unitPartModP]
    split_ifs with hm
    · rw [hx_val, Nat.mul_div_right _ hp_pos]
      have hy_mod : ((y.val % p : ℕ) : ZMod p) = (y.val : ZMod p) := by
        rw [ZMod.natCast_mod]
      rw [hy_mod, hcast_eq U]
      dsimp [U]
      simp [map_mul, map_pow, map_intCast]
    · exact absurd hx_mod0 hm

private theorem padic_normalized_of_oneEightFive_oneThreeNine {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hℓ_dvd : (ℓ : ℤ) ∣ 185) (hℓ_sq : ¬ (ℓ : ℤ) ^ 2 ∣ 185)
    {d₁ d₃ : ℤ} {X Y Z W : ℤ_[ℓ]}
    (hprim : ¬ (ℓ : ℤ_[ℓ]) ∣ X ∨ ¬ (ℓ : ℤ_[ℓ]) ∣ Y)
    (hZ : (185 : ℤ_[ℓ]) * X ^ 2 + 139 * Y ^ 2 = Z ^ 2)
    (hW : (185 : ℤ_[ℓ]) * X ^ 2 - 139 * Y ^ 2 = W ^ 2)
    (hL1 : FirstTangentLiftAt ℚ_[ℓ] 185 139 1 1 18 d₁ (X : ℚ_[ℓ]) (Y : ℚ_[ℓ]) (Z : ℚ_[ℓ]) (W : ℚ_[ℓ]))
    (hL3 : GaussianTangentLiftAt ℚ_[ℓ] 185 139 (-11) 8 d₃ (X : ℚ_[ℓ]) (Y : ℚ_[ℓ]) (Z : ℚ_[ℓ]) (W : ℚ_[ℓ])) :
    ∃ X₁ Z₁ W₁ : ℤ_[ℓ],
      (185 : ℤ_[ℓ]) * X₁ ^ 2 + 139 = Z₁ ^ 2 ∧
      (185 : ℤ_[ℓ]) * X₁ ^ 2 - 139 = W₁ ^ 2 ∧
      FirstTangentLiftAt ℚ_[ℓ] 185 139 1 1 18 d₁ (X₁ : ℚ_[ℓ]) 1 (Z₁ : ℚ_[ℓ]) (W₁ : ℚ_[ℓ]) ∧
      GaussianTangentLiftAt ℚ_[ℓ] 185 139 (-11) 8 d₃ (X₁ : ℚ_[ℓ]) 1 (Z₁ : ℚ_[ℓ]) (W₁ : ℚ_[ℓ]) := by
  have hY_ndvd : ¬ (ℓ : ℤ_[ℓ]) ∣ Y := by
    intro hY_dvd
    have h185_dvd : (ℓ : ℤ_[ℓ]) ∣ (185 : ℤ_[ℓ]) := by
      rcases hℓ_dvd with ⟨k, hk⟩
      exact ⟨(k : ℤ_[ℓ]), by exact_mod_cast hk⟩
    have hZ2_dvd : (ℓ : ℤ_[ℓ]) ∣ Z ^ 2 := by
      rw [← hZ]
      exact dvd_add (dvd_mul_of_dvd_left h185_dvd _) (dvd_mul_of_dvd_right (dvd_pow hY_dvd (by norm_num)) _)
    have hZ_dvd : (ℓ : ℤ_[ℓ]) ∣ Z := (PadicInt.prime_p (p := ℓ)).dvd_of_dvd_pow hZ2_dvd
    have h185X2_dvd : (ℓ : ℤ_[ℓ]) ^ 2 ∣ (185 : ℤ_[ℓ]) * X ^ 2 := by
      have hid : (185 : ℤ_[ℓ]) * X ^ 2 = Z ^ 2 - 139 * Y ^ 2 := by linear_combination hZ
      rw [hid]
      exact dvd_sub (pow_dvd_pow_of_dvd hZ_dvd 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hY_dvd 2) _)
    have h185_ndvd2 : ¬ (ℓ : ℤ_[ℓ]) ^ 2 ∣ (185 : ℤ_[ℓ]) := by
      intro hd2
      have h0 : PadicInt.toZModPow 2 (185 : ℤ_[ℓ]) = 0 :=
        (padicInt_dvd_iff_toZModPow_eq_zero 2 185).mp (by simpa using hd2)
      rw [map_ofNat] at h0
      have hzd : (ℓ ^ 2 : ℕ) ∣ 185 := (ZMod.natCast_eq_zero_iff 185 (ℓ ^ 2)).mp h0
      exact hℓ_sq (by exact_mod_cast hzd)
    have hX2_dvd : (ℓ : ℤ_[ℓ]) ∣ X ^ 2 := by
      by_contra hX2_nd
      rcases h185X2_dvd with ⟨k, hk⟩
      have h185_nz : (185 : ℤ_[ℓ]) ≠ 0 := by
        intro h0
        have := congrArg ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) h0
        norm_num at this
      have h185_v : (185 : ℤ_[ℓ]).valuation ≤ 1 := by
        by_contra hge2
        have hmem := (PadicInt.mem_span_pow_iff_le_valuation (185 : ℤ_[ℓ]) h185_nz 2).mpr (by omega)
        exact h185_ndvd2 (by simpa using Ideal.mem_span_singleton.mp hmem)
      have hX_dvd_if : ∀ A : ℤ_[ℓ], ¬ (ℓ : ℤ_[ℓ]) ∣ A → A.valuation = 0 := fun A hA ↦ by
        by_contra hne
        have h1 : 1 ≤ A.valuation := by omega
        have hAnz : A ≠ 0 := fun h0 ↦ hA (h0 ▸ dvd_zero _)
        have hmem := (PadicInt.mem_span_pow_iff_le_valuation A hAnz 1).mpr h1
        exact hA (by simpa using Ideal.mem_span_singleton.mp hmem)
      have hX2_v : (X ^ 2).valuation = 0 := hX_dvd_if (X ^ 2) hX2_nd
      have hX2_nz : X ^ 2 ≠ 0 := fun h0 ↦ hX2_nd (h0 ▸ dvd_zero _)
      have hk_nz : k ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hk; exact mul_ne_zero h185_nz hX2_nz hk
      have hℓ_nz : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
      have hval := congrArg PadicInt.valuation hk
      rw [PadicInt.valuation_mul h185_nz hX2_nz, hX2_v, add_zero,
        PadicInt.valuation_mul (pow_ne_zero 2 hℓ_nz) hk_nz,
        sq, PadicInt.valuation_mul hℓ_nz hℓ_nz] at hval
      have hpv : (ℓ : ℤ_[ℓ]).valuation = 1 := by
        have hq := Padic.valuation_p (p := ℓ)
        rw [show ((ℓ : ℕ) : ℚ_[ℓ]) = ((ℓ : ℤ_[ℓ]) : ℚ_[ℓ]) by norm_cast,
          PadicInt.valuation_coe] at hq
        exact_mod_cast hq
      omega
    have hX_dvd : (ℓ : ℤ_[ℓ]) ∣ X := (PadicInt.prime_p (p := ℓ)).dvd_of_dvd_pow hX2_dvd
    exact hprim.elim (fun h ↦ h hX_dvd) (fun h ↦ h hY_dvd)
  have hY_unit : IsUnit Y := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one Y) (not_lt.mp ?_)
    rwa [PadicInt.norm_lt_one_iff_dvd]
  let Yinv : ℤ_[ℓ] := ((hY_unit.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
  have hYYinv : Y * Yinv = 1 := hY_unit.mul_val_inv
  have hYinv_nz_q : (Yinv : ℚ_[ℓ]) ≠ 0 := by
    intro h0
    have h1 : (Y : ℚ_[ℓ]) * (Yinv : ℚ_[ℓ]) = 1 := by
      simpa using congrArg ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) hYYinv
    rw [h0, mul_zero] at h1
    norm_num at h1
  refine ⟨X * Yinv, Z * Yinv, W * Yinv, ?_, ?_, ?_, ?_⟩
  · have h1 : (185 : ℤ_[ℓ]) * (X * Yinv) ^ 2 + 139 =
        (185 * X ^ 2 + 139 * Y ^ 2) * Yinv ^ 2 := by
      calc (185 : ℤ_[ℓ]) * (X * Yinv) ^ 2 + 139
          = (185 : ℤ_[ℓ]) * (X * Yinv) ^ 2 + 139 * 1 ^ 2 := by ring
        _ = (185 : ℤ_[ℓ]) * (X * Yinv) ^ 2 + 139 * (Y * Yinv) ^ 2 := by rw [hYYinv]
        _ = _ := by ring
    rw [h1, hZ]; ring
  · have h1 : (185 : ℤ_[ℓ]) * (X * Yinv) ^ 2 - 139 =
        (185 * X ^ 2 - 139 * Y ^ 2) * Yinv ^ 2 := by
      calc (185 : ℤ_[ℓ]) * (X * Yinv) ^ 2 - 139
          = (185 : ℤ_[ℓ]) * (X * Yinv) ^ 2 - 139 * 1 ^ 2 := by ring
        _ = (185 : ℤ_[ℓ]) * (X * Yinv) ^ 2 - 139 * (Y * Yinv) ^ 2 := by rw [hYYinv]
        _ = _ := by ring
    rw [h1, hW]; ring
  · rcases hL1 with ⟨u, hu_nz, hbr⟩
    have hYYinv_q : (Y : ℚ_[ℓ]) * (Yinv : ℚ_[ℓ]) = 1 := by
      simpa using congrArg ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) hYYinv
    have hscale_L1 : tangentFirst 185 139 1 1 18 ((X * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) (1 : ℚ_[ℓ]) ((Z * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) =
        (Yinv : ℚ_[ℓ]) * tangentFirst 185 139 1 1 18 (X : ℚ_[ℓ]) (Y : ℚ_[ℓ]) (Z : ℚ_[ℓ]) := by
      dsimp [tangentFirst]; push_cast
      linear_combination -139 * hYYinv_q
    have hscale_L1p : tangentFirstDual 185 139 1 1 18 ((X * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) (1 : ℚ_[ℓ]) ((Z * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) =
        (Yinv : ℚ_[ℓ]) * tangentFirstDual 185 139 1 1 18 (X : ℚ_[ℓ]) (Y : ℚ_[ℓ]) (Z : ℚ_[ℓ]) := by
      dsimp [tangentFirstDual]; push_cast
      linear_combination 139 * hYYinv_q
    have hscale_L4 : tangentDiag ((Z * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) ((W * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) =
        (Yinv : ℚ_[ℓ]) * tangentDiag (Z : ℚ_[ℓ]) (W : ℚ_[ℓ]) := by
      dsimp [tangentDiag]; push_cast; ring
    have hscale_L4p : tangentDiagDual ((Z * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) ((W * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) =
        (Yinv : ℚ_[ℓ]) * tangentDiagDual (Z : ℚ_[ℓ]) (W : ℚ_[ℓ]) := by
      dsimp [tangentDiagDual]; push_cast; ring
    refine ⟨(Yinv : ℚ_[ℓ]) * u, mul_ne_zero hYinv_nz_q hu_nz, ?_⟩
    rw [hscale_L1, hscale_L1p, hscale_L4, hscale_L4p]
    rcases hbr with h | h | h | h
    · left; linear_combination (Yinv : ℚ_[ℓ]) ^ 2 * h
    · right; left; linear_combination (Yinv : ℚ_[ℓ]) ^ 2 * h
    · right; right; left; linear_combination (Yinv : ℚ_[ℓ]) ^ 2 * h
    · right; right; right; linear_combination (Yinv : ℚ_[ℓ]) ^ 2 * h
  · rcases hL3 with ⟨u, hu_nz, hbr⟩
    have hscale_L3 : tangentGaussian 185 (-11) 8 ((X * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) ((Z * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) ((W * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) =
        (Yinv : ℚ_[ℓ]) * tangentGaussian 185 (-11) 8 (X : ℚ_[ℓ]) (Z : ℚ_[ℓ]) (W : ℚ_[ℓ]) := by
      dsimp [tangentGaussian]; push_cast; ring
    have hscale_L3p : tangentGaussianDual 185 (-11) 8 ((X * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) ((Z * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) ((W * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) =
        (Yinv : ℚ_[ℓ]) * tangentGaussianDual 185 (-11) 8 (X : ℚ_[ℓ]) (Z : ℚ_[ℓ]) (W : ℚ_[ℓ]) := by
      dsimp [tangentGaussianDual]; push_cast; ring
    have hscale_L4 : tangentDiag ((Z * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) ((W * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) =
        (Yinv : ℚ_[ℓ]) * tangentDiag (Z : ℚ_[ℓ]) (W : ℚ_[ℓ]) := by
      dsimp [tangentDiag]; push_cast; ring
    have hscale_L4p : tangentDiagDual ((Z * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) ((W * Yinv : ℤ_[ℓ]) : ℚ_[ℓ]) =
        (Yinv : ℚ_[ℓ]) * tangentDiagDual (Z : ℚ_[ℓ]) (W : ℚ_[ℓ]) := by
      dsimp [tangentDiagDual]; push_cast; ring
    refine ⟨(Yinv : ℚ_[ℓ]) * u, mul_ne_zero hYinv_nz_q hu_nz, ?_⟩
    rw [hscale_L3, hscale_L3p, hscale_L4, hscale_L4p]
    rcases hbr with h | h | h | h
    · left; linear_combination (Yinv : ℚ_[ℓ]) ^ 2 * h
    · right; left; linear_combination (Yinv : ℚ_[ℓ]) ^ 2 * h
    · right; right; left; linear_combination (Yinv : ℚ_[ℓ]) ^ 2 * h
    · right; right; right; linear_combination (Yinv : ℚ_[ℓ]) ^ 2 * h

private theorem partner_branch_eq {K : Type*} [Field K] {B B' C d u : K}
    (hB'_nz : B' ≠ 0) (hd_nz : d ≠ 0) (hu_nz : u ≠ 0)
    (hprod : B * B' = C ^ 2) (hB : B = d * u ^ 2) :
    ∃ v : K, v ≠ 0 ∧ B' = d * v ^ 2 := by
  have hB_nz : B ≠ 0 := by rw [hB]; exact mul_ne_zero hd_nz (pow_ne_zero 2 hu_nz)
  have hC_nz : C ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by norm_num)] at hprod
    exact mul_ne_zero hB_nz hB'_nz hprod
  refine ⟨C / (d * u), div_ne_zero hC_nz (mul_ne_zero hd_nz hu_nz), ?_⟩
  field_simp [hd_nz, hu_nz]
  calc B' * d * u ^ 2 = B' * (d * u ^ 2) := by ring
    _ = B' * B := by rw [hB]
    _ = B * B' := mul_comm _ _
    _ = C ^ 2 := hprod

private theorem modTwentyFiveCheck : ∀ xm zm wm : ZMod 25,
    185 * xm ^ 2 + 139 = zm ^ 2 → 185 * xm ^ 2 - 139 = wm ^ 2 →
    let l1 : ZMod 25 := 18 * zm + 185 * xm + 139
    let l1p : ZMod 25 := 18 * zm - 185 * xm - 139
    let l3 : ZMod 25 := 2 * 185 * xm - 3 * zm - 19 * wm
    let l3p : ZMod 25 := 2 * 185 * xm + 3 * zm + 19 * wm
    let l4 : ZMod 25 := zm + wm
    let l4p : ZMod 25 := zm - wm
    let b10 := l1 * l4
    let b11 := 185 * 139 * l1p * l4
    let b12 := 2 * 139 * l1 * l4p
    let b13 := 2 * 185 * 139 ^ 2 * l1p * l4p
    let b30 := l3 * l4
    let b31 := l3p * l4
    let b32 := 2 * 139 * l3 * l4p
    let b33 := 2 * 139 * l3p * l4p
    (b10 ≠ 0 ∨ b11 ≠ 0) ∧ (b12 ≠ 0 ∨ b13 ≠ 0) ∧
    (b30 ≠ 0 ∨ b31 ≠ 0) ∧ (b32 ≠ 0 ∨ b33 ≠ 0) ∧
    (∀ B₁ ∈ [b10, b11, b12, b13], B₁ ≠ 0 →
      ∀ B₃ ∈ [b30, b31, b32, b33], B₃ ≠ 0 →
        (∃ u : ZMod 5, u ≠ 0 ∧ unitPartModP 5 B₃ =
          (if B₃.val % 5 = 0 then (1 : ZMod 5) else (2 : ZMod 5)) * u ^ 2) ∧
        (∃ u : ZMod 5, u ≠ 0 ∧ unitPartModP 5 B₁ =
          (if B₁.val % 5 = 0 ↔ B₃.val % 5 = 0 then (2 : ZMod 5) else (1 : ZMod 5)) * u ^ 2)) := by
  decide

private theorem zmodFive_sq_iff_of_mul_sq : ∀ (c a w u : ZMod 5), w ≠ 0 → u ≠ 0 →
    a * w ^ 2 = c * u ^ 2 → ((∃ r : ZMod 5, a = r ^ 2) ↔ (∃ r : ZMod 5, c = r ^ 2)) := by
  decide

private theorem zmodFive_sThree_parity :
    ∀ (sgn₃ b₃₇ b₁₃₉ : Bool) (c : Bool),
      ((∃ r : ZMod 5,
        ((((if sgn₃ then (1 : ℤ) else -1) * boolFactor true 2 * boolFactor b₃₇ 37 * boolFactor b₁₃₉ 139 : ℤ) : ZMod 5) = r ^ 2)) ↔
       (∃ r : ZMod 5, (if c then (1 : ZMod 5) else 2) = r ^ 2)) →
      c = b₃₇ := by
  decide

private theorem zmodFive_sOne_parity :
    ∀ (sgn₁ a₂ a₃₇ a₁₃₉ : Bool) (c₁ c₃ : Bool),
      ((∃ r : ZMod 5,
        ((((if sgn₁ then (1 : ℤ) else -1) * boolFactor a₂ 2 * boolFactor a₃₇ 37 * boolFactor a₁₃₉ 139 : ℤ) : ZMod 5) = r ^ 2)) ↔
       (∃ r : ZMod 5, (if (c₁ ↔ c₃) then (2 : ZMod 5) else 1) = r ^ 2)) →
      xor (xor a₂ c₁) (xor a₃₇ c₃) = true := by
  decide

/-- At `ℓ = 5`, any local `4`-covering lift `(d₁, d₃)` on `E_{185 * 139}` with bad-supported
squarefree parameters `d₁ = (-1)^? 2^{a₂} 5^{a₅} 37^{a₃₇} 139^{a₁₃₉}` and
`d₃ = (-1)^? 2^{b₂} 5^{b₅} 37^{b₃₇} 139^{b₁₃₉}` (with `b₂ = true` from `ℚ_[2]`) forces
`b₅ = b₃₇` and `xor (xor a₂ a₅) (xor a₃₇ b₅) = true`. -/
theorem padicFive_parity_of_lifts [Fact (Nat.Prime 5)]
    {sgn₁ sgn₃ a₂ a₅ a₃₇ a₁₃₉ b₃₇ b₁₃₉ : Bool} {b₅ : Bool}
    (d₁ d₃ : ℤ)
    (hd₁_eq : d₁ = (if sgn₁ then (1 : ℤ) else -1) *
      boolFactor a₂ 2 * boolFactor a₅ 5 * boolFactor a₃₇ 37 * boolFactor a₁₃₉ 139)
    (hd₃_eq : d₃ = (if sgn₃ then (1 : ℤ) else -1) *
      boolFactor true 2 * boolFactor b₅ 5 * boolFactor b₃₇ 37 * boolFactor b₁₃₉ 139)
    (hloc : ∃ x y z w : ℚ_[5], (x ≠ 0 ∨ y ≠ 0) ∧
      (185 : ℚ_[5]) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
      (185 : ℚ_[5]) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
      FirstTangentLiftAt ℚ_[5] 185 139 1 1 18 d₁ x y z w ∧
      GaussianTangentLiftAt ℚ_[5] 185 139 (-11) 8 d₃ x y z w) :
    b₅ = b₃₇ ∧ xor (xor a₂ a₅) (xor a₃₇ b₅) = true := by
  rcases hloc with ⟨x, y, z, w, hxy, hZ, hW, hL1, hL3⟩
  rcases exists_primitive_padicInt_of_padic_diagonal hxy hZ hW hL1 hL3 with
    ⟨X₀, Y₀, Z₀, W₀, hprim, hZ₀, hW₀, hL1₀, hL3₀⟩
  rcases padic_normalized_of_oneEightFive_oneThreeNine (ℓ := 5) (by norm_num) (by norm_num)
    hprim hZ₀ hW₀ hL1₀ hL3₀ with ⟨X, Z, W, hZ₁, hW₁, hL1₁, hL3₁⟩
  let L₁ : ℤ_[5] := tangentFirst 185 139 1 1 18 X 1 Z
  let L₁' : ℤ_[5] := tangentFirstDual 185 139 1 1 18 X 1 Z
  let L₃ : ℤ_[5] := tangentGaussian 185 (-11) 8 X Z W
  let L₃' : ℤ_[5] := tangentGaussianDual 185 (-11) 8 X Z W
  let L₄ : ℤ_[5] := tangentDiag Z W
  let L₄' : ℤ_[5] := tangentDiagDual Z W
  have hprod1 : L₁ * L₁' = 185 * 139 * (X - 1) ^ 2 := by
    dsimp [L₁, L₁', tangentFirst, tangentFirstDual]
    linear_combination -324 * hZ₁
  have hprod3 : L₃ * L₃' = ((-19 : ℤ_[5]) * Z + 3 * W) ^ 2 := by
    dsimp [L₃, L₃', tangentGaussian, tangentGaussianDual]
    linear_combination 370 * hZ₁ + 370 * hW₁
  have hprod4 : L₄ * L₄' = 2 * 139 := by
    dsimp [L₄, L₄', tangentDiag, tangentDiagDual]
    linear_combination -hZ₁ + hW₁
  let xm := PadicInt.toZModPow 2 X
  let zm := PadicInt.toZModPow 2 Z
  let wm := PadicInt.toZModPow 2 W
  have hmZ : 185 * xm ^ 2 + 139 = zm ^ 2 := by
    have h := congrArg (PadicInt.toZModPow (p := 5) 2) hZ₁
    simpa [xm, zm, map_add, map_mul, map_pow, map_ofNat] using h
  have hmW : 185 * xm ^ 2 - 139 = wm ^ 2 := by
    have h := congrArg (PadicInt.toZModPow (p := 5) 2) hW₁
    simpa [xm, wm, map_sub, map_mul, map_pow, map_ofNat] using h
  obtain ⟨h101, h123, h301, h323, hpar25⟩ := modTwentyFiveCheck xm zm wm hmZ hmW
  -- Factor d₁ = s₁ * 5^{a₅}, d₃ = s₃ * 5^{b₅}
  let s₁ : ℤ := (if sgn₁ then (1 : ℤ) else -1) *
    boolFactor a₂ 2 * boolFactor a₃₇ 37 * boolFactor a₁₃₉ 139
  let s₃ : ℤ := (if sgn₃ then (1 : ℤ) else -1) *
    boolFactor true 2 * boolFactor b₃₇ 37 * boolFactor b₁₃₉ 139
  have hs₁_nz : s₁ ≠ 0 := by
    dsimp [s₁]; cases sgn₁ <;> cases a₂ <;> cases a₃₇ <;> cases a₁₃₉ <;> norm_num [boolFactor]
  have hs₃_nz : s₃ ≠ 0 := by
    dsimp [s₃]; cases sgn₃ <;> cases b₃₇ <;> cases b₁₃₉ <;> norm_num [boolFactor]
  have hs₁_ndvd : ¬ (5 : ℤ) ∣ s₁ := by
    dsimp [s₁]; cases sgn₁ <;> cases a₂ <;> cases a₃₇ <;> cases a₁₃₉ <;> decide
  have hs₃_ndvd : ¬ (5 : ℤ) ∣ s₃ := by
    dsimp [s₃]; cases sgn₃ <;> cases b₃₇ <;> cases b₁₃₉ <;> decide
  have hd₁_fac : d₁ = s₁ * if a₅ then (5 : ℤ) else 1 := by
    rw [hd₁_eq]; dsimp [s₁, boolFactor]; split_ifs <;> ring
  have hd₃_fac : d₃ = s₃ * if b₅ then (5 : ℤ) else 1 := by
    rw [hd₃_eq]; dsimp [s₃, boolFactor]; split_ifs <;> ring
  have hd₁_nz : d₁ ≠ 0 := by
    rw [hd₁_fac]; exact mul_ne_zero hs₁_nz (by split_ifs <;> norm_num)
  have hd₃_nz : d₃ ≠ 0 := by
    rw [hd₃_fac]; exact mul_ne_zero hs₃_nz (by split_ifs <;> norm_num)
  have h185c : ((185 : ℤ_[5]) : ℚ_[5]) = 185 := by norm_cast
  have h139c : ((139 : ℤ_[5]) : ℚ_[5]) = 139 := by norm_cast
  have h2c : ((2 : ℤ_[5]) : ℚ_[5]) = 2 := by norm_cast
  have h18c : ((18 : ℤ_[5]) : ℚ_[5]) = 18 := by norm_cast
  have h3c : ((3 : ℤ_[5]) : ℚ_[5]) = 3 := by norm_cast
  have h19c : ((19 : ℤ_[5]) : ℚ_[5]) = 19 := by norm_cast
  have hB1_good : ∃ B₁ : ℤ_[5], ∃ v₁ : ℚ_[5], v₁ ≠ 0 ∧
      (B₁ : ℚ_[5]) = (d₁ : ℚ_[5]) * v₁ ^ 2 ∧
      PadicInt.toZModPow 2 B₁ ≠ 0 ∧
      PadicInt.toZModPow 2 B₁ ∈
        [PadicInt.toZModPow 2 (L₁ * L₄), PadicInt.toZModPow 2 (185 * 139 * L₁' * L₄),
         PadicInt.toZModPow 2 (2 * 139 * L₁ * L₄'), PadicInt.toZModPow 2 (2 * 185 * 139 ^ 2 * L₁' * L₄')] := by
    rcases hL1₁ with ⟨u, hu_nz, h | h | h | h⟩
    · by_cases hm : PadicInt.toZModPow 2 (L₁ * L₄) = 0
      · have hm' : PadicInt.toZModPow 2 (185 * 139 * L₁' * L₄) ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (L₁ * L₄) =
              (18 * zm + 185 * xm + 139) * (zm + wm) := by
            simp [L₁, L₄, tangentFirst, tangentDiag, xm, zm, wm, map_add, map_mul, map_ofNat]
          have h1 : PadicInt.toZModPow 2 (185 * 139 * L₁' * L₄) =
              185 * 139 * (18 * zm - 185 * xm - 139) * (zm + wm) := by
            simp [L₁', L₄, tangentFirstDual, tangentDiag, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]
          rw [h0] at hm; rw [h1]; exact h101.elim (fun ha ↦ absurd hm ha) id
        have hB'nz : ((185 * 139 * L₁' * L₄ : ℤ_[5]) : ℚ_[5]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (185 * 139 * L₁' * L₄ : ℤ_[5]) = 0 := by
              apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((L₁ * L₄ : ℤ_[5]) : ℚ_[5]) * ((185 * 139 * L₁' * L₄ : ℤ_[5]) : ℚ_[5]) =
            ((185 * 139 * (X - 1) * L₄ : ℤ_[5]) : ℚ_[5]) ^ 2 := by
          have hZ_prod : (L₁ * L₄) * (185 * 139 * L₁' * L₄) = (185 * 139 * (X - 1) * L₄) ^ 2 := by
            calc (L₁ * L₄) * (185 * 139 * L₁' * L₄) = 185 * 139 * (L₁ * L₁') * L₄ ^ 2 := by ring
              _ = 185 * 139 * (185 * 139 * (X - 1) ^ 2) * L₄ ^ 2 := by rw [hprod1]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[5] → ℚ_[5]) hZ_prod
        have hB_eq : ((L₁ * L₄ : ℤ_[5]) : ℚ_[5]) = (d₁ : ℚ_[5]) * u ^ 2 := by
          dsimp [L₁, L₄, tangentFirst, tangentDiag]; push_cast
          simpa [tangentFirst, tangentDiag] using h
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₁_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₁, L₄, tangentFirst, tangentDiag]; push_cast
        simpa [tangentFirst, tangentDiag] using h
    · by_cases hm : PadicInt.toZModPow 2 (185 * 139 * L₁' * L₄) = 0
      · have hm' : PadicInt.toZModPow 2 (L₁ * L₄) ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (L₁ * L₄) =
              (18 * zm + 185 * xm + 139) * (zm + wm) := by
            simp [L₁, L₄, tangentFirst, tangentDiag, xm, zm, wm, map_add, map_mul, map_ofNat]
          have h1 : PadicInt.toZModPow 2 (185 * 139 * L₁' * L₄) =
              185 * 139 * (18 * zm - 185 * xm - 139) * (zm + wm) := by
            simp [L₁', L₄, tangentFirstDual, tangentDiag, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]
          rw [h1] at hm; rw [h0]; exact h101.elim id (fun ha ↦ absurd hm ha)
        have hB'nz : ((L₁ * L₄ : ℤ_[5]) : ℚ_[5]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (L₁ * L₄ : ℤ_[5]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((185 * 139 * L₁' * L₄ : ℤ_[5]) : ℚ_[5]) * ((L₁ * L₄ : ℤ_[5]) : ℚ_[5]) =
            ((185 * 139 * (X - 1) * L₄ : ℤ_[5]) : ℚ_[5]) ^ 2 := by
          have hZ_prod : (185 * 139 * L₁' * L₄) * (L₁ * L₄) = (185 * 139 * (X - 1) * L₄) ^ 2 := by
            calc (185 * 139 * L₁' * L₄) * (L₁ * L₄) = 185 * 139 * (L₁ * L₁') * L₄ ^ 2 := by ring
              _ = 185 * 139 * (185 * 139 * (X - 1) ^ 2) * L₄ ^ 2 := by rw [hprod1]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[5] → ℚ_[5]) hZ_prod
        have hB_eq : ((185 * 139 * L₁' * L₄ : ℤ_[5]) : ℚ_[5]) = (d₁ : ℚ_[5]) * u ^ 2 := by
          dsimp [L₁', L₄, tangentFirstDual, tangentDiag] at h ⊢
          push_cast at h ⊢
          simp only [h185c, h139c, h18c]
          convert h using 1
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₁_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₁', L₄, tangentFirstDual, tangentDiag] at h ⊢
        push_cast at h ⊢
        simp only [h185c, h139c, h18c]
        convert h using 1
    · by_cases hm : PadicInt.toZModPow 2 (2 * 139 * L₁ * L₄') = 0
      · have hm' : PadicInt.toZModPow 2 (2 * 185 * 139 ^ 2 * L₁' * L₄') ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (2 * 139 * L₁ * L₄') =
              2 * 139 * (18 * zm + 185 * xm + 139) * (zm - wm) := by
            simp [L₁, L₄', tangentFirst, tangentDiagDual, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]
          have h1 : PadicInt.toZModPow 2 (2 * 185 * 139 ^ 2 * L₁' * L₄') =
              2 * 185 * 139 ^ 2 * (18 * zm - 185 * xm - 139) * (zm - wm) := by
            simp [L₁', L₄', tangentFirstDual, tangentDiagDual, xm, zm, wm, map_sub, map_mul, map_pow, map_ofNat]
          rw [h0] at hm; rw [h1]; exact h123.elim (fun ha ↦ absurd hm ha) id
        have hB'nz : ((2 * 185 * 139 ^ 2 * L₁' * L₄' : ℤ_[5]) : ℚ_[5]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (2 * 185 * 139 ^ 2 * L₁' * L₄' : ℤ_[5]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((2 * 139 * L₁ * L₄' : ℤ_[5]) : ℚ_[5]) * ((2 * 185 * 139 ^ 2 * L₁' * L₄' : ℤ_[5]) : ℚ_[5]) =
            ((2 * 185 * 139 ^ 2 * (X - 1) * L₄' : ℤ_[5]) : ℚ_[5]) ^ 2 := by
          have hZ_prod : (2 * 139 * L₁ * L₄') * (2 * 185 * 139 ^ 2 * L₁' * L₄') =
              (2 * 185 * 139 ^ 2 * (X - 1) * L₄') ^ 2 := by
            calc (2 * 139 * L₁ * L₄') * (2 * 185 * 139 ^ 2 * L₁' * L₄')
                = 4 * 185 * 139 ^ 3 * (L₁ * L₁') * L₄' ^ 2 := by ring
              _ = 4 * 185 * 139 ^ 3 * (185 * 139 * (X - 1) ^ 2) * L₄' ^ 2 := by rw [hprod1]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[5] → ℚ_[5]) hZ_prod
        have hB_eq : ((2 * 139 * L₁ * L₄' : ℤ_[5]) : ℚ_[5]) = (d₁ : ℚ_[5]) * u ^ 2 := by
          dsimp [L₁, L₄', tangentFirst, tangentDiagDual] at h ⊢
          push_cast at h ⊢
          simp only [h2c, h185c, h139c, h18c]
          convert h using 1
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₁_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₁, L₄', tangentFirst, tangentDiagDual] at h ⊢
        push_cast at h ⊢
        simp only [h2c, h185c, h139c, h18c]
        convert h using 1
    · by_cases hm : PadicInt.toZModPow 2 (2 * 185 * 139 ^ 2 * L₁' * L₄') = 0
      · have hm' : PadicInt.toZModPow 2 (2 * 139 * L₁ * L₄') ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (2 * 139 * L₁ * L₄') =
              2 * 139 * (18 * zm + 185 * xm + 139) * (zm - wm) := by
            simp [L₁, L₄', tangentFirst, tangentDiagDual, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]
          have h1 : PadicInt.toZModPow 2 (2 * 185 * 139 ^ 2 * L₁' * L₄') =
              2 * 185 * 139 ^ 2 * (18 * zm - 185 * xm - 139) * (zm - wm) := by
            simp [L₁', L₄', tangentFirstDual, tangentDiagDual, xm, zm, wm, map_sub, map_mul, map_pow, map_ofNat]
          rw [h1] at hm; rw [h0]; exact h123.elim id (fun ha ↦ absurd hm ha)
        have hB'nz : ((2 * 139 * L₁ * L₄' : ℤ_[5]) : ℚ_[5]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (2 * 139 * L₁ * L₄' : ℤ_[5]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((2 * 185 * 139 ^ 2 * L₁' * L₄' : ℤ_[5]) : ℚ_[5]) * ((2 * 139 * L₁ * L₄' : ℤ_[5]) : ℚ_[5]) =
            ((2 * 185 * 139 ^ 2 * (X - 1) * L₄' : ℤ_[5]) : ℚ_[5]) ^ 2 := by
          have hZ_prod : (2 * 185 * 139 ^ 2 * L₁' * L₄') * (2 * 139 * L₁ * L₄') =
              (2 * 185 * 139 ^ 2 * (X - 1) * L₄') ^ 2 := by
            calc (2 * 185 * 139 ^ 2 * L₁' * L₄') * (2 * 139 * L₁ * L₄')
                = 4 * 185 * 139 ^ 3 * (L₁ * L₁') * L₄' ^ 2 := by ring
              _ = 4 * 185 * 139 ^ 3 * (185 * 139 * (X - 1) ^ 2) * L₄' ^ 2 := by rw [hprod1]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[5] → ℚ_[5]) hZ_prod
        have hB_eq : ((2 * 185 * 139 ^ 2 * L₁' * L₄' : ℤ_[5]) : ℚ_[5]) = (d₁ : ℚ_[5]) * u ^ 2 := by
          dsimp [L₁', L₄', tangentFirstDual, tangentDiagDual] at h ⊢
          push_cast at h ⊢
          simp only [h2c, h185c, h139c, h18c]
          convert h using 1
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₁_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₁', L₄', tangentFirstDual, tangentDiagDual] at h ⊢
        push_cast at h ⊢
        simp only [h2c, h185c, h139c, h18c]
        convert h using 1
  have hB3_good : ∃ B₃ : ℤ_[5], ∃ v₃ : ℚ_[5], v₃ ≠ 0 ∧
      (B₃ : ℚ_[5]) = (d₃ : ℚ_[5]) * v₃ ^ 2 ∧
      PadicInt.toZModPow 2 B₃ ≠ 0 ∧
      PadicInt.toZModPow 2 B₃ ∈
        [PadicInt.toZModPow 2 (L₃ * L₄), PadicInt.toZModPow 2 (L₃' * L₄),
         PadicInt.toZModPow 2 (2 * 139 * L₃ * L₄'), PadicInt.toZModPow 2 (2 * 139 * L₃' * L₄')] := by
    rcases hL3₁ with ⟨u, hu_nz, h | h | h | h⟩
    · by_cases hm : PadicInt.toZModPow 2 (L₃ * L₄) = 0
      · have hm' : PadicInt.toZModPow 2 (L₃' * L₄) ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (L₃ * L₄) =
              (2 * 185 * xm - 3 * zm - 19 * wm) * (zm + wm) := by
            simp [L₃, L₄, tangentGaussian, tangentDiag, xm, zm, wm, map_add, map_mul, map_ofNat]; ring
          have h1 : PadicInt.toZModPow 2 (L₃' * L₄) =
              (2 * 185 * xm + 3 * zm + 19 * wm) * (zm + wm) := by
            simp [L₃', L₄, tangentGaussianDual, tangentDiag, xm, zm, wm, map_add, map_mul, map_ofNat]
          rw [h0] at hm; rw [h1]; exact h301.elim (fun ha ↦ absurd hm ha) id
        have hB'nz : ((L₃' * L₄ : ℤ_[5]) : ℚ_[5]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (L₃' * L₄ : ℤ_[5]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((L₃ * L₄ : ℤ_[5]) : ℚ_[5]) * ((L₃' * L₄ : ℤ_[5]) : ℚ_[5]) =
            ((((-19 : ℤ_[5]) * Z + 3 * W) * L₄ : ℤ_[5]) : ℚ_[5]) ^ 2 := by
          have hZ_prod : (L₃ * L₄) * (L₃' * L₄) = (((-19 : ℤ_[5]) * Z + 3 * W) * L₄) ^ 2 := by
            calc (L₃ * L₄) * (L₃' * L₄) = (L₃ * L₃') * L₄ ^ 2 := by ring
              _ = ((-19 : ℤ_[5]) * Z + 3 * W) ^ 2 * L₄ ^ 2 := by rw [hprod3]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[5] → ℚ_[5]) hZ_prod
        have hB_eq : ((L₃ * L₄ : ℤ_[5]) : ℚ_[5]) = (d₃ : ℚ_[5]) * u ^ 2 := by
          dsimp [L₃, L₄, tangentGaussian, tangentDiag] at h ⊢
          push_cast at h ⊢
          simp only [h2c, h185c, h3c, h19c]
          convert h using 1
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₃_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₃, L₄, tangentGaussian, tangentDiag] at h ⊢
        push_cast at h ⊢
        simp only [h2c, h185c, h3c, h19c]
        convert h using 1
    · by_cases hm : PadicInt.toZModPow 2 (L₃' * L₄) = 0
      · have hm' : PadicInt.toZModPow 2 (L₃ * L₄) ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (L₃ * L₄) =
              (2 * 185 * xm - 3 * zm - 19 * wm) * (zm + wm) := by
            simp [L₃, L₄, tangentGaussian, tangentDiag, xm, zm, wm, map_add, map_mul, map_ofNat]; ring
          have h1 : PadicInt.toZModPow 2 (L₃' * L₄) =
              (2 * 185 * xm + 3 * zm + 19 * wm) * (zm + wm) := by
            simp [L₃', L₄, tangentGaussianDual, tangentDiag, xm, zm, wm, map_add, map_mul, map_ofNat]
          rw [h1] at hm; rw [h0]; exact h301.elim id (fun ha ↦ absurd hm ha)
        have hB'nz : ((L₃ * L₄ : ℤ_[5]) : ℚ_[5]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (L₃ * L₄ : ℤ_[5]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((L₃' * L₄ : ℤ_[5]) : ℚ_[5]) * ((L₃ * L₄ : ℤ_[5]) : ℚ_[5]) =
            ((((-19 : ℤ_[5]) * Z + 3 * W) * L₄ : ℤ_[5]) : ℚ_[5]) ^ 2 := by
          have hZ_prod : (L₃' * L₄) * (L₃ * L₄) = (((-19 : ℤ_[5]) * Z + 3 * W) * L₄) ^ 2 := by
            calc (L₃' * L₄) * (L₃ * L₄) = (L₃ * L₃') * L₄ ^ 2 := by ring
              _ = ((-19 : ℤ_[5]) * Z + 3 * W) ^ 2 * L₄ ^ 2 := by rw [hprod3]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[5] → ℚ_[5]) hZ_prod
        have hB_eq : ((L₃' * L₄ : ℤ_[5]) : ℚ_[5]) = (d₃ : ℚ_[5]) * u ^ 2 := by
          dsimp [L₃', L₄, tangentGaussianDual, tangentDiag] at h ⊢
          push_cast at h ⊢
          simp only [h2c, h185c, h3c, h19c]
          convert h using 1
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₃_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₃', L₄, tangentGaussianDual, tangentDiag] at h ⊢
        push_cast at h ⊢
        simp only [h2c, h185c, h3c, h19c]
        convert h using 1
    · by_cases hm : PadicInt.toZModPow 2 (2 * 139 * L₃ * L₄') = 0
      · have hm' : PadicInt.toZModPow 2 (2 * 139 * L₃' * L₄') ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (2 * 139 * L₃ * L₄') =
              2 * 139 * (2 * 185 * xm - 3 * zm - 19 * wm) * (zm - wm) := by
            simp [L₃, L₄', tangentGaussian, tangentDiagDual, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]; ring
          have h1 : PadicInt.toZModPow 2 (2 * 139 * L₃' * L₄') =
              2 * 139 * (2 * 185 * xm + 3 * zm + 19 * wm) * (zm - wm) := by
            simp [L₃', L₄', tangentGaussianDual, tangentDiagDual, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]
          rw [h0] at hm; rw [h1]; exact h323.elim (fun ha ↦ absurd hm ha) id
        have hB'nz : ((2 * 139 * L₃' * L₄' : ℤ_[5]) : ℚ_[5]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (2 * 139 * L₃' * L₄' : ℤ_[5]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((2 * 139 * L₃ * L₄' : ℤ_[5]) : ℚ_[5]) * ((2 * 139 * L₃' * L₄' : ℤ_[5]) : ℚ_[5]) =
            ((2 * 139 * ((-19 : ℤ_[5]) * Z + 3 * W) * L₄' : ℤ_[5]) : ℚ_[5]) ^ 2 := by
          have hZ_prod : (2 * 139 * L₃ * L₄') * (2 * 139 * L₃' * L₄') =
              (2 * 139 * ((-19 : ℤ_[5]) * Z + 3 * W) * L₄') ^ 2 := by
            calc (2 * 139 * L₃ * L₄') * (2 * 139 * L₃' * L₄')
                = (2 * 139) ^ 2 * (L₃ * L₃') * L₄' ^ 2 := by ring
              _ = (2 * 139) ^ 2 * ((-19 : ℤ_[5]) * Z + 3 * W) ^ 2 * L₄' ^ 2 := by rw [hprod3]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[5] → ℚ_[5]) hZ_prod
        have hB_eq : ((2 * 139 * L₃ * L₄' : ℤ_[5]) : ℚ_[5]) = (d₃ : ℚ_[5]) * u ^ 2 := by
          dsimp [L₃, L₄', tangentGaussian, tangentDiagDual] at h ⊢
          push_cast at h ⊢
          simp only [h2c, h139c, h185c, h3c, h19c]
          convert h using 1
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₃_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₃, L₄', tangentGaussian, tangentDiagDual] at h ⊢
        push_cast at h ⊢
        simp only [h2c, h139c, h185c, h3c, h19c]
        convert h using 1
    · by_cases hm : PadicInt.toZModPow 2 (2 * 139 * L₃' * L₄') = 0
      · have hm' : PadicInt.toZModPow 2 (2 * 139 * L₃ * L₄') ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (2 * 139 * L₃ * L₄') =
              2 * 139 * (2 * 185 * xm - 3 * zm - 19 * wm) * (zm - wm) := by
            simp [L₃, L₄', tangentGaussian, tangentDiagDual, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]; ring
          have h1 : PadicInt.toZModPow 2 (2 * 139 * L₃' * L₄') =
              2 * 139 * (2 * 185 * xm + 3 * zm + 19 * wm) * (zm - wm) := by
            simp [L₃', L₄', tangentGaussianDual, tangentDiagDual, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]
          rw [h1] at hm; rw [h0]; exact h323.elim id (fun ha ↦ absurd hm ha)
        have hB'nz : ((2 * 139 * L₃ * L₄' : ℤ_[5]) : ℚ_[5]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (2 * 139 * L₃ * L₄' : ℤ_[5]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((2 * 139 * L₃' * L₄' : ℤ_[5]) : ℚ_[5]) * ((2 * 139 * L₃ * L₄' : ℤ_[5]) : ℚ_[5]) =
            ((2 * 139 * ((-19 : ℤ_[5]) * Z + 3 * W) * L₄' : ℤ_[5]) : ℚ_[5]) ^ 2 := by
          have hZ_prod : (2 * 139 * L₃' * L₄') * (2 * 139 * L₃ * L₄') =
              (2 * 139 * ((-19 : ℤ_[5]) * Z + 3 * W) * L₄') ^ 2 := by
            calc (2 * 139 * L₃' * L₄') * (2 * 139 * L₃ * L₄')
                = (2 * 139) ^ 2 * (L₃ * L₃') * L₄' ^ 2 := by ring
              _ = (2 * 139) ^ 2 * ((-19 : ℤ_[5]) * Z + 3 * W) ^ 2 * L₄' ^ 2 := by rw [hprod3]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[5] → ℚ_[5]) hZ_prod
        have hB_eq : ((2 * 139 * L₃' * L₄' : ℤ_[5]) : ℚ_[5]) = (d₃ : ℚ_[5]) * u ^ 2 := by
          dsimp [L₃', L₄', tangentGaussianDual, tangentDiagDual] at h ⊢
          push_cast at h ⊢
          simp only [h2c, h139c, h185c, h3c, h19c]
          convert h using 1
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₃_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₃', L₄', tangentGaussianDual, tangentDiagDual] at h ⊢
        push_cast at h ⊢
        simp only [h2c, h139c, h185c, h3c, h19c]
        convert h using 1
  rcases hB1_good with ⟨B₁, v₁, hv₁_nz, hB₁_eq, hB₁_mod, hB₁_mem⟩
  rcases hB3_good with ⟨B₃, v₃, hv₃_nz, hB₃_eq, hB₃_mod, hB₃_mem⟩
  obtain ⟨ha₅, w₁, hw₁_nz, hu₁⟩ :=
    padic_branch_unitPartModP hs₁_nz hs₁_ndvd hd₁_fac hv₁_nz hB₁_eq hB₁_mod
  obtain ⟨hb₅, w₃, hw₃_nz, hu₃⟩ :=
    padic_branch_unitPartModP hs₃_nz hs₃_ndvd hd₃_fac hv₃_nz hB₃_eq hB₃_mod
  have hB₁_mem' : PadicInt.toZModPow 2 B₁ ∈
      [(18 * zm + 185 * xm + 139) * (zm + wm),
       185 * 139 * (18 * zm - 185 * xm - 139) * (zm + wm),
       2 * 139 * (18 * zm + 185 * xm + 139) * (zm - wm),
       2 * 185 * 139 ^ 2 * (18 * zm - 185 * xm - 139) * (zm - wm)] := by
    convert hB₁_mem using 2 <;>
      simp [L₁, L₁', L₄, L₄', tangentFirst, tangentFirstDual, tangentDiag, tangentDiagDual,
        xm, zm, wm, map_add, map_sub, map_mul, map_pow, map_ofNat] <;> ring
  have hB₃_mem' : PadicInt.toZModPow 2 B₃ ∈
      [(2 * 185 * xm - 3 * zm - 19 * wm) * (zm + wm),
       (2 * 185 * xm + 3 * zm + 19 * wm) * (zm + wm),
       2 * 139 * (2 * 185 * xm - 3 * zm - 19 * wm) * (zm - wm),
       2 * 139 * (2 * 185 * xm + 3 * zm + 19 * wm) * (zm - wm)] := by
    convert hB₃_mem using 2 <;>
      simp [L₃, L₃', L₄, L₄', tangentGaussian, tangentGaussianDual, tangentDiag, tangentDiagDual,
        xm, zm, wm, map_add, map_sub, map_mul, map_ofNat] <;> ring
  obtain ⟨⟨u₃, hu₃_nz, hmod_u₃⟩, ⟨u₁, hu₁_nz, hmod_u₁⟩⟩ :=
    hpar25 (PadicInt.toZModPow 2 B₁) hB₁_mem' hB₁_mod (PadicInt.toZModPow 2 B₃) hB₃_mem' hB₃_mod
  have hsq_s3 : (∃ r : ZMod 5, (s₃ : ZMod 5) = r ^ 2) ↔
      (∃ r : ZMod 5, (if decide ((PadicInt.toZModPow 2 B₃).val % 5 = 0) then (1 : ZMod 5) else 2) = r ^ 2) := by
    have h := zmodFive_sq_iff_of_mul_sq _ _ w₃ u₃ hw₃_nz hu₃_nz (hu₃.symm.trans hmod_u₃)
    simpa using h
  have hsq_s1 : (∃ r : ZMod 5, (s₁ : ZMod 5) = r ^ 2) ↔
      (∃ r : ZMod 5, (if (decide ((PadicInt.toZModPow 2 B₁).val % 5 = 0) ↔
          decide ((PadicInt.toZModPow 2 B₃).val % 5 = 0)) then (2 : ZMod 5) else 1) = r ^ 2) := by
    have h := zmodFive_sq_iff_of_mul_sq _ _ w₁ u₁ hw₁_nz hu₁_nz (hu₁.symm.trans hmod_u₁)
    simpa using h
  have hb₅_eq : b₅ = b₃₇ := by
    rw [hb₅]
    exact zmodFive_sThree_parity sgn₃ b₃₇ b₁₃₉ (decide ((PadicInt.toZModPow 2 B₃).val % 5 = 0))
      (by simpa [s₃] using hsq_s3)
  have hxor_eq : xor (xor a₂ a₅) (xor a₃₇ b₅) = true := by
    rw [ha₅, hb₅]
    exact zmodFive_sOne_parity sgn₁ a₂ a₃₇ a₁₃₉
      (decide ((PadicInt.toZModPow 2 B₁).val % 5 = 0))
      (decide ((PadicInt.toZModPow 2 B₃).val % 5 = 0))
      (by simpa [s₁] using hsq_s1)
  exact ⟨hb₅_eq, hxor_eq⟩

/-!
## Section C: `ℓ = 37` Parity Law and the Complete Adelic `4`-Covering Obstruction
-/

private def zLiftThirtySeven (x₀ : Fin 37) (bZ : Bool) : ZMod (37 ^ 2) :=
  let z₀ : ℤ := if bZ then 19 else 18
  let r : ℤ := ((185 * (x₀.val : ℤ) ^ 2 + 139 - z₀ ^ 2) / 37) % 37
  let k : ℤ := if bZ then r else -r
  ((z₀ + 37 * k : ℤ) : ZMod (37 ^ 2))

private def wLiftThirtySeven (x₀ : Fin 37) (bW : Bool) : ZMod (37 ^ 2) :=
  let w₀ : ℤ := if bW then 34 else 3
  let r : ℤ := ((185 * (x₀.val : ℤ) ^ 2 - 139 - w₀ ^ 2) / 37) % 37
  let k : ℤ := if bW then 6 * r else -6 * r
  ((w₀ + 37 * k : ℤ) : ZMod (37 ^ 2))

private theorem zmodThirtySeven_sq_rem : ∀ z : ZMod 37,
    z ^ 2 = (139 : ZMod 37) → z = 18 ∨ z = 19 := by
  decide

private theorem zmodThirtySeven_sq_rem_neg : ∀ w : ZMod 37,
    w ^ 2 = (-139 : ZMod 37) → w = 3 ∨ w = 34 := by
  decide

private theorem zLiftThirtySeven_sq :
    ∀ (x₀ : Fin 37) (bZ : Bool),
      185 * (x₀.val : ZMod (37 ^ 2)) ^ 2 + 139 = (zLiftThirtySeven x₀ bZ) ^ 2 := by
  decide

private theorem wLiftThirtySeven_sq :
    ∀ (x₀ : Fin 37) (bW : Bool),
      185 * (x₀.val : ZMod (37 ^ 2)) ^ 2 - 139 = (wLiftThirtySeven x₀ bW) ^ 2 := by
  decide

private theorem zmodThirtySeven_lift_eq_of_sq_eq (z₀ inv a b : ZMod (37 ^ 2))
    (hinv : inv * (2 * z₀ * 37) = 37)
    (hsq : (z₀ + 37 * a) ^ 2 = (z₀ + 37 * b) ^ 2) :
    z₀ + 37 * a = z₀ + 37 * b := by
  have h37sq : (37 : ZMod (37 ^ 2)) ^ 2 = 0 := by decide
  have hdiff : (2 * z₀ * 37) * (a - b) = 0 := by
    calc (2 * z₀ * 37) * (a - b)
        = ((z₀ + 37 * a) ^ 2 - (z₀ + 37 * b) ^ 2) - 37 ^ 2 * (a ^ 2 - b ^ 2) := by ring
      _ = 0 := by rw [hsq, h37sq]; ring
  have h37ab : 37 * (a - b) = 0 := by
    calc 37 * (a - b) = (inv * (2 * z₀ * 37)) * (a - b) := by rw [hinv]
      _ = inv * ((2 * z₀ * 37) * (a - b)) := by ring
      _ = 0 := by rw [hdiff, mul_zero]
  calc z₀ + 37 * a = (z₀ + 37 * b) + 37 * (a - b) := by ring
    _ = z₀ + 37 * b := by rw [h37ab, add_zero]

private theorem zLiftThirtySeven_unique_aux
    (x₀ k : Fin 37) (bZ : Bool) :
    let z : ZMod (37 ^ 2) := ((if bZ then (19 : ℤ) else 18) : ZMod (37 ^ 2)) + 37 * (k.val : ZMod (37 ^ 2))
    185 * (x₀.val : ZMod (37 ^ 2)) ^ 2 + 139 = z ^ 2 →
    z = zLiftThirtySeven x₀ bZ := by
  intro z hz
  have hL := zLiftThirtySeven_sq x₀ bZ
  have heq : z ^ 2 = (zLiftThirtySeven x₀ bZ) ^ 2 := hz.symm.trans hL
  cases bZ
  · dsimp [z, zLiftThirtySeven] at heq ⊢
    push_cast at heq ⊢
    exact zmodThirtySeven_lift_eq_of_sq_eq 18 (-1) _ _ (by decide) heq
  · dsimp [z, zLiftThirtySeven] at heq ⊢
    push_cast at heq ⊢
    exact zmodThirtySeven_lift_eq_of_sq_eq 19 1 _ _ (by decide) heq

private theorem wLiftThirtySeven_unique_aux
    (x₀ k : Fin 37) (bW : Bool) :
    let w : ZMod (37 ^ 2) := ((if bW then (34 : ℤ) else 3) : ZMod (37 ^ 2)) + 37 * (k.val : ZMod (37 ^ 2))
    185 * (x₀.val : ZMod (37 ^ 2)) ^ 2 - 139 = w ^ 2 →
    w = wLiftThirtySeven x₀ bW := by
  intro w hw
  have hL := wLiftThirtySeven_sq x₀ bW
  have heq : w ^ 2 = (wLiftThirtySeven x₀ bW) ^ 2 := hw.symm.trans hL
  cases bW
  · dsimp [w, wLiftThirtySeven] at heq ⊢
    push_cast at heq ⊢
    exact zmodThirtySeven_lift_eq_of_sq_eq 3 (-6) _ _ (by decide) heq
  · dsimp [w, wLiftThirtySeven] at heq ⊢
    push_cast at heq ⊢
    exact zmodThirtySeven_lift_eq_of_sq_eq 34 6 _ _ (by decide) heq

private theorem zmodThirtySeven_split (z : ZMod (37 ^ 2)) :
    z = ((z.val % 37 : ℕ) : ZMod (37 ^ 2)) + 37 * ((z.val / 37 : ℕ) : ZMod (37 ^ 2)) := by
  have h : z.val = z.val % 37 + 37 * (z.val / 37) := (Nat.mod_add_div z.val 37).symm
  calc z = (z.val : ZMod (37 ^ 2)) := (ZMod.natCast_zmod_val z).symm
    _ = ((z.val % 37 + 37 * (z.val / 37) : ℕ) : ZMod (37 ^ 2)) := by rw [← h]
    _ = ((z.val % 37 : ℕ) : ZMod (37 ^ 2)) + 37 * ((z.val / 37 : ℕ) : ZMod (37 ^ 2)) := by push_cast; ring

private theorem zLiftThirtySeven_unique (x₀ : Fin 37) (z : ZMod (37 ^ 2))
    (hz : 185 * (x₀.val : ZMod (37 ^ 2)) ^ 2 + 139 = z ^ 2) :
    z = zLiftThirtySeven x₀ false ∨ z = zLiftThirtySeven x₀ true := by
  have hmod : (z.val : ZMod 37) ^ 2 = 139 := by
    let φ := ZMod.castHom (by norm_num : 37 ∣ 37 ^ 2) (ZMod 37)
    have hz' := congrArg φ hz
    have h185 : (185 : ZMod 37) = 0 := by decide
    simp only [map_add, map_mul, map_pow, map_ofNat, h185, zero_mul, zero_add] at hz'
    have hφz : φ z = (z.val : ZMod 37) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      simp [φ]
    rw [hφz] at hz'
    exact hz'.symm
  have hrem := zmodThirtySeven_sq_rem (z.val : ZMod 37) hmod
  have hlt : z.val / 37 < 37 := Nat.div_lt_of_lt_mul (by simpa [sq] using z.val_lt)
  let k : Fin 37 := ⟨z.val / 37, hlt⟩
  have hsplit := zmodThirtySeven_split z
  rcases hrem with h18 | h19
  · left
    have hrem18 : z.val % 37 = 18 := by
      have h0 : ((z.val % 37 : ℕ) : ZMod 37) = (18 : ℕ) := by simpa [ZMod.natCast_mod] using h18
      have h1 := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_natCast] at h1
      simpa [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 37))] using h1
    have hzeq : z = ((if false then (19 : ℤ) else 18) : ZMod (37 ^ 2)) + 37 * (k.val : ZMod (37 ^ 2)) := by
      rw [hsplit, hrem18]; simp [k]
    rw [hzeq]
    exact zLiftThirtySeven_unique_aux x₀ k false (by rw [← hzeq]; exact hz)
  · right
    have hrem19 : z.val % 37 = 19 := by
      have h0 : ((z.val % 37 : ℕ) : ZMod 37) = (19 : ℕ) := by simpa [ZMod.natCast_mod] using h19
      have h1 := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_natCast] at h1
      simpa [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 37))] using h1
    have hzeq : z = ((if true then (19 : ℤ) else 18) : ZMod (37 ^ 2)) + 37 * (k.val : ZMod (37 ^ 2)) := by
      rw [hsplit, hrem19]; simp [k]
    rw [hzeq]
    exact zLiftThirtySeven_unique_aux x₀ k true (by rw [← hzeq]; exact hz)

private theorem wLiftThirtySeven_unique (x₀ : Fin 37) (w : ZMod (37 ^ 2))
    (hw : 185 * (x₀.val : ZMod (37 ^ 2)) ^ 2 - 139 = w ^ 2) :
    w = wLiftThirtySeven x₀ false ∨ w = wLiftThirtySeven x₀ true := by
  have hmod : (w.val : ZMod 37) ^ 2 = -139 := by
    let φ := ZMod.castHom (by norm_num : 37 ∣ 37 ^ 2) (ZMod 37)
    have hw' := congrArg φ hw
    have h185 : (185 : ZMod 37) = 0 := by decide
    simp only [map_sub, map_mul, map_pow, map_ofNat, h185, zero_mul, zero_sub] at hw'
    have hφw : φ w = (w.val : ZMod 37) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val w]
      simp [φ]
    rw [hφw] at hw'
    exact hw'.symm
  have hrem := zmodThirtySeven_sq_rem_neg (w.val : ZMod 37) hmod
  have hlt : w.val / 37 < 37 := Nat.div_lt_of_lt_mul (by simpa [sq] using w.val_lt)
  let k : Fin 37 := ⟨w.val / 37, hlt⟩
  have hsplit := zmodThirtySeven_split w
  rcases hrem with h3 | h34
  · left
    have hrem3 : w.val % 37 = 3 := by
      have h0 : ((w.val % 37 : ℕ) : ZMod 37) = (3 : ℕ) := by simpa [ZMod.natCast_mod] using h3
      have h1 := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_natCast] at h1
      simpa [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 37))] using h1
    have hweq : w = ((if false then (34 : ℤ) else 3) : ZMod (37 ^ 2)) + 37 * (k.val : ZMod (37 ^ 2)) := by
      rw [hsplit, hrem3]; simp [k]
    rw [hweq]
    exact wLiftThirtySeven_unique_aux x₀ k false (by rw [← hweq]; exact hw)
  · right
    have hrem34 : w.val % 37 = 34 := by
      have h0 : ((w.val % 37 : ℕ) : ZMod 37) = (34 : ℕ) := by simpa [ZMod.natCast_mod] using h34
      have h1 := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_natCast] at h1
      simpa [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 37))] using h1
    have hweq : w = ((if true then (34 : ℤ) else 3) : ZMod (37 ^ 2)) + 37 * (k.val : ZMod (37 ^ 2)) := by
      rw [hsplit, hrem34]; simp [k]
    rw [hweq]
    exact wLiftThirtySeven_unique_aux x₀ k true (by rw [← hweq]; exact hw)

private def isSqModThirtySeven (x : ZMod 37) : Bool :=
  (List.finRange 37).any (fun r ↦ r ^ 2 == x)

private theorem isSqModThirtySeven_iff : ∀ x : ZMod 37,
    isSqModThirtySeven x = true ↔ ∃ r : ZMod 37, x = r ^ 2 := by
  decide

private theorem modOneThreeSixNineCheck_nz :
    ∀ (x₀ : Fin 37) (bZ bW : Bool),
      let xm : ZMod (37 ^ 2) := (x₀.val : ZMod (37 ^ 2))
      let zm := zLiftThirtySeven x₀ bZ
      let wm := wLiftThirtySeven x₀ bW
      ((18 * zm + 185 * xm + 139) * (zm + wm) ≠ 0 ∨
        185 * 139 * (18 * zm - 185 * xm - 139) * (zm + wm) ≠ 0) ∧
      (2 * 139 * (18 * zm + 185 * xm + 139) * (zm - wm) ≠ 0 ∨
        2 * 185 * 139 ^ 2 * (18 * zm - 185 * xm - 139) * (zm - wm) ≠ 0) ∧
      ((2 * 185 * xm - 3 * zm - 19 * wm) * (zm + wm) ≠ 0 ∨
        (2 * 185 * xm + 3 * zm + 19 * wm) * (zm + wm) ≠ 0) ∧
      (2 * 139 * (2 * 185 * xm - 3 * zm - 19 * wm) * (zm - wm) ≠ 0 ∨
        2 * 139 * (2 * 185 * xm + 3 * zm + 19 * wm) * (zm - wm) ≠ 0) := by
  decide

private theorem modOneThreeSixNineCheck_sq :
    ∀ (x₀ : Fin 37) (bZ bW : Bool),
      let xm : ZMod (37 ^ 2) := (x₀.val : ZMod (37 ^ 2))
      let zm := zLiftThirtySeven x₀ bZ
      let wm := wLiftThirtySeven x₀ bW
      let b1 : List (ZMod (37 ^ 2)) :=
        [(18 * zm + 185 * xm + 139) * (zm + wm),
         185 * 139 * (18 * zm - 185 * xm - 139) * (zm + wm),
         2 * 139 * (18 * zm + 185 * xm + 139) * (zm - wm),
         2 * 185 * 139 ^ 2 * (18 * zm - 185 * xm - 139) * (zm - wm)]
      let b3 : List (ZMod (37 ^ 2)) :=
        [(2 * 185 * xm - 3 * zm - 19 * wm) * (zm + wm),
         (2 * 185 * xm + 3 * zm + 19 * wm) * (zm + wm),
         2 * 139 * (2 * 185 * xm - 3 * zm - 19 * wm) * (zm - wm),
         2 * 139 * (2 * 185 * xm + 3 * zm + 19 * wm) * (zm - wm)]
      b3.all (fun B₃ ↦ B₃ == 0 || (isSqModThirtySeven (unitPartModP 37 B₃) == decide (B₃.val % 37 = 0))) = true ∧
      b1.all (fun B₁ ↦ B₁ == 0 || b3.all (fun B₃ ↦ B₃ == 0 ||
        (isSqModThirtySeven (unitPartModP 37 B₁) == (decide (B₁.val % 37 = 0) == decide (B₃.val % 37 = 0))))) = true := by
  decide

private theorem zmodThirtySeven_sq_iff_of_mul_sq [Fact (Nat.Prime 37)] (a b w u : ZMod 37)
    (hw : w ≠ 0) (hu : u ≠ 0) (h : a * w ^ 2 = b * u ^ 2) :
    (∃ r : ZMod 37, a = r ^ 2) ↔ (∃ r : ZMod 37, b = r ^ 2) := by
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r * w * u⁻¹, ?_⟩
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    calc b = (b * u ^ 2) * (u ^ 2)⁻¹ := by field_simp [hu2]
      _ = (r ^ 2 * w ^ 2) * (u ^ 2)⁻¹ := by rw [← h]
      _ = (r * w * u⁻¹) ^ 2 := by ring
  · rintro ⟨r, rfl⟩
    refine ⟨r * u * w⁻¹, ?_⟩
    have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
    calc a = (a * w ^ 2) * (w ^ 2)⁻¹ := by field_simp [hw2]
      _ = (r ^ 2 * u ^ 2) * (w ^ 2)⁻¹ := by rw [h]
      _ = (r * u * w⁻¹) ^ 2 := by ring

private theorem zmodThirtySeven_sThree_parity (sgn₃ b₅ b₁₃₉ c₃ : Bool)
    (h : (∃ r : ZMod 37, ((if sgn₃ then (1 : ℤ) else -1) *
        boolFactor true 2 * boolFactor b₅ 5 * boolFactor b₁₃₉ 139 : ZMod 37) = r ^ 2) ↔
      (∃ r : ZMod 37, (if c₃ then (1 : ZMod 37) else 2) = r ^ 2)) :
    c₃ = b₅ := by
  cases sgn₃ <;> cases b₅ <;> cases b₁₃₉ <;> cases c₃ <;> revert h <;> decide

private theorem zmodThirtySeven_sOne_parity (sgn₁ a₂ a₅ a₁₃₉ c₁ c₃ : Bool)
    (h : (∃ r : ZMod 37, ((if sgn₁ then (1 : ℤ) else -1) *
        boolFactor a₂ 2 * boolFactor a₅ 5 * boolFactor a₁₃₉ 139 : ZMod 37) = r ^ 2) ↔
      (∃ r : ZMod 37, (if (c₁ ↔ c₃) then (1 : ZMod 37) else 2) = r ^ 2)) :
    xor (xor a₂ a₅) (xor c₁ c₃) = false := by
  cases sgn₁ <;> cases a₂ <;> cases a₅ <;> cases a₁₃₉ <;> cases c₁ <;> cases c₃ <;> revert h <;> decide

private theorem modOneThreeSixNineCheck_of_zm_wm (xm zm wm : ZMod (37 ^ 2))
    (hmZ : 185 * xm ^ 2 + 139 = zm ^ 2) (hmW : 185 * xm ^ 2 - 139 = wm ^ 2) :
    ((18 * zm + 185 * xm + 139) * (zm + wm) ≠ 0 ∨
      185 * 139 * (18 * zm - 185 * xm - 139) * (zm + wm) ≠ 0) ∧
    (2 * 139 * (18 * zm + 185 * xm + 139) * (zm - wm) ≠ 0 ∨
      2 * 185 * 139 ^ 2 * (18 * zm - 185 * xm - 139) * (zm - wm) ≠ 0) ∧
    ((2 * 185 * xm - 3 * zm - 19 * wm) * (zm + wm) ≠ 0 ∨
      (2 * 185 * xm + 3 * zm + 19 * wm) * (zm + wm) ≠ 0) ∧
    (2 * 139 * (2 * 185 * xm - 3 * zm - 19 * wm) * (zm - wm) ≠ 0 ∨
      2 * 139 * (2 * 185 * xm + 3 * zm + 19 * wm) * (zm - wm) ≠ 0) ∧
    ([(2 * 185 * xm - 3 * zm - 19 * wm) * (zm + wm),
      (2 * 185 * xm + 3 * zm + 19 * wm) * (zm + wm),
      2 * 139 * (2 * 185 * xm - 3 * zm - 19 * wm) * (zm - wm),
      2 * 139 * (2 * 185 * xm + 3 * zm + 19 * wm) * (zm - wm)].all
        (fun B₃ ↦ B₃ == 0 || (isSqModThirtySeven (unitPartModP 37 B₃) == decide (B₃.val % 37 = 0))) = true) ∧
    ([(18 * zm + 185 * xm + 139) * (zm + wm),
      185 * 139 * (18 * zm - 185 * xm - 139) * (zm + wm),
      2 * 139 * (18 * zm + 185 * xm + 139) * (zm - wm),
      2 * 185 * 139 ^ 2 * (18 * zm - 185 * xm - 139) * (zm - wm)].all
        (fun B₁ ↦ B₁ == 0 ||
          [(2 * 185 * xm - 3 * zm - 19 * wm) * (zm + wm),
           (2 * 185 * xm + 3 * zm + 19 * wm) * (zm + wm),
           2 * 139 * (2 * 185 * xm - 3 * zm - 19 * wm) * (zm - wm),
           2 * 139 * (2 * 185 * xm + 3 * zm + 19 * wm) * (zm - wm)].all
            (fun B₃ ↦ B₃ == 0 ||
              (isSqModThirtySeven (unitPartModP 37 B₁) == (decide (B₁.val % 37 = 0) == decide (B₃.val % 37 = 0))))) = true) := by
  let x₀ : Fin 37 := ⟨xm.val % 37, Nat.mod_lt _ (by decide)⟩
  let t : Fin 37 := ⟨xm.val / 37, Nat.div_lt_of_lt_mul (by simpa [sq] using xm.val_lt)⟩
  have hxm_split : xm = (x₀.val : ZMod (37 ^ 2)) + 37 * (t.val : ZMod (37 ^ 2)) :=
    zmodThirtySeven_split xm
  have h185_37 : (185 : ZMod (37 ^ 2)) * 37 = 0 := by decide
  have h37_sq : (37 : ZMod (37 ^ 2)) ^ 2 = 0 := by decide
  have h185xm : 185 * xm = 185 * (x₀.val : ZMod (37 ^ 2)) := by
    rw [hxm_split]
    calc 185 * ((x₀.val : ZMod (37 ^ 2)) + 37 * (t.val : ZMod (37 ^ 2)))
        = 185 * (x₀.val : ZMod (37 ^ 2)) + (185 * 37) * (t.val : ZMod (37 ^ 2)) := by ring
      _ = 185 * (x₀.val : ZMod (37 ^ 2)) := by rw [h185_37, zero_mul, add_zero]
  have h2_185xm : 2 * 185 * xm = 2 * 185 * (x₀.val : ZMod (37 ^ 2)) := by
    linear_combination 2 * h185xm
  have h185xm2 : 185 * xm ^ 2 = 185 * (x₀.val : ZMod (37 ^ 2)) ^ 2 := by
    rw [hxm_split]
    calc 185 * ((x₀.val : ZMod (37 ^ 2)) + 37 * (t.val : ZMod (37 ^ 2))) ^ 2
        = 185 * (x₀.val : ZMod (37 ^ 2)) ^ 2 +
            2 * (x₀.val : ZMod (37 ^ 2)) * (t.val : ZMod (37 ^ 2)) * (185 * 37) +
            185 * (t.val : ZMod (37 ^ 2)) ^ 2 * 37 ^ 2 := by ring
      _ = 185 * (x₀.val : ZMod (37 ^ 2)) ^ 2 := by rw [h185_37, h37_sq]; ring
  rw [h185xm2] at hmZ hmW
  rw [h2_185xm, h185xm]
  rcases zLiftThirtySeven_unique x₀ zm hmZ with hzm | hzm
  all_goals rcases wLiftThirtySeven_unique x₀ wm hmW with hwm | hwm
  all_goals
    rw [hzm, hwm]
    exact ⟨(modOneThreeSixNineCheck_nz x₀ _ _).1,
      (modOneThreeSixNineCheck_nz x₀ _ _).2.1,
      (modOneThreeSixNineCheck_nz x₀ _ _).2.2.1,
      (modOneThreeSixNineCheck_nz x₀ _ _).2.2.2,
      (modOneThreeSixNineCheck_sq x₀ _ _).1,
      (modOneThreeSixNineCheck_sq x₀ _ _).2⟩

/-- At `ℓ = 37`, any local `4`-covering lift `(d₁, d₃)` on `E_{185 * 139}` with bad-supported
squarefree parameters (and `b₂ = true` from `ℚ_[2]`) forces `b₅ = b₃₇` and
`xor (xor a₂ a₅) (xor a₃₇ b₃₇) = false`, directly contradicting the `ℓ = 5` parity law. -/
private theorem zmodThirtySeven_two_not_sq : ¬ ∃ r : ZMod 37, (2 : ZMod 37) = r ^ 2 := by
  rw [← isSqModThirtySeven_iff]; decide

theorem padicThirtySeven_parity_of_lifts [Fact (Nat.Prime 37)]
    {sgn₁ sgn₃ a₂ a₅ a₃₇ a₁₃₉ b₅ b₃₇ b₁₃₉ : Bool}
    (d₁ d₃ : ℤ)
    (hd₁_eq : d₁ = (if sgn₁ then (1 : ℤ) else -1) *
      boolFactor a₂ 2 * boolFactor a₅ 5 * boolFactor a₃₇ 37 * boolFactor a₁₃₉ 139)
    (hd₃_eq : d₃ = (if sgn₃ then (1 : ℤ) else -1) *
      boolFactor true 2 * boolFactor b₅ 5 * boolFactor b₃₇ 37 * boolFactor b₁₃₉ 139)
    (hloc : ∃ x y z w : ℚ_[37], (x ≠ 0 ∨ y ≠ 0) ∧
      (185 : ℚ_[37]) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
      (185 : ℚ_[37]) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
      FirstTangentLiftAt ℚ_[37] 185 139 1 1 18 d₁ x y z w ∧
      GaussianTangentLiftAt ℚ_[37] 185 139 (-11) 8 d₃ x y z w) :
    b₅ = b₃₇ ∧ xor (xor a₂ a₅) (xor a₃₇ b₃₇) = false := by
  rcases hloc with ⟨x, y, z, w, hxy, hZ, hW, hL1, hL3⟩
  rcases exists_primitive_padicInt_of_padic_diagonal hxy hZ hW hL1 hL3 with
    ⟨X₀, Y₀, Z₀, W₀, hprim, hZ₀, hW₀, hL1₀, hL3₀⟩
  rcases padic_normalized_of_oneEightFive_oneThreeNine (ℓ := 37) (by norm_num) (by norm_num)
    hprim hZ₀ hW₀ hL1₀ hL3₀ with ⟨X, Z, W, hZ₁, hW₁, hL1₁, hL3₁⟩
  let L₁ : ℤ_[37] := tangentFirst 185 139 1 1 18 X 1 Z
  let L₁' : ℤ_[37] := tangentFirstDual 185 139 1 1 18 X 1 Z
  let L₃ : ℤ_[37] := tangentGaussian 185 (-11) 8 X Z W
  let L₃' : ℤ_[37] := tangentGaussianDual 185 (-11) 8 X Z W
  let L₄ : ℤ_[37] := tangentDiag Z W
  let L₄' : ℤ_[37] := tangentDiagDual Z W
  have hprod1 : L₁ * L₁' = 185 * 139 * (X - 1) ^ 2 := by
    dsimp [L₁, L₁', tangentFirst, tangentFirstDual]
    linear_combination -324 * hZ₁
  have hprod3 : L₃ * L₃' = ((-19 : ℤ_[37]) * Z + 3 * W) ^ 2 := by
    dsimp [L₃, L₃', tangentGaussian, tangentGaussianDual]
    linear_combination 370 * hZ₁ + 370 * hW₁
  have hprod4 : L₄ * L₄' = 2 * 139 := by
    dsimp [L₄, L₄', tangentDiag, tangentDiagDual]
    linear_combination -hZ₁ + hW₁
  let xm := PadicInt.toZModPow 2 X
  let zm := PadicInt.toZModPow 2 Z
  let wm := PadicInt.toZModPow 2 W
  have hmZ : 185 * xm ^ 2 + 139 = zm ^ 2 := by
    have h := congrArg (PadicInt.toZModPow (p := 37) 2) hZ₁
    simpa [xm, zm, map_add, map_mul, map_pow, map_ofNat] using h
  have hmW : 185 * xm ^ 2 - 139 = wm ^ 2 := by
    have h := congrArg (PadicInt.toZModPow (p := 37) 2) hW₁
    simpa [xm, wm, map_sub, map_mul, map_pow, map_ofNat] using h
  obtain ⟨h101, h123, h301, h323, hsq3_all, hsq1_all⟩ :=
    modOneThreeSixNineCheck_of_zm_wm xm zm wm hmZ hmW
  -- Factor d₁ = s₁ * 37^{a₃₇}, d₃ = s₃ * 37^{b₃₇}
  let s₁ : ℤ := (if sgn₁ then (1 : ℤ) else -1) *
    boolFactor a₂ 2 * boolFactor a₅ 5 * boolFactor a₁₃₉ 139
  let s₃ : ℤ := (if sgn₃ then (1 : ℤ) else -1) *
    boolFactor true 2 * boolFactor b₅ 5 * boolFactor b₁₃₉ 139
  have hs₁_nz : s₁ ≠ 0 := by
    dsimp [s₁]; cases sgn₁ <;> cases a₂ <;> cases a₅ <;> cases a₁₃₉ <;> norm_num [boolFactor]
  have hs₃_nz : s₃ ≠ 0 := by
    dsimp [s₃]; cases sgn₃ <;> cases b₅ <;> cases b₁₃₉ <;> norm_num [boolFactor]
  have hs₁_ndvd : ¬ (37 : ℤ) ∣ s₁ := by
    dsimp [s₁]; cases sgn₁ <;> cases a₂ <;> cases a₅ <;> cases a₁₃₉ <;> decide
  have hs₃_ndvd : ¬ (37 : ℤ) ∣ s₃ := by
    dsimp [s₃]; cases sgn₃ <;> cases b₅ <;> cases b₁₃₉ <;> decide
  have hd₁_fac : d₁ = s₁ * if a₃₇ then (37 : ℤ) else 1 := by
    rw [hd₁_eq]; dsimp [s₁, boolFactor]; split_ifs <;> ring
  have hd₃_fac : d₃ = s₃ * if b₃₇ then (37 : ℤ) else 1 := by
    rw [hd₃_eq]; dsimp [s₃, boolFactor]; split_ifs <;> ring
  have hd₁_nz : d₁ ≠ 0 := by
    rw [hd₁_fac]; exact mul_ne_zero hs₁_nz (by split_ifs <;> norm_num)
  have hd₃_nz : d₃ ≠ 0 := by
    rw [hd₃_fac]; exact mul_ne_zero hs₃_nz (by split_ifs <;> norm_num)
  have h185c : ((185 : ℤ_[37]) : ℚ_[37]) = 185 := by norm_cast
  have h139c : ((139 : ℤ_[37]) : ℚ_[37]) = 139 := by norm_cast
  have h2c : ((2 : ℤ_[37]) : ℚ_[37]) = 2 := by norm_cast
  have h18c : ((18 : ℤ_[37]) : ℚ_[37]) = 18 := by norm_cast
  have h3c : ((3 : ℤ_[37]) : ℚ_[37]) = 3 := by norm_cast
  have h19c : ((19 : ℤ_[37]) : ℚ_[37]) = 19 := by norm_cast
  have hB1_good : ∃ B₁ : ℤ_[37], ∃ v₁ : ℚ_[37], v₁ ≠ 0 ∧
      (B₁ : ℚ_[37]) = (d₁ : ℚ_[37]) * v₁ ^ 2 ∧
      PadicInt.toZModPow 2 B₁ ≠ 0 ∧
      PadicInt.toZModPow 2 B₁ ∈
        [PadicInt.toZModPow 2 (L₁ * L₄), PadicInt.toZModPow 2 (185 * 139 * L₁' * L₄),
         PadicInt.toZModPow 2 (2 * 139 * L₁ * L₄'), PadicInt.toZModPow 2 (2 * 185 * 139 ^ 2 * L₁' * L₄')] := by
    rcases hL1₁ with ⟨u, hu_nz, h | h | h | h⟩
    · by_cases hm : PadicInt.toZModPow 2 (L₁ * L₄) = 0
      · have hm' : PadicInt.toZModPow 2 (185 * 139 * L₁' * L₄) ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (L₁ * L₄) =
              (18 * zm + 185 * xm + 139) * (zm + wm) := by
            simp [L₁, L₄, tangentFirst, tangentDiag, xm, zm, wm, map_add, map_mul, map_ofNat]
          have h1 : PadicInt.toZModPow 2 (185 * 139 * L₁' * L₄) =
              185 * 139 * (18 * zm - 185 * xm - 139) * (zm + wm) := by
            simp [L₁', L₄, tangentFirstDual, tangentDiag, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]
          rw [h0] at hm; rw [h1]; exact h101.elim (fun ha ↦ absurd hm ha) id
        have hB'nz : ((185 * 139 * L₁' * L₄ : ℤ_[37]) : ℚ_[37]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (185 * 139 * L₁' * L₄ : ℤ_[37]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((L₁ * L₄ : ℤ_[37]) : ℚ_[37]) * ((185 * 139 * L₁' * L₄ : ℤ_[37]) : ℚ_[37]) =
            ((185 * 139 * (X - 1) * L₄ : ℤ_[37]) : ℚ_[37]) ^ 2 := by
          have hZ_prod : (L₁ * L₄) * (185 * 139 * L₁' * L₄) = (185 * 139 * (X - 1) * L₄) ^ 2 := by
            calc (L₁ * L₄) * (185 * 139 * L₁' * L₄) = 185 * 139 * (L₁ * L₁') * L₄ ^ 2 := by ring
              _ = 185 * 139 * (185 * 139 * (X - 1) ^ 2) * L₄ ^ 2 := by rw [hprod1]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[37] → ℚ_[37]) hZ_prod
        have hB_eq : ((L₁ * L₄ : ℤ_[37]) : ℚ_[37]) = (d₁ : ℚ_[37]) * u ^ 2 := by
          dsimp [L₁, L₄, tangentFirst, tangentDiag]; push_cast
          simpa [tangentFirst, tangentDiag] using h
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₁_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₁, L₄, tangentFirst, tangentDiag]; push_cast
        simpa [tangentFirst, tangentDiag] using h
    · by_cases hm : PadicInt.toZModPow 2 (185 * 139 * L₁' * L₄) = 0
      · have hm' : PadicInt.toZModPow 2 (L₁ * L₄) ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (L₁ * L₄) =
              (18 * zm + 185 * xm + 139) * (zm + wm) := by
            simp [L₁, L₄, tangentFirst, tangentDiag, xm, zm, wm, map_add, map_mul, map_ofNat]
          have h1 : PadicInt.toZModPow 2 (185 * 139 * L₁' * L₄) =
              185 * 139 * (18 * zm - 185 * xm - 139) * (zm + wm) := by
            simp [L₁', L₄, tangentFirstDual, tangentDiag, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]
          rw [h1] at hm; rw [h0]; exact h101.elim id (fun ha ↦ absurd hm ha)
        have hB'nz : ((L₁ * L₄ : ℤ_[37]) : ℚ_[37]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (L₁ * L₄ : ℤ_[37]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((185 * 139 * L₁' * L₄ : ℤ_[37]) : ℚ_[37]) * ((L₁ * L₄ : ℤ_[37]) : ℚ_[37]) =
            ((185 * 139 * (X - 1) * L₄ : ℤ_[37]) : ℚ_[37]) ^ 2 := by
          have hZ_prod : (185 * 139 * L₁' * L₄) * (L₁ * L₄) = (185 * 139 * (X - 1) * L₄) ^ 2 := by
            calc (185 * 139 * L₁' * L₄) * (L₁ * L₄) = 185 * 139 * (L₁ * L₁') * L₄ ^ 2 := by ring
              _ = 185 * 139 * (185 * 139 * (X - 1) ^ 2) * L₄ ^ 2 := by rw [hprod1]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[37] → ℚ_[37]) hZ_prod
        have hB_eq : ((185 * 139 * L₁' * L₄ : ℤ_[37]) : ℚ_[37]) = (d₁ : ℚ_[37]) * u ^ 2 := by
          dsimp [L₁', L₄, tangentFirstDual, tangentDiag] at h ⊢
          push_cast at h ⊢
          simp only [h185c, h139c]
          convert h using 1
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₁_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₁', L₄, tangentFirstDual, tangentDiag] at h ⊢
        push_cast at h ⊢
        simp only [h185c, h139c]
        convert h using 1
    · by_cases hm : PadicInt.toZModPow 2 (2 * 139 * L₁ * L₄') = 0
      · have hm' : PadicInt.toZModPow 2 (2 * 185 * 139 ^ 2 * L₁' * L₄') ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (2 * 139 * L₁ * L₄') =
              2 * 139 * (18 * zm + 185 * xm + 139) * (zm - wm) := by
            simp [L₁, L₄', tangentFirst, tangentDiagDual, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]
          have h1 : PadicInt.toZModPow 2 (2 * 185 * 139 ^ 2 * L₁' * L₄') =
              2 * 185 * 139 ^ 2 * (18 * zm - 185 * xm - 139) * (zm - wm) := by
            simp [L₁', L₄', tangentFirstDual, tangentDiagDual, xm, zm, wm, map_sub, map_mul, map_pow, map_ofNat]
          rw [h0] at hm; rw [h1]; exact h123.elim (fun ha ↦ absurd hm ha) id
        have hB'nz : ((2 * 185 * 139 ^ 2 * L₁' * L₄' : ℤ_[37]) : ℚ_[37]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (2 * 185 * 139 ^ 2 * L₁' * L₄' : ℤ_[37]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((2 * 139 * L₁ * L₄' : ℤ_[37]) : ℚ_[37]) * ((2 * 185 * 139 ^ 2 * L₁' * L₄' : ℤ_[37]) : ℚ_[37]) =
            ((2 * 185 * 139 ^ 2 * (X - 1) * L₄' : ℤ_[37]) : ℚ_[37]) ^ 2 := by
          have hZ_prod : (2 * 139 * L₁ * L₄') * (2 * 185 * 139 ^ 2 * L₁' * L₄') =
              (2 * 185 * 139 ^ 2 * (X - 1) * L₄') ^ 2 := by
            calc (2 * 139 * L₁ * L₄') * (2 * 185 * 139 ^ 2 * L₁' * L₄')
                = 4 * 185 * 139 ^ 3 * (L₁ * L₁') * L₄' ^ 2 := by ring
              _ = 4 * 185 * 139 ^ 3 * (185 * 139 * (X - 1) ^ 2) * L₄' ^ 2 := by rw [hprod1]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[37] → ℚ_[37]) hZ_prod
        have hB_eq : ((2 * 139 * L₁ * L₄' : ℤ_[37]) : ℚ_[37]) = (d₁ : ℚ_[37]) * u ^ 2 := by
          dsimp [L₁, L₄', tangentFirst, tangentDiagDual] at h ⊢
          push_cast at h ⊢
          simp only [h2c, h139c]
          convert h using 1
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₁_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₁, L₄', tangentFirst, tangentDiagDual] at h ⊢
        push_cast at h ⊢
        simp only [h2c, h139c]
        convert h using 1
    · by_cases hm : PadicInt.toZModPow 2 (2 * 185 * 139 ^ 2 * L₁' * L₄') = 0
      · have hm' : PadicInt.toZModPow 2 (2 * 139 * L₁ * L₄') ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (2 * 139 * L₁ * L₄') =
              2 * 139 * (18 * zm + 185 * xm + 139) * (zm - wm) := by
            simp [L₁, L₄', tangentFirst, tangentDiagDual, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]
          have h1 : PadicInt.toZModPow 2 (2 * 185 * 139 ^ 2 * L₁' * L₄') =
              2 * 185 * 139 ^ 2 * (18 * zm - 185 * xm - 139) * (zm - wm) := by
            simp [L₁', L₄', tangentFirstDual, tangentDiagDual, xm, zm, wm, map_sub, map_mul, map_pow, map_ofNat]
          rw [h1] at hm; rw [h0]; exact h123.elim id (fun ha ↦ absurd hm ha)
        have hB'nz : ((2 * 139 * L₁ * L₄' : ℤ_[37]) : ℚ_[37]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (2 * 139 * L₁ * L₄' : ℤ_[37]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((2 * 185 * 139 ^ 2 * L₁' * L₄' : ℤ_[37]) : ℚ_[37]) * ((2 * 139 * L₁ * L₄' : ℤ_[37]) : ℚ_[37]) =
            ((2 * 185 * 139 ^ 2 * (X - 1) * L₄' : ℤ_[37]) : ℚ_[37]) ^ 2 := by
          have hZ_prod : (2 * 185 * 139 ^ 2 * L₁' * L₄') * (2 * 139 * L₁ * L₄') =
              (2 * 185 * 139 ^ 2 * (X - 1) * L₄') ^ 2 := by
            calc (2 * 185 * 139 ^ 2 * L₁' * L₄') * (2 * 139 * L₁ * L₄')
                = 4 * 185 * 139 ^ 3 * (L₁ * L₁') * L₄' ^ 2 := by ring
              _ = 4 * 185 * 139 ^ 3 * (185 * 139 * (X - 1) ^ 2) * L₄' ^ 2 := by rw [hprod1]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[37] → ℚ_[37]) hZ_prod
        have hB_eq : ((2 * 185 * 139 ^ 2 * L₁' * L₄' : ℤ_[37]) : ℚ_[37]) = (d₁ : ℚ_[37]) * u ^ 2 := by
          dsimp [L₁', L₄', tangentFirstDual, tangentDiagDual] at h ⊢
          push_cast at h ⊢
          simp only [h2c, h185c, h139c]
          convert h using 1
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₁_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₁', L₄', tangentFirstDual, tangentDiagDual] at h ⊢
        push_cast at h ⊢
        simp only [h2c, h185c, h139c]
        convert h using 1
  have hB3_good : ∃ B₃ : ℤ_[37], ∃ v₃ : ℚ_[37], v₃ ≠ 0 ∧
      (B₃ : ℚ_[37]) = (d₃ : ℚ_[37]) * v₃ ^ 2 ∧
      PadicInt.toZModPow 2 B₃ ≠ 0 ∧
      PadicInt.toZModPow 2 B₃ ∈
        [PadicInt.toZModPow 2 (L₃ * L₄), PadicInt.toZModPow 2 (L₃' * L₄),
         PadicInt.toZModPow 2 (2 * 139 * L₃ * L₄'), PadicInt.toZModPow 2 (2 * 139 * L₃' * L₄')] := by
    rcases hL3₁ with ⟨u, hu_nz, h | h | h | h⟩
    · by_cases hm : PadicInt.toZModPow 2 (L₃ * L₄) = 0
      · have hm' : PadicInt.toZModPow 2 (L₃' * L₄) ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (L₃ * L₄) =
              (2 * 185 * xm - 3 * zm - 19 * wm) * (zm + wm) := by
            simp [L₃, L₄, tangentGaussian, tangentDiag, xm, zm, wm, map_add, map_mul, map_ofNat]; ring
          have h1 : PadicInt.toZModPow 2 (L₃' * L₄) =
              (2 * 185 * xm + 3 * zm + 19 * wm) * (zm + wm) := by
            simp [L₃', L₄, tangentGaussianDual, tangentDiag, xm, zm, wm, map_add, map_mul, map_ofNat]
          rw [h0] at hm; rw [h1]; exact h301.elim (fun ha ↦ absurd hm ha) id
        have hB'nz : ((L₃' * L₄ : ℤ_[37]) : ℚ_[37]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (L₃' * L₄ : ℤ_[37]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((L₃ * L₄ : ℤ_[37]) : ℚ_[37]) * ((L₃' * L₄ : ℤ_[37]) : ℚ_[37]) =
            ((((-19 : ℤ_[37]) * Z + 3 * W) * L₄ : ℤ_[37]) : ℚ_[37]) ^ 2 := by
          have hZ_prod : (L₃ * L₄) * (L₃' * L₄) = (((-19 : ℤ_[37]) * Z + 3 * W) * L₄) ^ 2 := by
            calc (L₃ * L₄) * (L₃' * L₄) = (L₃ * L₃') * L₄ ^ 2 := by ring
              _ = ((-19 : ℤ_[37]) * Z + 3 * W) ^ 2 * L₄ ^ 2 := by rw [hprod3]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[37] → ℚ_[37]) hZ_prod
        have hB_eq : ((L₃ * L₄ : ℤ_[37]) : ℚ_[37]) = (d₃ : ℚ_[37]) * u ^ 2 := by
          dsimp [L₃, L₄, tangentGaussian, tangentDiag] at h ⊢
          push_cast at h ⊢
          simp only [h2c]
          convert h using 1
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₃_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₃, L₄, tangentGaussian, tangentDiag] at h ⊢
        push_cast at h ⊢
        simp only [h2c]
        convert h using 1
    · by_cases hm : PadicInt.toZModPow 2 (L₃' * L₄) = 0
      · have hm' : PadicInt.toZModPow 2 (L₃ * L₄) ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (L₃ * L₄) =
              (2 * 185 * xm - 3 * zm - 19 * wm) * (zm + wm) := by
            simp [L₃, L₄, tangentGaussian, tangentDiag, xm, zm, wm, map_add, map_mul, map_ofNat]; ring
          have h1 : PadicInt.toZModPow 2 (L₃' * L₄) =
              (2 * 185 * xm + 3 * zm + 19 * wm) * (zm + wm) := by
            simp [L₃', L₄, tangentGaussianDual, tangentDiag, xm, zm, wm, map_add, map_mul, map_ofNat]
          rw [h1] at hm; rw [h0]; exact h301.elim id (fun ha ↦ absurd hm ha)
        have hB'nz : ((L₃ * L₄ : ℤ_[37]) : ℚ_[37]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (L₃ * L₄ : ℤ_[37]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((L₃' * L₄ : ℤ_[37]) : ℚ_[37]) * ((L₃ * L₄ : ℤ_[37]) : ℚ_[37]) =
            ((((-19 : ℤ_[37]) * Z + 3 * W) * L₄ : ℤ_[37]) : ℚ_[37]) ^ 2 := by
          have hZ_prod : (L₃' * L₄) * (L₃ * L₄) = (((-19 : ℤ_[37]) * Z + 3 * W) * L₄) ^ 2 := by
            calc (L₃' * L₄) * (L₃ * L₄) = (L₃ * L₃') * L₄ ^ 2 := by ring
              _ = ((-19 : ℤ_[37]) * Z + 3 * W) ^ 2 * L₄ ^ 2 := by rw [hprod3]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[37] → ℚ_[37]) hZ_prod
        have hB_eq : ((L₃' * L₄ : ℤ_[37]) : ℚ_[37]) = (d₃ : ℚ_[37]) * u ^ 2 := by
          dsimp [L₃', L₄, tangentGaussianDual, tangentDiag] at h ⊢
          push_cast at h ⊢
          simp only [h2c]
          convert h using 1
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₃_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₃', L₄, tangentGaussianDual, tangentDiag] at h ⊢
        push_cast at h ⊢
        simp only [h2c]
        convert h using 1
    · by_cases hm : PadicInt.toZModPow 2 (2 * 139 * L₃ * L₄') = 0
      · have hm' : PadicInt.toZModPow 2 (2 * 139 * L₃' * L₄') ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (2 * 139 * L₃ * L₄') =
              2 * 139 * (2 * 185 * xm - 3 * zm - 19 * wm) * (zm - wm) := by
            simp [L₃, L₄', tangentGaussian, tangentDiagDual, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]; ring
          have h1 : PadicInt.toZModPow 2 (2 * 139 * L₃' * L₄') =
              2 * 139 * (2 * 185 * xm + 3 * zm + 19 * wm) * (zm - wm) := by
            simp [L₃', L₄', tangentGaussianDual, tangentDiagDual, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]
          rw [h0] at hm; rw [h1]; exact h323.elim (fun ha ↦ absurd hm ha) id
        have hB'nz : ((2 * 139 * L₃' * L₄' : ℤ_[37]) : ℚ_[37]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (2 * 139 * L₃' * L₄' : ℤ_[37]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((2 * 139 * L₃ * L₄' : ℤ_[37]) : ℚ_[37]) * ((2 * 139 * L₃' * L₄' : ℤ_[37]) : ℚ_[37]) =
            ((2 * 139 * ((-19 : ℤ_[37]) * Z + 3 * W) * L₄' : ℤ_[37]) : ℚ_[37]) ^ 2 := by
          have hZ_prod : (2 * 139 * L₃ * L₄') * (2 * 139 * L₃' * L₄') =
              (2 * 139 * ((-19 : ℤ_[37]) * Z + 3 * W) * L₄') ^ 2 := by
            calc (2 * 139 * L₃ * L₄') * (2 * 139 * L₃' * L₄')
                = (2 * 139) ^ 2 * (L₃ * L₃') * L₄' ^ 2 := by ring
              _ = (2 * 139) ^ 2 * ((-19 : ℤ_[37]) * Z + 3 * W) ^ 2 * L₄' ^ 2 := by rw [hprod3]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[37] → ℚ_[37]) hZ_prod
        have hB_eq : ((2 * 139 * L₃ * L₄' : ℤ_[37]) : ℚ_[37]) = (d₃ : ℚ_[37]) * u ^ 2 := by
          dsimp [L₃, L₄', tangentGaussian, tangentDiagDual] at h ⊢
          push_cast at h ⊢
          simp only [h2c, h139c]
          convert h using 1
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₃_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₃, L₄', tangentGaussian, tangentDiagDual] at h ⊢
        push_cast at h ⊢
        simp only [h2c, h139c]
        convert h using 1
    · by_cases hm : PadicInt.toZModPow 2 (2 * 139 * L₃' * L₄') = 0
      · have hm' : PadicInt.toZModPow 2 (2 * 139 * L₃ * L₄') ≠ 0 := by
          have h0 : PadicInt.toZModPow 2 (2 * 139 * L₃ * L₄') =
              2 * 139 * (2 * 185 * xm - 3 * zm - 19 * wm) * (zm - wm) := by
            simp [L₃, L₄', tangentGaussian, tangentDiagDual, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]; ring
          have h1 : PadicInt.toZModPow 2 (2 * 139 * L₃' * L₄') =
              2 * 139 * (2 * 185 * xm + 3 * zm + 19 * wm) * (zm - wm) := by
            simp [L₃', L₄', tangentGaussianDual, tangentDiagDual, xm, zm, wm, map_add, map_sub, map_mul, map_ofNat]
          rw [h1] at hm; rw [h0]; exact h323.elim id (fun ha ↦ absurd hm ha)
        have hB'nz : ((2 * 139 * L₃ * L₄' : ℤ_[37]) : ℚ_[37]) ≠ 0 := by
          intro h0; exact hm' (by
            have : (2 * 139 * L₃ * L₄' : ℤ_[37]) = 0 := by apply PadicInt.ext; simpa using h0
            simp [this])
        have hprod : ((2 * 139 * L₃' * L₄' : ℤ_[37]) : ℚ_[37]) * ((2 * 139 * L₃ * L₄' : ℤ_[37]) : ℚ_[37]) =
            ((2 * 139 * ((-19 : ℤ_[37]) * Z + 3 * W) * L₄' : ℤ_[37]) : ℚ_[37]) ^ 2 := by
          have hZ_prod : (2 * 139 * L₃' * L₄') * (2 * 139 * L₃ * L₄') =
              (2 * 139 * ((-19 : ℤ_[37]) * Z + 3 * W) * L₄') ^ 2 := by
            calc (2 * 139 * L₃' * L₄') * (2 * 139 * L₃ * L₄')
                = (2 * 139) ^ 2 * (L₃ * L₃') * L₄' ^ 2 := by ring
              _ = (2 * 139) ^ 2 * ((-19 : ℤ_[37]) * Z + 3 * W) ^ 2 * L₄' ^ 2 := by rw [hprod3]
              _ = _ := by ring
          simpa using congrArg ((↑) : ℤ_[37] → ℚ_[37]) hZ_prod
        have hB_eq : ((2 * 139 * L₃' * L₄' : ℤ_[37]) : ℚ_[37]) = (d₃ : ℚ_[37]) * u ^ 2 := by
          dsimp [L₃', L₄', tangentGaussianDual, tangentDiagDual] at h ⊢
          push_cast at h ⊢
          simp only [h2c, h139c]
          convert h using 1
        obtain ⟨v, hv_nz, hv_eq⟩ := partner_branch_eq hB'nz (Int.cast_ne_zero.mpr hd₃_nz) hu_nz hprod hB_eq
        exact ⟨_, v, hv_nz, hv_eq, hm', by simp⟩
      · refine ⟨_, u, hu_nz, ?_, hm, by simp⟩
        dsimp [L₃', L₄', tangentGaussianDual, tangentDiagDual] at h ⊢
        push_cast at h ⊢
        simp only [h2c, h139c]
        convert h using 1
  rcases hB1_good with ⟨B₁, v₁, hv₁_nz, hB₁_eq, hB₁_mod, hB₁_mem⟩
  rcases hB3_good with ⟨B₃, v₃, hv₃_nz, hB₃_eq, hB₃_mod, hB₃_mem⟩
  obtain ⟨ha₃₇, w₁, hw₁_nz, hu₁⟩ :=
    padic_branch_unitPartModP hs₁_nz hs₁_ndvd hd₁_fac hv₁_nz hB₁_eq hB₁_mod
  obtain ⟨hb₃₇, w₃, hw₃_nz, hu₃⟩ :=
    padic_branch_unitPartModP hs₃_nz hs₃_ndvd hd₃_fac hv₃_nz hB₃_eq hB₃_mod
  have hB₁_mem' : PadicInt.toZModPow 2 B₁ ∈
      [(18 * zm + 185 * xm + 139) * (zm + wm),
       185 * 139 * (18 * zm - 185 * xm - 139) * (zm + wm),
       2 * 139 * (18 * zm + 185 * xm + 139) * (zm - wm),
       2 * 185 * 139 ^ 2 * (18 * zm - 185 * xm - 139) * (zm - wm)] := by
    convert hB₁_mem using 2 <;>
      simp [L₁, L₁', L₄, L₄', tangentFirst, tangentFirstDual, tangentDiag, tangentDiagDual,
        xm, zm, wm, map_add, map_sub, map_mul, map_pow, map_ofNat] <;> ring
  have hB₃_mem' : PadicInt.toZModPow 2 B₃ ∈
      [(2 * 185 * xm - 3 * zm - 19 * wm) * (zm + wm),
       (2 * 185 * xm + 3 * zm + 19 * wm) * (zm + wm),
       2 * 139 * (2 * 185 * xm - 3 * zm - 19 * wm) * (zm - wm),
       2 * 139 * (2 * 185 * xm + 3 * zm + 19 * wm) * (zm - wm)] := by
    convert hB₃_mem using 2 <;>
      simp [L₃, L₃', L₄, L₄', tangentGaussian, tangentGaussianDual, tangentDiag, tangentDiagDual,
        xm, zm, wm, map_add, map_sub, map_mul, map_ofNat] <;> ring
  have hsq_s3 : (∃ r : ZMod 37, (s₃ : ZMod 37) = r ^ 2) ↔
      (∃ r : ZMod 37, (if decide ((PadicInt.toZModPow 2 B₃).val % 37 = 0) then (1 : ZMod 37) else 2) = r ^ 2) := by
    have hmem := (List.all_eq_true.mp hsq3_all) (PadicInt.toZModPow 2 B₃) hB₃_mem'
    simp only [Bool.or_eq_true, beq_iff_eq, hB₃_mod, false_or] at hmem
    have hsq_u3 : (∃ r : ZMod 37, unitPartModP 37 (PadicInt.toZModPow 2 B₃) = r ^ 2) ↔
        (∃ r : ZMod 37, (if decide ((PadicInt.toZModPow 2 B₃).val % 37 = 0) then (1 : ZMod 37) else 2) = r ^ 2) := by
      rw [← isSqModThirtySeven_iff, hmem]
      have h1sq : ∃ r : ZMod 37, (1 : ZMod 37) = r ^ 2 := ⟨1, by ring⟩
      have h2nsq : ¬ ∃ r : ZMod 37, (2 : ZMod 37) = r ^ 2 := zmodThirtySeven_two_not_sq
      cases decide ((PadicInt.toZModPow 2 B₃).val % 37 = 0) <;> simp [h1sq, h2nsq]
    have hmul : (∃ r : ZMod 37, unitPartModP 37 (PadicInt.toZModPow 2 B₃) = r ^ 2) ↔
        (∃ r : ZMod 37, (s₃ : ZMod 37) = r ^ 2) := by
      have h1 : (1 : ZMod 37) ≠ 0 := one_ne_zero
      exact zmodThirtySeven_sq_iff_of_mul_sq _ _ 1 w₃ h1 hw₃_nz (by simpa using hu₃)
    exact hmul.symm.trans hsq_u3
  have hsq_s1 : (∃ r : ZMod 37, (s₁ : ZMod 37) = r ^ 2) ↔
      (∃ r : ZMod 37, (if (decide ((PadicInt.toZModPow 2 B₁).val % 37 = 0) ↔
          decide ((PadicInt.toZModPow 2 B₃).val % 37 = 0)) then (1 : ZMod 37) else 2) = r ^ 2) := by
    have hmem1 := (List.all_eq_true.mp hsq1_all) (PadicInt.toZModPow 2 B₁) hB₁_mem'
    simp only [Bool.or_eq_true, beq_iff_eq, hB₁_mod, false_or] at hmem1
    have hmem := (List.all_eq_true.mp hmem1) (PadicInt.toZModPow 2 B₃) hB₃_mem'
    simp only [Bool.or_eq_true, beq_iff_eq, hB₃_mod, false_or] at hmem
    have hsq_u1 : (∃ r : ZMod 37, unitPartModP 37 (PadicInt.toZModPow 2 B₁) = r ^ 2) ↔
        (∃ r : ZMod 37, (if (decide ((PadicInt.toZModPow 2 B₁).val % 37 = 0) ↔
            decide ((PadicInt.toZModPow 2 B₃).val % 37 = 0)) then (1 : ZMod 37) else 2) = r ^ 2) := by
      rw [← isSqModThirtySeven_iff, hmem]
      have h1sq : ∃ r : ZMod 37, (1 : ZMod 37) = r ^ 2 := ⟨1, by ring⟩
      have h2nsq : ¬ ∃ r : ZMod 37, (2 : ZMod 37) = r ^ 2 := zmodThirtySeven_two_not_sq
      cases decide ((PadicInt.toZModPow 2 B₁).val % 37 = 0) <;>
        cases decide ((PadicInt.toZModPow 2 B₃).val % 37 = 0) <;> simp [h1sq, h2nsq]
    have hmul : (∃ r : ZMod 37, unitPartModP 37 (PadicInt.toZModPow 2 B₁) = r ^ 2) ↔
        (∃ r : ZMod 37, (s₁ : ZMod 37) = r ^ 2) := by
      have h1 : (1 : ZMod 37) ≠ 0 := one_ne_zero
      exact zmodThirtySeven_sq_iff_of_mul_sq _ _ 1 w₁ h1 hw₁_nz (by simpa using hu₁)
    exact hmul.symm.trans hsq_u1
  have hb₅_eq : b₅ = b₃₇ := by
    rw [hb₃₇]
    exact (zmodThirtySeven_sThree_parity sgn₃ b₅ b₁₃₉ (decide ((PadicInt.toZModPow 2 B₃).val % 37 = 0))
      (by simpa [s₃] using hsq_s3)).symm
  have hxor_eq : xor (xor a₂ a₅) (xor a₃₇ b₃₇) = false := by
    rw [ha₃₇, hb₃₇]
    exact zmodThirtySeven_sOne_parity sgn₁ a₂ a₅ a₁₃₉
      (decide ((PadicInt.toZModPow 2 B₁).val % 37 = 0))
      (decide ((PadicInt.toZModPow 2 B₃).val % 37 = 0))
      (by simpa [s₁] using hsq_s1)
  exact ⟨hb₅_eq, hxor_eq⟩

/-- **Adelic Tangent-Plane Lift Obstruction on `C_{185, 185}` for `E_{185 * 139}`**:
there exist no squarefree bad-supported parameters `(d₁, d₃)` (supported on `{±1, 2, 5, 37, 139}`)
such that the tangent-plane `4`-covering predicates `FirstTangentLiftAt` at `(1, 1, 18)` and
`GaussianTangentLiftAt` at `(-11, 8)` are simultaneously soluble over `ℝ`, `ℚ_[2]`, `ℚ_[5]`, and
`ℚ_[37]`, even though the underlying diagonal two-covering `(185, 185)` is everywhere locally
soluble (`AdelicTwoCoveringSoluble 25715 185 185`). -/
theorem no_adelicFourCoveringLift_corankPair_obstructed
    [Fact (Nat.Prime 2)] [Fact (Nat.Prime 5)] [Fact (Nat.Prime 37)]
    {sgn₁ sgn₃ a₂ a₅ a₃₇ a₁₃₉ b₂ b₅ b₃₇ b₁₃₉ : Bool}
    (d₁ d₃ : ℤ)
    (hd₁_eq : d₁ = (if sgn₁ then (1 : ℤ) else -1) *
      boolFactor a₂ 2 * boolFactor a₅ 5 * boolFactor a₃₇ 37 * boolFactor a₁₃₉ 139)
    (hd₃_eq : d₃ = (if sgn₃ then (1 : ℤ) else -1) *
      boolFactor b₂ 2 * boolFactor b₅ 5 * boolFactor b₃₇ 37 * boolFactor b₁₃₉ 139)
    (hR : ∃ x y z w : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧
      (185 : ℝ) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
      (185 : ℝ) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
      FirstTangentLiftAt ℝ 185 139 1 1 18 d₁ x y z w ∧
      GaussianTangentLiftAt ℝ 185 139 (-11) 8 d₃ x y z w)
    (hQ₂ : ∃ x y z w : ℚ_[2], (x ≠ 0 ∨ y ≠ 0) ∧
      (185 : ℚ_[2]) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
      (185 : ℚ_[2]) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
      FirstTangentLiftAt ℚ_[2] 185 139 1 1 18 d₁ x y z w ∧
      GaussianTangentLiftAt ℚ_[2] 185 139 (-11) 8 d₃ x y z w)
    (hQ₅ : ∃ x y z w : ℚ_[5], (x ≠ 0 ∨ y ≠ 0) ∧
      (185 : ℚ_[5]) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
      (185 : ℚ_[5]) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
      FirstTangentLiftAt ℚ_[5] 185 139 1 1 18 d₁ x y z w ∧
      GaussianTangentLiftAt ℚ_[5] 185 139 (-11) 8 d₃ x y z w)
    (hQ₃₇ : ∃ x y z w : ℚ_[37], (x ≠ 0 ∨ y ≠ 0) ∧
      (185 : ℚ_[37]) * x ^ 2 + 139 * y ^ 2 = z ^ 2 ∧
      (185 : ℚ_[37]) * x ^ 2 - 139 * y ^ 2 = w ^ 2 ∧
      FirstTangentLiftAt ℚ_[37] 185 139 1 1 18 d₁ x y z w ∧
      GaussianTangentLiftAt ℚ_[37] 185 139 (-11) 8 d₃ x y z w) :
    False := by
  have hd₁_nz : d₁ ≠ 0 := by
    rw [hd₁_eq]
    cases sgn₁ <;> cases a₂ <;> cases a₅ <;> cases a₃₇ <;> cases a₁₃₉ <;> norm_num [boolFactor]
  have hd₁_pos : 0 < d₁ := by
    rcases hR with ⟨x, y, z, w, hxy, hZ, hW, hL1, _⟩
    obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := tangentFirst_real_branches_pos (P := 185) (q := 139)
      (x₁ := 1) (y₁ := 1) (z₁ := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hxy hZ hW
    rcases hL1 with ⟨u, hu_nz, h | h | h | h⟩
    · have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu_nz
      have hne : (d₁ : ℝ) * u ^ 2 ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hd₁_nz) (ne_of_gt hu2)
      have : (0 : ℝ) < (d₁ : ℝ) * u ^ 2 := by rw [← h]; exact hb₁ (by rw [h]; exact hne)
      exact_mod_cast (pos_of_mul_pos_left this (le_of_lt hu2))
    · have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu_nz
      have hne : (d₁ : ℝ) * u ^ 2 ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hd₁_nz) (ne_of_gt hu2)
      have : (0 : ℝ) < (d₁ : ℝ) * u ^ 2 := by rw [← h]; exact hb₂ (by rw [h]; exact hne)
      exact_mod_cast (pos_of_mul_pos_left this (le_of_lt hu2))
    · have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu_nz
      have hne : (d₁ : ℝ) * u ^ 2 ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hd₁_nz) (ne_of_gt hu2)
      have : (0 : ℝ) < (d₁ : ℝ) * u ^ 2 := by rw [← h]; exact hb₃ (by rw [h]; exact hne)
      exact_mod_cast (pos_of_mul_pos_left this (le_of_lt hu2))
    · have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu_nz
      have hne : (d₁ : ℝ) * u ^ 2 ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hd₁_nz) (ne_of_gt hu2)
      have : (0 : ℝ) < (d₁ : ℝ) * u ^ 2 := by rw [← h]; exact hb₄ (by rw [h]; exact hne)
      exact_mod_cast (pos_of_mul_pos_left this (le_of_lt hu2))
  have hsgn₁ : sgn₁ = true := by
    by_contra h
    have hf : sgn₁ = false := Bool.eq_false_iff.mpr h
    rw [hd₁_eq, hf] at hd₁_pos
    have hneg : ((-1 : ℤ) * boolFactor a₂ 2 * boolFactor a₅ 5 * boolFactor a₃₇ 37 * boolFactor a₁₃₉ 139) < 0 := by
      cases a₂ <;> cases a₅ <;> cases a₃₇ <;> cases a₁₃₉ <;> norm_num [boolFactor]
    simp only [Bool.false_eq_true, ↓reduceIte] at hd₁_pos
    linarith [hneg]
  have hd₃_nz : d₃ ≠ 0 := by
    rw [hd₃_eq]
    cases sgn₃ <;> cases b₂ <;> cases b₅ <;> cases b₃₇ <;> cases b₁₃₉ <;> norm_num [boolFactor]
  have hb₂_odd : Odd (padicValInt 2 d₃) := by
    rcases hQ₂ with ⟨x, y, z, w, hxy, hZ, hW, hL1, hL3⟩
    rcases exists_primitive_padicInt_of_padic_diagonal hxy hZ hW hL1 hL3 with
      ⟨X, Y, Z, W, hprim, hZ₀, hW₀, _, hL3₀⟩
    exact padicTwo_odd_val_of_gaussianLift hd₃_nz hprim hZ₀ hW₀ hL3₀
  have hb₂ : b₂ = true := by
    by_contra h
    have hf : b₂ = false := Bool.eq_false_iff.mpr h
    rw [hd₃_eq, hf] at hb₂_odd
    have hodd_c : Odd (padicValInt 2 ((if sgn₃ then (1 : ℤ) else -1) *
        boolFactor false 2 * boolFactor b₅ 5 * boolFactor b₃₇ 37 * boolFactor b₁₃₉ 139)) := hb₂_odd
    have heven_c : ¬ Odd (padicValInt 2 ((if sgn₃ then (1 : ℤ) else -1) *
        boolFactor false 2 * boolFactor b₅ 5 * boolFactor b₃₇ 37 * boolFactor b₁₃₉ 139)) := by
      have hndvd : ¬ (2 : ℤ) ∣ (if sgn₃ then (1 : ℤ) else -1) *
          boolFactor false 2 * boolFactor b₅ 5 * boolFactor b₃₇ 37 * boolFactor b₁₃₉ 139 := by
        cases sgn₃ <;> cases b₅ <;> cases b₃₇ <;> cases b₁₃₉ <;> decide
      intro hodd
      have hpos : 1 ≤ padicValInt 2 ((if sgn₃ then (1 : ℤ) else -1) *
          boolFactor false 2 * boolFactor b₅ 5 * boolFactor b₃₇ 37 * boolFactor b₁₃₉ 139) :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0] at hodd; exact Nat.not_odd_zero hodd))
      have hdvd : (2 : ℤ) ^ 1 ∣ _ := (padicValInt_dvd_iff 1 _).mpr (Or.inr hpos)
      exact hndvd (by simpa using hdvd)
    exact heven_c hodd_c
  subst hb₂
  have ⟨hb₅_eq, hxor_true⟩ := padicFive_parity_of_lifts d₁ d₃ hd₁_eq hd₃_eq hQ₅
  have ⟨_, hxor_false⟩ := padicThirtySeven_parity_of_lifts d₁ d₃ hd₁_eq hd₃_eq hQ₃₇
  rw [hb₅_eq] at hxor_true
  rw [hxor_true] at hxor_false
  exact Bool.noConfusion hxor_false

end TruthMines.BsdCorankPairSelmerObstructions
