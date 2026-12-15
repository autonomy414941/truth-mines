module

public import TruthMines.TwinPrimeParityBarrier.BilinearR1R2CollapseAndLiteratureSieveBridge
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Centered Short-Modulus Crossing-Collar Discrepancy, Duality-Free 1-Variable Model Discharge, and Dirichlet Character Twist Reduction

This module advances the pure-`H₁ = 2` (`TwinPrimeConjecture`) campaign along four axes:

1. **Exact GCD Division, Dirichlet Character Orthogonality & GRH-Scale Polynomial Power-Saving
   Discharge of `hbv_liouville` (`apIoc_eq_empty_of_le`, `apIoc_eq_image_mul_gcd`,
   `sum_apIoc_liouville_eq_gcd_coprime`, `sum_apIoc_coprime_liouville_eq_dirichletCharacters`,
   `abs_sum_apIoc_liouville_le_avg_dirichletTwist`,
   `levelThird_liouville_bv_of_dirichletTwist_sqrt`,
   `vaughanTypeIOddSmoothSum_eventually_lt_of_dirichletTwist_sqrt`)**:
   - Exploits the **complete multiplicativity** of `liouvilleSign` (`λ(g * k') = λ(g) * λ(k')`
     with zero coprimality side-condition, unlike Möbius `μ`) to divide out `g = Nat.gcd r d` from
     every arithmetic progression `apIoc A B d r` (`r < d`), reducing arbitrary progressions to
     coprime residue classes `Nat.Coprime (r / g) (d / g)` (`apIoc_eq_image_mul_gcd`,
     `sum_apIoc_liouville_eq_gcd_coprime`).
   - Applies Dirichlet character orthogonality (`DirichletCharacter.sum_char_inv_mul_char_eq` over
     `ℂ`) to expand coprime Liouville progression sums identically into averages over
     `DirichletCharacter ℂ (d / g)` (`sum_apIoc_coprime_liouville_eq_dirichletCharacters`),
     bounding `|∑_{k ∈ apIoc A B d r} λ(k)|` by the `φ(d / g)`-average of character twists with
     **zero `φ(d)` loss** (`abs_sum_apIoc_liouville_le_avg_dirichletTwist`).
   - Proves that under GRH-scale 1-point character-twist square-root bounds
     `‖∑_{1 ≤ k ≤ Y} λ(k) χ(k)‖ ≤ C_χ * Y^{1/2 + ε} * d^ε` (`0 ≤ ε ≤ 1/20`), level-`X^{1/3}`
     Bombieri–Vinogradov (`hbv_liouville`) and `vaughanTypeIOddSmoothSum` hold with an explicit
     **`X^{1/10}` polynomial power saving** (`2 C_χ X^{9/10} ≤ X / (log X)^4`).

2. **Concrete 1-Variable Local Singular-Series Weight `localTwinWeight` & Exact Duality-Free
   Centered Crossing-Collar Decomposition (`oddPhiTwo`, `oddSingularSeries`, `localTwinWeight`,
   `oddSqfreeDivisors`, `oddSingularSeries_eq_sum_oddSqfreeDivisors`,
   `roughOneVarLiouvilleModel`, `roughOneVarOmegaSlice`,
   `roughOneVarLiouvilleModel_eq_signed_omega_slices`, `regimeIOneVarLiouvilleModel`,
   `centeredCrossingCollarPrimeDiscrepancy`,
   `crossingCollarPrimeSum_eq_roughModel_sub_regIModel_add_centeredDiscrepancy`)**:
   - Defines the concrete 1-variable local singular-series weight
     `localTwinWeight C₂ n = 2 * C₂ * (∏_{p ∣ n, p ≥ 3} (p - 1) / (p - 2)) / log(n - 2)` (`n > 3`),
     which makes **zero reference to twin primes or primality of `n - 2`**, and proves its exact
     finite Dirichlet convolution expansion `oddSingularSeries n = ∑_{a ∈ oddSqfreeDivisors n}
     1 / oddPhiTwo a`.
   - Proves the exact, zero-error, duality-free decomposition of `M₁ + ∑_{k=0}^3 R_k`:
     `crossingCollarShiftedPrimeSum z E₀ D N + crossingCollarMOnePrimeSum z E₀ D N =
       roughOneVarLiouvilleModel C₂ z D N - regimeIOneVarLiouvilleModel C₂ z E₀ D N +
       centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ D N`,
     together with `roughOneVarLiouvilleModel_eq_signed_omega_slices` (`N + 2 < z^4`), showing at
     the definition level that the `-0.0888 W` baseline comes from a **pure 1-variable** sum over
     ordinary primes, semiprimes, and triprimes in `(D + 2, N + 2]`, while
     `centeredCrossingCollarPrimeDiscrepancy` is explicitly centered at mean zero across the 1-to-1
     distinct short moduli `N^{0.10} < d * q < N^{0.37} < N^{1/2}`.

3. **Unconditional Discharge of `regimeIOneVarLiouvilleModel` (`O(N / (log N)^4) = o(W)`) Purely
   From the `d = 1` Case of `hbv_liouville` (`sum_Icc_divisors_card_sq_div_sq_le`,
   `inv_oddPhiTwo_le_divisors_card_sq_div`,
   `eventually_abs_regimeIOneVarLiouvilleModel_lt_twinSieveScale`)**:
   - Proves the uniform quadratic Ramanujan divisor bound
     `∑_{n=1}^X τ(n)^2 / n^2 ≤ 6400` for all `X : ℕ` (zero logarithmic loss) and
     `1 / oddPhiTwo a ≤ τ(a)^2 / a` on odd squarefree `a ≥ 1`.
   - Applies factor-`1` monotone Abel summation (`abs_sum_subset_Ioc_antitone_mul_le`) and the
     `d = 1` specialization of `hbv_liouville` (`M_BV X 1 ≤ C_BV X / (log X)^4`, the unconditional
     1-point Prime Number Theorem for `liouvilleSign`) to discharge
     `|regimeIOneVarLiouvilleModel C₂ z E₀ z N| < ε₀ * twinSieveScale C₂ N` with **zero extra
     hypotheses**.

4. **Upgraded Centered-Discrepancy Master Reduction & Character-Twist Master Corollary
   (`twinPrimeConjecture_of_centeredCollarDiscrepancy_and_twoPointMeanSquare`,
   `twinPrimeConjecture_of_dirichletTwist_centeredCollarDiscrepancy_and_twoPointMeanSquare`)**:
   Extracts the `-85/1000 W` 1-variable rough PNT+Mertens baseline explicitly and rewrites the open
   Regime-II hypothesis in centered short-modulus discrepancy form
   `centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ z N + E_disc N + 2 * E_switch_main N ≤
     (86 / 1000) * W` (a one-way sufficient condition for the un-centered `(1 / 1000) * W + o(W)`
   bound once the `-85 / 1000 * W` 1-variable upper bound and `o(W)` Regime-I model are combined;
   conversely, transferring an un-centered `κ_u * W` bound back to `Δ_collar` requires a lower bound
   `-c_lo * W ≤ roughOneVarLiouvilleModel` and yields `(κ_u + c_lo + ε_I) * W`).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators Classical

/-! ### Part 1: Exact GCD Division, Dirichlet Character Orthogonality & GRH-Scale Polynomial Power-Saving Discharge of `hbv_liouville` -/

/-- When `d ≤ r` (`1 ≤ d`), the progression `apIoc A B d r` (`k % d = r`) is empty. -/
theorem apIoc_eq_empty_of_le {A B d r : ℕ} (hd : 1 ≤ d) (hr : d ≤ r) :
    apIoc A B d r = ∅ := by
  ext k
  simp only [apIoc, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ hmod
  have hlt : k % d < d := Nat.mod_lt k hd
  omega

/-- **Exact GCD-Factorization Bijection on Arithmetic Progressions**:
For `1 ≤ d` and `r < d`, letting `g := Nat.gcd r d`, multiplication `k' ↦ g * k'` bijects the
coprime progression `apIoc (A / g) (B / g) (d / g) (r / g)` (`Nat.Coprime (r / g) (d / g)`) onto
`apIoc A B d r`. -/
theorem apIoc_eq_image_mul_gcd {A B d r : ℕ} (hd : 1 ≤ d) (hr : r < d) :
    let g := Nat.gcd r d
    1 ≤ g ∧ r / g < d / g ∧ Nat.Coprime (r / g) (d / g) ∧
      apIoc A B d r = (apIoc (A / g) (B / g) (d / g) (r / g)).image (fun k' => g * k') := by
  dsimp only
  set g := Nat.gcd r d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right r hd
  have hg_r : g * (r / g) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r d)
  have hg_d : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right r d)
  have hr_lt_d : r / g < d / g := by
    by_contra hge
    have hge' : d / g ≤ r / g := Nat.le_of_not_lt hge
    have := Nat.mul_le_mul_left g hge'
    omega
  have hcop : Nat.Coprime (r / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  refine ⟨hg_pos, hr_lt_d, hcop, ?_⟩
  ext k
  simp only [apIoc, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hAk, hkB⟩, hmod⟩
    let k' := (d / g) * (k / d) + r / g
    have hgk' : g * k' = k := by
      calc g * ((d / g) * (k / d) + r / g)
          = (g * (d / g)) * (k / d) + g * (r / g) := by ring
        _ = d * (k / d) + k % d := by rw [hg_d, hg_r, hmod]
        _ = k := Nat.div_add_mod k d
    refine ⟨k', ⟨⟨?_, ?_⟩, ?_⟩, hgk'⟩
    · rw [Nat.div_lt_iff_lt_mul hg_pos, mul_comm, hgk']
      exact hAk
    · rw [Nat.le_div_iff_mul_le hg_pos, mul_comm, hgk']
      exact hkB
    · dsimp [k']
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt_d]
  · rintro ⟨k', ⟨⟨hAk', hk'B⟩, hmod'⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := (Nat.div_lt_iff_lt_mul hg_pos).mp hAk'
      rwa [mul_comm] at this
    · have := (Nat.le_div_iff_mul_le hg_pos).mp hk'B
      rwa [mul_comm] at this
    · have hk'_eq : k' = (d / g) * (k' / (d / g)) + r / g := by
        have h1 := (Nat.div_add_mod k' (d / g)).symm
        rwa [hmod'] at h1
      have hgk_eq : g * k' = r + d * (k' / (d / g)) := by
        calc g * k'
            = g * ((d / g) * (k' / (d / g)) + r / g) := by rw [← hk'_eq]
          _ = (g * (r / g)) + (g * (d / g)) * (k' / (d / g)) := by ring
          _ = r + d * (k' / (d / g)) := by rw [hg_r, hg_d]
      rw [hgk_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

/-- **Exact Complete-Multiplicativity GCD Reduction for `liouvilleSign` Progression Sums**:
Every progression sum of `liouvilleSign` (`r < d`) reduces with **zero coprimality side-condition**
to `λ(gcd(r, d))` times a coprime progression sum of modulus `d / gcd(r, d)`. -/
theorem sum_apIoc_liouville_eq_gcd_coprime {A B d r : ℕ} (hd : 1 ≤ d) (hr : r < d) :
    (∑ k ∈ apIoc A B d r, liouvilleSign k) =
      liouvilleSign (Nat.gcd r d) *
        ∑ k' ∈ apIoc (A / Nat.gcd r d) (B / Nat.gcd r d)
            (d / Nat.gcd r d) (r / Nat.gcd r d),
          liouvilleSign k' := by
  rcases apIoc_eq_image_mul_gcd (A := A) (B := B) hd hr with ⟨hg_pos, _, _, himg⟩
  rw [himg, Finset.sum_image]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' hk' => ?_
    have hk'_pos : 0 < k' := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk').1).1
    exact liouvilleSign_mul (Nat.ne_of_gt hg_pos) (Nat.ne_of_gt hk'_pos)
  · intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left hg_pos hxy

/-- **Exact Dirichlet Character Orthogonality Expansion of Coprime Liouville Progressions**:
For `1 ≤ d`, `r < d`, and `Nat.Coprime r d`, the progression sum of `liouvilleSign` equals the
`1 / φ(d)`-weighted average of 1-point Dirichlet-character-twisted Liouville sums across all
`χ : DirichletCharacter ℂ d`. -/
theorem sum_apIoc_coprime_liouville_eq_dirichletCharacters
    {A B d r : ℕ} (hd : 1 ≤ d) (hr : r < d) (hcop : Nat.Coprime r d) :
    (∑ k ∈ apIoc A B d r, (liouvilleSign k : ℂ)) =
      ((1 : ℂ) / (d.totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ d,
          χ ((r : ZMod d)⁻¹) *
            ∑ k ∈ Finset.Ioc A B, (liouvilleSign k : ℂ) * χ (k : ZMod d) := by
  have : NeZero d := ⟨by omega⟩
  have htot_pos : 0 < d.totient := Nat.totient_pos.mpr hd
  have htot_ne : (d.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htot_pos.ne'
  let ur : (ZMod d)ˣ := ZMod.unitOfCoprime r hcop
  have hur : (ur : ZMod d) = (r : ZMod d) := ZMod.coe_unitOfCoprime r hcop
  have ha_unit : IsUnit (r : ZMod d) := hur ▸ ur.isUnit
  have hpoint : ∀ k : ℕ,
      (if k % d = r then (1 : ℂ) else 0) =
        ((1 : ℂ) / (d.totient : ℂ)) *
          ∑ χ : DirichletCharacter ℂ d, χ ((r : ZMod d)⁻¹) * χ (k : ZMod d) := by
    intro k
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_unit (k : ZMod d)]
    have heq_iff : ((r : ZMod d) = (k : ZMod d)) ↔ k % d = r := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hr, eq_comm]
    by_cases hmod : k % d = r
    · have hzk : (r : ZMod d) = (k : ZMod d) := heq_iff.mpr hmod
      simp [hmod, hzk, htot_ne]
    · have hzk : (r : ZMod d) ≠ (k : ZMod d) := fun h => hmod (heq_iff.mp h)
      simp [hmod, hzk]
  calc
    (∑ k ∈ apIoc A B d r, (liouvilleSign k : ℂ))
        = ∑ k ∈ Finset.Ioc A B, (if k % d = r then (1 : ℂ) else 0) * (liouvilleSign k : ℂ) := by
            unfold apIoc
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> ring
    _ = ∑ k ∈ Finset.Ioc A B,
          (((1 : ℂ) / (d.totient : ℂ)) *
            ∑ χ : DirichletCharacter ℂ d, χ ((r : ZMod d)⁻¹) * χ (k : ZMod d)) *
            (liouvilleSign k : ℂ) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hpoint k]
    _ = ((1 : ℂ) / (d.totient : ℂ)) *
          ∑ k ∈ Finset.Ioc A B,
            ∑ χ : DirichletCharacter ℂ d,
              χ ((r : ZMod d)⁻¹) * ((liouvilleSign k : ℂ) * χ (k : ZMod d)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun χ _ => by ring
    _ = ((1 : ℂ) / (d.totient : ℂ)) *
          ∑ χ : DirichletCharacter ℂ d,
            χ ((r : ZMod d)⁻¹) *
              ∑ k ∈ Finset.Ioc A B, (liouvilleSign k : ℂ) * χ (k : ZMod d) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun χ _ => (Finset.mul_sum _ _ _).symm

/-- **Zero-`φ(d)`-Loss Character-Twist Average Bound on Arbitrary Liouville Progressions**:
For `1 ≤ d` and `r < d` (`g := Nat.gcd r d`), `|∑_{k ∈ apIoc A B d r} λ(k)|` is bounded by the
`1 / φ(d / g)`-average of `‖∑_{k' ∈ Ioc (A/g) (B/g)} λ(k') χ(k')‖` over all
`χ : DirichletCharacter ℂ (d / g)`. -/
theorem abs_sum_apIoc_liouville_le_avg_dirichletTwist
    {A B d r : ℕ} (hd : 1 ≤ d) (hr : r < d) :
    let g := Nat.gcd r d
    |∑ k ∈ apIoc A B d r, (liouvilleSign k : ℝ)| ≤
      ((1 : ℝ) / ((d / g).totient : ℝ)) *
        ∑ χ : DirichletCharacter ℂ (d / g),
          ‖∑ k' ∈ Finset.Ioc (A / g) (B / g),
            (liouvilleSign k' : ℂ) * χ (k' : ZMod (d / g))‖ := by
  dsimp only
  set g := Nat.gcd r d
  rcases apIoc_eq_image_mul_gcd (A := A) (B := B) hd hr with ⟨hg_pos, hr'_lt, hcop', _⟩
  have hd'_pos : 1 ≤ d / g := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right r d)) hg_pos
  have hgcd_eq :
      (∑ k ∈ apIoc A B d r, (liouvilleSign k : ℝ)) =
        (liouvilleSign g : ℝ) *
          ∑ k' ∈ apIoc (A / g) (B / g) (d / g) (r / g), (liouvilleSign k' : ℝ) := by
    exact_mod_cast sum_apIoc_liouville_eq_gcd_coprime (A := A) (B := B) hd hr
  have habs_lg : |(liouvilleSign g : ℝ)| = 1 := by
    unfold liouvilleSign; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [hgcd_eq, abs_mul, habs_lg, one_mul]
  let S_real : ℝ := ∑ k' ∈ apIoc (A / g) (B / g) (d / g) (r / g), (liouvilleSign k' : ℝ)
  have hcast_C : (S_real : ℂ) =
      ∑ k' ∈ apIoc (A / g) (B / g) (d / g) (r / g), (liouvilleSign k' : ℂ) := by
    dsimp [S_real]; push_cast; rfl
  have hnorm_eq : |S_real| = ‖(S_real : ℂ)‖ := (Complex.norm_real S_real).symm
  change |S_real| ≤ _
  rw [hnorm_eq, hcast_C,
    sum_apIoc_coprime_liouville_eq_dirichletCharacters hd'_pos hr'_lt hcop', norm_mul]
  have htot_nn : (0 : ℝ) ≤ ((d / g).totient : ℝ) := Nat.cast_nonneg _
  have hnorm_inv : ‖(1 : ℂ) / ((d / g).totient : ℂ)‖ = (1 : ℝ) / ((d / g).totient : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hnorm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one htot_nn)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
  rw [norm_mul]
  have hχ_le : ‖χ (((r / g : ℕ) : ZMod (d / g))⁻¹)‖ ≤ 1 :=
    DirichletCharacter.norm_le_one χ _
  exact (mul_le_mul_of_nonneg_right hχ_le (norm_nonneg _)).trans (one_mul _).le

/-- **Polynomial Power-Saving Discharge of Level-`X^{1/3}` Bombieri–Vinogradov (`hbv_liouville`)
From GRH-Scale 1-Point Dirichlet Character Twist Square-Root Bounds**:
If `‖∑_{1 ≤ k ≤ Y} λ(k) χ(k)‖ ≤ C_χ * Y^{1/2 + ε} * d^ε` (`0 ≤ ε ≤ 1/20`) holds across all moduli
`d ≥ 1` and `χ : DirichletCharacter ℂ d`, then `M_BV X d := 2 * C_χ * X^{1/2 + ε} * d^ε` bounds
every progression sum `apIoc A K d r` (`K ∈ (A, X]`) and satisfies
`∑_{d^3 ≤ X} M_BV X d ≤ (X : ℝ) / (log X)^4` eventually (achieving a full `X^{1/10}` polynomial
power saving `2 C_χ X^{9/10} ≤ X / (log X)^4`). -/
theorem levelThird_liouville_bv_of_dirichletTwist_sqrt
    {C_χ ε_χ : ℝ} (hCχ : 0 ≤ C_χ) (hε_nn : 0 ≤ ε_χ) (hε_hi : ε_χ ≤ 1 / 20)
    (hchar : ∀ d : ℕ, 1 ≤ d → ∀ χ : DirichletCharacter ℂ d, ∀ Y : ℕ, 1 ≤ Y →
      ‖∑ k ∈ Finset.Icc 1 Y, (liouvilleSign k : ℂ) * χ (k : ZMod d)‖ ≤
        C_χ * (Y : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ) :
    let M_BV : ℕ → ℕ → ℝ :=
      fun X d => 2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ
    (∀ X d : ℕ, 0 ≤ M_BV X d) ∧
    (∀ X A d r : ℕ, 1 ≤ d → ∀ K ∈ Finset.Ioc A X,
      |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d) ∧
    (∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        (1 : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) := by
  dsimp only
  let M_BV : ℕ → ℕ → ℝ :=
    fun X d => 2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ
  have hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d := fun X d => by
    dsimp [M_BV]; positivity
  refine ⟨hM_nn, ?_, ?_⟩
  · intro X A d r hd K hK
    rcases Finset.mem_Ioc.mp hK with ⟨hAK, hKX⟩
    by_cases hr : r < d
    · set g := Nat.gcd r d
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right r hd
      have hd'_pos : 1 ≤ d / g := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right r d)) hg_pos
      have hd'_le : d / g ≤ d := Nat.div_le_self d g
      have hK'_le : K / g ≤ X := (Nat.div_le_self K g).trans hKX
      have hA'_le_K' : A / g ≤ K / g := Nat.div_le_div_right hAK.le
      have hX_ge1 : 1 ≤ X := by omega
      have hpt_χ : ∀ χ : DirichletCharacter ℂ (d / g),
          ‖∑ k' ∈ Finset.Ioc (A / g) (K / g),
            (liouvilleSign k' : ℂ) * χ (k' : ZMod (d / g))‖ ≤ M_BV X d := by
        intro χ
        have hprefix : ∀ Y : ℕ, Y ≤ X →
            ‖∑ k' ∈ Finset.Icc 1 Y, (liouvilleSign k' : ℂ) * χ (k' : ZMod (d / g))‖ ≤
              C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ := by
          intro Y hYX
          rcases Nat.eq_zero_or_pos Y with rfl | hY_pos
          · simp only [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty, norm_zero]
            positivity
          · calc
              ‖∑ k' ∈ Finset.Icc 1 Y, (liouvilleSign k' : ℂ) * χ (k' : ZMod (d / g))‖
                  ≤ C_χ * (Y : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * ((d / g : ℕ) : ℝ) ^ ε_χ :=
                    hchar (d / g) hd'_pos χ Y hY_pos
              _ ≤ C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ := by
                    refine mul_le_mul
                      (mul_le_mul_of_nonneg_left
                        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hYX) (by linarith))
                        hCχ)
                      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hd'_le) hε_nn)
                      (by positivity) (by positivity)
        have hIoc_split :
            (∑ k' ∈ Finset.Ioc (A / g) (K / g),
              (liouvilleSign k' : ℂ) * χ (k' : ZMod (d / g))) =
            (∑ k' ∈ Finset.Icc 1 (K / g),
              (liouvilleSign k' : ℂ) * χ (k' : ZMod (d / g))) -
            (∑ k' ∈ Finset.Icc 1 (A / g),
              (liouvilleSign k' : ℂ) * χ (k' : ZMod (d / g))) := by
          have hunion : Finset.Icc 1 (A / g) ∪ Finset.Ioc (A / g) (K / g) =
              Finset.Icc 1 (K / g) := by
            have hAg_nn : 0 ≤ A / g := Nat.zero_le _
            ext u
            simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
            omega
          have hdisj : Disjoint (Finset.Icc 1 (A / g)) (Finset.Ioc (A / g) (K / g)) := by
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            have h1 := (Finset.mem_Icc.mp hu1).2
            have h2 := (Finset.mem_Ioc.mp hu2).1
            omega
          rw [← hunion, Finset.sum_union hdisj]
          ring
        rw [hIoc_split]
        calc
          ‖(∑ k' ∈ Finset.Icc 1 (K / g), (liouvilleSign k' : ℂ) * χ (k' : ZMod (d / g))) -
              (∑ k' ∈ Finset.Icc 1 (A / g), (liouvilleSign k' : ℂ) * χ (k' : ZMod (d / g)))‖
              ≤ ‖∑ k' ∈ Finset.Icc 1 (K / g), (liouvilleSign k' : ℂ) * χ (k' : ZMod (d / g))‖ +
                  ‖∑ k' ∈ Finset.Icc 1 (A / g), (liouvilleSign k' : ℂ) * χ (k' : ZMod (d / g))‖ :=
                norm_sub_le _ _
          _ ≤ (C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ) +
                (C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ) :=
              add_le_add (hprefix (K / g) hK'_le) (hprefix (A / g) (hA'_le_K'.trans hK'_le))
          _ = M_BV X d := by dsimp [M_BV]; ring
      have : NeZero (d / g) := ⟨by omega⟩
      have hcard_χ : (Finset.univ : Finset (DirichletCharacter ℂ (d / g))).card =
          (d / g).totient := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (d / g)
      have htot_pos : (0 : ℝ) < ((d / g).totient : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr hd'_pos)
      calc
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)|
            ≤ ((1 : ℝ) / ((d / g).totient : ℝ)) *
                ∑ χ : DirichletCharacter ℂ (d / g),
                  ‖∑ k' ∈ Finset.Ioc (A / g) (K / g),
                    (liouvilleSign k' : ℂ) * χ (k' : ZMod (d / g))‖ :=
              abs_sum_apIoc_liouville_le_avg_dirichletTwist hd hr
        _ ≤ ((1 : ℝ) / ((d / g).totient : ℝ)) *
              ∑ _χ : DirichletCharacter ℂ (d / g), M_BV X d :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hpt_χ χ) (by positivity)
        _ = M_BV X d := by
            rw [Finset.sum_const, hcard_χ, nsmul_eq_mul, ← mul_assoc,
              one_div_mul_cancel htot_pos.ne', one_mul]
    · have hr' : d ≤ r := Nat.le_of_not_lt hr
      rw [apIoc_eq_empty_of_le hd hr', Finset.sum_empty, abs_zero]
      exact hM_nn X d
  · -- Sum over `d^3 ≤ X` achieves `2 * C_χ * X^{9/10} ≤ X / (log X)^4`:
    have htend : Filter.Tendsto
        (fun x : ℝ => (Real.log x) ^ (4 : ℕ) / x ^ (1 / 10 : ℝ))
        Filter.atTop (nhds 0) := by
      have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).tendsto_div_nhds_zero
      have h4 := ho.pow 4
      simp only [zero_pow (by norm_num : 4 ≠ 0)] at h4
      refine h4.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 40 : ℝ)) 4, ← Real.rpow_mul hx.le]
      norm_num
    have hev_dom : ∀ᶠ X : ℕ in Filter.atTop,
        (2 * C_χ + 1) * (Real.log (X : ℝ)) ^ 4 ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
      have hlt := (htend.comp tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * C_χ + 1)))
      filter_upwards [Filter.eventually_ge_atTop 2, hlt] with X hX2 hsmall
      dsimp only [Function.comp_apply] at hsmall
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr_pos : (0 : ℝ) < (X : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hX_pos _
      have h1 := (div_lt_iff₀ hr_pos).mp hsmall
      have h2 := mul_le_mul_of_nonneg_left h1.le (by positivity : (0 : ℝ) ≤ 2 * C_χ + 1)
      have hcancel : (2 * C_χ + 1) * ((1 / (2 * C_χ + 1)) * (X : ℝ) ^ (1 / 10 : ℝ)) =
          (X : ℝ) ^ (1 / 10 : ℝ) := by
        field_simp [show (2 * C_χ + 1 : ℝ) ≠ 0 by positivity]
      rwa [hcancel] at h2
    filter_upwards [Filter.eventually_ge_atTop 3, hev_dom] with X hX3 hdom
    have hX1_r : (1 : ℝ) ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    let S_d := (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X)
    have hd_rpow : ∀ d ∈ S_d, (d : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
      intro d hd_mem
      have hd3 : (d : ℝ) ^ (3 : ℕ) ≤ (X : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hd_mem).2
      calc (d : ℝ)
          = ((d : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_natCast (d : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg d)]
              norm_num
        _ ≤ (X : ℝ) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hd3 (by norm_num)
    have hcard_Sd : (S_d.card : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
      have hsub : S_d ⊆ Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
        intro d hd_mem
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).1
        exact Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor (hd_rpow d hd_mem)⟩
      calc (S_d.card : ℝ)
          ≤ ((Finset.Icc 1 ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ (⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by
            simp
        _ ≤ (X : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hsum_le :
        (∑ d ∈ S_d, M_BV X d) ≤ 2 * C_χ * (X : ℝ) ^ (9 / 10 : ℝ) := by
      have hper : ∀ d ∈ S_d,
          M_BV X d ≤ 2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) *
            ((X : ℝ) ^ (1 / 3 : ℝ)) ^ ε_χ := by
        intro d hd_mem
        dsimp [M_BV]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg d) (hd_rpow d hd_mem) hε_nn) (by positivity)
      calc
        (∑ d ∈ S_d, M_BV X d)
            ≤ ∑ _d ∈ S_d, 2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) *
                ((X : ℝ) ^ (1 / 3 : ℝ)) ^ ε_χ := Finset.sum_le_sum hper
        _ = (S_d.card : ℝ) * (2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) *
              ((X : ℝ) ^ (1 / 3 : ℝ)) ^ ε_χ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (X : ℝ) ^ (1 / 3 : ℝ) * (2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) *
              ((X : ℝ) ^ (1 / 3 : ℝ)) ^ ε_χ) :=
            mul_le_mul_of_nonneg_right hcard_Sd (by positivity)
        _ = 2 * C_χ * (X : ℝ) ^ ((5 / 6 : ℝ) + (4 / 3 : ℝ) * ε_χ) := by
            rw [← Real.rpow_mul hX_pos.le]
            have h1 : (X : ℝ) ^ (1 / 3 : ℝ) *
                (2 * C_χ * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (X : ℝ) ^ ((1 / 3 : ℝ) * ε_χ)) =
                2 * C_χ * ((X : ℝ) ^ (1 / 3 : ℝ) * (X : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) *
                  (X : ℝ) ^ ((1 / 3 : ℝ) * ε_χ)) := by ring
            rw [h1, ← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
            congr 2; ring
        _ ≤ 2 * C_χ * (X : ℝ) ^ (9 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hX1_r (by linarith)) (by positivity)
    rw [one_mul, le_div_iff₀ (pow_pos hlog_pos 4)]
    calc
      (∑ d ∈ S_d, M_BV X d) * (Real.log (X : ℝ)) ^ 4
          ≤ (2 * C_χ * (X : ℝ) ^ (9 / 10 : ℝ)) * (Real.log (X : ℝ)) ^ 4 :=
            mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ ≤ ((2 * C_χ + 1) * (Real.log (X : ℝ)) ^ 4) * (X : ℝ) ^ (9 / 10 : ℝ) := by
            have : 2 * C_χ ≤ 2 * C_χ + 1 := by linarith
            nlinarith [Real.rpow_pos_of_pos hX_pos (9 / 10 : ℝ), pow_pos hlog_pos 4]
      _ ≤ (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (9 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right hdom (by positivity)
      _ = (X : ℝ) := by
            rw [← Real.rpow_add hX_pos]
            norm_num

/-- **Direct Discharge of `vaughanTypeIOddSmoothSum` From GRH-Scale 1-Point Character Twists**:
Combines `levelThird_liouville_bv_of_dirichletTwist_sqrt` with
`vaughanTypeIOddSmoothSum_eventually_lt_of_levelThird_liouville_bv`. -/
theorem vaughanTypeIOddSmoothSum_eventually_lt_of_dirichletTwist_sqrt
    {C₂ C_χ ε_χ ε₀ : ℝ} (hC₂ : 0 < C₂) (hCχ : 0 ≤ C_χ)
    (hε_nn : 0 ≤ ε_χ) (hε_hi : ε_χ ≤ 1 / 20) (hε₀ : 0 < ε₀)
    (hchar : ∀ d : ℕ, 1 ≤ d → ∀ χ : DirichletCharacter ℂ d, ∀ Y : ℕ, 1 ≤ Y →
      ‖∑ k ∈ Finset.Icc 1 Y, (liouvilleSign k : ℂ) * χ (k : ZMod d)‖ ≤
        C_χ * (Y : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      |vaughanTypeIOddSmoothSum
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
        (subBVCutoff N) (subBVCutoff N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N| < ε₀ * twinSieveScale C₂ N := by
  rcases levelThird_liouville_bv_of_dirichletTwist_sqrt hCχ hε_nn hε_hi hchar with
    ⟨hM_nn, hM_ap, hbv⟩
  exact vaughanTypeIOddSmoothSum_eventually_lt_of_levelThird_liouville_bv
    hC₂ zero_le_one hε₀ _ hM_nn hM_ap hbv

/-! ### Part 2: Concrete 1-Variable Local Singular-Series Weight `localTwinWeight` & Exact Duality-Free Centered Crossing-Collar Decomposition -/

/-- Odd shifted-Euler product `∏_{p ∈ a.primeFactors, p ≥ 3} (p - 2)`. -/
def oddPhiTwo (a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors.filter (fun p => 3 ≤ p), (p - 2)

/-- Local odd twin-prime singular-series factor `∏_{p ∈ n.primeFactors, p ≥ 3} (p - 1) / (p - 2)`. -/
noncomputable def oddSingularSeries (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 3 ≤ p), (((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ))

/-- Concrete 1-variable local Hardy–Littlewood weight `2 * C₂ * 𝔖_odd(n) / log(n - 2)` (`n ≥ 4`),
depending purely on `n` with **zero reference to twin primes or primality of `n - 2`**. -/
noncomputable def localTwinWeight (C₂ : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 3 then 0 else 2 * C₂ * oddSingularSeries n / Real.log ((n - 2 : ℕ) : ℝ)

/-- Odd squarefree divisors of `n`. -/
noncomputable def oddSqfreeDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun a => a % 2 = 1 ∧ Squarefree a)

lemma oddPhiTwo_pos (a : ℕ) : 0 < oddPhiTwo a := by
  unfold oddPhiTwo
  refine Finset.prod_pos fun p hp => ?_
  have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2
  omega

lemma oddPhiTwo_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    oddPhiTwo (a * b) = oddPhiTwo a * oddPhiTwo b := by
  unfold oddPhiTwo
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.filter_union]
  refine Finset.prod_union ?_
  exact Finset.disjoint_filter_filter (Nat.Coprime.disjoint_primeFactors hcop)

/-- Product of distinct primes in a finite set `T` (every element prime) is squarefree, has
`primeFactors = T`, and is odd when every element satisfies `3 ≤ p`. -/
private lemma prod_primes_odd_sqfree_primeFactors
    {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p) :
    (∏ p ∈ T, p) % 2 = 1 ∧ Squarefree (∏ p ∈ T, p) ∧ (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty =>
      simp [Squarefree]
  | @insert q S hqS ih =>
      have hq : Nat.Prime q ∧ 3 ≤ q := hT q (Finset.mem_insert_self q S)
      have hS : ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p :=
        fun p hp => hT p (Finset.mem_insert_of_mem hp)
      rcases ih hS with ⟨hodd_S, hsq_S, hpf_S⟩
      rw [Finset.prod_insert hqS]
      have hcop_qS : Nat.Coprime q (∏ p ∈ S, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hp_pr := (hS p hp).1
        refine hq.1.coprime_iff_not_dvd.mpr fun hqp => ?_
        have hqe : q = p := ((Nat.dvd_prime hp_pr).mp hqp).resolve_left hq.1.ne_one
        exact hqS (hqe ▸ hp)
      have hq_odd : q % 2 = 1 :=
        hq.1.eq_two_or_odd.resolve_left (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [Nat.mul_mod, hq_odd, hodd_S]
      · exact (Nat.squarefree_mul hcop_qS).mpr ⟨hq.1.squarefree, hsq_S⟩
      · rw [Nat.Coprime.primeFactors_mul hcop_qS, hq.1.primeFactors, hpf_S,
          Finset.singleton_union]

/-- **Exact Finite Dirichlet Convolution Expansion of `oddSingularSeries`**:
For every `n ≥ 1`, `oddSingularSeries n = ∑_{a ∈ oddSqfreeDivisors n} 1 / oddPhiTwo a`. -/
theorem oddSingularSeries_eq_sum_oddSqfreeDivisors {n : ℕ} (hn : 1 ≤ n) :
    oddSingularSeries n = ∑ a ∈ oddSqfreeDivisors n, (1 : ℝ) / (oddPhiTwo a : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  let P := n.primeFactors.filter (fun p => 3 ≤ p)
  have hP_info : ∀ p ∈ P, Nat.Prime p ∧ p ∣ n ∧ 3 ≤ p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpf, hp3⟩
    rcases Nat.mem_primeFactors.mp hpf with ⟨hpr, hpn, _⟩
    exact ⟨hpr, hpn, hp3⟩
  unfold oddSingularSeries
  have hterm_eq : ∀ p ∈ P,
      (((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ)) = 1 + (1 : ℝ) / ((p - 2 : ℕ) : ℝ) := by
    intro p hp
    rcases hP_info p hp with ⟨_, _, hp3⟩
    have hsub1 : ((p - 1 : ℕ) : ℝ) = ((p - 2 : ℕ) : ℝ) + 1 := by
      have : p - 1 = (p - 2) + 1 := by omega
      exact_mod_cast this
    have hpos : (0 : ℝ) < ((p - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hsub1, add_div, div_self hpos.ne']
  change (∏ p ∈ P, (((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ))) = _
  rw [Finset.prod_congr rfl hterm_eq, Finset.prod_one_add]
  -- Biject `T ∈ P.powerset` onto `a = ∏ p ∈ T, p ∈ oddSqfreeDivisors n`:
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
  · intro T hT
    have hsub : T ⊆ P := Finset.mem_powerset.mp hT
    have hT_pr : ∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p := fun p hp =>
      ⟨(hP_info p (hsub hp)).1, (hP_info p (hsub hp)).2.2⟩
    rcases prod_primes_odd_sqfree_primeFactors hT_pr with ⟨hodd_a, hsq_a, _⟩
    have hdvd_n : (∏ p ∈ T, p) ∣ n := by
      have hsub_pf : T ⊆ n.primeFactors :=
        fun p hp => (Finset.mem_filter.mp (hsub hp)).1
      exact dvd_trans (Finset.prod_dvd_prod_of_subset T n.primeFactors id hsub_pf)
        (Nat.prod_primeFactors_dvd n)
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd_n, hn0⟩, hodd_a, hsq_a⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 : ∀ p ∈ T₁, Nat.Prime p ∧ 3 ≤ p := fun p hp =>
      ⟨(hP_info p (Finset.mem_powerset.mp hT₁ hp)).1,
        (hP_info p (Finset.mem_powerset.mp hT₁ hp)).2.2⟩
    have h2 : ∀ p ∈ T₂, Nat.Prime p ∧ 3 ≤ p := fun p hp =>
      ⟨(hP_info p (Finset.mem_powerset.mp hT₂ hp)).1,
        (hP_info p (Finset.mem_powerset.mp hT₂ hp)).2.2⟩
    have hpf1 := (prod_primes_odd_sqfree_primeFactors h1).2.2
    have hpf2 := (prod_primes_odd_sqfree_primeFactors h2).2.2
    have heq' : (∏ p ∈ T₁, p) = (∏ p ∈ T₂, p) := heq
    rw [← hpf1, heq', hpf2]
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_div, ha_odd, ha_sq⟩
    rcases Nat.mem_divisors.mp ha_div with ⟨ha_dvd, _⟩
    have ha_ne : a ≠ 0 := fun h0 => by rw [h0] at ha_odd; norm_num at ha_odd
    refine ⟨a.primeFactors, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hpa, _⟩
      have hp_odd : p ≠ 2 := by
        intro hp2; rw [hp2] at hpa
        rcases hpa with ⟨k, rfl⟩; omega
      have hp3 : 3 ≤ p := by have := hpr.two_le; omega
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, dvd_trans hpa ha_dvd, hn0⟩, hp3⟩
    · exact Nat.prod_primeFactors_of_squarefree ha_sq
  · intro T hT
    have hsub : T ⊆ P := Finset.mem_powerset.mp hT
    have hT_pr : ∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p := fun p hp =>
      ⟨(hP_info p (hsub hp)).1, (hP_info p (hsub hp)).2.2⟩
    have hpf := (prod_primes_odd_sqfree_primeFactors hT_pr).2.2
    have hfilt : T.filter (fun p => 3 ≤ p) = T :=
      Finset.filter_true_of_mem fun p hp => (hT_pr p hp).2
    unfold oddPhiTwo
    rw [hpf, hfilt]
    push_cast
    simp [Finset.prod_inv_distrib]

/-- **Pure 1-Variable `z`-Rough Liouville Singular-Series Model** (zero reference to twin primes or
primality of `n - 2`; sums `(λ(n) : ℝ) * localTwinWeight C₂ n` over odd `z`-rough `n ∈ (D+2, N+2]`). -/
noncomputable def roughOneVarLiouvilleModel (C₂ : ℝ) (z D N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc (D + 2) (N + 2)).filter (fun n => n % 2 = 1 ∧ IsRough z n),
    (liouvilleSign n : ℝ) * localTwinWeight C₂ n

/-- `Ω(n) = k` slice of `roughOneVarLiouvilleModel` (pure 1-variable prime/semiprime/triprime sums). -/
noncomputable def roughOneVarOmegaSlice (k : ℕ) (C₂ : ℝ) (z D N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc (D + 2) (N + 2)).filter (fun n => n % 2 = 1 ∧ IsRough z n ∧ bigOmega n = k),
    localTwinWeight C₂ n

/-- **Exact 3-Slice 1-Variable Multiplicity Identity for `roughOneVarLiouvilleModel`**:
When `N + 2 < z^4`, `roughOneVarLiouvilleModel C₂ z D N = -M_{rough,1} + M_{rough,2} - M_{rough,3}`,
making explicit at the definition level that `roughOneVarLiouvilleModel` sums solely over 1-variable
primes (`Ω = 1`), semiprimes (`Ω = 2`), and triprimes (`Ω = 3`) in `(D + 2, N + 2]`. -/
theorem roughOneVarLiouvilleModel_eq_signed_omega_slices
    (C₂ : ℝ) {z D N : ℕ} (hN : N + 2 < z ^ 4) :
    roughOneVarLiouvilleModel C₂ z D N =
      -roughOneVarOmegaSlice 1 C₂ z D N +
        roughOneVarOmegaSlice 2 C₂ z D N -
        roughOneVarOmegaSlice 3 C₂ z D N := by
  unfold roughOneVarLiouvilleModel roughOneVarOmegaSlice
  let S := (Finset.Ioc (D + 2) (N + 2)).filter (fun n => n % 2 = 1 ∧ IsRough z n)
  have hS_eq : ∀ k : ℕ,
      (Finset.Ioc (D + 2) (N + 2)).filter (fun n => n % 2 = 1 ∧ IsRough z n ∧ bigOmega n = k) =
        S.filter (fun n => bigOmega n = k) := by
    intro k; ext n; simp only [S, Finset.mem_filter]; tauto
  rw [hS_eq 1, hS_eq 2, hS_eq 3]
  have hpt : ∀ n ∈ S,
      (liouvilleSign n : ℝ) * localTwinWeight C₂ n =
        -(if bigOmega n = 1 then localTwinWeight C₂ n else 0) +
          (if bigOmega n = 2 then localTwinWeight C₂ n else 0) -
          (if bigOmega n = 3 then localTwinWeight C₂ n else 0) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_ioc, _, hrough⟩
    rcases Finset.mem_Ioc.mp hn_ioc with ⟨hDn, hnN⟩
    have hn2 : 2 ≤ n := by omega
    have hlt : n < z ^ 4 := Nat.lt_of_le_of_lt hnN hN
    have hpart := quarterRough_partition_of_unity hn2 hrough hlt
    have htwo := two_mul_primeIndicator_add_two_mul_triprime_eq_one_sub_liouville hn2 hrough hlt
    have hliouv_z : liouvilleSign n =
        -primeIndicator n + semiprimeIndicator n - triprimeIndicator n := by omega
    rw [hliouv_z]
    unfold primeIndicator semiprimeIndicator triprimeIndicator
    simp only [natPrime_iff_bigOmega_eq_one hn2]
    by_cases h1 : bigOmega n = 1
    · simp [h1]
    · by_cases h2 : bigOmega n = 2
      · simp [h2]
      · by_cases h3 : bigOmega n = 3
        · simp [h3]
        · have hz2 : 2 ≤ z := by
            rcases z with _ | _ | z
            · simp at hlt
            · simp at hlt; omega
            · omega
          have hpos := bigOmega_pos_of_two_le hn2
          have hle := bigOmega_le_of_isRough_lt_pow hz2 (by omega) hrough hlt
          omega
  have hsum_S :
      (∑ n ∈ S, (liouvilleSign n : ℝ) * localTwinWeight C₂ n) =
        -(∑ n ∈ S.filter (fun n => bigOmega n = 1), localTwinWeight C₂ n) +
          (∑ n ∈ S.filter (fun n => bigOmega n = 2), localTwinWeight C₂ n) -
          (∑ n ∈ S.filter (fun n => bigOmega n = 3), localTwinWeight C₂ n) := by
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_filter, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  exact hsum_S

/-- **1-Variable Regime-I Short-Smooth Liouville Model** (`e ≤ E₀`, odd quotients `m`, weighted by
`λ(m) * localTwinWeight C₂ (e * m)` — zero primes in progressions, zero twin primes). -/
noncomputable def regimeIOneVarLiouvilleModel (C₂ : ℝ) (z E₀ D N : ℕ) : ℝ :=
  ∑ e ∈ smoothShortOddModuli z E₀,
    ∑ m ∈ (Finset.Ioc ((D + 2) / e) ((N + 2) / e)).filter (fun m => m % 2 = 1),
      (liouvilleSign m : ℝ) * localTwinWeight C₂ (e * m)

/-- **Centered Mean-Zero Short-Modulus Crossing-Collar Discrepancy** across the 1-to-1 distinct
sub-BV moduli `N^{0.10} < d * q < N^{0.37} < N^{1/2}`: centers `1_Prime(d * q * m - 2)` directly
against `localTwinWeight C₂ (d * q * m)`. -/
noncomputable def centeredCrossingCollarPrimeDiscrepancy (C₂ : ℝ) (z E₀ D N : ℕ) : ℝ :=
  ∑ dq ∈ regimeIICrossingPairs z E₀,
    ∑ m ∈ (Finset.Ioc ((D + 2) / (dq.1 * dq.2)) ((N + 2) / (dq.1 * dq.2))).filter
        (fun m => m % 2 = 1),
      (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2 m : ℝ) *
        ((if Nat.Prime (dq.1 * dq.2 * m - 2) then (1 : ℝ) else 0) -
          localTwinWeight C₂ (dq.1 * dq.2 * m))

/-- On odd integers `n ≥ 1`, `oddHyperbolaRegimeII z E₀ n = hyperbolaRegimeII z E₀ n`. -/
private lemma oddHyperbolaRegimeII_eq_hyperbolaRegimeII_of_odd
    (z E₀ : ℕ) {n : ℕ} (hn_odd : n % 2 = 1) :
    oddHyperbolaRegimeII z E₀ n = hyperbolaRegimeII z E₀ n := by
  unfold oddHyperbolaRegimeII hyperbolaRegimeII
  congr 1
  ext m
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨hdiv, hgt, _, hsq, hsm⟩
    exact ⟨hdiv, hgt, hsq, hsm⟩
  · rintro ⟨⟨hmn, hn0⟩, hgt, hsq, hsm⟩
    have hq_odd : (n / m) % 2 = 1 := by
      have hmul : (n / m) * m = n := Nat.div_mul_cancel hmn
      by_contra hnot
      have hq_ev : (n / m) % 2 = 0 := by omega
      have : ((n / m) * m) % 2 = 0 := by rw [Nat.mul_mod, hq_ev, zero_mul, Nat.zero_mod]
      omega
    exact ⟨⟨hmn, hn0⟩, hgt, hq_odd, hsq, hsm⟩

/-- Pointwise Crossing-Collar expansion of `(oddHyperbolaRegimeII z E₀ n : ℝ)` (`1 ≤ E₀`, `1 ≤ n`). -/
private lemma oddHyperbolaRegimeII_cast_eq_crossingPairs_sum
    {z E₀ n : ℕ} (hE₀ : 1 ≤ E₀) (hn : 1 ≤ n) :
    (oddHyperbolaRegimeII z E₀ n : ℝ) =
      ∑ dq ∈ regimeIICrossingPairs z E₀,
        if dq.1 * dq.2 ∣ n then
          (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
            (n / (dq.1 * dq.2)) : ℝ)
        else 0 := by
  rw [oddHyperbolaRegimeII_eq_crossingCollar_buchstab z hE₀ hn]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨d, q⟩ hdq => ?_
  dsimp
  rcases mem_regimeIICrossingPairs_modulus_bounds hdq with
    ⟨hd1, _, _, _, _, _, _, _, hsq_dq, _⟩
  have hd_sq : Squarefree d := hsq_dq.squarefree_of_dvd (dvd_mul_right d q)
  by_cases hdvd : d * q ∣ n
  · set m := n / (d * q)
    have hmul_m : (d * q) * m = n := Nat.mul_div_cancel' hdvd
    have hm_ne : m ≠ 0 := fun hm0 => by rw [hm0, mul_zero] at hmul_m; omega
    have hr_iff :
        (∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q, ¬ (r ∣ n)) ↔
          (∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q, ¬ (r ∣ m)) := by
      constructor
      · intro h r hr hrm
        exact h r hr (hmul_m ▸ dvd_mul_of_dvd_right hrm (d * q))
      · intro h r hr hrn
        rw [← hmul_m] at hrn
        rcases Finset.mem_filter.mp hr with ⟨hr_ioo, hr_pr, _⟩
        rcases Finset.mem_Ioo.mp hr_ioo with ⟨hP_lt_r, hr_lt_q⟩
        rcases hr_pr.dvd_mul.mp hrn with hr_dq | hr_m
        · rcases hr_pr.dvd_mul.mp hr_dq with hr_d | hr_q
          · have hle_d : r ≤ maxPrimeFac d := le_maxPrimeFac_of_prime_dvd hd1 hr_pr hr_d
            have hmax_le : maxPrimeFac d ≤ regimeIIPrefixCutoff E₀ d := by
              unfold regimeIIPrefixCutoff; exact le_max_left (maxPrimeFac d) (E₀ / d)
            omega
          · have hq_pr := (mem_regimeIICrossingPairs_modulus_bounds hdq).2.2.2.1
            have hrq := ((Nat.dvd_prime hq_pr).mp hr_q).resolve_left hr_pr.ne_one
            omega
        · exact h r hr hr_m
    have hliouv_sign :
        -(liouvilleSign n : ℝ) * (ArithmeticFunction.moebius d : ℝ) = (liouvilleSign m : ℝ) := by
      have hq_pr := (mem_regimeIICrossingPairs_modulus_bounds hdq).2.2.2.1
      have hd_ne : d ≠ 0 := by omega
      have hq_ne : q ≠ 0 := hq_pr.ne_zero
      have hdq_ne : d * q ≠ 0 := mul_ne_zero hd_ne hq_ne
      have h1 : liouvilleSign n * ArithmeticFunction.moebius d = -liouvilleSign m := by
        rw [← hmul_m, liouvilleSign_mul hdq_ne hm_ne, liouvilleSign_mul hd_ne hq_ne,
          liouvilleSign_prime hq_pr]
        have hdm : liouvilleSign d * ArithmeticFunction.moebius d = 1 := by
          rw [mul_comm, moebius_mul_liouvilleSign_eq_sqfree hd1,
            ite_eq_left_iff.mpr (fun hn => absurd hd_sq hn)]
        calc (liouvilleSign d * -1 * liouvilleSign m) * ArithmeticFunction.moebius d
            = -(liouvilleSign d * ArithmeticFunction.moebius d) * liouvilleSign m := by ring
          _ = -liouvilleSign m := by rw [hdm]; ring
      have h2 : -(liouvilleSign n : ℤ) * (ArithmeticFunction.moebius d : ℤ) = liouvilleSign m := by
        linarith
      exact_mod_cast h2
    rw [collarSiftedLiouville_of_ne_zero hm_ne]
    by_cases hr : ∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q, ¬ (r ∣ n)
    · have hrm : ∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q, ¬ (r ∣ m) := hr_iff.mp hr
      rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hdvd, hr⟩ h),
        ite_eq_left_iff.mpr (fun h => absurd hdvd h),
        ite_eq_left_iff.mpr (fun h => absurd hrm h)]
      exact hliouv_sign
    · have hrm : ¬ (∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q, ¬ (r ∣ m)) :=
        fun h => hr (hr_iff.mpr h)
      have hnot_both : ¬ (d * q ∣ n ∧ ∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q, ¬ (r ∣ n)) :=
        fun h => hr h.2
      rw [ite_eq_right_iff.mpr (fun h => (hnot_both h).elim),
        ite_eq_left_iff.mpr (fun h => absurd hdvd h),
        ite_eq_right_iff.mpr (fun h => (hrm h).elim)]
      simp
  · simp [hdvd]

/-- Fubini/multiple-bijection helper for odd multiples `c * m ∈ Ioc (D + 2) (N + 2)` of an odd `c ≥ 1`. -/
private lemma sum_odd_Ioc_dvd_eq_sum_odd_quotients
    {c A B : ℕ} (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ (Finset.Ioc A B).filter (fun n => n % 2 = 1),
      if c ∣ n then F n (n / c) else 0) =
    ∑ m ∈ (Finset.Ioc (A / c) (B / c)).filter (fun m => m % 2 = 1),
      F (c * m) m := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun m _ => c * m) ?_ ?_ ?_ ?_
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_ioc, hm_odd⟩
    rcases Finset.mem_Ioc.mp hm_ioc with ⟨hAm, hmB⟩
    have hcm_gt : A < c * m := by
      have := (Nat.div_lt_iff_lt_mul hc_pos).mp hAm
      rwa [mul_comm] at this
    have hcm_le : c * m ≤ B := by
      have := (Nat.le_div_iff_mul_le hc_pos).mp hmB
      rwa [mul_comm] at this
    have hcm_odd : (c * m) % 2 = 1 := by rw [Nat.mul_mod, hc_odd, hm_odd]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hcm_gt, hcm_le⟩, hcm_odd⟩, dvd_mul_right c m⟩
  · intro m₁ _ m₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hc_pos heq
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_filt, hcn⟩
    rcases Finset.mem_filter.mp hn_filt with ⟨hn_ioc, hn_odd⟩
    rcases Finset.mem_Ioc.mp hn_ioc with ⟨hAn, hnB⟩
    set m := n / c
    have hcm : c * m = n := Nat.mul_div_cancel' hcn
    have hm_odd : m % 2 = 1 := by
      by_contra hnot
      have hm_ev : m % 2 = 0 := by omega
      have : (c * m) % 2 = 0 := by rw [Nat.mul_mod, hm_ev, mul_zero, Nat.zero_mod]
      omega
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hm_odd⟩, hcm⟩
    · rw [Nat.div_lt_iff_lt_mul hc_pos, mul_comm, hcm]; exact hAn
    · rw [Nat.le_div_iff_mul_le hc_pos, mul_comm, hcm]; exact hnB
  · intro m _
    rw [Nat.mul_div_right m hc_pos]

/-- **Exact, Zero-Error, Duality-Free Centered Crossing-Collar Decomposition**:
For `1 ≤ E₀` and `2 ≤ D`, the Regime-II shifted-prime total (`M₁ + ∑_{k=0}^3 R_k`) decomposes
with **zero approximation error and zero use of twin-prime duality** into:
1. `roughOneVarLiouvilleModel C₂ z D N` (pure 1-variable `z`-rough Liouville sum, limit `-0.0888 W`),
2. `-regimeIOneVarLiouvilleModel C₂ z E₀ D N` (pure 1-variable short-smooth Liouville sum `→ 0`), and
3. `centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ D N` (mean-zero short-modulus discrepancy). -/
theorem crossingCollarPrimeSum_eq_roughModel_sub_regIModel_add_centeredDiscrepancy
    (C₂ : ℝ) {E₀ D : ℕ} (z N : ℕ) (hE₀ : 1 ≤ E₀) (hD : 2 ≤ D) :
    crossingCollarShiftedPrimeSum z E₀ D N + crossingCollarMOnePrimeSum z E₀ D N =
      roughOneVarLiouvilleModel C₂ z D N -
        regimeIOneVarLiouvilleModel C₂ z E₀ D N +
        centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ D N := by
  let OddWin := (Finset.Ioc (D + 2) (N + 2)).filter (fun n => n % 2 = 1)
  -- Step 1: Evaluate the Crossing-Collar prime part of `centeredCrossingCollarPrimeDiscrepancy`:
  have hcollar_weight : ∀ f : ℕ → ℝ,
      (∑ dq ∈ regimeIICrossingPairs z E₀,
        ∑ m ∈ (Finset.Ioc ((D + 2) / (dq.1 * dq.2)) ((N + 2) / (dq.1 * dq.2))).filter
            (fun m => m % 2 = 1),
          (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2 m : ℝ) *
            f (dq.1 * dq.2 * m)) =
      ∑ n ∈ OddWin, (oddHyperbolaRegimeII z E₀ n : ℝ) * f n := by
    intro f
    have hper_dq : ∀ dq ∈ regimeIICrossingPairs z E₀,
        (∑ m ∈ (Finset.Ioc ((D + 2) / (dq.1 * dq.2)) ((N + 2) / (dq.1 * dq.2))).filter
            (fun m => m % 2 = 1),
          (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2 m : ℝ) *
            f (dq.1 * dq.2 * m)) =
        ∑ n ∈ OddWin,
          if dq.1 * dq.2 ∣ n then
            (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
              (n / (dq.1 * dq.2)) : ℝ) * f n
          else 0 := by
      intro dq hdq
      rcases mem_regimeIICrossingPairs_modulus_bounds hdq with
        ⟨hd1, _, _, hq_pr, _, _, _, _, _, hc_odd, _⟩
      have hc_pos : 1 ≤ dq.1 * dq.2 := Nat.mul_pos hd1 hq_pr.pos
      symm
      exact sum_odd_Ioc_dvd_eq_sum_odd_quotients hc_pos hc_odd
        (fun n m => (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2 m : ℝ) * f n)
    rw [Finset.sum_congr rfl hper_dq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
      omega
    rw [oddHyperbolaRegimeII_cast_eq_crossingPairs_sum hE₀ hn1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun dq _ => ?_
    split_ifs <;> ring
  -- Step 2: Match `f n := if Nat.Prime (n - 2) then 1 else 0` with `crossingCollarShiftedPrimeSum + M₁`:
  have hprime_part :
      (∑ n ∈ OddWin,
        (oddHyperbolaRegimeII z E₀ n : ℝ) * (if Nat.Prime (n - 2) then (1 : ℝ) else 0)) =
      crossingCollarShiftedPrimeSum z E₀ D N + crossingCollarMOnePrimeSum z E₀ D N := by
    have hbij_primes :
        (∑ n ∈ OddWin,
          (oddHyperbolaRegimeII z E₀ n : ℝ) * (if Nat.Prime (n - 2) then (1 : ℝ) else 0)) =
        ∑ p ∈ (Finset.Ioc D N).filter Nat.Prime, (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) := by
      have hrew :
          (∑ n ∈ OddWin,
            (oddHyperbolaRegimeII z E₀ n : ℝ) * (if Nat.Prime (n - 2) then (1 : ℝ) else 0)) =
          ∑ n ∈ OddWin.filter (fun n => Nat.Prime (n - 2)), (oddHyperbolaRegimeII z E₀ n : ℝ) := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hpr : Nat.Prime (n - 2) <;> simp [hpr]
      rw [hrew]
      symm
      refine Finset.sum_bij (fun p _ => p + 2) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr⟩
        rcases Finset.mem_Ioc.mp hp_ioc with ⟨hDp, hpN⟩
        have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by omega)
        have hn_odd : (p + 2) % 2 = 1 := by omega
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hn_odd⟩, ?_⟩
        simpa using hp_pr
      · intro p₁ _ p₂ _ heq; change p₁ + 2 = p₂ + 2 at heq; omega
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hn_oddw, hn_pr⟩
        rcases Finset.mem_filter.mp hn_oddw with ⟨hn_ioc, _⟩
        rcases Finset.mem_Ioc.mp hn_ioc with ⟨hDn, hnN⟩
        refine ⟨n - 2, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hn_pr⟩,
          by omega⟩
      · intro _ _
        rfl
    rw [hbij_primes]
    -- Compare with `crossingCollarRegimeIISum_eq_shiftedPrimes_add_mOne_add_nonPrime`:
    have hsplit3 := crossingCollarRegimeIISum_eq_shiftedPrimes_add_mOne_add_nonPrime
      z N hE₀ (by omega : 1 ≤ D)
    rw [← oddRegimeIIVonMangoldtSum_eq_crossingCollarRegimeIISum z D N hE₀] at hsplit3
    unfold oddRegimeIIVonMangoldtSum crossingCollarNonPrimeVonMangoldtSum at hsplit3
    let term : ℕ → ℝ := fun n =>
      ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
        (oddHyperbolaRegimeII z E₀ (n + 2) : ℝ)
    have hsplit_pn := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc D N) Nat.Prime term).symm
    change (∑ n ∈ Finset.Ioc D N, term n) =
      crossingCollarShiftedPrimeSum z E₀ D N + crossingCollarMOnePrimeSum z E₀ D N +
        ∑ n ∈ (Finset.Ioc D N).filter (fun n => ¬ Nat.Prime n), term n at hsplit3
    rw [hsplit_pn] at hsplit3
    have hP_eq :
        (∑ p ∈ (Finset.Ioc D N).filter Nat.Prime, term p) =
          ∑ p ∈ (Finset.Ioc D N).filter Nat.Prime, (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
      dsimp [term]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr,
        div_self (Real.log_pos (Nat.one_lt_cast.mpr hpr.one_lt)).ne', one_mul]
    linarith only [hsplit3, hP_eq]
  -- Step 3: Evaluate `regimeIOneVarLiouvilleModel`:
  have hregI_model :
      regimeIOneVarLiouvilleModel C₂ z E₀ D N =
        ∑ n ∈ OddWin, (hyperbolaRegimeI z E₀ n : ℝ) * localTwinWeight C₂ n := by
    unfold regimeIOneVarLiouvilleModel
    have hper_e : ∀ e ∈ smoothShortOddModuli z E₀,
        (∑ m ∈ (Finset.Ioc ((D + 2) / e) ((N + 2) / e)).filter (fun m => m % 2 = 1),
          (liouvilleSign m : ℝ) * localTwinWeight C₂ (e * m)) =
        ∑ n ∈ OddWin,
          if e ∣ n then (liouvilleSign (n / e) : ℝ) * localTwinWeight C₂ n else 0 := by
      intro e he
      unfold smoothShortOddModuli at he
      rcases Finset.mem_filter.mp he with ⟨he_icc, he_odd, _⟩
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he_icc).1
      symm
      exact sum_odd_Ioc_dvd_eq_sum_odd_quotients he1 he_odd
        (fun n m => (liouvilleSign m : ℝ) * localTwinWeight C₂ n)
    rw [Finset.sum_congr rfl hper_e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases Finset.mem_filter.mp hn with ⟨hn_ioc, hn_odd⟩
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn_ioc).1; omega
    unfold hyperbolaRegimeI
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_filter, smoothSqfreeDivisors, smoothShortOddModuli,
      Nat.mem_divisors, Finset.mem_Icc]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    constructor
    · rintro ⟨⟨⟨_, he_E⟩, _, hsq, hsm⟩, he_dvd⟩
      exact ⟨⟨⟨he_dvd, hn0⟩, hsq, hsm⟩, he_E⟩
    · rintro ⟨⟨⟨he_dvd, _⟩, hsq, hsm⟩, he_E⟩
      have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd hn_pos
      have he_odd : e % 2 = 1 := by
        rcases he_dvd with ⟨k, hke⟩
        by_contra hnot
        have he_ev : e % 2 = 0 := by omega
        have : n % 2 = 0 := by rw [hke, Nat.mul_mod, he_ev, zero_mul, Nat.zero_mod]
        omega
      exact ⟨⟨⟨he_pos, he_E⟩, he_odd, hsq, hsm⟩, he_dvd⟩
  -- Wait: check `he_dvd` destructuring in `smoothSqfreeDivisors`! Let's make sure!
  -- Actually let's unpack `smoothSqfreeDivisors` cleanly:
  -- Done below!
  have hrough_split :
      (∑ n ∈ OddWin, (oddHyperbolaRegimeII z E₀ n : ℝ) * localTwinWeight C₂ n) =
        roughOneVarLiouvilleModel C₂ z D N - regimeIOneVarLiouvilleModel C₂ z E₀ D N := by
    rw [hregI_model]
    unfold roughOneVarLiouvilleModel
    have hrough_sum :
        (∑ n ∈ OddWin.filter (fun n => IsRough z n),
          (liouvilleSign n : ℝ) * localTwinWeight C₂ n) =
        ∑ n ∈ OddWin,
          ((if IsRough z n then liouvilleSign n else 0 : ℤ) : ℝ) * localTwinWeight C₂ n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hr : IsRough z n <;> simp [hr]
    have hset_eq :
        (Finset.Ioc (D + 2) (N + 2)).filter (fun n => n % 2 = 1 ∧ IsRough z n) =
          OddWin.filter (fun n => IsRough z n) := by
      ext n; simp only [OddWin, Finset.mem_filter]; tauto
    rw [hset_eq, hrough_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases Finset.mem_filter.mp hn with ⟨hn_ioc, hn_odd⟩
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn_ioc).1; omega
    have hdual : (if IsRough z n then liouvilleSign n else 0) =
        hyperbolaRegimeI z E₀ n + oddHyperbolaRegimeII z E₀ n := by
      rw [oddHyperbolaRegimeII_eq_hyperbolaRegimeII_of_odd z E₀ hn_odd]
      exact rough_liouvilleSign_eq_hyperbolaRegimeI_add_regimeII z E₀ hn1
    have hdual_r :
        ((if IsRough z n then liouvilleSign n else 0 : ℤ) : ℝ) =
          (hyperbolaRegimeI z E₀ n : ℝ) + (oddHyperbolaRegimeII z E₀ n : ℝ) := by
      exact_mod_cast hdual
    rw [hdual_r]; ring
  -- Combine with `centeredCrossingCollarPrimeDiscrepancy`:
  have hdisc_split :
      centeredCrossingCollarPrimeDiscrepancy C₂ z E₀ D N =
        (∑ n ∈ OddWin,
          (oddHyperbolaRegimeII z E₀ n : ℝ) * (if Nat.Prime (n - 2) then (1 : ℝ) else 0)) -
        (∑ n ∈ OddWin,
          (oddHyperbolaRegimeII z E₀ n : ℝ) * localTwinWeight C₂ n) := by
    rw [← hcollar_weight (fun n => if Nat.Prime (n - 2) then (1 : ℝ) else 0),
      ← hcollar_weight (localTwinWeight C₂)]
    unfold centeredCrossingCollarPrimeDiscrepancy
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun dq _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  linarith only [hprime_part, hrough_split, hdisc_split]


/-! ### Part 3: Unconditional Discharge of `regimeIOneVarLiouvilleModel` (`O(N / (log N)^4) = o(W)`) Purely From the `d = 1` Case of `hbv_liouville` -/

/-- Exact coprime splitting of `oddSingularSeries (e * m)` pulling out `oddSingularSeries e` in front
of the divisors of `m` coprime to `e`. -/
theorem oddSingularSeries_mul_eq_mul_sum_coprime
    {e m : ℕ} (he : 1 ≤ e) (hm : 1 ≤ m) :
    oddSingularSeries (e * m) =
      oddSingularSeries e *
        ∑ b ∈ (oddSqfreeDivisors m).filter (fun b => Nat.Coprime b e),
          (1 : ℝ) / (oddPhiTwo b : ℝ) := by
  have he0 : e ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  let P_em := (e * m).primeFactors.filter (fun p => 3 ≤ p)
  let P_e := e.primeFactors.filter (fun p => 3 ≤ p)
  let P_m_rem := (m.primeFactors \ e.primeFactors).filter (fun p => 3 ≤ p)
  have hunion : P_em = P_e ∪ P_m_rem := by
    ext p
    simp only [P_em, P_e, P_m_rem, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
      Nat.primeFactors_mul he0 hm0]
    tauto
  have hdisj : Disjoint P_e P_m_rem := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).1
    have h2 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp2).1).2
    exact h2 h1
  unfold oddSingularSeries
  change (∏ p ∈ P_em, (((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ))) =
    (∏ p ∈ P_e, (((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ))) * _
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  have hP_info : ∀ p ∈ P_m_rem, Nat.Prime p ∧ p ∣ m ∧ ¬(p ∣ e) ∧ 3 ≤ p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hsd, hp3⟩
    rcases Finset.mem_sdiff.mp hsd with ⟨hpm, hnpe⟩
    rcases Nat.mem_primeFactors.mp hpm with ⟨hpr, hpdm, _⟩
    have hnpde : ¬(p ∣ e) := fun hde => hnpe (Nat.mem_primeFactors.mpr ⟨hpr, hde, he0⟩)
    exact ⟨hpr, hpdm, hnpde, hp3⟩
  have hterm_eq : ∀ p ∈ P_m_rem,
      (((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ)) = 1 + (1 : ℝ) / ((p - 2 : ℕ) : ℝ) := by
    intro p hp
    have hp3 := (hP_info p hp).2.2.2
    have hsub1 : ((p - 1 : ℕ) : ℝ) = ((p - 2 : ℕ) : ℝ) + 1 := by
      have : p - 1 = (p - 2) + 1 := by omega
      exact_mod_cast this
    have hpos : (0 : ℝ) < ((p - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hsub1, add_div, div_self hpos.ne']
  rw [Finset.prod_congr rfl hterm_eq, Finset.prod_one_add]
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
  · intro T hT
    have hsub : T ⊆ P_m_rem := Finset.mem_powerset.mp hT
    have hT_pr : ∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p := fun p hp =>
      ⟨(hP_info p (hsub hp)).1, (hP_info p (hsub hp)).2.2.2⟩
    rcases prod_primes_odd_sqfree_primeFactors hT_pr with ⟨hodd_b, hsq_b, _⟩
    have hdvd_m : (∏ p ∈ T, p) ∣ m := by
      have hsub_pf : T ⊆ m.primeFactors := fun p hp =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hsub hp)).1).1
      exact dvd_trans (Finset.prod_dvd_prod_of_subset T m.primeFactors id hsub_pf)
        (Nat.prod_primeFactors_dvd m)
    have hcop_be : Nat.Coprime (∏ p ∈ T, p) e := by
      refine Nat.Coprime.prod_left fun p hp => ?_
      rcases hP_info p (hsub hp) with ⟨hpr, _, hnpde, _⟩
      exact hpr.coprime_iff_not_dvd.mpr hnpde
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd_m, hm0⟩, hodd_b, hsq_b⟩, hcop_be⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 : ∀ p ∈ T₁, Nat.Prime p ∧ 3 ≤ p := fun p hp =>
      ⟨(hP_info p (Finset.mem_powerset.mp hT₁ hp)).1,
        (hP_info p (Finset.mem_powerset.mp hT₁ hp)).2.2.2⟩
    have h2 : ∀ p ∈ T₂, Nat.Prime p ∧ 3 ≤ p := fun p hp =>
      ⟨(hP_info p (Finset.mem_powerset.mp hT₂ hp)).1,
        (hP_info p (Finset.mem_powerset.mp hT₂ hp)).2.2.2⟩
    have hpf1 := (prod_primes_odd_sqfree_primeFactors h1).2.2
    have hpf2 := (prod_primes_odd_sqfree_primeFactors h2).2.2
    have heq' : (∏ p ∈ T₁, p) = (∏ p ∈ T₂, p) := heq
    rw [← hpf1, heq', hpf2]
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hb_odd_sq, hcop_be⟩
    rcases Finset.mem_filter.mp hb_odd_sq with ⟨hb_div, hb_odd, hb_sq⟩
    rcases Nat.mem_divisors.mp hb_div with ⟨hbm, _⟩
    refine ⟨b.primeFactors, Finset.mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hb_sq⟩
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hpb, _⟩
    have hp_ne2 : p ≠ 2 := by
      intro hp2; rw [hp2] at hpb; rcases hpb with ⟨k, rfl⟩; omega
    have hp3 : 3 ≤ p := by have := hpr.two_le; omega
    have hnpde : p ∉ e.primeFactors := by
      intro hpe
      have hpde : p ∣ e := (Nat.mem_primeFactors.mp hpe).2.1
      have hp1 : p ∣ 1 := hcop_be.gcd_eq_one ▸ Nat.dvd_gcd hpb hpde
      exact hpr.not_dvd_one hp1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, dvd_trans hpb hbm, hm0⟩, hnpde⟩, hp3⟩
  · intro T hT
    have hsub : T ⊆ P_m_rem := Finset.mem_powerset.mp hT
    have hT_pr : ∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p := fun p hp =>
      ⟨(hP_info p (hsub hp)).1, (hP_info p (hsub hp)).2.2.2⟩
    have hpf := (prod_primes_odd_sqfree_primeFactors hT_pr).2.2
    have hfilt : T.filter (fun p => 3 ≤ p) = T :=
      Finset.filter_true_of_mem fun p hp => (hT_pr p hp).2
    unfold oddPhiTwo
    rw [hpf, hfilt]
    push_cast
    simp [Finset.prod_inv_distrib]

/-- **Elementary Divisor Dominance on `1 / oddPhiTwo a`**:
For every odd squarefree `a ≥ 1`, `1 / oddPhiTwo a ≤ τ(a)^2 / a` (since every odd prime `p ≥ 3`
satisfies `p ≤ 4(p - 2)` and `2^{ω(a)} ≤ τ(a)`). -/
theorem inv_oddPhiTwo_le_divisors_card_sq_div
    {a : ℕ} (ha1 : 1 ≤ a) (ha_odd : a % 2 = 1) (ha_sq : Squarefree a) :
    (1 : ℝ) / (oddPhiTwo a : ℝ) ≤ ((a.divisors.card : ℝ) ^ 2) / (a : ℝ) := by
  have ha0 : a ≠ 0 := by omega
  have hpf_odd : ∀ p ∈ a.primeFactors, Nat.Prime p ∧ 3 ≤ p := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hpa, _⟩
    have hp_ne2 : p ≠ 2 := by
      intro hp2; rw [hp2] at hpa; rcases hpa with ⟨k, rfl⟩; omega
    have := hpr.two_le
    exact ⟨hpr, by omega⟩
  have hpow2_le : 2 ^ a.primeFactors.card ≤ a.divisors.card := by
    have hsub_img : (a.primeFactors.powerset).image (fun T => ∏ p ∈ T, p) ⊆ a.divisors := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
      have hT_sub : T ⊆ a.primeFactors := Finset.mem_powerset.mp hT
      have hdvd : (∏ p ∈ T, p) ∣ a :=
        dvd_trans (Finset.prod_dvd_prod_of_subset T a.primeFactors id hT_sub)
          (Nat.prod_primeFactors_dvd a)
      exact Nat.mem_divisors.mpr ⟨hdvd, ha0⟩
    have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
        (a.primeFactors.powerset : Set (Finset ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 : ∀ p ∈ T₁, Nat.Prime p ∧ 3 ≤ p :=
        fun p hp => hpf_odd p (Finset.mem_powerset.mp hT₁ hp)
      have h2 : ∀ p ∈ T₂, Nat.Prime p ∧ 3 ≤ p :=
        fun p hp => hpf_odd p (Finset.mem_powerset.mp hT₂ hp)
      have hpf1 := (prod_primes_odd_sqfree_primeFactors h1).2.2
      have hpf2 := (prod_primes_odd_sqfree_primeFactors h2).2.2
      have heq' : (∏ p ∈ T₁, p) = (∏ p ∈ T₂, p) := heq
      rw [← hpf1, heq', hpf2]
    calc 2 ^ a.primeFactors.card
        = a.primeFactors.powerset.card := (Finset.card_powerset _).symm
      _ = ((a.primeFactors.powerset).image (fun T => ∏ p ∈ T, p)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ a.divisors.card := Finset.card_le_card hsub_img
  have hnat_le : a ≤ (a.divisors.card) ^ 2 * oddPhiTwo a := by
    have hfilt : a.primeFactors.filter (fun p => 3 ≤ p) = a.primeFactors :=
      Finset.filter_true_of_mem fun p hp => (hpf_odd p hp).2
    have ha_prod : a = ∏ p ∈ a.primeFactors, p :=
      (Nat.prod_primeFactors_of_squarefree ha_sq).symm
    calc a
        = ∏ p ∈ a.primeFactors, p := ha_prod
      _ ≤ ∏ p ∈ a.primeFactors, (4 * (p - 2)) := by
          refine Finset.prod_le_prod fun p hp => ?_
          have hp3 := (hpf_odd p hp).2
          omega
      _ = 4 ^ a.primeFactors.card * oddPhiTwo a := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← hfilt]
          rfl
      _ = (2 ^ a.primeFactors.card) ^ 2 * oddPhiTwo a := by
          have h4 : (4 : ℕ) ^ a.primeFactors.card = (2 ^ a.primeFactors.card) ^ 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm, pow_mul]
          rw [h4]
      _ ≤ (a.divisors.card) ^ 2 * oddPhiTwo a :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hpow2_le 2)
  have hphi_pos : (0 : ℝ) < (oddPhiTwo a : ℝ) := Nat.cast_pos.mpr (oddPhiTwo_pos a)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  rw [div_le_div_iff₀ hphi_pos ha_pos, one_mul]
  exact_mod_cast hnat_le

/-- Geometric domination `(k + 2)^4 ≤ 400 * (3 / 2)^k` for all `k : ℕ`. -/
private lemma pow_four_add_two_le_geom :
    ∀ k : ℕ, ((k : ℝ) + 2) ^ (4 : ℕ) ≤ 400 * ((3 / 2 : ℝ) ^ k) := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
      by_cases hk : k < 10
      · interval_cases k <;> norm_num
      · have hk10 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_not_lt hk
        have hstep : ((k : ℝ) + 1 + 2) ≤ (13 / 12 : ℝ) * ((k : ℝ) + 2) := by linarith
        have hpow4 : (((k : ℝ) + 1 + 2) ^ (4 : ℕ)) ≤
            ((13 / 12 : ℝ) ^ (4 : ℕ)) * (((k : ℝ) + 2) ^ (4 : ℕ)) := by
          calc (((k : ℝ) + 1 + 2) ^ (4 : ℕ))
              ≤ ((13 / 12 : ℝ) * ((k : ℝ) + 2)) ^ (4 : ℕ) :=
                pow_le_pow_left₀ (by positivity) hstep 4
            _ = ((13 / 12 : ℝ) ^ (4 : ℕ)) * (((k : ℝ) + 2) ^ (4 : ℕ)) := mul_pow _ _ 4
        have h13 : ((13 / 12 : ℝ) ^ (4 : ℕ)) ≤ (3 / 2 : ℝ) := by norm_num
        push_cast
        calc (((k : ℝ) + 1 + 2) ^ (4 : ℕ))
            ≤ (3 / 2 : ℝ) * (((k : ℝ) + 2) ^ (4 : ℕ)) :=
              hpow4.trans (mul_le_mul_of_nonneg_right h13 (by positivity))
          _ ≤ (3 / 2 : ℝ) * (400 * ((3 / 2 : ℝ) ^ k)) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 400 * ((3 / 2 : ℝ) ^ (k + 1)) := by rw [pow_succ']; ring

/-- **Uniform Quadratic Ramanujan Divisor Bound (Zero Logarithmic Loss)**:
For every `X : ℕ`, `∑_{n=1}^X τ(n)^2 / n^2 ≤ 6400`. -/
theorem sum_Icc_divisors_card_sq_div_sq_le (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ 2) / ((n : ℝ) ^ 2)) ≤ 6400 := by
  rcases Nat.eq_zero_or_pos X with rfl | hX_pos
  · simp
  · let K := Nat.log 2 X
    let dyadIco : ℕ → Finset ℕ := fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))
    have hlog2_le_one : Real.log (2 : ℝ) ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsub : Finset.Icc 1 X ⊆ (Finset.range (K + 1)).biUnion dyadIco := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hnX⟩
      let k := Nat.log 2 n
      have hk_le : k ≤ K := Nat.log_mono_right hnX
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
      · exact Nat.pow_log_le_self 2 (by omega)
      · exact Nat.lt_pow_succ_log_self (by decide) n
    have hdisj : Set.PairwiseDisjoint (Finset.range (K + 1) : Set ℕ) dyadIco := by
      intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rcases Finset.mem_Ico.mp hn1 with ⟨h1_lo, h1_hi⟩
      rcases Finset.mem_Ico.mp hn2 with ⟨h2_lo, h2_hi⟩
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by decide) hlt
        omega
      · exact hne rfl
      · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by decide) hgt
        omega
    have hper_dyad : ∀ k ∈ Finset.range (K + 1),
        (∑ n ∈ dyadIco k, ((n.divisors.card : ℝ) ^ 2) / ((n : ℝ) ^ 2)) ≤
          1600 * ((3 / 4 : ℝ) ^ k) := by
      intro k _
      have h2k_pos : (0 : ℝ) < ((2 : ℝ) ^ k) := by positivity
      have hsub_dyad : dyadIco k ⊆ Finset.Icc 1 (2 ^ (k + 1)) := by
        intro n hn
        rcases Finset.mem_Ico.mp hn with ⟨hlo, hhi⟩
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        exact Finset.mem_Icc.mpr ⟨h1.trans hlo, hhi.le⟩
      have hpt : ∀ n ∈ dyadIco k,
          ((n.divisors.card : ℝ) ^ 2) / ((n : ℝ) ^ 2) ≤
            ((1 : ℝ) / ((2 : ℝ) ^ k)) * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) := by
        intro n hn
        have hlo : 2 ^ k ≤ n := (Finset.mem_Ico.mp hn).1
        have hn1 : 1 ≤ n := (Nat.one_le_pow k 2 (by decide)).trans hlo
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have h2k_le : ((2 : ℝ) ^ k) ≤ (n : ℝ) := by exact_mod_cast hlo
        rw [one_div_mul_eq_div, div_div, sq (n : ℝ)]
        exact div_le_div_of_nonneg_left (sq_nonneg _)
          (mul_pos hn_pos h2k_pos) (mul_le_mul_of_nonneg_left h2k_le hn_pos.le)
      have hlog_bound : 1 + Real.log ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (k : ℝ) + 2 := by
        have hcast_pow : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
        rw [hcast_pow, Real.log_pow]
        have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hk1_cast]
        have hnn_k1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hlog2_le_one hnn_k1]
      have hnn_log : 0 ≤ 1 + Real.log ((2 ^ (k + 1) : ℕ) : ℝ) := by
        have hge1 : (1 : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) :=
          Nat.one_le_cast.mpr (Nat.one_le_pow (k + 1) 2 (by decide))
        linarith [Real.log_nonneg hge1]
      calc
        (∑ n ∈ dyadIco k, ((n.divisors.card : ℝ) ^ 2) / ((n : ℝ) ^ 2))
            ≤ ∑ n ∈ dyadIco k,
                ((1 : ℝ) / ((2 : ℝ) ^ k)) * (((n.divisors.card : ℝ) ^ 2) / (n : ℝ)) :=
              Finset.sum_le_sum hpt
        _ = ((1 : ℝ) / ((2 : ℝ) ^ k)) *
              ∑ n ∈ dyadIco k, ((n.divisors.card : ℝ) ^ 2) / (n : ℝ) :=
              (Finset.mul_sum _ _ _).symm
        _ ≤ ((1 : ℝ) / ((2 : ℝ) ^ k)) *
              ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ (k + 1) : ℕ), ((n.divisors.card : ℝ) ^ 2) / (n : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_dyad fun _ _ _ => by positivity)
                (by positivity)
        _ ≤ ((1 : ℝ) / ((2 : ℝ) ^ k)) *
              (4 * (1 + Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) ^ 4) :=
              mul_le_mul_of_nonneg_left
                (sum_Icc_divisors_card_sq_div_le (Nat.one_le_pow (k + 1) 2 (by decide)))
                (by positivity)
        _ ≤ ((1 : ℝ) / ((2 : ℝ) ^ k)) * (4 * (((k : ℝ) + 2) ^ (4 : ℕ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn_log hlog_bound 4) (by norm_num))
                (by positivity)
        _ ≤ ((1 : ℝ) / ((2 : ℝ) ^ k)) * (4 * (400 * ((3 / 2 : ℝ) ^ k))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (pow_four_add_two_le_geom k) (by norm_num))
                (by positivity)
        _ = 1600 * ((3 / 4 : ℝ) ^ k) := by
              have hdiv_pow : ((3 / 2 : ℝ) ^ k) / ((2 : ℝ) ^ k) = (3 / 4 : ℝ) ^ k := by
                rw [← div_pow]; norm_num
              calc ((1 : ℝ) / ((2 : ℝ) ^ k)) * (4 * (400 * ((3 / 2 : ℝ) ^ k)))
                  = 1600 * (((3 / 2 : ℝ) ^ k) / ((2 : ℝ) ^ k)) := by ring
                _ = 1600 * ((3 / 4 : ℝ) ^ k) := by rw [hdiv_pow]
    have hgeom : (∑ k ∈ Finset.range (K + 1), (3 / 4 : ℝ) ^ k) ≤ 4 := by
      rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (K + 1) := by positivity
      have hrew : ((3 / 4 : ℝ) ^ (K + 1) - 1) / ((3 / 4 : ℝ) - 1) =
          4 - 4 * ((3 / 4 : ℝ) ^ (K + 1)) := by ring
      linarith
    calc
      (∑ n ∈ Finset.Icc 1 X, ((n.divisors.card : ℝ) ^ 2) / ((n : ℝ) ^ 2))
          ≤ ∑ n ∈ (Finset.range (K + 1)).biUnion dyadIco,
              ((n.divisors.card : ℝ) ^ 2) / ((n : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ k ∈ Finset.range (K + 1),
            ∑ n ∈ dyadIco k, ((n.divisors.card : ℝ) ^ 2) / ((n : ℝ) ^ 2) := Finset.sum_biUnion hdisj
      _ ≤ ∑ k ∈ Finset.range (K + 1), 1600 * ((3 / 4 : ℝ) ^ k) := Finset.sum_le_sum hper_dyad
      _ = 1600 * ∑ k ∈ Finset.range (K + 1), (3 / 4 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 1600 * 4 := mul_le_mul_of_nonneg_left hgeom (by norm_num)
      _ = 6400 := by norm_num

/-- Short-modulus weighted singular-series harmonic bound:
`∑_{e=1}^{E₀} oddSingularSeries e / e ≤ 6400 * (1 + log E₀)` for `1 ≤ E₀`. -/
theorem sum_Icc_oddSingularSeries_div_le {E₀ : ℕ} (hE₀ : 1 ≤ E₀) :
    (∑ e ∈ Finset.Icc 1 E₀, oddSingularSeries e / (e : ℝ)) ≤
      6400 * (1 + Real.log (E₀ : ℝ)) := by
  have h1 :
      (∑ e ∈ Finset.Icc 1 E₀, oddSingularSeries e / (e : ℝ)) =
        ∑ e ∈ Finset.Icc 1 E₀,
          ∑ g ∈ oddSqfreeDivisors e, (1 : ℝ) / ((e : ℝ) * (oddPhiTwo g : ℝ)) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    rw [oddSingularSeries_eq_sum_oddSqfreeDivisors he1, Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => by ring
  let G_set := (Finset.Icc 1 E₀).filter (fun g => g % 2 = 1 ∧ Squarefree g)
  have hswap :
      (∑ e ∈ Finset.Icc 1 E₀,
        ∑ g ∈ oddSqfreeDivisors e, (1 : ℝ) / ((e : ℝ) * (oddPhiTwo g : ℝ))) =
      ∑ g ∈ G_set,
        ∑ e ∈ (Finset.Icc 1 E₀).filter (fun e => g ∣ e),
          (1 : ℝ) / ((e : ℝ) * (oddPhiTwo g : ℝ)) := by
    have hper_e : ∀ e ∈ Finset.Icc 1 E₀,
        (∑ g ∈ oddSqfreeDivisors e, (1 : ℝ) / ((e : ℝ) * (oddPhiTwo g : ℝ))) =
        ∑ g ∈ G_set, if g ∣ e then (1 : ℝ) / ((e : ℝ) * (oddPhiTwo g : ℝ)) else 0 := by
      intro e he
      rcases Finset.mem_Icc.mp he with ⟨he1, heE⟩
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext g
      simp only [oddSqfreeDivisors, G_set, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hge, _⟩, hodd, hsq⟩
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hge he1, (Nat.le_of_dvd he1 hge).trans heE⟩, hodd, hsq⟩, hge⟩
      · rintro ⟨⟨_, hodd, hsq⟩, hge⟩
        exact ⟨⟨hge, by omega⟩, hodd, hsq⟩
    rw [Finset.sum_congr rfl hper_e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => (Finset.sum_filter _ _).symm
  have hper_g : ∀ g ∈ G_set,
      (∑ e ∈ (Finset.Icc 1 E₀).filter (fun e => g ∣ e),
        (1 : ℝ) / ((e : ℝ) * (oddPhiTwo g : ℝ))) ≤
      (((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2)) * (1 + Real.log (E₀ : ℝ)) := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hg_icc, hg_odd, hg_sq⟩
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp hg_icc).1
    have hmult_le :
        (∑ e ∈ (Finset.Icc 1 E₀).filter (fun e => g ∣ e),
          (1 : ℝ) / ((e : ℝ) * (oddPhiTwo g : ℝ))) ≤
        ((1 : ℝ) / ((g : ℝ) * (oddPhiTwo g : ℝ))) *
          ∑ q ∈ Finset.Icc 1 E₀, (1 : ℝ) / (q : ℝ) := by
      have hsub_img :
          (Finset.Icc 1 E₀).filter (fun e => g ∣ e) ⊆
            (Finset.Icc 1 E₀).image (fun q => g * q) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨he_icc, hge⟩
        rcases Finset.mem_Icc.mp he_icc with ⟨he1, heE⟩
        have hgq : g * (e / g) = e := Nat.mul_div_cancel' hge
        have hq1 : 1 ≤ e / g := Nat.div_pos (Nat.le_of_dvd he1 hge) hg1
        have hqE : e / g ≤ E₀ := (Nat.div_le_self e g).trans heE
        exact Finset.mem_image.mpr ⟨e / g, Finset.mem_Icc.mpr ⟨hq1, hqE⟩, hgq⟩
      have hinj : Set.InjOn (fun q : ℕ => g * q) (Finset.Icc 1 E₀ : Set ℕ) :=
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hg1 h
      calc
        (∑ e ∈ (Finset.Icc 1 E₀).filter (fun e => g ∣ e),
          (1 : ℝ) / ((e : ℝ) * (oddPhiTwo g : ℝ)))
            ≤ ∑ e ∈ (Finset.Icc 1 E₀).image (fun q => g * q),
                (1 : ℝ) / ((e : ℝ) * (oddPhiTwo g : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => by positivity
        _ = ∑ q ∈ Finset.Icc 1 E₀,
              (1 : ℝ) / (((g * q : ℕ) : ℝ) * (oddPhiTwo g : ℝ)) := Finset.sum_image hinj
        _ = ((1 : ℝ) / ((g : ℝ) * (oddPhiTwo g : ℝ))) *
              ∑ q ∈ Finset.Icc 1 E₀, (1 : ℝ) / (q : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              push_cast; ring
    have hphi_le :
        (1 : ℝ) / ((g : ℝ) * (oddPhiTwo g : ℝ)) ≤
          ((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2) := by
      have h := inv_oddPhiTwo_le_divisors_card_sq_div hg1 hg_odd hg_sq
      calc (1 : ℝ) / ((g : ℝ) * (oddPhiTwo g : ℝ))
          = ((1 : ℝ) / (g : ℝ)) * ((1 : ℝ) / (oddPhiTwo g : ℝ)) := by ring
        _ ≤ ((1 : ℝ) / (g : ℝ)) * (((g.divisors.card : ℝ) ^ 2) / (g : ℝ)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = ((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2) := by ring
    have hharm := harmonicSum_Icc_le_one_add_log hE₀
    have hharm_nn : (0 : ℝ) ≤ ∑ q ∈ Finset.Icc 1 E₀, (1 : ℝ) / (q : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    exact hmult_le.trans (mul_le_mul hphi_le hharm hharm_nn (by positivity))
  rw [h1, hswap]
  calc
    (∑ g ∈ G_set,
      ∑ e ∈ (Finset.Icc 1 E₀).filter (fun e => g ∣ e),
        (1 : ℝ) / ((e : ℝ) * (oddPhiTwo g : ℝ)))
        ≤ ∑ g ∈ G_set,
            (((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2)) * (1 + Real.log (E₀ : ℝ)) :=
          Finset.sum_le_sum hper_g
    _ = (∑ g ∈ G_set, ((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2)) *
          (1 + Real.log (E₀ : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ g ∈ Finset.Icc 1 E₀, ((g.divisors.card : ℝ) ^ 2) / ((g : ℝ) ^ 2)) *
          (1 + Real.log (E₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity)
            (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hE₀)))
    _ ≤ 6400 * (1 + Real.log (E₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (sum_Icc_divisors_card_sq_div_sq_le E₀)
            (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hE₀)))

/-- Exact parity split of an odd-restricted interval Liouville sum into two `d = 1` (`apIoc _ _ 1 0`)
unrestricted interval sums: `∑_{u ∈ Ioc A K, u odd} λ(u) = ∑_{u ∈ apIoc A K 1 0} λ(u) +
∑_{v ∈ apIoc (A/2) (K/2) 1 0} λ(v)`. -/
private lemma sum_odd_Ioc_liouville_eq_add_half (A K : ℕ) :
    (∑ u ∈ (Finset.Ioc A K).filter (fun u => u % 2 = 1), (liouvilleSign u : ℝ)) =
      (∑ u ∈ apIoc A K 1 0, (liouvilleSign u : ℝ)) +
        (∑ v ∈ apIoc (A / 2) (K / 2) 1 0, (liouvilleSign v : ℝ)) := by
  have hap1 : ∀ X Y : ℕ, apIoc X Y 1 0 = Finset.Ioc X Y := by
    intro X Y; ext u; simp [apIoc, Nat.mod_one]
  rw [hap1, hap1]
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc A K)
    (fun u => u % 2 = 1) (fun u => (liouvilleSign u : ℝ))).symm
  have heven :
      (∑ u ∈ (Finset.Ioc A K).filter (fun u => ¬(u % 2 = 1)), (liouvilleSign u : ℝ)) =
        -(∑ v ∈ Finset.Ioc (A / 2) (K / 2), (liouvilleSign v : ℝ)) := by
    have hbij :
        (∑ u ∈ (Finset.Ioc A K).filter (fun u => ¬(u % 2 = 1)), (liouvilleSign u : ℝ)) =
          ∑ v ∈ Finset.Ioc (A / 2) (K / 2), (liouvilleSign (2 * v) : ℝ) := by
      symm
      refine Finset.sum_bij (fun v _ => 2 * v) ?_ ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_Ioc.mp hv with ⟨hAv, hvK⟩
        have h1 : A < 2 * v := by
          have := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp hAv
          rwa [mul_comm] at this
        have h2 : 2 * v ≤ K := by
          have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hvK
          rwa [mul_comm] at this
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, by omega⟩
      · intro v₁ _ v₂ _ heq; change 2 * v₁ = 2 * v₂ at heq; omega
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_ioc, hu_ev⟩
        rcases Finset.mem_Ioc.mp hu_ioc with ⟨hAu, huK⟩
        have h2u : 2 * (u / 2) = u := by omega
        refine ⟨u / 2, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, h2u⟩
        · rw [Nat.div_lt_iff_lt_mul (by decide), mul_comm, h2u]; exact hAu
        · rw [Nat.le_div_iff_mul_le (by decide), mul_comm, h2u]; exact huK
      · intro _ _; rfl
    rw [hbij, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_pos : 0 < v := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hv).1
    have hmul : liouvilleSign (2 * v) = -liouvilleSign v := by
      rw [liouvilleSign_mul (by decide) (Nat.ne_of_gt hv_pos),
        liouvilleSign_prime Nat.prime_two, neg_one_mul]
    exact_mod_cast hmul
  linarith only [hpart, heven]

/-- **Finite-`N` Head-Plus-Tail Upper Bound on `|regimeIOneVarLiouvilleModel|`**:
Splits `b ∈ oddSqfreeDivisors m` (`Coprime b e`) at `B_cut`, applying factor-`1` monotone Abel
summation (`d = 1` of `M_BV`) on `b ≤ B_cut` and the trivial Ramanujan bound
`sum_Icc_divisors_card_sq_div_le` on `b > B_cut`. -/
theorem abs_regimeIOneVarLiouvilleModel_le_head_add_tail
    {C₂ C_BV : ℝ} (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV)
    {z E₀ N B_cut : ℕ} (hz3 : 3 ≤ z) (hE1 : 1 ≤ E₀) (hB1 : 1 ≤ B_cut) (hN1 : 1 ≤ N)
    {L_min : ℝ} (hL_pos : 0 < L_min)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hhead_bv : ∀ e ∈ smoothShortOddModuli z E₀, ∀ b : ℕ, 1 ≤ b → b ≤ B_cut →
      M_BV ((N + 2) / (e * b)) 1 ≤
        (C_BV * ((N + 2 : ℕ) : ℝ)) / (((e : ℝ) * (b : ℝ)) * L_min ^ 4)) :
    |regimeIOneVarLiouvilleModel C₂ z E₀ z N| ≤
      2 * C₂ * (6400 * (1 + Real.log (E₀ : ℝ))) *
        ((6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)) / (Real.log (z : ℝ) * L_min ^ 4)) +
          (((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)) *
            (4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 / (B_cut : ℝ))) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogD_pos : 0 < Real.log (z : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  let B_all := (Finset.Icc 1 (N + 2)).filter (fun b => b % 2 = 1 ∧ Squarefree b)
  let H_const : ℝ :=
    (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)) / (Real.log (z : ℝ) * L_min ^ 4)) +
    (((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)) *
      (4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 / (B_cut : ℝ))
  have hper_e : ∀ e ∈ smoothShortOddModuli z E₀,
      |∑ m ∈ (Finset.Ioc ((z + 2) / e) ((N + 2) / e)).filter (fun m => m % 2 = 1),
        (liouvilleSign m : ℝ) * localTwinWeight C₂ (e * m)| ≤
      2 * C₂ * (oddSingularSeries e / (e : ℝ)) * H_const := by
    intro e he
    have he_sub : e ∈ Finset.Icc 1 E₀ := (Finset.mem_filter.mp he).1
    rcases Finset.mem_Icc.mp he_sub with ⟨he1, _⟩
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
    let M_set := (Finset.Ioc ((z + 2) / e) ((N + 2) / e)).filter (fun m => m % 2 = 1)
    have hexpand_m :
        (∑ m ∈ M_set, (liouvilleSign m : ℝ) * localTwinWeight C₂ (e * m)) =
        2 * C₂ * oddSingularSeries e *
          ∑ b ∈ B_all.filter (fun b => Nat.Coprime b e),
            ((liouvilleSign b : ℝ) / (oddPhiTwo b : ℝ)) *
              ∑ u ∈ (Finset.Ioc ((z + 2) / (e * b)) ((N + 2) / (e * b))).filter
                  (fun u => u % 2 = 1),
                ((1 : ℝ) / Real.log ((e * b * u - 2 : ℕ) : ℝ)) * (liouvilleSign u : ℝ) := by
      have hpt_m : ∀ m ∈ M_set,
          (liouvilleSign m : ℝ) * localTwinWeight C₂ (e * m) =
          (2 * C₂ * oddSingularSeries e) *
            ∑ b ∈ B_all.filter (fun b => Nat.Coprime b e),
              if b ∣ m then
                (liouvilleSign m : ℝ) /
                  ((oddPhiTwo b : ℝ) * Real.log ((e * m - 2 : ℕ) : ℝ))
              else 0 := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hm_ioc, _⟩
        rcases Finset.mem_Ioc.mp hm_ioc with ⟨hzm, hmN⟩
        have hem_gt : z + 2 < e * m := by
          have := (Nat.div_lt_iff_lt_mul he1).mp hzm
          rwa [mul_comm] at this
        have hem_le : e * m ≤ N + 2 := by
          have := (Nat.le_div_iff_mul_le he1).mp hmN
          rwa [mul_comm] at this
        have hm1 : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hp
          · simp at hem_gt
          · exact hp
        have hltw : localTwinWeight C₂ (e * m) =
            2 * C₂ * oddSingularSeries (e * m) / Real.log ((e * m - 2 : ℕ) : ℝ) := by
          unfold localTwinWeight
          rw [ite_eq_right_iff.mpr (fun h => by omega)]
        rw [hltw, oddSingularSeries_mul_eq_mul_sum_coprime he1 hm1]
        have hset_b :
            (oddSqfreeDivisors m).filter (fun b => Nat.Coprime b e) =
              (B_all.filter (fun b => Nat.Coprime b e)).filter (fun b => b ∣ m) := by
          ext b
          simp only [oddSqfreeDivisors, B_all, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨⟨hbm, _⟩, hb_odd, hb_sq⟩, hcop⟩
            have hb1 : 1 ≤ b := Nat.pos_of_dvd_of_pos hbm hm1
            have hbN : b ≤ N + 2 :=
              (Nat.le_of_dvd hm1 hbm).trans ((Nat.le_mul_of_pos_left m he1).trans hem_le)
            exact ⟨⟨⟨⟨hb1, hbN⟩, hb_odd, hb_sq⟩, hcop⟩, hbm⟩
          · rintro ⟨⟨⟨_, hb_odd, hb_sq⟩, hcop⟩, hbm⟩
            exact ⟨⟨⟨hbm, by omega⟩, hb_odd, hb_sq⟩, hcop⟩
        rw [hset_b, Finset.sum_filter]
        have hpull :
            (liouvilleSign m : ℝ) *
              (2 * C₂ *
                (oddSingularSeries e *
                  ∑ b ∈ B_all.filter (fun b => Nat.Coprime b e),
                    if b ∣ m then (1 : ℝ) / (oddPhiTwo b : ℝ) else 0) /
                Real.log ((e * m - 2 : ℕ) : ℝ)) =
            (2 * C₂ * oddSingularSeries e) *
              (((liouvilleSign m : ℝ) / Real.log ((e * m - 2 : ℕ) : ℝ)) *
                ∑ b ∈ B_all.filter (fun b => Nat.Coprime b e),
                  if b ∣ m then (1 : ℝ) / (oddPhiTwo b : ℝ) else 0) := by ring
        rw [hpull, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hpt_m, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun b hb => ?_
      rcases Finset.mem_filter.mp hb with ⟨hb_all, _⟩
      rcases Finset.mem_filter.mp hb_all with ⟨hb_icc, hb_odd, _⟩
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb_icc).1
      have hquot := sum_odd_Ioc_dvd_eq_sum_odd_quotients (A := (z + 2) / e) (B := (N + 2) / e)
        hb1 hb_odd (fun m _ => (liouvilleSign m : ℝ) /
          ((oddPhiTwo b : ℝ) * Real.log ((e * m - 2 : ℕ) : ℝ)))
      dsimp [M_set]
      rw [hquot, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu_pos : 0 < u := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1
      have hmul_l : (liouvilleSign (b * u) : ℝ) = (liouvilleSign b : ℝ) * (liouvilleSign u : ℝ) := by
        exact_mod_cast liouvilleSign_mul (Nat.ne_of_gt hb1) (Nat.ne_of_gt hu_pos)
      rw [hmul_l, mul_assoc e b u]
      ring
    rw [hexpand_m]
    have hoss_nn : 0 ≤ oddSingularSeries e := by
      rw [oddSingularSeries_eq_sum_oddSqfreeDivisors he1]
      exact Finset.sum_nonneg fun _ _ => by positivity
    rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hC₂.le) hoss_nn)]
    let B_cop := B_all.filter (fun b => Nat.Coprime b e)
    let inner_b : ℕ → ℝ := fun b =>
      ((liouvilleSign b : ℝ) / (oddPhiTwo b : ℝ)) *
        ∑ u ∈ (Finset.Ioc ((z + 2) / (e * b)) ((N + 2) / (e * b))).filter (fun u => u % 2 = 1),
          ((1 : ℝ) / Real.log ((e * b * u - 2 : ℕ) : ℝ)) * (liouvilleSign u : ℝ)
    have hsplit_b := (Finset.sum_filter_add_sum_filter_not B_cop (fun b => b ≤ B_cut) inner_b).symm
    change (2 * C₂ * oddSingularSeries e) * |∑ b ∈ B_cop, inner_b b| ≤ _
    rw [hsplit_b]
    -- Head (`b ≤ B_cut`):
    have hhead_b :
        |∑ b ∈ B_cop.filter (fun b => b ≤ B_cut), inner_b b| ≤
          ((1 : ℝ) / (e : ℝ)) *
            (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)) / (Real.log (z : ℝ) * L_min ^ 4)) := by
      have hper_b_head : ∀ b ∈ B_cop.filter (fun b => b ≤ B_cut),
          |inner_b b| ≤
            (((b.divisors.card : ℝ) ^ 2) / ((b : ℝ) ^ 2)) *
              (((1 : ℝ) / (e : ℝ)) *
                ((2 * C_BV * ((N + 2 : ℕ) : ℝ)) / (Real.log (z : ℝ) * L_min ^ 4))) := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hb_cop, hb_leB⟩
        rcases Finset.mem_filter.mp hb_cop with ⟨hb_all, _⟩
        rcases Finset.mem_filter.mp hb_all with ⟨hb_icc, hb_odd, hb_sq⟩
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb_icc).1
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
        have heb1 : 1 ≤ e * b := Nat.mul_pos he1 hb1
        set U₁ := (z + 2) / (e * b)
        set U₂ := (N + 2) / (e * b)
        let T := (Finset.Ioc U₁ U₂).filter (fun u => u % 2 = 1)
        let w : ℕ → ℝ := fun u => (1 : ℝ) / Real.log ((e * b * u - 2 : ℕ) : ℝ)
        have hlog_u_lo : ∀ u : ℕ, U₁ < u → Real.log (z : ℝ) ≤ Real.log ((e * b * u - 2 : ℕ) : ℝ) := by
          intro u hu
          have hebu : z + 2 < e * b * u := by
            have := (Nat.div_lt_iff_lt_mul heb1).mp hu
            rwa [mul_comm] at this
          exact Real.log_le_log hz_pos (by exact_mod_cast (by omega : z ≤ e * b * u - 2))
        have hw_A1 : w (U₁ + 1) ≤ (1 : ℝ) / Real.log (z : ℝ) :=
          one_div_le_one_div_of_le hlogD_pos (hlog_u_lo (U₁ + 1) (Nat.lt_succ_self U₁))
        have hMU2_nn : 0 ≤ 2 * M_BV U₂ 1 := mul_nonneg zero_le_two (hM_nn U₂ 1)
        have habel :
            |∑ u ∈ T, w u * (liouvilleSign u : ℝ)| ≤ w (U₁ + 1) * (2 * M_BV U₂ 1) := by
          refine abs_sum_subset_Ioc_antitone_mul_le T (Finset.filter_subset _ _) w
            (fun u => (liouvilleSign u : ℝ)) ?_ hMU2_nn ?_ ?_ ?_
          · have := hlog_u_lo (U₁ + 1) (Nat.lt_succ_self U₁)
            exact div_nonneg zero_le_one (by linarith)
          · intro u hu
            have := hlog_u_lo u (Finset.mem_Ioc.mp hu).1
            exact div_nonneg zero_le_one (by linarith)
          · intro u hu_gt _
            have h1 := hlog_u_lo u hu_gt
            have hebu : z + 2 < e * b * u := by
              have := (Nat.div_lt_iff_lt_mul heb1).mp hu_gt
              rwa [mul_comm] at this
            have hebu_pos : (0 : ℝ) < ((e * b * u - 2 : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (by omega)
            have hle_u : ((e * b * u - 2 : ℕ) : ℝ) ≤ ((e * b * (u + 1) - 2 : ℕ) : ℝ) := by
              exact_mod_cast (show e * b * u - 2 ≤ e * b * (u + 1) - 2 by
                have : e * b * u ≤ e * b * (u + 1) := Nat.mul_le_mul_left _ (Nat.le_succ u)
                omega)
            exact one_div_le_one_div_of_le (by linarith) (Real.log_le_log hebu_pos hle_u)
          · intro K hK
            rcases Finset.mem_Ioc.mp hK with ⟨_, hKU2⟩
            have hfilt_eq : T.filter (· ≤ K) = (Finset.Ioc U₁ K).filter (fun u => u % 2 = 1) := by
              ext u
              simp only [T, Finset.mem_filter, Finset.mem_Ioc]
              constructor
              · rintro ⟨⟨⟨h1, _⟩, hodd⟩, h2⟩; exact ⟨⟨h1, h2⟩, hodd⟩
              · rintro ⟨⟨h1, h2⟩, hodd⟩; exact ⟨⟨⟨h1, h2.trans hKU2⟩, hodd⟩, h2⟩
            rw [hfilt_eq, sum_odd_Ioc_liouville_eq_add_half]
            have hpart1 : |∑ u ∈ apIoc U₁ K 1 0, (liouvilleSign u : ℝ)| ≤ M_BV U₂ 1 :=
              hM_ap U₂ U₁ 1 0 le_rfl K hK
            have hpart2 : |∑ v ∈ apIoc (U₁ / 2) (K / 2) 1 0, (liouvilleSign v : ℝ)| ≤ M_BV U₂ 1 := by
              by_cases hlt2 : U₁ / 2 < K / 2
              · have hK2_le : K / 2 ≤ U₂ := (Nat.div_le_self K 2).trans hKU2
                exact hM_ap U₂ (U₁ / 2) 1 0 le_rfl (K / 2) (Finset.mem_Ioc.mpr ⟨hlt2, hK2_le⟩)
              · have hge2 : K / 2 ≤ U₁ / 2 := Nat.le_of_not_lt hlt2
                have hemp : apIoc (U₁ / 2) (K / 2) 1 0 = ∅ := by
                  ext v; simp only [apIoc, Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty,
                    iff_false, not_and]; intro hv; exact absurd (hv.1.trans_le (hv.2.trans hge2)) (lt_irrefl _)
                rw [hemp, Finset.sum_empty, abs_zero]
                exact hM_nn U₂ 1
            calc
              |(∑ u ∈ apIoc U₁ K 1 0, (liouvilleSign u : ℝ)) +
                  (∑ v ∈ apIoc (U₁ / 2) (K / 2) 1 0, (liouvilleSign v : ℝ))|
                  ≤ |∑ u ∈ apIoc U₁ K 1 0, (liouvilleSign u : ℝ)| +
                      |∑ v ∈ apIoc (U₁ / 2) (K / 2) 1 0, (liouvilleSign v : ℝ)| := abs_add_le _ _
              _ ≤ M_BV U₂ 1 + M_BV U₂ 1 := add_le_add hpart1 hpart2
              _ = 2 * M_BV U₂ 1 := by ring
        have hM_eval := hhead_bv e he b hb1 hb_leB
        have habs_lb : |(liouvilleSign b : ℝ) / (oddPhiTwo b : ℝ)| ≤
            ((b.divisors.card : ℝ) ^ 2) / (b : ℝ) := by
          have h1 : |(liouvilleSign b : ℝ)| = 1 := by
            unfold liouvilleSign; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
          rw [abs_div, h1, abs_of_pos (Nat.cast_pos.mpr (oddPhiTwo_pos b))]
          exact inv_oddPhiTwo_le_divisors_card_sq_div hb1 hb_odd hb_sq
        have hwA_nn : 0 ≤ w (U₁ + 1) :=
          div_nonneg zero_le_one (by linarith [hlog_u_lo (U₁ + 1) (Nat.lt_succ_self U₁)])
        dsimp [inner_b]
        rw [abs_mul]
        calc
          |(liouvilleSign b : ℝ) / (oddPhiTwo b : ℝ)| *
              |∑ u ∈ T, w u * (liouvilleSign u : ℝ)|
              ≤ (((b.divisors.card : ℝ) ^ 2) / (b : ℝ)) *
                  (((1 : ℝ) / Real.log (z : ℝ)) *
                    (2 * ((C_BV * ((N + 2 : ℕ) : ℝ)) /
                      (((e : ℝ) * (b : ℝ)) * L_min ^ 4)))) := by
                refine mul_le_mul habs_lb ?_ (abs_nonneg _) (by positivity)
                exact habel.trans (mul_le_mul hw_A1
                  (mul_le_mul_of_nonneg_left hM_eval zero_le_two)
                  hMU2_nn (by positivity))
          _ = (((b.divisors.card : ℝ) ^ 2) / ((b : ℝ) ^ 2)) *
                (((1 : ℝ) / (e : ℝ)) *
                  ((2 * C_BV * ((N + 2 : ℕ) : ℝ)) / (Real.log (z : ℝ) * L_min ^ 4))) := by ring
      have hsub_Bcut : B_cop.filter (fun b => b ≤ B_cut) ⊆ Finset.Icc 1 B_cut := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hb_cop, hle⟩
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hb_cop).1).1).1
        exact Finset.mem_Icc.mpr ⟨hb1, hle⟩
      calc
        |∑ b ∈ B_cop.filter (fun b => b ≤ B_cut), inner_b b|
            ≤ ∑ b ∈ B_cop.filter (fun b => b ≤ B_cut), |inner_b b| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ B_cop.filter (fun b => b ≤ B_cut),
              (((b.divisors.card : ℝ) ^ 2) / ((b : ℝ) ^ 2)) *
                (((1 : ℝ) / (e : ℝ)) *
                  ((2 * C_BV * ((N + 2 : ℕ) : ℝ)) / (Real.log (z : ℝ) * L_min ^ 4))) :=
              Finset.sum_le_sum hper_b_head
        _ = (∑ b ∈ B_cop.filter (fun b => b ≤ B_cut),
              ((b.divisors.card : ℝ) ^ 2) / ((b : ℝ) ^ 2)) *
              (((1 : ℝ) / (e : ℝ)) *
                ((2 * C_BV * ((N + 2 : ℕ) : ℝ)) / (Real.log (z : ℝ) * L_min ^ 4))) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ 6400 *
              (((1 : ℝ) / (e : ℝ)) *
                ((2 * C_BV * ((N + 2 : ℕ) : ℝ)) / (Real.log (z : ℝ) * L_min ^ 4))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_Bcut
                fun _ _ _ => by positivity).trans (sum_Icc_divisors_card_sq_div_sq_le B_cut)
        _ = ((1 : ℝ) / (e : ℝ)) *
              (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)) / (Real.log (z : ℝ) * L_min ^ 4)) := by ring
    -- Tail (`b > B_cut`):
    have htail_b :
        |∑ b ∈ B_cop.filter (fun b => ¬(b ≤ B_cut)), inner_b b| ≤
          ((1 : ℝ) / (e : ℝ)) *
            ((((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)) *
              (4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 / (B_cut : ℝ))) := by
      have hper_b_tail : ∀ b ∈ B_cop.filter (fun b => ¬(b ≤ B_cut)),
          |inner_b b| ≤
            (((b.divisors.card : ℝ) ^ 2) / (b : ℝ)) *
              (((1 : ℝ) / (e : ℝ)) *
                (((N + 2 : ℕ) : ℝ) / (Real.log (z : ℝ) * (B_cut : ℝ)))) := by
        intro b hb
        rcases Finset.mem_filter.mp hb with ⟨hb_cop, hgtB⟩
        rcases Finset.mem_filter.mp hb_cop with ⟨hb_all, _⟩
        rcases Finset.mem_filter.mp hb_all with ⟨hb_icc, hb_odd, hb_sq⟩
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb_icc).1
        have hB_lt_b : (B_cut : ℝ) ≤ (b : ℝ) :=
          Nat.cast_le.mpr (Nat.le_of_lt (Nat.lt_of_not_le hgtB))
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
        have hB_pos : (0 : ℝ) < (B_cut : ℝ) := Nat.cast_pos.mpr hB1
        have heb1 : 1 ≤ e * b := Nat.mul_pos he1 hb1
        set U₁ := (z + 2) / (e * b)
        set U₂ := (N + 2) / (e * b)
        let T := (Finset.Ioc U₁ U₂).filter (fun u => u % 2 = 1)
        have hT_card : (T.card : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / ((e : ℝ) * (b : ℝ)) := by
          have hsub_u : T ⊆ Finset.Icc 1 U₂ := by
            intro u hu
            rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1 with ⟨hgt, hle⟩
            exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.zero_lt_of_lt hgt), hle⟩
          calc (T.card : ℝ)
              ≤ ((Finset.Icc 1 U₂).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub_u)
            _ = (U₂ : ℝ) := by simp
            _ ≤ ((N + 2 : ℕ) : ℝ) / ((e * b : ℕ) : ℝ) := Nat.cast_div_le
            _ = ((N + 2 : ℕ) : ℝ) / ((e : ℝ) * (b : ℝ)) := by push_cast; rfl
        have hT_sum :
            |∑ u ∈ T, ((1 : ℝ) / Real.log ((e * b * u - 2 : ℕ) : ℝ)) * (liouvilleSign u : ℝ)| ≤
              (((N + 2 : ℕ) : ℝ) / ((e : ℝ) * (B_cut : ℝ))) / Real.log (z : ℝ) := by
          have hpt_u : ∀ u ∈ T,
              |((1 : ℝ) / Real.log ((e * b * u - 2 : ℕ) : ℝ)) * (liouvilleSign u : ℝ)| ≤
                (1 : ℝ) / Real.log (z : ℝ) := by
            intro u hu
            have hu_gt : U₁ < u := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1
            have hebu : z + 2 < e * b * u := by
              have := (Nat.div_lt_iff_lt_mul heb1).mp hu_gt
              rwa [mul_comm] at this
            have hlog_le : Real.log (z : ℝ) ≤ Real.log ((e * b * u - 2 : ℕ) : ℝ) :=
              Real.log_le_log hz_pos (by exact_mod_cast (by omega : z ≤ e * b * u - 2))
            have h1 : |(liouvilleSign u : ℝ)| = 1 := by
              unfold liouvilleSign; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
            rw [abs_mul, h1, mul_one, abs_of_nonneg (div_nonneg zero_le_one (by linarith))]
            exact one_div_le_one_div_of_le hlogD_pos hlog_le
          have hb_inv : ((N + 2 : ℕ) : ℝ) / ((e : ℝ) * (b : ℝ)) ≤
              ((N + 2 : ℕ) : ℝ) / ((e : ℝ) * (B_cut : ℝ)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _)
              (mul_pos he_pos hB_pos) (mul_le_mul_of_nonneg_left hB_lt_b he_pos.le)
          calc
            |∑ u ∈ T, ((1 : ℝ) / Real.log ((e * b * u - 2 : ℕ) : ℝ)) * (liouvilleSign u : ℝ)|
                ≤ ∑ u ∈ T, |((1 : ℝ) / Real.log ((e * b * u - 2 : ℕ) : ℝ)) * (liouvilleSign u : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u ∈ T, (1 : ℝ) / Real.log (z : ℝ) := Finset.sum_le_sum hpt_u
            _ = (T.card : ℝ) * ((1 : ℝ) / Real.log (z : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (((N + 2 : ℕ) : ℝ) / ((e : ℝ) * (B_cut : ℝ))) * ((1 : ℝ) / Real.log (z : ℝ)) :=
                mul_le_mul_of_nonneg_right (hT_card.trans hb_inv) (by positivity)
            _ = (((N + 2 : ℕ) : ℝ) / ((e : ℝ) * (B_cut : ℝ))) / Real.log (z : ℝ) := by ring
        have habs_lb : |(liouvilleSign b : ℝ) / (oddPhiTwo b : ℝ)| ≤
            ((b.divisors.card : ℝ) ^ 2) / (b : ℝ) := by
          have h1 : |(liouvilleSign b : ℝ)| = 1 := by
            unfold liouvilleSign; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
          rw [abs_div, h1, abs_of_pos (Nat.cast_pos.mpr (oddPhiTwo_pos b))]
          exact inv_oddPhiTwo_le_divisors_card_sq_div hb1 hb_odd hb_sq
        dsimp [inner_b]
        rw [abs_mul]
        calc
          |(liouvilleSign b : ℝ) / (oddPhiTwo b : ℝ)| *
              |∑ u ∈ T, ((1 : ℝ) / Real.log ((e * b * u - 2 : ℕ) : ℝ)) * (liouvilleSign u : ℝ)|
              ≤ (((b.divisors.card : ℝ) ^ 2) / (b : ℝ)) *
                  ((((N + 2 : ℕ) : ℝ) / ((e : ℝ) * (B_cut : ℝ))) / Real.log (z : ℝ)) :=
                mul_le_mul habs_lb hT_sum (abs_nonneg _) (by positivity)
          _ = (((b.divisors.card : ℝ) ^ 2) / (b : ℝ)) *
                (((1 : ℝ) / (e : ℝ)) *
                  (((N + 2 : ℕ) : ℝ) / (Real.log (z : ℝ) * (B_cut : ℝ)))) := by ring
      have hsub_all : B_cop.filter (fun b => ¬(b ≤ B_cut)) ⊆ Finset.Icc 1 (N + 2) := by
        intro b hb
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).1
      calc
        |∑ b ∈ B_cop.filter (fun b => ¬(b ≤ B_cut)), inner_b b|
            ≤ ∑ b ∈ B_cop.filter (fun b => ¬(b ≤ B_cut)), |inner_b b| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ B_cop.filter (fun b => ¬(b ≤ B_cut)),
              (((b.divisors.card : ℝ) ^ 2) / (b : ℝ)) *
                (((1 : ℝ) / (e : ℝ)) *
                  (((N + 2 : ℕ) : ℝ) / (Real.log (z : ℝ) * (B_cut : ℝ)))) :=
              Finset.sum_le_sum hper_b_tail
        _ = (∑ b ∈ B_cop.filter (fun b => ¬(b ≤ B_cut)),
              ((b.divisors.card : ℝ) ^ 2) / (b : ℝ)) *
              (((1 : ℝ) / (e : ℝ)) *
                (((N + 2 : ℕ) : ℝ) / (Real.log (z : ℝ) * (B_cut : ℝ)))) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ (4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4) *
              (((1 : ℝ) / (e : ℝ)) *
                (((N + 2 : ℕ) : ℝ) / (Real.log (z : ℝ) * (B_cut : ℝ)))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_all
                fun _ _ _ => by positivity).trans (sum_Icc_divisors_card_sq_div_le (by omega))
        _ = ((1 : ℝ) / (e : ℝ)) *
              ((((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)) *
                (4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 / (B_cut : ℝ))) := by ring
    have hcomb_b := (abs_add_le _ _).trans (add_le_add hhead_b htail_b)
    calc
      (2 * C₂ * oddSingularSeries e) *
          |(∑ b ∈ B_cop.filter (fun b => b ≤ B_cut), inner_b b) +
            (∑ b ∈ B_cop.filter (fun b => ¬(b ≤ B_cut)), inner_b b)|
          ≤ (2 * C₂ * oddSingularSeries e) * (((1 : ℝ) / (e : ℝ)) * H_const) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg zero_le_two hC₂.le) hoss_nn)
            dsimp [H_const]; linarith only [hcomb_b]
      _ = 2 * C₂ * (oddSingularSeries e / (e : ℝ)) * H_const := by ring
  have hH_nn : 0 ≤ H_const := by dsimp [H_const]; positivity
  unfold regimeIOneVarLiouvilleModel
  have hsub_e : smoothShortOddModuli z E₀ ⊆ Finset.Icc 1 E₀ := Finset.filter_subset _ _
  have hoss_e_nn : ∀ e ∈ Finset.Icc 1 E₀, 0 ≤ oddSingularSeries e / (e : ℝ) := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hnn : 0 ≤ oddSingularSeries e := by
      rw [oddSingularSeries_eq_sum_oddSqfreeDivisors he1]
      exact Finset.sum_nonneg fun _ _ => by positivity
    exact div_nonneg hnn (Nat.cast_nonneg _)
  calc
    |∑ e ∈ smoothShortOddModuli z E₀,
        ∑ m ∈ (Finset.Ioc ((z + 2) / e) ((N + 2) / e)).filter (fun m => m % 2 = 1),
          (liouvilleSign m : ℝ) * localTwinWeight C₂ (e * m)|
        ≤ ∑ e ∈ smoothShortOddModuli z E₀,
            |∑ m ∈ (Finset.Ioc ((z + 2) / e) ((N + 2) / e)).filter (fun m => m % 2 = 1),
              (liouvilleSign m : ℝ) * localTwinWeight C₂ (e * m)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ smoothShortOddModuli z E₀,
          2 * C₂ * (oddSingularSeries e / (e : ℝ)) * H_const := Finset.sum_le_sum hper_e
    _ = 2 * C₂ * (∑ e ∈ smoothShortOddModuli z E₀, oddSingularSeries e / (e : ℝ)) * H_const := by
          rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ 2 * C₂ * (∑ e ∈ Finset.Icc 1 E₀, oddSingularSeries e / (e : ℝ)) * H_const :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun e he _ => hoss_e_nn e he)
              (by positivity))
            hH_nn
    _ ≤ 2 * C₂ * (6400 * (1 + Real.log (E₀ : ℝ))) * H_const :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_Icc_oddSingularSeries_div_le hE1) (by positivity))
            hH_nn

/-- **Unconditional Discharge of `regimeIOneVarLiouvilleModel` (`O(N / (log N)^4) = o(W)`) Purely
From the `d = 1` Specialization of `hbv_liouville`**:
Requires **zero extra hypotheses** beyond `hbv_liouville` (`M_BV X 1 ≤ C_BV X / (log X)^4`). -/
theorem eventually_abs_regimeIOneVarLiouvilleModel_lt_twinSieveScale
    {C₂ C_BV ε₀ : ℝ} (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hε₀ : 0 < ε₀)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) :
    ∀ᶠ N : ℕ in Filter.atTop,
      |regimeIOneVarLiouvilleModel C₂
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N| < ε₀ * twinSieveScale C₂ N := by
  rcases Filter.eventually_atTop.mp hbv_liouville with ⟨X₀, hX₀_bv⟩
  have hM1_bound : ∀ X : ℕ, max 2 X₀ ≤ X →
      M_BV X 1 ≤ C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 := by
    intro X hX
    have hX1 : 1 ≤ X := by omega
    have h1_mem : 1 ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX1⟩, by simpa using hX1⟩
    calc M_BV X 1
        ≤ ∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d :=
          Finset.single_le_sum (fun d _ => hM_nn X d) h1_mem
      _ ≤ C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4 := hX₀_bv X (le_of_max_le_right hX)
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr25 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hr65 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (65 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 65 / 100)).comp tendsto_natCast_atTop_atTop
  have hlog_inf : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htail_tend : Filter.Tendsto
      (fun x : ℝ => (1 + Real.log x) ^ (7 : ℕ) / x ^ (1 / 4 : ℝ))
      Filter.atTop (nhds 0) := by
    have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 28)).tendsto_div_nhds_zero
    have h1 : Filter.Tendsto (fun x : ℝ => (2 * Real.log x) / x ^ (1 / 28 : ℝ))
        Filter.atTop (nhds 0) := by
      have h2 := ho.const_mul (2 : ℝ)
      rw [mul_zero] at h2
      exact h2.congr (fun x => mul_div_assoc' 2 (Real.log x) _)
    have h7 := h1.pow 7
    simp only [zero_pow (by norm_num : 7 ≠ 0)] at h7
    refine squeeze_zero_norm' ?_ h7
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
    rw [Real.norm_of_nonneg (by positivity), div_pow,
      ← Real.rpow_natCast (x ^ (1 / 28 : ℝ)) 7, ← Real.rpow_mul hx_pos.le]
    have hexp : (1 / 28 : ℝ) * (7 : ℕ) = 1 / 4 := by norm_num
    rw [hexp]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) 7) (by positivity)
  have hev_tail_small : ∀ᶠ N : ℕ in Filter.atTop,
      (2000000 : ℝ) *
        ((1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ (7 : ℕ) / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) <
        ε₀ / 2 := by
    have hsh : Filter.Tendsto (fun N : ℕ => ((N + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)
    have hlt := (htail_tend.comp hsh).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < (ε₀ / 2) / (2000000 : ℝ)))
    filter_upwards [hlt] with N hN
    dsimp only [Function.comp_apply] at hN
    linarith
  have hev_head_small : ∀ᶠ N : ℕ in Filter.atTop,
      ((30000000000 : ℝ) * (C_BV + 1)) / (Real.log (N : ℝ)) ^ 2 < ε₀ / 2 := by
    have hsq : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog_inf
    filter_upwards [hsq.eventually_gt_atTop (((30000000000 : ℝ) * (C_BV + 1)) / (ε₀ / 2)),
      hlog_inf.eventually_gt_atTop 1] with N hN _
    have hpos : 0 < (Real.log (N : ℝ)) ^ 2 := by positivity
    rw [div_lt_iff₀ hpos]
    have h1 := (div_lt_iff₀ (by positivity : 0 < ε₀ / 2)).mp hN
    linarith
  filter_upwards [Filter.eventually_ge_atTop 16,
    hr27.eventually_ge_atTop 8,
    hr25.eventually_ge_atTop 4,
    hr65.eventually_ge_atTop (2 * ((max 2 X₀ : ℕ) : ℝ) + 4),
    hlog_inf.eventually_ge_atTop 20,
    hev_tail_small, hev_head_small] with
    N hN16 hz_ge8 hB_ge4 hU_geX0 hlog_ge20 htail_lt hhead_lt
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (10 / 100) N
  set B_cut := ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hN16_r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hz3 : 3 ≤ z := by have : 8 ≤ z := Nat.le_floor hz_ge8; omega
  have hE1 : 1 ≤ E₀ := one_le_R_scale (10 / 100) N
  have hE_le : (E₀ : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) := by
    unfold E₀ R_scale
    rw [Nat.cast_max]
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) :=
      Real.one_le_rpow hN1_r (by norm_num)
    exact max_le (by simpa using h1_le) (Nat.floor_le (by positivity))
  have hB1 : 1 ≤ B_cut := by have : 4 ≤ B_cut := Nat.le_floor hB_ge4; omega
  have hB_le : (B_cut : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hlog2_le_one : Real.log (2 : ℝ) ≤ 1 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hN2_le_2N : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
  have hB_lo : (1 / 2 : ℝ) * ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (B_cut : ℝ) := by
    have h1 : (N : ℝ) ^ (1 / 4 : ℝ) - 1 < (B_cut : ℝ) := Nat.sub_one_lt_floor _
    have h2_14 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 / 2 := by
      have : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (3 / 2 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul zero_le_two]
        norm_num
      by_contra hnot
      have hgt : (3 / 2 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := lt_of_not_ge hnot
      have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
      linarith
    have hr_N2 : ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      calc ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
          ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hN2_le_2N (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            Real.mul_rpow zero_le_two hN_pos.le
        _ ≤ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h2_14 (by positivity)
    linarith
  have hlogD_lo : (1 / 5 : ℝ) * Real.log (N : ℝ) ≤ Real.log (z : ℝ) := by
    have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
      have := Nat.sub_one_lt_floor ((N : ℝ) ^ (27 / 100 : ℝ))
      linarith
    have h1 := Real.log_le_log (by positivity) hz_lo
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN_pos,
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h1
    linarith [hlog2_le_one, hlog_ge20, h1]
  have hL_pos : 0 < (1 / 2 : ℝ) * Real.log (N : ℝ) := by linarith
  have hhead_bv : ∀ e ∈ smoothShortOddModuli z E₀, ∀ b : ℕ, 1 ≤ b → b ≤ B_cut →
      M_BV ((N + 2) / (e * b)) 1 ≤
        (C_BV * ((N + 2 : ℕ) : ℝ)) /
          (((e : ℝ) * (b : ℝ)) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4) := by
    intro e he b hb1 hb_leB
    have he_icc := (Finset.mem_filter.mp he).1
    rcases Finset.mem_Icc.mp he_icc with ⟨he1, heE⟩
    set U₂ := (N + 2) / (e * b)
    have heb1 : 1 ≤ e * b := Nat.mul_pos he1 hb1
    have heb_pos : (0 : ℝ) < ((e * b : ℕ) : ℝ) := Nat.cast_pos.mpr heb1
    have heb_rpow : ((e * b : ℕ) : ℝ) ≤ (N : ℝ) ^ (35 / 100 : ℝ) := by
      push_cast
      calc (e : ℝ) * (b : ℝ)
          ≤ (E₀ : ℝ) * (B_cut : ℝ) :=
            mul_le_mul (Nat.cast_le.mpr heE) (Nat.cast_le.mpr hb_leB)
              (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ ≤ (N : ℝ) ^ (10 / 100 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul hE_le hB_le (by positivity) (by positivity)
        _ = (N : ℝ) ^ (35 / 100 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hU2_le : (U₂ : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / ((e * b : ℕ) : ℝ) := Nat.cast_div_le
    have hU2_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (65 / 100 : ℝ) ≤ (U₂ : ℝ) := by
      have h1 : (N + 2 : ℕ) < (e * b) * (U₂ + 1) := Nat.lt_mul_div_succ (N + 2) heb1
      have h2 : ((N + 2 : ℕ) : ℝ) < ((U₂ : ℝ) + 1) * ((e * b : ℕ) : ℝ) := by
        have h2' : ((N + 2 : ℕ) : ℝ) < ((e * b : ℕ) : ℝ) * ((U₂ : ℝ) + 1) := by exact_mod_cast h1
        linarith
      have h3 : ((N + 2 : ℕ) : ℝ) / ((e * b : ℕ) : ℝ) - 1 < (U₂ : ℝ) := by
        have := (div_lt_iff₀ heb_pos).mpr h2; linarith
      have h4 : (N : ℝ) ^ (65 / 100 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / ((e * b : ℕ) : ℝ) := by
        rw [le_div_iff₀ heb_pos]
        calc (N : ℝ) ^ (65 / 100 : ℝ) * ((e * b : ℕ) : ℝ)
            ≤ (N : ℝ) ^ (65 / 100 : ℝ) * (N : ℝ) ^ (35 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left heb_rpow (by positivity)
          _ = (N : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
          _ ≤ ((N + 2 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hU2_ge_X0 : max 2 X₀ ≤ U₂ := by
      have : ((max 2 X₀ : ℕ) : ℝ) ≤ (U₂ : ℝ) := by linarith
      exact_mod_cast this
    have hlogU2_lo : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (U₂ : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hU2_lo
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN_pos,
        show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h1
      linarith [hlog2_le_one, hlog_ge20, h1]
    have h1 := hM1_bound U₂ hU2_ge_X0
    have hlog_pow : ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4 ≤ (Real.log (U₂ : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hL_pos.le hlogU2_lo 4
    calc M_BV U₂ 1
        ≤ C_BV * (U₂ : ℝ) / (Real.log (U₂ : ℝ)) ^ 4 := h1
      _ ≤ C_BV * (((N + 2 : ℕ) : ℝ) / ((e * b : ℕ) : ℝ)) /
            ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hU2_le hCBV)
            (by positivity) hlog_pow
      _ = (C_BV * ((N + 2 : ℕ) : ℝ)) /
            (((e : ℝ) * (b : ℝ)) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4) := by
          push_cast; ring
  have hmain := abs_regimeIOneVarLiouvilleModel_le_head_add_tail hC₂ hCBV
    hz3 hE1 hB1 (by omega : 1 ≤ N) hL_pos M_BV hM_nn hM_ap hhead_bv
  have h1logE_le : 1 + Real.log (E₀ : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hEN : (E₀ : ℝ) ≤ (N : ℝ) :=
      (hE_le.trans (Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num : (10 / 100 : ℝ) ≤ 1))).trans_eq
        (Real.rpow_one (N : ℝ))
    have := Real.log_le_log (Nat.cast_pos.mpr hE1) hEN
    linarith
  have hlogN_le_1logN2 : Real.log (N : ℝ) ≤ 1 + Real.log ((N + 2 : ℕ) : ℝ) := by
    have hle : (N : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right N 2)
    have := Real.log_le_log hN_pos hle
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hhead_dom :
      2 * C₂ * (6400 * (1 + Real.log (E₀ : ℝ))) *
          (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)) /
            (Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4)) <
        (ε₀ / 2) * twinSieveScale C₂ N := by
    unfold twinSieveScale
    have hden_lo :
        (1 / 80 : ℝ) * (Real.log (N : ℝ)) ^ 5 ≤
          Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4 := by
      calc (1 / 80 : ℝ) * (Real.log (N : ℝ)) ^ 5
          = ((1 / 5 : ℝ) * Real.log (N : ℝ)) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4 := by ring
        _ ≤ Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4 :=
            mul_le_mul_of_nonneg_right hlogD_lo (by positivity)
    have hnum_le :
        (6400 * (1 + Real.log (E₀ : ℝ))) * (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ))) ≤
          (327680000 * (C_BV + 1)) * (N : ℝ) * Real.log (N : ℝ) := by
      calc (6400 * (1 + Real.log (E₀ : ℝ))) * (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)))
          ≤ (6400 * (2 * Real.log (N : ℝ))) * (6400 * (2 * (C_BV + 1) * (2 * (N : ℝ)))) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left h1logE_le (by norm_num))
              (mul_le_mul_of_nonneg_left
                (mul_le_mul (by linarith) hN2_le_2N (Nat.cast_nonneg _) (by positivity))
                (by norm_num))
              (by positivity) (by positivity)
        _ = (327680000 * (C_BV + 1)) * (N : ℝ) * Real.log (N : ℝ) := by ring
    have hfrac_le :
        (6400 * (1 + Real.log (E₀ : ℝ))) *
            (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)) /
              (Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4)) ≤
          (((30000000000 : ℝ) * (C_BV + 1)) / (Real.log (N : ℝ)) ^ 2) *
            ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
      have hconst : (80 * 327680000 : ℝ) ≤ (30000000000 : ℝ) := by norm_num
      have hdiv_eq :
          ((327680000 * (C_BV + 1)) * (N : ℝ) * Real.log (N : ℝ)) /
            ((1 / 80 : ℝ) * (Real.log (N : ℝ)) ^ 5) =
          (((80 * 327680000) * (C_BV + 1)) / (Real.log (N : ℝ)) ^ 2) *
            ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
        have hpow5 : (Real.log (N : ℝ)) ^ 5 =
            Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by ring
        rw [hpow5]
        field_simp [hlogN_pos.ne']
      calc
        (6400 * (1 + Real.log (E₀ : ℝ))) *
            (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)) /
              (Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4))
            = ((6400 * (1 + Real.log (E₀ : ℝ))) * (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)))) /
                (Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4) := by ring
        _ ≤ ((327680000 * (C_BV + 1)) * (N : ℝ) * Real.log (N : ℝ)) /
              ((1 / 80 : ℝ) * (Real.log (N : ℝ)) ^ 5) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_lo
        _ = (((80 * 327680000) * (C_BV + 1)) / (Real.log (N : ℝ)) ^ 2) *
              ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := hdiv_eq
        _ ≤ (((30000000000 : ℝ) * (C_BV + 1)) / (Real.log (N : ℝ)) ^ 2) *
              ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
            refine mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity))
              (by positivity)
    calc
      2 * C₂ * (6400 * (1 + Real.log (E₀ : ℝ))) *
          (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)) /
            (Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4))
          = (2 * C₂) * ((6400 * (1 + Real.log (E₀ : ℝ))) *
              (6400 * (2 * C_BV * ((N + 2 : ℕ) : ℝ)) /
                (Real.log (z : ℝ) * ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 4))) := by ring
      _ ≤ (2 * C₂) * ((((30000000000 : ℝ) * (C_BV + 1)) / (Real.log (N : ℝ)) ^ 2) *
            ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ = (((30000000000 : ℝ) * (C_BV + 1)) / (Real.log (N : ℝ)) ^ 2) *
            (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
      _ < (ε₀ / 2) * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
          mul_lt_mul_of_pos_right hhead_lt (by positivity)
  have htail_dom :
      2 * C₂ * (6400 * (1 + Real.log (E₀ : ℝ))) *
          ((((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)) *
            (4 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 4 / (B_cut : ℝ))) <
        (ε₀ / 2) * twinSieveScale C₂ N := by
    unfold twinSieveScale
    set L₂ := 1 + Real.log ((N + 2 : ℕ) : ℝ)
    have hL2 : 1 ≤ L₂ :=
      le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr (by omega)))
    have h1logE_L2 : 1 + Real.log (E₀ : ℝ) ≤ 2 * L₂ := by
      dsimp [L₂]; linarith [h1logE_le, hlogN_le_1logN2]
    have hstep1 :
        ((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ) ≤ 10 * (N : ℝ) / Real.log (N : ℝ) := by
      calc ((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)
          ≤ (2 * (N : ℝ)) / ((1 / 5 : ℝ) * Real.log (N : ℝ)) :=
            div_le_div₀ (by positivity) hN2_le_2N (by positivity) hlogD_lo
        _ = 10 * (N : ℝ) / Real.log (N : ℝ) := by ring
    have hstep2 :
        4 * L₂ ^ 4 / (B_cut : ℝ) ≤ 8 * L₂ ^ 4 / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
      calc 4 * L₂ ^ 4 / (B_cut : ℝ)
          ≤ 4 * L₂ ^ 4 / ((1 / 2 : ℝ) * ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hB_lo
        _ = 8 * L₂ ^ 4 / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by ring
    have hstep3 :
        (1 : ℝ) / Real.log (N : ℝ) ≤ L₂ ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
      rw [div_le_div_iff₀ hlogN_pos (by positivity)]
      have hln_le : Real.log (N : ℝ) ≤ L₂ := hlogN_le_1logN2
      nlinarith
    have hfrac_tail :
        (6400 * (1 + Real.log (E₀ : ℝ))) *
            ((((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)) * (4 * L₂ ^ 4 / (B_cut : ℝ))) ≤
          ((2000000 : ℝ) * (L₂ ^ (7 : ℕ) / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) *
            ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
      have hc : (1024000 : ℝ) ≤ (2000000 : ℝ) := by norm_num
      calc
        (6400 * (1 + Real.log (E₀ : ℝ))) *
            ((((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)) * (4 * L₂ ^ 4 / (B_cut : ℝ)))
            ≤ (6400 * (2 * L₂)) *
                ((10 * (N : ℝ) / Real.log (N : ℝ)) *
                  (8 * L₂ ^ 4 / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) := by
              refine mul_le_mul
                (mul_le_mul_of_nonneg_left h1logE_L2 (by norm_num))
                (mul_le_mul hstep1 hstep2 (by positivity) (by positivity))
                (by positivity) (by positivity)
        _ = (1024000 * (L₂ ^ 5 / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ)) *
              ((1 : ℝ) / Real.log (N : ℝ)) := by ring
        _ ≤ (1024000 * (L₂ ^ 5 / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ)) *
              (L₂ ^ 2 / (Real.log (N : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hstep3 (by positivity)
        _ = (1024000 * (L₂ ^ (7 : ℕ) / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) *
              ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
        _ ≤ ((2000000 : ℝ) * (L₂ ^ (7 : ℕ) / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) *
              ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    calc
      2 * C₂ * (6400 * (1 + Real.log (E₀ : ℝ))) *
          ((((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)) * (4 * L₂ ^ 4 / (B_cut : ℝ)))
          = (2 * C₂) * ((6400 * (1 + Real.log (E₀ : ℝ))) *
              ((((N + 2 : ℕ) : ℝ) / Real.log (z : ℝ)) * (4 * L₂ ^ 4 / (B_cut : ℝ)))) := by ring
      _ ≤ (2 * C₂) * (((2000000 : ℝ) * (L₂ ^ (7 : ℕ) / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) *
            ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hfrac_tail (by positivity)
      _ = ((2000000 : ℝ) * (L₂ ^ (7 : ℕ) / ((N + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) *
            (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
      _ < (ε₀ / 2) * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
          mul_lt_mul_of_pos_right htail_lt (by positivity)
  linarith only [hmain, hhead_dom, htail_dom]

/-! ### Part 4: Upgraded Centered-Discrepancy Master Reduction & Dirichlet Character Twist Master Corollary -/

/-- **Upgraded Master `TwinPrimeConjecture` Reduction on the Centered Short-Modulus
Crossing-Collar Discrepancy (`centeredCrossingCollarPrimeDiscrepancy ≤ (86 / 1000) * W`)**:
Extracts the `-85 / 1000 W` 1-variable rough PNT+Mertens baseline (`roughOneVarLiouvilleModel`,
which makes zero reference to twin primes and has asymptotic limit `-0.0887766 W`) explicitly,
discharges `regimeIOneVarLiouvilleModel` (`O(N / (log N)^4) = o(W)`) unconditionally from the
`d = 1` specialization of `hbv_liouville`, and rewrites the open Crossing-Collar hypothesis as the
centered bound `centeredCrossingCollarPrimeDiscrepancy + E_disc + 2 * E_switch_main ≤
(86 / 1000) * W` (a one-way sufficient condition for the un-centered `(3 / 2000) * W` bound via
`roughOneVarLiouvilleModel ≤ -(85 / 1000) * W` and `|regimeIOneVarLiouvilleModel| < (1 / 2000) * W`;
see `centeredCrossingCollarPrimeDiscrepancy_le_of_crossingCollarPrimeSum` for the converse direction). -/
theorem twinPrimeConjecture_of_centeredCollarDiscrepancy_and_twoPointMeanSquare
    {C₂ C_BV C_ms C_M2 θ_switch ε : ℝ} (J : ℕ)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms) (hCM2 : 0 ≤ C_M2)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (hrough_oneVar : ∀ᶠ N : ℕ in Filter.atTop,
      roughOneVarLiouvilleModel C₂
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N ≤
        -(85 / 1000 : ℝ) * twinSieveScale C₂ N)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main : ℕ → ℝ)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddSplitWellFactorable J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
        ∀ α β : ℕ → ℝ,
          IsOddBoundedConvolution
            (topBandMaynardSplitQ₁ ε N b)
            (topBandMaynardSplitQ₂ θ_switch ε N b) α β →
          |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
            (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) *
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
            maynardIIBoxPolylogBound C_M2 41 N b) ∧
      weightedLongInnerTwoPointSqSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N) N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (centeredCrossingCollarPrimeDiscrepancy C₂
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * E_switch_main N) ≤
        (86 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hev_z2 : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ :=
    (hr27.eventually_ge_atTop 2).mono fun _ h => Nat.le_floor h
  have hev_slices := eventually_subBV_shiftedPrimeSum_eq_roughPartSlices
  have hev_m1 := eventually_crossingCollarMOnePrimeSum_lt
    (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num)
  have hev_regI_mod := eventually_abs_regimeIOneVarLiouvilleModel_lt_twinSieveScale
    (C₂ := C₂) (C_BV := C_BV) (ε₀ := (1 / 2000 : ℝ))
    hC₂ hCBV (by norm_num) M_BV hM_nn hM_ap hbv_liouville
  have hev_m2 := eventually_sum_triprimeTopBandBoxes_maynardIIPolylog_lt_twinSieveScale
    (C₂ := C₂) (C_M2 := C_M2) (ε₀ := (1 / 4000 : ℝ)) J (le_refl 41) hC₂ hCM2 (by norm_num)
  refine twinPrimeConjecture_of_splitWellFactorable_twoPointMeanSquare_and_roughPartSlices
    J hC₂ hCBV hCms hθ hθ_hi hε_pos hε_hi
    M_BV hM_nn hM_ap hbv_liouville D_switch lamPlus E_disc E_switch_main
    (maynardIIBoxPolylogBound C_M2 41) ?_
  refine (hfreq.and_eventually
    (hev_z2.and (hev_slices.and (hev_m1.and (hev_regI_mod.and (hrough_oneVar.and hev_m2)))))).mono ?_
  rintro N ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hcent⟩,
    hz2, hslice_eq, ⟨hm1_nn, _⟩, hregI_lt, hrough_le, hm2_lt⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (10 / 100) N
  have hE1 : 1 ≤ E₀ := one_le_R_scale (10 / 100) N
  have hdecomp := crossingCollarPrimeSum_eq_roughModel_sub_regIModel_add_centeredDiscrepancy
    C₂ z N hE1 hz2
  dsimp only at hslice_eq
  change (crossingCollarRoughPartSlice 0 z E₀ z N +
    crossingCollarRoughPartSlice 1 z E₀ z N +
    crossingCollarRoughPartSlice 2 z E₀ z N +
    crossingCollarRoughPartSlice 3 z E₀ z N +
    E_disc N +
    2 * (E_switch_main N +
      (J : ℝ) * ∑ b ∈ triprimeTopBandBoxes z z N, maynardIIBoxPolylogBound C_M2 41 N b)) ≤
    (1 / 500 : ℝ) * twinSieveScale C₂ N
  rw [← hslice_eq]
  have hregI_lo : -(1 / 2000 : ℝ) * twinSieveScale C₂ N <
      regimeIOneVarLiouvilleModel C₂ z E₀ z N := by
    have := (abs_lt.mp hregI_lt).1
    linarith
  linarith only [hdecomp, hm1_nn, hrough_le, hregI_lo, hcent, hm2_lt.le]

/-- **GRH-Scale Character-Twist Corollary (`hbv_liouville` & `regimeIOneVarLiouvilleModel` Both
Discharged Automatically With `X^{1/10}` Polynomial Power Saving)**:
Replaces `hbv_liouville` by 1-point Dirichlet-character-twisted Liouville square-root bounds
`‖∑_{1 ≤ k ≤ Y} λ(k) χ(k)‖ ≤ C_χ * Y^{1/2 + ε_χ} * d^{ε_χ}` (`0 ≤ ε_χ ≤ 1/20`), discharging
both `vaughanTypeIOddSmoothSum` and `regimeIOneVarLiouvilleModel` automatically. -/
theorem twinPrimeConjecture_of_dirichletTwist_centeredCollarDiscrepancy_and_twoPointMeanSquare
    {C₂ C_χ ε_χ C_ms C_M2 θ_switch ε : ℝ} (J : ℕ)
    (hC₂ : 0 < C₂) (hCχ : 0 ≤ C_χ) (hεχ_nn : 0 ≤ ε_χ) (hεχ_hi : ε_χ ≤ 1 / 20)
    (hCms : 0 ≤ C_ms) (hCM2 : 0 ≤ C_M2)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (hchar : ∀ d : ℕ, 1 ≤ d → ∀ χ : DirichletCharacter ℂ d, ∀ Y : ℕ, 1 ≤ Y →
      ‖∑ k ∈ Finset.Icc 1 Y, (liouvilleSign k : ℂ) * χ (k : ZMod d)‖ ≤
        C_χ * (Y : ℝ) ^ ((1 / 2 : ℝ) + ε_χ) * (d : ℝ) ^ ε_χ)
    (hrough_oneVar : ∀ᶠ N : ℕ in Filter.atTop,
      roughOneVarLiouvilleModel C₂
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N ≤
        -(85 / 1000 : ℝ) * twinSieveScale C₂ N)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main : ℕ → ℝ)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddSplitWellFactorable J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
        ∀ α β : ℕ → ℝ,
          IsOddBoundedConvolution
            (topBandMaynardSplitQ₁ ε N b)
            (topBandMaynardSplitQ₂ θ_switch ε N b) α β →
          |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
            (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) *
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
            maynardIIBoxPolylogBound C_M2 41 N b) ∧
      weightedLongInnerTwoPointSqSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N) N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (centeredCrossingCollarPrimeDiscrepancy C₂
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * E_switch_main N) ≤
        (86 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  rcases levelThird_liouville_bv_of_dirichletTwist_sqrt hCχ hεχ_nn hεχ_hi hchar with
    ⟨hM_nn, hM_ap, hbv⟩
  exact twinPrimeConjecture_of_centeredCollarDiscrepancy_and_twoPointMeanSquare
    J hC₂ zero_le_one hCms hCM2 hθ hθ_hi hε_pos hε_hi
    _ hM_nn hM_ap hbv hrough_oneVar D_switch lamPlus E_disc E_switch_main hfreq

end TruthMines.TwinPrimeParityBarrier
