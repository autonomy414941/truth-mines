import TruthMines.ArtinDedekindGramBarriers.MackeyAndHeilbronnThresholds
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Local Frobenius-Rank Cone, Product-Formula Galois Averaging, and Sharp `A₅` Threshold Barriers

This module formalizes the mathematical threshold and obstruction analysis for the two candidate
`L`-function mechanisms proposed in Section 12 (pp. 15–16) of the 41-statements detective note:

1. **Local Frobenius-rank valuation collapses to the non-negative cyclic permutation cone**
   (`eigenRankRamp_eq_inv_mul_cyclicPermRamp`, `frobenius_codim_in_nonneg_permutation_cone`,
   `quadratic_exact_artin_ramp_match`, `prime_order_ge_five_cyclicPermRamp_barrier`):
   - At any prime power `p^h`, the local Frobenius non-fixed codimension
     `∑_j (1 - 1_{e_j ∣ h})` of any finite-dimensional representation decomposes identically as the
     non-negative rational combination `∑_j (1 / e_j) * (e_j - Ind_{H_{e_j}}^C(1)(σ^h))` of cyclic
     permutation Dedekind ramps.
   - When `e = 2` (quadratic inert primes, as in the 20 November CM proof), `2 * eigenRankRamp 2 h`
     matches `1 - (-1)^h` for all `h ≥ 1`.
   - For every prime `p ≥ 5` (in particular `p = 5` in `A₅`), every divisor-indexed cyclic
     permutation ramp on `C_p` takes equal values at `h = 1` and `h = 2`, so no real linear
     combination (even with arbitrary signs) can represent any prime-power weight `w` with
     `w 1 ≠ w 2` (such as `3 - χ_{3a}(g₅^h)` where `w 1 = (5 - √5)/2 ≠ (5 + √5)/2 = w 2`).
2. **Global product-formula Galois-orbit averaging collapse**
   (`product_formula_cone_factors_through_galois_invariant_weights`,
   `galois_invariant_cone_nonneg_on_orbit_balanced_poles`):
   - Cutting a `G`-equivariant lattice down to an irreducible representation `i ∈ ι` via its
     central idempotent and applying the number-field product formula sums equally over the
     `Gal(ℚ(χ_i)/ℚ)`-orbit of `i`. Every non-negative combination of such product-formula bounds
     pairs `n : ι → ℤ` against a Galois-invariant non-negative weight `W`, and is therefore blind
     (`∑_j W j * n j ≥ 0`) to any pole configuration whose Galois-orbit sums are non-negative.
3. **Instantiated `OrthonormalCharacterSystem` on `alternatingGroup (Fin 5)` and the 4-stage sharp
   threshold ladder** (`a5CharacterSystem`, `a5_cyclic_hecke_threshold_one_sharp`,
   `a5_monomial_hecke_eliminates_poles_le_two`, `a5_monomial_hecke_threshold_two_sharp`,
   `a5_permutation_cone_blind_to_rational_pole`,
   `a5_monomial_and_rational_orbit_eliminates_poles_le_three`,
   `a5_galois_dipole_barrier_at_zetaOrder_four`):
   - Instantiates the full exact character table of the icosahedral group `A₅ = alternatingGroup (Fin 5)`
     (order `60`) as a verified `OrthonormalCharacterSystem`.
   - Proves the sharp Dedekind-zeta multiplicity thresholds at `s₀ ≠ 1`:
     * Cyclic Hecke non-negativity alone excludes poles up to `ord ζ_L = 1` (Stark) and fails at
       `ord ζ_L = 2` (`Θ_cyc = χ₅ - χ_{3a}`).
     * Full subgroup monomial Hecke non-negativity excludes all poles up to `ord ζ_L = 2` and fails
       at `ord ζ_L = 3` (`Θ_mon = 1 + χ_{3a} + χ_{3b} - χ₄`).
     * The non-negative permutation cone satisfies `dim V₅^H ≥ dim V_{3a}^H = dim V_{3b}^H` for
       every subgroup `H ≤ A₅` and fails even on the rational pole `Θ_perm = -χ_{3a} - χ_{3b} + 2χ₅`
       (`ord ζ_L = 4`, `n_{3a} + n_{3b} = -2 < 0`).
     * Full monomial Hecke non-negativity combined with Carbon's `ℚ`-rational Galois-orbit
       product-formula cone excludes all poles up to `ord ζ_L = 3`, and hits an exact algebraic
       barrier at `ord ζ_L = 4` on the conjugate pole–zero dipole `Θ_blind = -χ_{3a} + χ_{3b} + χ₄`,
       which restricts to a genuine representation on every proper subgroup of `A₅`, satisfies all
       Dedekind quotient/compositum inequalities and all `ℚ`-rational orbit non-negativity bounds,
       yet carries a simple pole `n(χ_{3a}) = -1 < 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.ArtinDedekindGramBarriers

section LocalFrobeniusRankAndPrimeOrderBarrier

/-- Local Frobenius non-fixed indicator `1 - 1_{e ∣ h}` of a root of unity of order `e` at prime
power `p^h` (the rank contribution of `1 - λ^h`). -/
noncomputable def eigenRankRamp (e h : ℕ) : ℝ :=
  if e ∣ h then 0 else 1

/-- Induced cyclic permutation Dedekind ramp `[C : H_e] - Ind_{H_e}^C(1)(σ^h) = e - e · 1_{e ∣ h}`
associated to the index-`e` subgroup `H_e = ⟨σ^e⟩` of a cyclic Frobenius group `C = ⟨σ⟩`. -/
noncomputable def cyclicPermRamp (e h : ℕ) : ℝ :=
  (e : ℝ) - (if e ∣ h then (e : ℝ) else 0)

/-- Exact identity expressing an order-`e` eigenvalue rank ramp as `(1 / e)` times the index-`e`
cyclic permutation Dedekind ramp. -/
theorem eigenRankRamp_eq_inv_mul_cyclicPermRamp {e : ℕ} (he : 1 ≤ e) (h : ℕ) :
    eigenRankRamp e h = (e : ℝ)⁻¹ * cyclicPermRamp e h := by
  have he0 : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold eigenRankRamp cyclicPermRamp
  by_cases hdvd : e ∣ h
  · simp [hdvd]
  · simp [hdvd, he0]

/-- **Local Frobenius-codimension permutation-cone collapse**: for any tuple `orders : Fin d → ℕ`
of positive eigenvalue orders of `ρ(Frob_p)`, the Frobenius non-fixed codimension
`rank(I - ρ(Frob_p^h))` is identically a non-negative rational linear combination of cyclic
permutation Dedekind ramps. -/
theorem frobenius_codim_in_nonneg_permutation_cone {d : ℕ} (orders : Fin d → ℕ)
    (hpos : ∀ j : Fin d, 1 ≤ orders j) :
    ∃ c : Fin d → ℝ, (∀ j : Fin d, 0 < c j) ∧
      ∀ h : ℕ, (∑ j : Fin d, eigenRankRamp (orders j) h) =
        ∑ j : Fin d, c j * cyclicPermRamp (orders j) h := by
  refine ⟨fun j => ((orders j : ℝ))⁻¹, fun j => inv_pos.mpr (Nat.cast_pos.mpr (hpos j)), fun h => ?_⟩
  refine Finset.sum_congr rfl fun j _ => eigenRankRamp_eq_inv_mul_cyclicPermRamp (hpos j) h

/-- At order `e = 2` (quadratic inert primes, as in the 20 November CM proof), twice the local
eigenvalue-rank ramp coincides identically with the exact Artin prime-power weight `1 - (-1)^h`. -/
theorem quadratic_exact_artin_ramp_match (h : ℕ) :
    2 * eigenRankRamp 2 h = 1 - (-1 : ℝ) ^ h ∧
      cyclicPermRamp 2 h = 1 - (-1 : ℝ) ^ h := by
  have h1 : 2 * eigenRankRamp 2 h = cyclicPermRamp 2 h := by
    rw [eigenRankRamp_eq_inv_mul_cyclicPermRamp (by omega : 1 ≤ 2) h]
    ring
  suffices h2 : cyclicPermRamp 2 h = 1 - (-1 : ℝ) ^ h by
    exact ⟨h1.trans h2, h2⟩
  unfold cyclicPermRamp
  rcases Nat.even_or_odd' h with ⟨k, rfl | rfl⟩
  · have hdvd : 2 ∣ 2 * k := dvd_mul_right 2 k
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    simp [hdvd, hpow]
  · have hndvd : ¬ (2 ∣ 2 * k + 1) := by omega
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    simp [hndvd, hpow]
    norm_num

/-- **Prime-order `p ≥ 5` Frobenius-rank and cyclic-permutation linear-independence barrier**:
for every prime `p ≥ 5`, every real linear combination of divisor-indexed cyclic permutation ramps
on `C_p` (and hence every linear combination of Frobenius-codimension ramps of `C_p`-representations)
takes identical values at `h = 1` and `h = 2`. Consequently, no real linear combination—even with
arbitrary signs—can represent any prime-power weight `w : ℕ → ℝ` with `w 1 ≠ w 2`. -/
theorem prime_order_ge_five_cyclicPermRamp_barrier {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {w : ℕ → ℝ} (hne : w 1 ≠ w 2) :
    ¬ ∃ (k : ℕ) (c : Fin k → ℝ) (e : Fin k → ℕ),
      (∀ j : Fin k, e j ∣ p) ∧
      ∀ h : ℕ, w h = ∑ j : Fin k, c j * cyclicPermRamp (e j) h := by
  rintro ⟨k, c, e, hdvd, hw⟩
  have h12 : (∑ j : Fin k, c j * cyclicPermRamp (e j) 1) =
      ∑ j : Fin k, c j * cyclicPermRamp (e j) 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hp.eq_one_or_self_of_dvd (e j) (hdvd j) with he1 | hep
    · rw [he1]
      unfold cyclicPermRamp
      simp
    · rw [hep]
      unfold cyclicPermRamp
      have hnd1 : ¬ (p ∣ 1) := by
        intro h; have := Nat.le_of_dvd (by omega) h; omega
      have hnd2 : ¬ (p ∣ 2) := by
        intro h; have := Nat.le_of_dvd (by omega) h; omega
      simp [hnd1, hnd2]
  exact hne ((hw 1).trans (h12.trans (hw 2).symm))

/-- Explicit icosahedral order-5 corollary: the Artin prime-power weight `w(h) = 3 - Re χ_{3a}(g₅^h)`
on a 5-cycle `g₅ ∈ A₅` has `w(1) = 3 - (1 + √5)/2` and `w(2) = 3 - (1 - √5)/2`, hence lies strictly
outside the real span of all divisor-indexed cyclic permutation and Frobenius-codimension ramps on `C₅`. -/
theorem icosahedral_five_cycle_weight_not_in_cyclicPermRamp_span :
    let w : ℕ → ℝ := fun h =>
      if h % 5 = 0 then 0
      else if h % 5 = 1 ∨ h % 5 = 4 then 3 - (1 + Real.sqrt 5) / 2
      else 3 - (1 - Real.sqrt 5) / 2
    ¬ ∃ (k : ℕ) (c : Fin k → ℝ) (e : Fin k → ℕ),
      (∀ j : Fin k, e j ∣ 5) ∧
      ∀ h : ℕ, w h = ∑ j : Fin k, c j * cyclicPermRamp (e j) h := by
  intro w
  refine prime_order_ge_five_cyclicPermRamp_barrier (by decide : Nat.Prime 5) (by omega) ?_
  have hsqrt : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hw1 : w 1 = 3 - (1 + Real.sqrt 5) / 2 := by dsimp [w]
  have hw2 : w 2 = 3 - (1 - Real.sqrt 5) / 2 := by dsimp [w]
  rw [hw1, hw2]
  intro heq
  apply hsqrt
  linarith

end LocalFrobeniusRankAndPrimeOrderBarrier

section ProductFormulaGaloisOrbitCollapse

/-- Coefficient `e_i(g) = (d_i : E) * χ_i(g⁻¹)` (up to the global factor `|G|⁻¹`) of the central
idempotent projecting a `G`-module onto its `χ_i`-isotypic block over a character ring `E`. -/
def centralIdempotentCoeff {G ι E : Type*} [Group G] [Semiring E]
    (χ : ι → G → E) (d : ι → ℕ) (i : ι) (g : G) : E :=
  (d i : E) * χ i g⁻¹

/-- **Galois covariance of isotypic central-idempotent projection**: if a Galois group `Γ` acts on
`ι` compatibly with ring endomorphisms `σ : Γ → (E →+* E)` on the character values
(`σ γ (χ i g) = χ (γ • i) g`) and preserves degrees (`d (γ • i) = d i`), then applying `σ γ`
transforms the `i`-th central idempotent coefficient into the `(γ • i)`-th central idempotent
coefficient. Consequently, applying `σ γ` to an algebraically constructed `i`-isotypic Gram
determinant `H_i ∈ E` yields the `(γ • i)`-isotypic Gram determinant `H_{γ • i}`. -/
theorem centralIdempotentCoeff_galois_map {G Γ ι E : Type*} [Group G] [Monoid Γ] [Semiring E]
    [MulAction Γ ι] (σ : Γ → (E →+* E)) (χ : ι → G → E) (d : ι → ℕ)
    (hχ : ∀ (γ : Γ) (i : ι) (g : G), σ γ (χ i g) = χ (γ • i) g)
    (hd : ∀ (γ : Γ) (i : ι), d (γ • i) = d i)
    (γ : Γ) (i : ι) (g : G) :
    σ γ (centralIdempotentCoeff χ d i g) = centralIdempotentCoeff χ d (γ • i) g := by
  unfold centralIdempotentCoeff
  rw [map_mul, map_natCast, hχ γ i g⁻¹, hd γ i]

/-- Given an action of a finite character-field Galois group `Γ` on the character index set `ι`,
the `Γ`-orbit sum `∑_{τ ∈ Γ} n (τ • i)` of an integer order vector `n : ι → ℤ`. -/
def galoisOrbitOrderSum {Γ ι : Type*} [Group Γ] [Fintype Γ] [MulAction Γ ι]
    (n : ι → ℤ) (i : ι) : ℤ :=
  ∑ τ : Γ, n (τ • i)

/-- **Logarithmic `ℚ`-norm product-formula factorization into Galois-orbit order sums**:
suppose `H : ι → Γ → ℝ` represents the positive archimedean conjugate magnitudes `|σ(H_i)| > 0` of
Galois-covariant isotypic Gram determinants (`H i τ = B (τ • i)` for a single-embedding archimedean
magnitude `B : ι → ℝ` with `0 < B j`).
1. If `Real.log (B j) = α * (n j : ℝ)` (exact order main term), then
   `Real.log (∏ τ : Γ, H i τ) = α * (galoisOrbitOrderSum n i : ℝ)`.
2. More generally, if `Real.log (B j) ≤ α * (n j : ℝ) + err j` (asymptotic upper bound with error
   term `err j`), then any `ℚ`-norm product-formula lower bound `0 ≤ Real.log (∏ τ : Γ, H i τ)`
   forces `-(∑ τ : Γ, err (τ • i)) ≤ α * (galoisOrbitOrderSum n i : ℝ)`, so its leading order
   functional depends on `n` exclusively through `galoisOrbitOrderSum n i`. -/
theorem qNormLogProduct_eq_galoisOrbitOrderSum
    {Γ ι : Type*} [Group Γ] [Fintype Γ] [MulAction Γ ι]
    (H : ι → Γ → ℝ) (B : ι → ℝ) (hB_pos : ∀ j : ι, 0 < B j)
    (hcov : ∀ (i : ι) (τ : Γ), H i τ = B (τ • i))
    (α : ℝ) (n : ι → ℤ) (hlog : ∀ j : ι, Real.log (B j) = α * (n j : ℝ))
    (i : ι) :
    Real.log (∏ τ : Γ, H i τ) = α * (galoisOrbitOrderSum (Γ := Γ) n i : ℝ) := by
  have hne : ∀ τ ∈ (Finset.univ : Finset Γ), H i τ ≠ 0 := by
    intro τ _
    rw [hcov i τ]
    exact ne_of_gt (hB_pos (τ • i))
  rw [Real.log_prod hne]
  simp_rw [hcov i, hlog]
  unfold galoisOrbitOrderSum
  push_cast
  rw [Finset.mul_sum]

theorem qNormLogProduct_le_galoisOrbitOrderSum_add_err
    {Γ ι : Type*} [Group Γ] [Fintype Γ] [MulAction Γ ι]
    (H : ι → Γ → ℝ) (B : ι → ℝ) (hB_pos : ∀ j : ι, 0 < B j)
    (hcov : ∀ (i : ι) (τ : Γ), H i τ = B (τ • i))
    (α : ℝ) (n : ι → ℤ) (err : ι → ℝ)
    (hub : ∀ j : ι, Real.log (B j) ≤ α * (n j : ℝ) + err j)
    (i : ι) :
    Real.log (∏ τ : Γ, H i τ) ≤
      α * (galoisOrbitOrderSum (Γ := Γ) n i : ℝ) + ∑ τ : Γ, err (τ • i) := by
  have hne : ∀ τ ∈ (Finset.univ : Finset Γ), H i τ ≠ 0 := by
    intro τ _
    rw [hcov i τ]
    exact ne_of_gt (hB_pos (τ • i))
  rw [Real.log_prod hne]
  calc ∑ τ : Γ, Real.log (H i τ)
      = ∑ τ : Γ, Real.log (B (τ • i)) := by simp_rw [hcov i]
    _ ≤ ∑ τ : Γ, (α * (n (τ • i) : ℝ) + err (τ • i)) :=
        Finset.sum_le_sum fun τ _ => hub (τ • i)
    _ = α * (galoisOrbitOrderSum (Γ := Γ) n i : ℝ) + ∑ τ : Γ, err (τ • i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        unfold galoisOrbitOrderSum
        push_cast
        rfl

/-- Every non-negative linear combination `∑_i w_i * galoisOrbitOrderSum n i` (`w_i ≥ 0`) of
isotypic product-formula functionals collapses to pairing `n` against a `Γ`-invariant non-negative
weight `W : ι → ℝ`. -/
theorem product_formula_cone_factors_through_galois_invariant_weights
    {Γ ι : Type*} [Group Γ] [Fintype Γ] [Fintype ι] [DecidableEq ι] [MulAction Γ ι]
    (w : ι → ℝ) (hw : ∀ i : ι, 0 ≤ w i) :
    ∃ W : ι → ℝ,
      (∀ j : ι, 0 ≤ W j) ∧
      (∀ (γ : Γ) (j : ι), W (γ • j) = W j) ∧
      ∀ n : ι → ℤ,
        (∑ i : ι, w i * (galoisOrbitOrderSum (Γ := Γ) n i : ℝ)) =
          ∑ j : ι, W j * (n j : ℝ) := by
  let W : ι → ℝ := fun j =>
    ∑ i : ι, w i * ((Finset.univ.filter (fun τ : Γ => τ • i = j)).card : ℝ)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro j
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Nat.cast_nonneg _)
  · intro γ j
    dsimp only [W]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    refine Finset.card_bij (fun τ _ => γ⁻¹ * τ) ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      rw [mul_smul, hτ, inv_smul_smul]
    · intro τ₁ _ τ₂ _ hmul
      exact mul_left_cancel hmul
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨γ * τ, ?_, inv_mul_cancel_left γ τ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_smul, hτ]
  · intro n
    dsimp only [W, galoisOrbitOrderSum]
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc (∑ τ : Γ, ∑ i : ι, w i * (n (τ • i) : ℝ))
        = ∑ i : ι, ∑ τ : Γ, w i * (n (τ • i) : ℝ) := Finset.sum_comm
      _ = ∑ i : ι, ∑ j : ι,
            ∑ _τ ∈ Finset.univ.filter (fun τ : Γ => τ • i = j), w i * (n j : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ : Γ => τ • i)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun τ hτ => ?_
          rw [(Finset.mem_filter.mp hτ).2]
      _ = ∑ j : ι, (∑ i : ι, w i * ((Finset.univ.filter (fun τ : Γ => τ • i = j)).card : ℝ)) *
            (n j : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

/-- **Galois-orbit blindness theorem**: if an order vector `n : ι → ℤ` has non-negative sum over
every `Γ`-orbit (`∀ i, 0 ≤ ∑_{τ ∈ Γ} n (τ • i)`), then every `Γ`-invariant non-negative weight
`W : ι → ℝ` satisfies `0 ≤ ∑_j W j * n j`, even when individual `n i₀ < 0` carry poles. -/
theorem galois_invariant_cone_nonneg_on_orbit_balanced_poles
    {Γ ι : Type*} [Group Γ] [Fintype Γ] [Fintype ι] [MulAction Γ ι]
    (W : ι → ℝ) (hW_nonneg : ∀ j : ι, 0 ≤ W j)
    (hW_inv : ∀ (γ : Γ) (j : ι), W (γ • j) = W j)
    (n : ι → ℤ) (horbit : ∀ i : ι, 0 ≤ galoisOrbitOrderSum (Γ := Γ) n i) :
    0 ≤ ∑ j : ι, W j * (n j : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card Γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have havg :
      (Fintype.card Γ : ℝ) * (∑ j : ι, W j * (n j : ℝ)) =
        ∑ i : ι, W i * (galoisOrbitOrderSum (Γ := Γ) n i : ℝ) := by
    unfold galoisOrbitOrderSum
    push_cast
    calc (Fintype.card Γ : ℝ) * (∑ j : ι, W j * (n j : ℝ))
        = ∑ τ : Γ, ∑ j : ι, W j * (n j : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ τ : Γ, ∑ i : ι, W (τ • i) * (n (τ • i) : ℝ) := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          symm
          exact Equiv.sum_comp (MulAction.toPerm τ) (fun j => W j * (n j : ℝ))
      _ = ∑ i : ι, W i * (∑ τ : Γ, (n (τ • i) : ℝ)) := by
          simp_rw [hW_inv]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hrhs : 0 ≤ ∑ i : ι, W i * (galoisOrbitOrderSum (Γ := Γ) n i : ℝ) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hW_nonneg i) ?_
    exact_mod_cast horbit i
  nlinarith

end ProductFormulaGaloisOrbitCollapse

section IcosahedralA5SharpThresholds

/-- Conjugacy-class tag on `Equiv.Perm (Fin 5)` separating the five conjugacy classes of
`A₅ = alternatingGroup (Fin 5)` (`0`: `1A` of size `1`, `1`: `2A` of size `15`, `2`: `3A` of
size `20`, `3`: `5A` of size `12`, `4`: `5B` of size `12`). -/
def permA5Class (p : Equiv.Perm (Fin 5)) : Fin 5 :=
  let fix := ((Finset.univ : Finset (Fin 5)).filter (fun x => p x = x)).card
  if fix = 5 then 0
  else if fix = 1 then 1
  else if fix = 2 then 2
  else
    let s : Fin 5 → Fin 5
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => p 0
      | ⟨2, _⟩ => p (p 0)
      | ⟨3, _⟩ => p (p (p 0))
      | ⟨4, _⟩ => p (p (p (p 0)))
    let invs := ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
      (fun q => q.1 < q.2 ∧ s q.2 < s q.1)).card
    if invs % 2 = 0 then 3 else 4

/-- Conjugacy-class tag restricted to `alternatingGroup (Fin 5)`. -/
def a5Class (g : alternatingGroup (Fin 5)) : Fin 5 :=
  permA5Class (g : Equiv.Perm (Fin 5))

/-- Sizes of the five classes of `A₅`: `![1, 15, 20, 12, 12]`. -/
def a5ClassSize : Fin 5 → ℕ := ![1, 15, 20, 12, 12]

lemma permA5Class_one : permA5Class (1 : Equiv.Perm (Fin 5)) = 0 := by decide

lemma card_perm_even_with_class (c : Fin 5) :
    ((Finset.univ : Finset (Equiv.Perm (Fin 5))).filter
      (fun p => Equiv.Perm.sign p = 1 ∧ permA5Class p = c)).card = a5ClassSize c := by
  fin_cases c <;> decide

lemma card_a5_class_fiber (c : Fin 5) :
    ((Finset.univ : Finset (alternatingGroup (Fin 5))).filter
      (fun g => a5Class g = c)).card = a5ClassSize c := by
  rw [← card_perm_even_with_class c]
  refine Finset.card_bij (fun g _ => (g : Equiv.Perm (Fin 5))) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact ⟨Equiv.Perm.mem_alternatingGroup.mp g.2, hg⟩
  · intro g₁ _ g₂ _ heq
    exact Subtype.ext heq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨⟨p, Equiv.Perm.mem_alternatingGroup.mpr hp.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩

lemma card_alternatingGroup_fin5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (alternatingGroup (Fin 5))))
    (t := (Finset.univ : Finset (Fin 5)))
    (f := a5Class) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [hsum]
  simp_rw [card_a5_class_fiber]
  decide

/-- Real values of the five irreducible characters `(1, χ_{3a}, χ_{3b}, χ₄, χ₅)` of `A₅` across
the five classes `(1A, 2A, 3A, 5A, 5B)`. -/
noncomputable def a5CharRealTable (i c : Fin 5) : ℝ :=
  let φ := (1 + Real.sqrt 5) / 2
  let ψ := (1 - Real.sqrt 5) / 2
  match i, c with
  | ⟨0, _⟩, _       => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 3
  | ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨3, _⟩ => φ
  | ⟨1, _⟩, ⟨4, _⟩ => ψ
  | ⟨2, _⟩, ⟨0, _⟩ => 3
  | ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => ψ
  | ⟨2, _⟩, ⟨4, _⟩ => φ
  | ⟨3, _⟩, ⟨0, _⟩ => 4
  | ⟨3, _⟩, ⟨1, _⟩ => 0
  | ⟨3, _⟩, ⟨2, _⟩ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => -1
  | ⟨3, _⟩, ⟨4, _⟩ => -1
  | ⟨4, _⟩, ⟨0, _⟩ => 5
  | ⟨4, _⟩, ⟨1, _⟩ => 1
  | ⟨4, _⟩, ⟨2, _⟩ => -1
  | ⟨4, _⟩, ⟨3, _⟩ => 0
  | ⟨4, _⟩, ⟨4, _⟩ => 0

/-- Degrees `![1, 3, 3, 4, 5]` of the five irreducible representations of `A₅`. -/
def a5IrrepDegree : Fin 5 → ℕ := ![1, 3, 3, 4, 5]

lemma a5_weighted_real_orthogonality (i j : Fin 5) :
    (∑ c : Fin 5, (a5ClassSize c : ℝ) * (a5CharRealTable i c * a5CharRealTable j c)) =
      if i = j then 60 else 0 := by
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hsq2 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.sum_univ_five, Fin.isValue, a5ClassSize, a5CharRealTable,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    push_cast <;>
    nlinarith [hsq, hsq2]

/-- Verified `OrthonormalCharacterSystem` instance on `alternatingGroup (Fin 5)`. -/
noncomputable def a5CharacterSystem :
    OrthonormalCharacterSystem (alternatingGroup (Fin 5)) (Fin 5) where
  χ i g := ((a5CharRealTable i (a5Class g) : ℝ) : ℂ)
  d := a5IrrepDegree
  hd_pos i := by fin_cases i <;> decide
  hχ_one i := by
    have hc1 : a5Class (1 : alternatingGroup (Fin 5)) = 0 := permA5Class_one
    rw [hc1]
    fin_cases i <;>
      simp [a5CharRealTable, a5IrrepDegree]
  hortho i j := by
    have hfib :
        (∑ g : alternatingGroup (Fin 5),
            ((a5CharRealTable i (a5Class g) : ℝ) : ℂ) *
              (starRingEnd ℂ) ((a5CharRealTable j (a5Class g) : ℝ) : ℂ)) =
          (((∑ c : Fin 5, (a5ClassSize c : ℝ) *
            (a5CharRealTable i c * a5CharRealTable j c)) : ℝ) : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := a5Class) (fun _ _ => Finset.mem_univ _)]
      push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      have hconst :
          (∑ g ∈ Finset.univ.filter (fun g : alternatingGroup (Fin 5) => a5Class g = c),
              ((a5CharRealTable i (a5Class g) : ℝ) : ℂ) *
                (starRingEnd ℂ) ((a5CharRealTable j (a5Class g) : ℝ) : ℂ)) =
            ∑ _g ∈ Finset.univ.filter (fun g : alternatingGroup (Fin 5) => a5Class g = c),
              (((a5CharRealTable i c * a5CharRealTable j c) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [(Finset.mem_filter.mp hg).2, Complex.conj_ofReal]
        push_cast
        rfl
      rw [hconst, Finset.sum_const, card_a5_class_fiber, nsmul_eq_mul]
      push_cast
      rfl
    rw [hfib, a5_weighted_real_orthogonality, card_alternatingGroup_fin5]
    split_ifs <;> norm_num

/-- Exact multiplicity table `<Ind_H^{A₅}(λ), χ_i>` of all `17` conjugacy classes of monomial
characters `(H ≤ A₅, λ : H → ℂˣ)` against the five irreducibles `(1, χ_{3a}, χ_{3b}, χ₄, χ₅)`:
`0`: `C₁(1)`, `1..2`: `C₂(1, sgn)`, `3..4`: `C₃(1, ω)`, `5..6`: `V₄(1, χ)`,
`7..9`: `C₅(1, ψ₁, ψ₂)`, `10..11`: `S₃(1, sgn)`, `12..13`: `D₁₀(1, sgn)`,
`14..15`: `A₄(1, ω)`, `16`: `A₅(1)`. -/
def a5MonomialMult : Fin 17 → Fin 5 → ℤ
  | ⟨0, _⟩  => ![1, 3, 3, 4, 5]
  | ⟨1, _⟩  => ![1, 1, 1, 2, 3]
  | ⟨2, _⟩  => ![0, 2, 2, 2, 2]
  | ⟨3, _⟩  => ![1, 1, 1, 2, 1]
  | ⟨4, _⟩  => ![0, 1, 1, 1, 2]
  | ⟨5, _⟩  => ![1, 0, 0, 1, 2]
  | ⟨6, _⟩  => ![0, 1, 1, 1, 1]
  | ⟨7, _⟩  => ![1, 1, 1, 0, 1]
  | ⟨8, _⟩  => ![0, 1, 0, 1, 1]
  | ⟨9, _⟩  => ![0, 0, 1, 1, 1]
  | ⟨10, _⟩ => ![1, 0, 0, 1, 1]
  | ⟨11, _⟩ => ![0, 1, 1, 1, 0]
  | ⟨12, _⟩ => ![1, 0, 0, 0, 1]
  | ⟨13, _⟩ => ![0, 1, 1, 0, 0]
  | ⟨14, _⟩ => ![1, 0, 0, 1, 0]
  | ⟨15, _⟩ => ![0, 0, 0, 0, 1]
  | ⟨16, _⟩ => ![1, 0, 0, 0, 0]
  | ⟨m + 17, hm⟩ => absurd hm (by omega)

/-- Indices `{0, 1, 2, 3, 4, 7, 8, 9}` corresponding to the cyclic subgroups `C₁, C₂, C₃, C₅` of `A₅`. -/
def a5CyclicMonomialIndices : Finset (Fin 17) := {0, 1, 2, 3, 4, 7, 8, 9}

/-- Indices `{0, 1, 3, 5, 7, 10, 12, 14, 16}` corresponding to the permutation characters
`Ind_H^{A₅}(1)` across all `9` conjugacy classes of subgroups `H ≤ A₅`. -/
def a5PermutationIndices : Finset (Fin 17) := {0, 1, 3, 5, 7, 10, 12, 14, 16}

/-- Full class-field-theory monomial Hecke non-negativity on `A₅`: `<Θ, Ind_H^{A₅}(λ)> ≥ 0` for
every subgroup `H ≤ A₅` and every 1D character `λ` of `H`. -/
def IsA5MonomialNonneg (n : Fin 5 → ℤ) : Prop :=
  ∀ m : Fin 17, 0 ≤ ∑ i : Fin 5, a5MonomialMult m i * n i

/-- Cyclic-subgroup Hecke non-negativity on `A₅` (`C₁, C₂, C₃, C₅`). -/
def IsA5CyclicTableNonneg (n : Fin 5 → ℤ) : Prop :=
  ∀ m ∈ a5CyclicMonomialIndices, 0 ≤ ∑ i : Fin 5, a5MonomialMult m i * n i

/-- Non-negativity on all subgroup permutation characters `Ind_H^{A₅}(1)` (`H ≤ A₅`). -/
def IsA5PermutationNonneg (n : Fin 5 → ℤ) : Prop :=
  ∀ m ∈ a5PermutationIndices, 0 ≤ ∑ i : Fin 5, a5MonomialMult m i * n i

/-- Carbon's `ℚ`-rational Galois-orbit product-formula non-negativity on `A₅`: every
`Gal(ℚ(√5)/ℚ)`-orbit sum (`n₀`, `n_{3a} + n_{3b}`, `n₄`, `n₅`) is non-negative. -/
def IsA5RationalOrbitNonneg (n : Fin 5 → ℤ) : Prop :=
  0 ≤ n 0 ∧ 0 ≤ n 1 + n 2 ∧ 0 ≤ n 3 ∧ 0 ≤ n 4

lemma a5_heilbronnZetaOrder_eq (n : Fin 5 → ℤ) :
    heilbronnZetaOrder a5CharacterSystem n = n 0 + 3 * n 1 + 3 * n 2 + 4 * n 3 + 5 * n 4 := by
  unfold heilbronnZetaOrder a5CharacterSystem a5IrrepDegree
  simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- **Stage 1 sharpness on `A₅`**: cyclic-subgroup Hecke non-negativity alone cannot exclude poles
once `ord ζ_L = 2`: `n_cyc = ![0, -1, 0, 0, 1]` (`Θ_cyc = χ₅ - χ_{3a}`) has `ord ζ_L = 2`,
satisfies all cyclic-subgroup Hecke inequalities on `C₁, C₂, C₃, C₅`, and carries a pole
`n(χ_{3a}) = -1 < 0`. -/
theorem a5_cyclic_hecke_threshold_one_sharp :
    let n_cyc : Fin 5 → ℤ := ![0, -1, 0, 0, 1]
    heilbronnZetaOrder a5CharacterSystem n_cyc = 2 ∧
      IsA5CyclicTableNonneg n_cyc ∧
      n_cyc 1 = -1 := by
  refine ⟨?_, ?_, rfl⟩
  · rw [a5_heilbronnZetaOrder_eq]; decide
  · intro m hm
    fin_cases m <;> simp_all [a5CyclicMonomialIndices, a5MonomialMult, Fin.sum_univ_five]

/-- **Stage 2 pole exclusion (`ord ζ_L ≤ 2`)**: full subgroup monomial Hecke non-negativity on `A₅`
(incorporating the non-cyclic subgroups `D₁₀, S₃, A₄`) excludes all poles whenever `ord ζ_L ≤ 2`. -/
theorem a5_monomial_hecke_eliminates_poles_le_two (n : Fin 5 → ℤ)
    (hmon : IsA5MonomialNonneg n)
    (hzeta : heilbronnZetaOrder a5CharacterSystem n ≤ 2) :
    ∀ i : Fin 5, 0 ≤ n i := by
  rw [a5_heilbronnZetaOrder_eq] at hzeta
  have h16 := hmon 16; simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h16
  have h15 := hmon 15; simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h15
  have h14 := hmon 14; simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h14
  have h13 := hmon 13; simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h13
  have h11 := hmon 11; simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h11
  have h8 := hmon 8; simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h8
  have h9 := hmon 9; simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h9
  have hall : 0 ≤ n 0 ∧ 0 ≤ n 1 ∧ 0 ≤ n 2 ∧ 0 ≤ n 3 ∧ 0 ≤ n 4 := by omega
  intro i
  fin_cases i
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2.1
  · exact hall.2.2.2.1
  · exact hall.2.2.2.2

/-- **Stage 2 sharpness (`ord ζ_L = 3`)**: full subgroup monomial Hecke non-negativity alone fails
at `ord ζ_L = 3`: `n_mon = ![1, 1, 1, -1, 0]` (`Θ_mon = 1 + χ_{3a} + χ_{3b} - χ₄`) satisfies all
`17` monomial Hecke inequalities on `A₅` while carrying a pole `n(χ₄) = -1 < 0`. -/
theorem a5_monomial_hecke_threshold_two_sharp :
    let n_mon : Fin 5 → ℤ := ![1, 1, 1, -1, 0]
    heilbronnZetaOrder a5CharacterSystem n_mon = 3 ∧
      IsA5MonomialNonneg n_mon ∧
      n_mon 3 = -1 := by
  refine ⟨?_, ?_, rfl⟩
  · rw [a5_heilbronnZetaOrder_eq]; decide
  · intro m
    fin_cases m <;> decide

/-- **Stage 3a (Permutation-cone blindness to rational poles)**: for every subgroup `H ≤ A₅`,
`dim V₅^H ≥ dim V_{3a}^H = dim V_{3b}^H`. Consequently, `n_perm = ![0, -1, -1, 0, 2]`
(`Θ_perm = -χ_{3a} - χ_{3b} + 2χ₅`, `ord ζ_L = 4`) is non-negative on every subgroup permutation
character `Ind_H^{A₅}(1)` while carrying a `ℚ`-rational orbit pole `n_{3a} + n_{3b} = -2 < 0`. -/
theorem a5_permutation_cone_blind_to_rational_pole :
    (∀ m ∈ a5PermutationIndices,
      a5MonomialMult m 1 = a5MonomialMult m 2 ∧ a5MonomialMult m 1 ≤ a5MonomialMult m 4) ∧
    (let n_perm : Fin 5 → ℤ := ![0, -1, -1, 0, 2]
     heilbronnZetaOrder a5CharacterSystem n_perm = 4 ∧
       IsA5PermutationNonneg n_perm ∧
       n_perm 1 + n_perm 2 = -2) := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro m hm
    fin_cases m <;> simp_all [a5PermutationIndices, a5MonomialMult]
  · rw [a5_heilbronnZetaOrder_eq]; decide
  · intro m hm
    fin_cases m <;> simp_all [a5PermutationIndices, a5MonomialMult, Fin.sum_univ_five]

/-- **Stage 3b pole exclusion (`ord ζ_L ≤ 3`)**: combining full subgroup monomial Hecke
non-negativity with Carbon's `ℚ`-rational Galois-orbit product-formula non-negativity excludes all
poles on `A₅` up to `ord ζ_L ≤ 3`. -/
theorem a5_monomial_and_rational_orbit_eliminates_poles_le_three (n : Fin 5 → ℤ)
    (hmon : IsA5MonomialNonneg n)
    (hrat : IsA5RationalOrbitNonneg n)
    (hzeta : heilbronnZetaOrder a5CharacterSystem n ≤ 3) :
    ∀ i : Fin 5, 0 ≤ n i := by
  rw [a5_heilbronnZetaOrder_eq] at hzeta
  rcases hrat with ⟨hr0, hr12, hr3, hr4⟩
  have h8 := hmon 8; simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h8
  have h9 := hmon 9; simp only [a5MonomialMult, Fin.sum_univ_five, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h9
  have hall : 0 ≤ n 0 ∧ 0 ≤ n 1 ∧ 0 ≤ n 2 ∧ 0 ≤ n 3 ∧ 0 ≤ n 4 := by omega
  intro i
  fin_cases i
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2.1
  · exact hall.2.2.2.1
  · exact hall.2.2.2.2

/-- **Stage 3b sharp Galois-conjugate dipole barrier (`ord ζ_L = 4`)**: the virtual character
`n_blind = ![0, -1, 1, 1, 0]` (`Θ_blind = -χ_{3a} + χ_{3b} + χ₄`) achieves `ord ζ_L = 4`,
satisfies all `17` subgroup monomial Hecke inequalities (so `Θ_blind|_H` is an actual representation
on every proper subgroup `H < A₅`), satisfies all subgroup permutation inequalities, and satisfies
all `ℚ`-rational Galois-orbit product-formula inequalities (`n₀ = 0`, `n_{3a} + n_{3b} = 0`,
`n₄ = 1`, `n₅ = 0`), while carrying a genuine simple pole `n(χ_{3a}) = -1 < 0`. -/
theorem a5_galois_dipole_barrier_at_zetaOrder_four :
    let n_blind : Fin 5 → ℤ := ![0, -1, 1, 1, 0]
    heilbronnZetaOrder a5CharacterSystem n_blind = 4 ∧
      IsA5MonomialNonneg n_blind ∧
      IsA5PermutationNonneg n_blind ∧
      IsA5RationalOrbitNonneg n_blind ∧
      n_blind 1 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · rw [a5_heilbronnZetaOrder_eq]; decide
  · intro m; fin_cases m <;> decide
  · intro m hm
    fin_cases m <;> simp_all [a5PermutationIndices, a5MonomialMult, Fin.sum_univ_five]
  · unfold IsA5RationalOrbitNonneg; decide

end IcosahedralA5SharpThresholds

end TruthMines.ArtinDedekindGramBarriers
